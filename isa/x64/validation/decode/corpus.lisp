(in-package "BOYMOO-ISA")

; These tables identify operations and conditions in the comparison stream.
(defconst *x64-corpus-operations*
  '(:mov :movzx :lea :add :or :adc :sbb :and :sub :xor :cmp :test :not :neg
    :inc :dec :mul :imul1 :div :idiv :imul :imul3 :cqo :shl :shr :sar :bsf
    :bsr :bt :setcc :cmov :j :jmp :call :jmp-r :call-r :ret :syscall :push
    :pop :xchg :leave :nop :cld :lodsb :rep-movsb))

(defconst *x64-corpus-conditions*
  '(:o :no :b :ae :e :ne :be :a :s :ns :p :np :l :ge :le :g))

; This function gives the comparison stream's index for a symbol.
(defun x64-corpus-symbol-index (symbol symbols index)
  (cond ((atom symbols) 255)
        ((eq symbol (car symbols)) index)
        (t (x64-corpus-symbol-index symbol (cdr symbols) (+ index 1)))))

; This function reads a slice of the case stream.
(defun x64-corpus-octets (input start end result)
  (declare (xargs :measure (nfix (- end start))))
  (if (<= end start)
      result
    (let ((end (- end 1)))
      (x64-corpus-octets input start end
                         (cons (char-code (char input end)) result)))))

; This function adds the low N octets of a number to reversed output.
(defun x64-corpus-word (n value output)
  (declare (xargs :measure (nfix n)))
  (if (zp n)
      output
    (x64-corpus-word (- n 1) (ash value -8)
                     (cons (code-char (bits-u 8 value)) output))))

; This function represents an absent register and RIP separately.
(defun x64-corpus-address-register (register)
  (cond ((eq register :rip) 16)
        ((null register) 17)
        (t register)))

; This function writes the explicit operands of an instruction.
(defun x64-corpus-operands (operands output)
  (if (atom operands)
      output
    (let* ((operand (car operands))
           (output
            (cond ((eq operand :cl) (cons (code-char 5) output))
                  ((integerp operand)
                   (list* (code-char operand) (code-char 1) output))
                  ((eq (car operand) :hi8)
                   (list* (code-char (cadr operand)) (code-char 2) output))
                  ((eq (car operand) :m)
                   (x64-corpus-word
                    4 (fifth operand)
                    (list* (code-char (fourth operand))
                           (code-char (x64-corpus-address-register (third operand)))
                           (code-char (x64-corpus-address-register (second operand)))
                           (code-char 3) output)))
                  ((eq (car operand) :i)
                   (x64-corpus-word 8 (cadr operand) (cons (code-char 4) output)))
                  (t (cons (code-char 255) output)))))
      (x64-corpus-operands (cdr operands) output))))

; This function puts the width, condition and operands in fixed positions.
(defun x64-corpus-fields (op instruction)
  (case op
    (:movzx (mv (second instruction) (third instruction) (cdddr instruction)))
    (:cmov
     (mv (second instruction)
         (x64-corpus-symbol-index (third instruction) *x64-corpus-conditions* 0)
         (cdddr instruction)))
    (:setcc
     (mv 8 (x64-corpus-symbol-index (second instruction) *x64-corpus-conditions* 0)
         (cddr instruction)))
    (:j
     (mv 64 (x64-corpus-symbol-index (second instruction) *x64-corpus-conditions* 0)
         (list (list :i (third instruction)))))
    ((:jmp :call) (mv 64 0 (list (list :i (second instruction)))))
    ((:push :pop :jmp-r :call-r) (mv 64 0 (cdr instruction)))
    ((:ret :syscall :cqo :leave :nop :cld :lodsb :rep-movsb) (mv 0 0 nil))
    (otherwise (mv (second instruction) 0 (cddr instruction)))))

; This function writes the decoder's first result for one case.
(defun x64-corpus-record (octets output)
  (mv-let (status instruction size) (x64-decode octets)
    (let* ((status-byte (case status
                          (:ok 0) (:need-more 1) (:overlong 2)
                          (:invalid 3) (otherwise 4)))
           (output (list* (code-char size) (code-char status-byte) output)))
      (if (eq status :ok)
          (mv-let (width extra operands) (x64-corpus-fields (car instruction) instruction)
            (x64-corpus-operands
             operands
             (list* (code-char (len operands)) (code-char extra) (code-char width)
                    (code-char (x64-corpus-symbol-index (car instruction)
                                                      *x64-corpus-operations* 1))
                    output)))
        output))))

; Each case supplies fifteen input octets followed by seventeen padding bytes.
(defun x64-corpus-loop (input offset end output)
  (declare (xargs :measure (nfix (- end offset))))
  (if (< end (+ offset 32))
      (coerce (revappend output nil) 'string)
    (x64-corpus-loop
     input (+ offset 32) end
     (x64-corpus-record (x64-corpus-octets input offset (+ offset 15) nil) output))))

; This entry decodes every strided case and returns a binary comparison stream.
(defun x64-corpus-main (input)
  (x64-corpus-loop input 0 (length input) nil))
