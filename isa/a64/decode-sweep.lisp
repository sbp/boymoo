(in-package "BOYMOO-ISA")

(include-book "decode")

; The sweep compares the compiled decoder with normalized disassembly.
; A reference record gives its byte count, a little-endian word, and an
; optional instruction. An absent instruction expects a refusal.
; An instruction has a counted symbol name and counted typed operands.

; Read one input octet at OFFSET.
(defun a64-sweep-byte (input offset)
  (char-code (char input offset)))

; Read COUNT little-endian octets ending immediately before END.
(defun a64-sweep-integer (input end count value)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      value
    (let ((offset (- end 1)))
      (a64-sweep-integer input offset (- count 1)
                         (+ (ash value 8) (a64-sweep-byte input offset))))))

; A counted symbol name denotes the symbol with that name.
(defun a64-sweep-name-matches-p (symbol input start count)
  (and (symbolp symbol)
       (equal (symbol-package-name symbol) "KEYWORD")
       (equal (symbol-name symbol) (subseq input start (+ start count)))))

; Read the reference operands and compare them with the decoded operands.
(defun a64-sweep-operands-match-p (args input start end)
  (if (consp args)
      (and (< start end)
           (let ((kind (a64-sweep-byte input start)))
             (if (equal kind 2)
                 (and (< (+ start 1) end)
                      (let* ((name-start (+ start 2))
                             (count (a64-sweep-byte input (+ start 1)))
                             (next (+ name-start count)))
                        (and (<= next end)
                             (a64-sweep-name-matches-p
                              (car args) input name-start count)
                             (a64-sweep-operands-match-p
                              (cdr args) input next end))))
               (let ((next (+ start 9)))
                 (and (<= next end)
                      (or (equal kind 0) (equal kind 1))
                      (let ((value (a64-sweep-integer input next 8 0)))
                        (and (equal (car args)
                                    (if (equal kind 1) (bits-s 64 value) value))
                             (a64-sweep-operands-match-p
                              (cdr args) input next end))))))))
    (equal start end)))

; A refused reference word retains its original value in the decoder.
; An instruction reference requires its tag and every operand to agree.
(defun a64-sweep-result-matches-p (result word input start end)
  (if (equal start end)
      (and (member-eq (car result) '(:undefined :not-modelled))
           (equal (cdr result) (list word)))
    (let* ((name-start (+ start 1))
           (count (a64-sweep-byte input start))
           (operands (+ name-start count)))
      (and (< operands end)
           (a64-sweep-name-matches-p (car result) input name-start count)
           (equal (len (cdr result)) (a64-sweep-byte input operands))
           (a64-sweep-operands-match-p (cdr result) input (+ operands 1) end)))))

; Add octets in forward order to a reversed list of byte characters.
(defun a64-sweep-write-bytes (bytes reversed)
  (if (consp bytes)
      (a64-sweep-write-bytes (cdr bytes) (cons (code-char (car bytes)) reversed))
    reversed))

; Add a substring to the reversed list.
(defun a64-sweep-write-name-chars (input offset count reversed)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      reversed
    (a64-sweep-write-name-chars
     input (+ offset 1) (- count 1) (cons (char input offset) reversed))))

; Write a counted symbol name.
(defun a64-sweep-write-name (symbol reversed)
  (let* ((name (symbol-name symbol))
         (count (length name)))
    (a64-sweep-write-name-chars
     name 0 count (cons (code-char count) reversed))))

; Write the operands of a disagreeing decoded instruction.
(defun a64-sweep-write-operands (args reversed)
  (if (consp args)
      (let ((value (car args)))
        (a64-sweep-write-operands
         (cdr args)
         (if (integerp value)
             (a64-sweep-write-bytes
              (bits-le-bytes 8 value)
              (cons (code-char (if (< value 0) 1 0)) reversed))
           (a64-sweep-write-name value (cons (code-char 2) reversed)))))
    reversed))

; Record a disagreeing instruction together with its input record number.
(defun a64-sweep-write-result (index result reversed)
  (let* ((reversed (a64-sweep-write-bytes (bits-le-bytes 4 index) reversed))
         (reversed (a64-sweep-write-name (car result) reversed))
         (reversed (cons (code-char (len (cdr result))) reversed)))
    (a64-sweep-write-operands (cdr result) reversed)))

; A completed sweep gives a zero marker, the number of checked records,
; and the disagreeing instructions in input order.
(defun a64-sweep-run (left offset index input reversed)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      (coerce
       (cons (code-char 0)
             (revappend (a64-sweep-write-bytes (bits-le-bytes 4 index) nil)
                        (revappend reversed nil)))
       'string)
    (let* ((size (a64-sweep-byte input offset))
           (consumed (+ size 1)))
      (if (or (< size 4) (< left consumed))
          "Invalid sweep reference."
        (let* ((start (+ offset 5))
               (next (+ offset consumed))
               (word (a64-sweep-integer input start 4 0))
               (result (a64-decode word))
               (reversed (if (a64-sweep-result-matches-p result word input start next)
                             reversed
                           (a64-sweep-write-result index result reversed))))
          (a64-sweep-run (- left consumed) next (+ index 1) input reversed))))))

; Check the complete reference stream against the decoder.
(defun a64-sweep-main (input)
  (a64-sweep-run (length input) 0 0 input nil))
