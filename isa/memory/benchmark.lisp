(in-package "BOYMOO-ISA")

(include-book "memory")

; Build a descending list of single-byte blocks separated by one
; unmapped address. The gaps make every block maximal.
(defun mem-benchmark-isolated-blocks (remaining next blocks)
  (declare (xargs :measure (nfix remaining)
                  :guard (integerp next)
                  :verify-guards t))
  (if (not (posp remaining))
      blocks
    (mem-benchmark-isolated-blocks
     (1- remaining) (1+ next)
     (cons (mem-block (* 2 next) 0 7 85) blocks))))

; Make either one block of the given height or a balanced index of
; 2^DEPTH one-byte blocks. In both cases the measured byte is nonzero.
(defun mem-benchmark-setup (scattered depth)
  (declare (xargs :guard (natp depth) :verify-guards t))
  (let ((count (ash 1 depth)))
    (if scattered
        (mv-let (index rest)
          (mem-build-index count (mem-benchmark-isolated-blocks count 0 nil))
          (declare (ignore rest))
          (mv 0 index))
      (let ((address (1- count)))
        (mv address (mem-write-byte address 85 (mem-map 0 count 7 (mem-empty))))))))

(defun mem-benchmark-read (remaining addr mem checksum)
  (declare (xargs :measure (nfix remaining)
                  :guard (integerp checksum)
                  :verify-guards t))
  (if (not (posp remaining))
      checksum
    (mem-benchmark-read (1- remaining) addr mem
                        (logxor checksum (mem-read-byte addr mem)))))

(defun mem-benchmark-write (remaining addr byte mem)
  (declare (xargs :measure (nfix remaining)
                  :guard (integerp byte)
                  :verify-guards t))
  (if (not (posp remaining))
      (mem-read-byte addr mem)
    (mem-benchmark-write (1- remaining) addr (- 254 byte)
                         (mem-write-byte addr byte mem))))

; The input selects the layout, depth, operation and repetition count.
; The output is a one-octet checksum.
(defun mem-benchmark-main (input)
  (declare (xargs :guard (and (stringp input) (<= 4 (length input)))
                  :verify-guards t
                  :guard-hints (("Goal" :in-theory (disable nth)))))
  (let ((scattered (equal 1 (char-code (char input 0))))
        (depth (char-code (char input 1)))
        (writep (equal 1 (char-code (char input 2))))
        (count (if (equal 1 (char-code (char input 3))) 262145 0)))
    (mv-let (addr mem)
      (mem-benchmark-setup scattered depth)
      (let ((checksum (if writep
                          (mem-benchmark-write count addr 85 mem)
                        (mem-benchmark-read count addr mem 0))))
        (cond ((equal checksum 85) "U")
              ((equal checksum 0) (coerce (list (code-char 0)) 'string))
              (t "invalid checksum"))))))
