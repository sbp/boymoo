(in-package "BOYMOO-ISA")

(include-book "../native-validation")
(include-book "../../elf/elf")

; Read COUNT little-endian values of WIDTH bytes from the capture stream.
(defun a64-depth-values (data at width count reversed)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      (revappend reversed nil)
    (a64-depth-values data (+ at width) width (1- count)
                      (cons (elf-read-le data at width) reversed))))

; Report the first different state component in a native comparison.
(defun a64-depth-result (reason final data after scratch)
  (cond ((eq (car reason) :undefined) #\U)
        ((eq (car reason) :not-modelled)
         (if (integerp (second reason)) #\D #\E))
        (reason #\F)
        ((not (equal (take 8 (a64-registers final))
                     (a64-depth-values data after 8 8 nil))) #\R)
        ((not (equal (a64-sp final) (elf-read-le data (+ after 64) 8))) #\S)
        ((not (equal (a64-read-reg 30 64 nil final) (elf-read-le data (+ after 72) 8))) #\L)
        ((not (equal (a64-nzcv final) (elf-read-le data (+ after 80) 8))) #\N)
        ((not (equal (a64-native-memory-words scratch 8 (a64-memory final))
                     (a64-depth-values data (+ after 88) 8 8 nil))) #\M)
        (t #\.)))

; Reproduce the native capture by fetching the actual instruction bytes.
(defun a64-depth-one (data at count)
  (let* ((pc (elf-read-le data (+ at 16) 8))
         (return-address (elf-read-le data (+ at 24) 8))
         (scratch (elf-read-le data (+ at 32) 8))
         (x18 (elf-read-le data (+ at 40) 8))
         (code-at (+ at 48))
         (code-size (* count 4))
         (code (a64-depth-values data code-at 4 count nil))
         (before (+ code-at code-size))
         (after (+ before 152))
         (memory (mem-map pc code-size 5 (mem-empty)))
         (memory (a64-native-install-words pc 4 code memory))
         (memory (mem-map scratch 64 3 memory))
         (memory (a64-native-install-words scratch 8
                                           (a64-depth-values data (+ before 88) 8 8 nil)
                                           memory))
         (registers (a64-depth-values data before 8 8 nil))
         (registers (update-nth 30 (elf-read-le data (+ before 72) 8)
                                (update-nth 18 x18 registers)))
         (machine (a64-state registers (elf-read-le data (+ before 64) 8) pc
                             (elf-read-le data (+ before 80) 8) memory nil)))
    (mv-let (reason final) (a64-native-run 64 return-address machine)
      (a64-depth-result reason final data after scratch))))

; Compare each variable-size native capture and give one status byte per row.
(defun a64-depth-loop (data at limit reversed)
  (declare (xargs :measure (nfix (- (ifix limit) (ifix at)))))
  (if (and (natp at) (natp limit) (<= (+ at 48) limit))
      (let* ((count (elf-read-le data (+ at 8) 4))
             (next (+ at 352 (* 4 count))))
        (if (and (< at next) (<= next limit))
            (a64-depth-loop data next limit (cons (a64-depth-one data at count) reversed))
          (coerce (revappend (cons #\? reversed) nil) 'string)))
    (coerce (revappend reversed nil) 'string)))

; Input consists of native captures with fixed-size register and memory blocks.
(defun a64-depth-main (data)
  (a64-depth-loop data 0 (length data) nil))
