(in-package "BOYMOO-ISA")

(local (include-book "ihs/logops-lemmas" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (in-theory (disable ash expt floor binary-logand)))

; Memory is an index of maximal aligned blocks of equal permission. A
; block of height H covers 2^H bytes starting at a multiple of 2^H.
; Each block holds a binary tree of bytes, with NIL for an all-zero
; subtree. An index is a binary search tree split by block count.
;
; The mapped addresses and their permissions determine the maximal
; blocks, so a byte write leaves the shape of the index unchanged. A
; lookup or byte write descends one index path and one byte-tree path.
; If N bytes are mapped, the number of nodes visited is O(log(N+1)).

; In the logic, ZP and the pair selectors accept every object. The
; guards of their Common Lisp implementations restrict the inputs, so
; the executable branches test the input before calling them.
;
; The low WIDTH bits of VALUE as a natural number.
(defun mem-low-bits (width value)
  (declare (xargs :guard (integerp width)
                  :verify-guards t))
  (let ((x (ifix value)))
    (- x (ash (ash x (- width)) width))))

(local
 (defthm mem-low-bits-guard-result
   (integerp (mem-low-bits width value))
   :hints (("Goal" :in-theory (enable ash)))
   :rule-classes :type-prescription))

; The number of bytes covered by a block of the given height.
(defun mem-span (height)
  (declare (xargs :verify-guards t))
  (ash 1 (nfix height)))

; The canonical byte tree with the given halves.
(defun mem-join-bytes (left right)
  (declare (xargs :verify-guards t))
  (if (or left right)
      (cons left right)
    nil))

; The byte at OFFSET within the byte tree of a block of height HEIGHT.
(defun mem-byte-at (offset height bytes)
  (declare (xargs :guard (integerp offset)
                  :verify-guards t
                  :measure (nfix height)))
  (cond ((not bytes) 0)
        ((mbe :logic (zp height) :exec (not (posp height))) (mem-low-bits 8 bytes))
        (t
         (let ((half (mem-span (1- height))))
           (if (< offset half)
               (mem-byte-at offset (1- height)
                 (mbe :logic (car bytes) :exec (and (consp bytes) (car bytes))))
             (mem-byte-at (- offset half) (1- height)
               (mbe :logic (cdr bytes) :exec (and (consp bytes) (cdr bytes)))))))))

(local
 (defthm mem-byte-at-guard-result
   (integerp (mem-byte-at offset height bytes))
   :hints (("Goal" :induct (mem-byte-at offset height bytes)))
   :rule-classes :type-prescription))

; The byte tree with the byte at OFFSET changed to BYTE.
(defun mem-put-byte (offset height byte bytes)
  (declare (xargs :guard (integerp offset)
                  :verify-guards t
                  :measure (nfix height)))
  (if (mbe :logic (zp height) :exec (not (posp height)))
      (if (equal byte 0) nil byte)
    (let ((half (mem-span (1- height))))
      (if (< offset half)
          (mem-join-bytes (mem-put-byte offset (1- height) byte
                                     (mbe :logic (car bytes)
                                          :exec (and (consp bytes) (car bytes))))
                          (mbe :logic (cdr bytes) :exec (and (consp bytes) (cdr bytes))))
        (mem-join-bytes (mbe :logic (car bytes) :exec (and (consp bytes) (car bytes)))
                        (mem-put-byte (- offset half) (1- height) byte
                                      (mbe :logic (cdr bytes)
                                           :exec (and (consp bytes) (cdr bytes)))))))))

; A block with its first address, height, permission and byte tree.
(defun mem-block (start height perm bytes)
  (declare (xargs :verify-guards t))
  (list* start height perm bytes))

; The first address in BLOCK.
(defun mem-block-start (block)
  (declare (xargs :verify-guards t))
  (nfix (mbe :logic (car block) :exec (and (consp block) (car block)))))

; The height of BLOCK.
(defun mem-block-height (block)
  (declare (xargs :verify-guards t))
  (mbe :logic (cadr block)
       :exec (let ((tail (and (consp block) (cdr block))))
               (and (consp tail) (car tail)))))

; The permission of BLOCK for reading, writing and executing.
(defun mem-block-perm (block)
  (declare (xargs :verify-guards t))
  (mbe :logic (caddr block)
       :exec (let* ((tail (and (consp block) (cdr block)))
                    (tail (and (consp tail) (cdr tail))))
               (and (consp tail) (car tail)))))

; The byte tree of BLOCK.
(defun mem-block-bytes (block)
  (declare (xargs :verify-guards t))
  (mbe :logic (cdddr block)
       :exec (let* ((tail (and (consp block) (cdr block)))
                    (tail (and (consp tail) (cdr tail))))
               (and (consp tail) (cdr tail)))))

; The first address after BLOCK.
(defun mem-block-end (block)
  (declare (xargs :verify-guards t))
  (+ (mem-block-start block) (mem-span (mem-block-height block))))

; The index with BLOCK at the root and two child indices.
(defun mem-index (block left right)
  (declare (xargs :verify-guards t))
  (cons block (cons left right)))

; The block at the root of INDEX.
(defun mem-index-root (index)
  (declare (xargs :verify-guards t))
  (mbe :logic (car index) :exec (and (consp index) (car index))))

; The index of blocks below the root block.
(defun mem-index-left (index)
  (declare (xargs :verify-guards t))
  (mbe :logic (cadr index)
       :exec (let ((tail (and (consp index) (cdr index))))
               (and (consp tail) (car tail)))))

; The index of blocks above the root block.
(defun mem-index-right (index)
  (declare (xargs :verify-guards t))
  (mbe :logic (cddr index)
       :exec (let ((tail (and (consp index) (cdr index))))
               (and (consp tail) (cdr tail)))))

; The block containing ADDR, or NIL when ADDR is unmapped.
(defun mem-block-at (addr index)
  (declare (xargs :guard (integerp addr)
                  :verify-guards t
                  :measure (acl2-count index)))
  (if (atom index)
      nil
    (let ((block (mem-index-root index)))
      (cond ((< addr (mem-block-start block))
             (mem-block-at addr (mem-index-left index)))
            ((< addr (mem-block-end block))
             (and (consp block) block))
            (t
             (mem-block-at addr (mem-index-right index)))))))

; The block with BYTE at ADDR, within its byte tree.
(defun mem-put-in-block (addr byte block)
  (declare (xargs :guard (integerp addr)
                  :verify-guards t))
  (mem-block (mem-block-start block)
             (mem-block-height block)
             (mem-block-perm block)
             (mem-put-byte (- addr (mem-block-start block))
                           (mem-block-height block) byte
                           (mem-block-bytes block))))

; The index with BYTE at ADDR if there is a block containing ADDR.
(defun mem-put-in-index (addr byte index)
  (declare (xargs :guard (integerp addr)
                  :verify-guards t
                  :measure (acl2-count index)))
  (if (atom index)
      index
    (let ((block (mem-index-root index))
          (left (mem-index-left index))
          (right (mem-index-right index)))
      (cond ((< addr (mem-block-start block))
             (mem-index block (mem-put-in-index addr byte left) right))
            ((< addr (mem-block-end block))
             (if (consp block)
                 (mem-index (mem-put-in-block addr byte block) left right)
               index))
            (t
             (mem-index block left (mem-put-in-index addr byte right)))))))

; A memory in which every address is unmapped.
(defun mem-empty ()
  (declare (xargs :verify-guards t))
  nil)

; The byte at ADDR inside a found block, or zero with no block.
(defun mem-byte-in-block (addr block)
  (declare (xargs :guard (integerp addr)
                  :verify-guards t))
  (if block
      (mem-byte-at (- addr (mem-block-start block))
                   (mem-block-height block) (mem-block-bytes block))
    0))

; The byte at ADDR in INDEX, with zero at an unmapped address.
(defun mem-index-byte (addr index)
  (declare (xargs :guard (integerp addr)
                  :verify-guards t))
  (mem-byte-in-block addr (mem-block-at addr index)))

; The byte at ADDR, with zero at an unmapped address.
(defun mem-read-byte (addr mem)
  (declare (xargs :verify-guards t))
  (mem-index-byte (nfix addr) mem))

; The memory with BYTE at ADDR if that address is mapped.
(defun mem-write-byte (addr byte mem)
  (declare (xargs :verify-guards t))
  (mem-put-in-index (nfix addr) (mem-low-bits 8 byte) mem))

; The parts of a block within [LO, HI), in ascending order before TAIL.
(defun mem-clip-block (lo hi start height perm bytes tail)
  (declare (xargs :guard (and (integerp lo) (integerp hi) (integerp start))
                  :verify-guards t
                  :measure (nfix height)))
  (let ((end (+ start (mem-span height))))
    (cond ((or (<= hi start) (<= end lo) (<= hi lo)) tail)
          ((or (and (<= lo start) (<= end hi))
            (mbe :logic (zp height) :exec (not (posp height))))
           (cons (mem-block start height perm bytes) tail))
          (t
           (let* ((child-height (1- height))
                  (middle (+ start (mem-span child-height))))
             (mem-clip-block lo hi start child-height perm
               (mbe :logic (car bytes) :exec (and (consp bytes) (car bytes)))
                             (mem-clip-block lo hi middle child-height
                                             perm
                                               (mbe :logic (cdr bytes)
                                                    :exec (and (consp bytes) (cdr bytes)))
                                             tail)))))))

(local
 (defthm mem-clip-block-guard-result
   (implies (true-listp tail)
            (true-listp (mem-clip-block lo hi start height perm bytes tail)))
   :hints (("Goal" :induct (mem-clip-block lo hi start height perm bytes tail)))))

; The parts of BLOCK retained in the given range, followed by TAIL.
(defun mem-clip-index-block (lo hi block tail)
  (declare (xargs :guard (and (integerp lo) (or (not hi) (integerp hi)))
                  :verify-guards t))
  (mem-clip-block lo (or hi (mem-block-end block))
                  (mem-block-start block) (mem-block-height block)
                  (mem-block-perm block) (mem-block-bytes block) tail))

(local
 (defthm mem-clip-index-block-guard-result
   (implies (true-listp tail)
            (true-listp (mem-clip-index-block lo hi block tail)))))

; The blocks in the given address range in ascending order before TAIL.
; A NIL value for HI leaves the upper end of the range unbounded.
(defun mem-blocks-in-range (lo hi index tail)
  (declare (xargs :guard (and (integerp lo) (or (not hi) (integerp hi)))
                  :verify-guards t
                  :measure (acl2-count index)))
  (if (atom index)
      tail
    (let ((block (mem-index-root index)))
      (mem-blocks-in-range
       lo hi (mem-index-left index)
       (mem-clip-index-block lo hi block
                             (mem-blocks-in-range
                              lo hi (mem-index-right index) tail))))))

(local
 (defthm mem-blocks-in-range-guard-result
   (implies (true-listp tail)
            (true-listp (mem-blocks-in-range lo hi index tail)))
   :hints (("Goal" :induct (mem-blocks-in-range lo hi index tail)))))

; The height of an aligned block large enough to hold LEN bytes.
; WIDTH is 2 raised to HEIGHT.
(defun mem-cover-height (len height width)
  (declare (xargs :guard (and (integerp height) (integerp width))
                  :verify-guards t
                  :measure (nfix (- (nfix len) width))))
  (if (and (posp width) (< width (nfix len)))
      (mem-cover-height len (1+ height) (* 2 width))
    (nfix height)))

(local
 (defthm mem-cover-height-guard-result
   (natp (mem-cover-height len height width))
   :hints (("Goal" :induct (mem-cover-height len height width)))
   :rule-classes :type-prescription))

; The aligned address at or below ADDR for a block of height HEIGHT.
(defun mem-align-down (addr height)
  (declare (xargs :guard (integerp addr)
                  :verify-guards t
                  :guard-hints (("Goal" :in-theory (enable ash expt)))))
  (mbe :logic (ash (ash addr (- height)) height)
       :exec (if (integerp height)
                 (ash (ash addr (- height)) height)
               addr)))

; The blocks for a new area of zero bytes, in ascending order.
(defun mem-zero-blocks (addr len perm)
  (declare (xargs :guard (and (integerp addr) (integerp len))
                  :verify-guards t))
  (let* ((height (mem-cover-height len 0 1))
         (start (mem-align-down addr height))
         (next (+ start (mem-span height)))
         (end (+ addr len)))
    (mem-clip-block addr end start height perm nil
                    (mem-clip-block addr end next height perm nil nil))))

(local
 (defthm mem-zero-blocks-guard-result
   (true-listp (mem-zero-blocks addr len perm))))

; The descending blocks obtained by placing BLOCK after all blocks in
; STACK, combining adjacent halves of the same aligned block.
(defun mem-stack-block (block stack)
  (declare (xargs :verify-guards t
                  :measure (acl2-count stack)
                  :hints (("Goal" :in-theory (disable mem-block-end
                                                      mem-align-down)))))
  (let* ((lower (mbe :logic (car stack) :exec (and (consp stack) (car stack))))
         (start (mem-block-start lower))
         (height (mem-block-height lower))
         (perm (mem-block-perm lower)))
    (if (and (consp stack)
             (equal height (mem-block-height block))
             (equal perm (mem-block-perm block))
             (equal (mem-block-end lower) (mem-block-start block))
             (equal start (mem-align-down start
               (mbe :logic (1+ height) :exec (1+ (fix height))))))
        (mem-stack-block (mem-block
                          start (mbe :logic (1+ height) :exec (1+ (fix height))) perm
                          (mem-join-bytes (mem-block-bytes lower)
                                          (mem-block-bytes block)))
                         (mbe :logic (cdr stack) :exec (and (consp stack) (cdr stack))))
      (cons block stack))))

(local
 (defthm mem-stack-block-guard-result
   (implies (true-listp stack)
            (true-listp (mem-stack-block block stack)))
   :hints (("Goal" :induct (mem-stack-block block stack)))))

; The descending normalized blocks from the ascending list BLOCKS.
(defun mem-normalize-blocks (blocks stack)
  (declare (xargs :verify-guards t))
  (if (atom blocks)
      stack
    (mem-normalize-blocks (cdr blocks) (mem-stack-block (car blocks) stack))))

(local
 (defthm mem-normalize-blocks-guard-result
   (implies (true-listp stack)
            (true-listp (mem-normalize-blocks blocks stack)))
   :hints (("Goal" :induct (mem-normalize-blocks blocks stack)))))

; The left subtree size of a balanced index containing COUNT blocks.
(defun mem-index-half (count)
  (declare (xargs :verify-guards t))
  (ash (nfix count) -1))

(local
 (defthm mem-index-half-natural
   (natp (mem-index-half count))
   :hints (("Goal" :in-theory (enable ash)
                   :use (:instance acl2::floor-bounded-by-/
                                   (acl2::x (* 1/2 (nfix count)))
                                   (acl2::y 1))))
   :rule-classes :type-prescription))

(local
 (defthm mem-index-half-smaller
   (implies (posp count)
            (< (mem-index-half count) count))
   :hints (("Goal" :in-theory (enable ash)
                   :use (:instance acl2::floor-bounded-by-/
                                   (acl2::x (* 1/2 (nfix count)))
                                   (acl2::y 1))))
   :rule-classes :linear))

; A balanced index and the suffix of the descending block list after
; consuming COUNT blocks.
(defun mem-build-index (count blocks)
  (declare (xargs :verify-guards t
                  :measure (nfix count)
                  :hints (("Goal" :in-theory (disable mem-index-half)))))
  (if (mbe :logic (zp count) :exec (not (posp count)))
      (mv nil blocks)
    (let ((half (mem-index-half count)))
      (mv-let (right rest)
        (mem-build-index (- (1- count) half) blocks)
        (mv-let (left rest-after)
          (mem-build-index half (mbe :logic (cdr rest) :exec (and (consp rest) (cdr rest))))
          (mv (mem-index
            (mbe :logic (car rest)
                 :exec (and (consp rest) (car rest))) left right) rest-after))))))

; The ascending blocks after removing LEN bytes and inserting NEW.
(defun mem-splice-blocks (addr len new mem)
  (declare (xargs :guard (and (integerp addr) (integerp len) (true-listp new))
                  :verify-guards t))
  (let ((higher (mem-blocks-in-range (+ addr len) nil mem nil)))
    (mem-blocks-in-range 0 addr mem (append new higher))))

; The memory after removing LEN bytes and inserting ascending NEW blocks.
(defun mem-replace-range (addr len new mem)
  (declare (xargs :guard (and (integerp addr) (integerp len) (true-listp new))
                  :verify-guards t))
  (let ((blocks (mem-normalize-blocks (mem-splice-blocks addr len new mem) nil)))
    (mv-let (index rest)
      (mem-build-index (length blocks) blocks)
      (declare (ignore rest))
      index)))

; The memory with LEN bytes from ADDR mapped as zero with permission PERM.
(defun mem-map (addr len perm mem)
  (declare (xargs :verify-guards t))
  (if (mbe :logic (zp len) :exec (not (posp len)))
      mem
    (let* ((addr (nfix addr))
           (perm (mem-low-bits 3 perm))
           (new (mem-zero-blocks addr len perm)))
      (mem-replace-range addr len new mem))))

; The memory with LEN bytes from ADDR unmapped.
(defun mem-unmap (addr len mem)
  (declare (xargs :verify-guards t))
  (if (mbe :logic (zp len) :exec (not (posp len)))
      mem
    (mem-replace-range (nfix addr) len nil mem)))

; Whether the index has a block intersecting [LO, HI).
(defun mem-index-overlap-p (lo hi index)
  (declare (xargs :guard (and (integerp lo) (integerp hi))
                  :verify-guards t
                  :measure (acl2-count index)))
  (if (atom index)
      nil
    (let ((block (mem-index-root index)))
      (cond ((<= hi (mem-block-start block))
             (mem-index-overlap-p lo hi (mem-index-left index)))
            ((<= (mem-block-end block) lo)
             (mem-index-overlap-p lo hi (mem-index-right index)))
            (t t)))))

; Whether any of the LEN bytes from ADDR are mapped.
(defun mem-overlap-p (addr len mem)
  (declare (xargs :verify-guards t))
  (and (posp len)
       (let ((addr (nfix addr)))
         (mem-index-overlap-p addr (+ addr len) mem))))

; The byte tree for the block after clearing its bytes in [LO, HI).
(defun mem-clear-bytes (lo hi start height bytes)
  (declare (xargs :guard (and (integerp lo) (integerp hi) (integerp start))
                  :verify-guards t
                  :measure (nfix height)))
  (let ((end (+ start (mem-span height))))
    (cond ((or (not bytes) (<= end lo) (<= hi start)) bytes)
          ((or (and (<= lo start) (<= end hi))
            (mbe :logic (zp height) :exec (not (posp height)))) nil)
          (t
           (let* ((child-height (1- height))
                  (middle (+ start (mem-span child-height))))
             (mem-join-bytes
              (mem-clear-bytes lo hi start child-height
                (mbe :logic (car bytes) :exec (and (consp bytes) (car bytes))))
              (mem-clear-bytes lo hi middle child-height
                (mbe :logic (cdr bytes) :exec (and (consp bytes) (cdr bytes))))))))))

; The index after clearing bytes in [LO, HI) without changing mappings.
(defun mem-clear-in-index (lo hi index)
  (declare (xargs :guard (and (integerp lo) (integerp hi))
                  :verify-guards t
                  :measure (acl2-count index)))
  (if (atom index)
      index
    (let* ((block (mem-index-root index))
           (left (mem-index-left index))
           (right (mem-index-right index))
           (start (mem-block-start block))
           (end (mem-block-end block)))
      (cond ((<= hi start)
             (mem-index block (mem-clear-in-index lo hi left) right))
            ((<= end lo)
             (mem-index block left (mem-clear-in-index lo hi right)))
            (t
             (let* ((height (mem-block-height block))
                    (bytes (mem-clear-bytes lo hi start height
                                            (mem-block-bytes block))))
               (mem-index (mem-block start height (mem-block-perm block)
                                     bytes)
                          (if (< lo start)
                              (mem-clear-in-index lo hi left)
                            left)
                          (if (< end hi)
                              (mem-clear-in-index lo hi right)
                            right))))))))

; The memory after clearing the mapped bytes at ADDR through ADDR+LEN-1.
(defun mem-zero (addr len mem)
  (declare (xargs :verify-guards t))
  (if (mbe :logic (zp len) :exec (not (posp len)))
      mem
    (let ((addr (nfix addr)))
      (mem-clear-in-index addr (+ addr len) mem))))

; Whether every permission bit in REQUEST is present in PERM.
(defun mem-permits-p (perm request)
  (declare (xargs :guard (integerp request)
                  :verify-guards t))
  (equal (binary-logand (mem-low-bits 3 perm) request) request))

(local
 (defthm mem-block-end-past-addr
   (implies (mem-block-at addr index)
            (< addr (mem-block-end (mem-block-at addr index))))
   :hints (("Goal" :induct (mem-block-at addr index)
                   :in-theory (disable mem-block-end)))
   :rule-classes :linear))

; Whether the range from ADDR through ADDR+LEN-1 has the given access.
(defun mem-allowed-range-p (addr len perm mem)
  (declare (xargs :guard (and (integerp addr) (integerp perm))
                  :verify-guards t
                  :measure (nfix len)
                  :hints (("Goal" :in-theory (disable mem-block-at
                                                      mem-block-end)))))
  (if (mbe :logic (zp len) :exec (not (posp len)))
      t
    (let ((block (mem-block-at addr mem)))
      (and block
           (mem-permits-p (mem-block-perm block) perm)
           (let ((end (mem-block-end block)))
             (mem-allowed-range-p end (- (+ addr len) end) perm mem))))))

; Whether all LEN bytes from ADDR are mapped with every right in PERM.
(defun mem-allowed-p (addr len perm mem)
  (declare (xargs :verify-guards t))
  (mem-allowed-range-p (nfix addr) len (mem-low-bits 3 perm) mem))

; The bytes from ADDR in reverse order before the bytes in ACC.
(defun mem-read-bytes-reversed (addr n mem acc)
  (declare (xargs :guard (and (integerp addr) (true-listp acc))
                  :verify-guards t
                  :measure (nfix n)))
  (if (mbe :logic (zp n) :exec (not (posp n)))
      acc
    (mem-read-bytes-reversed (1+ addr) (1- n) mem
                             (cons (mem-read-byte addr mem) acc))))

(local
 (defthm mem-read-bytes-reversed-guard-result
   (implies (true-listp acc)
            (true-listp (mem-read-bytes-reversed addr n mem acc)))
   :hints (("Goal" :induct (mem-read-bytes-reversed addr n mem acc)))))

; The list of N bytes in ascending address order beginning at ADDR.
(defun mem-read-bytes (addr n mem)
  (declare (xargs :verify-guards t))
  (revappend (mem-read-bytes-reversed (nfix addr) n mem nil) nil))

; The memory after writing successive bytes of BYTES beginning at ADDR.
(defun mem-write-bytes (addr bytes mem)
  (declare (xargs :verify-guards t))
  (if (atom bytes)
      mem
    (let ((addr (nfix addr)))
      (mem-write-bytes (1+ addr) (cdr bytes)
                       (mem-write-byte addr (car bytes) mem)))))

; The little-endian value of N bytes from ADDR, shifted by SHIFT and
; added to ACC.
(defun mem-read-value (addr n mem shift acc)
  (declare (xargs :guard (and (integerp addr) (integerp shift) (acl2-numberp acc))
                  :verify-guards t
                  :measure (nfix n)))
  (if (mbe :logic (zp n) :exec (not (posp n)))
      acc
    (mem-read-value (1+ addr) (1- n) mem (+ 8 shift)
                    (+ acc (ash (mem-read-byte addr mem) shift)))))

; The little-endian value of N bytes beginning at ADDR.
(defun mem-read (addr n mem)
  (declare (xargs :verify-guards t))
  (mem-read-value (nfix addr) n mem 0 0))

; The memory after writing the N low bytes of X in little-endian order
; beginning at ADDR.
(defun mem-write (addr n x mem)
  (declare (xargs :verify-guards t
                  :measure (nfix n)))
  (if (mbe :logic (zp n) :exec (not (posp n)))
      mem
    (let ((addr (nfix addr)))
      (mem-write (1+ addr) (1- n) (ash (ifix x) -8)
                 (mem-write-byte addr x mem)))))

; Arithmetic and point access.

(local (include-book "arithmetic-5/top" :dir :system))

(local
 (defthm mem-ash-left
   (implies (natp width)
            (equal (ash x width) (* (ifix x) (expt 2 width))))
   :hints (("Goal" :in-theory (enable ash)))))

(local
 (defthm mem-ash-right
   (equal (ash x (- (nfix width))) (logtail width x))
   :hints (("Goal" :in-theory (enable ash logtail)))))

(local
 (defthm mem-low-bits-is-loghead
   (implies (natp width)
            (equal (mem-low-bits width x) (loghead width x)))
   :hints (("Goal" :in-theory (enable loghead logtail mod)))))

(local
 (defthm mem-low-bits-is-byte
   (unsigned-byte-p 8 (mem-low-bits 8 value))
   :hints (("Goal" :in-theory (disable mem-low-bits)))))

(local
 (defthm mem-low-bits-of-byte
   (implies (unsigned-byte-p 8 byte)
            (equal (mem-low-bits 8 byte) byte))
   :hints (("Goal" :in-theory (disable mem-low-bits)))))

(local (in-theory (disable mem-low-bits-is-loghead)))

(local
 (defthm mem-span-positive
   (posp (mem-span height))
   :hints (("Goal" :in-theory (enable mem-span)))
   :rule-classes :type-prescription))

(local
 (defthm mem-span-double
   (implies (posp height)
            (equal (mem-span height) (* 2 (mem-span (1- height)))))
   :hints (("Goal" :in-theory (enable mem-span)
                   :expand ((expt 2 height))))
   :rule-classes nil))

(local
 (defthm mem-span-at-leaf
   (implies (zp height)
            (equal (mem-span height) 1))))

(local
 (defthm mem-join-bytes-components
   (and (equal (car (mem-join-bytes left right)) left)
        (equal (cdr (mem-join-bytes left right)) right))))

(local
 (defthm mem-byte-at-of-nil
   (equal (mem-byte-at offset height nil) 0)))

(local
 (defthm mem-byte-at-type
   (unsigned-byte-p 8 (mem-byte-at offset height bytes))
   :hints (("Goal" :induct (mem-byte-at offset height bytes)
                   :in-theory (disable mem-span mem-low-bits
                                       unsigned-byte-p)))))

(local
 (defthm mem-byte-at-at-internal-node
   (implies (posp height)
            (equal (mem-byte-at offset height bytes)
                   (let ((half (mem-span (1- height))))
                     (if (< offset half)
                         (mem-byte-at offset (1- height) (car bytes))
                       (mem-byte-at (- offset half) (1- height)
                                    (cdr bytes))))))
   :hints (("Goal" :in-theory (disable mem-span mem-low-bits)
                   :expand ((mem-byte-at offset height bytes))))))

(local
 (defthm mem-byte-at-of-put-byte-same
   (implies (unsigned-byte-p 8 byte)
            (equal (mem-byte-at offset height
                                (mem-put-byte offset height byte bytes))
                   byte))
   :hints (("Goal" :induct (mem-put-byte offset height byte bytes)
                   :in-theory (disable mem-span mem-low-bits mem-join-bytes)))))

(local
 (defthm mem-put-byte-components
   (implies (posp height)
            (let ((half (mem-span (1- height))))
              (and (equal (car (mem-put-byte offset height byte bytes))
                          (if (< offset half)
                              (mem-put-byte offset (1- height) byte (car bytes))
                            (car bytes)))
                   (equal (cdr (mem-put-byte offset height byte bytes))
                          (if (< offset half)
                              (cdr bytes)
                            (mem-put-byte (- offset half) (1- height) byte
                                          (cdr bytes)))))))
   :hints (("Goal" :in-theory (disable mem-span mem-join-bytes)
                   :expand ((mem-put-byte offset height byte bytes))))))

; Follow the common halves of the blocks addressed by the two offsets.
(local
 (defun mem-two-offset-induction (read-offset write-offset height bytes)
   (declare (xargs :guard (and (integerp read-offset) (integerp write-offset))
                   :verify-guards t
                   :measure (nfix height)))
   (if (mbe :logic (zp height) :exec (not (posp height)))
       bytes
     (let ((half (mem-span (1- height))))
       (cond ((and (< read-offset half) (< write-offset half))
              (mem-two-offset-induction read-offset write-offset
                                        (1- height)
                                          (mbe :logic (car bytes)
                                               :exec (and (consp bytes) (car bytes)))))
             ((and (<= half read-offset) (<= half write-offset))
              (mem-two-offset-induction (- read-offset half)
                                        (- write-offset half)
                                        (1- height)
                                          (mbe :logic (cdr bytes)
                                               :exec (and (consp bytes) (cdr bytes)))))
             (t bytes))))))

(local
 (defthm mem-byte-at-of-put-byte-other
   (implies (and (natp read-offset)
                 (natp write-offset)
                 (< read-offset (mem-span height))
                 (< write-offset (mem-span height))
                 (not (equal read-offset write-offset)))
            (equal (mem-byte-at read-offset height
                                (mem-put-byte write-offset height byte bytes))
                   (mem-byte-at read-offset height bytes)))
   :hints (("Goal" :induct (mem-two-offset-induction read-offset write-offset
                                                    height bytes)
                   :in-theory (disable mem-span mem-low-bits mem-join-bytes))
           ("Subgoal *1/4" :use (:instance mem-span-double))
           ("Subgoal *1/3" :use (:instance mem-span-double))
           ("Subgoal *1/2" :use (:instance mem-span-double))
           ("Subgoal *1/1" :use (:instance mem-span-double)))))

(local
 (defthm mem-put-byte-of-put-byte-same
   (equal (mem-put-byte offset height byte2 (mem-put-byte offset height
                                                          byte1 bytes))
          (mem-put-byte offset height byte2 bytes))
   :hints (("Goal" :induct (mem-put-byte offset height byte1 bytes)
                   :in-theory (disable mem-span mem-join-bytes)))))

(local
 (defthm mem-block-at-of-node
   (equal (mem-block-at addr (mem-index block left right))
          (cond ((< addr (mem-block-start block)) (mem-block-at addr left))
                ((< addr (mem-block-end block)) (and (consp block) block))
                (t (mem-block-at addr right))))
   :hints (("Goal" :expand ((mem-block-at addr (mem-index block left right)))
                   :in-theory (disable mem-block-start mem-block-end)))))

(local
 (defthm mem-put-in-block-range
   (and (consp (mem-put-in-block addr byte block))
        (equal (mem-block-start (mem-put-in-block addr byte block))
               (mem-block-start block))
        (equal (mem-block-end (mem-put-in-block addr byte block))
               (mem-block-end block))
        (equal (mem-block-height (mem-put-in-block addr byte block))
               (mem-block-height block))
        (equal (mem-block-perm (mem-put-in-block addr byte block))
               (mem-block-perm block)))))

(local
 (defthm mem-block-at-unfold
   (equal (mem-block-at addr mem)
          (if (atom mem)
              nil
            (let ((block (mem-index-root mem)))
              (cond ((< addr (mem-block-start block))
                     (mem-block-at addr (mem-index-left mem)))
                    ((< addr (mem-block-end block))
                     (and (consp block) block))
                    (t (mem-block-at addr (mem-index-right mem)))))))
   :hints (("Goal" :expand ((mem-block-at addr mem))))
   :rule-classes nil))

(local
 (defthm mem-block-layout-of-write
   (let ((after (mem-block-at read-addr (mem-put-in-index addr byte mem)))
         (before (mem-block-at read-addr mem)))
     (and (iff after before)
          (equal (mem-block-start after) (mem-block-start before))
          (equal (mem-block-height after) (mem-block-height before))
          (equal (mem-block-end after) (mem-block-end before))
          (equal (mem-block-perm after) (mem-block-perm before))))
   :hints (("Goal" :induct (mem-put-in-index addr byte mem)
                   :expand ((mem-put-in-index addr byte mem))
                   :in-theory (disable mem-block-at mem-index mem-put-in-block
                                       mem-block-start mem-block-end
                                       mem-block-height mem-block-perm))
           ("Subgoal *1/5" :use (:instance mem-block-at-unfold (addr read-addr)))
           ("Subgoal *1/4" :use (:instance mem-block-at-unfold (addr read-addr)))
           ("Subgoal *1/3" :use (:instance mem-block-at-unfold (addr read-addr)))
           ("Subgoal *1/2" :use (:instance mem-block-at-unfold (addr read-addr)))
           ("Subgoal *1/1" :use (:instance mem-block-at-unfold (addr read-addr))))))

(local
 (defthm mem-block-at-after-write-same
   (equal (mem-block-at addr (mem-put-in-index addr byte mem))
          (let ((block (mem-block-at addr mem)))
            (and block (mem-put-in-block addr byte block))))
   :hints (("Goal" :induct (mem-put-in-index addr byte mem)
                   :expand ((mem-put-in-index addr byte mem))
                   :in-theory (disable mem-block-at mem-index mem-put-in-block
                                       mem-block-start mem-block-end
                                       mem-block-height mem-block-perm
                                       mem-block-layout-of-write))
           ("Subgoal *1/5" :use mem-block-at-unfold)
           ("Subgoal *1/4" :use mem-block-at-unfold)
           ("Subgoal *1/3" :use mem-block-at-unfold)
           ("Subgoal *1/2" :use mem-block-at-unfold)
           ("Subgoal *1/1" :use mem-block-at-unfold))))

(local
 (defthm mem-block-start-of-cons
   (equal (mem-block-start (cons start rest)) (nfix start))))

(local
 (defthm mem-byte-in-block-of-put-other
   (implies (and (consp block)
                 (integerp read-addr)
                 (integerp addr)
                 (<= (mem-block-start block) read-addr)
                 (<= (mem-block-start block) addr)
                 (< read-addr (mem-block-end block))
                 (< addr (mem-block-end block))
                 (not (equal read-addr addr)))
            (equal (mem-byte-in-block read-addr (mem-put-in-block addr byte block))
                   (mem-byte-in-block read-addr block)))
   :hints (("Goal" :in-theory (disable mem-span mem-put-byte
                                       mem-byte-at mem-block-start)))))

(local
 (defthm mem-index-byte-after-write-other
   (implies (and (integerp read-addr)
                 (integerp write-addr)
                 (not (equal read-addr write-addr)))
            (equal (mem-index-byte read-addr (mem-put-in-index write-addr byte mem))
                   (mem-index-byte read-addr mem)))
   :hints (("Goal" :induct (mem-put-in-index write-addr byte mem)
                   :expand ((mem-put-in-index write-addr byte mem))
                   :in-theory (disable mem-span mem-block-start mem-block-end
                                       mem-index mem-put-in-block mem-byte-in-block
                                       mem-block-at mem-block-at-after-write-same
                                       mem-block-layout-of-write))
           ("Subgoal *1/5" :use (:instance mem-block-at-unfold (addr read-addr)))
           ("Subgoal *1/4" :use (:instance mem-block-at-unfold (addr read-addr)))
           ("Subgoal *1/3" :use (:instance mem-block-at-unfold (addr read-addr)))
           ("Subgoal *1/2" :use (:instance mem-block-at-unfold (addr read-addr)))
           ("Subgoal *1/1" :use (:instance mem-block-at-unfold (addr read-addr))))))

; Every byte read from memory is an unsigned eight-bit integer.
(defthm mem-read-byte-type
  (unsigned-byte-p 8 (mem-read-byte addr mem))
  :hints (("Goal" :in-theory (disable mem-block-at mem-low-bits
                                     unsigned-byte-p))))

(local
 (defthm mem-allowed-range-p-empty
   (implies (zp len)
            (mem-allowed-range-p addr len perm mem))
   :hints (("Goal" :expand ((mem-allowed-range-p addr len perm mem))))))

(local
 (defthm mem-allowed-range-p-single-byte
   (implies (integerp addr)
            (iff (mem-allowed-range-p addr 1 perm mem)
                 (let ((block (mem-block-at addr mem)))
                   (and block (mem-permits-p (mem-block-perm block) perm)))))
   :hints (("Goal" :expand ((mem-allowed-range-p addr 1 perm mem))
                   :in-theory (disable mem-allowed-range-p mem-block-at
                                       mem-block-start mem-block-end
                                       mem-permits-p)))))

(local
 (defthm mem-permits-p-zero
   (mem-permits-p perm 0)
   :hints (("Goal" :in-theory (disable mem-low-bits)))))

; A read at the written address returns the low eight bits of BYTE
; when the address is mapped, and zero when it is unmapped.
(defthm mem-read-byte-after-write
  (equal (mem-read-byte addr (mem-write-byte addr byte mem))
         (if (mem-allowed-p addr 1 0 mem) (mem-low-bits 8 byte) 0))
  :hints (("Goal" :in-theory (disable mem-block-at mem-low-bits
                                     mem-put-in-index mem-put-byte
                                     mem-permits-p mem-allowed-range-p
                                     mem-byte-at binary-logand))))

; A write does not affect the byte at any other address.
(defthm mem-read-byte-after-write-other
  (implies (not (equal (nfix read-addr) (nfix write-addr)))
           (equal (mem-read-byte read-addr (mem-write-byte write-addr byte mem))
                  (mem-read-byte read-addr mem)))
  :hints (("Goal" :in-theory (disable mem-index-byte mem-low-bits
                                     mem-put-in-index))))

; Repeated writes to one address keep the last value.
(defthm mem-write-byte-after-write-byte
  (equal (mem-write-byte addr byte2 (mem-write-byte addr byte1 mem))
         (mem-write-byte addr byte2 mem))
  :hints (("Goal" :in-theory (disable mem-low-bits)
                  :induct (mem-put-in-index (nfix addr) (mem-low-bits 8 byte1)
                                            mem))))

(local
 (defthm mem-allowed-range-p-after-put
   (equal (mem-allowed-range-p addr len perm (mem-put-in-index write-addr byte mem))
          (mem-allowed-range-p addr len perm mem))
   :hints (("Goal" :induct (mem-allowed-range-p addr len perm mem)
                   :in-theory (disable mem-block-at mem-block-end
                                       mem-block-perm mem-permits-p
                                       mem-put-in-index)))))

; A byte write leaves permissions and mappedness unchanged.
(defthm mem-allowed-p-after-write-byte
  (equal (mem-allowed-p addr len perm (mem-write-byte write-addr byte mem))
         (mem-allowed-p addr len perm mem))
  :hints (("Goal" :in-theory (disable mem-allowed-range-p mem-put-in-index
                                     mem-low-bits))))

; Writing the low bytes of a number leaves permissions unchanged.
(defthm mem-allowed-p-after-write
  (equal (mem-allowed-p addr len perm (mem-write write-addr n value mem))
         (mem-allowed-p addr len perm mem))
  :hints (("Goal" :induct (mem-write write-addr n value mem)
                  :in-theory (disable mem-allowed-p mem-write-byte))))

; Writing a list of bytes leaves permissions unchanged.
(defthm mem-allowed-p-after-write-bytes
  (equal (mem-allowed-p addr len perm (mem-write-bytes write-addr bytes mem))
         (mem-allowed-p addr len perm mem))
  :hints (("Goal" :induct (mem-write-bytes write-addr bytes mem)
                  :in-theory (disable mem-allowed-p mem-write-byte))))

; A numeric write leaves a byte outside its destination range unchanged.
(defthm mem-read-byte-after-write-outside-range
  (implies (or (< (nfix read-addr) (nfix write-addr))
               (<= (+ (nfix write-addr) (nfix n)) (nfix read-addr)))
           (equal (mem-read-byte read-addr (mem-write write-addr n x mem))
                  (mem-read-byte read-addr mem)))
  :hints (("Goal" :induct (mem-write write-addr n x mem)
                  :in-theory (disable mem-read-byte mem-write-byte ash))))

(local
 (defthm mem-read-value-after-disjoint-write
   (implies (and (natp read-addr)
                 (or (<= (+ read-addr (nfix read-n)) (nfix write-addr))
                     (<= (+ (nfix write-addr) (nfix write-n)) read-addr)))
            (equal (mem-read-value read-addr read-n
                                   (mem-write write-addr write-n x mem)
                                   shift acc)
                   (mem-read-value read-addr read-n mem shift acc)))
   :hints (("Goal" :induct (mem-read-value read-addr read-n mem shift acc)
                   :in-theory (disable mem-read-byte mem-write ash)))))

; A little-endian read from a disjoint range is unchanged by the write.
(defthm mem-read-after-disjoint-write
  (implies (or (<= (+ (nfix read-addr) (nfix read-n)) (nfix write-addr))
               (<= (+ (nfix write-addr) (nfix write-n)) (nfix read-addr)))
           (equal (mem-read read-addr read-n (mem-write write-addr write-n x mem))
                  (mem-read read-addr read-n mem)))
  :hints (("Goal" :in-theory (disable mem-read-value mem-write))))

; A list write leaves a byte outside its destination range unchanged.
(defthm mem-read-byte-after-write-bytes-outside-range
  (implies (or (< (nfix read-addr) (nfix write-addr))
               (<= (+ (nfix write-addr) (len bytes)) (nfix read-addr)))
           (equal (mem-read-byte read-addr (mem-write-bytes write-addr bytes mem))
                  (mem-read-byte read-addr mem)))
  :hints (("Goal" :induct (mem-write-bytes write-addr bytes mem)
                  :in-theory (disable mem-read-byte mem-write-byte))))

(local
 (defthm mem-read-bytes-reversed-after-disjoint-write
   (implies (and (natp read-addr)
                 (or (<= (+ read-addr (nfix n)) (nfix write-addr))
                     (<= (+ (nfix write-addr) (len bytes)) read-addr)))
            (equal (mem-read-bytes-reversed
                    read-addr n (mem-write-bytes write-addr bytes mem) acc)
                   (mem-read-bytes-reversed read-addr n mem acc)))
   :hints (("Goal" :induct (mem-read-bytes-reversed read-addr n mem acc)
                   :in-theory (disable mem-read-byte mem-write-bytes)))))

; A list read from a disjoint range is unchanged by the write.
(defthm mem-read-bytes-after-disjoint-write-bytes
  (implies (or (<= (+ (nfix read-addr) (nfix n)) (nfix write-addr))
               (<= (+ (nfix write-addr) (len bytes)) (nfix read-addr)))
           (equal (mem-read-bytes read-addr n
                                  (mem-write-bytes write-addr bytes mem))
                  (mem-read-bytes read-addr n mem)))
  :hints (("Goal" :in-theory (disable mem-read-bytes-reversed mem-write-bytes))))

(local
 (defthm mem-block-end-positive
   (posp (mem-block-end block))
   :hints (("Goal" :in-theory (disable mem-span mem-block-start)))
   :rule-classes :type-prescription))

; A block with natural height, valid permission, and addresses in
; the given bounds. A NIL upper bound leaves the range unbounded.
(defun mem-block-in-bounds-p (block lo hi)
  (declare (xargs :guard (and (integerp lo) (or (not hi) (integerp hi)))
                  :verify-guards t))
  (let ((perm (mem-block-perm block)))
    (and (consp block)
         (natp (mem-block-height block))
         (natp perm)
         (< perm 8)
         (<= lo (mem-block-start block))
         (or (not hi) (<= (mem-block-end block) hi)))))

; Whether index nodes are in order and have nonoverlapping address
; ranges inside the given bounds.
(defun mem-index-in-bounds-p (index lo hi)
  (declare (xargs :guard (and (integerp lo) (or (not hi) (integerp hi)))
                  :verify-guards t
                  :measure (acl2-count index)))
  (if (atom index)
      (equal index nil)
    (let ((block (mem-index-root index)))
      (and (consp (cdr index))
           (mem-block-in-bounds-p block lo hi)
           (mem-index-in-bounds-p (mem-index-left index)
                                  lo (mem-block-start block))
           (mem-index-in-bounds-p (mem-index-right index)
                                  (mem-block-end block) hi)))))

; Whether a memory index contains well-ordered, nonoverlapping blocks.
(defun mem-ordered-p (mem)
  (declare (xargs :verify-guards t))
  (mem-index-in-bounds-p mem 0 nil))

; Check an ascending sequence of nonoverlapping blocks within the bounds.
(local
 (defun mem-ascending-p (blocks lo hi)
   (declare (xargs :guard (and (integerp lo) (or (not hi) (integerp hi)))
                   :verify-guards t))
   (if (atom blocks)
       (equal blocks nil)
     (and (mem-block-in-bounds-p (car blocks) lo hi)
          (mem-ascending-p (cdr blocks) (mem-block-end (car blocks)) hi)))))

; Check a descending sequence of nonoverlapping blocks within the bounds.
(local
 (defun mem-descending-p (blocks lo hi)
   (declare (xargs :guard (and (integerp lo) (or (not hi) (integerp hi)))
                   :verify-guards t))
   (if (atom blocks)
       (equal blocks nil)
     (and (mem-block-in-bounds-p (car blocks) lo hi)
          (mem-descending-p (cdr blocks) lo (mem-block-start (car blocks)))))))

; Read the byte when BYTEP is true, or the permission mask plus one
; otherwise. Either observation is zero outside the block.
(local
 (defun mem-block-observation (addr bytep block)
   (declare (xargs :guard (integerp addr)
                   :verify-guards t))
   (cond ((or (< addr (mem-block-start block)) (<= (mem-block-end block) addr))
          0)
         (bytep (mem-byte-in-block addr block))
         (t (1+ (ifix (mem-block-perm block)))))))

; Sum the observations of ADDR in a list of blocks.
(local
 (defun mem-list-observation (addr bytep blocks)
   (declare (xargs :guard (integerp addr)
                   :verify-guards t))
   (if (atom blocks)
       0
     (+ (mem-block-observation addr bytep (car blocks))
        (mem-list-observation addr bytep (cdr blocks))))))

; Sum the observations of ADDR in the blocks of an index.
(local
 (defun mem-index-observation (addr bytep index)
   (declare (xargs :guard (integerp addr)
                   :verify-guards t
                   :measure (acl2-count index)))
   (if (atom index)
       0
     (+ (mem-block-observation addr bytep (mem-index-root index))
        (mem-index-observation addr bytep (mem-index-left index))
        (mem-index-observation addr bytep (mem-index-right index))))))

(local
 (defthm mem-list-observation-of-append
   (equal (mem-list-observation addr bytep (append x y))
          (+ (mem-list-observation addr bytep x)
             (mem-list-observation addr bytep y)))
   :hints (("Goal" :induct (append x y)
                   :in-theory (disable mem-block-observation)))))

(local
 (defthm mem-list-observation-of-clip-block
   (implies (and (natp start) (integerp addr) (integerp lo) (integerp hi))
            (equal (mem-list-observation
                    addr bytep (mem-clip-block lo hi start height perm bytes tail))
                   (+ (mem-list-observation addr bytep tail)
                      (if (and (<= lo addr) (< addr hi))
                          (mem-block-observation
                           addr bytep (mem-block start height perm bytes))
                        0))))
   :hints (("Goal" :induct (mem-clip-block lo hi start height perm bytes tail)
                   :in-theory (disable mem-span mem-byte-at))
           ("Subgoal *1/1" :use (:instance mem-span-double))
           ("Subgoal *1/2" :use (:instance mem-span-double))
           ("Subgoal *1/3" :use (:instance mem-span-double)))))

(local
 (defthm mem-block-observation-outside
   (implies (or (< addr (mem-block-start block))
                (<= (mem-block-end block) addr))
            (equal (mem-block-observation addr bytep block) 0))))

(local
 (defthm mem-block-observation-of-fields
   (equal (mem-block-observation
           addr bytep (mem-block (mem-block-start block)
                                 (mem-block-height block)
                                 (mem-block-perm block)
                                 (mem-block-bytes block)))
          (mem-block-observation addr bytep block))
   :hints (("Goal" :in-theory (disable mem-span mem-byte-at)))))

(local
 (defthm mem-list-observation-of-blocks-in-range
   (implies (and (integerp addr) (integerp lo) (or (not hi) (integerp hi)))
            (equal (mem-list-observation
                    addr bytep (mem-blocks-in-range lo hi mem tail))
                   (+ (mem-list-observation addr bytep tail)
                      (if (and (<= lo addr) (or (not hi) (< addr hi)))
                          (mem-index-observation addr bytep mem)
                        0))))
   :hints (("Goal" :induct (mem-blocks-in-range lo hi mem tail)
                   :in-theory (disable mem-clip-block mem-span mem-block
                                       mem-block-start mem-block-height
                                       mem-block-perm mem-block-bytes
                                       mem-block-observation
                                       mem-block-end)))))

(local
 (defthm mem-block-observation-of-buddies
   (implies (and (natp start) (natp height) (integerp addr))
            (equal
             (mem-block-observation addr bytep
                                    (mem-block start (1+ height) perm
                                               (mem-join-bytes left right)))
             (+ (mem-block-observation addr bytep
                                       (mem-block start height perm left))
                (mem-block-observation
                 addr bytep (mem-block (+ start (mem-span height))
                                       height perm right)))))
   :hints (("Goal" :in-theory (disable mem-span mem-join-bytes mem-byte-at)
                   :use (:instance mem-span-double (height (1+ height)))))))

(local
 (defthm mem-build-index-rest-length
   (implies (<= (nfix count) (len blocks))
            (equal (len (mv-nth 1 (mem-build-index count blocks)))
                   (- (len blocks) (nfix count))))
   :hints (("Goal" :induct (mem-build-index count blocks)
                   :in-theory (disable mem-index-half)))))

(local
 (defthm mem-build-index-rest-consp
   (implies (< (nfix count) (len blocks))
            (consp (mv-nth 1 (mem-build-index count blocks))))
   :hints (("Goal" :use (:instance mem-build-index-rest-length)
                   :in-theory (disable mem-build-index-rest-length
                                       mem-build-index)))))

(local
 (defthm mem-len-cdr
   (implies (consp blocks)
            (equal (len (cdr blocks)) (1- (len blocks))))))

(local
 (defthm mem-build-index-conserves-observation
   (implies (<= (nfix count) (len blocks))
            (equal (+ (mem-index-observation
                       addr bytep (mv-nth 0 (mem-build-index count blocks)))
                      (mem-list-observation
                       addr bytep (mv-nth 1 (mem-build-index count blocks))))
                   (mem-list-observation addr bytep blocks)))
   :hints (("Goal" :induct (mem-build-index count blocks)
                   :in-theory (disable mem-index-half mem-block-observation)))))

(local
 (defthm mem-block-list-order-of-atom
   (implies (atom blocks)
            (and (equal (mem-ascending-p blocks lo hi) (equal blocks nil))
                 (equal (mem-descending-p blocks lo hi) (equal blocks nil))))))

(local
 (defthm mem-ascending-p-weaken-lower
   (implies (and (mem-ascending-p blocks lo hi) (<= lower lo))
            (mem-ascending-p blocks lower hi))
   :hints (("Goal" :expand ((mem-ascending-p blocks lo hi)
                            (mem-ascending-p blocks lower hi))))))

(local
 (defthm mem-ascending-p-weaken-upper
   (implies (and (mem-ascending-p blocks lo hi)
                 (or (not upper) (and hi (<= hi upper))))
            (mem-ascending-p blocks lo upper))
   :hints (("Goal" :induct (mem-ascending-p blocks lo hi)
                   :expand ((:free (changed-lo changed-hi)
                             (mem-ascending-p blocks changed-lo changed-hi)))
                   :in-theory (disable (:definition mem-ascending-p)
                                       mem-block-start mem-block-end)))))

(local
 (defthm mem-descending-p-weaken-upper
   (implies (and (mem-descending-p blocks lo hi)
                 (or (not upper) (and hi (<= hi upper))))
            (mem-descending-p blocks lo upper))
   :hints (("Goal" :expand ((mem-descending-p blocks lo hi)
                            (mem-descending-p blocks lo upper))))))

(local
 (defthm mem-descending-p-weaken-lower
   (implies (and (mem-descending-p blocks lo hi) (<= lower lo))
            (mem-descending-p blocks lower hi))
   :hints (("Goal" :induct (mem-descending-p blocks lo hi)
                   :expand ((:free (changed-lo changed-hi)
                             (mem-descending-p blocks changed-lo changed-hi)))
                   :in-theory (disable (:definition mem-descending-p)
                                       mem-block-start mem-block-end)))))

(local
 (defthm mem-ascending-p-of-append
   (implies (and (mem-ascending-p x lo split)
                 (mem-ascending-p y split hi)
                 (natp lo) (natp split) (<= lo split)
                 (or (not hi) (and (natp hi) (<= split hi))))
            (mem-ascending-p (append x y) lo hi))
   :hints (("Goal" :induct (mem-ascending-p x lo split)
                   :in-theory (disable mem-block-end)))))

(local
 (defthm mem-clip-block-no-intersection
   (implies (or (<= hi start)
                (<= (+ start (mem-span height)) lo)
                (<= hi lo))
            (equal (mem-clip-block lo hi start height perm bytes tail)
                   tail))
   :hints (("Goal" :expand ((mem-clip-block lo hi start height perm bytes tail))
                   :in-theory (disable mem-span)))))

(local
 (defthm mem-clip-block-keeps-whole-block
   (implies (and (natp start) (natp lo) (natp hi)
                 (<= lo start)
                 (<= (+ start (mem-span height)) hi))
            (equal (mem-clip-block lo hi start height perm bytes tail)
                   (cons (mem-block start height perm bytes) tail)))
   :hints (("Goal" :expand ((mem-clip-block lo hi start height perm bytes tail))
                   :in-theory (disable mem-span)))))

(local
 (defthm mem-block-end-after-start
   (< (mem-block-start block) (mem-block-end block))
   :hints (("Goal" :in-theory (disable mem-span mem-block-start)))
   :rule-classes :linear))

(local
 (defthm mem-span-successor
   (implies (natp height)
            (equal (mem-span (1+ height)) (* 2 (mem-span height))))
   :hints (("Goal" :in-theory (disable mem-span)
                   :use (:instance mem-span-double (height (1+ height)))))))

(local
 (defthm mem-block-fields-of-block
   (and (equal (mem-block-start (mem-block start height perm bytes))
               (nfix start))
        (equal (mem-block-height (mem-block start height perm bytes)) height)
        (equal (mem-block-perm (mem-block start height perm bytes)) perm)
        (equal (mem-block-bytes (mem-block start height perm bytes)) bytes)
        (equal (mem-block-end (mem-block start height perm bytes))
               (+ (nfix start) (mem-span height))))))

(local
 (defthm mem-stack-block-order
   (implies (and (mem-block-in-bounds-p block lo nil)
                 (mem-descending-p stack lo (mem-block-start block)))
            (mem-descending-p (mem-stack-block block stack)
                              lo (mem-block-end block)))
   :hints (("Goal" :induct (mem-stack-block block stack)
                   :in-theory (disable mem-block mem-block-start
                                       mem-span mem-align-down)))))

(local
 (defthm mem-stack-block-observation
   (implies (and (mem-block-in-bounds-p block lo nil)
                 (mem-descending-p stack lo (mem-block-start block))
                 (integerp addr))
            (equal (mem-list-observation addr bytep (mem-stack-block block stack))
                   (+ (mem-block-observation addr bytep block)
                      (mem-list-observation addr bytep stack))))
   :hints (("Goal" :induct (mem-stack-block block stack)
                   :in-theory (disable mem-block mem-block-start
                                       mem-block-height mem-block-perm
                                       mem-block-bytes
                                       mem-span mem-align-down mem-join-bytes
                                       mem-block-observation)))))

(local
 (defthm mem-normalize-blocks-invariant
   (implies (and (consp blocks)
                 (mem-ascending-p blocks lo hi)
                 (mem-descending-p stack lo (mem-block-start (car blocks))))
            (and (mem-ascending-p (cdr blocks) lo hi)
                 (mem-descending-p
                  (mem-stack-block (car blocks) stack) lo
                  (if (consp (cdr blocks))
                      (mem-block-start (cadr blocks))
                    hi))))
   :hints
   (("Goal"
     :in-theory (disable mem-stack-block mem-block-start mem-block-end)
     :expand ((mem-ascending-p blocks lo hi)
              (mem-ascending-p (cdr blocks) (mem-block-end (car blocks)) hi))
     :use ((:instance mem-ascending-p-weaken-lower
                      (blocks (cdr blocks)) (lo (mem-block-end (car blocks)))
                      (lower lo))
           (:instance mem-stack-block-order (block (car blocks)))
           (:instance mem-descending-p-weaken-upper
                      (blocks (mem-stack-block (car blocks) stack))
                      (hi (mem-block-end (car blocks)))
                      (upper (if (consp (cdr blocks))
                                 (mem-block-start (cadr blocks))
                               hi))))))))

(local
 (defthm mem-normalize-blocks-order
   (implies (and (mem-ascending-p blocks lo hi)
                 (mem-descending-p stack lo
                                   (if (consp blocks)
                                       (mem-block-start (car blocks))
                                     hi)))
            (mem-descending-p (mem-normalize-blocks blocks stack) lo hi))
   :hints (("Goal" :induct (mem-normalize-blocks blocks stack)
                   :in-theory (disable mem-stack-block mem-block-start
                                       mem-block-end))
           ("Subgoal *1/2" :use (:instance mem-normalize-blocks-invariant)))))

(local
 (defthm mem-normalize-blocks-observation
   (implies (and (mem-ascending-p blocks lo hi)
                 (mem-descending-p stack lo
                                   (if (consp blocks)
                                       (mem-block-start (car blocks))
                                     hi))
                 (integerp addr))
            (equal (mem-list-observation addr bytep
                                         (mem-normalize-blocks blocks stack))
                   (+ (mem-list-observation addr bytep blocks)
                      (mem-list-observation addr bytep stack))))
   :hints (("Goal" :induct (mem-normalize-blocks blocks stack)
                   :in-theory (disable mem-stack-block mem-block-start
                                       mem-block-end mem-block-observation))
           ("Subgoal *1/2"
            :use ((:instance mem-normalize-blocks-invariant)
                  (:instance mem-stack-block-observation (block (car blocks))))
            :expand ((mem-ascending-p blocks lo hi))))))

(local
 (defthm mem-clip-block-appends
   (equal (mem-clip-block lo hi start height perm bytes (append x y))
          (append (mem-clip-block lo hi start height perm bytes x) y))
   :hints (("Goal" :induct (mem-clip-block lo hi start height perm bytes x)
                   :in-theory (disable mem-span)))))

(local
 (defthm mem-blocks-in-range-appends
   (equal (mem-blocks-in-range lo hi index (append x y))
          (append (mem-blocks-in-range lo hi index x) y))
   :hints (("Goal" :induct (mem-blocks-in-range lo hi index x)
                   :in-theory (disable mem-clip-block mem-block-end)))))

; Induction on the two contiguous halves of a block.
(local
 (defun mem-block-halves-induction (start height bytes)
   (declare (xargs :guard (integerp start)
                   :verify-guards t
                   :measure (nfix height)))
   (if (mbe :logic (zp height) :exec (not (posp height)))
       (cons start bytes)
     (let* ((child (1- height))
            (middle (+ start (mem-span child))))
       (cons (mem-block-halves-induction start child
         (mbe :logic (car bytes) :exec (and (consp bytes) (car bytes))))
             (mem-block-halves-induction middle child
               (mbe :logic (cdr bytes) :exec (and (consp bytes) (cdr bytes)))))))))

(local
 (defthm mem-clipped-block-fills-its-own-bounds
   (implies (and (natp start) (natp height) (natp perm) (< perm 8)
                 (natp lo) (natp hi))
            (mem-ascending-p (mem-clip-block lo hi start height perm bytes nil)
                             start (+ start (mem-span height))))
   :hints
   (("Goal"
     :induct (mem-block-halves-induction start height bytes)
     :expand ((mem-clip-block lo hi start height perm bytes nil))
     :in-theory (disable mem-clip-block mem-span))
    ("Subgoal *1/2"
     :do-not-induct t
     :in-theory (disable mem-clip-block-appends)
     :use
     ((:instance mem-span-double)
      (:instance mem-clip-block-appends
                 (height (1- height)) (bytes (car bytes))
                 (x nil)
                 (y (mem-clip-block lo hi (+ start (mem-span (1- height)))
                                    (1- height) perm (cdr bytes) nil)))
      (:instance mem-ascending-p-of-append
                 (x (mem-clip-block lo hi start
                                    (1- height) perm (car bytes) nil))
                 (y (mem-clip-block lo hi (+ start (mem-span (1- height)))
                                    (1- height) perm (cdr bytes) nil))
                 (lo start) (split (+ start (mem-span (1- height))))
                 (hi (+ start (mem-span height))))))
    ("Subgoal *1/1"
     :expand ((mem-clip-block lo hi start 0 perm bytes nil))))))

(local
 (defthm mem-clip-index-block-appends
   (equal (mem-clip-index-block lo hi block (append x y))
          (append (mem-clip-index-block lo hi block x) y))
   :hints (("Goal" :in-theory (disable mem-clip-block)))))

(local
 (defthm mem-retained-index-node
   (implies
    (consp index)
    (equal
     (mem-blocks-in-range lo hi index nil)
     (append (mem-blocks-in-range lo hi (mem-index-left index) nil)
             (append
              (mem-clip-index-block lo hi (mem-index-root index) nil)
              (mem-blocks-in-range lo hi (mem-index-right index) nil)))))
   :hints
   (("Goal"
     :expand ((mem-blocks-in-range lo hi index nil))
     :in-theory (disable mem-clip-index-block mem-blocks-in-range
                         mem-clip-index-block-appends mem-blocks-in-range-appends)
     :use
     ((:instance mem-blocks-in-range-appends
                 (index (mem-index-left index)) (x nil)
                 (y (mem-clip-index-block
                     lo hi (mem-index-root index)
                     (mem-blocks-in-range lo hi (mem-index-right index) nil))))
      (:instance mem-clip-index-block-appends
                 (block (mem-index-root index)) (x nil)
                 (y (mem-blocks-in-range lo hi (mem-index-right index) nil))))))
   :rule-classes nil))

(local
 (defthm mem-clip-index-block-in-its-bounds
   (implies (and (mem-block-in-bounds-p block lower upper)
                 (natp lo) (or (not hi) (natp hi)))
            (mem-ascending-p (mem-clip-index-block lo hi block nil)
                             (mem-block-start block) (mem-block-end block)))
   :hints (("Goal" :in-theory (disable mem-clip-block mem-block-start mem-span)))))

(local
 (defthm mem-blocks-in-range-of-atom
   (implies (atom index)
            (equal (mem-blocks-in-range lo hi index tail) tail))))

(local
 (defthm mem-ascending-p-of-retained-index-blocks
   (implies (and (natp lo) (or (not hi) (natp hi))
                 (natp lower) (or (not upper) (natp upper))
                 (mem-index-in-bounds-p index lower upper))
            (mem-ascending-p (mem-blocks-in-range lo hi index nil) lower upper))
   :hints
   (("Goal"
     :induct (mem-index-in-bounds-p index lower upper)
     :expand ((:free (upper) (mem-index-in-bounds-p index lower upper)))
     :in-theory (disable mem-clip-index-block mem-blocks-in-range
                         mem-block-start mem-block-end mem-span))
    ("Subgoal *1/2"
     :use
     ((:instance mem-retained-index-node)
      (:instance mem-clip-index-block-in-its-bounds
                 (block (mem-index-root index)))
      (:instance mem-ascending-p-of-append
                 (x (mem-clip-index-block lo hi (mem-index-root index) nil))
                 (y (mem-blocks-in-range lo hi (mem-index-right index) nil))
                 (lo (mem-block-start (mem-index-root index)))
                 (split (mem-block-end (mem-index-root index)))
                 (hi upper))
      (:instance mem-ascending-p-of-append
                 (x (mem-blocks-in-range lo hi (mem-index-left index) nil))
                 (y (append (mem-clip-index-block lo hi (mem-index-root index) nil)
                            (mem-blocks-in-range lo hi (mem-index-right index) nil)))
                 (lo lower) (split (mem-block-start (mem-index-root index)))
                 (hi upper))))
    ("Subgoal *1/1"
     :expand ((:free (hi) (mem-blocks-in-range lo hi index nil)))))))

; Whether every block in the list fits the given address bounds.
(local
 (defun mem-list-in-bounds-p (blocks lo hi)
   (declare (xargs :guard (and (integerp lo) (or (not hi) (integerp hi)))
                   :verify-guards t))
   (if (atom blocks)
       (equal blocks nil)
     (and (mem-block-in-bounds-p (car blocks) lo hi)
          (mem-list-in-bounds-p (cdr blocks) lo hi)))))

(local
 (defthm mem-list-in-bounds-p-of-clip-block
   (implies (and (natp start) (natp height) (natp perm) (< perm 8)
                 (natp lo) (natp hi) (<= lower lo)
                 (or (not upper) (<= hi upper))
                 (mem-list-in-bounds-p tail lower upper))
            (mem-list-in-bounds-p
             (mem-clip-block lo hi start height perm bytes tail) lower upper))
   :hints (("Goal" :induct (mem-clip-block lo hi start height perm bytes tail)
                   :in-theory (disable mem-span)))))

(local
 (defthm mem-index-in-bounds-weaken-lower
   (implies (and (mem-index-in-bounds-p index lo hi)
                 (<= lower lo))
            (mem-index-in-bounds-p index lower hi))
   :hints (("Goal" :induct (mem-index-in-bounds-p index lo hi)
                   :expand ((mem-index-in-bounds-p index lo hi)
                            (mem-index-in-bounds-p index lower hi))
                   :in-theory (disable mem-block-start mem-block-end)))))

(local
 (defthm mem-index-in-bounds-weaken-upper
   (implies (and (mem-index-in-bounds-p index lo hi)
                 (or (not upper) (and hi (<= hi upper))))
            (mem-index-in-bounds-p index lo upper))
   :hints (("Goal" :induct (mem-index-in-bounds-p index lo hi)
                   :expand ((:free (hi)
                              (mem-index-in-bounds-p index lo hi)))
                   :in-theory (disable mem-block-start mem-block-end)))))

(local
 (defthm mem-list-in-bounds-p-of-blocks-in-range
   (implies (and (mem-index-in-bounds-p index index-lo index-hi)
                 (natp lo) (or (not hi) (natp hi))
                 (mem-list-in-bounds-p tail lo hi))
            (mem-list-in-bounds-p (mem-blocks-in-range lo hi index tail) lo hi))
   :hints (("Goal" :induct (mem-blocks-in-range lo hi index tail)
                   :expand ((mem-index-in-bounds-p index index-lo index-hi))
                   :in-theory (disable mem-clip-block mem-span
                                       mem-block-start mem-block-end))
           ("Subgoal *1/2"
            :use ((:instance mem-index-in-bounds-weaken-upper
                             (index (mem-index-left index)) (lo index-lo)
                             (hi (mem-block-start (mem-index-root index)))
                             (upper index-hi))
                  (:instance mem-index-in-bounds-weaken-lower
                             (index (mem-index-right index))
                             (lo (mem-block-end (mem-index-root index)))
                             (hi index-hi) (lower index-lo)))))))

(local
 (defthm mem-ascending-p-strengthen-lower
   (implies (and (mem-ascending-p blocks lo hi)
                 (mem-list-in-bounds-p blocks lower upper))
            (mem-ascending-p blocks lower hi))
   :hints (("Goal" :expand ((mem-ascending-p blocks lo hi)
                            (mem-list-in-bounds-p blocks lower upper)
                            (mem-ascending-p blocks lower hi))))))

(local
 (defthm mem-ascending-p-strengthen-upper
   (implies (and (mem-ascending-p blocks lo hi)
                 (mem-list-in-bounds-p blocks lower upper))
            (mem-ascending-p blocks lo upper))
   :hints (("Goal" :induct (mem-ascending-p blocks lo hi)
                   :in-theory (disable mem-block-end)))))

(local
 (defthm mem-ascending-p-of-blocks-in-range
   (implies (and (mem-ordered-p index)
                 (natp lo) (or (not hi) (natp hi)))
            (mem-ascending-p (mem-blocks-in-range lo hi index nil) lo hi))
   :hints
   (("Goal"
     :in-theory (disable mem-blocks-in-range mem-index-in-bounds-p)
     :use ((:instance mem-ascending-p-of-retained-index-blocks
                      (lower 0) (upper nil))
           (:instance mem-list-in-bounds-p-of-blocks-in-range
                      (tail nil) (index-lo 0) (index-hi nil))
           (:instance mem-ascending-p-strengthen-lower
                      (blocks (mem-blocks-in-range lo hi index nil))
                      (lo 0) (hi nil) (lower lo) (upper hi))
           (:instance mem-ascending-p-strengthen-upper
                      (blocks (mem-blocks-in-range lo hi index nil))
                      (lo lo) (hi nil) (lower lo) (upper hi)))))))

; The partitions and bounds used by induction on a balanced index.
(local
 (defun mem-build-order-induction (count blocks hi)
   (declare (xargs :verify-guards t
                   :measure (nfix count)
                   :hints (("Goal" :in-theory (disable mem-index-half)))))
   (if (mbe :logic (zp count) :exec (not (posp count)))
       (cons hi blocks)
     (let* ((half (mem-index-half count))
            (right-count (- (1- count) half)))
       (mv-let (index rest)
         (mem-build-index right-count blocks)
         (declare (ignore index))
         (cons (mem-build-order-induction right-count blocks hi)
               (mem-build-order-induction
                half
                  (mbe :logic (cdr rest)
                       :exec (and (consp rest) (cdr rest)))
                (mem-block-start
                 (mbe :logic (car rest)
                      :exec (and (consp rest) (car rest)))))))))))

(local
 (defthm mem-index-in-bounds-p-of-node
   (equal (mem-index-in-bounds-p (mem-index block left right) lo hi)
          (and (mem-block-in-bounds-p block lo hi)
               (mem-index-in-bounds-p left lo (mem-block-start block))
               (mem-index-in-bounds-p right (mem-block-end block) hi)))
   :hints (("Goal" :in-theory (disable mem-block-in-bounds-p
                                       mem-block-start mem-block-end)
                   :expand ((mem-index-in-bounds-p
                             (mem-index block left right) lo hi))))))

(local
 (defthm mem-descending-p-head-and-tail
   (implies (and (consp blocks) (mem-descending-p blocks lo hi))
            (and (mem-block-in-bounds-p (car blocks) lo hi)
                 (mem-descending-p (cdr blocks) lo (mem-block-start (car blocks)))))
   :rule-classes nil))

(local
 (defthm mem-build-index-join-order
   (let* ((block (car rest))
          (start (mem-block-start block))
          (end (mem-block-end block))
          (lower (if (consp suffix) (mem-block-end (car suffix)) lo)))
     (implies
      (and (consp rest)
           (mem-descending-p rest lo hi)
           (mem-index-in-bounds-p right end hi)
           (mem-descending-p suffix lo start)
           (mem-index-in-bounds-p left lower start))
      (and (mem-descending-p suffix lo hi)
           (mem-index-in-bounds-p (mem-index block left right) lower hi))))
   :hints
   (("Goal"
     :in-theory (disable mem-descending-p mem-index-in-bounds-p mem-index
                         mem-block-start mem-block-end)
     :use
     ((:instance mem-descending-p-head-and-tail (blocks rest))
      (:instance mem-descending-p-head-and-tail
                 (blocks suffix) (hi (mem-block-start (car rest))))
      (:instance mem-descending-p-weaken-upper
                 (blocks suffix) (hi (mem-block-start (car rest))) (upper hi)))))
   :rule-classes nil))

(local
 (defthm mem-build-index-order
   (implies
    (and (<= (nfix count) (len blocks))
         (mem-descending-p blocks lo hi))
    (mv-let (index suffix)
      (mem-build-index count blocks)
      (and (mem-descending-p suffix lo hi)
           (mem-index-in-bounds-p
            index (if (consp suffix) (mem-block-end (car suffix)) lo) hi))))
   :hints
   (("Goal"
     :induct (mem-build-order-induction count blocks hi)
     :expand ((mem-build-index count blocks))
     :in-theory (disable mem-index-half mem-index
                         mem-build-index mem-descending-p mem-index-in-bounds-p
                         mem-block-in-bounds-p mem-block-start mem-block-end))
    ("Subgoal *1/2"
     :do-not-induct t
     :use
     ((:instance mem-build-index-rest-consp
                 (count (- (1- count) (mem-index-half count))))
      (:instance mem-descending-p-head-and-tail
                 (blocks (mv-nth 1
                           (mem-build-index (- (1- count) (mem-index-half count))
                                            blocks))))
      (:instance mem-build-index-join-order
                 (rest (mv-nth 1
                         (mem-build-index (- (1- count) (mem-index-half count))
                                          blocks)))
                 (right (mv-nth 0
                          (mem-build-index (- (1- count) (mem-index-half count))
                                           blocks)))
                 (suffix (mv-nth 1
                           (mem-build-index
                            (mem-index-half count)
                            (cdr (mv-nth 1
                                   (mem-build-index
                                    (- (1- count) (mem-index-half count))
                                    blocks))))))
                 (left (mv-nth 0
                         (mem-build-index
                          (mem-index-half count)
                          (cdr (mv-nth 1
                                 (mem-build-index
                                  (- (1- count) (mem-index-half count))
                                  blocks)))))))))
    ("Subgoal *1/1" :in-theory (enable mem-build-index mem-index-in-bounds-p)))))

(local
 (defthm mem-index-observation-outside-bounds
   (implies (and (mem-index-in-bounds-p index lo hi)
                 (or (< addr lo) (and hi (<= hi addr))))
            (equal (mem-index-observation addr bytep index) 0))
   :hints (("Goal" :induct (mem-index-in-bounds-p index lo hi)
                   :in-theory (disable mem-block-start mem-block-end
                                       mem-block-observation)))))

(local
 (defthm mem-byte-in-block-of-nil
   (equal (mem-byte-in-block addr nil) 0)))

(local
 (defthm mem-index-observation-of-atom
   (implies (atom index) (equal (mem-index-observation addr bytep index) 0))))

(local
 (defthm mem-block-observation-inside
   (implies (and (<= (mem-block-start block) addr)
                 (< addr (mem-block-end block)))
            (equal (mem-block-observation addr bytep block)
                   (if bytep
                       (mem-byte-in-block addr block)
                     (1+ (ifix (mem-block-perm block))))))
   :hints (("Goal" :in-theory (disable mem-block-start mem-block-end
                                       mem-byte-in-block mem-span)))))

(local
 (defthm mem-index-observation-node-cases
   (implies
    (and (consp index) (mem-index-in-bounds-p index lo hi))
    (equal
     (mem-index-observation addr bytep index)
     (let ((block (mem-index-root index)))
       (cond ((< addr (mem-block-start block))
              (mem-index-observation addr bytep (mem-index-left index)))
             ((< addr (mem-block-end block))
              (mem-block-observation addr bytep block))
             (t (mem-index-observation addr bytep (mem-index-right index)))))))
   :hints
   (("Goal"
     :do-not-induct t
     :expand ((:free (lo hi) (mem-index-in-bounds-p index lo hi))
              (mem-index-observation addr bytep index))
     :in-theory (disable mem-index-in-bounds-p mem-index-observation
                         mem-block-start mem-block-end mem-block-observation
                         mem-block-observation-inside
                         mem-index-in-bounds-weaken-lower
                         mem-index-in-bounds-weaken-upper
                         mem-index-observation-outside-bounds)
     :use ((:instance mem-index-observation-outside-bounds
                      (index (mem-index-left index))
                      (hi (mem-block-start (mem-index-root index))))
           (:instance mem-index-observation-outside-bounds
                      (index (mem-index-right index))
                      (lo (mem-block-end (mem-index-root index)))))))
   :rule-classes nil))

(local
 (defthm mem-block-at-of-atom
   (implies (atom index) (equal (mem-block-at addr index) nil))))

(local
 (defthm mem-index-observation-agrees-with-lookup
   (implies
    (mem-index-in-bounds-p index lo hi)
    (equal
     (mem-index-observation addr bytep index)
     (if bytep
         (mem-index-byte addr index)
       (let ((block (mem-block-at addr index)))
         (if block (1+ (mem-block-perm block)) 0)))))
   :hints
   (("Goal"
     :induct (mem-index-in-bounds-p index lo hi)
     :expand ((:free (lo hi) (mem-index-in-bounds-p index lo hi))
              (mem-block-at addr index))
     :in-theory (disable (:definition mem-index-in-bounds-p)
                         mem-index-observation
                         mem-block-at mem-block-start mem-block-end
                         mem-byte-in-block mem-block-observation
                         mem-index-in-bounds-weaken-lower
                         mem-index-in-bounds-weaken-upper
                         mem-index-observation-outside-bounds
                         mem-block-perm))
    ("Subgoal *1/2"
     :do-not-induct t
     :use (:instance mem-index-observation-node-cases)))
   :rule-classes nil))

(local
 (defthm mem-descending-p-of-true-list
   (implies (mem-descending-p blocks lo hi) (true-listp blocks))
   :hints (("Goal" :induct (mem-descending-p blocks lo hi)
                   :in-theory (disable mem-block-in-bounds-p)))
   :rule-classes :forward-chaining))

(local
 (defthm mem-list-observation-of-zero-length
   (implies (equal (len blocks) 0)
            (equal (mem-list-observation addr bytep blocks) 0))))

(local
 (defthm mem-zero-length-is-atom
   (implies (equal (len blocks) 0) (not (consp blocks)))))

(local
 (defthm mem-nil-observation
   (equal (mem-index-observation addr bytep nil) 0)))

(local
 (defthm mem-nil-in-bounds
   (mem-index-in-bounds-p nil lo hi)))

(local
 (defthm mem-build-entire-index
   (implies (mem-descending-p blocks lo hi)
            (let ((index (mv-nth 0 (mem-build-index (len blocks) blocks))))
              (and (mem-index-in-bounds-p index lo hi)
                   (equal (mem-index-observation point bytep index)
                          (mem-list-observation point bytep blocks)))))
   :hints (("Goal" :do-not-induct t
                   :in-theory (disable mem-build-index
                                       mem-index-observation mem-list-observation
                                       mem-descending-p mem-index-in-bounds-p
                                       mem-build-index-rest-length
                                       mem-build-index-conserves-observation
                                       mem-build-index-order)
                   :use ((:instance mem-build-index-order (count (len blocks)))
                         (:instance mem-build-index-rest-length
                                    (count (len blocks)))
                         (:instance mem-zero-length-is-atom
                                    (blocks (mv-nth 1
                                             (mem-build-index (len blocks)
                                                              blocks))))
                         (:instance mem-build-index-conserves-observation
                                    (count (len blocks)) (addr point)))))))

(local
 (defthm mem-splice-blocks-order
   (let ((end (+ addr len)))
     (implies (and (natp addr) (natp len) (mem-ordered-p mem)
                   (mem-ascending-p new addr end))
              (mem-ascending-p (mem-splice-blocks addr len new mem) 0 nil)))
   :hints
   (("Goal"
     :in-theory (disable mem-blocks-in-range mem-index-in-bounds-p mem-ordered-p
                         mem-blocks-in-range-appends)
     :use ((:instance mem-ascending-p-of-blocks-in-range
                      (lo (+ addr len)) (hi nil) (index mem))
           (:instance mem-ascending-p-of-blocks-in-range
                      (lo 0) (hi addr) (index mem))
           (:instance mem-ascending-p-of-append
                      (x new) (y (mem-blocks-in-range (+ addr len) nil mem nil))
                      (lo addr) (split (+ addr len)) (hi nil))
           (:instance mem-blocks-in-range-appends
                      (lo 0) (hi addr) (index mem) (x nil)
                      (y (append new (mem-blocks-in-range (+ addr len) nil mem nil))))
           (:instance mem-ascending-p-of-append
                      (x (mem-blocks-in-range 0 addr mem nil))
                      (y (append new (mem-blocks-in-range (+ addr len) nil mem nil)))
                      (lo 0) (split addr) (hi nil)))))))

(local
 (defthm mem-splice-blocks-observation
   (implies (and (natp addr) (natp len) (natp point))
            (equal
             (mem-list-observation point bytep (mem-splice-blocks addr len new mem))
             (+ (mem-list-observation point bytep new)
                (if (or (< point addr) (<= (+ addr len) point))
                    (mem-index-observation point bytep mem)
                  0))))
   :hints (("Goal" :in-theory (disable mem-blocks-in-range)))))

(local
 (defthm mem-replace-range-order
   (implies (and (natp addr) (natp len) (mem-ordered-p mem)
                 (mem-ascending-p new addr (+ addr len)))
            (mem-ordered-p (mem-replace-range addr len new mem)))
   :hints
   (("Goal"
     :in-theory (disable mem-splice-blocks mem-normalize-blocks mem-build-index)
     :use ((:instance mem-normalize-blocks-order
                      (blocks (mem-splice-blocks addr len new mem))
                      (stack nil) (lo 0) (hi nil))
           (:instance mem-build-entire-index
                      (blocks (mem-normalize-blocks
                               (mem-splice-blocks addr len new mem) nil))
                      (lo 0) (hi nil) (point 0) (bytep nil)))))))

(local
 (defthm mem-replace-range-observation
   (implies (and (natp addr) (natp len) (natp point) (mem-ordered-p mem)
                 (mem-ascending-p new addr (+ addr len)))
            (equal
             (mem-index-observation point bytep (mem-replace-range addr len new mem))
             (+ (mem-list-observation point bytep new)
                (if (or (< point addr) (<= (+ addr len) point))
                    (mem-index-observation point bytep mem)
                  0))))
   :hints
   (("Goal"
     :in-theory (disable mem-splice-blocks mem-normalize-blocks mem-build-index)
     :use ((:instance mem-normalize-blocks-order
                      (blocks (mem-splice-blocks addr len new mem))
                      (stack nil) (lo 0) (hi nil))
           (:instance mem-normalize-blocks-observation
                      (blocks (mem-splice-blocks addr len new mem))
                      (stack nil) (lo 0) (hi nil) (addr point))
           (:instance mem-build-entire-index
                      (blocks (mem-normalize-blocks
                               (mem-splice-blocks addr len new mem) nil))
                      (lo 0) (hi nil)))))))

(local
 (defthm mem-span-is-expt
   (equal (mem-span height) (expt 2 (nfix height)))
   :hints (("Goal" :in-theory (enable mem-span)))))

(local
 (defthm mem-cover-height-is-large-enough
   (implies (and (natp height) (equal width (mem-span height)))
            (<= (nfix len) (mem-span (mem-cover-height len height width))))
   :hints (("Goal" :induct (mem-cover-height len height width)
                   :in-theory (disable mem-span mem-span-is-expt)))))

(local
 (defthm mem-align-down-plus-low-bits
   (implies (natp addr)
            (equal (+ (mem-align-down addr height) (mem-low-bits height addr))
                   addr))
   :hints (("Goal" :in-theory (disable mem-ash-left mem-ash-right
                                       acl2::ash-to-floor)))))

(local
 (defthm mem-low-bits-in-range
   (implies (natp height)
            (and (<= 0 (mem-low-bits height addr))
                 (< (mem-low-bits height addr) (mem-span height))))
   :hints (("Goal" :in-theory (e/d (mem-low-bits-is-loghead)
                                     (mem-low-bits mem-span))))
   :rule-classes nil))

(local
 (defthm mem-align-down-in-range
   (implies (and (natp addr) (natp height))
            (and (natp (mem-align-down addr height))
                 (<= (mem-align-down addr height) addr)
                 (< addr (+ (mem-align-down addr height) (mem-span height)))))
   :hints (("Goal"
            :in-theory (e/d (logtail)
                            (mem-align-down-plus-low-bits mem-low-bits))
            :use ((:instance mem-low-bits-in-range)
                  (:instance mem-align-down-plus-low-bits)
                  (:instance mem-ash-right (x addr) (width height)))))
   :rule-classes nil))

(local
 (defthm mem-zero-blocks-observation
   (implies (and (natp addr) (natp len) (integerp point))
            (equal (mem-list-observation point bytep (mem-zero-blocks addr len perm))
                   (if (and (<= addr point) (< point (+ addr len)) (not bytep))
                       (1+ (ifix perm))
                     0)))
   :hints
   (("Goal"
     :in-theory (disable mem-align-down mem-block-start mem-span
                         mem-span-is-expt mem-clip-block mem-cover-height)
     :use ((:instance mem-align-down-in-range
                      (height (mem-cover-height len 0 1)))
           (:instance mem-cover-height-is-large-enough (height 0) (width 1)))))))

; The common block partition used by the two zero-filled clips.
(local
 (defmacro mem-zero-clips (lo hi start height perm)
   `(mem-clip-block ,lo ,hi ,start ,height ,perm nil
                    (mem-clip-block ,lo ,hi (+ ,start (mem-span ,height))
                                    ,height ,perm nil nil))))

(local
 (defthm mem-two-zero-clips-order
   (implies (and (natp lo) (natp hi) (natp start) (natp height)
                 (natp perm) (< perm 8))
            (mem-ascending-p (mem-zero-clips lo hi start height perm) lo hi))
   :hints
   (("Goal"
     :in-theory (disable mem-clip-block mem-span mem-span-is-expt
                         mem-clip-block-appends)
     :use
     ((:instance mem-clipped-block-fills-its-own-bounds (bytes nil))
      (:instance mem-clipped-block-fills-its-own-bounds
                 (start (+ start (mem-span height))) (bytes nil))
      (:instance mem-clip-block-appends
                 (bytes nil) (x nil)
                 (y (mem-clip-block lo hi (+ start (mem-span height))
                                    height perm nil nil)))
      (:instance mem-ascending-p-of-append
                 (x (mem-clip-block lo hi start height perm nil nil))
                 (y (mem-clip-block lo hi (+ start (mem-span height))
                                    height perm nil nil))
                 (lo start) (split (+ start (mem-span height)))
                 (hi (+ start (* 2 (mem-span height)))))
      (:instance mem-ascending-p-strengthen-lower
                 (blocks (mem-zero-clips lo hi start height perm))
                 (lo start) (hi (+ start (* 2 (mem-span height))))
                 (lower lo) (upper hi))
      (:instance mem-ascending-p-strengthen-upper
                 (blocks (mem-zero-clips lo hi start height perm))
                 (lo lo) (hi (+ start (* 2 (mem-span height))))
                 (lower lo) (upper hi)))))))

(local
 (defthm mem-zero-blocks-order
   (implies (and (natp addr) (natp len) (natp perm) (< perm 8))
            (mem-ascending-p (mem-zero-blocks addr len perm) addr (+ addr len)))
   :hints
   (("Goal"
     :in-theory (disable mem-align-down mem-span mem-span-is-expt mem-clip-block
                         mem-cover-height)
     :use ((:instance mem-align-down-in-range (height (mem-cover-height len 0 1)))
           (:instance mem-two-zero-clips-order
                      (lo addr) (hi (+ addr len))
                      (start (mem-align-down addr (mem-cover-height len 0 1)))
                      (height (mem-cover-height len 0 1))))))))

(local
 (defthm mem-low-permissions-in-range
   (and (natp (mem-low-bits 3 perm)) (< (mem-low-bits 3 perm) 8))
   :hints (("Goal" :in-theory (disable mem-low-bits)
                   :use (:instance mem-low-bits-in-range (height 3) (addr perm))))))

(local
 (defthm mem-low-permissions-natural
   (natp (mem-low-bits 3 perm))
   :hints (("Goal" :in-theory (disable mem-low-bits)))
   :rule-classes :type-prescription))

; Empty memory has an ordered index.
(defthm mem-ordered-p-of-mem-empty
  (mem-ordered-p (mem-empty)))

; Mapping a range preserves the memory index order.
(defthm mem-ordered-p-of-mem-map
  (implies (mem-ordered-p mem)
           (mem-ordered-p (mem-map addr len perm mem)))
  :hints (("Goal" :in-theory (disable mem-ordered-p mem-replace-range
                                     mem-low-bits mem-zero-blocks
                                     mem-zero-blocks-order mem-replace-range-order)
                  :use ((:instance mem-zero-blocks-order
                                   (addr (nfix addr)) (perm (mem-low-bits 3 perm)))
                        (:instance mem-replace-range-order
                                   (addr (nfix addr))
                                   (new (mem-zero-blocks (nfix addr) len
                                                         (mem-low-bits 3 perm))))))))

; Unmapping a range preserves the memory index order.
(defthm mem-ordered-p-of-mem-unmap
  (implies (mem-ordered-p mem)
           (mem-ordered-p (mem-unmap addr len mem)))
  :hints (("Goal" :in-theory (disable mem-ordered-p mem-replace-range))))

(local
 (defthm mem-index-observation-of-map
   (implies (and (mem-ordered-p mem) (natp point))
            (equal
             (mem-index-observation point bytep (mem-map addr len perm mem))
             (if (and (<= (nfix addr) point)
                      (< point (+ (nfix addr) (nfix len))))
                 (if bytep 0 (1+ (mem-low-bits 3 perm)))
               (mem-index-observation point bytep mem))))
   :hints (("Goal" :in-theory (disable mem-ordered-p mem-replace-range
                                       mem-low-bits mem-index-observation
                                       mem-zero-blocks mem-zero-blocks-order
                                       mem-replace-range-observation)
                   :use ((:instance mem-zero-blocks-order
                                    (addr (nfix addr)) (perm (mem-low-bits 3 perm)))
                         (:instance mem-replace-range-observation
                                    (addr (nfix addr))
                                    (new (mem-zero-blocks
                                          (nfix addr) len (mem-low-bits 3 perm)))))))))

(local
 (defthm mem-index-observation-of-unmap
   (implies (and (mem-ordered-p mem) (natp point))
            (equal
             (mem-index-observation point bytep (mem-unmap addr len mem))
             (if (and (<= (nfix addr) point)
                      (< point (+ (nfix addr) (nfix len))))
                 0
               (mem-index-observation point bytep mem))))
   :hints (("Goal" :in-theory (disable mem-ordered-p mem-replace-range
                                       mem-index-observation)))))

(local
 (defthm mem-observation-of-read-byte
   (implies (mem-ordered-p mem)
            (equal (mem-read-byte addr mem)
                   (mem-index-observation (nfix addr) t mem)))
   :hints (("Goal" :in-theory (disable mem-index-observation mem-index-byte
                                       mem-index-in-bounds-p)
                   :use (:instance mem-index-observation-agrees-with-lookup
                                   (addr (nfix addr)) (bytep t)
                                   (index mem) (lo 0) (hi nil))))
   :rule-classes nil))

; Mapping a range initializes its bytes to zero and preserves bytes
; outside the range.
(defthm mem-read-byte-after-map
  (implies (mem-ordered-p mem)
           (equal (mem-read-byte point (mem-map addr len perm mem))
                  (if (and (<= (nfix addr) (nfix point))
                           (< (nfix point) (+ (nfix addr) (nfix len))))
                      0
                    (mem-read-byte point mem))))
  :hints (("Goal" :in-theory (disable mem-ordered-p mem-map mem-read-byte
                                     mem-index-observation)
                  :use ((:instance mem-observation-of-read-byte (addr point))
                        (:instance mem-observation-of-read-byte (addr point)
                                    (mem (mem-map addr len perm mem)))))))

; Unmapping a range gives zero on reads inside it and preserves bytes
; outside the range.
(defthm mem-read-byte-after-unmap
  (implies (mem-ordered-p mem)
           (equal (mem-read-byte point (mem-unmap addr len mem))
                  (if (and (<= (nfix addr) (nfix point))
                           (< (nfix point) (+ (nfix addr) (nfix len))))
                      0
                    (mem-read-byte point mem))))
  :hints (("Goal" :in-theory (disable mem-ordered-p mem-unmap mem-read-byte
                                     mem-index-observation)
                  :use ((:instance mem-observation-of-read-byte (addr point))
                        (:instance mem-observation-of-read-byte (addr point)
                                    (mem (mem-unmap addr len mem)))))))

(local
 (defthm mem-permissions-of-found-block
   (implies (and (mem-index-in-bounds-p index lo hi) (mem-block-at addr index))
            (natp (mem-block-perm (mem-block-at addr index))))
   :hints (("Goal" :induct (mem-index-in-bounds-p index lo hi)
                   :in-theory (disable mem-block-start mem-block-end
                                       mem-block-perm)))))

(local
 (defthm mem-observation-of-point-permissions
   (implies (mem-ordered-p mem)
            (equal (mem-allowed-p addr 1 perm mem)
                   (let ((rights (mem-index-observation (nfix addr) nil mem)))
                     (and (< 0 rights)
                          (mem-permits-p (1- rights) (mem-low-bits 3 perm))))))
   :hints (("Goal" :in-theory (disable mem-allowed-range-p mem-block-at
                                       mem-permits-p mem-low-bits
                                       mem-index-in-bounds-p mem-index-observation)
                   :use ((:instance mem-index-observation-agrees-with-lookup
                                    (addr (nfix addr)) (bytep nil)
                                    (index mem) (lo 0) (hi nil))
                         (:instance mem-permissions-of-found-block
                                    (addr (nfix addr)) (index mem) (lo 0) (hi nil)))))
   :rule-classes nil))

; A mapped address has the installed permission bits. Addresses outside
; the range retain their permissions and mappedness.
(defthm mem-allowed-point-after-map
  (implies (mem-ordered-p mem)
           (equal (mem-allowed-p point 1 request (mem-map addr len perm mem))
                  (if (and (<= (nfix addr) (nfix point))
                           (< (nfix point) (+ (nfix addr) (nfix len))))
                      (mem-permits-p (mem-low-bits 3 perm)
                                     (mem-low-bits 3 request))
                    (mem-allowed-p point 1 request mem))))
  :hints
  (("Goal" :in-theory (disable mem-ordered-p mem-map mem-allowed-p mem-permits-p
                               mem-low-bits mem-index-observation)
           :use ((:instance mem-observation-of-point-permissions
                            (addr point) (perm request))
                 (:instance mem-observation-of-point-permissions
                            (addr point) (perm request)
                            (mem (mem-map addr len perm mem)))))))

; An unmapped address fails a permission check, including a check for
; mappedness alone. Addresses outside the range retain their permissions.
(defthm mem-allowed-point-after-unmap
  (implies (mem-ordered-p mem)
           (equal (mem-allowed-p point 1 request (mem-unmap addr len mem))
                  (and (or (< (nfix point) (nfix addr))
                           (<= (+ (nfix addr) (nfix len)) (nfix point)))
                       (mem-allowed-p point 1 request mem))))
  :hints
  (("Goal" :in-theory (disable mem-ordered-p mem-unmap mem-allowed-p mem-permits-p
                               mem-low-bits mem-index-observation)
           :use ((:instance mem-observation-of-point-permissions
                            (addr point) (perm request))
                 (:instance mem-observation-of-point-permissions
                            (addr point) (perm request)
                            (mem (mem-unmap addr len mem)))))))

(local
 (defthm mem-map-of-address-fix
   (equal (mem-map (nfix addr) len perm mem) (mem-map addr len perm mem))))

(local
 (defthm mem-map-of-length-fix
   (equal (mem-map addr (nfix len) perm mem) (mem-map addr len perm mem))))

(local
 (defthm mem-unmap-of-address-fix
   (equal (mem-unmap (nfix addr) len mem) (mem-unmap addr len mem))))

(local
 (defthm mem-unmap-of-length-fix
   (equal (mem-unmap addr (nfix len) mem) (mem-unmap addr len mem))))

(local
 (defthm mem-read-value-of-map-range
   (implies (and (mem-ordered-p mem)
                 (natp read-addr) (natp addr) (natp len)
                 (<= addr read-addr)
                 (<= (+ read-addr (nfix n)) (+ addr len))
                 (acl2-numberp acc))
            (equal (mem-read-value read-addr n (mem-map addr len perm mem) shift acc)
                   acc))
   :hints (("Goal"
            :induct (mem-read-value read-addr n (mem-map addr len perm mem)
                                    shift acc)
            :in-theory (disable mem-ordered-p mem-map mem-read-byte ash)))))

; Reading the newly mapped interval as a little-endian value gives zero.
(defthm mem-read-after-map
  (implies (mem-ordered-p mem)
           (equal (mem-read addr len (mem-map addr len perm mem)) 0))
  :hints (("Goal"
           :cases ((posp len))
           :in-theory (disable mem-ordered-p mem-map)
           :use (:instance mem-read-value-of-map-range
                           (addr (nfix addr)) (read-addr (nfix addr))
                           (n len) (shift 0) (acc 0)))))

(local
 (defthm mem-read-value-of-unmap-range
   (implies (and (mem-ordered-p mem)
                 (natp read-addr) (natp addr) (natp len)
                 (<= addr read-addr)
                 (<= (+ read-addr (nfix n)) (+ addr len))
                 (acl2-numberp acc))
            (equal (mem-read-value read-addr n (mem-unmap addr len mem) shift acc)
                   acc))
   :hints (("Goal"
            :induct (mem-read-value read-addr n (mem-unmap addr len mem)
                                    shift acc)
            :in-theory (disable mem-ordered-p mem-unmap mem-read-byte ash)))))

; Reading the unmapped interval as a little-endian value gives zero.
(defthm mem-read-after-unmap
  (implies (mem-ordered-p mem)
           (equal (mem-read addr len (mem-unmap addr len mem)) 0))
  :hints (("Goal"
           :cases ((posp len))
           :in-theory (disable mem-ordered-p mem-unmap)
           :use (:instance mem-read-value-of-unmap-range
                           (addr (nfix addr)) (read-addr (nfix addr))
                           (n len) (shift 0) (acc 0)))))

(local
 (defthm mem-allowed-p-needs-first-byte
   (implies (and (posp len) (not (mem-allowed-p addr 1 0 mem)))
            (not (mem-allowed-p addr len perm mem)))
   :hints (("Goal" :expand ((:free (start)
                            (mem-allowed-range-p
                             start len (mem-low-bits 3 perm) mem)))
                   :in-theory (disable mem-allowed-range-p mem-block-at
                                       mem-low-bits mem-permits-p)))))

; A nonempty interval loses every access permission when unmapped.
(defthm mem-allowed-p-after-unmap
  (implies (and (mem-ordered-p mem) (posp len))
           (not (mem-allowed-p addr len perm (mem-unmap addr len mem))))
  :hints (("Goal" :in-theory (disable mem-ordered-p mem-allowed-p mem-unmap)
                  :use (:instance mem-allowed-p-needs-first-byte
                                  (mem (mem-unmap addr len mem))))))

(local
 (defthm mem-index-in-bounds-p-of-put
   (implies (mem-index-in-bounds-p mem lo hi)
            (mem-index-in-bounds-p (mem-put-in-index addr byte mem) lo hi))
   :hints (("Goal" :induct (mem-index-in-bounds-p mem lo hi)
                   :in-theory (disable mem-index mem-block-start mem-block-end
                                       mem-put-in-block)))))

; A byte write preserves the memory index order.
(defthm mem-ordered-p-of-mem-write-byte
  (implies (mem-ordered-p mem)
           (mem-ordered-p (mem-write-byte addr byte mem)))
  :hints (("Goal" :in-theory (disable mem-index-in-bounds-p mem-put-in-index))))

; A numeric write preserves the memory index order.
(defthm mem-ordered-p-of-mem-write
  (implies (mem-ordered-p mem)
           (mem-ordered-p (mem-write addr len value mem)))
  :hints (("Goal" :induct (mem-write addr len value mem)
                  :in-theory (disable mem-ordered-p mem-write-byte))))

; A list write preserves the memory index order.
(defthm mem-ordered-p-of-mem-write-bytes
  (implies (mem-ordered-p mem)
           (mem-ordered-p (mem-write-bytes addr bytes mem)))
  :hints (("Goal" :induct (mem-write-bytes addr bytes mem)
                  :in-theory (disable mem-ordered-p mem-write-byte))))

(local
 (defthm mem-allowed-point-lookup
   (equal (mem-allowed-p addr 1 request mem)
          (let ((block (mem-block-at (nfix addr) mem)))
            (and (if block t nil)
                 (mem-permits-p (mem-block-perm block)
                                (mem-low-bits 3 request)))))
   :hints (("Goal" :in-theory (disable mem-allowed-range-p mem-block-at
                                       mem-permits-p mem-low-bits)))))

(local
 (defthm mem-allowed-range-after-map-contained
   (implies
    (and (mem-ordered-p mem)
         (natp start) (natp size) (natp addr)
         (<= start addr)
         (<= (+ addr (nfix len)) (+ start size))
         (mem-permits-p (mem-low-bits 3 perm) (mem-low-bits 3 request)))
    (mem-allowed-range-p addr len (mem-low-bits 3 request)
                         (mem-map start size perm mem)))
   :hints
   (("Goal"
     :induct (mem-allowed-range-p addr len (mem-low-bits 3 request)
                                  (mem-map start size perm mem))
     :expand ((mem-allowed-range-p addr len (mem-low-bits 3 request)
                                   (mem-map start size perm mem)))
     :in-theory (disable (:definition mem-allowed-range-p) mem-map
                         mem-ordered-p mem-block-at mem-block-end mem-permits-p mem-low-bits))
    ("Subgoal *1/4"
     :use (:instance mem-allowed-point-after-map
                     (point addr) (addr start) (len size)))
    ("Subgoal *1/3"
     :use (:instance mem-allowed-point-after-map
                     (point addr) (addr start) (len size)))
    ("Subgoal *1/2"
     :use (:instance mem-allowed-point-after-map
                     (point addr) (addr start) (len size))))))

; A contained range has every right installed by the mapping that
; is requested in REQUEST.
(defthm mem-allowed-p-after-map-contained
  (implies
   (and (mem-ordered-p mem)
        (<= (nfix start) (nfix addr))
        (<= (+ (nfix addr) (nfix len)) (+ (nfix start) (nfix size)))
        (mem-permits-p (mem-low-bits 3 perm) (mem-low-bits 3 request)))
   (mem-allowed-p addr len request (mem-map start size perm mem)))
  :hints
  (("Goal"
    :in-theory (disable mem-allowed-range-p mem-map mem-ordered-p
                        mem-permits-p mem-low-bits)
    :use (:instance mem-allowed-range-after-map-contained
                    (start (nfix start)) (size (nfix size)) (addr (nfix addr))))))

; An address where the tested range intersects the index, or NIL if
; there is no such address.
(local
 (defun mem-overlap-witness (lo hi index)
   (declare (xargs :guard (and (integerp lo) (integerp hi))
                   :verify-guards t
                   :measure (acl2-count index)))
   (if (atom index)
       nil
     (let ((block (mem-index-root index)))
       (cond ((<= hi (mem-block-start block))
              (mem-overlap-witness lo hi (mem-index-left index)))
             ((<= (mem-block-end block) lo)
              (mem-overlap-witness lo hi (mem-index-right index)))
             (t (max lo (mem-block-start block))))))))

(local
 (defthm mem-index-overlap-p-of-atom
   (implies (atom index) (not (mem-index-overlap-p lo hi index)))))

(local
 (defthm mem-overlap-witness-point
   (let ((point (mem-overlap-witness lo hi index)))
     (implies (and (natp lo) (natp hi) (< lo hi)
                   (mem-index-in-bounds-p index index-lo index-hi)
                   (mem-index-overlap-p lo hi index))
              (and (natp point)
                   (<= lo point) (< point hi)
                   (mem-block-at point index))))
   :hints (("Goal" :induct (mem-index-in-bounds-p index index-lo index-hi)
                   :expand ((:free (index-lo index-hi)
                             (mem-index-in-bounds-p index index-lo index-hi))
                            (mem-index-overlap-p lo hi index)
                            (mem-overlap-witness lo hi index)
                            (:free (point) (mem-block-at point index)))
                   :in-theory (disable (:definition mem-index-in-bounds-p) mem-block-at
                                       mem-overlap-witness mem-index-overlap-p
                                       mem-block-start mem-block-end)))
   :rule-classes nil))

(local
 (defthm mem-index-overlap-from-point
   (implies (and (natp point) (<= lo point) (< point hi)
                 (mem-block-at point index))
            (mem-index-overlap-p lo hi index))
   :hints (("Goal" :induct (mem-index-overlap-p lo hi index)
                   :expand ((mem-block-at point index)
                            (mem-index-overlap-p lo hi index))
                   :in-theory (disable mem-block-start mem-block-end)))))

(local
 (defthm mem-overlap-from-mapped-point
   (implies (and (natp point)
                 (<= (nfix addr) point) (< point (+ (nfix addr) (nfix len)))
                 (mem-allowed-p point 1 0 mem))
            (mem-overlap-p addr len mem))
   :hints (("Goal" :in-theory (disable mem-index-overlap-p mem-block-at)))
   :rule-classes nil))

(local
 (defthm mem-overlap-witness-is-mapped
   (implies (and (mem-ordered-p mem) (mem-overlap-p addr len mem))
            (let ((point (mem-overlap-witness
                          (nfix addr) (+ (nfix addr) (nfix len)) mem)))
              (and (natp point)
                   (<= (nfix addr) point)
                   (< point (+ (nfix addr) (nfix len)))
                   (mem-allowed-p point 1 0 mem))))
   :hints (("Goal" :in-theory (disable mem-index-in-bounds-p
                                       mem-overlap-witness mem-index-overlap-p
                                       mem-block-at)
                   :use (:instance mem-overlap-witness-point
                                   (lo (nfix addr))
                                   (hi (+ (nfix addr) (nfix len)))
                                   (index mem) (index-lo 0) (index-hi nil))))
   :rule-classes nil))

(local
 (defthm mem-nfix-when-natural
   (implies (natp addr) (equal (nfix addr) addr))))

; An overlap query outside a newly mapped interval keeps the same result.
(defthm mem-overlap-p-after-disjoint-map
  (implies
   (and (mem-ordered-p mem)
        (or (<= (+ (nfix read-addr) (nfix read-len)) (nfix addr))
            (<= (+ (nfix addr) (nfix len)) (nfix read-addr))))
   (equal (mem-overlap-p read-addr read-len (mem-map addr len perm mem))
          (mem-overlap-p read-addr read-len mem)))
  :hints
  (("Goal"
    :do-not-induct t
    :in-theory (disable mem-map mem-ordered-p mem-overlap-p
                        mem-overlap-witness mem-allowed-p
                        mem-allowed-point-lookup mem-permits-p mem-low-bits
                        (:definition nfix))
    :use
    ((:instance mem-overlap-witness-is-mapped
                (addr read-addr) (len read-len))
     (:instance mem-overlap-witness-is-mapped
                (addr read-addr) (len read-len)
                (mem (mem-map addr len perm mem)))
     (:instance mem-overlap-from-mapped-point
                (addr read-addr) (len read-len)
                (mem (mem-map addr len perm mem))
                (point (mem-overlap-witness
                        (nfix read-addr) (+ (nfix read-addr) (nfix read-len)) mem)))
     (:instance mem-overlap-from-mapped-point
                (addr read-addr) (len read-len)
                (point (mem-overlap-witness
                        (nfix read-addr) (+ (nfix read-addr) (nfix read-len))
                        (mem-map addr len perm mem))))))))

; No bytes in an unmapped interval remain mapped.
(defthm mem-overlap-p-after-unmap
  (implies (mem-ordered-p mem)
           (not (mem-overlap-p addr len (mem-unmap addr len mem))))
  :hints
  (("Goal" :in-theory (disable mem-unmap mem-ordered-p mem-overlap-p
                               mem-overlap-witness mem-allowed-p
                               mem-allowed-point-lookup (:definition nfix))
           :use (:instance mem-overlap-witness-is-mapped
                           (mem (mem-unmap addr len mem))))))

(local
 (defthm mem-index-overlap-p-after-put
   (equal (mem-index-overlap-p lo hi (mem-put-in-index addr byte index))
          (mem-index-overlap-p lo hi index))
   :hints (("Goal" :induct (mem-put-in-index addr byte index)
                   :expand ((mem-index-overlap-p lo hi index)
                            (mem-put-in-index addr byte index))
                   :in-theory (disable mem-block-start mem-block-end
                                       mem-put-in-block)))))

; A byte write leaves the mapped intervals unchanged.
(defthm mem-overlap-p-after-write-byte
  (equal (mem-overlap-p addr len (mem-write-byte write-addr byte mem))
         (mem-overlap-p addr len mem))
  :hints (("Goal" :in-theory (disable mem-put-in-index mem-index-overlap-p))))

; A numeric write leaves the mapped intervals unchanged.
(defthm mem-overlap-p-after-write
  (equal (mem-overlap-p addr len (mem-write write-addr n x mem))
         (mem-overlap-p addr len mem))
  :hints (("Goal" :induct (mem-write write-addr n x mem)
                  :in-theory (disable mem-overlap-p mem-write-byte))))

; A list write leaves the mapped intervals unchanged.
(defthm mem-overlap-p-after-write-bytes
  (equal (mem-overlap-p addr len (mem-write-bytes write-addr bytes mem))
         (mem-overlap-p addr len mem))
  :hints (("Goal" :induct (mem-write-bytes write-addr bytes mem)
                  :in-theory (disable mem-overlap-p mem-write-byte))))

(local
 (defthm mem-clear-in-index-of-atom
   (implies (atom mem) (equal (mem-clear-in-index addr end mem) mem))))

(local
 (defthm mem-index-in-bounds-p-of-clear
   (implies (mem-index-in-bounds-p mem lo hi)
            (mem-index-in-bounds-p (mem-clear-in-index addr end mem) lo hi))
   :hints (("Goal"
            :induct (mem-index-in-bounds-p mem lo hi)
            :expand ((:free (lo hi) (mem-index-in-bounds-p mem lo hi))
                     (mem-clear-in-index addr end mem))
            :in-theory (disable (:definition mem-index-in-bounds-p)
                                mem-index-in-bounds-weaken-lower
                                mem-index-in-bounds-weaken-upper
                                mem-clear-in-index mem-index
                                mem-block-start mem-span
                                mem-span-is-expt mem-block mem-clear-bytes))
           ("Subgoal *1/2" :do-not-induct t))))

; Clearing bytes preserves the memory index order.
(defthm mem-ordered-p-of-mem-zero
  (implies (mem-ordered-p mem)
           (mem-ordered-p (mem-zero addr len mem)))
  :hints (("Goal" :in-theory (disable mem-index-in-bounds-p mem-clear-in-index))))


(local
 (defthm mem-index-components
   (implies (and (consp mem) (consp (cdr mem)))
            (equal (mem-index (mem-index-root mem) (mem-index-left mem)
                              (mem-index-right mem))
                   mem))))

(local
 (defthm mem-put-in-index-unmapped
   (implies (and (mem-index-in-bounds-p mem lo hi)
                 (not (mem-block-at addr mem)))
            (equal (mem-put-in-index addr byte mem) mem))
   :hints (("Goal"
            :induct (mem-index-in-bounds-p mem lo hi)
            :expand ((:free (lo hi) (mem-index-in-bounds-p mem lo hi))
                     (mem-block-at addr mem)
                     (mem-put-in-index addr byte mem))
            :in-theory (disable (:definition mem-index-in-bounds-p)
                                mem-index-in-bounds-weaken-lower
                                mem-index-in-bounds-weaken-upper
                                mem-index mem-put-in-index
                                mem-block-at mem-block-start mem-block-end))
           ("Subgoal *1/2" :use mem-index-components
                            :in-theory (disable mem-index-components))
           ("Subgoal *1/1" :in-theory (enable mem-put-in-index)))))

; Writing an unmapped byte leaves the entire memory unchanged.
(defthm mem-write-byte-unmapped
  (implies (and (mem-ordered-p mem) (not (mem-allowed-p addr 1 0 mem)))
           (equal (mem-write-byte addr byte mem) mem))
  :hints (("Goal" :in-theory (disable mem-put-in-index mem-block-at mem-low-bits
                                     mem-index-in-bounds-p)
                  :use (:instance mem-put-in-index-unmapped
                                  (addr (nfix addr)) (byte (mem-low-bits 8 byte))
                                  (lo 0) (hi nil)))))

(local
 (defthm mem-put-byte-commutes
   (implies (and (natp read-offset) (natp write-offset)
                 (< read-offset (mem-span height))
                 (< write-offset (mem-span height))
                 (not (equal read-offset write-offset)))
            (equal (mem-put-byte read-offset height first-byte
                                 (mem-put-byte write-offset height second-byte bytes))
                   (mem-put-byte write-offset height second-byte
                                 (mem-put-byte read-offset height first-byte bytes))))
   :hints (("Goal" :induct (mem-two-offset-induction read-offset write-offset
                                                    height bytes)
                   :expand ((:free (offset byte data)
                             (mem-put-byte offset height byte data)))
                   :in-theory (disable mem-span mem-span-is-expt mem-join-bytes
                                       mem-put-byte))
           ("Subgoal *1/4" :use (:instance mem-span-double))
           ("Subgoal *1/3" :use (:instance mem-span-double))
           ("Subgoal *1/2" :use (:instance mem-span-double)))))

(local
 (defthm mem-put-in-block-commutes
   (implies (and (integerp x) (integerp y) (not (equal x y))
                 (<= (mem-block-start block) x) (< x (mem-block-end block))
                 (<= (mem-block-start block) y) (< y (mem-block-end block)))
            (equal (mem-put-in-block x a (mem-put-in-block y b block))
                   (mem-put-in-block y b (mem-put-in-block x a block))))
   :hints (("Goal" :in-theory (disable mem-block-start mem-block mem-span
                                       mem-span-is-expt mem-put-byte)))))

(local
 (defthm mem-put-in-index-of-node
   (equal (mem-put-in-index addr byte (mem-index block left right))
          (cond ((< addr (mem-block-start block))
                 (mem-index block (mem-put-in-index addr byte left) right))
                ((< addr (mem-block-end block))
                 (if (consp block)
                     (mem-index (mem-put-in-block addr byte block) left right)
                   (mem-index block left right)))
                (t (mem-index block left (mem-put-in-index addr byte right)))))
   :hints (("Goal" :expand ((mem-put-in-index addr byte (mem-index block left right)))
                   :in-theory (disable mem-block-start mem-block-end
                                       mem-put-in-block)))))

(local
 (defthm mem-put-in-index-commutes
   (implies (and (integerp x) (integerp y) (not (equal x y)))
            (equal (mem-put-in-index x a (mem-put-in-index y b mem))
                   (mem-put-in-index y b (mem-put-in-index x a mem))))
   :hints (("Goal" :induct (mem-put-in-index y b mem)
                   :expand ((:free (addr byte) (mem-put-in-index addr byte mem)))
                   :in-theory (disable (:definition mem-put-in-index)
                                       mem-index mem-block-start mem-block-end
                                       mem-put-in-block)))))

; Byte writes at distinct addresses commute.
(defthm mem-write-byte-commutes
  (implies (not (equal (nfix x) (nfix y)))
           (equal (mem-write-byte x a (mem-write-byte y b mem))
                  (mem-write-byte y b (mem-write-byte x a mem))))
  :hints (("Goal" :in-theory (disable mem-put-in-index mem-low-bits)))
  :rule-classes nil)

(local
 (defthm mem-write-byte-commutes-with-disjoint-write
   (implies (or (< (nfix point) (nfix addr))
                (<= (+ (nfix addr) (nfix len)) (nfix point)))
            (equal (mem-write-byte point byte (mem-write addr len x mem))
                   (mem-write addr len x (mem-write-byte point byte mem))))
   :hints (("Goal" :induct (mem-write addr len x mem)
                   :expand ((:free (memory) (mem-write addr len x memory)))
                   :in-theory (disable (:definition mem-write)
                                       mem-write-byte ash acl2::ash-to-floor))
           ("Subgoal *1/2"
            :use (:instance mem-write-byte-commutes
                            (x point) (y (nfix addr)) (a byte) (b x))))
   :rule-classes nil))

; Both source values are divided into the same number of little-endian
; bytes. At each iteration the later write supplies the final byte.
(local
 (defun mem-write-overwrite-induction (addr len first-value second-value mem)
   (declare (xargs :verify-guards t
                   :measure (nfix len)))
   (if (mbe :logic (zp len) :exec (not (posp len)))
       (list first-value second-value mem)
     (mem-write-overwrite-induction
      (1+ (nfix addr)) (1- len)
      (ash (ifix first-value) -8) (ash (ifix second-value) -8)
      (mem-write-byte (nfix addr) second-value mem)))))

; A complete replacement of a written interval keeps the last value.
(defthm mem-write-after-write
  (equal (mem-write addr len second-value (mem-write addr len first-value mem))
         (mem-write addr len second-value mem))
  :hints
  (("Goal"
    :induct (mem-write-overwrite-induction addr len first-value second-value mem)
    :expand ((:free (value index) (mem-write addr len value index)))
    :in-theory (disable (:definition mem-write) mem-write-byte ash))
   ("Subgoal *1/2"
    :use (:instance mem-write-byte-commutes-with-disjoint-write
                    (point (nfix addr)) (addr (1+ (nfix addr))) (len (1- len))
                    (x (ash (ifix first-value) -8)) (byte second-value)
                    (mem (mem-write-byte (nfix addr) first-value mem))))))

(local
 (defthm mem-block-start-not-after-addr
   (implies (mem-block-at addr mem)
            (<= (mem-block-start (mem-block-at addr mem)) addr))
   :hints (("Goal" :induct (mem-block-at addr mem)
                   :in-theory (disable mem-block-start mem-block-end)))
   :rule-classes :linear))

(local
 (defthm mem-found-block-in-bounds
   (implies (and (mem-index-in-bounds-p mem lo hi)
                 (mem-block-at addr mem))
            (mem-block-in-bounds-p (mem-block-at addr mem) lo hi))
   :hints (("Goal"
            :induct (mem-index-in-bounds-p mem lo hi)
            :expand ((:free (lo hi) (mem-index-in-bounds-p mem lo hi))
                     (mem-block-at addr mem))
            :in-theory (disable (:definition mem-index-in-bounds-p)
                                mem-index-in-bounds-weaken-lower
                                mem-index-in-bounds-weaken-upper
                                mem-block-at mem-block-start mem-block-end)))))

(local
 (defthm mem-block-at-constant-in-block
   (let ((block (mem-block-at addr mem)))
     (implies (and (mem-index-in-bounds-p mem lo hi) block
                   (<= (mem-block-start block) next)
                   (< next (mem-block-end block)))
              (equal (mem-block-at next mem) block)))
   :hints
   (("Goal"
     :induct (mem-index-in-bounds-p mem lo hi)
     :expand ((:free (lo hi) (mem-index-in-bounds-p mem lo hi))
              (:free (point) (mem-block-at point mem)))
     :in-theory (disable (:definition mem-index-in-bounds-p)
                         mem-index-in-bounds-weaken-lower
                         mem-index-in-bounds-weaken-upper
                         mem-block-at mem-block-start mem-block-end))
    ("Subgoal *1/2"
     :use ((:instance mem-found-block-in-bounds
                      (mem (mem-index-left mem))
                      (hi (mem-block-start (mem-index-root mem))))
           (:instance mem-found-block-in-bounds
                      (mem (mem-index-right mem))
                      (lo (mem-block-end (mem-index-root mem)))))))
   :rule-classes nil))

(local
 (defthm mem-allowed-range-p-cons
   (implies (and (mem-ordered-p mem)
                 (natp addr) (posp len))
            (equal (mem-allowed-range-p addr len perm mem)
                   (and (mem-allowed-range-p addr 1 perm mem)
                        (mem-allowed-range-p (1+ addr) (1- len) perm mem))))
   :hints
   (("Goal"
     :expand ((mem-allowed-range-p addr len perm mem)
              (mem-allowed-range-p (1+ addr) (1- len) perm mem))
     :in-theory (disable mem-index-in-bounds-p mem-allowed-range-p
                         mem-permits-p mem-block-at mem-block-start mem-block-end)
     :use (:instance mem-block-at-constant-in-block
                     (next (1+ addr)) (lo 0) (hi nil))))
   :rule-classes nil))

; A permission check on a nonempty interval is the conjunction of the
; check on the first byte and the check on the remaining bytes.
(defthmd mem-allowed-p-cons
  (implies (and (mem-ordered-p mem) (posp len))
           (equal (mem-allowed-p addr len perm mem)
                  (and (mem-allowed-p addr 1 perm mem)
                       (mem-allowed-p (1+ (nfix addr)) (1- len) perm mem))))
  :hints (("Goal" :in-theory (disable (:definition nfix) mem-ordered-p
                                     mem-allowed-range-p mem-low-bits
                                     mem-allowed-point-lookup)
                  :use (:instance mem-allowed-range-p-cons
                                  (addr (nfix addr)) (perm (mem-low-bits 3 perm))))))

; The recursive little-endian interpretation of the bytes at ADDR.
(local
 (defun mem-read-by-place (addr n mem)
   (declare (xargs :guard (integerp addr)
                   :verify-guards t
                   :measure (nfix n)))
   (if (mbe :logic (zp n) :exec (not (posp n)))
       0
     (+ (mem-read-byte addr mem)
        (* 256 (mem-read-by-place (1+ addr) (1- n) mem))))))

(local
 (defthm mem-read-value-as-little-endian
   (implies (and (natp shift) (acl2-numberp acc))
            (equal (mem-read-value addr n mem shift acc)
                   (+ acc (* (expt 2 shift) (mem-read-by-place addr n mem)))))
   :hints (("Goal" :induct (mem-read-value addr n mem shift acc)
                   :in-theory (disable mem-read-byte)))))

(local
 (defthm mem-read-as-little-endian
   (equal (mem-read addr n mem) (mem-read-by-place (nfix addr) n mem))
   :hints (("Goal" :in-theory (disable mem-read-value mem-read-by-place)))))

(local
 (defthm mem-low-bits-of-zero-width
   (equal (mem-low-bits 0 x) 0)
   :hints (("Goal" :in-theory (enable ash)))))

(local
 (defthm mem-low-bits-split-byte
   (implies (natp n)
            (equal (mem-low-bits (+ 8 (* 8 n)) x)
                   (+ (mem-low-bits 8 x)
                      (* 256 (mem-low-bits (* 8 n) (ash (ifix x) -8))))))
   :hints
   (("Goal"
     :in-theory (e/d (mem-low-bits-is-loghead acl2::logapp logtail)
                      (mem-low-bits))
     :use ((:instance acl2::loghead-logapp-loghead-logtail
                      (acl2::size 8) (acl2::size1 (* 8 n)) (acl2::i (ifix x)))
           (:instance mem-ash-right (x (ifix x)) (width 8)))))))

(local
 (defthm mem-read-by-place-after-write
   (implies (and (natp addr) (mem-ordered-p mem)
                 (mem-allowed-p addr n 0 mem))
            (equal (mem-read-by-place addr n (mem-write addr n x mem))
                   (mem-low-bits (* 8 (nfix n)) x)))
   :hints
   (("Goal" :induct (mem-write addr n x mem)
            :in-theory (disable mem-allowed-p mem-ordered-p mem-write-byte
                                mem-read-byte mem-low-bits ash))
    ("Subgoal *1/2"
     :use ((:instance mem-allowed-p-cons (len n) (perm 0))
           (:instance mem-low-bits-split-byte (n (1- n))))))))

(local
 (defthm mem-write-of-address-fix
   (equal (mem-write (nfix addr) n x mem) (mem-write addr n x mem))
   :hints (("Goal" :expand ((mem-write (nfix addr) n x mem)
                            (mem-write addr n x mem))))))

(local
 (defthm mem-allowed-p-of-address-fix
   (equal (mem-allowed-p (nfix addr) n perm mem)
          (mem-allowed-p addr n perm mem))
   :hints (("Goal" :in-theory (disable mem-allowed-range-p mem-low-bits)))))

; Reading an entirely mapped interval just written gives the low
; 8*N bits of the value written there.
(defthm mem-read-after-write
  (implies (and (mem-ordered-p mem) (mem-allowed-p addr n 0 mem))
           (equal (mem-read addr n (mem-write addr n x mem))
                  (mem-low-bits (* 8 (nfix n)) x)))
  :hints
  (("Goal"
    :in-theory (disable mem-ordered-p mem-allowed-p mem-write mem-read
                        mem-read-by-place mem-low-bits (:definition nfix))
    :use ((:instance mem-read-by-place-after-write (addr (nfix addr)))
          (:instance mem-read-as-little-endian (mem (mem-write addr n x mem)))))))

; Byte lists and repeated writes.

(local
 (defthm mem-read-bytes-reversed-with-tail
   (equal (mem-read-bytes-reversed addr n mem (append acc tail))
          (append (mem-read-bytes-reversed addr n mem acc) tail))
   :hints (("Goal" :induct (mem-read-bytes-reversed addr n mem acc)
                   :in-theory (disable mem-read-byte)))))

(local
 (defthm mem-revappend-of-append
   (equal (revappend (append x y) tail)
          (revappend y (revappend x tail)))
   :hints (("Goal" :induct (revappend x tail)))))

(defthm mem-read-bytes-empty
  (implies (zp n)
           (equal (mem-read-bytes addr n mem) nil)))

(local
 (defthm mem-read-byte-of-nfix
   (equal (mem-read-byte (nfix addr) mem)
          (mem-read-byte addr mem))
   :hints (("Goal" :in-theory (disable mem-index-byte)))))

; A list read enumerates the addresses in increasing order.
(defthmd mem-read-bytes-cons
  (implies (posp n)
           (equal (mem-read-bytes addr n mem)
                  (cons (mem-read-byte addr mem)
                        (mem-read-bytes (1+ (nfix addr)) (1- n) mem))))
  :hints (("Goal" :expand ((mem-read-bytes-reversed (nfix addr) n mem nil))
                  :in-theory (disable mem-read-bytes-reversed mem-read-byte
                                     mem-read-bytes-reversed-with-tail (:definition nfix))
                  :use (:instance mem-read-bytes-reversed-with-tail
                                  (addr (1+ (nfix addr))) (n (1- n))
                                  (acc nil) (tail (list (mem-read-byte addr mem)))))))

(local
 (defun mem-byte-range-induction (addr n)
   (declare (xargs :measure (nfix n) :verify-guards t))
   (if (not (posp n))
       addr
     (mem-byte-range-induction (1+ (nfix addr)) (1- n)))))

(defthm mem-len-of-read-bytes
  (equal (len (mem-read-bytes addr n mem)) (nfix n))
  :hints (("Goal" :induct (mem-byte-range-induction addr n)
                  :in-theory (e/d (mem-read-bytes-cons) (mem-read-bytes mem-read-byte)))))

; The successive low octets supplied by a list write.
(defun mem-octets (bytes)
  (declare (xargs :verify-guards t))
  (if (atom bytes)
      nil
    (cons (mem-low-bits 8 (car bytes)) (mem-octets (cdr bytes)))))

(defthm mem-allowed-p-empty
  (implies (zp n)
           (mem-allowed-p addr n perm mem)))

(local
 (defthm mem-len-positive-when-consp
   (implies (consp bytes)
            (< 0 (len bytes)))
   :rule-classes :linear))

(local
 (defthm mem-write-byte-of-nfix
   (equal (mem-write-byte (nfix addr) byte mem)
          (mem-write-byte addr byte mem))
   :hints (("Goal" :in-theory (disable mem-put-in-index mem-low-bits)))))

; When the destination is mapped, reading back a list write gives its
; low octets in increasing address order.
(defthm mem-read-bytes-after-write-bytes
  (implies (and (mem-ordered-p mem)
                (mem-allowed-p addr (len bytes) 0 mem))
           (equal (mem-read-bytes addr (len bytes) (mem-write-bytes addr bytes mem))
                  (mem-octets bytes)))
  :hints (("Goal"
           :induct (mem-write-bytes addr bytes mem)
           :in-theory (e/d (mem-read-bytes-cons)
                           (mem-read-bytes mem-write-byte mem-low-bits mem-read-byte
                                            mem-ordered-p mem-allowed-p mem-allowed-point-lookup
                                            (:definition nfix))))
          ("Subgoal *1/2"
           :use (:instance mem-allowed-p-cons (len (len bytes)) (perm 0)))))

(local
 (defthm mem-write-byte-commutes-with-disjoint-write-bytes
   (implies (or (< (nfix point) (nfix addr))
                (<= (+ (nfix addr) (len bytes)) (nfix point)))
            (equal (mem-write-byte point byte (mem-write-bytes addr bytes mem))
                   (mem-write-bytes addr bytes (mem-write-byte point byte mem))))
   :hints (("Goal" :induct (mem-write-bytes addr bytes mem)
                   :expand ((:free (memory) (mem-write-bytes addr bytes memory)))
                   :in-theory (disable (:definition mem-write-bytes) mem-write-byte
                                       (:definition nfix)))
           ("Subgoal *1/2"
            :use (:instance mem-write-byte-commutes
                            (x point) (y (nfix addr)) (a byte) (b (car bytes)))))
   :rule-classes nil))

(local
 (defun mem-write-bytes-overwrite-induction (addr first-bytes last-bytes mem)
   (declare (xargs :verify-guards t))
   (if (or (atom first-bytes) (atom last-bytes))
       mem
     (mem-write-bytes-overwrite-induction
      (1+ (nfix addr)) (cdr first-bytes) (cdr last-bytes)
      (mem-write-byte (nfix addr) (car last-bytes) mem)))))

; Replacing all bytes written by a list write keeps the second write.
(defthm mem-write-bytes-after-write-bytes
  (implies (equal (len first-bytes) (len last-bytes))
           (equal (mem-write-bytes addr last-bytes
                                  (mem-write-bytes addr first-bytes mem))
                  (mem-write-bytes addr last-bytes mem)))
  :hints
  (("Goal"
    :induct (mem-write-bytes-overwrite-induction addr first-bytes last-bytes mem)
    :expand ((:free (bytes index) (mem-write-bytes addr bytes index)))
    :in-theory (disable (:definition mem-write-bytes) mem-write-byte
                                       (:definition nfix)))
   ("Subgoal *1/2"
    :use (:instance mem-write-byte-commutes-with-disjoint-write-bytes
                    (point (nfix addr)) (addr (1+ (nfix addr)))
                    (bytes (cdr first-bytes)) (byte (car last-bytes))
                    (mem (mem-write-byte (nfix addr) (car first-bytes) mem))))))

; Permission checks on intervals.

(local
 (defthm mem-allowed-p-of-length-fix
   (equal (mem-allowed-p addr (nfix n) perm mem)
          (mem-allowed-p addr n perm mem))
   :hints (("Goal" :in-theory (disable mem-allowed-range-p mem-low-bits)
                   :cases ((posp n))))))

; Split a permission check into two adjacent intervals.
(defthmd mem-allowed-p-append
  (implies (and (mem-ordered-p mem) (natp left) (natp right))
           (equal (mem-allowed-p addr (+ left right) perm mem)
                  (and (mem-allowed-p addr left perm mem)
                       (mem-allowed-p (+ (nfix addr) left) right perm mem))))
  :hints
  (("Goal" :induct (mem-byte-range-induction addr left)
           :in-theory (disable mem-allowed-p mem-ordered-p mem-allowed-point-lookup
                               mem-allowed-p-needs-first-byte mem-low-bits
                               mem-permits-p (:definition nfix)))
   ("Subgoal *1/2"
    :use ((:instance mem-allowed-p-cons (len (+ left right)))
          (:instance mem-allowed-p-cons (len left))))))

; Installing a mapping preserves permission checks on disjoint ranges.
(defthm mem-allowed-p-after-disjoint-map
  (implies (and (mem-ordered-p mem)
                (or (<= (+ (nfix query) (nfix count)) (nfix addr))
                    (<= (+ (nfix addr) (nfix len)) (nfix query))))
           (equal (mem-allowed-p query count request (mem-map addr len perm mem))
                  (mem-allowed-p query count request mem)))
  :hints
  (("Goal" :induct (mem-byte-range-induction query count)
           :in-theory (disable mem-allowed-p mem-ordered-p mem-map
                               mem-allowed-point-lookup mem-allowed-p-needs-first-byte
                               mem-low-bits mem-permits-p (:definition nfix)))
   ("Subgoal *1/2"
    :use ((:instance mem-allowed-p-cons (addr query) (len count) (perm request))
          (:instance mem-allowed-p-cons (addr query) (len count) (perm request)
                     (mem (mem-map addr len perm mem)))))))

(defthm mem-map-empty
  (implies (zp len)
           (equal (mem-map addr len perm mem) mem)))

(defthm mem-unmap-empty
  (implies (zp len)
           (equal (mem-unmap addr len mem) mem)))

(local
 (defthm mem-nfix-zero-when-not-positive
   (implies (not (posp n))
            (equal (nfix n) 0))))

(local
 (defthm mem-allowed-p-after-map-contained-exact
   (implies (and (mem-ordered-p mem) (posp count)
                 (<= (nfix addr) (nfix query))
                 (<= (+ (nfix query) (nfix count))
                     (+ (nfix addr) (nfix len))))
            (equal (mem-allowed-p query count request (mem-map addr len perm mem))
                   (mem-permits-p (mem-low-bits 3 perm) (mem-low-bits 3 request))))
   :hints (("Goal" :do-not-induct t
                   :in-theory (disable mem-allowed-p mem-ordered-p mem-map
                                       mem-allowed-point-lookup
                                       mem-low-bits mem-permits-p (:definition nfix))
                   :use (:instance mem-allowed-p-cons
                                   (addr query) (len count) (perm request)
                                   (mem (mem-map addr len perm mem)))))))

(local
 (defthm mem-allowed-p-split-at-addresses
   (implies
    (and (mem-ordered-p mem)
         (integerp first-cut) (integerp second-cut)
         (<= (nfix query) first-cut) (<= first-cut second-cut)
         (<= second-cut (+ (nfix query) (nfix count))))
    (equal (mem-allowed-p query count request mem)
           (and (mem-allowed-p query (- first-cut (nfix query)) request mem)
                (mem-allowed-p first-cut (- second-cut first-cut) request mem)
                (mem-allowed-p second-cut
                               (- (+ (nfix query) (nfix count)) second-cut)
                               request mem))))
   :hints
   (("Goal" :in-theory (disable mem-allowed-p mem-ordered-p (:definition nfix))
            :use ((:instance mem-allowed-p-append
                             (addr query) (perm request)
                             (left (- first-cut (nfix query)))
                             (right (- (+ (nfix query) (nfix count)) first-cut)))
                  (:instance mem-allowed-p-append
                             (addr first-cut) (perm request)
                             (left (- second-cut first-cut))
                             (right (- (+ (nfix query) (nfix count)) second-cut))))))
   :rule-classes nil))

; If a query intersects an installed mapping, check its unchanged prefix,
; its new permission bits and its unchanged suffix.
(defthmd mem-allowed-p-after-map
  (implies
   (mem-ordered-p mem)
   (equal
    (mem-allowed-p query count request (mem-map addr len perm mem))
    (let* ((query-start (nfix query))
           (query-end (+ query-start (nfix count)))
           (changed-start (max query-start (nfix addr)))
           (changed-end (min query-end (+ (nfix addr) (nfix len)))))
      (if (< changed-start changed-end)
          (and (mem-allowed-p query (- changed-start query-start) request mem)
               (mem-permits-p (mem-low-bits 3 perm) (mem-low-bits 3 request))
               (mem-allowed-p changed-end (- query-end changed-end) request mem))
        (mem-allowed-p query count request mem)))))
  :hints
  (("Goal"
    :do-not-induct t
    :cases ((zp count) (zp len))
    :in-theory (disable mem-allowed-p mem-ordered-p mem-map
                        mem-allowed-point-lookup mem-allowed-p-needs-first-byte
                        mem-low-bits mem-permits-p (:definition nfix))
    :use (:instance mem-allowed-p-split-at-addresses
                    (first-cut (max (nfix query) (nfix addr)))
                    (second-cut (min (+ (nfix query) (nfix count))
                                     (+ (nfix addr) (nfix len))))
                    (mem (mem-map addr len perm mem))))))

; Removing a mapping preserves a permission check exactly when the query
; was allowed already and its intersection with the removed part is empty.
(defthmd mem-allowed-p-after-unmap-range
  (implies
   (mem-ordered-p mem)
   (equal
    (mem-allowed-p query count request (mem-unmap addr len mem))
    (and (<= (min (+ (nfix query) (nfix count)) (+ (nfix addr) (nfix len)))
             (max (nfix query) (nfix addr)))
         (mem-allowed-p query count request mem))))
  :hints
  (("Goal" :induct (mem-byte-range-induction query count)
           :in-theory (disable mem-allowed-p mem-ordered-p mem-unmap
                               mem-allowed-point-lookup mem-allowed-p-needs-first-byte
                               mem-low-bits mem-permits-p (:definition nfix)))
   ("Subgoal *1/2"
    :use ((:instance mem-allowed-p-cons (addr query) (len count) (perm request))
          (:instance mem-allowed-p-cons (addr query) (len count) (perm request)
                     (mem (mem-unmap addr len mem)))))))

; Reads and writes to disjoint intervals.

; Reading a list outside a little-endian write keeps the same bytes.
(defthm mem-read-bytes-after-disjoint-write
  (implies (or (<= (+ (nfix read-addr) (nfix read-n)) (nfix write-addr))
               (<= (+ (nfix write-addr) (nfix write-n)) (nfix read-addr)))
           (equal (mem-read-bytes read-addr read-n
                                  (mem-write write-addr write-n x mem))
                  (mem-read-bytes read-addr read-n mem)))
  :hints (("Goal" :induct (mem-byte-range-induction read-addr read-n)
                  :in-theory (e/d (mem-read-bytes-cons)
                                  (mem-read-bytes mem-read-byte mem-write
                                                  (:definition nfix))))))

(local
 (defthm mem-read-by-place-after-disjoint-write-bytes
   (implies (and (natp read-addr)
                 (or (<= (+ read-addr (nfix n)) (nfix write-addr))
                     (<= (+ (nfix write-addr) (len bytes)) read-addr)))
            (equal (mem-read-by-place read-addr n
                                      (mem-write-bytes write-addr bytes mem))
                   (mem-read-by-place read-addr n mem)))
   :hints (("Goal" :induct (mem-read-by-place read-addr n mem)
                   :in-theory (disable mem-read-byte mem-write-bytes)))))

; A little-endian read outside a list write keeps the same value.
(defthm mem-read-after-disjoint-write-bytes
  (implies (or (<= (+ (nfix read-addr) (nfix n)) (nfix write-addr))
               (<= (+ (nfix write-addr) (len bytes)) (nfix read-addr)))
           (equal (mem-read read-addr n (mem-write-bytes write-addr bytes mem))
                  (mem-read read-addr n mem)))
  :hints (("Goal" :in-theory (disable mem-read mem-read-by-place mem-write-bytes
                                     (:definition nfix)))))

; Writes with disjoint destinations commute.
(defthmd mem-write-commutes-with-disjoint-write
  (implies (or (<= (+ (nfix addr) (nfix len)) (nfix other))
               (<= (+ (nfix other) (nfix other-len)) (nfix addr)))
           (equal (mem-write addr len x (mem-write other other-len y mem))
                  (mem-write other other-len y (mem-write addr len x mem))))
  :hints
  (("Goal"
    :induct (mem-write addr len x mem)
    :expand ((:free (index) (mem-write addr len x index)))
    :in-theory (disable (:definition mem-write) mem-write-byte
                        (:definition nfix) ash acl2::ash-to-floor))
   ("Subgoal *1/2"
    :use (:instance mem-write-byte-commutes-with-disjoint-write
                    (point (nfix addr)) (byte x) (addr other)
                    (len other-len) (x y)))))

; List writes with disjoint destinations commute.
(defthmd mem-write-bytes-commutes-with-disjoint-write-bytes
  (implies (or (<= (+ (nfix addr) (len bytes)) (nfix other))
               (<= (+ (nfix other) (len other-bytes)) (nfix addr)))
           (equal (mem-write-bytes addr bytes (mem-write-bytes other other-bytes mem))
                  (mem-write-bytes other other-bytes (mem-write-bytes addr bytes mem))))
  :hints
  (("Goal"
    :induct (mem-write-bytes addr bytes mem)
    :expand ((:free (index) (mem-write-bytes addr bytes index)))
    :in-theory (disable (:definition mem-write-bytes) mem-write-byte
                        (:definition nfix)))
   ("Subgoal *1/2"
    :use (:instance mem-write-byte-commutes-with-disjoint-write-bytes
                    (point (nfix addr)) (byte (car bytes)) (addr other)
                    (bytes other-bytes)))))

; A little-endian write and a disjoint list write commute.
(defthmd mem-write-commutes-with-disjoint-write-bytes
  (implies (or (<= (+ (nfix addr) (nfix len)) (nfix other))
               (<= (+ (nfix other) (len bytes)) (nfix addr)))
           (equal (mem-write addr len x (mem-write-bytes other bytes mem))
                  (mem-write-bytes other bytes (mem-write addr len x mem))))
  :hints
  (("Goal"
    :induct (mem-write addr len x mem)
    :expand ((:free (index) (mem-write addr len x index)))
    :in-theory (disable (:definition mem-write) mem-write-bytes mem-write-byte
                        (:definition nfix) ash acl2::ash-to-floor))
   ("Subgoal *1/2"
    :use (:instance mem-write-byte-commutes-with-disjoint-write-bytes
                    (point (nfix addr)) (byte x) (addr other)))))

; List reads across a mapping change.

(local
 (defthm mem-read-bytes-of-address-fix
   (equal (mem-read-bytes (nfix addr) n mem) (mem-read-bytes addr n mem))
   :hints (("Goal" :in-theory (disable mem-read-bytes-reversed)))))

; Split a list read into two adjacent intervals.
(defthmd mem-read-bytes-append
  (implies (and (natp left) (natp right))
           (equal (mem-read-bytes addr (+ left right) mem)
                  (append (mem-read-bytes addr left mem)
                          (mem-read-bytes (+ (nfix addr) left) right mem))))
  :hints (("Goal" :induct (mem-byte-range-induction addr left)
                  :in-theory (e/d (mem-read-bytes-cons)
                                  (mem-read-bytes mem-read-byte (:definition nfix))))))

(local
 (defthm mem-make-list-ac-cons
   (equal (make-list-ac n val (cons val acc))
          (cons val (make-list-ac n val acc)))
   :hints (("Goal" :induct (make-list-ac n val acc)))))

(local
 (defthm mem-make-list-ac-when-positive
   (implies (posp n)
            (equal (make-list-ac n val nil)
                   (cons val (make-list-ac (1- n) val nil))))
   :hints (("Goal" :expand ((make-list-ac n val nil))))))

(local
 (defthm mem-true-listp-of-make-list-ac
   (implies (true-listp acc)
            (true-listp (make-list-ac n val acc)))
   :hints (("Goal" :induct (make-list-ac n val acc)))))

; A list read inside an installed mapping returns a list of zero bytes.
(defthm mem-read-bytes-after-map-contained
  (implies (and (mem-ordered-p mem)
                (<= (nfix addr) (nfix query))
                (<= (+ (nfix query) (nfix count))
                    (+ (nfix addr) (nfix len))))
           (equal (mem-read-bytes query count (mem-map addr len perm mem))
                  (make-list (nfix count) :initial-element 0)))
  :hints (("Goal" :induct (mem-byte-range-induction query count)
                  :in-theory (e/d (mem-read-bytes-cons)
                                  (mem-read-bytes mem-read-byte mem-map mem-ordered-p
                                                  (:definition nfix))))))

; A list read outside an installed mapping keeps its value.
(defthm mem-read-bytes-after-disjoint-map
  (implies (and (mem-ordered-p mem)
                (or (<= (+ (nfix query) (nfix count)) (nfix addr))
                    (<= (+ (nfix addr) (nfix len)) (nfix query))))
           (equal (mem-read-bytes query count (mem-map addr len perm mem))
                  (mem-read-bytes query count mem)))
  :hints (("Goal" :induct (mem-byte-range-induction query count)
                  :in-theory (e/d (mem-read-bytes-cons)
                                  (mem-read-bytes mem-read-byte mem-map mem-ordered-p
                                                  (:definition nfix))))))

; Reading an unmapped interval and reading the same interval freshly
; mapped yield the same bytes.
(defthm mem-read-bytes-after-unmap-equivalent-map
  (implies (mem-ordered-p mem)
           (equal (mem-read-bytes query count (mem-unmap addr len mem))
                  (mem-read-bytes query count (mem-map addr len perm mem))))
  :hints (("Goal" :induct (mem-byte-range-induction query count)
                  :in-theory (e/d (mem-read-bytes-cons)
                                  (mem-read-bytes mem-read-byte mem-map mem-unmap
                                                  mem-ordered-p (:definition nfix)))))
  :rule-classes nil)

; A list read inside a removed mapping returns a list of zero bytes.
(defthm mem-read-bytes-after-unmap-contained
  (implies (and (mem-ordered-p mem)
                (<= (nfix addr) (nfix query))
                (<= (+ (nfix query) (nfix count))
                    (+ (nfix addr) (nfix len))))
           (equal (mem-read-bytes query count (mem-unmap addr len mem))
                  (make-list (nfix count) :initial-element 0)))
  :hints (("Goal" :in-theory (disable mem-ordered-p mem-read-bytes mem-unmap mem-map
                                      (:definition nfix))
                  :use (:instance mem-read-bytes-after-unmap-equivalent-map (perm 0)))))

; A list read outside a removed mapping keeps its value.
(defthm mem-read-bytes-after-disjoint-unmap
  (implies (and (mem-ordered-p mem)
                (or (<= (+ (nfix query) (nfix count)) (nfix addr))
                    (<= (+ (nfix addr) (nfix len)) (nfix query))))
           (equal (mem-read-bytes query count (mem-unmap addr len mem))
                  (mem-read-bytes query count mem)))
  :hints (("Goal" :in-theory (disable mem-ordered-p mem-read-bytes mem-unmap mem-map
                                      (:definition nfix))
                  :use (:instance mem-read-bytes-after-unmap-equivalent-map (perm 0)))))

(local
 (defthm mem-read-bytes-of-length-fix
   (equal (mem-read-bytes addr (nfix n) mem)
          (mem-read-bytes addr n mem))
   :hints (("Goal" :in-theory (disable mem-read-bytes) :cases ((posp n))))))

(local
 (defthm mem-read-bytes-split-at-addresses
   (implies
    (and (integerp first-cut) (integerp second-cut)
         (<= (nfix query) first-cut) (<= first-cut second-cut)
         (<= second-cut (+ (nfix query) (nfix count))))
    (equal (mem-read-bytes query count mem)
           (append (mem-read-bytes query (- first-cut (nfix query)) mem)
                   (mem-read-bytes first-cut (- second-cut first-cut) mem)
                   (mem-read-bytes second-cut
                                   (- (+ (nfix query) (nfix count)) second-cut)
                                   mem))))
   :hints
   (("Goal" :in-theory (disable mem-read-bytes (:definition nfix))
            :use ((:instance mem-read-bytes-append
                             (addr query)
                             (left (- first-cut (nfix query)))
                             (right (- (+ (nfix query) (nfix count)) first-cut)))
                  (:instance mem-read-bytes-append
                             (addr first-cut)
                             (left (- second-cut first-cut))
                             (right (- (+ (nfix query) (nfix count)) second-cut))))))
   :rule-classes nil))

; A mapping change clears just the intersection with the read range.
(defthmd mem-read-bytes-after-map
  (implies
   (mem-ordered-p mem)
   (equal
    (mem-read-bytes query count (mem-map addr len perm mem))
    (let* ((query-start (nfix query))
           (query-end (+ query-start (nfix count)))
           (changed-start (max query-start (nfix addr)))
           (changed-end (min query-end (+ (nfix addr) (nfix len)))))
      (if (< changed-start changed-end)
          (append (mem-read-bytes query (- changed-start query-start) mem)
                  (make-list (- changed-end changed-start) :initial-element 0)
                  (mem-read-bytes changed-end (- query-end changed-end) mem))
        (mem-read-bytes query count mem)))))
  :hints
  (("Goal"
    :do-not-induct t
    :cases ((zp count) (zp len))
    :in-theory (disable mem-read-bytes mem-ordered-p mem-map (:definition nfix))
    :use (:instance mem-read-bytes-split-at-addresses
                    (first-cut (max (nfix query) (nfix addr)))
                    (second-cut (min (+ (nfix query) (nfix count))
                                     (+ (nfix addr) (nfix len))))
                    (mem (mem-map addr len perm mem))))))

(defthmd mem-read-bytes-after-unmap
  (implies
   (mem-ordered-p mem)
   (equal
    (mem-read-bytes query count (mem-unmap addr len mem))
    (let* ((query-start (nfix query))
           (query-end (+ query-start (nfix count)))
           (changed-start (max query-start (nfix addr)))
           (changed-end (min query-end (+ (nfix addr) (nfix len)))))
      (if (< changed-start changed-end)
          (append (mem-read-bytes query (- changed-start query-start) mem)
                  (make-list (- changed-end changed-start) :initial-element 0)
                  (mem-read-bytes changed-end (- query-end changed-end) mem))
        (mem-read-bytes query count mem)))))
  :hints (("Goal" :in-theory (disable mem-ordered-p mem-read-bytes mem-unmap mem-map
                                      (:definition nfix))
                  :use ((:instance mem-read-bytes-after-unmap-equivalent-map (perm 0))
                        (:instance mem-read-bytes-after-map (perm 0))))))

; Little-endian reads across a mapping change.

(defthm mem-read-empty
  (implies (zp count)
           (equal (mem-read addr count mem) 0)))

(local
 (defthm mem-read-by-place-append
   (implies (and (natp addr) (natp left) (natp right))
            (equal (mem-read-by-place addr (+ left right) mem)
                   (+ (mem-read-by-place addr left mem)
                      (* (expt 256 left)
                         (mem-read-by-place (+ addr left) right mem)))))
   :hints (("Goal" :induct (mem-byte-range-induction addr left)
                   :in-theory (disable mem-read-byte)))))

; Split a little-endian read into a low part and a high part.
(defthmd mem-read-append
  (implies (and (natp left) (natp right))
           (equal (mem-read addr (+ left right) mem)
                  (+ (mem-read addr left mem)
                     (* (expt 256 left)
                        (mem-read (+ (nfix addr) left) right mem)))))
  :hints (("Goal" :in-theory (disable mem-read mem-read-by-place
                                     (:definition nfix)))))

; A little-endian read inside an installed mapping is zero.
(defthm mem-read-after-map-contained
  (implies (and (mem-ordered-p mem)
                (<= (nfix addr) (nfix query))
                (<= (+ (nfix query) (nfix count))
                    (+ (nfix addr) (nfix len))))
           (equal (mem-read query count (mem-map addr len perm mem)) 0))
  :hints (("Goal" :cases ((zp count) (zp len))
                  :in-theory (disable mem-ordered-p mem-map
                                      mem-read-as-little-endian mem-read-value)
                  :use (:instance mem-read-value-of-map-range
                                  (addr (nfix addr)) (read-addr (nfix query))
                                  (len (nfix len)) (n count) (shift 0) (acc 0)))))

(local
 (defthm mem-read-by-place-after-disjoint-map
   (implies (and (mem-ordered-p mem)
                 (natp query)
                 (or (<= (+ query (nfix count)) (nfix addr))
                     (<= (+ (nfix addr) (nfix len)) query)))
            (equal (mem-read-by-place query count (mem-map addr len perm mem))
                   (mem-read-by-place query count mem)))
   :hints (("Goal" :induct (mem-read-by-place query count mem)
                   :in-theory (disable mem-read-byte mem-ordered-p mem-map)))))

; A little-endian read outside an installed mapping keeps its value.
(defthm mem-read-after-disjoint-map
  (implies (and (mem-ordered-p mem)
                (or (<= (+ (nfix query) (nfix count)) (nfix addr))
                    (<= (+ (nfix addr) (nfix len)) (nfix query))))
           (equal (mem-read query count (mem-map addr len perm mem))
                  (mem-read query count mem)))
  :hints (("Goal" :in-theory (disable mem-ordered-p mem-map mem-read
                                     mem-read-by-place (:definition nfix)))))

(local
 (defthm mem-read-by-place-after-unmap-equivalent-map
   (implies (mem-ordered-p mem)
            (equal (mem-read-by-place query count (mem-unmap addr len mem))
                   (mem-read-by-place query count (mem-map addr len perm mem))))
   :hints (("Goal" :induct (mem-read-by-place query count mem)
                   :in-theory (disable mem-read-byte mem-ordered-p mem-map mem-unmap)))
   :rule-classes nil))

; The numeric observations of a removed interval are the same as those
; of an interval freshly mapped at the same addresses.
(defthm mem-read-after-unmap-equivalent-map
  (implies (mem-ordered-p mem)
           (equal (mem-read query count (mem-unmap addr len mem))
                  (mem-read query count (mem-map addr len perm mem))))
  :hints (("Goal" :in-theory (disable mem-ordered-p mem-unmap mem-map mem-read
                                     mem-read-by-place (:definition nfix))
                  :use (:instance mem-read-by-place-after-unmap-equivalent-map
                                  (query (nfix query)))))
  :rule-classes nil)

; A little-endian read outside a removed mapping keeps its value.
(defthm mem-read-after-disjoint-unmap
  (implies (and (mem-ordered-p mem)
                (or (<= (+ (nfix query) (nfix count)) (nfix addr))
                    (<= (+ (nfix addr) (nfix len)) (nfix query))))
           (equal (mem-read query count (mem-unmap addr len mem))
                  (mem-read query count mem)))
  :hints (("Goal" :in-theory (disable mem-ordered-p mem-read mem-unmap mem-map
                                     mem-read-as-little-endian (:definition nfix))
                  :use (:instance mem-read-after-unmap-equivalent-map (perm 0)))))

; A little-endian read inside a removed mapping is zero.
(defthm mem-read-after-unmap-contained
  (implies (and (mem-ordered-p mem)
                (<= (nfix addr) (nfix query))
                (<= (+ (nfix query) (nfix count))
                    (+ (nfix addr) (nfix len))))
           (equal (mem-read query count (mem-unmap addr len mem)) 0))
  :hints (("Goal" :in-theory (disable mem-ordered-p mem-read mem-unmap mem-map
                                     mem-read-as-little-endian (:definition nfix))
                  :use (:instance mem-read-after-unmap-equivalent-map (perm 0)))))

(local
 (defthm mem-read-of-length-fix
   (equal (mem-read addr (nfix n) mem) (mem-read addr n mem))
   :hints (("Goal" :in-theory (disable mem-read mem-read-as-little-endian)
                   :cases ((posp n))))))

(local
 (defthm mem-read-split-at-addresses
   (implies
    (and (integerp first-cut) (integerp second-cut)
         (<= (nfix query) first-cut) (<= first-cut second-cut)
         (<= second-cut (+ (nfix query) (nfix count))))
    (equal (mem-read query count mem)
           (+ (mem-read query (- first-cut (nfix query)) mem)
              (* (expt 256 (- first-cut (nfix query)))
                 (mem-read first-cut (- second-cut first-cut) mem))
              (* (expt 256 (- second-cut (nfix query)))
                 (mem-read second-cut (- (+ (nfix query) (nfix count)) second-cut)
                           mem)))))
   :hints
   (("Goal"
     :in-theory (disable mem-read mem-read-as-little-endian (:definition nfix))
     :use ((:instance mem-read-append
                      (addr query)
                      (left (- first-cut (nfix query)))
                      (right (- (+ (nfix query) (nfix count)) first-cut)))
           (:instance mem-read-append
                      (addr first-cut)
                      (left (- second-cut first-cut))
                      (right (- (+ (nfix query) (nfix count)) second-cut))))))
   :rule-classes nil))

; A mapping change zeroes the corresponding places of a little-endian
; value, preserving the low and high parts outside the intersection.
(defthmd mem-read-after-map-range
  (implies
   (mem-ordered-p mem)
   (equal
    (mem-read query count (mem-map addr len perm mem))
    (let* ((query-start (nfix query))
           (query-end (+ query-start (nfix count)))
           (changed-start (max query-start (nfix addr)))
           (changed-end (min query-end (+ (nfix addr) (nfix len)))))
      (if (< changed-start changed-end)
          (+ (mem-read query (- changed-start query-start) mem)
             (* (expt 256 (- changed-end query-start))
                (mem-read changed-end (- query-end changed-end) mem)))
        (mem-read query count mem)))))
  :hints
  (("Goal"
    :do-not-induct t
    :cases ((zp count) (zp len))
    :in-theory (disable mem-read mem-ordered-p mem-map mem-read-as-little-endian
                        (:definition nfix))
    :use (:instance mem-read-split-at-addresses
                    (first-cut (max (nfix query) (nfix addr)))
                    (second-cut (min (+ (nfix query) (nfix count))
                                     (+ (nfix addr) (nfix len))))
                    (mem (mem-map addr len perm mem))))))

(defthmd mem-read-after-unmap-range
  (implies
   (mem-ordered-p mem)
   (equal
    (mem-read query count (mem-unmap addr len mem))
    (let* ((query-start (nfix query))
           (query-end (+ query-start (nfix count)))
           (changed-start (max query-start (nfix addr)))
           (changed-end (min query-end (+ (nfix addr) (nfix len)))))
      (if (< changed-start changed-end)
          (+ (mem-read query (- changed-start query-start) mem)
             (* (expt 256 (- changed-end query-start))
                (mem-read changed-end (- query-end changed-end) mem)))
        (mem-read query count mem)))))
  :hints
  (("Goal"
    :in-theory (disable mem-read mem-ordered-p mem-unmap mem-map
                        mem-read-as-little-endian (:definition nfix))
    :use ((:instance mem-read-after-unmap-equivalent-map (perm 0))
          (:instance mem-read-after-map-range (perm 0))))))

; Clearing contents while keeping the mappings.

(local
 (defun mem-clear-byte-induction (point start height bytes)
   (declare (xargs :measure (nfix height)
                   :guard (and (integerp point) (integerp start))
                   :verify-guards t))
   (if (not (posp height))
       bytes
     (let* ((child-height (1- height))
            (middle (+ start (mem-span child-height))))
       (if (< point middle)
           (mem-clear-byte-induction point start child-height
                                     (mbe :logic (car bytes) :exec (and (consp bytes) (car bytes))))
         (mem-clear-byte-induction point middle child-height
                                   (mbe :logic (cdr bytes) :exec (and (consp bytes) (cdr bytes)))))))))

(local
 (defthm mem-byte-at-of-cleared-bytes
   (implies (and (natp height) (integerp point) (integerp start)
                 (integerp lo) (integerp hi) (< lo hi)
                 (<= start point) (< point (+ start (mem-span height))))
            (equal (mem-byte-at (- point start) height
                                (mem-clear-bytes lo hi start height bytes))
                   (if (and (<= lo point) (< point hi))
                       0
                     (mem-byte-at (- point start) height bytes))))
   :hints
   (("Goal"
     :induct (mem-clear-byte-induction point start height bytes)
     :expand ((mem-clear-bytes lo hi start height bytes))
     :in-theory (disable (:definition mem-clear-bytes) (:definition mem-byte-at)
                         mem-span mem-span-is-expt mem-join-bytes
                         mem-low-bits))
    ("Subgoal *1/1"
     :in-theory (enable mem-clear-bytes mem-byte-at))
    ("Subgoal *1/2" :use mem-span-double)
    ("Subgoal *1/3" :use mem-span-double))))

(local
 (defthm mem-block-observation-of-cleared-bytes
   (implies (and (natp (mem-block-height block))
                 (integerp addr) (integerp lo) (integerp hi) (< lo hi))
            (equal
             (mem-block-observation
              addr bytep
              (mem-block (mem-block-start block) (mem-block-height block)
                         (mem-block-perm block)
                         (mem-clear-bytes lo hi (mem-block-start block)
                                          (mem-block-height block)
                                          (mem-block-bytes block))))
             (if (and bytep (<= lo addr) (< addr hi))
                 0
               (mem-block-observation addr bytep block))))
   :hints
   (("Goal"
     :in-theory (disable mem-block-start mem-block-height mem-block-perm
                         mem-block-bytes mem-block mem-span mem-span-is-expt
                         mem-clear-bytes mem-byte-at
                         mem-byte-at-at-internal-node)))))

(local
 (defthm mem-index-observation-of-clear
   (implies (and (mem-index-in-bounds-p index lower upper)
                 (integerp addr) (integerp lo) (integerp hi) (< lo hi))
            (equal (mem-index-observation addr bytep (mem-clear-in-index lo hi index))
                   (if (and bytep (<= lo addr) (< addr hi))
                       0
                     (mem-index-observation addr bytep index))))
   :hints
   (("Goal"
     :induct (mem-index-in-bounds-p index lower upper)
     :expand ((:free (lower upper) (mem-index-in-bounds-p index lower upper))
              (mem-clear-in-index lo hi index)
              (mem-index-observation addr bytep index))
     :in-theory (disable (:definition mem-index-in-bounds-p)
                         (:definition mem-clear-in-index)
                         mem-block-start mem-block-end mem-block-height mem-block-perm
                         mem-block-bytes mem-block mem-block-observation mem-clear-bytes
                         mem-index-in-bounds-weaken-lower
                         mem-index-in-bounds-weaken-upper)))))

(local
 (defthm mem-index-observation-of-zero
   (implies (mem-ordered-p mem)
            (equal (mem-index-observation (nfix point) bytep (mem-zero addr len mem))
                   (if (and bytep (<= (nfix addr) (nfix point))
                            (< (nfix point) (+ (nfix addr) (nfix len))))
                       0
                     (mem-index-observation (nfix point) bytep mem))))
   :hints (("Goal" :in-theory (disable mem-index-in-bounds-p mem-index-observation
                                       mem-clear-in-index (:definition nfix))))))

; Clearing a range zeroes its bytes and preserves the bytes outside it.
(defthm mem-read-byte-after-zero
  (implies (mem-ordered-p mem)
           (equal (mem-read-byte point (mem-zero addr len mem))
                  (if (and (<= (nfix addr) (nfix point))
                           (< (nfix point) (+ (nfix addr) (nfix len))))
                      0
                    (mem-read-byte point mem))))
  :hints
  (("Goal"
    :in-theory (disable mem-read-byte mem-ordered-p mem-zero mem-index-observation
                        (:definition nfix))
    :use ((:instance mem-observation-of-read-byte (addr point))
          (:instance mem-observation-of-read-byte (addr point)
                     (mem (mem-zero addr len mem)))))))

(local
 (defthm mem-allowed-point-after-zero
   (implies (mem-ordered-p mem)
            (equal (mem-allowed-p point 1 request (mem-zero addr len mem))
                   (mem-allowed-p point 1 request mem)))
   :hints
   (("Goal"
     :in-theory (disable mem-ordered-p mem-zero mem-allowed-p
                         mem-permits-p mem-low-bits mem-index-observation
                         mem-allowed-point-lookup (:definition nfix))
     :use ((:instance mem-observation-of-point-permissions
                      (addr point) (perm request))
           (:instance mem-observation-of-point-permissions
                      (addr point) (perm request)
                      (mem (mem-zero addr len mem))))))))

; Clearing a range preserves its mappings and all access permissions.
(defthm mem-allowed-p-after-zero
  (implies (mem-ordered-p mem)
           (equal (mem-allowed-p query count request (mem-zero addr len mem))
                  (mem-allowed-p query count request mem)))
  :hints
  (("Goal" :induct (mem-byte-range-induction query count)
           :in-theory (disable mem-allowed-p mem-ordered-p mem-zero
                               mem-allowed-point-lookup mem-allowed-p-needs-first-byte
                               mem-permits-p mem-low-bits (:definition nfix)))
   ("Subgoal *1/2"
    :use ((:instance mem-allowed-p-cons (addr query) (len count) (perm request))
          (:instance mem-allowed-p-cons (addr query) (len count) (perm request)
                     (mem (mem-zero addr len mem)))))))

; Writes to unmapped intervals.

(defthm mem-overlap-p-empty
  (implies (zp n)
           (not (mem-overlap-p addr n mem))))

; A nonempty interval intersects memory if its first byte or its tail
; intersects memory.
(defthmd mem-overlap-p-cons
  (implies (and (mem-ordered-p mem) (posp len))
           (equal (mem-overlap-p addr len mem)
                  (or (mem-allowed-p addr 1 0 mem)
                      (mem-overlap-p (1+ (nfix addr)) (1- len) mem))))
  :hints
  (("Goal"
    :do-not-induct t
    :in-theory (disable mem-overlap-p mem-allowed-p mem-ordered-p
                        mem-allowed-point-lookup mem-overlap-witness
                        mem-allowed-p-of-address-fix
                        (:definition nfix))
    :use
    ((:instance mem-allowed-p-of-address-fix (n 1) (perm 0))
     (:instance mem-overlap-witness-is-mapped)
     (:instance mem-overlap-witness-is-mapped
                (addr (1+ (nfix addr))) (len (1- len)))
     (:instance mem-overlap-from-mapped-point (point (nfix addr)))
     (:instance mem-overlap-from-mapped-point
                (point (mem-overlap-witness (1+ (nfix addr))
                                            (+ (nfix addr) len) mem)))
     (:instance mem-overlap-from-mapped-point
                (addr (1+ (nfix addr))) (len (1- len))
                (point (mem-overlap-witness (nfix addr)
                                            (+ (nfix addr) len) mem)))))))

; A numeric write whose entire destination is unmapped leaves the
; memory unchanged.
(defthm mem-write-unmapped
  (implies (and (mem-ordered-p mem) (not (mem-overlap-p addr len mem)))
           (equal (mem-write addr len x mem) mem))
  :hints
  (("Goal" :induct (mem-write addr len x mem)
           :expand ((:free (index) (mem-write addr len x index)))
           :in-theory (disable (:definition mem-write) mem-write-byte
                               mem-overlap-p mem-ordered-p mem-allowed-p
                               mem-allowed-point-lookup (:definition nfix)
                               ash acl2::ash-to-floor))
   ("Subgoal *1/2" :use (:instance mem-overlap-p-cons))))

; A list write whose entire destination is unmapped leaves the memory
; unchanged.
(defthm mem-write-bytes-unmapped
  (implies (and (mem-ordered-p mem)
                (not (mem-overlap-p addr (len bytes) mem)))
           (equal (mem-write-bytes addr bytes mem) mem))
  :hints
  (("Goal" :induct (mem-write-bytes addr bytes mem)
           :expand ((:free (index) (mem-write-bytes addr bytes index)))
           :in-theory (disable (:definition mem-write-bytes) mem-write-byte
                               mem-overlap-p mem-ordered-p mem-allowed-p
                               mem-allowed-point-lookup (:definition nfix)))
   ("Subgoal *1/2" :use (:instance mem-overlap-p-cons (len (len bytes))))))

; The widths of memory observations.

(defthm mem-read-byte-natural
  (natp (mem-read-byte addr mem))
  :hints (("Goal" :in-theory (disable mem-read-byte mem-read-byte-type)
                  :use mem-read-byte-type))
  :rule-classes :type-prescription)

(local
 (defthm mem-read-by-place-natural
   (natp (mem-read-by-place addr count mem))
   :hints (("Goal" :induct (mem-read-by-place addr count mem)
                   :in-theory (disable mem-read-byte)))
   :rule-classes :type-prescription))

(local
 (defund mem-read-limit (count)
   (declare (xargs :verify-guards t))
   (expt 256 (nfix count))))

(local
 (defthm mem-read-limit-empty
   (implies (zp count)
            (equal (mem-read-limit count) 1))
   :hints (("Goal" :in-theory (enable mem-read-limit)))))

(local
 (defthm mem-read-limit-step
   (implies (posp count)
            (equal (mem-read-limit count)
                   (* 256 (mem-read-limit (1- count)))))
   :hints (("Goal" :in-theory (enable mem-read-limit)
                   :expand ((expt 256 count))))
   :rule-classes nil))

(local
 (defthm mem-read-by-place-bound
   (<= (mem-read-by-place addr count mem)
       (1- (mem-read-limit count)))
   :hints
   (("Goal"
     :induct (mem-read-by-place addr count mem)
     :in-theory (disable mem-read-byte mem-read-byte-type))
    ("Subgoal *1/2"
     :use (mem-read-byte-type mem-read-limit-step)))))

; A numeric read is an unsigned value of the requested byte width.
(defthm mem-read-type
  (unsigned-byte-p (* 8 (nfix count)) (mem-read addr count mem))
  :hints
  (("Goal"
    :in-theory (e/d (mem-read-limit)
                    (mem-read mem-read-by-place mem-read-by-place-bound
                              (:definition nfix) (:definition expt)))
    :use ((:instance mem-read-by-place-bound (addr (nfix addr)))
          (:instance acl2::|(expt (expt x m) n)|
                     (acl2::x 2) (acl2::m 8) (acl2::n (nfix count)))))))

; Every element returned by a list read is already an octet.
(defthm mem-octets-of-read-bytes
  (equal (mem-octets (mem-read-bytes addr n mem))
         (mem-read-bytes addr n mem))
  :hints (("Goal" :induct (mem-byte-range-induction addr n)
                  :in-theory (e/d (mem-read-bytes-cons)
                                  (mem-read-bytes mem-low-bits mem-read-byte
                                                  (:definition nfix))))))
