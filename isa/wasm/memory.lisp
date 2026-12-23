(in-package "BOYMOO-ISA")

(include-book "../bits/bits")

; The WebAssembly Core Specification 2.0 sections "Memories" and
; "Memory Instances" describe memory as bytes indexed by an unsigned
; address. A sparse tree covers the 2^32 byte addresses. Its internal
; nodes are pairs of children, and an atom denotes a uniform subtree.
; An absent byte is zero. The page count supplies a separate bound.

; The subtree on the chosen side, with a uniform value on either side
; of a uniform subtree.
(defun wasm-trie-child (rightp tree)
  (if (consp tree)
      (if rightp (cdr tree) (car tree))
    tree))

; The parent of two subtrees, compressed when both are uniformly equal.
(defun wasm-trie-node (left right)
  (if (and (atom left) (equal left right))
      left
    (cons left right)))

; The value at INDEX in a tree covering 2^DEPTH indices from zero.
(defun wasm-trie-ref (depth index tree)
  (declare (xargs :measure (nfix depth)))
  (if (or (zp depth) (atom tree))
      tree
    (let* ((half (ash 1 (1- depth)))
           (index (nfix index)))
      (if (< index half)
          (wasm-trie-ref (1- depth) index (car tree))
        (wasm-trie-ref (1- depth) (- index half) (cdr tree))))))

; A tree with INDEX set to VALUE and its other entries retained.
(defun wasm-trie-put (depth index value tree)
  (declare (xargs :measure (nfix depth)))
  (if (zp depth)
      value
    (let* ((half (ash 1 (1- depth)))
           (index (nfix index))
           (left (wasm-trie-child nil tree))
           (right (wasm-trie-child t tree)))
      (if (< index half)
          (wasm-trie-node (wasm-trie-put (1- depth) index value left)
                          right)
        (wasm-trie-node left
                        (wasm-trie-put (1- depth) (- index half)
                                       value right))))))

; The tree with the half-open interval [START, END) filled with VALUE.
(defun wasm-trie-fill (depth start end value tree)
  (declare (xargs :measure (nfix depth)))
  (cond ((<= end start) tree)
        ((or (zp depth)
             (and (equal start 0) (<= (ash 1 depth) end)))
         value)
        (t
         (let ((half (ash 1 (1- depth))))
           (wasm-trie-node
            (wasm-trie-fill (1- depth) start (min end half)
                            value (wasm-trie-child nil tree))
            (wasm-trie-fill (1- depth) (max 0 (- start half)) (- end half)
                            value (wasm-trie-child t tree)))))))

; The number of bytes in a memory page, from "Limits" in the
; WebAssembly Core Specification 2.0.
(defconst *wasm-memory-page-bytes* 65536)

; The largest memory size in pages, from "Memory Types" in the
; WebAssembly Core Specification 2.0.
(defconst *wasm-memory-page-limit* 65536)

; A newly instantiated, zero-filled memory, or nil for invalid limits.
(defun wasm-make-memory (pages maximum)
  (if (and (natp pages)
           (<= pages *wasm-memory-page-limit*)
           (or (not maximum)
               (and (natp maximum)
                    (<= pages maximum)
                    (<= maximum *wasm-memory-page-limit*))))
      (list pages maximum nil)
    nil))

; The current page count of MEMORY.
(defun wasm-memory-pages (memory)
  (car memory))

; The declared maximum page count, or nil if it is absent.
(defun wasm-memory-maximum (memory)
  (cadr memory))

; The sparse tree of bytes in MEMORY.
(defun wasm-memory-tree (memory)
  (caddr memory))

; The exclusive byte limit of MEMORY, or zero for an absent memory.
(defun wasm-memory-byte-limit (memory)
  (* *wasm-memory-page-bytes* (nfix (wasm-memory-pages memory))))

; Whether the half-open byte range lies inside a present memory.
(defun wasm-memory-in-bounds-p (addr size memory)
  (and (consp memory)
       (natp addr)
       (natp size)
       (<= (+ addr size) (wasm-memory-byte-limit memory))))

; MEMORY with its byte tree replaced by TREE.
(defun wasm-memory-with-tree (tree memory)
  (list (wasm-memory-pages memory) (wasm-memory-maximum memory) tree))

; A byte in TREE, with absent entries read as zero.
(defun wasm-memory-tree-byte (addr tree)
  (nfix (wasm-trie-ref 32 addr tree)))

; The sparse representation of the low byte of BITS.
(defun wasm-memory-byte-entry (bits)
  (let ((byte (bits-u 8 bits)))
    (if (equal byte 0) nil byte)))

; TREE with the low byte of BITS written at ADDR.
(defun wasm-memory-tree-put (addr bits tree)
  (wasm-trie-put 32 addr (wasm-memory-byte-entry bits) tree))

; The remaining SIZE bytes added to BITS from bit SHIFT upwards.
(defun wasm-memory-read-loop (addr size shift bits tree)
  (declare (xargs :measure (nfix size)))
  (if (zp size)
      bits
    (wasm-memory-read-loop (1+ addr) (1- size) (+ shift 8)
                           (+ bits (ash (wasm-memory-tree-byte addr tree)
                                        shift))
                           tree)))

; The little-endian value of a byte range, or zero outside the bounds.
(defun wasm-memory-read (addr size memory)
  (if (wasm-memory-in-bounds-p addr size memory)
      (wasm-memory-read-loop addr size 0 0 (wasm-memory-tree memory))
    0))

; The tree after the remaining SIZE low bytes of BITS are written.
(defun wasm-memory-write-loop (addr size bits tree)
  (declare (xargs :measure (nfix size)))
  (if (zp size)
      tree
    (wasm-memory-write-loop (1+ addr) (1- size) (ash bits -8)
                            (wasm-memory-tree-put addr bits tree))))

; MEMORY after a little-endian write, with no write outside the bounds.
(defun wasm-memory-write (addr size bits memory)
  (if (and (posp size) (wasm-memory-in-bounds-p addr size memory))
      (wasm-memory-with-tree
       (wasm-memory-write-loop addr size bits (wasm-memory-tree memory))
       memory)
    memory))

; The accumulated bytes followed by the remaining SIZE bytes in order.
(defun wasm-memory-read-bytes-loop (addr size tree reversed)
  (declare (xargs :measure (nfix size)))
  (if (zp size)
      (revappend reversed nil)
    (wasm-memory-read-bytes-loop (1+ addr) (1- size) tree
                                 (cons (wasm-memory-tree-byte addr tree)
                                       reversed))))

; The bytes of a range in increasing address order, or nil outside it.
(defun wasm-memory-read-bytes (addr size memory)
  (if (wasm-memory-in-bounds-p addr size memory)
      (wasm-memory-read-bytes-loop addr size (wasm-memory-tree memory) nil)
    nil))

; TREE after the bytes of BYTES have been written from ADDR upwards.
(defun wasm-memory-write-bytes-loop (addr bytes tree)
  (if (consp bytes)
      (wasm-memory-write-bytes-loop
       (1+ addr) (cdr bytes) (wasm-memory-tree-put addr (car bytes) tree))
    tree))

; MEMORY after writing BYTES, with no write outside the bounds.
(defun wasm-memory-write-bytes (addr bytes memory)
  (if (and (consp bytes)
           (wasm-memory-in-bounds-p addr (length bytes) memory))
      (wasm-memory-with-tree
       (wasm-memory-write-bytes-loop addr bytes (wasm-memory-tree memory))
       memory)
    memory))

; MEMORY with an in-bounds range set to the low byte of BITS.
(defun wasm-memory-fill (addr size bits memory)
  (if (and (posp size) (wasm-memory-in-bounds-p addr size memory))
      (wasm-memory-with-tree
       (wasm-trie-fill 32 addr (+ addr size)
                       (wasm-memory-byte-entry bits) (wasm-memory-tree memory))
       memory)
    memory))

; The destination tree after copying the source slice [START, END).
; BASE is the first address of SRC-TREE. The target of each source
; address is that address plus DISPLACEMENT. A uniform subtree is
; copied in one range assignment.
(defun wasm-memory-copy-tree (depth base start end displacement src-tree dst-tree)
  (declare (xargs :measure (nfix depth)))
  (cond ((<= end start) dst-tree)
        ((or (zp depth) (atom src-tree))
         (wasm-trie-fill 32 (+ start displacement) (+ end displacement)
                         (wasm-memory-byte-entry (nfix src-tree)) dst-tree))
        (t
         (let* ((next-depth (1- depth))
                (middle (+ base (ash 1 next-depth)))
                (dst-tree (wasm-memory-copy-tree
                           next-depth base start (min end middle) displacement
                           (car src-tree) dst-tree)))
           (wasm-memory-copy-tree
            next-depth middle (max start middle) end displacement
            (cdr src-tree) dst-tree)))))

; DST-MEMORY after a copy from SRC-MEMORY, with overlapping ranges
; using the source bytes from before the copy, as in "memory.copy" in
; the WebAssembly Core Specification 2.0.
(defun wasm-memory-copy (dst src size dst-memory src-memory)
  (if (and (posp size)
           (wasm-memory-in-bounds-p dst size dst-memory)
           (wasm-memory-in-bounds-p src size src-memory))
      (wasm-memory-with-tree
       (wasm-memory-copy-tree 32 0 src (+ src size) (- dst src)
                              (wasm-memory-tree src-memory)
                              (wasm-memory-tree dst-memory))
       dst-memory)
    dst-memory))

; Whether DELTA pages can fit in MEMORY under its size limits.
(defun wasm-memory-may-grow-p (delta memory)
  (and (consp memory)
       (natp delta)
       (<= (+ (wasm-memory-pages memory) delta)
           (or (wasm-memory-maximum memory) *wasm-memory-page-limit*))))

; The old page count and grown memory on success. A refused growth
; returns the all-ones i32 and leaves memory as it is. ALLOWEDP supplies
; the allocation decision permitted by "memory.grow" in the
; WebAssembly Core Specification 2.0.
(defun wasm-memory-grow (delta allowedp memory)
  (if (and allowedp (wasm-memory-may-grow-p delta memory))
      (let ((pages (wasm-memory-pages memory)))
        (mv pages (list (+ pages delta) (wasm-memory-maximum memory)
                        (wasm-memory-tree memory))))
    (mv #xffffffff memory)))

; A tree made from two children has those children.
(defthm wasm-trie-child-of-node
  (equal (wasm-trie-child rightp (wasm-trie-node left right))
         (if rightp right left)))

; Looking up the index just written returns its written value.
(defthm wasm-trie-ref-of-put-same
  (equal (wasm-trie-ref depth index (wasm-trie-put depth index value tree))
         value)
  :hints (("Goal" :induct (wasm-trie-put depth index value tree))))

(local (include-book "arithmetic-5/top" :dir :system))

; A positive-depth tree has two children of equal capacity.
(local
 (defthm wasm-trie-capacity-of-child
   (implies (posp depth)
            (equal (ash 1 depth) (* 2 (ash 1 (1- depth)))))
   :hints (("Goal" :expand ((expt 2 depth)) :in-theory (enable ash)))))

; The capacity of either child is a positive integer.
(local
 (defthm wasm-trie-positive-child-capacity
   (implies (posp depth)
            (posp (ash 1 (1- depth))))
   :hints (("Goal" :in-theory (enable ash)))))

; A read from a constructed node is a read from the selected child.
(local
 (defthm wasm-trie-ref-of-node
   (implies (posp depth)
            (equal (wasm-trie-ref depth index (wasm-trie-node left right))
                   (let ((half (ash 1 (1- depth)))
                         (index (nfix index)))
                     (if (< index half)
                         (wasm-trie-ref (1- depth) index left)
                       (wasm-trie-ref (1- depth) (- index half) right)))))
   :hints (("Goal" :in-theory (disable ash)))))

; The induction follows an addressed pair only while both indices name
; the same child.
(local
 (defun wasm-trie-put-other-induction (depth read-index write-index tree)
   (declare (xargs :measure (nfix depth)))
   (if (zp depth)
       (list read-index write-index tree)
     (let ((half (ash 1 (1- depth))))
       (cond ((and (< read-index half) (< write-index half))
              (wasm-trie-put-other-induction
               (1- depth) read-index write-index (wasm-trie-child nil tree)))
             ((and (<= half read-index) (<= half write-index))
              (wasm-trie-put-other-induction
               (1- depth) (- read-index half) (- write-index half)
               (wasm-trie-child t tree)))
             (t (list read-index write-index tree)))))))

; A different index in the tree's capacity is unaffected by a write.
(defthm wasm-trie-ref-of-put-other
  (implies (and (natp depth) (natp read-index) (natp write-index)
                (< read-index (ash 1 depth)) (< write-index (ash 1 depth))
                (not (equal read-index write-index)))
           (equal (wasm-trie-ref depth read-index
                                 (wasm-trie-put depth write-index value tree))
                  (wasm-trie-ref depth read-index tree)))
  :hints (("Goal" :induct (wasm-trie-put-other-induction
                          depth read-index write-index tree)
                  :expand ((wasm-trie-put depth write-index value tree)
                           (wasm-trie-ref depth read-index tree))
                  :do-not '(generalize)
                  :do-not-induct t
                  :in-theory (disable ash acl2::ash-to-floor wasm-trie-node))))

; The induction follows the range and the queried address into its child.
(local
 (defun wasm-trie-fill-ref-induction (depth index start end tree)
   (declare (xargs :measure (nfix depth)))
   (if (zp depth)
       (list index start end tree)
     (let ((half (ash 1 (1- depth))))
       (if (< index half)
           (wasm-trie-fill-ref-induction
            (1- depth) index start (min end half) (wasm-trie-child nil tree))
         (wasm-trie-fill-ref-induction
          (1- depth) (- index half) (max 0 (- start half)) (- end half)
          (wasm-trie-child t tree)))))))

; Filling a subtree assigns exactly the indices in the half-open range.
(defthm wasm-trie-ref-of-fill
  (implies (and (natp depth) (natp index) (< index (ash 1 depth))
                (natp start) (integerp end) (<= end (ash 1 depth))
                (atom value))
           (equal (wasm-trie-ref depth index (wasm-trie-fill depth start end value tree))
                  (if (and (<= start index) (< index end))
                      value
                    (wasm-trie-ref depth index tree))))
  :hints (("Goal" :induct (wasm-trie-fill-ref-induction depth index start end tree)
                  :expand ((wasm-trie-fill depth start end value tree)
                           (wasm-trie-ref depth index tree))
                  :do-not '(generalize)
                  :do-not-induct t
                  :in-theory (disable ash acl2::ash-to-floor wasm-trie-node))))

; A byte write is read back as the low eight bits of its value.
(defthm wasm-memory-tree-byte-of-put-same
  (equal (wasm-memory-tree-byte address
                               (wasm-memory-tree-put address bits tree))
         (bits-u 8 bits))
  :hints (("Goal" :in-theory (disable wasm-trie-ref wasm-trie-put))))

; A byte write preserves every other byte in the address space.
(defthm wasm-memory-tree-byte-of-put-other
  (implies (and (natp address) (natp written-address)
                (< address #x100000000) (< written-address #x100000000)
                (not (equal address written-address)))
           (equal (wasm-memory-tree-byte
                   address (wasm-memory-tree-put written-address bits tree))
                  (wasm-memory-tree-byte address tree)))
  :hints (("Goal" :in-theory (disable wasm-trie-ref wasm-trie-put))))

; A byte fill changes precisely the bytes in its given interval.
(defthm wasm-memory-tree-byte-of-fill
  (implies (and (natp address) (< address #x100000000)
                (natp start) (integerp end) (<= end #x100000000))
           (equal (wasm-memory-tree-byte
                   address (wasm-trie-fill 32 start end (wasm-memory-byte-entry bits) tree))
                  (if (and (<= start address) (< address end))
                      (bits-u 8 bits)
                    (wasm-memory-tree-byte address tree))))
  :hints (("Goal" :in-theory (disable wasm-trie-ref wasm-trie-fill))))

; A copy places the snapshot's corresponding byte at each destination
; address and preserves each byte outside the destination range.
(defthm wasm-memory-tree-byte-of-copy-tree
  (implies (and (natp depth) (natp base) (natp start) (integerp end)
                (<= base start) (<= end (+ base (ash 1 depth)))
                (natp address) (< address #x100000000)
                (integerp displacement) (natp (+ start displacement))
                (<= (+ end displacement) #x100000000))
           (equal (wasm-memory-tree-byte
                   address (wasm-memory-copy-tree depth base start end displacement
                                                  src-tree dst-tree))
                  (if (and (<= (+ start displacement) address)
                           (< address (+ end displacement)))
                      (bits-u 8 (nfix (wasm-trie-ref depth (- (- address displacement) base)
                                                    src-tree)))
                    (wasm-memory-tree-byte address dst-tree))))
  :hints (("Goal" :induct (wasm-memory-copy-tree depth base start end displacement
                                                 src-tree dst-tree)
                  :expand ((wasm-memory-copy-tree depth base start end displacement
                                                  src-tree dst-tree)
                           (:free (index) (wasm-trie-ref depth index src-tree)))
                  :do-not '(generalize)
                  :do-not-induct t
                  :in-theory (disable wasm-trie-fill wasm-memory-tree-byte
                                      wasm-memory-byte-entry ash acl2::ash-to-floor))))

; A write of a byte sequence preserves every byte outside its range.
(defthm wasm-memory-tree-byte-of-write-loop-disjoint
  (implies (and (natp address) (natp start) (natp size)
                (< address #x100000000) (<= (+ start size) #x100000000)
                (or (< address start) (<= (+ start size) address)))
           (equal (wasm-memory-tree-byte address
                                        (wasm-memory-write-loop start size bits tree))
                  (wasm-memory-tree-byte address tree)))
  :hints (("Goal" :induct (wasm-memory-write-loop start size bits tree)
                  :in-theory (disable wasm-memory-tree-byte wasm-memory-tree-put
                                      ash acl2::ash-to-floor))))

; Shifting a source right by one byte advances the start of a field.
(local
 (defthm wasm-memory-field-after-byte-shift
   (implies (natp offset)
            (equal (bits-field offset 8 (ash bits -8))
                   (bits-field (+ 8 offset) 8 bits)))
   :hints (("Goal" :in-theory (enable bits-field-is-loghead-of-logtail
                                     ash logtail)))))

; The field at offset zero is the low byte itself.
(local
 (defthm wasm-memory-field-at-zero
   (equal (bits-field 0 8 bits) (bits-u 8 bits))
   :hints (("Goal" :in-theory (enable bits-field bits-u ash)))))

; Each byte inside a written range is the corresponding byte of BITS.
(defthm wasm-memory-tree-byte-of-write-loop-inside
  (implies (and (natp address) (natp start) (natp size)
                (<= start address) (< address (+ start size))
                (<= (+ start size) #x100000000))
           (equal (wasm-memory-tree-byte address
                                        (wasm-memory-write-loop start size bits tree))
                  (bits-field (* 8 (- address start)) 8 bits)))
  :hints (("Goal" :induct (wasm-memory-write-loop start size bits tree)
                  :in-theory (disable wasm-memory-tree-byte wasm-memory-tree-put
                                      ash acl2::ash-to-floor))
          ("Subgoal *1/2" :cases ((equal address start)))))

; Writing bytes leaves the accessible size unchanged.
(defthm wasm-memory-byte-limit-of-write
  (equal (wasm-memory-byte-limit (wasm-memory-write addr size bits memory))
         (wasm-memory-byte-limit memory)))

; Assigning a memory range never changes its declared maximum.
(defthm wasm-memory-maximum-of-write
  (equal (wasm-memory-maximum (wasm-memory-write addr size bits memory))
         (wasm-memory-maximum memory)))

; An out-of-bounds write leaves the entire memory unchanged.
(defthm wasm-memory-write-out-of-bounds
  (implies (not (wasm-memory-in-bounds-p addr size memory))
           (equal (wasm-memory-write addr size bits memory) memory)))

; Writing a range preserves the bounds of every other range.
(defthm wasm-memory-in-bounds-p-of-write
  (equal (wasm-memory-in-bounds-p address count
                                 (wasm-memory-write start size bits memory))
         (wasm-memory-in-bounds-p address count memory)))

; Accumulating a single byte from bit zero gives the byte itself.
(local
 (defthm wasm-memory-read-loop-one
   (equal (wasm-memory-read-loop address 1 0 0 tree)
          (wasm-memory-tree-byte address tree))
   :hints (("Goal" :expand ((wasm-memory-read-loop address 1 0 0 tree))
                   :in-theory (disable wasm-memory-tree-byte)))))

; Reading one accessible byte after a write selects its written field
; inside the range and the original byte everywhere else.
(defthm wasm-memory-read-byte-of-write
  (implies (and (<= (wasm-memory-byte-limit memory) #x100000000)
                (wasm-memory-in-bounds-p address 1 memory)
                (wasm-memory-in-bounds-p start size memory))
           (equal (wasm-memory-read address 1
                                    (wasm-memory-write start size bits memory))
                  (if (and (<= start address) (< address (+ start size)))
                      (bits-field (* 8 (- address start)) 8 bits)
                    (wasm-memory-read address 1 memory))))
  :hints (("Goal" :in-theory (disable wasm-memory-tree-byte wasm-memory-write-loop))))

; The accumulator of a disjoint read sees the same byte at each address.
(local
 (defthm wasm-memory-read-loop-of-disjoint-write-loop
   (implies (and (natp address) (natp count) (natp start) (natp size)
                 (<= (+ address count) #x100000000)
                 (<= (+ start size) #x100000000)
                 (or (<= (+ address count) start) (<= (+ start size) address)))
            (equal (wasm-memory-read-loop
                    address count shift accumulated (wasm-memory-write-loop start size bits tree))
                   (wasm-memory-read-loop address count shift accumulated tree)))
   :hints (("Goal" :induct (wasm-memory-read-loop address count shift accumulated tree)
                   :in-theory (disable wasm-memory-tree-byte wasm-memory-write-loop
                                       ash acl2::ash-to-floor)))))

; A little-endian read of a disjoint range is unaffected by a write.
(defthm wasm-memory-read-of-disjoint-write
  (implies (and (<= (wasm-memory-byte-limit memory) #x100000000)
                (or (<= (+ address count) start) (<= (+ start size) address)))
           (equal (wasm-memory-read address count
                                    (wasm-memory-write start size bits memory))
                  (wasm-memory-read address count memory)))
  :hints (("Goal" :in-theory (disable wasm-memory-read-loop wasm-memory-write-loop))))

; Joining a low byte with the remaining bytes recovers the written bits.
(local
 (defthm wasm-memory-assemble-written-bits
   (implies (and (posp size) (natp shift))
            (equal (+ (ash (bits-u 8 bits) shift)
                      (ash (bits-u (* 8 (1- size)) (ash bits -8)) (+ 8 shift)))
                   (ash (bits-u (* 8 size) bits) shift)))
   :hints (("Goal" :use ((:instance bits-u-split (lo 8) (w (* 8 (1- size))) (x bits)))
                   :in-theory (enable bits-field ash)))))

; Zero bytes contain no bits.
(local
 (defthm wasm-memory-bits-u-of-zero-width
   (equal (bits-u 0 bits) 0)
   :hints (("Goal" :in-theory (enable bits-u ash)))))

; A zero value contributes no bits at any offset.
(local
 (defthm wasm-memory-shift-of-zero
   (equal (ash 0 shift) 0)
   :hints (("Goal" :in-theory (enable ash)))))

; The read and write both move one byte to the next address.
(local
 (defun wasm-memory-written-bits-induction (address size shift accumulated bits tree)
   (declare (xargs :measure (nfix size)))
   (if (zp size)
       (list address shift accumulated bits tree)
     (wasm-memory-written-bits-induction
      (1+ address) (1- size) (+ shift 8)
      (+ accumulated (ash (bits-u 8 bits) shift)) (ash bits -8)
      (wasm-memory-tree-put address bits tree)))))

; Reading the written byte range assembles the low bits of its input value.
(local
 (defthm wasm-memory-read-loop-of-write-loop-same
   (implies (and (natp address) (natp size) (natp shift) (integerp accumulated)
                 (<= (+ address size) #x100000000))
            (equal (wasm-memory-read-loop
                    address size shift accumulated (wasm-memory-write-loop address size bits tree))
                   (+ accumulated (ash (bits-u (* 8 size) bits) shift))))
   :hints (("Goal" :induct (wasm-memory-written-bits-induction
                           address size shift accumulated bits tree)
                   :expand ((:free (read-tree)
                             (wasm-memory-read-loop address size shift accumulated read-tree))
                            (wasm-memory-write-loop address size bits tree))
                   :in-theory (disable wasm-memory-tree-byte wasm-memory-tree-put
                                       ash acl2::ash-to-floor))
           ("Subgoal *1/2" :use wasm-memory-assemble-written-bits))))

; Writing then reading the same range gives the written low bits.
(defthm wasm-memory-read-of-write-same
  (implies (and (<= (wasm-memory-byte-limit memory) #x100000000)
                (wasm-memory-in-bounds-p address size memory))
           (equal (wasm-memory-read address size
                                    (wasm-memory-write address size bits memory))
                  (bits-u (* 8 size) bits)))
  :hints (("Goal" :in-theory (disable wasm-memory-write-loop))))

; A fill exposes the assigned byte inside its range and preserves other bytes.
(defthm wasm-memory-read-byte-of-fill
  (implies (and (<= (wasm-memory-byte-limit memory) #x100000000)
                (wasm-memory-in-bounds-p address 1 memory)
                (wasm-memory-in-bounds-p start size memory))
           (equal (wasm-memory-read address 1 (wasm-memory-fill start size bits memory))
                  (if (and (<= start address) (< address (+ start size)))
                      (bits-u 8 bits)
                    (wasm-memory-read address 1 memory))))
  :hints (("Goal" :in-theory (disable wasm-trie-fill wasm-memory-tree-byte
                                      wasm-memory-byte-entry))))

; A copy reads each assigned byte from the original source memory.
(defthm wasm-memory-read-byte-of-copy
  (implies (and (<= (wasm-memory-byte-limit src-memory) #x100000000)
                (<= (wasm-memory-byte-limit dst-memory) #x100000000)
                (wasm-memory-in-bounds-p address 1 dst-memory)
                (wasm-memory-in-bounds-p dst size dst-memory)
                (wasm-memory-in-bounds-p src size src-memory))
           (equal (wasm-memory-read address 1
                                    (wasm-memory-copy dst src size dst-memory src-memory))
                  (if (and (<= dst address) (< address (+ dst size)))
                      (bits-u 8 (wasm-memory-read (+ src (- address dst)) 1 src-memory))
                    (wasm-memory-read address 1 dst-memory))))
  :hints (("Goal" :use ((:instance wasm-memory-tree-byte-of-copy-tree
                                  (depth 32) (base 0) (start src) (end (+ src size))
                                  (displacement (- dst src))
                                  (src-tree (wasm-memory-tree src-memory))
                                  (dst-tree (wasm-memory-tree dst-memory))))
                  :in-theory (disable wasm-memory-copy-tree wasm-trie-ref
                                      wasm-memory-tree-byte-of-copy-tree))))

; Reading a zero-filled tree adds nothing to the accumulated value.
(local
 (defthm wasm-memory-read-loop-of-empty-tree
   (implies (acl2-numberp accumulated)
            (equal (wasm-memory-read-loop address count shift accumulated nil) accumulated))
   :hints (("Goal" :induct (wasm-memory-read-loop address count shift accumulated nil)))))

; A new memory reads as zero throughout its initial range.
(defthm wasm-memory-read-of-make-memory
  (equal (wasm-memory-read address count (wasm-make-memory pages maximum)) 0)
  :hints (("Goal" :in-theory (disable wasm-memory-read-loop))))

; Every freshly instantiated memory fits in the 32-bit byte address space.
(defthm wasm-memory-byte-limit-of-make-memory
  (<= (wasm-memory-byte-limit (wasm-make-memory pages maximum)) #x100000000)
  :rule-classes :linear)

; Growth failure preserves the entire memory and returns the i32 sentinel.
(defthm wasm-memory-grow-failure
  (implies (or (not allowedp) (not (wasm-memory-may-grow-p delta memory)))
           (and (equal (mv-nth 0 (wasm-memory-grow delta allowedp memory))
                       #xffffffff)
                (equal (mv-nth 1 (wasm-memory-grow delta allowedp memory))
                       memory))))

; A memory grow preserves the value of every previously accessible range.
(defthm wasm-memory-read-of-grow
  (implies (and (natp (wasm-memory-pages memory))
                (wasm-memory-in-bounds-p address count memory))
           (equal (wasm-memory-read address count
                                    (mv-nth 1 (wasm-memory-grow delta allowedp memory)))
                  (wasm-memory-read address count memory)))
  :hints (("Goal" :in-theory (disable wasm-memory-read-loop))))
