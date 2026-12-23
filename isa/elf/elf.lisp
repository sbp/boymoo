(in-package "BOYMOO-ISA")

(include-book "../memory/memory")

(set-verify-guards-eagerness 0)

; This book follows the System V Application Binary Interface, "ELF Header",
; "Program Header", and "Program Loading". The static Linux loader maps
; file pages and supplies zeroes for the uninitialized part of each image.

; This is the exclusive limit of an ELF64 address or file offset.
(defconst *elf-address-limit* (ash 1 64))

; Convert a proper list of octets to a string, or give NIL for a non-octet.
(defun elf-octets-to-string (bytes chars)
  (cond ((equal bytes nil) (coerce (revappend chars nil) 'string))
        ((and (consp bytes) (natp (car bytes)) (< (car bytes) 256))
         (elf-octets-to-string (cdr bytes) (cons (code-char (car bytes)) chars)))
        (t nil)))

; Use the file's byte string directly or convert its list of octets.
(defun elf-file-string (file)
  (if (stringp file)
      file
    (elf-octets-to-string file nil)))

; Read a little-endian field whose octets lie within the file.
(defun elf-read-le (file offset width)
  (declare (xargs :measure (nfix width)))
  (if (zp width)
      0
    (+ (char-code (char file offset))
       (ash (elf-read-le file (+ 1 offset) (- width 1)) 8))))

; Read the ELF64 fields in a program-header table entry.
(defun elf-read-program-header (file offset)
  (list (elf-read-le file offset 4)
        (elf-read-le file (+ offset 4) 4)
        (elf-read-le file (+ offset 8) 8)
        (elf-read-le file (+ offset 16) 8)
        (elf-read-le file (+ offset 24) 8)
        (elf-read-le file (+ offset 32) 8)
        (elf-read-le file (+ offset 40) 8)
        (elf-read-le file (+ offset 48) 8)))

; Read the entire checked table in program-header order.
(defun elf-read-program-headers (file offset count reversed)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      (revappend reversed nil)
    (elf-read-program-headers file (+ offset 56) (- count 1)
                              (cons (elf-read-program-header file offset)
                                    reversed))))

; Give the file header of the decoded image.
(defun elf-header (image)
  (car image))

; Give the entry address from the file header.
(defun elf-entry (image)
  (nth 0 (elf-header image)))

; Give the instruction-set machine number from the file header.
(defun elf-machine (image)
  (nth 1 (elf-header image)))

; Give the machine-specific flags from the file header.
(defun elf-flags (image)
  (nth 2 (elf-header image)))

; Give the file offset of the program-header table.
(defun elf-phoff (image)
  (nth 3 (elf-header image)))

; Give the size of a program-header table entry in octets.
(defun elf-phent (image)
  (nth 4 (elf-header image)))

; Give the number of entries in the program-header table.
(defun elf-phnum (image)
  (nth 5 (elf-header image)))

; Give the program headers in file order.
(defun elf-program-headers (image)
  (nth 1 image))

; Give the address of the mapped table, or NIL when it is absent.
(defun elf-phdr-address (image)
  (nth 2 image))

; Give the first address past the highest mapped page.
(defun elf-load-end (image)
  (nth 3 image))

; Give whether the file requests an executable stack.
(defun elf-stack-executable-p (image)
  (nth 4 image))

; Give the program-header type.
(defun elf-segment-type (segment)
  (nth 0 segment))

; Give the program-header flags.
(defun elf-segment-flags (segment)
  (nth 1 segment))

; Give the program-header file offset.
(defun elf-segment-offset (segment)
  (nth 2 segment))

; Give the program-header virtual address.
(defun elf-segment-vaddr (segment)
  (nth 3 segment))

; Give the program-header physical address.
(defun elf-segment-paddr (segment)
  (nth 4 segment))

; Give the extent in the file.
(defun elf-segment-filesz (segment)
  (nth 5 segment))

; Give the extent in memory.
(defun elf-segment-memsz (segment)
  (nth 6 segment))

; Give the segment alignment in octets.
(defun elf-segment-align (segment)
  (nth 7 segment))

; Read an ELF64 little-endian executable header and its bounded table.
(defun elf-parse-string (file)
  (cond
   ((or (not (stringp file)) (< (length file) 64))
    (mv :elf-header nil))
   ((or (not (equal (elf-read-le file 0 4) #x464c457f))
        (not (equal (elf-read-le file 4 3) #x010102))
        (not (member-equal (elf-read-le file 7 1) '(0 3)))
        (not (equal (elf-read-le file 8 1) 0))
        (not (equal (elf-read-le file 20 4) 1))
        (not (equal (elf-read-le file 52 2) 64)))
    (mv :elf-header nil))
   ((not (equal (elf-read-le file 16 2) 2))
    (mv :elf-type nil))
   (t
    (let* ((phoff (elf-read-le file 32 8))
           (phent (elf-read-le file 54 2))
           (phnum (elf-read-le file 56 2))
           (phsize (* phent phnum)))
      (if (or (< phoff 64)
              (not (equal phent 56))
              (zp phnum)
              (< 65536 phsize)
              (< (length file) (+ phoff phsize)))
          (mv :elf-program-headers nil)
        (let ((header (list (elf-read-le file 24 8)
                            (elf-read-le file 18 2)
                            (elf-read-le file 48 4)
                            phoff phent phnum
                            (elf-read-le file 40 8)
                            (elf-read-le file 58 2)
                            (elf-read-le file 60 2)
                            (elf-read-le file 62 2))))
          (mv nil (list header (elf-read-program-headers file phoff phnum nil)
                        nil 0 nil))))))))

; Read a file given as octets or as a string of byte characters.
(defun elf-parse (file)
  (elf-parse-string (elf-file-string file)))

; Give the binary width of the supported page sizes.
(defun elf-page-bits (page-size)
  (case page-size
    (4096 12)
    (16384 14)
    (65536 16)
    (otherwise nil)))

; Round an address down to the start of its page.
(defun elf-page-floor (address page-bits)
  (ash (ash address (- page-bits)) page-bits))

; Round an exclusive end address up to a page boundary.
(defun elf-page-ceiling (address page-size page-bits)
  (elf-page-floor (+ address (- page-size 1)) page-bits))

; Give the bitwise intersection of two nonnegative integers.
(defun elf-intersection (x y)
  (ash (- (+ x y) (logxor x y)) -1))

; Check that the ELF alignment is a power of two and the offsets agree.
(defun elf-aligned-p (offset vaddr alignment)
  (or (<= alignment 1)
      (let ((mask (- alignment 1)))
        (and (equal (elf-intersection alignment mask) 0)
             (equal (elf-intersection offset mask)
                    (elf-intersection vaddr mask))))))

; Translate ELF read, write and execute bits to the memory permissions.
(defun elf-permissions (flags)
  (+ (ash (elf-intersection flags 4) -2)
     (elf-intersection flags 2)
     (ash (elf-intersection flags 1) 2)))

; Extract a checked span of file octets in increasing file-offset order.
(defun elf-span-bytes (file end count bytes)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      bytes
    (elf-span-bytes file (- end 1) (- count 1)
                    (cons (char-code (char file (- end 1))) bytes))))

; Load one nonempty segment into whole pages. The file mapping preserves
; bytes in the page before the segment, and beyond it when there is no
; zero-fill area. Writable segments supply zeroes after the file extent.
(defun elf-install-segment (file segment page-size page-bits high mem)
  (let* ((offset (elf-segment-offset segment))
         (vaddr (elf-segment-vaddr segment))
         (filesz (elf-segment-filesz segment))
         (memsz (elf-segment-memsz segment))
         (flags (elf-segment-flags segment))
         (start (elf-page-floor vaddr page-bits))
         (end (elf-page-ceiling (+ vaddr memsz) page-size page-bits))
         (file-start (elf-page-floor offset page-bits))
         (file-end (+ offset filesz))
         (file-page-end (elf-page-ceiling file-end page-size page-bits))
         (permission (elf-permissions flags)))
    (cond
     ((or (< memsz filesz)
          (< (length file) file-end)
          (< *elf-address-limit* end)
          (not (equal (- offset file-start) (- vaddr start)))
          (not (elf-aligned-p offset vaddr (elf-segment-align segment))))
      (mv :elf-segment high mem))
     ((zp memsz)
      (mv nil high mem))
     ((< start high)
      (mv :elf-segment-overlap high mem))
     ((or (< 7 flags)
          (and (zp filesz) (not (equal vaddr start)))
          (and (< filesz memsz)
               (or (equal 0 (elf-intersection flags 2))
                   (and (< (+ start (- file-page-end file-start)) end)
                        (equal 0 (elf-intersection flags 4))))))
      (mv :elf-segment-unsupported high mem))
     (t
      (let* ((copy-end
              (if (< filesz memsz)
                  file-end
                (min (length file) file-page-end)))
             (mapped (mem-map start (- end start) permission mem))
             (loaded
              (if (zp filesz)
                  mapped
                (mem-write-bytes start
                                 (elf-span-bytes file copy-end
                                                 (- copy-end file-start) nil)
                                 mapped))))
        (mv nil end loaded))))))

; Give the table's virtual address if this segment contains the whole table.
(defun elf-table-in-segment (image segment)
  (let ((offset (elf-segment-offset segment))
        (phoff (elf-phoff image))
        (size (* (elf-phent image) (elf-phnum image))))
    (and (<= offset phoff)
         (<= (+ phoff size) (+ offset (elf-segment-filesz segment)))
         (+ (elf-segment-vaddr segment) (- phoff offset)))))

; Load the checked program headers in order and track startup information.
(defun elf-install-headers (headers file image page-size page-bits
                                     high phdr executable-stack entry-ok mem)
  (cond
   ((atom headers)
    (if entry-ok
        (mv nil (list (elf-header image) (elf-program-headers image)
                      phdr high executable-stack)
            mem)
      (mv :elf-entry nil (mem-empty))))
   (t
    (let* ((segment (car headers))
           (type (elf-segment-type segment))
           (flags (elf-segment-flags segment))
           (vaddr (elf-segment-vaddr segment))
           (entry (elf-entry image)))
      (case type
        (1
         (mv-let (stop next-high next-memory)
           (elf-install-segment file segment page-size page-bits high mem)
           (if stop
               (mv stop nil (mem-empty))
             (elf-install-headers
              (cdr headers) file image page-size page-bits next-high
              (or phdr (elf-table-in-segment image segment)) executable-stack
              (or entry-ok (and (equal (elf-intersection flags 1) 1)
                                (<= vaddr entry)
                                (< entry (+ vaddr (elf-segment-memsz segment)))))
              next-memory))))
        (#x6474e551
         (elf-install-headers
          (cdr headers) file image page-size page-bits high phdr
          (equal (elf-intersection flags 1) 1) entry-ok mem))
        ((0 4 6 #x6474e550)
         (elf-install-headers
          (cdr headers) file image page-size page-bits high phdr
          executable-stack entry-ok mem))
        (otherwise (mv :elf-program-header-type nil (mem-empty))))))))

; Load the supported static executable with the requested Linux page size.
(defun elf-load-with-page-size (file machine page-size)
  (let ((page-bits (elf-page-bits page-size))
        (file (elf-file-string file)))
    (mv-let (stop image)
      (elf-parse-string file)
      (cond (stop (mv stop nil (mem-empty)))
            ((not (equal machine (elf-machine image)))
             (mv :elf-machine nil (mem-empty)))
            ((not page-bits)
             (mv :elf-page-size nil (mem-empty)))
            ((< page-size (* (elf-phent image) (elf-phnum image)))
             (mv :elf-program-headers nil (mem-empty)))
            (t
             (elf-install-headers (elf-program-headers image) file image
                                  page-size page-bits 0 nil nil nil
                                  (mem-empty)))))))

; Load using the common 4096-octet Linux page size.
(defun elf-load (file machine)
  (elf-load-with-page-size file machine 4096))

; No memory is installed when the file cannot be parsed.
(defthm elf-load-on-parse-error
  (implies (mv-nth 0 (elf-parse file))
           (equal (elf-load file machine)
                  (mv (mv-nth 0 (elf-parse file)) nil (mem-empty))))
  :hints (("Goal" :in-theory (disable elf-parse-string elf-file-string
                                      elf-install-headers elf-machine
                                      elf-phent elf-phnum))))

; A file for another instruction set cannot initialize this process.
(defthm elf-load-on-machine-mismatch
  (implies (and (not (mv-nth 0 (elf-parse file)))
                (not (equal machine (elf-machine (mv-nth 1 (elf-parse file))))))
           (equal (elf-load file machine)
                  (mv :elf-machine nil (mem-empty))))
  :hints (("Goal" :in-theory (disable elf-parse-string elf-file-string
                                      elf-install-headers elf-machine
                                      elf-phent elf-phnum))))

; Describe a writer's parsed layout with one load segment starting at
; file offset zero. The segment holds both headers and the program bytes.
(defun elf-single-segment-layout (machine entry base filesz memsz flags align)
  (list (list entry machine 0 64 56 1 0 0 0 0)
        (list (list 1 flags 0 base base filesz memsz align))
        nil 0 nil))

; For the common writer layout, the entry and program-header pointer
; have their stated values. Memory contains the file at BASE, followed
; by zeroes through the last page of the segment.
(defthm elf-load-single-segment-writer-layout
  (implies
   (and (stringp file)
        (equal (elf-parse-string file)
               (list nil (elf-single-segment-layout machine entry base
                                                    (length file) memsz flags align)))
        (natp base)
        (equal (elf-page-floor base 12) base)
        (elf-aligned-p 0 base align)
        (<= 120 (length file))
        (natp memsz)
        (<= (length file) memsz)
        (<= base entry)
        (< entry (+ base memsz))
        (or (and (equal flags 5) (equal memsz (length file)))
            (equal flags 7))
        (<= (elf-page-ceiling (+ base memsz) 4096 12) *elf-address-limit*)
        (<= (length file) (elf-page-ceiling (length file) 4096 12)))
   (let* ((end (elf-page-ceiling (+ base memsz) 4096 12))
          (parsed (elf-single-segment-layout machine entry base
                                             (length file) memsz flags align))
          (image (list (elf-header parsed) (elf-program-headers parsed)
                       (+ base 64) end nil))
          (memory (mem-map base (- end base) flags (mem-empty))))
     (equal (elf-load file machine)
            (mv nil image
                (mem-write-bytes base
                                 (elf-span-bytes file (length file)
                                                 (length file) nil)
                                 memory)))))
  :rule-classes nil
  :hints (("Goal"
           :in-theory (disable elf-load-on-parse-error
                               elf-load-on-machine-mismatch
                               elf-parse-string elf-span-bytes
                               elf-aligned-p elf-page-floor elf-page-ceiling
                               (:definition length)
                               mem-map mem-write-bytes mem-empty))))

; Check the file and program-header fields emitted by a single-segment writer.
; This predicate checks the header layout before memory layout constraints.
(defund elf-single-segment-header-p (file machine entry base memsz flags align)
  (let ((text (elf-file-string file)))
    (and (stringp text)
         (<= 120 (length text))
         (equal (elf-read-le text 0 4) #x464c457f)
         (equal (elf-read-le text 4 3) #x010102)
         (equal (elf-read-le text 7 1) 0)
         (equal (elf-read-le text 8 1) 0)
         (equal (elf-read-le text 16 2) 2)
         (equal (elf-read-le text 18 2) machine)
         (equal (elf-read-le text 20 4) 1)
         (equal (elf-read-le text 24 8) entry)
         (equal (elf-read-le text 32 8) 64)
         (equal (elf-read-le text 40 8) 0)
         (equal (elf-read-le text 48 4) 0)
         (equal (elf-read-le text 52 2) 64)
         (equal (elf-read-le text 54 2) 56)
         (equal (elf-read-le text 56 2) 1)
         (equal (elf-read-le text 58 2) 0)
         (equal (elf-read-le text 60 2) 0)
         (equal (elf-read-le text 62 2) 0)
         (equal (elf-read-program-header text 64)
                (list 1 flags 0 base base (length text) memsz align)))))

; For a writer's header fields, the parser returns the decoded layout.
(defthmd elf-parse-of-single-segment-header
  (implies (elf-single-segment-header-p file machine entry base memsz flags align)
           (equal (elf-parse file)
                  (mv nil
                      (elf-single-segment-layout machine entry base
                                                 (length (elf-file-string file))
                                                 memsz flags align))))
  :hints (("Goal"
           :in-theory (e/d (elf-single-segment-header-p)
                           (elf-read-le elf-file-string elf-read-program-header
                            (:definition length))))))

; A byte list and its successful conversion load the same image.
(defthmd elf-load-of-file-string
  (implies (stringp (elf-file-string file))
           (equal (elf-load (elf-file-string file) machine)
                  (elf-load file machine)))
  :hints (("Goal"
           :in-theory (disable elf-load-on-parse-error
                               elf-load-on-machine-mismatch
                               elf-parse-string elf-install-headers
                               elf-entry elf-machine elf-phent elf-phnum))))

; The header predicate certifies a byte string containing both headers.
(local
 (defthm elf-single-segment-header-has-bytes
   (implies (elf-single-segment-header-p file machine entry base memsz flags align)
            (and (stringp (elf-file-string file))
                 (<= 120 (length (elf-file-string file)))))
   :rule-classes nil
   :hints (("Goal"
            :in-theory (e/d (elf-single-segment-header-p)
                            (elf-file-string elf-read-le elf-read-program-header
                             (:definition length)))))))

(local (include-book "arithmetic-5/top" :dir :system))

; Rounding to a supported Linux page retains the exclusive end of a segment.
(defthmd elf-page-ceiling-covers-address
  (implies (and (natp addr) (member-equal page-size '(4096 16384 65536)))
           (<= addr (elf-page-ceiling addr page-size (elf-page-bits page-size))))
  :hints (("Goal" :in-theory (enable ash))))

; The writer header and the memory layout constraints determine the loaded image.
(defthmd elf-load-of-single-segment-header
  (let* ((text (elf-file-string file))
         (size (length text))
         (end (elf-page-ceiling (+ base memsz) 4096 12))
         (parsed (elf-single-segment-layout machine entry base size memsz flags align))
         (image (list (elf-header parsed) (elf-program-headers parsed) (+ base 64) end nil))
         (memory (mem-map base (- end base) flags (mem-empty))))
    (implies (and (elf-single-segment-header-p file machine entry base memsz flags align)
                  (natp base)
                  (equal (elf-page-floor base 12) base)
                  (elf-aligned-p 0 base align)
                  (natp memsz)
                  (<= size memsz)
                  (<= base entry)
                  (< entry (+ base memsz))
                  (or (and (equal flags 5) (equal memsz size))
                      (equal flags 7))
                  (<= end *elf-address-limit*))
             (equal (elf-load file machine)
                    (mv nil image
                        (mem-write-bytes base (elf-span-bytes text size size nil) memory)))))
  :hints (("Goal"
           :use (elf-parse-of-single-segment-header
                 elf-single-segment-header-has-bytes
                 elf-load-of-file-string
                 (:instance elf-page-ceiling-covers-address
                            (addr (length (elf-file-string file))) (page-size 4096))
                 (:instance elf-load-single-segment-writer-layout
                            (file (elf-file-string file))))
           :in-theory (disable elf-load elf-load-on-parse-error
                               elf-load-on-machine-mismatch elf-parse-string
                               elf-read-program-header elf-read-le elf-span-bytes
                               elf-file-string elf-aligned-p elf-page-floor
                               elf-page-ceiling (:definition length)
                               mem-map mem-write-bytes mem-empty))))
