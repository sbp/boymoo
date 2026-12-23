(in-package "BOYMOO-ISA")

(include-book "loader")
(include-book "linux" :dir :boymoo-compiler)

(local (include-book "arithmetic-5/top" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (in-theory (disable ash acl2::ash-to-floor)))

; Appending after a reversed prefix attaches the new tail to its accumulator.
(local
 (defthm x64-writer-reverse-onto-append
   (equal (append (boymoo-compiler::reverse-onto chunks acc) tail)
          (boymoo-compiler::reverse-onto chunks (append acc tail)))))

; A one-character extension appends the next indexed character.
(local
 (defthm x64-writer-take-next
   (implies (natp n)
            (equal (take (+ 1 n) chars)
                   (append (take n chars) (list (nth n chars)))))
   :hints (("Goal" :induct (take n chars)))))

; The compiler prepends the first N characters of a string in order.
(local
 (defthm x64-writer-image-prepend-characters
   (implies (natp n)
            (equal (boymoo-compiler::image-prepend-chars text n chars)
                   (append (take n (coerce text 'list)) chars)))
   :hints (("Goal" :induct (boymoo-compiler::image-prepend-chars text n chars)
                   :in-theory (disable take))
           ("Subgoal *1/2"
            :use (:instance x64-writer-take-next
                            (n (1- n)) (chars (coerce text 'list)))))))

; Rendering reversed chunks consumes their prefix before their tail.
(local
 (defthm x64-writer-image-characters-append
   (equal (boymoo-compiler::image-characters (append first rest) chars)
          (boymoo-compiler::image-characters
           rest (boymoo-compiler::image-characters first chars)))
   :hints (("Goal" :induct (boymoo-compiler::image-characters first chars)
                   :in-theory (disable boymoo-compiler::image-prepend-chars)))))

; Each string fragment adds only characters to the accumulated list.
(local
 (defthm x64-writer-character-listp-of-chunks
   (implies (and (string-listp chunks) (character-listp chars))
            (character-listp (boymoo-compiler::image-characters chunks chars)))
   :hints (("Goal" :induct (boymoo-compiler::image-characters chunks chars)
                   :in-theory (disable take boymoo-compiler::image-prepend-chars)))))

; Reversing the image fragments preserves the string list condition.
(local
 (defthm x64-writer-string-listp-of-reverse-onto
   (implies (and (string-listp chunks) (string-listp acc))
            (string-listp (boymoo-compiler::reverse-onto chunks acc)))))

; Adding a string fragment in front prepends its characters to the image.
(local
 (defthm x64-writer-image-string-of-cons
   (implies (and (stringp header) (string-listp chunks))
            (equal (coerce (boymoo-compiler::image-string (cons header chunks)) 'list)
                   (append (coerce header 'list)
                           (coerce (boymoo-compiler::image-string chunks) 'list))))
   :hints (("Goal"
            :use (:instance x64-writer-reverse-onto-append (acc nil) (tail (list header)))
            :in-theory (disable take boymoo-compiler::reverse-onto
                                boymoo-compiler::image-prepend-chars
                                x64-writer-reverse-onto-append)
            :expand ((boymoo-compiler::reverse-onto (cons header chunks) nil))))))

; Appending after a little-endian field keeps the encoded prefix.
(local
 (defthm x64-writer-prepend-le-append
   (equal (append (boymoo-compiler::elf-prepend-le word width acc) tail)
          (boymoo-compiler::elf-prepend-le word width (append acc tail)))))

; Encoding a little-endian field adds WIDTH characters.
(local
 (defthm x64-writer-prepend-le-length
   (equal (len (boymoo-compiler::elf-prepend-le word width acc))
          (+ (nfix width) (len acc)))))

; A field written by the compiler consists of characters.
(local
 (defthm x64-writer-prepend-le-character-listp
   (equal (character-listp (boymoo-compiler::elf-prepend-le word width acc))
          (character-listp acc))))

; The zero padding before the image has its requested length.
(local
 (defthm x64-writer-prepend-zeroes-length
   (equal (len (boymoo-compiler::elf-prepend-zeroes width acc))
          (+ (nfix width) (len acc)))))

; The compiler's zero padding adds only characters.
(local
 (defthm x64-writer-prepend-zeroes-character-listp
   (equal (character-listp (boymoo-compiler::elf-prepend-zeroes width acc))
          (character-listp acc))))

; In the list view, little-endian reading assigns one base-256 digit per byte.
(local
 (defun x64-writer-read-le (chars width)
   (declare (xargs :measure (nfix width)))
   (if (zp width)
       0
     (+ (char-code (car chars)) (* 256 (x64-writer-read-le (cdr chars) (1- width)))))))

; The ELF read and the corresponding character-list read agree.
(local
 (defthm x64-writer-elf-read-le-of-list
   (implies (and (stringp file) (natp offset))
            (equal (elf-read-le file offset width)
                   (x64-writer-read-le (nthcdr offset (coerce file 'list)) width)))
   :hints (("Goal" :induct (elf-read-le file offset width)
                   :expand ((x64-writer-read-le (nthcdr offset (coerce file 'list)) width))
                   :in-theory (enable ash)))))

; The writer's subtraction selects exactly the low byte.
(local
 (defthm x64-writer-low-byte
   (implies (integerp word)
            (equal (- word (ash (ash word -8) 8)) (bits-u 8 word)))
   :hints (("Goal" :in-theory (enable bits-u)))))

; Reading an encoded field gives the low bits of the word.
(local
 (defthm x64-writer-read-le-of-prepend-le
   (implies (integerp word)
            (equal (x64-writer-read-le
                    (boymoo-compiler::elf-prepend-le word width tail) width)
                   (bits-u (* 8 (nfix width)) word)))
   :hints (("Goal" :induct (boymoo-compiler::elf-prepend-le word width tail))
           ("Subgoal *1/2"
            :use (:instance bits-u-split (lo 8) (w (* 8 (1- width))) (x word))
            :in-theory (enable bits-field))
           ("Subgoal *1/1" :in-theory (enable bits-u ash)))))

; Removing a byte decreases the field width and the distance to its tail.
(local
 (defun x64-writer-skip-le-induction (word width offset)
   (declare (xargs :measure (nfix width)))
   (if (zp width)
       (list word offset)
     (x64-writer-skip-le-induction (ash word -8) (1- width) (1- offset)))))

; Skipping a complete encoded field exposes the following characters.
(local
 (defthm x64-writer-nthcdr-after-le
   (implies (and (natp offset) (<= (nfix width) offset))
            (equal (nthcdr offset (boymoo-compiler::elf-prepend-le word width tail))
                   (nthcdr (- offset (nfix width)) tail)))
   :hints (("Goal" :induct (x64-writer-skip-le-induction word width offset)))))

; The fixed prelude is the part of the header before the entry field.
(local
 (defconst *x64-writer-header-prefix*
   (take 24 (boymoo-compiler::x64-elf-with-machine
             (boymoo-compiler::elf-prepend-header 0 0 nil) 0))))

; These fixed fields lie after the entry and before the two size fields.
(local
 (defconst *x64-writer-header-middle*
   (take 64 (nthcdr 32 (boymoo-compiler::elf-prepend-header 0 0 nil)))))

; The segment alignment is the final fixed field before the zero padding.
(local
 (defconst *x64-writer-header-alignment*
   (boymoo-compiler::elf-prepend-le boymoo-compiler::*elf-segment-alignment* 8 nil)))

; A ground word and width have a fixed character prefix.
(local
 (defthmd x64-writer-constant-le-prefix
   (implies (syntaxp (and (quotep word) (quotep width) (not (quotep acc))))
            (equal (boymoo-compiler::elf-prepend-le word width acc)
                   (append (boymoo-compiler::elf-prepend-le word width nil) acc)))
   :hints (("Goal" :use (:instance x64-writer-prepend-le-append (acc nil) (tail acc))
                   :in-theory (disable x64-writer-prepend-le-append)))))

; Six reserved bytes in the ELF header have a fixed zero prefix.
(local
 (defthmd x64-writer-six-zeroes
   (equal (boymoo-compiler::elf-prepend-zeroes 6 acc)
          (append (acl2::repeat 6 (code-char 0)) acc))
   :hints (("Goal" :expand ((:free (acc) (boymoo-compiler::elf-prepend-zeroes 6 acc))
                            (:free (acc) (boymoo-compiler::elf-prepend-zeroes 5 acc))
                            (:free (acc) (boymoo-compiler::elf-prepend-zeroes 4 acc))
                            (:free (acc) (boymoo-compiler::elf-prepend-zeroes 3 acc))
                            (:free (acc) (boymoo-compiler::elf-prepend-zeroes 2 acc))
                            (:free (acc) (boymoo-compiler::elf-prepend-zeroes 1 acc))
                            (:free (acc) (boymoo-compiler::elf-prepend-zeroes 0 acc)))))))

; The two sizes and the entry are the variable fields of this writer.
(local
 (defun x64-writer-header-characters (entry size)
   (append
    *x64-writer-header-prefix*
    (boymoo-compiler::elf-prepend-le
     entry 8
     (append
      *x64-writer-header-middle*
      (boymoo-compiler::elf-prepend-le
       size 8
       (boymoo-compiler::elf-prepend-le
        size 8
        (append *x64-writer-header-alignment*
                (boymoo-compiler::elf-prepend-zeroes 3976 nil)))))))))

; The compiler emits that header with the x86-64 machine field.
(local
 (defthm x64-writer-header-characters-correct
   (equal (boymoo-compiler::x64-elf-with-machine
           (boymoo-compiler::elf-prepend-header entry size nil) 0)
          (x64-writer-header-characters entry size))
   :hints (("Goal"
            :in-theory (e/d (x64-writer-constant-le-prefix x64-writer-six-zeroes)
                            (boymoo-compiler::elf-prepend-le
                             boymoo-compiler::elf-prepend-zeroes
                             (:executable-counterpart boymoo-compiler::elf-prepend-zeroes)
                             x64-writer-prepend-le-append))))))

(local
 (in-theory (disable boymoo-compiler::elf-prepend-le boymoo-compiler::elf-prepend-zeroes
                     (:executable-counterpart boymoo-compiler::elf-prepend-zeroes)
                     boymoo-compiler::elf-prepend-header boymoo-compiler::x64-elf-with-machine)))

; Every byte of the emitted header is a character.
(local
 (defthm x64-writer-header-character-listp
   (character-listp (x64-writer-header-characters entry size))))

; The executable's prefix is the encoded header, followed by the image chunks.
(local
 (defthm x64-writer-executable-characters
   (implies (and (string-listp (cdr image)) (natp entry) (< entry (car image)))
            (equal (coerce (boymoo-compiler::x64-elf-image-executable image entry) 'list)
                   (append
                    (x64-writer-header-characters
                     (+ #x401000 entry) (+ #x1000 (car image)))
                    (coerce (boymoo-compiler::image-string (cdr image)) 'list))))
   :hints (("Goal" :in-theory (disable boymoo-compiler::image-string
                                      x64-writer-header-characters)))))

(local (in-theory (disable boymoo-compiler::x64-elf-image-executable
                           boymoo-compiler::image-string)))

; The byte frames for the ELF header and padding end at the image offset.
(local
 (defthm x64-writer-header-length
   (equal (len (x64-writer-header-characters entry size)) #x1000)))

; The executable writer returns a byte string even when it refuses the entry.
(local
 (defthm x64-writer-executable-stringp
   (stringp (boymoo-compiler::x64-elf-image-executable image entry))
   :hints (("Goal" :in-theory (enable boymoo-compiler::x64-elf-image-executable
                                     boymoo-compiler::image-string)))))

; The file extent is one header page followed by the actual image bytes.
(local
 (defthm x64-writer-executable-length
   (implies (and (string-listp (cdr image)) (natp entry) (< entry (car image)))
            (equal (length (boymoo-compiler::x64-elf-image-executable image entry))
                   (+ #x1000 (length (boymoo-compiler::image-string (cdr image))))))
   :hints (("Goal" :in-theory (disable x64-writer-header-characters)))))

; The field check reads the two sizes, the entry and all the fixed fields.
(local
 (defthm x64-compiler-elf-header
   (let* ((size (car image))
          (rip (+ #x401000 entry))
          (file-size (+ #x1000 size))
          (file (boymoo-compiler::x64-elf-image-executable image entry)))
     (implies (and (string-listp (cdr image))
                   (equal size (length (boymoo-compiler::image-string (cdr image))))
                   (natp entry) (< entry size)
                   (unsigned-byte-p 64 rip)
                   (unsigned-byte-p 64 file-size))
              (elf-single-segment-header-p file 62 rip #x400000 file-size 5 #x10000)))
   :hints (("Goal"
            :in-theory (e/d (elf-single-segment-header-p)
                            (elf-read-le (:definition length)))))))

; The byte list read from a file span has the requested extent.
(local
 (defthm x64-writer-span-length
   (equal (len (elf-span-bytes file end count acc))
          (+ (nfix count) (len acc)))))

; A file span prepends the selected octets before its accumulator.
(local
 (defthm x64-writer-span-byte
   (implies (and (natp offset) (integerp end))
            (equal (nth offset (elf-span-bytes file end count acc))
                   (if (< offset (nfix count))
                       (char-code (char file (+ (- end (nfix count)) offset)))
                     (nth (- offset (nfix count)) acc))))
   :hints (("Goal" :induct (elf-span-bytes file end count acc)
                   :in-theory (disable char)))))

; The image byte at OFFSET lies one header page later in the file.
(local
 (defthm x64-writer-file-code-character
   (implies (and (string-listp (cdr image)) (natp entry) (< entry (car image))
                 (natp offset))
            (equal (char (boymoo-compiler::x64-elf-image-executable image entry)
                         (+ #x1000 offset))
                   (char (boymoo-compiler::image-string (cdr image)) offset)))
   :hints (("Goal" :in-theory (disable x64-writer-header-characters)))))

; Advancing a list write decreases the offset to the byte being observed.
(local
 (defun x64-writer-copy-induction (addr offset bytes mem)
   (if (consp bytes)
       (x64-writer-copy-induction
        (1+ (nfix addr)) (1- offset) (cdr bytes)
        (mem-write-byte addr (car bytes) mem))
     (list addr offset mem))))

; A mapped byte in the written list has the value supplied at its offset.
(local
 (defthm x64-writer-byte-after-copy
   (implies (and (natp addr) (natp offset) (< offset (len bytes))
                 (mem-allowed-p (+ addr offset) 1 0 mem))
            (equal (mem-read-byte (+ addr offset) (mem-write-bytes addr bytes mem))
                   (mem-low-bits 8 (nth offset bytes))))
   :hints (("Goal" :induct (x64-writer-copy-induction addr offset bytes mem)
                   :expand ((mem-write-bytes addr bytes mem))
                   :in-theory (disable (:definition mem-write-bytes) mem-write-byte
                                       mem-read-byte mem-low-bits mem-allowed-p)))))

; The low eight bits of a character code are its whole value.
(local
 (defthm x64-writer-low-bits-of-char-code
   (equal (mem-low-bits 8 (char-code ch)) (char-code ch))
   :hints (("Goal" :use (:instance bits-u-when-unsigned-byte-p
                                    (n 8) (x (char-code ch)))
                   :in-theory (enable mem-low-bits bits-u unsigned-byte-p)))))

; Stack word stores preserve each byte below their starting address.
(local
 (defthm x64-writer-stack-words-preserve-point
   (implies (and (natp point) (natp addr) (< point addr))
            (let ((stored (x64-store-stack-words addr words mem)))
              (and (equal (mem-read-byte point stored) (mem-read-byte point mem))
                   (equal (mem-allowed-p point 1 request stored)
                          (mem-allowed-p point 1 request mem)))))
   :hints (("Goal" :induct (x64-store-stack-words addr words mem)
                   :in-theory (disable mem-read-byte mem-write mem-allowed-p)))))

; Installing the default stack preserves points below its own mapping.
(local
 (defthm x64-writer-default-stack-preserves-point
   (implies (and (mem-ordered-p mem) (natp point) (natp sp) (natp random)
                 (< point (- *x64-stack-top* *x64-stack-size*))
                 (< point sp) (< point random))
            (let ((installed (x64-install-default-stack image sp words random mem)))
              (and (equal (mem-read-byte point installed) (mem-read-byte point mem))
                   (equal (mem-allowed-p point 1 request installed)
                          (mem-allowed-p point 1 request mem)))))
   :hints (("Goal"
            :in-theory (disable x64-store-stack-words mem-map mem-write-bytes
                                mem-read-byte mem-allowed-p mem-ordered-p)))))

; The auxiliary random bytes lie in the final part of the stack mapping.
(local
 (defthm x64-writer-default-random-address
   (equal (mv-nth 2 (x64-default-stack-layout image *x64-stack-top*))
          (- *x64-stack-top* 39))))

; The compiler's file is copied into one readable and executable range.
(local
 (defun x64-writer-segment-memory (file end)
   (let ((size (length file)))
     (mem-write-bytes #x400000 (elf-span-bytes file size size nil)
                      (mem-map #x400000 (- end #x400000) 5 (mem-empty))))))

; The file mapping before stack installation has the shared memory invariant.
(local
 (defthm x64-writer-segment-ordered
   (mem-ordered-p (x64-writer-segment-memory file end))
   :hints (("Goal" :in-theory (disable mem-write-bytes mem-map mem-ordered-p
                                      elf-span-bytes (:definition length))))))

; The file mapping supplies each file byte and exactly its installed rights.
(local
 (defthm x64-writer-segment-point
   (let ((point (+ #x400000 offset))
         (mem (x64-writer-segment-memory file end)))
     (implies (and (natp end) (natp offset) (< offset (length file))
                   (<= (+ #x400000 (length file)) end))
              (and (equal (mem-read-byte point mem) (char-code (char file offset)))
                   (equal (mem-allowed-p point 1 request mem)
                          (mem-permits-p 5 (mem-low-bits 3 request))))))
   :hints (("Goal"
            :use (:instance x64-writer-byte-after-copy
                            (addr #x400000)
                            (bytes (elf-span-bytes file (length file) (length file) nil))
                            (mem (mem-map #x400000 (- end #x400000) 5 (mem-empty))))
            :in-theory (disable mem-write-bytes mem-map mem-read-byte mem-allowed-p
                                mem-permits-p mem-low-bits mem-ordered-p
                                x64-writer-byte-after-copy
                                elf-span-bytes char (:definition length))))))

; Form the entry state for the compiler's segment and the process stack.
(local
 (defun x64-writer-initial-state (file rip end input)
   (let* ((size (length file))
          (parsed (elf-single-segment-layout 62 rip #x400000 size size 5 #x10000))
          (image (list (elf-header parsed) (elf-program-headers parsed) #x400040 end nil))
          (mem (x64-writer-segment-memory file end)))
     (mv-let (sp words random)
       (x64-default-stack-layout image *x64-stack-top*)
       (x64-initial-state image sp (x64-install-default-stack image sp words random mem)
                          input *x64-mmap-base* (- *x64-stack-top* *x64-stack-size*)
                          *x64-stack-size*)))))

; A page-rounded endpoint is an integer address.
(local
 (defthm x64-writer-page-end-integer
   (integerp (elf-page-ceiling addr 4096 12))
   :rule-classes :type-prescription))

; The writer's entry and the full segment lie within the compiler's ELF fields.
(local
 (defthm x64-writer-fields-fit
   (let* ((rip (+ #x401000 entry))
          (file-size (+ #x1000 size))
          (image-end (+ #x401000 size))
          (end (elf-page-ceiling image-end 4096 12)))
     (implies (and (natp entry) (natp size) (< entry size)
                   (<= end (- *x64-stack-top* *x64-stack-size*)))
              (and (unsigned-byte-p 64 rip)
                   (unsigned-byte-p 64 file-size)
                   (<= image-end end))))
   :rule-classes nil
   :hints (("Goal" :use (:instance elf-page-ceiling-covers-address
                                    (addr (+ #x401000 size)) (page-size 4096))
                   :in-theory (e/d (unsigned-byte-p) (elf-page-ceiling))))))

; The actual executable writer supplies all the shared loader's premises.
(local
 (defthm x64-writer-loads
   (let* ((size (car image))
          (rip (+ #x401000 entry))
          (end (elf-page-ceiling (+ #x401000 size) 4096 12))
          (file (boymoo-compiler::x64-elf-image-executable image entry)))
     (implies (and (string-listp (cdr image))
                   (equal size (length (boymoo-compiler::image-string (cdr image))))
                   (natp entry) (< entry size)
                   (<= end (- *x64-stack-top* *x64-stack-size*)))
              (equal (x64-load file input)
                     (mv nil (x64-writer-initial-state file rip end input)))))
   :hints (("Goal"
            :use ((:instance x64-load-of-single-segment-header
                             (file (boymoo-compiler::x64-elf-image-executable image entry))
                             (base #x400000) (entry (+ #x401000 entry))
                             (memsz (+ #x1000 (car image))) (flags 5) (align #x10000))
                  (:instance x64-writer-fields-fit (size (car image))))
            :in-theory (disable x64-load x64-initial-state x64-default-stack-layout
                                x64-install-default-stack elf-entry elf-load
                                elf-page-ceiling elf-span-bytes (:definition length)
                                mem-write-bytes mem-map mem-ordered-p)))))

; Installing the stack retains the entry address and the file mapping.
(local
 (defthm x64-writer-initial-rip
   (implies (unsigned-byte-p 64 rip)
            (equal (x64-rip (x64-writer-initial-state file rip end input)) rip))
   :hints (("Goal"
            :in-theory (e/d (x64-word)
                            (x64-rip x64-initial-state x64-default-stack-layout
                             x64-install-default-stack x64-writer-segment-memory
                             (:definition length)))))))

; The process stack is disjoint from every byte of the loaded file.
(local
 (defthm x64-writer-initial-point
   (let* ((point (+ #x400000 offset))
          (mem (x64-mem (x64-writer-initial-state file rip end input))))
     (implies (and (natp end) (natp offset) (< offset (length file))
                   (<= (+ #x400000 (length file)) end)
                   (<= end (- *x64-stack-top* *x64-stack-size*)))
              (and (equal (mem-read-byte point mem) (char-code (char file offset)))
                   (equal (mem-allowed-p point 1 request mem)
                          (mem-permits-p 5 (mem-low-bits 3 request))))))
   :hints (("Goal"
            :in-theory (disable x64-mem x64-initial-state x64-install-default-stack
                                x64-default-stack-layout x64-writer-segment-memory
                                mem-ordered-p mem-read-byte mem-allowed-p
                                mem-permits-p mem-low-bits char (:definition length))))))

; A well-formed compiler image gives a loadable file when its entry is in
; the image and its rounded end is at or below the process stack. The
; loaded bytes and permissions at any image offset come from that file.
(defthm x64-load-of-compiler-image
  (let* ((code (boymoo-compiler::image-string (cdr image)))
         (size (car image))
         (file (boymoo-compiler::x64-elf-image-executable image entry))
         (end (elf-page-ceiling (+ #x401000 size) 4096 12)))
    (implies (and (string-listp (cdr image)) (equal size (length code))
                  (natp entry) (< entry size)
                  (<= end (- *x64-stack-top* *x64-stack-size*)))
             (mv-let (reason state)
               (x64-load file input)
               (and (equal reason nil)
                    (equal (x64-rip state) (+ #x401000 entry))
                    (implies (and (natp offset) (< offset size))
                             (let ((addr (+ #x401000 offset))
                                   (mem (x64-mem state)))
                               (and (equal (mem-read-byte addr mem)
                                           (char-code (char code offset)))
                                    (equal (mem-allowed-p addr 1 request mem)
                                           (mem-permits-p 5 (mem-low-bits 3 request))))))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance x64-writer-fields-fit (size (car image)))
                 (:instance x64-writer-initial-point
                            (file (boymoo-compiler::x64-elf-image-executable image entry))
                            (rip (+ #x401000 entry))
                            (end (elf-page-ceiling (+ #x401000 (car image)) 4096 12))
                            (offset (+ #x1000 offset))))
           :in-theory (disable x64-load x64-writer-initial-state
                               x64-rip x64-mem elf-page-ceiling
                               mem-read-byte mem-allowed-p mem-permits-p mem-low-bits
                               char (:definition length)))))
