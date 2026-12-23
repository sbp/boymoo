(in-package "BOYMOO-ISA")

(include-book "macho")
(include-book "../../compiler/linux")
(include-book "../../compiler/macos")

(local (include-book "std/lists/top" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic-5/top" :dir :system))

; An image consists of its byte count followed by its string fragments.
(defun a64-writer-chunks-p (chunks)
  (if (consp chunks)
      (and (stringp (car chunks))
           (a64-writer-chunks-p (cdr chunks)))
    (equal chunks nil)))

; The image byte count agrees with its fragments in file order.
(defun a64-writer-image-p (image)
  (and (consp image)
       (natp (car image))
       (a64-writer-chunks-p (cdr image))
       (equal (car image)
              (length (boymoo-compiler::image-string (cdr image))))))

; The entry identifies a complete aligned instruction in the image.
(defun a64-writer-entry-p (entry size)
  (and (natp entry)
       (<= (+ entry 4) size)
       (equal entry (ash (ash entry -2) 2))))

; These are the assembled image bytes, without its file header or padding.
(defun a64-writer-image-bytes (image)
  (let ((text (boymoo-compiler::image-string (cdr image))))
    (elf-span-bytes text (length text) (length text) nil)))

; Character lists suffice to prove the layout of a fragmented file.
(local
 (defun a64-writer-chars (chunks)
   (if (consp chunks)
       (append (coerce (car chunks) 'list)
               (a64-writer-chars (cdr chunks)))
     nil)))

; Byte values represented by the characters in file order.
(local
 (defun a64-writer-octets (chars)
   (if (consp chars)
       (cons (char-code (car chars)) (a64-writer-octets (cdr chars)))
     nil)))

; Byte characters represented by a list of octets.
(local
 (defun a64-writer-byte-chars (bytes)
   (if (consp bytes)
       (cons (code-char (car bytes)) (a64-writer-byte-chars (cdr bytes)))
     nil)))

; A character list is proper.
(local
 (defthm a64-writer-character-list-is-proper
   (implies (character-listp chars) (true-listp chars))
   :rule-classes (:rewrite :forward-chaining)))

; A chunk list contributes a proper character list.
(local
 (defthm a64-writer-chars-type
   (character-listp (a64-writer-chars chunks))))

; The compiler reverses a list by prepending its elements to an accumulator.
(local
 (defthm a64-writer-reverse-onto
   (equal (boymoo-compiler::reverse-onto chunks tail)
          (revappend chunks tail))))

; Reading an assembled string at an offset reads its character list.
(local
 (defthm a64-writer-char-of-list-string
   (implies (and (character-listp chars) (natp offset) (< offset (len chars)))
            (equal (char (coerce chars 'string) offset) (nth offset chars)))
   :hints (("Goal" :in-theory (enable char)))))

; Taking the next element extends the chosen prefix by one.
(local
 (defthm a64-writer-take-extends
   (implies (posp count)
            (equal (append (take (1- count) chars)
                           (cons (nth (1- count) chars) tail))
                   (append (take count chars) tail)))
   :hints (("Goal"
            :expand ((:with acl2::take-as-append-and-nth (take count chars)))))))

; The compiler prepends the leading characters in their original order.
(local
 (defthm a64-writer-image-prepend-chars
   (implies (and (natp count) (<= count (length text)) (stringp text))
            (equal (boymoo-compiler::image-prepend-chars text count chars)
                   (append (take count (coerce text 'list)) chars)))
   :hints (("Goal" :induct (boymoo-compiler::image-prepend-chars text count chars)
                   :in-theory (enable char)))))

; Reversing the fragments for the compiler's loop preserves file order.
(local
 (defthm a64-writer-image-characters
   (implies (a64-writer-chunks-p chunks)
            (equal (boymoo-compiler::image-characters
                    (revappend chunks reversed) chars)
                   (boymoo-compiler::image-characters
                    reversed (append (a64-writer-chars chunks) chars))))
   :hints (("Goal" :induct (revappend chunks reversed)
                   :in-theory (e/d (revappend)
                                   (boymoo-compiler::image-prepend-chars))))))

; Concatenating the chunks yields the corresponding byte characters.
(local
 (defthm a64-writer-image-string
   (implies (a64-writer-chunks-p chunks)
            (equal (boymoo-compiler::image-string chunks)
                   (coerce (a64-writer-chars chunks) 'string)))
   :hints (("Goal" :use ((:instance a64-writer-image-characters
                                    (reversed nil) (chars nil)))
                   :in-theory (disable a64-writer-image-characters)))))

; A valid image supplies a natural size and a list of string fragments.
(local
 (defthm a64-writer-image-facts
   (implies (a64-writer-image-p image)
            (and (consp image)
                 (natp (car image))
                 (a64-writer-chunks-p (cdr image))
                 (equal (len (a64-writer-chars (cdr image))) (car image))))
   :rule-classes :forward-chaining
   :hints (("Goal" :use ((:instance a64-writer-image-string (chunks (cdr image))))
                   :in-theory (disable boymoo-compiler::image-string)))))

; An entry has a full word in the image and lies on an instruction boundary.
(local
 (defthm a64-writer-entry-facts
   (implies (a64-writer-entry-p entry size)
            (and (natp entry)
                 (<= (+ entry 4) size)
                 (equal (ash (ash entry -2) 2) entry)))
   :rule-classes :forward-chaining))

(local (in-theory (disable a64-writer-image-p a64-writer-entry-p
                           boymoo-compiler::image-string
                           ash acl2::ash-to-floor)))

; The order of byte values is unchanged by a split of the character list.
(local
 (defthm a64-writer-octets-of-append
   (equal (a64-writer-octets (append left right))
          (append (a64-writer-octets left) (a64-writer-octets right)))))

; Encoded little-endian fields are character lists of the same length.
(local
 (defthm a64-writer-byte-chars-type
   (and (character-listp (a64-writer-byte-chars bytes))
        (equal (len (a64-writer-byte-chars bytes)) (len bytes)))))

; Converting encoded octets to characters and back preserves the octets.
(local
 (defthm a64-writer-octets-of-byte-chars
   (implies (acl2::unsigned-byte-listp 8 bytes)
            (equal (a64-writer-octets (a64-writer-byte-chars bytes)) bytes))))

; Character codes fit in an octet.
(local
 (defthm a64-writer-char-code-byte
   (unsigned-byte-p 8 (char-code char))
   :hints (("Goal" :in-theory (enable unsigned-byte-p)))))

; Advancing one octet position multiplies its contribution by 256.
(local
 (defthm a64-writer-ash-by-eight
   (equal (ash x 8) (* 256 (ifix x)))
   :hints (("Goal" :in-theory (enable ash)))))

; The octets of a longer prefix add the code of its next character.
(local
 (defthm a64-writer-octets-of-take-extends
   (implies (posp count)
            (equal (append (a64-writer-octets (take (1- count) chars))
                           (cons (char-code (nth (1- count) chars)) tail))
                   (append (a64-writer-octets (take count chars)) tail)))
   :hints (("Goal"
            :expand ((:with acl2::take-as-append-and-nth (take count chars)))
            :in-theory (disable a64-writer-take-extends)))))

; The string span contains exactly the chosen consecutive file bytes.
(local
 (defthm a64-writer-span-of-chars
   (implies (and (character-listp chars) (natp end) (natp count)
                 (<= count end) (<= end (len chars)))
            (equal (elf-span-bytes (coerce chars 'string) end count tail)
                   (append (a64-writer-octets
                            (take count (nthcdr (- end count) chars)))
                           tail)))
   :hints (("Goal" :induct (elf-span-bytes (coerce chars 'string) end count tail)
                   :in-theory (disable char))
           ("Subgoal *1/2"
            :use ((:instance a64-writer-octets-of-take-extends
                             (chars (nthcdr (- end count) chars))))))))

; Extracting adjacent file spans is the same as extracting their union.
(local
 (defthmd a64-writer-combine-file-spans
   (implies (and (natp first-count) (natp last-count))
            (equal (elf-span-bytes file (- end last-count) first-count
                                   (elf-span-bytes file end last-count tail))
                   (elf-span-bytes file end (+ first-count last-count) tail)))
   :hints (("Goal" :induct (elf-span-bytes file end last-count tail)))))

; The accumulator follows the extracted bytes.
(local
 (defthmd a64-writer-span-append
   (equal (elf-span-bytes file end count (append left right))
          (append (elf-span-bytes file end count left) right))
   :hints (("Goal" :induct (elf-span-bytes file end count left)))))

; The segment's file bytes consist of the header, image and padding.
(local
 (defthmd a64-writer-split-image-span
   (implies (and (natp size) (natp extent) (<= (+ #x1000 size) extent))
            (equal (append (elf-span-bytes file #x1000 #x1000 nil)
                           (append (elf-span-bytes file (+ #x1000 size) size nil)
                                   (elf-span-bytes file extent
                                                   (- extent (+ #x1000 size)) nil)))
                   (elf-span-bytes file extent extent nil)))
   :hints (("Goal"
            :use ((:instance a64-writer-span-append
                             (end #x1000) (count #x1000) (left nil)
                             (right (elf-span-bytes file (+ #x1000 size) size
                                                    (elf-span-bytes
                                                     file extent (- extent (+ #x1000 size)) nil))))
                  (:instance a64-writer-span-append
                             (end (+ #x1000 size)) (count size) (left nil)
                             (right (elf-span-bytes file extent (- extent (+ #x1000 size)) nil)))
                  (:instance a64-writer-combine-file-spans
                             (end extent) (first-count size)
                             (last-count (- extent (+ #x1000 size))) (tail nil))
                  (:instance a64-writer-combine-file-spans
                             (end extent) (first-count #x1000)
                             (last-count (- extent #x1000)) (tail nil)))
            :in-theory (disable elf-span-bytes)))))

; An adjacent second write begins where the first write ends.
(local
 (defthmd a64-writer-write-adjacent
   (implies (natp address)
            (equal (mem-write-bytes (+ address (len first)) last
                                    (mem-write-bytes address first memory))
                   (mem-write-bytes address (append first last) memory)))
   :hints (("Goal" :induct (mem-write-bytes address first memory)
                   :in-theory (disable mem-write-byte)))))

; A file span has one byte per position in the span.
(local
 (defthm a64-writer-span-length
   (equal (len (elf-span-bytes file end count tail))
          (+ (nfix count) (len tail)))
   :hints (("Goal" :induct (elf-span-bytes file end count tail)))))

; An empty file span contributes no bytes.
(local
 (defthm a64-writer-span-zero
   (equal (elf-span-bytes file end 0 tail) tail)))

; Writing no bytes leaves memory unchanged.
(local
 (defthm a64-writer-write-no-bytes
   (equal (mem-write-bytes address nil memory) memory)))

; The image starts four KiB after the mapped file, with file padding after it.
(local
 (defthmd a64-writer-write-segment
   (implies (and (natp address) (natp size) (natp extent)
                 (<= (+ #x1000 size) extent))
            (equal (mem-write-bytes
                    (+ address #x1000 size)
                    (elf-span-bytes file extent (- extent (+ #x1000 size)) nil)
                    (mem-write-bytes
                     (+ address #x1000)
                     (elf-span-bytes file (+ #x1000 size) size nil)
                     (mem-write-bytes address (elf-span-bytes file #x1000 #x1000 nil)
                                      memory)))
                   (mem-write-bytes address (elf-span-bytes file extent extent nil) memory)))
   :hints (("Goal"
            :use (a64-writer-split-image-span
                  (:instance a64-writer-write-adjacent
                             (address (+ address #x1000))
                             (first (elf-span-bytes file (+ #x1000 size) size nil))
                             (last (elf-span-bytes file extent (- extent (+ #x1000 size)) nil))
                             (memory (mem-write-bytes address
                                                      (elf-span-bytes file #x1000 #x1000 nil)
                                                      memory)))
                  (:instance a64-writer-write-adjacent
                             (first (elf-span-bytes file #x1000 #x1000 nil))
                             (last (append (elf-span-bytes file (+ #x1000 size) size nil)
                                           (elf-span-bytes file extent (- extent (+ #x1000 size)) nil)))))
            :in-theory (disable elf-span-bytes mem-write-bytes)))))

; Moving one position into a suffix advances its starting offset.
(local
 (defthmd a64-writer-cdr-of-nthcdr
   (implies (natp start)
            (equal (cdr (nthcdr start chars))
                   (nthcdr (1+ start) chars)))
   :hints (("Goal"
            :use ((:instance acl2::nthcdr-of-nthcdr
                             (acl2::a 1) (acl2::b start) (acl2::x chars)))
            :in-theory (disable acl2::nthcdr-of-nthcdr)))))

; A field read takes its bytes from the indicated character interval.
(local
 (defthm a64-writer-take-from-suffix
   (implies (and (natp start) (posp width))
            (equal (take width (nthcdr start chars))
                   (cons (nth start chars)
                         (take (1- width) (nthcdr (1+ start) chars)))))
   :rule-classes nil
   :hints (("Goal" :expand ((take width (nthcdr start chars)))
                   :in-theory (enable a64-writer-cdr-of-nthcdr)))))

; Reading consecutive octets gives the little-endian value of the field.
(local
 (defthm a64-writer-field-of-chars
   (implies (and (character-listp chars) (natp start) (natp width)
                 (<= (+ start width) (len chars)))
            (equal (elf-read-le (coerce chars 'string) start width)
                   (bits-le-value
                    (a64-writer-octets (take width (nthcdr start chars))))))
   :hints (("Goal" :induct (elf-read-le (coerce chars 'string) start width)
                   :in-theory (disable char ash bits-u))
           ("Subgoal *1/2" :use a64-writer-take-from-suffix))))

; The little-endian ELF writer prepends the indicated bytes.
(local
 (defthm a64-writer-elf-prepend-le
   (implies (and (natp width) (integerp word))
            (equal (boymoo-compiler::elf-prepend-le word width tail)
                   (append (a64-writer-byte-chars (bits-le-bytes width word))
                           tail)))
   :hints (("Goal" :induct (boymoo-compiler::elf-prepend-le word width tail)
                   :in-theory (enable bits-u bits-le-bytes-when-posp)))))

; The little-endian Mach-O writer uses the same octet order.
(local
 (defthm a64-writer-macho-prepend-le
   (implies (and (natp width) (integerp word))
            (equal (boymoo-compiler::macho-prepend-le word width tail)
                   (append (a64-writer-byte-chars (bits-le-bytes width word))
                           tail)))
   :hints (("Goal" :induct (boymoo-compiler::macho-prepend-le word width tail)
                   :in-theory (enable bits-u bits-le-bytes-when-posp)))))

; The ELF padding contributes one zero byte per remaining position.
(local
 (defthm a64-writer-elf-zeroes
   (equal (boymoo-compiler::elf-prepend-zeroes count tail)
          (append (acl2::repeat (nfix count) (code-char 0)) tail))
   :hints (("Goal" :induct (boymoo-compiler::elf-prepend-zeroes count tail)
                   :in-theory (e/d (acl2::repeat) (acl2::equal-of-append-repeat))))))

; The Mach-O padding contributes one zero byte per remaining position.
(local
 (defthm a64-writer-macho-zeroes
   (equal (boymoo-compiler::macho-prepend-zeroes count tail)
          (append (acl2::repeat (nfix count) (code-char 0)) tail))
   :hints (("Goal" :induct (boymoo-compiler::macho-prepend-zeroes count tail)
                   :in-theory (e/d (acl2::repeat) (acl2::equal-of-append-repeat))))))

; The two arguments of image-onto are consecutive fragment lists.
(local
 (defthm a64-writer-image-onto
   (implies (and (true-listp chunks) (true-listp tail))
            (equal (boymoo-compiler::image-onto chunks tail)
                   (append chunks tail)))))

; The byte characters of consecutive fragment lists concatenate.
(local
 (defthm a64-writer-chars-of-append
   (equal (a64-writer-chars (append left right))
          (append (a64-writer-chars left) (a64-writer-chars right)))))

; A concatenation of string fragments is another such list.
(local
 (defthm a64-writer-chunks-p-of-append
   (implies (and (a64-writer-chunks-p left) (a64-writer-chunks-p right))
            (a64-writer-chunks-p (append left right)))))

; The fragment-list predicate includes the empty final tail.
(local
 (defthm a64-writer-chunks-p-implies-true-list
   (implies (a64-writer-chunks-p chunks) (true-listp chunks))
   :rule-classes (:rewrite :forward-chaining)))

; Repeating a padding character gives a character list.
(local
 (defthm a64-writer-character-list-of-repeat
   (implies (characterp char)
            (character-listp (acl2::repeat count char)))
   :hints (("Goal" :in-theory (enable acl2::repeat)))))

; Conversion to a string preserves the length of the character sequence.
(local
 (defthm a64-writer-make-character-list-size
   (and (character-listp (acl2::make-character-list chars))
        (equal (len (acl2::make-character-list chars)) (len chars)))
   :hints (("Goal" :in-theory (enable acl2::make-character-list)))))

; The length of a string formed from a list is its list length.
(local
 (defthm a64-writer-string-of-list-size
   (equal (len (coerce (coerce chars 'string) 'list)) (len chars))
   :hints (("Goal"
            :use ((:instance acl2::completion-of-coerce
                             (acl2::x chars) (acl2::y 'string))
                  (:instance acl2::coerce-inverse-1
                             (acl2::x (acl2::make-character-list chars))))
            :in-theory (disable acl2::coerce-inverse-1)))))

; Aligning down removes exactly the low bits.
(local
 (defthm a64-writer-round-down-via-low-bits
   (implies (and (integerp value) (natp width))
            (equal (ash (ash value (- width)) width)
                   (- value (bits-u width value))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable bits-u)))))

; An aligned image entry has zero in its two low bits.
(local
 (defthm a64-writer-entry-low-bits
   (implies (a64-writer-entry-p entry size)
            (equal (bits-u 2 entry) 0))
   :hints (("Goal"
            :use (a64-writer-entry-facts
                  (:instance a64-writer-round-down-via-low-bits
                             (value entry) (width 2)))
            :in-theory (disable ash)))))

; A four-byte aligned entry stays aligned after adding an aligned base.
(local
 (defthm a64-writer-entry-at-aligned-base
   (implies (and (a64-writer-entry-p entry size)
                 (integerp base)
                 (equal (bits-u 2 base) 0))
            (equal (bits-u 2 (+ base entry)) 0))
   :rule-classes nil
   :hints (("Goal" :use (a64-writer-entry-low-bits
                         a64-writer-entry-facts
                         (:instance bits-u-of-+-of-bits-u-left
                                    (n 2) (x base) (y entry)))))))

; The compiler reserves four KiB for the ELF and program headers.
(local
 (defthm a64-writer-elf-header-characters
   (implies (and (integerp pc) (integerp size))
            (and (character-listp (boymoo-compiler::elf-prepend-header pc size nil))
                 (equal (len (boymoo-compiler::elf-prepend-header pc size nil))
                        #x1000)))
   :hints (("Goal"
            :in-theory (disable boymoo-compiler::elf-prepend-le
                                boymoo-compiler::elf-prepend-zeroes
                                a64-writer-byte-chars
                                (:executable-counterpart acl2::repeat))))))

; The compiler's ELF file is the header followed by the image fragments.
(local
 (defthm a64-writer-elf-file-chars
   (implies (and (a64-writer-image-p image)
                 (a64-writer-entry-p entry (car image)))
            (equal (boymoo-compiler::elf-image-executable image entry)
                   (coerce
                    (append
                     (boymoo-compiler::elf-prepend-header (+ #x401000 entry)
                                                         (+ #x1000 (car image))
                                                         nil)
                     (a64-writer-chars (cdr image)))
                    'string)))
   :hints (("Goal" :use ((:instance a64-writer-entry-facts (size (car image))))
                   :in-theory (disable boymoo-compiler::elf-prepend-header)))))

; A suffix beyond a prefix starts in the following character list.
(local
 (defthm a64-writer-nthcdr-of-append
   (implies (natp n)
            (equal (nthcdr n (append prefix tail))
                   (if (< n (len prefix))
                       (append (nthcdr n prefix) tail)
                     (nthcdr (- n (len prefix)) tail))))
   :hints (("Goal" :induct (nthcdr n prefix)
                   :in-theory (enable nthcdr)))))

; The length in the ELF segment header is the length of the written file.
(local
 (defthm a64-writer-elf-file-size
   (implies (and (a64-writer-image-p image)
                 (a64-writer-entry-p entry (car image)))
            (equal (length (boymoo-compiler::elf-image-executable image entry))
                   (+ #x1000 (car image))))
   :hints (("Goal"
            :use (a64-writer-image-facts
                  (:instance a64-writer-entry-facts (size (car image)))
                  (:instance a64-writer-elf-header-characters
                             (pc (+ #x401000 entry))
                             (size (+ #x1000 (car image)))))
            :in-theory (disable boymoo-compiler::elf-image-executable
                                boymoo-compiler::elf-prepend-header)))))

; The ELF code at file offset #x1000 consists of the supplied image bytes.
(defthmd a64-elf-writer-image-bytes
  (implies (and (a64-writer-image-p image)
                (a64-writer-entry-p entry (car image)))
           (equal (elf-span-bytes (boymoo-compiler::elf-image-executable image entry)
                                  (+ #x1000 (car image)) (car image) nil)
                  (a64-writer-image-bytes image)))
  :hints (("Goal"
           :use (a64-writer-image-facts
                 (:instance a64-writer-entry-facts (size (car image)))
                 (:instance a64-writer-elf-header-characters
                            (pc (+ #x401000 entry))
                            (size (+ #x1000 (car image))))
                 (:instance a64-writer-span-of-chars
                            (chars (append
                                    (boymoo-compiler::elf-prepend-header
                                     (+ #x401000 entry) (+ #x1000 (car image)) nil)
                                    (a64-writer-chars (cdr image))))
                            (end (+ #x1000 (car image)))
                            (count (car image)) (tail nil))
                 (:instance a64-writer-span-of-chars
                            (chars (a64-writer-chars (cdr image)))
                            (end (car image))
                            (count (car image)) (tail nil)))
           :in-theory (disable elf-span-bytes a64-writer-span-of-chars
                               boymoo-compiler::elf-image-executable
                               boymoo-compiler::elf-prepend-header))))

; The ELF writer emits one read-execute segment at the fixed virtual base.
(defthmd a64-elf-writer-header
  (let ((size (+ #x1000 (car image)))
        (pc (+ #x401000 entry)))
    (implies (and (a64-writer-image-p image)
                  (a64-writer-entry-p entry (car image))
                  (unsigned-byte-p 64 size)
                  (unsigned-byte-p 64 pc))
             (elf-single-segment-header-p
              (boymoo-compiler::elf-image-executable image entry)
              183 pc #x400000 size 5 #x10000)))
  :hints (("Goal"
           :use (a64-writer-image-facts
                 (:instance a64-writer-entry-facts (size (car image))))
           :in-theory (e/d (elf-single-segment-header-p)
                           (boymoo-compiler::elf-image-executable
                            boymoo-compiler::elf-prepend-le
                            boymoo-compiler::elf-prepend-zeroes
                            a64-writer-byte-chars elf-read-le ash bits-u
                            (:executable-counterpart boymoo-compiler::elf-prepend-zeroes)
                            (:executable-counterpart acl2::repeat))))))

; The linked base is aligned to every supported Linux page size.
(local
 (defthm a64-writer-elf-fixed-base-page-alignment
   (implies (member-equal page-size '(4096 16384 65536))
            (equal (elf-page-floor #x400000 (elf-page-bits page-size)) #x400000))))

; The compiler always serializes ELF output as a byte string.
(local
 (defthm a64-writer-elf-output-string
   (stringp (boymoo-compiler::elf-image-executable image entry))))

; The linked ELF header determines the mapped image at each page size.
(local
 (defthmd a64-writer-elf-load-from-header-with-page-size
   (let* ((size (length file))
          (end (elf-page-ceiling (+ #x400000 size) page-size (elf-page-bits page-size)))
          (layout (elf-single-segment-layout 183 pc #x400000 size size 5 #x10000)))
     (implies (and (stringp file) (<= 120 size)
                   (elf-single-segment-header-p file 183 pc #x400000 size 5 #x10000)
                   (<= #x400000 pc) (< pc (+ #x400000 size))
                   (member-equal page-size '(4096 16384 65536))
                   (<= end *elf-address-limit*))
              (equal (elf-load-with-page-size file 183 page-size)
                     (mv nil (list (elf-header layout) (elf-program-headers layout)
                                   #x400040 end nil)
                         (mem-write-bytes
                          #x400000 (elf-span-bytes file size size nil)
                          (mem-map #x400000 (- end #x400000) 5 (mem-empty)))))))
   :hints (("Goal"
            :use ((:instance elf-parse-of-single-segment-header
                             (machine 183) (entry pc) (base #x400000)
                             (memsz (length file)) (flags 5) (align #x10000))
                  (:instance elf-page-ceiling-covers-address (addr (length file)))
                  (:instance elf-page-ceiling-covers-address (addr (+ #x400000 (length file)))))
            :in-theory (disable elf-single-segment-header-p elf-parse-string
                                elf-page-ceiling elf-span-bytes (:definition elf-page-floor)
                                mem-map mem-write-bytes mem-empty (:definition length))))))

; The compiler's complete ELF file maps at its linked address with any
; supported page size.
(defthmd a64-elf-writer-image-mapping-with-page-size
  (let* ((file (boymoo-compiler::elf-image-executable image entry))
         (size (+ #x1000 (car image)))
         (pc (+ #x401000 entry))
         (end (elf-page-ceiling (+ #x400000 size) page-size (elf-page-bits page-size)))
         (layout (elf-single-segment-layout 183 pc #x400000 size size 5 #x10000)))
    (implies (and (a64-writer-image-p image)
                  (a64-writer-entry-p entry (car image))
                  (unsigned-byte-p 64 size)
                  (unsigned-byte-p 64 pc)
                  (member-equal page-size '(4096 16384 65536))
                  (<= end *elf-address-limit*))
             (equal (elf-load-with-page-size file 183 page-size)
                    (mv nil
                        (list (elf-header layout) (elf-program-headers layout)
                              #x400040 end nil)
                        (mem-write-bytes
                         #x400000 (elf-span-bytes file size size nil)
                         (mem-map #x400000 (- end #x400000) 5 (mem-empty)))))))
  :hints (("Goal"
           :use (a64-elf-writer-header a64-writer-elf-file-size
                 a64-writer-image-facts
                 (:instance a64-writer-entry-facts (size (car image)))
                 (:instance a64-writer-elf-load-from-header-with-page-size
                            (file (boymoo-compiler::elf-image-executable image entry))
                            (pc (+ #x401000 entry))))
           :in-theory (disable elf-load-with-page-size elf-page-ceiling elf-span-bytes
                               mem-map mem-write-bytes a64-writer-elf-file-chars
                               a64-writer-elf-file-size
                               boymoo-compiler::elf-image-executable (:definition length)))))

; The linked Linux image lies entirely within its rounded mapping.
(local
 (defthm a64-writer-elf-page-end-bound-with-page-size
   (implies (and (natp size) (member-equal page-size '(4096 16384 65536)))
            (<= (+ #x401000 size)
                (elf-page-ceiling (+ #x401000 size) page-size (elf-page-bits page-size))))
   :rule-classes (:rewrite :linear)
   :hints (("Goal" :use ((:instance elf-page-ceiling-covers-address
                                    (addr (+ #x401000 size))))
                   :in-theory (disable elf-page-ceiling)))))

; The compiler's ELF image has a startup state at any supported page size.
(defthmd a64-elf-writer-load-with-page-size
  (let* ((size (+ #x1000 (car image)))
         (file (boymoo-compiler::elf-image-executable image entry))
         (pc (+ #x401000 entry))
         (end (elf-page-ceiling (+ #x400000 size) page-size (elf-page-bits page-size)))
         (layout (elf-single-segment-layout 183 pc #x400000 size size 5 #x10000))
         (loaded (list (elf-header layout) (elf-program-headers layout)
                       #x400040 end nil))
         (memory (mem-write-bytes
                  #x401000 (a64-writer-image-bytes image)
                  (mem-write-bytes
                   #x400000 (elf-span-bytes file #x1000 #x1000 nil)
                   (mem-map #x400000 (- end #x400000) 5 (mem-empty))))))
    (implies (and (a64-writer-image-p image)
                  (a64-writer-entry-p entry (car image))
                  (member-equal page-size '(4096 16384 65536))
                  (<= end (- *a64-linux-stack-top* *a64-stack-size*)))
             (equal (a64-linux-load-with-page-size file input page-size)
                    (mv nil (a64-linux-initial-state loaded memory input page-size)))))
  :hints (("Goal"
           :use (a64-writer-image-facts
                 (:instance a64-writer-entry-facts (size (car image)))
                 (:instance a64-writer-elf-page-end-bound-with-page-size (size (car image)))
                 (:instance a64-writer-entry-at-aligned-base
                            (size (car image)) (base #x401000))
                 (:instance a64-writer-write-segment
                            (address #x400000) (size (car image))
                            (extent (+ #x1000 (car image)))
                            (file (boymoo-compiler::elf-image-executable image entry))
                            (memory (mem-map #x400000
                                             (- (elf-page-ceiling
                                                 (+ #x401000 (car image))
                                                 page-size (elf-page-bits page-size))
                                                #x400000)
                                             5 (mem-empty)))))
           :in-theory
           (e/d (unsigned-byte-p a64-elf-writer-image-bytes
                 a64-elf-writer-image-mapping-with-page-size)
                (a64-linux-initial-state elf-load-with-page-size
                 elf-page-ceiling elf-page-bits elf-span-bytes mem-map mem-write-bytes
                 mem-allowed-p mem-overlap-p
                 a64-writer-image-bytes a64-writer-elf-file-chars
                 boymoo-compiler::elf-image-executable)))))


; The default ELF loader uses four KiB pages.
(defthmd a64-elf-writer-image-mapping
  (let* ((file (boymoo-compiler::elf-image-executable image entry))
         (size (+ #x1000 (car image)))
         (pc (+ #x401000 entry))
         (end (elf-page-ceiling (+ #x400000 size) 4096 12))
         (layout (elf-single-segment-layout 183 pc #x400000 size size 5 #x10000)))
    (implies (and (a64-writer-image-p image)
                  (a64-writer-entry-p entry (car image))
                  (unsigned-byte-p 64 size)
                  (unsigned-byte-p 64 pc)
                  (<= end *elf-address-limit*))
             (equal (elf-load file 183)
                    (mv nil
                        (list (elf-header layout) (elf-program-headers layout)
                              #x400040 end nil)
                        (mem-write-bytes
                         #x400000 (elf-span-bytes file size size nil)
                         (mem-map #x400000 (- end #x400000) 5 (mem-empty)))))))
  :hints (("Goal"
           :use ((:instance a64-elf-writer-image-mapping-with-page-size (page-size 4096)))
           :in-theory (disable elf-load-with-page-size elf-page-ceiling elf-span-bytes
                               mem-map mem-write-bytes a64-writer-elf-file-chars
                               boymoo-compiler::elf-image-executable))))

; The default A64 Linux loader initializes the same four KiB process.
(defthmd a64-elf-writer-load
  (let* ((size (+ #x1000 (car image)))
         (file (boymoo-compiler::elf-image-executable image entry))
         (pc (+ #x401000 entry))
         (end (elf-page-ceiling (+ #x400000 size) 4096 12))
         (layout (elf-single-segment-layout 183 pc #x400000 size size 5 #x10000))
         (loaded (list (elf-header layout) (elf-program-headers layout)
                       #x400040 end nil))
         (memory (mem-write-bytes
                  #x401000 (a64-writer-image-bytes image)
                  (mem-write-bytes
                   #x400000 (elf-span-bytes file #x1000 #x1000 nil)
                   (mem-map #x400000 (- end #x400000) 5 (mem-empty))))))
    (implies (and (a64-writer-image-p image)
                  (a64-writer-entry-p entry (car image))
                  (<= end (- *a64-linux-stack-top* *a64-stack-size*)))
             (equal (a64-linux-load file input)
                    (mv nil (a64-linux-initial-state loaded memory input 4096)))))
  :hints (("Goal"
           :use ((:instance a64-elf-writer-load-with-page-size (page-size 4096)))
           :in-theory (disable a64-linux-load-with-page-size a64-linux-initial-state
                               elf-page-ceiling elf-span-bytes mem-map mem-write-bytes
                               a64-writer-image-bytes a64-writer-elf-file-chars
                               boymoo-compiler::elf-image-executable))))

; Loading a compiler ELF file begins at its linked entry address.
(defthmd a64-pc-after-elf-writer-load
  (implies
   (and (a64-writer-image-p image)
        (a64-writer-entry-p entry (car image))
        (<= (elf-page-ceiling (+ #x401000 (car image)) 4096 12)
            (- *a64-linux-stack-top* *a64-stack-size*)))
   (equal (a64-pc
           (mv-nth 1 (a64-linux-load (boymoo-compiler::elf-image-executable image entry)
                                     input)))
          (+ #x401000 entry)))
  :hints (("Goal"
           :use (a64-writer-image-facts
                 (:instance a64-writer-entry-facts (size (car image)))
                 (:instance a64-writer-elf-page-end-bound-with-page-size
                            (size (car image)) (page-size 4096)))
           :in-theory (e/d (a64-elf-writer-load a64-linux-entry-registers
                            unsigned-byte-p)
                           (a64-linux-load a64-linux-initial-state a64-pc
                            elf-page-ceiling elf-span-bytes mem-map mem-write-bytes
                            a64-writer-elf-file-chars
                            boymoo-compiler::elf-image-executable)))))

; Prepending a Mach-O name and prepending an image fragment use the same
; character order.
(local
 (defthm a64-writer-macho-prepend-string
   (equal (boymoo-compiler::macho-prepend-string text count tail)
          (boymoo-compiler::image-prepend-chars text count tail))
   :hints (("Goal" :induct (boymoo-compiler::macho-prepend-string text count tail)
                   :in-theory (disable a64-writer-image-prepend-chars)))))

; One four-byte word contributes four characters to a signature field.
(local
 (defthm a64-writer-prepend-be-size
   (let ((chars (boymoo-compiler::sha256-prepend-be word count tail)))
     (and (equal (len chars) (+ (nfix count) (len tail)))
          (equal (character-listp chars) (character-listp tail))))))

; The signature's word list contributes four bytes per word.
(local
 (defthm a64-writer-prepend-digest-size
   (let ((chars (boymoo-compiler::sha256-prepend-digest digest tail)))
     (and (equal (len chars) (+ (* 4 (len digest)) (len tail)))
          (equal (character-listp chars) (character-listp tail))))
   :hints (("Goal" :in-theory (disable boymoo-compiler::sha256-prepend-be)))))

; Adding compression states preserves the length of the state being updated.
(local
 (defthm a64-writer-sha-add-states-size
   (equal (len (boymoo-compiler::sha256-add-states state rounds)) (len state))))

; Compression preserves the number of digest words.
(local
 (defthm a64-writer-sha-compress-size
   (equal (len (boymoo-compiler::sha256-compress words state)) (len state))
   :hints (("Goal" :in-theory (disable boymoo-compiler::sha256-rounds
                                      boymoo-compiler::sha256-add-states)))))

; Every block preserves the digest width.
(local
 (defthm a64-writer-sha-blocks-size
   (equal (len (boymoo-compiler::sha256-blocks
                text offset count data-end message-end padded-end bits state))
          (len state))
   :hints (("Goal" :in-theory (disable boymoo-compiler::sha256-block-words
                                      boymoo-compiler::sha256-compress)))))

; A digest computed for a byte range contains eight words.
(local
 (defthm a64-writer-sha-range-size
   (equal (len (boymoo-compiler::sha256-range-words text start data-end message-end))
          8)
   :hints (("Goal" :in-theory (disable boymoo-compiler::sha256-blocks)))))

; A digest computed for a fragmented page also contains eight words.
(local
 (defthm a64-writer-sha-page-size
   (equal (len (mv-nth 0 (boymoo-compiler::sha256-page chunks at size))) 8)
   :hints (("Goal" :in-theory (disable boymoo-compiler::sha256-page-pieces
                                      boymoo-compiler::sha256-range-words
                                      boymoo-compiler::image-string)))))

; Reversing fragments preserves their total byte count.
(local
 (defthm a64-writer-chars-size-of-revappend
   (equal (len (a64-writer-chars (revappend chunks tail)))
          (+ (len (a64-writer-chars chunks)) (len (a64-writer-chars tail))))
   :hints (("Goal" :induct (revappend chunks tail)
                   :in-theory (enable revappend)))))

; Reversing and joining two fragment lists preserves their string elements.
(local
 (defthm a64-writer-chunks-p-of-revappend
   (implies (and (a64-writer-chunks-p chunks) (a64-writer-chunks-p tail))
            (a64-writer-chunks-p (revappend chunks tail)))
   :hints (("Goal" :induct (revappend chunks tail)
                   :in-theory (enable revappend)))))

; Each remaining code slot appends a 32-byte digest fragment.
(local
 (defthm a64-writer-code-slots-size
   (let ((slots (boymoo-compiler::macho-code-slots chunks at count digests)))
     (implies (a64-writer-chunks-p digests)
              (and (a64-writer-chunks-p slots)
                   (equal (len (a64-writer-chars slots))
                          (+ (* 32 (nfix count))
                             (len (a64-writer-chars digests)))))))
   :hints (("Goal"
            :induct (boymoo-compiler::macho-code-slots chunks at count digests)
            :in-theory (e/d (revappend)
                            (boymoo-compiler::sha256-page
                             boymoo-compiler::sha256-prepend-digest))))))

; The signature prefix contains one digest and the fixed-size metadata.
(local
 (defthm a64-writer-signature-prefix-size
   (equal (len (coerce (boymoo-compiler::macho-signature-prefix header text-size slots)
                       'list))
          (+ (boymoo-compiler::macho-blob-size 0) 32))
   :hints (("Goal"
            :in-theory (disable boymoo-compiler::sha256-prepend-be
                                boymoo-compiler::sha256-prepend-digest
                                boymoo-compiler::sha256-range-words
                                boymoo-compiler::macho-prepend-zeroes)))))

; Padding contributes the requested byte count to the existing characters.
(local
 (defthm a64-writer-image-zeroes-size
   (implies (character-listp chars)
            (equal (len (coerce (boymoo-compiler::image-zeroes count chars) 'list))
                   (+ (nfix count) (len chars))))))

; A padding fragment keeps the string-list type and contributes its size.
(local
 (defthm a64-writer-padding-size
   (let ((fragments (boymoo-compiler::image-padding count chunks)))
     (implies (a64-writer-chunks-p chunks)
              (and (a64-writer-chunks-p fragments)
                   (equal (len (a64-writer-chars fragments))
                          (+ (nfix count) (len (a64-writer-chars chunks)))))))
   :hints (("Goal" :in-theory (disable boymoo-compiler::image-zeroes)))))

; The compiler reserves four KiB before the first Mach-O image byte.
(local
 (defthm a64-writer-macho-header-size
   (implies (and (integerp entry) (integerp text-size) (integerp sig-size))
            (equal (len (coerce (boymoo-compiler::macho-header entry text-size sig-size)
                                'list))
                   #x1000))
   :hints (("Goal"
            :in-theory (disable boymoo-compiler::macho-prepend-le
                                boymoo-compiler::macho-prepend-zeroes
                                a64-writer-byte-chars
                                boymoo-compiler::macho-segment-size
                                (:executable-counterpart acl2::repeat))))))

; The reader and writer use the same Darwin page rounding.
(local
 (defthm a64-writer-macho-page-rounding
   (equal (a64-darwin-round-pages size)
          (boymoo-compiler::macho-segment-size size))))

; The rounded end of a Mach-O segment is at or beyond its requested end.
(local
 (defthm a64-writer-macho-rounding-lower-bound
   (implies (natp size)
            (<= size (boymoo-compiler::macho-segment-size size)))
   :rule-classes (:rewrite :linear)
   :hints (("Goal"
            :use ((:instance a64-writer-round-down-via-low-bits
                             (value (+ size #x3fff)) (width 14))
                  (:instance bits-u-upper-bound (x (+ size #x3fff)) (n 14)))
            :in-theory (disable ash)))))

; The rounded end is less than one additional Darwin page away.
(local
 (defthm a64-writer-macho-rounding-upper-bound
   (implies (natp size)
            (< (boymoo-compiler::macho-segment-size size) (+ size #x4000)))
   :rule-classes :linear
   :hints (("Goal"
            :use ((:instance a64-writer-round-down-via-low-bits
                             (value (+ size #x3fff)) (width 14)))
            :in-theory (disable ash)))))

; The low bits of a left-shifted page address are all zero.
(local
 (defthm a64-writer-page-rounding-aligned
   (equal (bits-u 14 (boymoo-compiler::macho-segment-size size)) 0)
   :hints (("Goal" :in-theory (enable bits-u-is-loghead)))))

(local
 (in-theory (disable boymoo-compiler::macho-prepend-le
                     boymoo-compiler::macho-prepend-zeroes
                     a64-writer-byte-chars elf-read-le char
                     acl2::append-of-cons binary-append
                     (:executable-counterpart boymoo-compiler::macho-prepend-zeroes)
                     (:executable-counterpart acl2::repeat))))

; Name checks use the corresponding interval of the character list.
(local (in-theory (enable acl2::subseq-list)))

; These fragments denote the encoded file header and each load command.
(local
 (defun a64-writer-encoded-macho-part (kind entry text-size sig-size)
   (case kind
     (:header (boymoo-compiler::macho-prepend-le32s
               '(#xfeedfacf #x0100000c 0 2 7 336 #x200085 0) nil))
     (:pagezero (boymoo-compiler::macho-prepend-segment
                 "__PAGEZERO" 0 *a64-macho-preferred-base* 0 0 0 nil))
     (:text (boymoo-compiler::macho-prepend-segment
             "__TEXT" *a64-macho-preferred-base* text-size 0 text-size 5 nil))
     (:linkedit (boymoo-compiler::macho-prepend-segment
                 "__LINKEDIT" (+ *a64-macho-preferred-base* text-size)
                 (boymoo-compiler::macho-segment-size sig-size)
                 text-size sig-size 1 nil))
     (:dyld-info (boymoo-compiler::macho-prepend-le32s
                  '(#x80000022 48 0 0 0 0 0 0 0 0 0 0) nil))
     (:dyld (boymoo-compiler::macho-prepend-le32s
             '(#xe 32 12) (boymoo-compiler::macho-prepend-install-name
                            "usr/lib/dyld" 20 nil)))
     (:main (boymoo-compiler::macho-prepend-le32s
             '(#x80000028 24)
             (boymoo-compiler::macho-prepend-le
              (+ #x1000 entry) 8 (boymoo-compiler::macho-prepend-le 0 8 nil))))
     (:signature (boymoo-compiler::macho-prepend-le32s
                  (list #x1d 16 text-size sig-size) nil))
     (otherwise nil))))

; A command can be skipped using its length before its fields are read.
(local
 (defund a64-writer-macho-part (kind entry text-size sig-size)
   (a64-writer-encoded-macho-part kind entry text-size sig-size)))

; The encoded fragments have the command sizes written in their headers.
(local
 (defthm a64-writer-macho-part-shape
   (let ((chars (a64-writer-macho-part kind entry text-size sig-size)))
     (implies (and (integerp entry) (integerp text-size) (integerp sig-size))
              (and
               (character-listp chars)
               (equal (len chars)
                      (case kind
                        ((:header :dyld) 32)
                        ((:pagezero :text :linkedit) 72)
                        (:dyld-info 48)
                        (:main 24)
                        (:signature 16)
                        (otherwise 0))))))
   :hints (("Goal" :in-theory (enable a64-writer-macho-part)))))

; The compiler's header contains the fragments in this order.
(local
 (defthm a64-writer-macho-header-parts
   (implies (and (integerp entry) (integerp text-size) (integerp sig-size))
            (equal
             (coerce (boymoo-compiler::macho-header entry text-size sig-size) 'list)
             (append (a64-writer-macho-part :header entry text-size sig-size)
                     (a64-writer-macho-part :pagezero entry text-size sig-size)
                     (a64-writer-macho-part :text entry text-size sig-size)
                     (a64-writer-macho-part :linkedit entry text-size sig-size)
                     (a64-writer-macho-part :dyld-info entry text-size sig-size)
                     (a64-writer-macho-part :dyld entry text-size sig-size)
                     (a64-writer-macho-part :main entry text-size sig-size)
                     (a64-writer-macho-part :signature entry text-size sig-size)
                     (acl2::repeat 3728 (code-char 0)))))
   :hints (("Goal"
            :in-theory (e/d (a64-writer-macho-part acl2::append-of-cons)
                            (boymoo-compiler::macho-segment-size
                             (:executable-counterpart boymoo-compiler::macho-prepend-segment)
                             (:executable-counterpart boymoo-compiler::macho-prepend-le32s)
                             (:executable-counterpart boymoo-compiler::macho-prepend-install-name)
                             (:executable-counterpart boymoo-compiler::macho-prepend-padded-name)))))))

; A read inside a fragment exposes only that fragment's bytes.
(local
 (defthm a64-writer-nthcdr-of-macho-part
   (equal (nthcdr n (a64-writer-macho-part kind entry text-size sig-size))
          (nthcdr n (a64-writer-encoded-macho-part kind entry text-size sig-size)))
   :hints (("Goal" :in-theory (enable a64-writer-macho-part)))))

; A field at the beginning of a fragment reads that fragment's prefix.
(local
 (defthm a64-writer-take-of-macho-part
   (equal (take n (a64-writer-macho-part kind entry text-size sig-size))
          (take n (a64-writer-encoded-macho-part kind entry text-size sig-size)))
   :hints (("Goal" :in-theory (enable a64-writer-macho-part)))))

; A single-character read likewise exposes only its fragment.
(local
 (defthm a64-writer-nth-of-macho-part
   (equal (nth n (a64-writer-macho-part kind entry text-size sig-size))
          (nth n (a64-writer-encoded-macho-part kind entry text-size sig-size)))
   :hints (("Goal" :in-theory (enable a64-writer-macho-part)))))

(local (in-theory (disable boymoo-compiler::macho-header)))

; Zero padding has zero little-endian value.
(local
 (defthm a64-writer-zero-padding-value
   (equal (bits-le-value (a64-writer-octets (acl2::repeat count (code-char 0))))
          0)
   :hints (("Goal" :in-theory (enable acl2::repeat)))))

; Short constant padding in a name field can be inspected directly.
(local
 (defthm a64-writer-small-padding
   (implies (syntaxp (and (quotep count) (natp (unquote count))
                         (< (unquote count) 16)))
            (equal (acl2::repeat count char)
                   (if (zp count)
                       nil
                     (cons char (acl2::repeat (1- count) char)))))
   :hints (("Goal" :in-theory (enable acl2::repeat)))))

; Read the compiler's fixed Mach-O file header before the load commands.
(local
 (defthmd a64-writer-macho-file-header
   (let ((file (coerce
                (append
                 (coerce (boymoo-compiler::macho-header entry text-size sig-size) 'list)
                 tail)
                'string)))
     (implies (and (integerp entry) (integerp text-size) (integerp sig-size)
                   (character-listp tail))
              (and (equal (elf-read-le file 0 4) #xfeedfacf)
                   (equal (elf-read-le file 4 4) #x0100000c)
                   (equal (elf-read-le file 8 4) 0)
                   (equal (elf-read-le file 12 4) 2)
                   (equal (elf-read-le file 16 4) 7)
                   (equal (elf-read-le file 20 4) 336)
                   (equal (elf-read-le file 24 4) #x200085)
                   (equal (elf-read-le file 28 4) 0))))
   :hints (("Goal" :in-theory (disable boymoo-compiler::macho-segment-size)))))

; The compiler's seven commands are indexed at their on-disk offsets.
(local
 (defthmd a64-writer-macho-command-fields
   (let* ((header (boymoo-compiler::macho-header entry text-size sig-size))
          (file (coerce (append (coerce header 'list) tail) 'string)))
     (implies (and (integerp entry) (integerp text-size) (integerp sig-size)
                   (character-listp tail))
              (and (equal (elf-read-le file 32 4) #x19)
                   (equal (elf-read-le file 36 4) 72)
                   (equal (elf-read-le file 104 4) #x19)
                   (equal (elf-read-le file 108 4) 72)
                   (equal (elf-read-le file 176 4) #x19)
                   (equal (elf-read-le file 180 4) 72)
                   (equal (elf-read-le file 248 4) #x80000022)
                   (equal (elf-read-le file 252 4) 48)
                   (equal (elf-read-le file 296 4) #xe)
                   (equal (elf-read-le file 300 4) 32)
                   (equal (elf-read-le file 328 4) #x80000028)
                   (equal (elf-read-le file 332 4) 24)
                   (equal (elf-read-le file 352 4) #x1d)
                   (equal (elf-read-le file 356 4) 16))))
   :hints (("Goal" :in-theory (disable boymoo-compiler::macho-segment-size)))))

; The three segment commands designate distinct regions.
(local
 (defthmd a64-writer-macho-command-kinds
   (let* ((header (boymoo-compiler::macho-header entry text-size sig-size))
          (file (coerce (append (coerce header 'list) tail) 'string)))
     (implies (and (integerp entry) (integerp text-size) (integerp sig-size)
                   (character-listp tail))
              (and (equal (a64-macho-segment-kind file 32 72) :pagezero)
                   (equal (a64-macho-segment-kind file 104 72) :text)
                   (equal (a64-macho-segment-kind file 176 72) :linkedit))))
   :hints (("Goal" :in-theory (disable boymoo-compiler::macho-segment-size)))))

; Open the scanner when its remaining command count is a literal.
(local
 (defthm a64-writer-open-macho-command-table
   (implies
    (syntaxp (quotep count))
    (equal
     (a64-macho-command-table file offset end count commands)
     (cond ((zp count) (and (equal offset end) commands))
           ((< end (+ offset 8)) nil)
           (t
            (let* ((command (elf-read-le file offset 4))
                   (size (elf-read-le file (+ offset 4) 4))
                   (next (+ offset size)))
              (and (<= 8 size) (equal (bits-u 3 size) 0) (<= next end)
                   (let ((kind (a64-macho-command-kind file offset command size)))
                     (and kind (not (assoc-equal kind commands))
                          (a64-macho-command-table
                           file next end (1- count) (acons kind offset commands))))))))))
   :hints (("Goal"
            :expand ((a64-macho-command-table file offset end count commands))
            :in-theory (disable a64-macho-command-kind elf-read-le)))))

; Index the known commands without unfolding the file writer.
(local
 (defthmd a64-writer-macho-command-table
   (let ((file (coerce
                (append
                 (coerce (boymoo-compiler::macho-header entry text-size sig-size) 'list)
                 tail)
                'string)))
     (implies (and (integerp entry) (integerp text-size) (integerp sig-size)
                   (character-listp tail))
              (equal (a64-macho-command-table file 32 368 7 nil)
                     '((:signature . 352) (:main . 328) (:dyld . 296)
                       (:dyld-info . 248) (:linkedit . 176) (:text . 104)
                       (:pagezero . 32)))))
   :hints (("Goal"
            :use (a64-writer-macho-command-fields a64-writer-macho-command-kinds)
            :in-theory (disable boymoo-compiler::macho-header
                                a64-macho-segment-kind a64-macho-command-table)))))

; The three segment fields give the guard, text and signature layout.
(local
 (defthmd a64-writer-macho-segments
   (let* ((header (boymoo-compiler::macho-header entry text-size sig-size))
          (file (coerce (append (coerce header 'list) tail) 'string)))
     (implies (and (integerp entry) (unsigned-byte-p 32 text-size)
                   (unsigned-byte-p 32 sig-size) (character-listp tail))
              (and (equal (a64-macho-read-segment file 32)
                          (list 0 *a64-macho-preferred-base* 0 0 0))
                   (equal (a64-macho-read-segment file 104)
                          (list *a64-macho-preferred-base* text-size 0 text-size 5))
                   (equal (a64-macho-read-segment file 176)
                          (list (+ *a64-macho-preferred-base* text-size)
                                (boymoo-compiler::macho-segment-size sig-size)
                                text-size sig-size 1)))))
   :hints (("Goal"
            :in-theory (disable boymoo-compiler::macho-segment-size)
            :use ((:instance a64-writer-macho-rounding-upper-bound
                             (size sig-size))
                  (:instance a64-writer-macho-rounding-lower-bound
                             (size sig-size)))))))

; The dyld command tests the exact install name and empty fixup table.
(local
 (defthmd a64-writer-macho-dyld-commands
   (let* ((header (boymoo-compiler::macho-header entry text-size sig-size))
          (file (coerce (append (coerce header 'list) tail) 'string)))
     (implies (and (integerp entry) (integerp text-size) (integerp sig-size)
                   (character-listp tail))
              (and (a64-macho-dyld-p file 296)
                   (a64-macho-zeroes-p file 256 40))))
   :hints (("Goal" :in-theory (disable boymoo-compiler::macho-segment-size)))))

; The entry and signature commands give their file offsets and extents.
(local
 (defthmd a64-writer-macho-entry-and-signature
   (let* ((header (boymoo-compiler::macho-header entry text-size sig-size))
          (file (coerce (append (coerce header 'list) tail) 'string)))
     (implies (and (natp entry) (<= (+ #x1004 entry) text-size)
                   (unsigned-byte-p 32 text-size) (unsigned-byte-p 32 sig-size)
                   (character-listp tail))
              (and (equal (elf-read-le file 336 8) (+ #x1000 entry))
                   (equal (elf-read-le file 344 8) 0)
                   (equal (elf-read-le file 360 4) text-size)
                   (equal (elf-read-le file 364 4) sig-size))))
   :hints (("Goal" :in-theory (disable boymoo-compiler::macho-segment-size)))))

; An absent segment has no descriptor.
(local
 (defthm a64-writer-absent-macho-segment
   (equal (a64-macho-read-segment file nil) nil)))

; Empty dyld information permits the compiler's fixed segment layout.
(local
 (defthmd a64-writer-macho-header-parses
   (let* ((header (boymoo-compiler::macho-header entry text-size sig-size))
          (file (coerce (append (coerce header 'list) tail) 'string)))
     (implies (and (natp entry)
                   (equal (bits-u 2 entry) 0)
                   (<= (+ #x1004 entry) text-size)
                   (unsigned-byte-p 32 text-size)
                   (equal (bits-u 14 text-size) 0)
                   (posp sig-size)
                   (unsigned-byte-p 32 sig-size)
                   (character-listp tail)
                   (equal (len tail) (+ (- text-size #x1000) sig-size)))
              (equal (a64-macho-parse-string file)
                     (list (+ #x1000 entry)
                           (list *a64-macho-preferred-base* text-size 0 text-size 5)
                           nil
                           (list (+ *a64-macho-preferred-base* text-size)
                                 (boymoo-compiler::macho-segment-size sig-size)
                                 text-size sig-size 1)))))
   :hints (("Goal"
            :use ((:instance bits-u-of-+-of-bits-u-left
                             (n 2) (x #x1000) (y entry)))
            :in-theory
            (e/d (a64-writer-macho-file-header a64-writer-macho-command-table
                  a64-writer-macho-segments a64-writer-macho-dyld-commands
                  a64-writer-macho-entry-and-signature)
                 (boymoo-compiler::macho-header
                  boymoo-compiler::macho-segment-size
                  a64-macho-command-table a64-macho-read-segment
                  a64-macho-dyld-p a64-macho-zeroes-p a64-darwin-round-pages
                  a64-writer-macho-header-parts a64-writer-field-of-chars
                  a64-writer-open-macho-command-table ash bits-u))))))

; The image page count fits in the signature's slot count.
(local
 (defthm a64-writer-macho-slot-range
   (implies (and (natp text-size)
                 (<= #x1000 text-size)
                 (< text-size #x100000000))
            (and (posp (ash text-size -12))
                 (<= (ash text-size -12) #xfffff)))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable ash logtail)))))

; The signature stores thirty-two bytes per code slot.
(local
 (defthm a64-writer-signature-slot-bytes
   (implies (integerp slots)
            (equal (ash slots 5) (* 32 slots)))
   :hints (("Goal" :in-theory (enable ash)))))

; The serialized signature size includes the entire code directory,
; rounded up to the next sixteen-byte boundary.
(local
 (defthm a64-writer-signature-bounds
   (implies (and (posp slots) (<= slots #xfffff))
            (let ((blob-size (boymoo-compiler::macho-blob-size slots))
                  (sig-size (boymoo-compiler::macho-signature-size slots)))
              (and (posp sig-size)
                   (unsigned-byte-p 32 sig-size)
                   (<= blob-size sig-size))))
   :hints (("Goal"
            :use ((:instance a64-writer-round-down-via-low-bits
                             (value (+ (boymoo-compiler::macho-blob-size slots) 15))
                             (width 4))
                  (:instance bits-u-upper-bound
                             (x (+ (boymoo-compiler::macho-blob-size slots) 15)) (n 4)))
            :in-theory (enable ash unsigned-byte-p)))))

; The Mach-O file consists of a header, image, padding and signature. The
; digest bytes stay opaque to the loader, and their serialized size is fixed.
(local
 (defthmd a64-writer-macho-file-chars
   (let* ((size (car image))
          (text-size (boymoo-compiler::macho-segment-size (+ #x1000 size)))
          (slots (ash text-size -12))
          (sig-size (boymoo-compiler::macho-signature-size slots))
          (header (boymoo-compiler::macho-header entry text-size sig-size))
          (file (boymoo-compiler::macho-image-executable image entry))
          (tail (nthcdr #x1000 (coerce file 'list))))
     (implies (and (a64-writer-image-p image)
                   (a64-writer-entry-p entry size)
                   (< text-size #x100000000))
              (and (equal file (coerce (append (coerce header 'list) tail) 'string))
                   (character-listp tail)
                   (equal (len (coerce file 'list)) (+ text-size sig-size))
                   (equal (len tail) (+ (- text-size #x1000) sig-size))
                   (equal (take size tail) (a64-writer-chars (cdr image))))))
   :hints (("Goal"
            :use (a64-writer-image-facts
                  (:instance a64-writer-entry-facts (size (car image)))
                  (:instance a64-writer-macho-slot-range
                             (text-size (boymoo-compiler::macho-segment-size
                                         (+ #x1000 (car image)))))
                  (:instance a64-writer-signature-bounds
                             (slots (ash (boymoo-compiler::macho-segment-size
                                          (+ #x1000 (car image))) -12))))
            :in-theory (disable boymoo-compiler::macho-code-slots
                                boymoo-compiler::macho-signature-prefix
                                boymoo-compiler::macho-header
                                boymoo-compiler::macho-signature-size
                                boymoo-compiler::macho-segment-size
                                boymoo-compiler::image-padding
                                boymoo-compiler::image-onto
                                boymoo-compiler::image-characters
                                a64-writer-macho-header-parts
                                ash)))))

; The compiler's Mach-O file parses to the text and signature segments
; and has no data segment or dyld fixups.
(defthmd a64-macho-writer-header
  (let* ((size (car image))
         (text-size (boymoo-compiler::macho-segment-size (+ #x1000 size)))
         (sig-size (boymoo-compiler::macho-signature-size (ash text-size -12)))
         (file (boymoo-compiler::macho-image-executable image entry)))
    (implies (and (a64-writer-image-p image)
                  (a64-writer-entry-p entry size)
                  (< text-size #x100000000))
             (equal (a64-macho-parse file)
                    (list (+ #x1000 entry)
                          (list *a64-macho-preferred-base* text-size 0 text-size 5)
                          nil
                          (list (+ *a64-macho-preferred-base* text-size)
                                (boymoo-compiler::macho-segment-size sig-size)
                                text-size sig-size 1)))))
  :hints (("Goal"
           :use (a64-writer-macho-file-chars a64-writer-image-facts
                 (:instance a64-writer-entry-facts (size (car image)))
                 (:instance a64-writer-entry-low-bits (size (car image)))
                 (:instance a64-writer-macho-slot-range
                            (text-size (boymoo-compiler::macho-segment-size
                                        (+ #x1000 (car image)))))
                 (:instance a64-writer-macho-header-parses
                            (text-size (boymoo-compiler::macho-segment-size
                                        (+ #x1000 (car image))))
                            (sig-size (boymoo-compiler::macho-signature-size
                                       (ash (boymoo-compiler::macho-segment-size
                                             (+ #x1000 (car image))) -12)))
                            (tail (nthcdr #x1000
                                          (coerce (boymoo-compiler::macho-image-executable
                                                   image entry) 'list)))))
           :in-theory (disable a64-macho-parse-string
                               boymoo-compiler::macho-image-executable
                               boymoo-compiler::macho-header
                               boymoo-compiler::macho-signature-size
                               boymoo-compiler::macho-segment-size ash))))

; The Mach-O code at file offset #x1000 is the supplied assembled image.
(defthmd a64-macho-writer-image-bytes
  (let* ((size (car image))
         (text-size (boymoo-compiler::macho-segment-size (+ #x1000 size)))
         (file (boymoo-compiler::macho-image-executable image entry)))
    (implies (and (a64-writer-image-p image)
                  (a64-writer-entry-p entry size)
                  (< text-size #x100000000))
             (equal (elf-span-bytes file (+ #x1000 size) size nil)
                    (a64-writer-image-bytes image))))
  :hints (("Goal"
           :use (a64-writer-macho-file-chars a64-writer-image-facts
                 (:instance a64-writer-macho-rounding-lower-bound
                            (size (+ #x1000 (car image))))
                 (:instance a64-writer-macho-slot-range
                            (text-size (boymoo-compiler::macho-segment-size
                                        (+ #x1000 (car image)))))
                 (:instance a64-writer-signature-bounds
                            (slots (ash (boymoo-compiler::macho-segment-size
                                         (+ #x1000 (car image))) -12)))
                 (:instance acl2::coerce-inverse-2
                            (x (boymoo-compiler::macho-image-executable image entry)))
                 (:instance a64-writer-span-of-chars
                            (chars (coerce (boymoo-compiler::macho-image-executable
                                            image entry) 'list))
                            (end (+ #x1000 (car image))) (count (car image)) (tail nil))
                 (:instance a64-writer-span-of-chars
                            (chars (a64-writer-chars (cdr image)))
                            (end (car image)) (count (car image)) (tail nil)))
           :in-theory (disable elf-span-bytes a64-writer-span-of-chars
                               boymoo-compiler::macho-image-executable
                               boymoo-compiler::macho-header
                               boymoo-compiler::macho-signature-size
                               boymoo-compiler::macho-segment-size ash))))

; The Mach-O writer initializes the process at LC_MAIN for every admitted
; text base. The exact mapped image is the file's text and signature in
; read-execute and read-only pages, followed by the startup stack.
(defthmd a64-macho-writer-load
  (let* ((size (car image))
         (text-size (boymoo-compiler::macho-segment-size (+ #x1000 size)))
         (sig-size (boymoo-compiler::macho-signature-size (ash text-size -12)))
         (link-size (boymoo-compiler::macho-segment-size sig-size))
         (file (boymoo-compiler::macho-image-executable image entry))
         (pc (+ base #x1000 entry))
         (end (+ base text-size link-size))
         (guard (mem-map 0 *a64-macho-preferred-base* 0 (mem-empty)))
         (text (mem-write-bytes
                (+ base #x1000 size)
                (elf-span-bytes file text-size (- text-size (+ #x1000 size)) nil)
                (mem-write-bytes
                 (+ base #x1000) (a64-writer-image-bytes image)
                 (mem-write-bytes base (elf-span-bytes file #x1000 #x1000 nil)
                                  (mem-map base text-size 5 guard)))))
         (memory (mem-write-bytes
                  (+ base text-size)
                  (elf-span-bytes file (+ text-size sig-size) sig-size nil)
                  (mem-map (+ base text-size) link-size 1 text))))
    (implies (and (a64-writer-image-p image)
                  (a64-writer-entry-p entry size)
                  (< text-size #x100000000)
                  (natp base)
                  (<= *a64-macho-preferred-base* base)
                  (equal (bits-u 14 base) 0)
                  (<= end (- *a64-darwin-stack-top* *a64-stack-size*)))
             (equal (a64-macos-load file input base)
                    (mv nil (a64-darwin-initial-state
                             pc memory input (max #x1000000000 end))))))
  :hints (("Goal"
           :use (a64-writer-image-facts
                 (:instance a64-writer-macho-rounding-lower-bound
                            (size (+ #x1000 (car image))))
                 (:instance a64-macos-load-after-parse
                            (file (boymoo-compiler::macho-image-executable image entry)))
                 (:instance a64-writer-write-segment
                            (address base) (size (car image))
                            (extent (boymoo-compiler::macho-segment-size (+ #x1000 (car image))))
                            (file (boymoo-compiler::macho-image-executable image entry))
                            (memory
                             (mem-map base
                                      (boymoo-compiler::macho-segment-size (+ #x1000 (car image)))
                                      5 (mem-map 0 *a64-macho-preferred-base* 0 (mem-empty))))))
           :in-theory (e/d (a64-macho-writer-header a64-macho-writer-image-bytes)
                           (a64-macos-load a64-macho-parse a64-darwin-initial-state
                            a64-pc elf-span-bytes mem-map mem-write-bytes
                            a64-writer-image-bytes
                            boymoo-compiler::macho-image-executable
                            boymoo-compiler::macho-signature-size
                            boymoo-compiler::macho-segment-size ash)))))

; The initial PC is the machine-width form of the entry address.
(local
 (defthm a64-writer-pc-of-darwin-initial-state
   (equal (a64-pc (a64-darwin-initial-state entry memory input mmap-base))
          (bits-u 64 entry))
   :hints (("Goal" :in-theory (disable mem-map a64-stack-write-words
                                        a64-stack-write-string bits-u)))))

; The loaded PC agrees with the entry selected by the compiler at any
; supported slide.
(defthmd a64-pc-after-macho-writer-load
  (let* ((size (car image))
         (text-size (boymoo-compiler::macho-segment-size (+ #x1000 size)))
         (sig-size (boymoo-compiler::macho-signature-size (ash text-size -12)))
         (link-size (boymoo-compiler::macho-segment-size sig-size))
         (file (boymoo-compiler::macho-image-executable image entry)))
    (implies (and (a64-writer-image-p image)
                  (a64-writer-entry-p entry size)
                  (< text-size #x100000000)
                  (natp base)
                  (<= *a64-macho-preferred-base* base)
                  (equal (bits-u 14 base) 0)
                  (<= (+ base text-size link-size)
                      (- *a64-darwin-stack-top* *a64-stack-size*)))
             (equal (a64-pc (mv-nth 1 (a64-macos-load file input base)))
                    (+ base #x1000 entry))))
  :hints (("Goal"
           :use (a64-writer-image-facts
                 (:instance a64-writer-entry-facts (size (car image)))
                 (:instance a64-writer-macho-rounding-lower-bound
                            (size (+ #x1000 (car image))))
                 (:instance a64-writer-macho-slot-range
                            (text-size (boymoo-compiler::macho-segment-size
                                        (+ #x1000 (car image)))))
                 (:instance a64-writer-signature-bounds
                            (slots (ash (boymoo-compiler::macho-segment-size
                                         (+ #x1000 (car image))) -12)))
                 (:instance a64-writer-macho-rounding-lower-bound
                            (size (boymoo-compiler::macho-signature-size
                                   (ash (boymoo-compiler::macho-segment-size
                                         (+ #x1000 (car image))) -12)))))
           :in-theory
           (e/d (a64-macho-writer-load unsigned-byte-p)
                (a64-macos-load a64-macho-parse a64-darwin-initial-state a64-pc
                  elf-span-bytes mem-map mem-write-bytes
                  boymoo-compiler::macho-image-executable
                  boymoo-compiler::macho-signature-size
                  boymoo-compiler::macho-segment-size ash)))))

; Reading and writing an octet leaves its value unchanged.
(local
 (defthm a64-writer-low-octet
   (implies (unsigned-byte-p 8 byte)
            (equal (mem-low-bits 8 byte) byte))
   :hints (("Goal"
            :use ((:instance bits-u-when-unsigned-byte-p (n 8) (x byte)))
            :in-theory (enable bits-u)))))

; A file span already contains only octets.
(local
 (defthm a64-writer-octets-of-span
   (equal (mem-octets (elf-span-bytes file end count tail))
          (elf-span-bytes file end count (mem-octets tail)))
   :hints (("Goal" :induct (elf-span-bytes file end count tail)
                   :in-theory (disable mem-low-bits char)))))

; The image contributes its declared number of octets.
(local
 (defthm a64-writer-image-length
   (implies (a64-writer-image-p image)
            (equal (len (a64-writer-image-bytes image)) (car image)))
   :hints (("Goal"
            :use a64-writer-image-facts
            :in-theory (disable elf-span-bytes a64-writer-span-of-chars)))))

; Reading the mapped image interval after writing it gives its exact bytes.
(local
 (defthm a64-writer-read-image-after-write
   (implies (and (a64-writer-image-p image)
                 (mem-ordered-p memory)
                 (mem-allowed-p address (car image) 0 memory))
            (equal (mem-read-bytes address (car image)
                                   (mem-write-bytes address (a64-writer-image-bytes image)
                                                    memory))
                   (a64-writer-image-bytes image)))
   :hints (("Goal"
            :use ((:instance mem-read-bytes-after-write-bytes
                             (addr address) (bytes (a64-writer-image-bytes image))
                             (mem memory)))
            :in-theory (disable mem-read-bytes-after-write-bytes
                                mem-read-bytes mem-write-bytes
                                mem-ordered-p mem-allowed-p elf-span-bytes
                                a64-writer-span-of-chars)))))

; An interval fully inside a mapping has exactly its permission bits.
(local
 (defthm a64-writer-permissions-inside-map
   (implies (and (mem-ordered-p memory)
                 (natp start) (natp size) (natp address) (posp count)
                 (<= start address) (<= (+ address count) (+ start size)))
            (equal (mem-allowed-p address count request (mem-map start size perm memory))
                   (mem-permits-p (mem-low-bits 3 perm) (mem-low-bits 3 request))))
   :hints (("Goal"
            :use ((:instance mem-allowed-p-after-map
                             (query address) (addr start) (len size) (mem memory)))
            :in-theory (disable mem-map mem-ordered-p mem-permits-p mem-low-bits)))))

; Stack strings preserve both observations of an interval below the write.
(local
 (defthm a64-writer-observations-after-stack-string
   (implies (and (natp start) (<= (+ (nfix address) (nfix count)) start))
            (and (equal (mem-read-bytes address count
                                        (a64-stack-write-string start text memory))
                        (mem-read-bytes address count memory))
                 (equal (mem-allowed-p address count request
                                       (a64-stack-write-string start text memory))
                        (mem-allowed-p address count request memory))))
   :hints (("Goal" :in-theory (disable mem-read-bytes mem-write-bytes
                                        mem-allowed-p elf-span-bytes)))))

; Stack words preserve both observations of an interval below the write.
(local
 (defthm a64-writer-observations-after-stack-words
   (implies (and (natp start) (<= (+ (nfix address) (nfix count)) start))
            (and (equal (mem-read-bytes address count
                                        (a64-stack-write-words start words memory))
                        (mem-read-bytes address count memory))
                 (equal (mem-allowed-p address count request
                                       (a64-stack-write-words start words memory))
                        (mem-allowed-p address count request memory))))
   :hints (("Goal" :induct (a64-stack-write-words start words memory)
                   :in-theory (disable mem-read-bytes mem-allowed-p mem-write)))))

; The Linux entry stack preserves the observations below its mapping.
(local
 (defthm a64-writer-observations-of-linux-entry
   (let ((next (a64-memory (a64-linux-initial-state layout memory input page-size))))
     (implies (and (mem-ordered-p memory)
                   (<= (+ (nfix address) (nfix count))
                       (- *a64-linux-stack-top* *a64-stack-size*)))
              (and (equal (mem-read-bytes address count next)
                          (mem-read-bytes address count memory))
                   (equal (mem-allowed-p address count request next)
                          (mem-allowed-p address count request memory)))))
   :hints (("Goal"
            :in-theory (disable mem-read-bytes mem-allowed-p mem-map mem-write
                                mem-ordered-p a64-stack-write-string a64-stack-write-words
                                linux-env-add-anonymous linux-env-configure
                                elf-entry elf-phdr-address elf-phent elf-phnum)))))

; The dyld entry stack preserves the observations below its mapping.
(local
 (defthm a64-writer-observations-of-darwin-entry
   (let ((next (a64-memory (a64-darwin-initial-state entry memory input mmap-base))))
     (implies (and (mem-ordered-p memory)
                   (<= (+ (nfix address) (nfix count))
                       (- *a64-darwin-stack-top* *a64-stack-size*)))
              (and (equal (mem-read-bytes address count next)
                          (mem-read-bytes address count memory))
                   (equal (mem-allowed-p address count request next)
                          (mem-allowed-p address count request memory)))))
   :hints (("Goal"
            :in-theory (disable mem-read-bytes mem-allowed-p mem-map mem-ordered-p
                                a64-stack-write-string a64-stack-write-words)))))

; ELF sets the linked PC and supplies the image and permissions at every
; supported page size.
(defthmd a64-elf-writer-entry-image-with-page-size
  (let* ((size (car image))
         (file (boymoo-compiler::elf-image-executable image entry))
         (end (elf-page-ceiling (+ #x401000 size) page-size (elf-page-bits page-size)))
         (machine (mv-nth 1 (a64-linux-load-with-page-size file input page-size)))
         (memory (a64-memory machine)))
    (implies (and (a64-writer-image-p image)
                  (a64-writer-entry-p entry size)
                  (member-equal page-size '(4096 16384 65536))
                  (<= end (- *a64-linux-stack-top* *a64-stack-size*)))
             (and (not (mv-nth 0 (a64-linux-load-with-page-size file input page-size)))
                  (equal (a64-pc machine) (+ #x401000 entry))
                  (equal (mem-read-bytes #x401000 size memory)
                         (a64-writer-image-bytes image))
                  (equal (mem-allowed-p #x401000 size request memory)
                         (mem-permits-p 5 (mem-low-bits 3 request))))))
  :hints (("Goal"
           :use (a64-writer-image-facts
                 (:instance a64-writer-entry-facts (size (car image)))
                 (:instance elf-page-ceiling-covers-address
                            (addr (+ #x401000 (car image)))))
           :in-theory
           (e/d (a64-elf-writer-load-with-page-size a64-linux-entry-registers unsigned-byte-p)
                (a64-linux-load-with-page-size a64-linux-initial-state a64-pc a64-memory
                 elf-page-ceiling elf-page-bits elf-span-bytes mem-map mem-write-bytes
                 mem-read-bytes mem-allowed-p mem-ordered-p mem-low-bits mem-permits-p
                 a64-writer-image-bytes a64-writer-elf-file-chars
                 boymoo-compiler::elf-image-executable)))))

; The default Linux page size gives the same linked entry image.
(defthmd a64-elf-writer-entry-image
  (let* ((size (car image))
         (file (boymoo-compiler::elf-image-executable image entry))
         (end (elf-page-ceiling (+ #x401000 size) 4096 12))
         (machine (mv-nth 1 (a64-linux-load file input)))
         (memory (a64-memory machine)))
    (implies (and (a64-writer-image-p image)
                  (a64-writer-entry-p entry size)
                  (<= end (- *a64-linux-stack-top* *a64-stack-size*)))
             (and (not (mv-nth 0 (a64-linux-load file input)))
                  (equal (a64-pc machine) (+ #x401000 entry))
                  (equal (mem-read-bytes #x401000 size memory)
                         (a64-writer-image-bytes image))
                  (equal (mem-allowed-p #x401000 size request memory)
                         (mem-permits-p 5 (mem-low-bits 3 request))))))
  :hints (("Goal"
           :use ((:instance a64-elf-writer-entry-image-with-page-size (page-size 4096)))
           :in-theory (disable a64-linux-load-with-page-size a64-pc a64-memory
                               elf-page-ceiling mem-read-bytes mem-allowed-p mem-permits-p
                               a64-writer-image-bytes a64-writer-elf-file-chars
                               boymoo-compiler::elf-image-executable))))

; The image interval in a loaded compiler Mach-O file holds the input
; image with read and execute permissions at every admitted text base.
(defthmd a64-macho-writer-entry-image
  (let* ((size (car image))
         (text-size (boymoo-compiler::macho-segment-size (+ #x1000 size)))
         (sig-size (boymoo-compiler::macho-signature-size (ash text-size -12)))
         (link-size (boymoo-compiler::macho-segment-size sig-size))
         (file (boymoo-compiler::macho-image-executable image entry))
         (machine (mv-nth 1 (a64-macos-load file input base)))
         (memory (a64-memory machine))
         (image-address (+ base #x1000)))
    (implies (and (a64-writer-image-p image)
                  (a64-writer-entry-p entry size)
                  (< text-size #x100000000)
                  (natp base)
                  (<= *a64-macho-preferred-base* base)
                  (equal (bits-u 14 base) 0)
                  (<= (+ base text-size link-size)
                      (- *a64-darwin-stack-top* *a64-stack-size*)))
             (and (not (mv-nth 0 (a64-macos-load file input base)))
                  (equal (a64-pc machine) (+ image-address entry))
                  (equal (mem-read-bytes image-address size memory)
                         (a64-writer-image-bytes image))
                  (equal (mem-allowed-p image-address size request memory)
                         (mem-permits-p 5 (mem-low-bits 3 request))))))
  :hints (("Goal"
           :use (a64-writer-image-facts
                 (:instance a64-writer-entry-facts (size (car image)))
                 (:instance a64-writer-macho-rounding-lower-bound
                            (size (+ #x1000 (car image))))
                 (:instance a64-writer-macho-slot-range
                            (text-size (boymoo-compiler::macho-segment-size
                                        (+ #x1000 (car image)))))
                 (:instance a64-writer-signature-bounds
                            (slots (ash (boymoo-compiler::macho-segment-size
                                         (+ #x1000 (car image))) -12)))
                 (:instance a64-writer-macho-rounding-lower-bound
                            (size (boymoo-compiler::macho-signature-size
                                   (ash (boymoo-compiler::macho-segment-size
                                         (+ #x1000 (car image))) -12)))))
           :in-theory
           (e/d (a64-macho-writer-load a64-pc-after-macho-writer-load unsigned-byte-p)
                (a64-macos-load a64-darwin-initial-state a64-pc a64-memory
                 elf-span-bytes mem-map mem-write-bytes mem-read-bytes mem-allowed-p
                 mem-ordered-p mem-low-bits mem-permits-p a64-writer-image-bytes
                 boymoo-compiler::macho-image-executable
                 boymoo-compiler::macho-signature-size
                 boymoo-compiler::macho-segment-size ash)))))
