(in-package "BOYMOO-ISA")

(include-book "system")

(set-verify-guards-eagerness 0)

; Mach-O fields follow the mach_header_64, segment_command_64 and
; entry_point_command structures in the Mach-O loader header. The model
; starts at LC_MAIN under the premise that the kernel admits the image
; and dyld transfers control with its image segments installed.

; Both writers and the standalone seed use this preferred text address.
(defconst *a64-macho-preferred-base* #x100000000)

; Leave space above the stack within the Darwin user address range.
(defconst *a64-darwin-stack-top* #x7ffffd000000)

; Check a file span for zero bytes.
(defun a64-macho-zeroes-p (file offset count)
  (equal (elf-read-le file offset count) 0))

; Check the file span at OFFSET for NAME.
(defun a64-macho-name-p (file offset name)
  (equal (subseq file offset (+ offset (length name))) name))

; Segment names occupy a sixteen-byte field padded with zeroes.
(defun a64-macho-segment-name-p (file offset name)
  (let ((size (length name)))
    (and (a64-macho-name-p file offset name)
         (a64-macho-zeroes-p file (+ offset size) (- 16 size)))))

; Check that none of the section headers requests a relocation.
(defun a64-macho-no-section-relocations-p (file offset count)
  (declare (xargs :measure (nfix count)))
  (or (zp count)
      (and (equal (elf-read-le file (+ offset 60) 4) 0)
           (a64-macho-no-section-relocations-p file (+ offset 80)
                                               (1- count)))))

; Recognize a segment command in the supported layouts.
(defun a64-macho-segment-kind (file offset size)
  (and (<= 72 size)
    (let ((name (+ offset 8))
          (sections (elf-read-le file (+ offset 64) 4)))
      (and (equal size (+ 72 (* 80 sections)))
           (equal (elf-read-le file (+ offset 56) 4)
                  (elf-read-le file (+ offset 60) 4))
           (equal (elf-read-le file (+ offset 68) 4) 0)
           (a64-macho-no-section-relocations-p file (+ offset 72) sections)
           (cond ((a64-macho-segment-name-p file name "__PAGEZERO") :pagezero)
                 ((a64-macho-segment-name-p file name "__TEXT") :text)
                 ((a64-macho-segment-name-p file name "__DATA") :data)
                 ((a64-macho-segment-name-p file name "__LINKEDIT") :linkedit)
                 (t nil))))))

; Recognize the load commands used by relocation-free executable images.
(defun a64-macho-command-kind (file offset command size)
  (case command
    (#x19 (a64-macho-segment-kind file offset size))
    (#xe (and (equal size 32) :dyld))
    (#x80000022 (and (equal size 48) :dyld-info))
    (#x80000028 (and (equal size 24) :main))
    (#x1d (and (equal size 16) :signature))
    (#x80000034 (and (equal size 16) :fixups))
    (#x80000033 (and (equal size 16) :exports))
    (#x2 (and (equal size 24) :symtab))
    (#xb (and (equal size 80) :dysymtab))
    (#x32 (and (<= 24 size)
               (equal size (+ 24 (* 8 (elf-read-le file (+ offset 20) 4))))
               (equal (elf-read-le file (+ offset 8) 4) 1)
               :build-version))
    (#x2a (and (equal size 16) :source-version))
    (#x26 (and (equal size 16) :function-starts))
    (#x29 (and (equal size 16) :data-in-code))
    (otherwise nil)))

; Index each recognized command by kind and verify the command-table bounds.
(defun a64-macho-command-table (file offset end count commands)
  (declare (xargs :measure (nfix count)))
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
                        file next end (1- count) (acons kind offset commands)))))))))

; The file offset of a command of KIND, or NIL when absent.
(defun a64-macho-command-offset (kind commands)
  (cdr (assoc-equal kind commands)))

; A segment's virtual address, space, file offset, file size and permission.
(defun a64-macho-read-segment (file offset)
  (and offset
       (list (elf-read-le file (+ offset 24) 8)
             (elf-read-le file (+ offset 32) 8)
             (elf-read-le file (+ offset 40) 8)
             (elf-read-le file (+ offset 48) 8)
             (elf-read-le file (+ offset 60) 4))))

; The preferred address of the first byte following a segment.
(defun a64-macho-segment-end (segment)
  (+ (first segment) (second segment)))

; Check the adjacent, page-aligned segment ranges used by these images.
(defun a64-macho-segments-p (text data linkedit file-size)
  (let ((text-size (fourth text))
        (data-size (if data (second data) 0))
        (link-size (fourth linkedit)))
    (and text linkedit
         (equal (first text) *a64-macho-preferred-base*)
         (equal (second text) text-size)
         (equal (third text) 0)
         (equal (fifth text) 5)
         (posp text-size)
         (equal (bits-u 14 text-size) 0)
         (or (not data)
             (and (equal (first data) (a64-macho-segment-end text))
                  (posp data-size)
                  (equal (bits-u 14 data-size) 0)
                  (equal (third data) 0)
                  (equal (fourth data) 0)
                  (equal (fifth data) 3)))
         (equal (first linkedit) (+ (a64-macho-segment-end text) data-size))
         (equal (third linkedit) text-size)
         (posp link-size)
         (equal (second linkedit) (a64-darwin-round-pages link-size))
         (equal (fifth linkedit) 1)
         (equal (+ text-size link-size) file-size))))

; Check whether a metadata payload lies within the file part of LINKEDIT.
(defun a64-macho-linkedit-range-p (offset size linkedit)
  (and (<= (third linkedit) offset)
       (<= (+ offset size) (+ (third linkedit) (fourth linkedit)))))

; Check the chained fixups header and its segment offsets as defined by
; the Mach-O chained-fixups header. Zero offsets specify no fixup chains.
(defun a64-macho-empty-chains-p (file command-offset segment-count linkedit)
  (let ((offset (elf-read-le file (+ command-offset 8) 4))
        (size (elf-read-le file (+ command-offset 12) 4)))
    (and (<= 28 size)
         (a64-macho-linkedit-range-p offset size linkedit)
         (let* ((starts (elf-read-le file (+ offset 4) 4))
                (table (+ offset starts))
                (table-size (* 4 segment-count)))
           (and (equal (elf-read-le file offset 4) 0)
                (<= 28 starts)
                (<= (+ starts 4 table-size) size)
                (<= (elf-read-le file (+ offset 8) 4) size)
                (<= (elf-read-le file (+ offset 12) 4) size)
                (equal (elf-read-le file (+ offset 16) 4) 0)
                (member-equal (elf-read-le file (+ offset 20) 4) '(1 2 3))
                (equal (elf-read-le file (+ offset 24) 4) 0)
                (equal (elf-read-le file table 4) segment-count)
                (a64-macho-zeroes-p file (+ table 4) table-size))))))

; Check that the named dynamic loader is dyld.
(defun a64-macho-dyld-p (file offset)
  (and offset
       (equal (elf-read-le file (+ offset 8) 4) 12)
       (equal (char-code (char file (+ offset 12))) 47)
       (a64-macho-name-p file (+ offset 13) "usr/lib/dyld")
       (a64-macho-zeroes-p file (+ offset 25) 7)))

; Allow the two metadata layouts without bindings or address fixups.
(defun a64-macho-relocation-free-p (file commands segment-count linkedit)
  (let ((info (a64-macho-command-offset :dyld-info commands))
        (fixups (a64-macho-command-offset :fixups commands))
        (symbols (a64-macho-command-offset :dysymtab commands)))
    (and (or (not symbols) (equal (elf-read-le file (+ symbols 28) 4) 0))
         (cond ((and info (not fixups))
                (a64-macho-zeroes-p file (+ info 8) 40))
               ((and fixups (not info))
                (a64-macho-empty-chains-p file fixups segment-count linkedit))
               (t nil)))))

; The embedded signature command locates a nonempty range in LINKEDIT.
; Its contents are opaque to this model.
(defun a64-macho-signature-range-p (file offset linkedit)
  (and offset
       (let ((start (elf-read-le file (+ offset 8) 4))
             (size (elf-read-le file (+ offset 12) 4)))
         (and (posp size) (a64-macho-linkedit-range-p start size linkedit)))))

; The image layout consists of the entry offset and the three loadable
; segments. An absent data segment is represented by NIL.
(defun a64-macho-layout-from-commands (file commands end)
  (let* ((pagezero (a64-macho-read-segment
                    file (a64-macho-command-offset :pagezero commands)))
         (text (a64-macho-read-segment
                file (a64-macho-command-offset :text commands)))
         (data (a64-macho-read-segment
                file (a64-macho-command-offset :data commands)))
         (linkedit (a64-macho-read-segment
                    file (a64-macho-command-offset :linkedit commands)))
         (main (a64-macho-command-offset :main commands)))
    (and (equal pagezero (list 0 *a64-macho-preferred-base* 0 0 0))
         (a64-macho-segments-p text data linkedit (length file))
         (a64-macho-dyld-p file (a64-macho-command-offset :dyld commands))
         (a64-macho-relocation-free-p file commands (if data 4 3) linkedit)
         (a64-macho-signature-range-p
          file (a64-macho-command-offset :signature commands) linkedit)
         main
         (let ((entry (elf-read-le file (+ main 8) 8)))
           (and (equal (elf-read-le file (+ main 16) 8) 0)
                (equal (bits-u 2 entry) 0)
                (<= end entry)
                (<= (+ entry 4) (fourth text))
                (list entry text data linkedit))))))

; Read the little-endian arm64 Mach-O header and its load commands.
(defun a64-macho-parse-string (file)
  (and (stringp file)
       (<= 32 (length file))
       (equal (elf-read-le file 0 4) #xfeedfacf)
       (equal (elf-read-le file 4 4) #x0100000c)
       (equal (elf-read-le file 8 4) 0)
       (equal (elf-read-le file 12 4) 2)
       (equal (elf-read-le file 24 4) #x200085)
       (equal (elf-read-le file 28 4) 0)
       (let* ((count (elf-read-le file 16 4))
              (end (+ 32 (elf-read-le file 20 4))))
         (and (<= 7 count) (<= count 15)
              (<= end (length file))
              (let ((commands (a64-macho-command-table file 32 end count nil)))
                (and commands (a64-macho-layout-from-commands
                               file commands end)))))))

; Give the supported Mach-O layout for a byte list or string, or NIL.
(defun a64-macho-parse (file)
  (a64-macho-parse-string (elf-file-string file)))

; Install a segment with its initial permissions and zero-filled suffix.
(defun a64-macho-install-segment (file segment slide memory)
  (if (not segment)
      memory
    (let* ((address (+ slide (first segment)))
           (start (third segment))
           (count (fourth segment))
           (memory (mem-map address (second segment) (fifth segment) memory)))
      (mem-write-bytes address (elf-span-bytes file (+ start count) count nil)
                       memory))))

; Install the guard and the relocated segments of a parsed Mach-O layout.
(defun a64-macho-image-memory (file layout slide)
  (let* ((memory (mem-map 0 *a64-macho-preferred-base* 0 (mem-empty)))
         (memory (a64-macho-install-segment file (second layout) slide memory))
         (memory (a64-macho-install-segment file (third layout) slide memory)))
    (a64-macho-install-segment file (fourth layout) slide memory)))

; Build the abstract dyld handoff to LC_MAIN. X0 through X3 carry argc,
; argv, envp and the Apple vector. The modeled program exits by SVC.
(defun a64-darwin-initial-state (entry memory input mmap-base)
  (let* ((top *a64-darwin-stack-top*)
         (bottom (- top *a64-stack-size*))
         (sp (- top 112))
         (program (- top 16))
         (path (- top 48))
         (memory (mem-map bottom *a64-stack-size* 3 memory))
         (memory (a64-stack-write-string program "program" memory))
         (memory (a64-stack-write-string path "executable_path=program" memory))
         (memory (a64-stack-write-words sp (list 1 program 0 0 path 0) memory)))
    (a64-state (list 1 (+ sp 8) (+ sp 24) (+ sp 32)) sp entry 0 memory
               (a64-darwin-environment input mmap-base))))

; Load the image at BASE, the actual address of its text segment, and
; return a stop reason and a state. Relocation adds the same slide to
; each loadable segment with the low guard region left in place.
(defun a64-macos-load (file input base)
  (let* ((file (elf-file-string file))
         (layout (a64-macho-parse-string file)))
    (if (not layout)
        (mv :unsupported-macho nil)
      (let* ((slide (- base *a64-macho-preferred-base*))
             (end (+ slide (a64-macho-segment-end (fourth layout))))
             (stack-bottom (- *a64-darwin-stack-top* *a64-stack-size*)))
        (if (or (not (natp base)) (< slide 0)
                (not (equal (bits-u 14 base) 0))
                (< stack-bottom end))
            (mv :unsupported-macho-layout nil)
          (mv nil
              (a64-darwin-initial-state
               (+ base (first layout))
               (a64-macho-image-memory file layout slide)
               input (max #x1000000000 end))))))))

; A parsed layout at a valid base gives the dyld handoff state, with the
; image memory installed before dyld's startup vectors.
(defthmd a64-macos-load-after-parse
  (let* ((layout (a64-macho-parse file))
         (slide (- base *a64-macho-preferred-base*))
         (end (+ slide (a64-macho-segment-end (fourth layout)))))
    (implies (and layout (natp base) (<= 0 slide) (equal (bits-u 14 base) 0)
                  (<= end (- *a64-darwin-stack-top* *a64-stack-size*)))
             (equal (a64-macos-load file input base)
                    (mv nil
                        (a64-darwin-initial-state
                         (+ base (first layout))
                         (a64-macho-image-memory (elf-file-string file) layout slide)
                         input (max #x1000000000 end))))))
  :hints (("Goal" :in-theory (disable a64-macho-parse-string
                                     a64-macho-segment-end a64-macho-image-memory
                                     a64-darwin-initial-state elf-file-string bits-u))))

; The dyld handoff sets PC from the relocated LC_MAIN entry.
(defthm a64-pc-after-macos-load
  (implies (not (mv-nth 0 (a64-macos-load file input base)))
           (equal (a64-pc (mv-nth 1 (a64-macos-load file input base)))
                  (bits-u 64 (+ base (first (a64-macho-parse file))))))
  :hints (("Goal" :in-theory (disable a64-macho-parse-string
                                     a64-macho-image-memory
                                     a64-macho-segment-end
                                     mem-map a64-stack-write-words
                                     a64-stack-write-string
                                     elf-file-string bits-u))))

; At LC_MAIN the first four registers hold argc and the three startup
; vectors. The stack pointer is aligned and keeps the words below them.
(defthmd a64-darwin-entry-registers
  (let* ((machine (a64-darwin-initial-state entry memory input mmap-base))
         (sp (- *a64-darwin-stack-top* 112)))
    (and (equal (a64-sp machine) sp)
         (equal (a64-read-reg 0 64 nil machine) 1)
         (equal (a64-read-reg 1 64 nil machine) (+ sp 8))
         (equal (a64-read-reg 2 64 nil machine) (+ sp 24))
         (equal (a64-read-reg 3 64 nil machine) (+ sp 32))))
  :hints (("Goal" :in-theory (disable mem-map a64-stack-write-words
                                     a64-stack-write-string))))
