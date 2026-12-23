(in-package "BOYMOO-ISA")

(include-book "../behaviour")

(set-verify-guards-eagerness 0)

; Make a static ELF64 file with one load segment and a zero-filled tail.
; The layout places the entry after the two headers, at file offset 120.
(defun x64-test-elf (code)
  (let ((size (+ 120 (len code))))
    (append
     '(127 69 76 70 2 1 1 0 0 0 0 0 0 0 0 0
       2 0 62 0 1 0 0 0
       120 0 1 0 0 0 0 0
       64 0 0 0 0 0 0 0
       0 0 0 0 0 0 0 0
       0 0 0 0
       64 0 56 0 1 0 0 0 0 0 0 0
       1 0 0 0 7 0 0 0
       0 0 0 0 0 0 0 0
       0 0 1 0 0 0 0 0
       0 0 1 0 0 0 0 0)
     (bits-le-bytes 8 size)
     (bits-le-bytes 8 (+ size 4096))
     '(0 16 0 0 0 0 0 0)
     code)))

; Check the memory and register state before the first user instruction
; and check the outcomes of exhausting the fuel and exiting.
(defun x64-test-loader ()
  (let* ((code '(184 60 0 0 0 191 42 1 0 0 15 5))
         (file (x64-test-elf code))
         (input '(255 0 233)))
    (mv-let (reason s)
      (x64-load file input)
      (let* ((mem (x64-mem s))
             (sp (x64-reg 4 s))
             (argv0 (mem-read (+ sp 8) 8 mem)))
        (and (not reason)
             (equal (x64-rip s) #x10078)
             (equal (x64-rflags s) #x202)
             (equal (x64-reg 2 s) 0)
             (equal (bits-u 4 sp) 0)
             (equal (mem-read sp 8 mem) 1)
             (mem-allowed-p sp 8 3 mem)
             (not (mem-allowed-p sp 8 4 mem))
             (equal (mem-read-bytes argv0 8 mem) '(112 114 111 103 114 97 109 0))
             (equal (mem-read (+ sp 32) 8 mem) 3)
             (equal (mem-read (+ sp 40) 8 mem) #x10040)
             (mem-allowed-p #x10078 12 7 mem)
             (equal (mem-read-bytes #x10078 12 mem) code)
             (mem-allowed-p #x11000 1 7 mem)
             (equal (mem-read-byte #x11000 mem) 0)
             (equal (linux-env-stdin (x64-env s)) input)
             (equal (x64-behaviour file input 2) '(:fuel nil nil nil))
             (equal (x64-behaviour file input 3) '(:exit 42 nil nil)))))))

; Give the refusal from a startup request using a supplied mapping cursor.
(defun x64-test-custom-stack-reason (file base top sp mmap-base)
  (mv-let (reason s)
    (x64-load-with-stack file nil base top sp '(1) mmap-base)
    (declare (ignore s))
    reason))

; An explicit stack uses the supplied bytes and a valid mapping cursor.
(defun x64-test-custom-stack ()
  (let* ((file (x64-test-elf '(184 60 0 0 0 191 0 0 0 0 15 5)))
         (base #x2000000)
         (top (+ base 4096))
         (sp (- top 16))
         (mmap-base #x100000000))
    (mv-let (reason s)
      (x64-load-with-stack file nil base top sp '(1) mmap-base)
      (and (not reason)
           (equal (x64-reg 4 s) sp)
           (equal (mem-read sp 8 (x64-mem s)) 1)
           (equal (linux-env-mmap-cursor (x64-env s)) mmap-base)
           (equal (x64-test-custom-stack-reason file base top sp (+ mmap-base 1))
                  :bad-startup-mmap-base)
           (equal (x64-test-custom-stack-reason file base top sp #xf000)
                  :bad-startup-mmap-base)))))

; Put the call number and six argument slots in their documented registers
; and run the transition at the address of a two-byte SYSCALL.
(defun x64-test-call (number args s)
  (let* ((s (x64-set-reg 0 number s))
         (s (x64-set-reg 7 (nth 0 args) s))
         (s (x64-set-reg 6 (nth 1 args) s))
         (s (x64-set-reg 2 (nth 2 args) s))
         (s (x64-set-reg 10 (nth 3 args) s))
         (s (x64-set-reg 8 (nth 4 args) s))
         (s (x64-set-reg 9 (nth 5 args) s)))
    (x64-syscall (+ (x64-rip s) 2) s)))

; Check register-width conversion, the continuation address, the flags
; save, the output descriptors, signed errors and both exit calls.
(defun x64-test-linux-streams ()
  (let* ((address #x20000)
         (mem (mem-map address 4096 3 (mem-empty)))
         (s (x64-make-state #x10078 mem (linux-env-init '(255 0 233))))
         (s (x64-set-rflags #x10ad7 s))
         (s (x64-set-reg 4 #x80000 s))
         (s (x64-set-reg 12 #x1020304050607080 s))
         (read (x64-test-call #x100000000 (list #x100000000 address 2) s))
         (out (x64-test-call 1 (list 1 address 2) read))
         (err (x64-test-call 1 (list #x100000002 address 2) out))
         (bad (x64-test-call 1 (list 0 address 2) err))
         (unknown (x64-test-call 39 nil err))
         (exit (x64-test-call 60 (list #x10000012a) err))
         (exit-group (x64-test-call 231 (list #x10000012a) err)))
    (and (not (x64-stop read))
         (equal (x64-reg 0 read) 2)
         (equal (x64-reg 1 read) #x1007a)
         (equal (x64-reg 11 read) #xad7)
         (equal (x64-rflags read) #xad7)
         (equal (x64-reg 4 read) #x80000)
         (equal (x64-reg 12 read) #x1020304050607080)
         (equal (mem-read-bytes address 2 (x64-mem read)) '(255 0))
         (equal (linux-env-stdin (x64-env read)) '(233))
         (not (x64-stop err))
         (equal (x64-reg 0 err) 2)
         (equal (x64-observe err) '(:fuel nil (255 0) (255 0)))
         (not (x64-stop bad))
         (equal (x64-reg 0 bad) #xfffffffffffffff7)
         (equal (x64-stop unknown) :unsupported-syscall)
         (equal (x64-observe exit) '(:exit 42 (255 0) (255 0)))
         (equal (x64-observe exit-group) (x64-observe exit)))))

; Check page rounding, MADV_DONTNEED, MAP_FIXED replacement and unmapping.
(defun x64-test-linux-mappings ()
  (let* ((s (x64-make-state #x10078 (mem-empty) (linux-env-init nil)))
         (mapped (x64-test-call 9 '(0 4097 3 #x4022 -1 0) s))
         (address (x64-reg 0 mapped))
         (last (+ address 8191))
         (dirty (x64-set-mem (mem-write-byte last 255 (x64-mem mapped)) mapped))
         (advised (x64-test-call 28 (list address 4097 #x100000004) dirty))
         (fixed (x64-test-call 9 (list address 4097 3 #x4032 -1 0) dirty))
         (removed (x64-test-call 11 (list address 4097) fixed)))
    (and (not (x64-stop mapped))
         (equal address #x100000000)
         (mem-allowed-p address 8192 3 (x64-mem mapped))
         (not (mem-allowed-p (+ last 1) 1 1 (x64-mem mapped)))
         (equal (mem-read-byte last (x64-mem dirty)) 255)
         (not (x64-stop advised))
         (equal (x64-reg 0 advised) 0)
         (mem-allowed-p address 8192 3 (x64-mem advised))
         (equal (mem-read-byte last (x64-mem advised)) 0)
         (not (x64-stop fixed))
         (equal (x64-reg 0 fixed) address)
         (mem-allowed-p address 8192 3 (x64-mem fixed))
         (equal (mem-read-byte last (x64-mem fixed)) 0)
         (not (x64-stop removed))
         (equal (x64-reg 0 removed) 0)
         (not (mem-overlap-p address 8192 (x64-mem removed))))))

; The executable in the writer layout starts and exits as specified.
(defthm x64-test-loader-example
  (x64-test-loader)
  :rule-classes nil)

; Explicit startup accepts the aligned cursor and refuses invalid cursors.
(defthm x64-test-custom-stack-example
  (x64-test-custom-stack)
  :rule-classes nil)

; The standard file descriptors and exit status produce the expected trace.
(defthm x64-test-linux-streams-example
  (x64-test-linux-streams)
  :rule-classes nil)

; The mapping calls preserve or replace the address range as specified.
(defthm x64-test-linux-mappings-example
  (x64-test-linux-mappings)
  :rule-classes nil)
