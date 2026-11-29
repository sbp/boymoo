(in-package "BOYMOO-COMPILER")

(include-book "a64")

(set-verify-guards-eagerness 0)

; The mapping uses PROT_READ, PROT_WRITE, MAP_PRIVATE, MAP_ANONYMOUS and
; MAP_NORESERVE. The runtime maps a large span of address space for each
; heap space and touches only the pages it uses, as it does on macOS.
; Without MAP_NORESERVE, Linux in its default overcommit mode refuses a
; mapping larger than its memory and swap together, even if most of it is
; never touched.
(defun linux-system-code ()
  '((:label "sys:map")
    (:mov 1 0)
    (:movz 0 0 0)
    (:movz 2 3 0)
    (:movz 3 #x4022 0)
    (:movn 4 0 0)
    (:movz 5 0 0)
    (:movz 8 222 0)
    (:svc 0)
    (:cmp 0 0)
    (:csel 0 0 31 :ge)
    (:ret)
    (:label "sys:release")
    (:movz 2 4 0)
    (:movz 8 233 0)
    (:svc 0)
    (:ret)
    (:label "sys:unmap")
    (:movz 8 215 0)
    (:svc 0)
    (:ret)
    (:label "sys:read")
    (:movz 8 63 0)
    (:svc 0)
    (:ret)
    (:label "sys:write")
    (:movz 8 64 0)
    (:svc 0)
    (:ret)
    (:label "sys:exit")
    (:movz 8 94 0)
    (:svc 0)
    (:label "sys:exit:halt")
    (:b "sys:exit:halt")
    (:label "os:main")
    (:bl "rt:start")
    (:movz 0 1 0)
    (:b "sys:exit")))

(defconst *elf-load-address* #x400000)
(defconst *elf-segment-alignment* #x10000)
(defconst *elf-code-offset* #x1000)

(defun elf-prepend-zeroes (left acc)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      acc
    (elf-prepend-zeroes (- left 1) (cons (code-char 0) acc))))

(defun elf-prepend-le (word left acc)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      acc
    (let ((high (ash word -8)))
      (cons (code-char (- word (ash high 8)))
            (elf-prepend-le high (- left 1) acc)))))

(defun elf-prepend-header (entry file-size acc)
  (let* ((header-size 64)
         (program-header-size 56)
         (acc (elf-prepend-zeroes
               (- *elf-code-offset* (+ header-size program-header-size)) acc))
         (acc (elf-prepend-le *elf-segment-alignment* 8 acc)) ; p_align
         (acc (elf-prepend-le file-size 8 acc))              ; p_memsz
         (acc (elf-prepend-le file-size 8 acc))              ; p_filesz
         (acc (elf-prepend-le *elf-load-address* 8 acc))      ; p_paddr
         (acc (elf-prepend-le *elf-load-address* 8 acc))      ; p_vaddr
         (acc (elf-prepend-le 0 8 acc))                      ; p_offset
         (acc (elf-prepend-le 5 4 acc))                      ; p_flags (PF_R + PF_X)
         (acc (elf-prepend-le 1 4 acc))                      ; p_type (PT_LOAD)
         (acc (elf-prepend-zeroes 6 acc))                    ; e_shentsize, e_shnum, e_shstrndx
         (acc (elf-prepend-le 1 2 acc))                      ; e_phnum
         (acc (elf-prepend-le program-header-size 2 acc))    ; e_phentsize
         (acc (elf-prepend-le header-size 2 acc))            ; e_ehsize
         (acc (elf-prepend-le 0 4 acc))                      ; e_flags
         (acc (elf-prepend-le 0 8 acc))                      ; e_shoff
         (acc (elf-prepend-le header-size 8 acc))            ; e_phoff
         (acc (elf-prepend-le entry 8 acc))                  ; e_entry
         (acc (elf-prepend-le 1 4 acc))                      ; e_version
         (acc (elf-prepend-le 183 2 acc))                    ; e_machine (EM_AARCH64)
         (acc (elf-prepend-le 2 2 acc)))                     ; e_type (ET_EXEC)
    (elf-prepend-le #x00010102464c457f 16 acc)))              ; e_ident

(defun elf-image-executable (image entry)
  (let ((code-size (car image)))
    (if (and (natp entry) (<= (+ entry 4) code-size)
             (equal entry (ash (ash entry -2) 2)))
        (let ((header (elf-prepend-header (+ *elf-load-address* *elf-code-offset* entry)
                                         (+ *elf-code-offset* code-size) nil)))
          (image-string (cons (coerce header 'string) (cdr image))))
      "")))

(defun elf-executable (code entry)
  (elf-image-executable (cons (length code) (list code)) entry))

; The system routines for x86-64 Linux, in the items of x64.lisp. The
; runtime passes arguments in rax, rdi and rsi and takes the result in rax;
; Linux takes the number of a system call in rax and its arguments in rdi,
; rsi, rdx, r10, r8 and r9, and the instruction syscall changes rcx and
; r11. Each routine that returns changes only rax, rcx, rdx, rsi, rdi, r8,
; r9, r10, r11 and the flags, and keeps every other register; an error of a
; system call is a result from -4095 to -1. The mapping is that of
; LINUX-SYSTEM-CODE.
(defun x64-linux-system-code ()
  '(; In: rax, a number of bytes. Out: rax, the address of that many zero
    ; bytes, readable and writable, or 0. mmap(0, rax, PROT_READ +
    ; PROT_WRITE, MAP_PRIVATE + MAP_ANONYMOUS + MAP_NORESERVE, -1, 0).
    ; An address that mmap gives is below 2^47, so a negative result is an
    ; error.
    (:label "sys:map")
    (:mov 6 0)
    (:mov 7 (:i 0))
    (:mov 2 (:i 3))
    (:mov 10 (:i #x4022))
    (:mov 8 (:i -1))
    (:mov 9 (:i 0))
    (:mov 0 (:i 9))
    (:syscall)
    (:mov 1 (:i 0))
    (:test 0 0)
    (:cmov :s 0 1)
    (:ret)
    ; In: rax, a page-aligned address, and rdi, a number of bytes. Out:
    ; rax, 0 or a negative number. Maps fresh zero pages over the range,
    ; which frees the pages they replace: mmap(rax, rdi, PROT_READ +
    ; PROT_WRITE, MAP_PRIVATE + MAP_ANONYMOUS + MAP_FIXED + MAP_NORESERVE,
    ; -1, 0). The runtime relies on released pages reading as zero, which
    ; a new mapping guarantees even where madvise is taken only as a hint,
    ; as an emulator may take it. The result less the address asked for is
    ; 0 on success, and negative for an error, which is from -4095 to -1.
    (:label "sys:release")
    (:mov 6 7)
    (:mov 7 0)
    (:mov 2 (:i 3))
    (:mov 10 (:i #x4032))
    (:mov 8 (:i -1))
    (:mov 9 (:i 0))
    (:mov 0 (:i 9))
    (:syscall)
    (:sub 0 7)
    (:ret)
    ; In: rax, an address, and rdi, a number of bytes. Out: as
    ; sys:release. munmap(rax, rdi).
    (:label "sys:unmap")
    (:mov 6 7)
    (:mov 7 0)
    (:mov 0 (:i 11))
    (:syscall)
    (:ret)
    ; In: rax, a file descriptor, rdi, an address, and rsi, a count. Out:
    ; rax, the number of bytes read, or a negative number. read(rax, rdi,
    ; rsi).
    (:label "sys:read")
    (:mov 2 6)
    (:mov 6 7)
    (:mov 7 0)
    (:mov 0 (:i 0))
    (:syscall)
    (:ret)
    ; In and out: as sys:read, for write(rax, rdi, rsi).
    (:label "sys:write")
    (:mov 2 6)
    (:mov 6 7)
    (:mov 7 0)
    (:mov 0 (:i 1))
    (:syscall)
    (:ret)
    ; In: rax, the status. Does not return. exit_group(rax).
    (:label "sys:exit")
    (:mov 7 0)
    (:mov 0 (:i 231))
    (:syscall)
    (:label "sys:exit:halt")
    (:jmp "sys:exit:halt")
    ; The kernel starts the process here, with rsp at the argument count.
    ; rt:start does not return; if it did, the process would end with
    ; status 1.
    (:label "os:main")
    (:call "rt:start")
    (:mov 0 (:i 1))
    (:jmp "sys:exit")))

; The ELF header of an executable for x86-64 Linux: that of
; ELF-PREPEND-HEADER, with e_machine, the two bytes at offset 18, made
; EM_X86_64 (62).
(defun x64-elf-with-machine (chars offset)
  (cond ((atom chars) nil)
        ((equal offset 18) (list* (code-char 62) (code-char 0) (cddr chars)))
        (t (cons (car chars) (x64-elf-with-machine (cdr chars) (+ offset 1))))))

; An ELF file for x86-64 Linux, laid out as ELF-IMAGE-EXECUTABLE lays out
; the file for aarch64: one PT_LOAD segment maps the whole file at
; 0x400000, the code starts at offset 0x1000, and the entry is at 0x401000
; plus its offset ENTRY in the code, which may be any offset within it. It
; gives an empty string if ENTRY is not within the code.
(defun x64-elf-image-executable (image entry)
  (let ((code-size (car image)))
    (if (and (natp entry) (< entry code-size))
        (let ((header (x64-elf-with-machine
                       (elf-prepend-header (+ *elf-load-address* *elf-code-offset* entry)
                                           (+ *elf-code-offset* code-size) nil)
                       0)))
          (image-string (cons (coerce header 'string) (cdr image))))
      "")))

(defun x64-elf-executable (code entry)
  (x64-elf-image-executable (cons (length code) (list code)) entry))
