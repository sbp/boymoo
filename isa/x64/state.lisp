(in-package "BOYMOO-ISA")

(include-book "../bits/bits")

; The sixteen general registers and RIP hold 64-bit words. See the Intel
; 64 and IA-32 Architectures Software Developer's Manual, Volume 1,
; Section 3.4, "Basic Program Execution Registers."

; This function reduces an integer to its low 64 bits.
(defun x64-word (x)
  (bits-u 64 x))

; This function keeps the flags at their architectural positions and
; gives reserved bits their fixed values. See Volume 1, Section 3.4.3,
; "EFLAGS Register."
(defun x64-fix-rflags (x)
  (bits-or 22 2 (bits-and 22 #x3f7fd5 x)))

; This constructor sets RIP, memory and the process environment.
(defun x64-make-state (rip mem env)
  (list '(0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
        (x64-word rip)
        #x202
        mem
        env
        nil
        0))

; This predicate recognizes the register numbers in an instruction.
(defun x64-reg-number-p (n)
  (and (natp n) (< n 16)))

; This function reads a general register, giving zero for an invalid number.
(defun x64-reg (n s)
  (if (x64-reg-number-p n)
      (nfix (nth n (car s)))
    0))

; This function writes all 64 bits of a general register.
(defun x64-set-reg (n x s)
  (if (x64-reg-number-p n)
      (cons (update-nth n (x64-word x) (car s)) (cdr s))
    s))

; This function reads the instruction pointer.
(defun x64-rip (s)
  (nfix (nth 1 s)))

; This function writes the instruction pointer.
(defun x64-set-rip (x s)
  (update-nth 1 (x64-word x) s))

; This function reads the architectural flags word.
(defun x64-rflags (s)
  (nfix (nth 2 s)))

; This function writes the architectural flags word.
(defun x64-set-rflags (x s)
  (update-nth 2 (x64-fix-rflags x) s))

; This function reads the selected bit of the architectural flags word.
(defun x64-flag (bit s)
  (if (and (natp bit) (< bit 22))
      (bits-bit bit (x64-rflags s))
    0))

; This function reads the process memory.
(defun x64-mem (s)
  (nth 3 s))

; This function replaces the process memory.
(defun x64-set-mem (mem s)
  (update-nth 3 mem s))

; This function reads the process environment.
(defun x64-env (s)
  (nth 4 s))

; This function replaces the process environment.
(defun x64-set-env (env s)
  (update-nth 4 env s))

; This function reads the terminal reason, which is nil while running.
(defun x64-stop (s)
  (nth 5 s))

; This function writes the terminal reason.
(defun x64-set-stop (reason s)
  (update-nth 5 reason s))

; This function reads the remaining choices for undefined results.
(defun x64-choices (s)
  (nth 6 s))

; This function supplies a list of choices ending in a repeated default.
; A natural number by itself is the stream that repeats that number.
(defun x64-set-choices (choices s)
  (update-nth 6 choices s))

; This function gives the next choice and consumes its list cell, if any.
; The low 64 bits supply a register value. The remaining bits supply the
; flags at their architectural positions, with bit 64 corresponding to CF.
(defun x64-take-choice (s)
  (let ((choices (x64-choices s)))
    (if (consp choices)
        (mv (nfix (car choices)) (x64-set-choices (cdr choices) s))
      (mv (nfix choices) s))))

(local
 (defthm x64-car-of-update-later-slot
   (implies (posp n)
            (equal (car (update-nth n x s)) (car s)))
   :hints (("Goal" :expand ((update-nth n x s))))))

; A read from a written register gives its unsigned 64-bit value.
(defthm x64-reg-of-set-reg
  (equal (x64-reg n (x64-set-reg k x s))
         (if (and (x64-reg-number-p n) (equal n k))
             (x64-word x)
           (x64-reg n s))))

; Writing a register leaves every other state component unchanged.
(defthm x64-fields-of-set-reg
  (and (equal (x64-rip (x64-set-reg n x s)) (x64-rip s))
       (equal (x64-rflags (x64-set-reg n x s)) (x64-rflags s))
       (equal (x64-mem (x64-set-reg n x s)) (x64-mem s))
       (equal (x64-env (x64-set-reg n x s)) (x64-env s))
       (equal (x64-stop (x64-set-reg n x s)) (x64-stop s))
       (equal (x64-choices (x64-set-reg n x s)) (x64-choices s))))

; The instruction pointer is the sole field written by its setter.
(defthm x64-fields-of-set-rip
  (and (equal (x64-rip (x64-set-rip x s)) (x64-word x))
       (equal (x64-reg n (x64-set-rip x s)) (x64-reg n s))
       (equal (x64-rflags (x64-set-rip x s)) (x64-rflags s))
       (equal (x64-mem (x64-set-rip x s)) (x64-mem s))
       (equal (x64-env (x64-set-rip x s)) (x64-env s))
       (equal (x64-stop (x64-set-rip x s)) (x64-stop s))
       (equal (x64-choices (x64-set-rip x s)) (x64-choices s))))

; The flags word is the sole field written by its setter.
(defthm x64-fields-of-set-rflags
  (and (equal (x64-rflags (x64-set-rflags x s)) (x64-fix-rflags x))
       (equal (x64-reg n (x64-set-rflags x s)) (x64-reg n s))
       (equal (x64-rip (x64-set-rflags x s)) (x64-rip s))
       (equal (x64-mem (x64-set-rflags x s)) (x64-mem s))
       (equal (x64-env (x64-set-rflags x s)) (x64-env s))
       (equal (x64-stop (x64-set-rflags x s)) (x64-stop s))
       (equal (x64-choices (x64-set-rflags x s)) (x64-choices s))))

; A flag bit is read from the normalized word most recently written.
(defthm x64-flag-of-set-rflags
  (equal (x64-flag bit (x64-set-rflags x s))
         (if (and (natp bit) (< bit 22))
             (bits-bit bit (x64-fix-rflags x))
           0)))

; Memory is the sole field written by its setter.
(defthm x64-fields-of-set-mem
  (and (equal (x64-mem (x64-set-mem x s)) x)
       (equal (x64-reg n (x64-set-mem x s)) (x64-reg n s))
       (equal (x64-rip (x64-set-mem x s)) (x64-rip s))
       (equal (x64-rflags (x64-set-mem x s)) (x64-rflags s))
       (equal (x64-env (x64-set-mem x s)) (x64-env s))
       (equal (x64-stop (x64-set-mem x s)) (x64-stop s))
       (equal (x64-choices (x64-set-mem x s)) (x64-choices s))))

; The process environment is the sole field written by its setter.
(defthm x64-fields-of-set-env
  (and (equal (x64-env (x64-set-env x s)) x)
       (equal (x64-reg n (x64-set-env x s)) (x64-reg n s))
       (equal (x64-rip (x64-set-env x s)) (x64-rip s))
       (equal (x64-rflags (x64-set-env x s)) (x64-rflags s))
       (equal (x64-mem (x64-set-env x s)) (x64-mem s))
       (equal (x64-stop (x64-set-env x s)) (x64-stop s))
       (equal (x64-choices (x64-set-env x s)) (x64-choices s))))

; The stop reason is the sole field written by its setter.
(defthm x64-fields-of-set-stop
  (and (equal (x64-stop (x64-set-stop x s)) x)
       (equal (x64-reg n (x64-set-stop x s)) (x64-reg n s))
       (equal (x64-rip (x64-set-stop x s)) (x64-rip s))
       (equal (x64-rflags (x64-set-stop x s)) (x64-rflags s))
       (equal (x64-mem (x64-set-stop x s)) (x64-mem s))
       (equal (x64-env (x64-set-stop x s)) (x64-env s))
       (equal (x64-choices (x64-set-stop x s)) (x64-choices s))))

; The stream of choices is the sole field written by its setter.
(defthm x64-fields-of-set-choices
  (and (equal (x64-choices (x64-set-choices x s)) x)
       (equal (x64-reg n (x64-set-choices x s)) (x64-reg n s))
       (equal (x64-rip (x64-set-choices x s)) (x64-rip s))
       (equal (x64-rflags (x64-set-choices x s)) (x64-rflags s))
       (equal (x64-mem (x64-set-choices x s)) (x64-mem s))
       (equal (x64-env (x64-set-choices x s)) (x64-env s))
       (equal (x64-stop (x64-set-choices x s)) (x64-stop s))))

; This theorem describes the non-register fields of a fresh state.
(defthm x64-fields-of-make-state
  (and (equal (x64-rip (x64-make-state rip mem env)) (x64-word rip))
       (equal (x64-rflags (x64-make-state rip mem env)) #x202)
       (equal (x64-mem (x64-make-state rip mem env)) mem)
       (equal (x64-env (x64-make-state rip mem env)) env)
       (equal (x64-stop (x64-make-state rip mem env)) nil)
       (equal (x64-choices (x64-make-state rip mem env)) 0)))
