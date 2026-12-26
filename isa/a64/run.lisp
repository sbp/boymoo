(in-package "BOYMOO-ISA")

(include-book "exec")
(include-book "system")

; The macOS process profile raises a stack alignment fault for a transfer
; that uses a misaligned SP as its base register.
(defund a64-macos-sp-alignment-stop-p (platform reason)
  (and (eq platform :macos)
       (eq (first reason) :not-modelled)
       (eq (second reason) :sp-alignment)))

; One EL0 step executes an instruction or handles its supervisor call.
; A returning SVC resumes at the instruction following the call.
(defund a64-step (platform machine)
  (mv-let (reason next) (a64-cpu-step machine)
    (cond
     ((and (consp reason) (eq (car reason) :svc))
      (mv-let (call-reason called) (a64-svc platform (second reason) next)
        (if call-reason
            (mv call-reason called)
          (mv nil (a64-set-pc (+ (a64-pc next) 4) called)))))
     ((a64-macos-sp-alignment-stop-p platform reason)
      (mv (cons :fault (cdr reason)) next))
     (t (mv reason next)))))

; A CPU result passes through when no platform handling applies.
(defthmd a64-step-when-cpu-result
  (let ((reason (mv-nth 0 (a64-cpu-step machine))))
    (implies (and (not (eq (car reason) :svc))
                  (not (a64-macos-sp-alignment-stop-p platform reason)))
             (equal (a64-step platform machine) (a64-cpu-step machine))))
  :hints (("Goal" :in-theory (e/d (a64-step) (a64-svc)))))

; The platform step preserves the CPU result state for ordinary instructions
; and CPU stops.
(defthmd a64-step-state-when-no-supervisor-call
  (implies (not (eq (car (a64-fetch machine)) :svc))
           (equal (mv-nth 1 (a64-step platform machine))
                  (mv-nth 1 (a64-cpu-step machine))))
  :hints (("Goal" :use a64-cpu-step-is-supervisor-call
                  :in-theory (e/d (a64-step) (a64-svc a64-cpu-step-is-supervisor-call)))))

; A misaligned SP base gives a macOS stack alignment fault.
(defthmd a64-step-of-macos-sp-alignment-fault
  (implies (equal (mv-nth 0 (a64-cpu-step machine))
                  (list :not-modelled :sp-alignment sp))
           (equal (a64-step :macos machine)
                  (mv (list :fault :sp-alignment sp)
                      (mv-nth 1 (a64-cpu-step machine)))))
  :hints (("Goal" :in-theory (e/d (a64-step a64-macos-sp-alignment-stop-p)
                                 (a64-svc)))))

; A decoded SVC uses the input state and advances PC just when it returns.
(defthmd a64-step-of-supervisor-call
  (implies (equal (a64-fetch machine) (list :svc immediate))
           (equal (a64-step platform machine)
                  (mv-let (reason next) (a64-svc platform immediate machine)
                    (if reason
                        (mv reason next)
                      (mv nil (a64-set-pc (+ (a64-pc machine) 4) next))))))
  :hints (("Goal" :use a64-cpu-step-of-stop
                  :in-theory (e/d (a64-step) (a64-svc a64-cpu-step-of-stop)))))

(local
 (defthm a64-linux-call-reason-is-not-limit
   (not (equal (mv-nth 0 (linux-call name args memory environment)) :limit))
   :hints (("Goal" :in-theory
            (union-theories (theory 'minimal-theory)
                            '(mv-nth linux-call linux-exit linux-read linux-write
                              linux-sysinfo linux-mmap linux-install-mapping linux-munmap linux-madvise))))))

(local
 (defthm a64-darwin-call-reason-is-not-limit
   (not (equal (mv-nth 0 (a64-darwin-call number args memory environment)) :limit))
   :hints (("Goal" :in-theory
            (union-theories (theory 'minimal-theory)
                            '(mv-nth a64-darwin-call a64-darwin-read a64-darwin-write
                              a64-darwin-mmap a64-darwin-munmap a64-darwin-memsize
                              a64-darwin-inaccessible-io))))))

; A syscall can return, exit or report a refusal. The execution budget is
; managed by the run function.
(local
 (defthm a64-svc-reason-is-not-limit
   (not (equal (mv-nth 0 (a64-svc platform immediate machine)) :limit))
   :hints (("Goal" :in-theory (disable linux-call a64-darwin-call
                                      a64-read-reg a64-syscall-arguments
                                      a64-darwin-return a64-linux-syscall-name)))))

; A single complete or stopped step cannot exhaust the run budget.
(defthm a64-step-reason-is-not-limit
  (not (equal (mv-nth 0 (a64-step platform machine)) :limit))
  :hints (("Goal" :in-theory (e/d (a64-step) (a64-svc)))))

; A step is determined by its reason and resulting state.
(defthm a64-step-results
  (equal (list (mv-nth 0 (a64-step platform machine))
               (mv-nth 1 (a64-step platform machine)))
         (a64-step platform machine))
  :hints (("Goal" :in-theory (e/d (a64-step) (a64-svc)))))

; A successful ordinary instruction step has exactly the CPU preconditions.
(defthm a64-ordinary-step-completion
  (let ((instruction (a64-fetch machine)))
    (implies (not (eq (car instruction) :svc))
             (iff (mv-nth 0 (a64-step platform machine))
                  (not (a64-instruction-ready-p instruction machine)))))
  :hints (("Goal" :use (a64-cpu-step-is-supervisor-call a64-cpu-step-completion)
                  :in-theory (e/d (a64-step a64-macos-sp-alignment-stop-p)
                                 (a64-svc a64-cpu-step-is-supervisor-call
                                  a64-cpu-step-completion)))))

; A ready CPU instruction cannot fault in the current step.
(defthm a64-step-when-ready
  (implies (a64-instruction-ready-p (a64-fetch machine) machine)
           (not (mv-nth 0 (a64-step platform machine))))
  :hints (("Goal"
           :cases ((equal (car (a64-fetch machine)) :svc)))
          (and stable-under-simplificationp
               '(:in-theory (enable a64-instruction-ready-p)))))

; A decoded supervisor call completes when its platform handler returns.
(defthmd a64-step-when-supervisor-call-returns
  (implies (and (equal (a64-fetch machine) (list :svc immediate))
                (not (mv-nth 0 (a64-svc platform immediate machine))))
           (not (mv-nth 0 (a64-step platform machine))))
  :hints (("Goal" :use a64-step-of-supervisor-call
                  :in-theory (disable a64-svc))))

; A step outside a supervisor call preserves unwritten registers, flags,
; bytes, permissions and the process environment.
(defthm a64-fields-after-ordinary-step
  (let ((instruction (a64-fetch machine))
        (next (mv-nth 1 (a64-step platform machine))))
    (implies (not (eq (car instruction) :svc))
             (and (implies (not (member-equal (a64-register-location reg use-sp)
                                             (a64-written-registers instruction)))
                           (equal (a64-read-reg reg width use-sp next)
                                  (a64-read-reg reg width use-sp machine)))
                  (implies (not (a64-writes-nzcv-p instruction))
                           (equal (a64-nzcv next) (a64-nzcv machine)))
                  (implies (not (a64-range-contains-byte-p address
                                                         (a64-store-range instruction machine)))
                           (equal (mem-read-byte address (a64-memory next))
                                  (mem-read-byte address (a64-memory machine))))
                  (equal (mem-allowed-p address bytes permission (a64-memory next))
                         (mem-allowed-p address bytes permission (a64-memory machine)))
                  (equal (a64-environment next) (a64-environment machine)))))
  :hints (("Goal" :in-theory (e/d (a64-step-state-when-no-supervisor-call)
                                 (a64-read-reg a64-nzcv a64-memory a64-environment
                                  mem-read-byte mem-allowed-p)))))

; A step outside a supervisor call preserves reads disjoint from its store.
(defthm a64-read-after-ordinary-step-when-disjoint
  (let ((instruction (a64-fetch machine)))
    (implies (and (not (eq (car instruction) :svc))
                  (a64-range-disjoint-p address count (a64-store-range instruction machine)))
             (equal (mem-read address count (a64-memory (mv-nth 1 (a64-step platform machine))))
                    (mem-read address count (a64-memory machine)))))
  :hints (("Goal" :in-theory (e/d (a64-step-state-when-no-supervisor-call)
                                 (a64-memory mem-read)))))

; These are the register locations available for supervisor-call results.
(defund a64-supervisor-result-registers (platform)
  (case platform
    (:linux '(0))
    (:macos '(0 1))
    (otherwise nil)))

; Setting the Darwin carry result preserves all register reads.
(local
 (defthm a64-read-reg-after-setting-carry
   (equal (a64-read-reg reg width use-sp (a64-set-c value machine))
          (a64-read-reg reg width use-sp machine))
   :hints (("Goal" :in-theory (disable a64-read-reg a64-set-nzcv)))))

; A supervisor call preserves registers outside its result locations.
; Darwin may also write C. The other condition flags are preserved.
(defthm a64-registers-and-flags-after-supervisor-call
  (let ((next (mv-nth 1 (a64-svc platform immediate machine))))
    (and (implies (not (member-equal (a64-register-location reg use-sp)
                                     (a64-supervisor-result-registers platform)))
                  (equal (a64-read-reg reg width use-sp next)
                         (a64-read-reg reg width use-sp machine)))
         (implies (and (member-equal bit '(0 1 2 3))
                       (or (not (eq platform :macos)) (not (equal bit 1))))
                  (equal (bits-bit bit (a64-nzcv next))
                         (bits-bit bit (a64-nzcv machine))))))
  :hints (("Goal" :in-theory
           (e/d (a64-supervisor-result-registers a64-svc a64-linux-svc
                 a64-darwin-svc a64-darwin-return)
                (a64-read-reg a64-write-reg a64-read-reg-of-write-reg a64-nzcv
                 a64-set-c a64-set-memory a64-set-environment linux-call a64-darwin-call
                 a64-syscall-arguments a64-linux-syscall-name)))))

; The post-instruction PC update leaves the supervisor handler's register,
; flag, memory and environment results available to step proofs.
(defthmd a64-fields-after-supervisor-step
  (implies (equal (a64-fetch machine) (list :svc immediate))
           (let ((next (mv-nth 1 (a64-step platform machine)))
                 (handled (mv-nth 1 (a64-svc platform immediate machine))))
             (and (equal (a64-read-reg reg width use-sp next)
                         (a64-read-reg reg width use-sp handled))
                  (equal (a64-nzcv next) (a64-nzcv handled))
                  (equal (a64-memory next) (a64-memory handled))
                  (equal (a64-environment next) (a64-environment handled)))))
  :hints (("Goal" :use a64-step-of-supervisor-call
                  :in-theory (disable a64-svc a64-read-reg a64-nzcv a64-memory a64-environment
                                      a64-set-pc))))

; The Linux supervisor handler takes its memory from the shared call model.
(defthmd a64-memory-after-linux-supervisor-call
  (equal (a64-memory (mv-nth 1 (a64-svc :linux 0 machine)))
         (mv-nth 2
                 (linux-call (a64-linux-syscall-name (a64-read-reg 8 32 nil machine))
                             (a64-syscall-arguments machine)
                             (a64-memory machine) (a64-environment machine))))
  :hints (("Goal" :in-theory (disable a64-read-reg a64-write-reg a64-memory
                                     a64-set-memory a64-set-environment linux-call
                                     a64-syscall-arguments a64-linux-syscall-name))))

; The Darwin supervisor handler takes its memory from the Darwin call model.
(defthmd a64-memory-after-darwin-supervisor-call
  (equal (a64-memory (mv-nth 1 (a64-svc :macos #x80 machine)))
         (mv-nth 2
                 (a64-darwin-call (a64-read-reg 16 32 nil machine)
                                  (a64-syscall-arguments machine)
                                  (a64-memory machine) (a64-environment machine))))
  :hints (("Goal" :in-theory (disable a64-read-reg a64-write-reg a64-memory a64-set-nzcv
                                     a64-set-memory a64-set-environment a64-darwin-call
                                     a64-syscall-arguments))))

; Execution stops at the first non-nil step reason or at the step limit.
; The second result is the state at that stop.
(defund a64-run (steps platform machine)
  (declare (xargs :measure (nfix steps)
                  :hints (("Goal" :in-theory (disable a64-step)))))
  (if (zp steps)
      (mv :limit machine)
    (mv-let (reason next) (a64-step platform machine)
      (if reason
          (mv reason next)
        (a64-run (1- steps) platform next)))))

; With no steps available, the initial state is the state at the limit.
(defthm a64-run-when-no-steps
  (implies (zp steps)
           (equal (a64-run steps platform machine) (mv :limit machine)))
  :hints (("Goal" :in-theory (enable a64-run))))

; A terminal first step determines the run for every positive budget.
(defthmd a64-run-when-step-stops
  (implies (and (posp steps) (mv-nth 0 (a64-step platform machine)))
           (equal (a64-run steps platform machine) (a64-step platform machine)))
  :hints (("Goal" :in-theory (enable a64-run))))

; After a completed first step, the resulting state uses the remaining budget.
(defthmd a64-run-when-step-completes
  (implies (and (posp steps)
                (not (mv-nth 0 (a64-step platform machine))))
           (equal (a64-run steps platform machine)
                  (a64-run (1- steps) platform (mv-nth 1 (a64-step platform machine)))))
  :hints (("Goal" :in-theory (enable a64-run))))

; Two successive budgets give the same result as their sum, with a
; terminal stop in the first budget preserved.
(defthm a64-run-of-sum
  (implies (and (natp first-budget) (natp second-budget))
           (equal (a64-run (+ first-budget second-budget) platform machine)
                  (mv-let (reason middle) (a64-run first-budget platform machine)
                    (if (eq reason :limit)
                        (a64-run second-budget platform middle)
                      (mv reason middle)))))
  :hints (("Goal" :induct (a64-run first-budget platform machine)
                  :in-theory (enable a64-run))))
