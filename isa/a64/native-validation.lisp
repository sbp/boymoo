(in-package "BOYMOO-ISA")

(include-book "exec")

(set-verify-guards-eagerness 0)

; Write machine words from a native snapshot in little-endian order.
(defun a64-native-install-words (address width words memory)
  (if (atom words)
      memory
    (a64-native-install-words (+ address width) width (cdr words)
                               (mem-write address width (car words) memory))))

; Read a fixed-size snapshot of consecutive 64-bit memory values.
(defun a64-native-memory-words (address count memory)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      nil
    (cons (mem-read address 8 memory)
          (a64-native-memory-words (+ address 8) (1- count) memory))))

; Stop at the native wrapper's return address or at the first CPU stop.
(defun a64-native-run (steps return-address machine)
  (declare (xargs :measure (nfix steps)
                  :hints (("Goal" :in-theory (disable a64-cpu-step)))))
  (cond ((equal (a64-pc machine) return-address) (mv nil machine))
        ((zp steps) (mv :limit machine))
        (t
         (mv-let (reason next) (a64-cpu-step machine)
           (if reason
               (mv reason next)
             (a64-native-run (1- steps) return-address next))))))

; Reproduce one native case using its instruction words and input snapshot.
; The result is NIL when every observed field agrees.
(defun a64-native-compare-case (test)
  (let* ((name (first test))
         (pc (second test))
         (return-address (third test))
         (scratch (fourth test))
         (code (fifth test))
         (before (sixth test))
         (after (seventh test))
         (memory (mem-map pc (* 4 (length code)) 5 (mem-empty)))
         (memory (a64-native-install-words pc 4 code memory))
         (memory (mem-map scratch 64 3 memory))
         (memory (a64-native-install-words scratch 8 (fifth before) memory))
         (registers (update-nth 30 (third before) (first before)))
         (machine (a64-state registers (second before) pc (fourth before)
                             memory nil)))
    (mv-let (reason final) (a64-native-run 64 return-address machine)
      (if reason
          (list name (fourth before) reason (a64-pc final))
        (let ((observed
               (list (take 8 (a64-registers final))
                     (a64-sp final)
                     (a64-read-reg 30 64 nil final)
                     (a64-nzcv final)
                     (a64-native-memory-words scratch 8 (a64-memory final)))))
          (and (not (equal after observed))
               (list name (fourth before) :expected after :observed observed)))))))

; Return every mismatch in a list of captures from the native harness.
(defun a64-native-mismatches (tests)
  (if (atom tests)
      nil
    (let ((difference (a64-native-compare-case (car tests))))
      (if difference
          (cons difference (a64-native-mismatches (cdr tests)))
        (a64-native-mismatches (cdr tests))))))
