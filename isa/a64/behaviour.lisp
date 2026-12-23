(in-package "BOYMOO-ISA")

(include-book "macho")
(include-book "run")

(set-verify-guards-eagerness 0)

; Return the process result and both streams in the order they were written.
(defun a64-observe (reason platform machine)
  (let ((environment (a64-environment machine)))
    (if (eq platform :linux)
        (mv reason (linux-env-exit-status environment)
            (linux-env-stdout environment) (linux-env-stderr environment))
      (mv reason (a64-darwin-exit-status environment)
          (a64-darwin-stdout environment) (a64-darwin-stderr environment)))))

; Execute until the first stop and retain the unused budget. A step that
; exits or faults consumes one step, and a zero budget consumes none.
(defund a64-run-measured (steps platform machine)
  (declare (xargs :measure (nfix steps)))
  (if (zp steps)
      (mv :limit machine 0)
    (mv-let (reason next) (a64-step platform machine)
      (if reason
          (mv reason next (1- steps))
        (a64-run-measured (1- steps) platform next)))))

; Measuring the budget leaves the stop and final state of a run unchanged.
(defthmd a64-run-measured-agrees-with-run
  (equal (list (mv-nth 0 (a64-run-measured steps platform machine))
               (mv-nth 1 (a64-run-measured steps platform machine)))
         (a64-run steps platform machine))
  :hints (("Goal" :induct (a64-run-measured steps platform machine)
                  :in-theory (enable a64-run-measured a64-run))))

; Report the process result, the steps consumed and the final PC.
(defun a64-measure-from-load (reason machine platform steps)
  (if reason
      (mv reason nil nil nil 0 0)
    (mv-let (stop final unused) (a64-run-measured steps platform machine)
      (mv-let (reason status stdout stderr) (a64-observe stop platform final)
        (mv reason status stdout stderr (- (nfix steps) unused) (a64-pc final))))))

; Run a process whose image loaded, or return its loader stop.
(defun a64-behaviour-from-load (reason machine platform steps)
  (mv-let (reason status stdout stderr used pc)
    (a64-measure-from-load reason machine platform steps)
    (declare (ignore used pc))
    (mv reason status stdout stderr)))

; The observable behaviour of a Linux ELF image with 4 KiB pages.
(defun a64-linux-behaviour (file input steps)
  (mv-let (reason machine) (a64-linux-load file input)
    (a64-behaviour-from-load reason machine :linux steps)))

; The observable behaviour of a Mach-O image relocated to BASE.
(defun a64-macos-behaviour (file input steps base)
  (mv-let (reason machine) (a64-macos-load file input base)
    (a64-behaviour-from-load reason machine :macos steps)))

; Identify the executable by its magic and return a loader result and platform.
(defun a64-load-executable (file input)
  (let ((file (elf-file-string file)))
    (if (and (stringp file) (<= 4 (length file)))
        (case (elf-read-le file 0 4)
          (#x464c457f (mv-let (reason machine) (a64-linux-load file input)
                       (mv reason machine :linux)))
          (#xfeedfacf (mv-let (reason machine)
                        (a64-macos-load file input *a64-macho-preferred-base*)
                       (mv reason machine :macos)))
          (otherwise (mv :unsupported-executable-format nil nil)))
      (mv :unsupported-executable-format nil nil))))

; Return the stop reason, exit status, standard output and standard error.
; The default Mach-O base is the preferred text address.
(defun a64-behaviour (file input steps)
  (mv-let (reason machine platform) (a64-load-executable file input)
    (a64-behaviour-from-load reason machine platform steps)))

; Put the byte characters of BYTES in reverse order before TAIL.
(defun a64-reverse-byte-characters (bytes tail)
  (if (atom bytes)
      tail
    (a64-reverse-byte-characters (cdr bytes) (cons (code-char (car bytes)) tail))))

; Put the first COUNT characters of TEXT before TAIL in their original order.
(defun a64-prepend-characters (text count tail)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      tail
    (a64-prepend-characters text (1- count)
                           (cons (char text (1- count)) tail))))

; A simulator result starts with the stop name and a zero byte, then one
; status byte, the eight-byte stdout length, stdout, and finally stderr.
(defun a64-result-frame (reason status stdout stderr)
  (let* ((tag (symbol-name (if (consp reason) (car reason) reason)))
         (header (list (code-char (bits-u 8 status)) (code-char 0)))
         (bytes (a64-reverse-byte-characters
                 (bits-le-bytes 8 (length stdout)) header))
         (bytes (a64-reverse-byte-characters stdout bytes))
         (bytes (a64-reverse-byte-characters stderr bytes)))
    (coerce (a64-prepend-characters tag (length tag) (revappend bytes nil))
            'string)))

; The simulator input starts with the step budget, an optional Mach-O base
; and the image size, each an eight-byte little-endian integer. Zero selects
; the default base. The image is followed by all bytes of standard input.
(defun a64-measure-frame (frame)
  (if (and (stringp frame) (<= 24 (length frame)))
      (let* ((steps (elf-read-le frame 0 8))
             (base (elf-read-le frame 8 8))
             (image-end (+ 24 (elf-read-le frame 16 8)))
             (size (length frame)))
        (if (<= image-end size)
            (let ((file (subseq frame 24 image-end))
                  (input (elf-span-bytes frame size (- size image-end) nil)))
              (mv-let (reason machine platform)
                (if (equal base 0)
                    (a64-load-executable file input)
                  (mv-let (reason machine) (a64-macos-load file input base)
                    (mv reason machine :macos)))
                (a64-measure-from-load reason machine platform steps)))
          (mv :invalid-frame nil nil nil 0 0)))
    (mv :invalid-frame nil nil nil 0 0)))

; Encode the ordinary simulator result.
(defun a64-main (frame)
  (mv-let (reason status stdout stderr used pc) (a64-measure-frame frame)
    (declare (ignore used pc))
    (a64-result-frame reason status stdout stderr)))

; The measured simulator adds two eight-byte little-endian numbers, the
; step count and final PC, before the ordinary result.
(defun a64-measured-main (frame)
  (mv-let (reason status stdout stderr used pc) (a64-measure-frame frame)
    (let* ((prefix (a64-reverse-byte-characters (bits-le-bytes 8 used) nil))
           (prefix (a64-reverse-byte-characters (bits-le-bytes 8 pc) prefix)))
      (concatenate 'string (coerce (revappend prefix nil) 'string)
                   (a64-result-frame reason status stdout stderr)))))

; A loader refusal produces empty output and leaves the exit status absent.
(defthm a64-behaviour-of-loader-stop
  (implies reason
           (equal (a64-behaviour-from-load reason machine platform steps)
                  (mv reason nil nil nil))))
