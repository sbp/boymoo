(in-package "BOYMOO-ISA")

(include-book "host")

; This reads a little-endian 32-bit word from a request header.
(defun wasm-sim-u32 (text index)
  (+ (char-code (char text index))
     (ash (char-code (char text (+ index 1))) 8)
     (ash (char-code (char text (+ index 2))) 16)
     (ash (char-code (char text (+ index 3))) 24)))

; This reads COUNT bytes from TEXT after the bytes already in REVERSED.
(defun wasm-sim-request-bytes (text index count reversed)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      (revappend reversed nil)
    (wasm-sim-request-bytes text (1+ index) (1- count)
                            (cons (char-code (char text index)) reversed))))

; This reverses the characters of BYTES onto REVERSED.
(defun wasm-sim-output-characters (bytes reversed)
  (if (endp bytes)
      reversed
    (wasm-sim-output-characters (cdr bytes)
                                (cons (code-char (car bytes)) reversed))))

; The first byte of a response represents the kind of stop.
(defun wasm-sim-stop-byte (stop)
  (case (car stop)
    (:exit 0)
    (:malformed 1)
    (:invalid 2)
    (:unsupported 3)
    (:link 4)
    (:trap 5)
    (:fuel 6)
    (:frame 7)
    (otherwise 3)))

; This frames a stop class, exit code and output lengths followed by the streams.
(defun wasm-sim-record (kind code stdout-length stderr-length stdout stderr)
  (let* ((header (cons kind (append (bits-le-bytes 4 code)
                                    (bits-le-bytes 4 stdout-length)
                                    (bits-le-bytes 4 stderr-length))))
         (reversed (wasm-sim-output-characters header nil))
         (reversed (wasm-sim-output-characters stdout reversed))
         (reversed (wasm-sim-output-characters stderr reversed)))
    (coerce (revappend reversed nil) 'string)))

; This encodes the observation when the lengths fit the response header.
(defun wasm-sim-response (stop stdout stderr)
  (let* ((kind (wasm-sim-stop-byte stop))
         (code (if (equal kind 0) (cadr stop) 0))
         (stdout-length (length stdout))
         (stderr-length (length stderr)))
    (if (and (< stdout-length #x100000000) (< stderr-length #x100000000))
        (wasm-sim-record kind code stdout-length stderr-length stdout stderr)
      (wasm-sim-record 7 0 0 0 nil nil))))

; The request has three little-endian words for file length, input length and
; instruction budget, followed by the file bytes and then the input bytes. The
; result includes the number of instructions spent and the framed observation.
(defun wasm-sim-run (text)
  (if (and (stringp text) (<= 12 (length text)))
      (let* ((file-length (wasm-sim-u32 text 0))
             (input-length (wasm-sim-u32 text 4))
             (steps (wasm-sim-u32 text 8))
             (split (+ 12 file-length)))
        (if (equal (length text) (+ split input-length))
            (let ((file (wasm-sim-request-bytes text 12 file-length nil))
                  (input (wasm-sim-request-bytes text split input-length nil)))
              (mv-let (observation left)
                (wasm-behaviour-with-remaining-steps file input steps t)
                (mv (- steps left)
                    (wasm-sim-response (car observation) (cadr observation) (caddr observation)))))
          (mv 0 (wasm-sim-record 7 0 0 0 nil nil))))
    (mv 0 (wasm-sim-record 7 0 0 0 nil nil))))

; This reports the framed observation of a WebAssembly command.
(defun wasm-main (text)
  (mv-let (used response) (wasm-sim-run text)
    (declare (ignore used))
    response))

; This prefixes the framed observation with the instruction count as a word.
(defun wasm-main-with-step-count (text)
  (mv-let (used response) (wasm-sim-run text)
    (concatenate 'string
                 (coerce (revappend (wasm-sim-output-characters (bits-le-bytes 4 used) nil) nil)
                         'string)
                 response)))
