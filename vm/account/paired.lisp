; Log the state at each instruction after any collection.
; Each row contains the location, stack charge, heap charge, collection
; threshold and peak. The timestamp is the row's position in the log.
(defun kdt-record (location steps stack-size bytes limit high)
  (cons (+ 1 (car steps))
        (cons (list location stack-size bytes limit high) (cdr steps))))

; All fields fit in four bytes for the modules under test.
(defun kdt-byte (x)
  (code-char (- x (* 256 (ash x -8)))))

(defun kdt-columns (fields tail)
  (if (endp fields) tail
    (let ((x (car fields)))
      (list* (kdt-byte x) (kdt-byte (ash x -8))
             (kdt-byte (ash x -16)) (kdt-byte (ash x -24))
             (kdt-columns (cdr fields) tail)))))

(defun kdt-output (rows acc)
  (if (endp rows) (coerce acc 'string)
    (kdt-output (cdr rows) (kdt-columns (car rows) acc))))

(defun kdt-finish (v steps peak)
  (concatenate 'string (kdt-output (cdr steps) nil)
               (kd-finish v (car steps) peak)))
