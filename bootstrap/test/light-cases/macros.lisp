; Macros of the program with each kind of lambda list, each used in a
; function, and one used as an event.
(in-package "ACL2")

(defmacro opt-sum (a &optional (b '1) (c '2 c-p))
  (if c-p `(+ ,a ,b ,c) `(+ ,a ,b)))

(defmacro rest-list (first &rest more)
  `(list ,first ,@more))

(defmacro body-progn (test &body forms)
  `(if ,test (prog2$ nil (list ,@forms)) nil))

(defmacro key-pair (&key (left ''l) right)
  `(cons ,left ,right))

(defmacro whole-length (&whole form &rest args)
  (declare (ignore args))
  (len form))

(defmacro guarded-twice (x)
  (declare (xargs :guard (symbolp x)))
  `(+ ,x ,x))

(defmacro define-identity (name)
  `(defun ,name (x) x))

(defun use-macros (a b c)
  (list (opt-sum a) (opt-sum a b) (opt-sum a b c)
        (rest-list a) (rest-list a b c)
        (body-progn a b c)
        (key-pair) (key-pair :right b) (key-pair :right b :left a)
        (whole-length a b)
        (guarded-twice c)))

(define-identity same-thing)
