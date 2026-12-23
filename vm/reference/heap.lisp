(in-package "ACL2")
(program)

; The pending roots form a priority queue ordered by decreasing
; allocation identity. A node contains a value, a left subtree and a
; right subtree. Meld recurses down right edges and exchanges children.
(defun kd-meld (a b)
  (cond ((not a) b)
        ((not b) a)
        ((< (caar a) (caar b))
         (list* (car b) (kd-meld (cddr b) a) (cadr b)))
        (t (list* (car a) (kd-meld (cddr a) b) (cadr a)))))

(defun kd-add-root (x pending)
  (if (and (consp x) (< 0 (car x))) (kd-meld (list x nil) pending) pending))

(defun kd-roots (regs pending)
  (if (endp regs) pending
    (kd-roots (cdr regs) (kd-add-root (car regs) pending))))

; A suspended frame stores its registers first, including its
; destination's old value. An omitted trailing register contains NIL.
(defun kd-stack-roots (stack pending)
  (if (endp stack) pending
    (kd-stack-roots (cdr stack) (kd-roots (caar stack) pending))))

; Every edge leads to an older object. By the time the greatest
; remaining identity is removed, all references to it have been
; inserted. Its copies are therefore consecutive in removal order.
(defun kd-live (queue previous bytes)
  (if (not queue) bytes
    (let* ((x (car queue))
           (id (car x))
           (v (cdr x))
           (q (kd-meld (cadr queue) (cddr queue))))
      (cond ((equal previous id) (kd-live q id bytes))
            ((consp v)
             (if (eq (car v) :symbol)
                 (kd-live (kd-add-root (cddr v) q) id (+ bytes 24))
               (kd-live (kd-add-root (car v) (kd-add-root (cdr v) q)) id (+ bytes 16))))
            ((stringp v) (kd-live q id (+ bytes (kd-string-size v))))
            ((integerp v) (kd-live q id (+ bytes (kd-number-size v))))
            ((rationalp v)
             (kd-live (kd-add-root (kd-field x t) (kd-add-root (kd-field x nil) q))
                      id (+ bytes 24)))
            (t (kd-live (kd-add-root (kd-part x t) (kd-add-root (kd-part x nil) q))
                        id (+ bytes 24)))))))

(defun kd-collect (regs stack)
  (kd-live (kd-stack-roots stack (kd-roots regs nil)) 0 0))
