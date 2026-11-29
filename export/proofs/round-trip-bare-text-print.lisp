; The text scanner records the extent of a printed form.

(in-package "ACL2")

(include-book "round-trip-bare-text-scan")

(local (in-theory (disable rt-scan-interior)))

(local
 (defthm rt-scan-in-end
   (equal (rt-scan-interior nil depth mode)
          (and (posp depth) (cons depth mode)))
   :hints (("Goal" :expand ((rt-scan-interior nil depth mode))))))

(local
 (defthm rt-scan-in-byte
   (equal (rt-scan-interior (cons c rest) depth mode)
          (and (posp depth)
               (let ((next (rt-scan-interior-step c depth mode)))
                 (and next (rt-scan-interior rest (car next) (cdr next))))))
   :hints (("Goal" :expand ((rt-scan-interior (cons c rest) depth mode))))))

(local
 (defthm rt-scan-in-parts
   (equal (rt-scan-interior (append bytes rest) depth mode)
          (let ((next (rt-scan-interior bytes depth mode)))
            (and next (rt-scan-interior rest (car next) (cdr next)))))
   :hints (("Goal" :use ((:instance rt-scan-interior-of-append (x bytes) (y rest)))))))

(local
 (defthm rt-plain-in-keeps-form-mode
   (implies (and (posp depth) (rt-all-plain-p cs))
            (equal (rt-scan-interior cs depth :form)
                   (cons depth :form)))
   :hints (("Goal" :induct (rt-all-plain-p cs)
            :in-theory (enable rt-scan-interior rt-scan-interior-step rt-plain-char-p)))))

(local
 (defthm rt-word-in-keeps-form-mode
   (implies (and (posp depth) (rt-word-chars-p cs))
            (equal (rt-scan-interior cs depth :form)
                   (cons depth :form)))
   :hints (("Goal" :induct (rt-word-chars-p cs)
            :in-theory (enable rt-scan-interior rt-scan-interior-step)))))

; Quoted bytes carry no parentheses or delimiters for the enclosing form.
(local
 (defthm rt-escaped-byte-keeps-quoted-mode
   (implies (posp depth)
            (and (equal (rt-scan-interior (rt-escaped-char c #\") depth :string)
                        (cons depth :string))
                 (equal (rt-scan-interior (rt-escaped-char c #\|) depth :bars)
                        (cons depth :bars))))
   :hints (("Goal" :in-theory (enable rt-scan-interior-step)))))

(local
 (defthm rt-escaped-bytes-keep-quoted-mode
   (implies (posp depth)
            (and (equal (rt-scan-interior (rt-escaped-text cs #\") depth :string)
                        (cons depth :string))
                 (equal (rt-scan-interior (rt-escaped-text cs #\|) depth :bars)
                        (cons depth :bars))))
   :hints (("Goal" :induct (len cs)
            :in-theory (disable rt-escaped-char)))))

(local
 (defthm rt-symbol-part-keeps-form-mode
   (implies (posp depth)
            (equal (rt-scan-interior (rt-part-text cs) depth :form)
                   (cons depth :form)))
   :hints (("Goal" :in-theory (enable rt-part-text rt-scan-interior-step)))))

(local
 (defthm rt-printed-atom-keeps-form-mode
   (implies (posp depth)
            (equal (rt-scan-interior (rt-atom-text-in witness x) depth :form)
                   (cons depth :form)))
   :hints (("Goal" :in-theory (e/d (rt-atom-text-in rt-atom-text rt-symbol-text
                                   rt-scan-interior-step)
                                  (rt-escaped-text bm-bare-symbol-p))))))

(local
 (defun rt-printed-form-scan-induction (witness x rest depth tailp)
   (if (consp x)
       (let ((inside (if tailp depth (1+ depth))))
         (list (rt-printed-form-scan-induction
                witness (car x) (rt-tail-text-in witness (cdr x) rest) inside nil)
               (rt-printed-form-scan-induction witness (cdr x) rest inside t)))
     (list tailp rest depth))))

(local
 (defthm rt-printed-objects-and-tails-scan
   (implies (posp depth)
            (if tailp
                (implies (< 1 depth)
                         (equal (rt-scan-interior (rt-tail-text-in witness x rest)
                                                   depth :form)
                                (rt-scan-interior rest (1- depth) :form)))
              (equal (rt-scan-interior (rt-object-text-in witness x rest)
                                       depth :form)
                     (rt-scan-interior rest depth :form))))
   :rule-classes nil
   :hints (("Goal" :induct (rt-printed-form-scan-induction witness x rest depth tailp)
            :expand ((rt-object-text-in witness x rest) (rt-tail-text-in witness x rest))
            :in-theory (e/d (rt-scan-interior-step)
                            (rt-object-text-in rt-tail-text-in))))))

(local
 (defthm rt-printed-object-scans
   (implies (posp depth)
            (equal (rt-scan-interior (rt-object-text-in witness x rest)
                                      depth :form)
                   (rt-scan-interior rest depth :form)))
   :hints (("Goal" :use ((:instance rt-printed-objects-and-tails-scan (tailp nil)))
            :in-theory (disable rt-object-text-in)))))

(local
 (defthm rt-printed-arguments-scan
   (implies (posp depth)
            (equal (rt-scan-interior (rt-arguments-text-in witness args rest)
                                      depth :form)
                   (rt-scan-interior rest depth :form)))
   :hints (("Goal" :induct (rt-arguments-text-in witness args rest)
            :in-theory (e/d (rt-scan-interior-step) (rt-object-text-in))))))

; Separate the final closing parenthesis from the word and data.
(local
 (defun rt-printed-arguments-suffix-induction (witness x rest)
   (if (consp x)
       (list (rt-printed-arguments-suffix-induction
              witness (car x) (rt-tail-text-in witness (cdr x) rest))
             (rt-printed-arguments-suffix-induction witness (cdr x) rest))
     rest)))

(local
 (defthm rt-object-and-tail-in-before-suffix
   (and (equal (append (rt-object-text-in witness x rest) suffix)
               (rt-object-text-in witness x (append rest suffix)))
        (equal (append (rt-tail-text-in witness x rest) suffix)
               (rt-tail-text-in witness x (append rest suffix))))
   :hints (("Goal" :induct (rt-printed-arguments-suffix-induction witness x rest)
            :expand ((:free (rest) (rt-object-text-in witness x rest))
                     (:free (rest) (rt-tail-text-in witness x rest)))
            :in-theory (disable rt-object-text-in rt-tail-text-in)))))

(local
 (defthm rt-arguments-in-before-suffix
   (equal (append (rt-arguments-text-in witness args rest) suffix)
          (rt-arguments-text-in witness args (append rest suffix)))
   :hints (("Goal" :induct (rt-arguments-text-in witness args rest)
            :expand ((:free (rest) (rt-arguments-text-in witness args rest)))
            :in-theory (disable rt-object-text-in rt-tail-text-in)))))

(local
 (defthm rt-arguments-in-return-a-list
   (true-listp (rt-arguments-text-in witness args nil))
   :hints (("Goal" :use ((:instance rt-arguments-in-before-suffix (rest nil) (suffix nil)))
            :in-theory (disable rt-arguments-text-in rt-arguments-in-before-suffix)))))

(local
 (defund rt-printed-form-body (pkg word args)
   (append (coerce word 'list) (rt-arguments-text-in (pkg-witness pkg) args nil))))

(local
 (defthm rt-append-with-a-list-tail
   (implies (true-listp y) (true-listp (append x y)))
   :hints (("Goal" :induct (len x)))))

(local
 (defthm rt-printed-form-body-is-a-list
   (true-listp (rt-printed-form-body pkg word args))
   :hints (("Goal" :in-theory (e/d (rt-printed-form-body) (rt-arguments-text-in))))))

(local
 (defthm rt-bm-form-in-wraps-body
   (implies (and (stringp word) (rt-format-datum-p args))
            (equal (coerce (bm-form-in pkg word args) 'list)
                   (cons #\( (append (rt-printed-form-body pkg word args) '(#\))))))
   :hints (("Goal" :in-theory (e/d (rt-printed-form-body)
                                   (bm-form-in rt-arguments-text-in))))))

(local
 (defthm rt-printed-form-body-scans
   (implies (rt-word-p word)
            (equal (rt-scan-interior (rt-printed-form-body pkg word args) 1 :form)
                   '(1 . :form)))
   :hints (("Goal" :in-theory (e/d (rt-printed-form-body) (rt-arguments-text-in))))))

(defthm rt-forms-at-printed-form
  (let ((form (coerce (bm-form-in pkg word args) 'list)))
    (implies (and (rt-word-p word) (rt-format-datum-p args) (true-listp prefix)
                  (equal (coerce s 'list) (append prefix (append form rest))))
             (equal (rt-forms-at s start prefix (append form rest) 0 :space acc)
                    (rt-forms-at s (len prefix) (append prefix form) rest 0 :after
                                 (cons (rt-text-span s prefix form) acc)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rt-forms-at-closed-form (body (rt-printed-form-body pkg word args)))
                 rt-bm-form-in-wraps-body)
           :in-theory (disable rt-bm-form-in-characters bm-form-in rt-bm-form-in-wraps-body
                               rt-word-chars-p rt-format-datum-p rt-arguments-text-in))))
