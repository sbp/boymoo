; Consume the interior of a form and record its extent in a text.

(in-package "ACL2")

(include-book "check")
(include-book "round-trip-bare-form")

; A scan position in the checker is the length of the prefix. The
; remaining byte count is the length of the suffix.
(defund rt-forms-at (s start prefix suffix depth mode acc)
  (boymoo::string-forms s start (len prefix) (len suffix) depth mode acc))

(defund rt-text-span (s prefix form)
  (cons s (cons (len prefix) (+ (len prefix) (len form)))))

(local
 (defthm rt-nth-in-text-suffix
   (implies (natp offset)
            (equal (nth (+ (len prefix) offset) (append prefix suffix))
                   (nth offset suffix)))
   :hints (("Goal" :induct (len prefix)))))

(defthm rt-char-in-text-suffix
  (implies (and (natp offset)
                (equal (coerce s 'list) (append prefix suffix)))
           (equal (char s (+ (len prefix) offset)) (nth offset suffix)))
  :rule-classes nil
  :hints (("Goal" :use rt-nth-in-text-suffix
           :in-theory (e/d (char) (nth rt-nth-in-text-suffix)))))

(defthm rt-char-after-text-prefix
  (implies (equal (coerce s 'list) (append prefix suffix))
           (equal (char s (len prefix)) (car suffix)))
  :hints (("Goal" :use ((:instance rt-char-in-text-suffix (offset 0))))))

; These transitions stay inside the outer parentheses of a form. A
; comment or the close of the outer form ends the interior scan.
(defund rt-scan-interior-step (c depth mode)
  (cond ((equal mode :string)
         (cons depth (cond ((equal c #\") :form)
                           ((equal c #\\) :string-escape)
                           (t :string))))
        ((equal mode :bars)
         (cons depth (cond ((equal c #\|) :form)
                           ((equal c #\\) :bars-escape)
                           (t :bars))))
        ((equal mode :string-escape) (cons depth :string))
        ((equal mode :bars-escape) (cons depth :bars))
        ((equal mode :char) (cons depth :form))
        ((equal mode :comment) nil)
        ((and (equal mode :sharp) (equal c #\\)) (cons depth :char))
        ((equal c #\() (cons (1+ depth) :form))
        ((equal c #\)) (and (< 1 depth) (cons (1- depth) :form)))
        ((equal c #\") (cons depth :string))
        ((equal c #\|) (cons depth :bars))
        ((equal c #\;) nil)
        ((equal c #\#) (cons depth :sharp))
        (t (cons depth :form))))

(defun rt-scan-interior (cs depth mode)
  (if (posp depth)
      (if (consp cs)
          (let ((next (rt-scan-interior-step (car cs) depth mode)))
            (and next (rt-scan-interior (cdr cs) (car next) (cdr next))))
        (cons depth mode))
    nil))

(defthm rt-scan-interior-of-append
  (equal (rt-scan-interior (append x y) depth mode)
         (let ((next (rt-scan-interior x depth mode)))
           (and next (rt-scan-interior y (car next) (cdr next)))))
  :rule-classes nil)

(local
 (defthm rt-forms-at-advance-interior-step
   (let ((next (rt-scan-interior-step (car suffix) depth mode)))
     (implies (and (posp depth) (consp suffix) next
                   (equal (coerce s 'list) (append prefix suffix)))
              (equal (rt-forms-at s start prefix suffix depth mode acc)
                     (rt-forms-at s start (append prefix (list (car suffix)))
                                  (cdr suffix) (car next) (cdr next) acc))))
   :hints (("Goal" :use rt-char-after-text-prefix
            :in-theory (e/d (rt-forms-at rt-scan-interior-step)
                            (boymoo::string-forms char rt-char-after-text-prefix))
            :expand ((:free (k depth mode)
                      (boymoo::string-forms s start (len prefix) k depth mode acc)))))))

(local
 (defun rt-scan-interior-induction (cs prefix depth mode)
   (if (and (posp depth) (consp cs))
       (let ((next (rt-scan-interior-step (car cs) depth mode)))
         (if next
             (rt-scan-interior-induction (cdr cs) (append prefix (list (car cs)))
                                         (car next) (cdr next))
           prefix))
     prefix)))

(defthm rt-forms-at-scan-interior
  (let ((next (rt-scan-interior bytes depth mode)))
    (implies (and (true-listp prefix) (true-listp bytes) next
                  (equal (coerce s 'list) (append prefix (append bytes rest))))
             (equal (rt-forms-at s start prefix (append bytes rest) depth mode acc)
                    (rt-forms-at s start (append prefix bytes) rest
                                 (car next) (cdr next) acc))))
  :rule-classes nil
  :hints (("Goal" :induct (rt-scan-interior-induction bytes prefix depth mode)
           :in-theory (disable rt-forms-at))))

(defthm rt-forms-at-open
  (implies (equal (coerce s 'list) (append prefix (cons #\( rest)))
           (equal (rt-forms-at s start prefix (cons #\( rest) 0 :space acc)
                  (rt-forms-at s (len prefix) (append prefix '(#\()) rest 1 :form acc)))
  :hints (("Goal" :use ((:instance rt-char-after-text-prefix (suffix (cons #\( rest))))
           :in-theory (e/d (rt-forms-at) (boymoo::string-forms))
           :expand ((:free (k) (boymoo::string-forms s start (len prefix) k 0 :space acc))))))

(defthm rt-forms-at-close
  (implies (equal (coerce s 'list) (append prefix (cons #\) rest)))
           (equal (rt-forms-at s start prefix (cons #\) rest) 1 :form acc)
                  (rt-forms-at s start (append prefix '(#\))) rest 0 :after
                               (cons (cons s (cons start (1+ (len prefix)))) acc))))
  :hints (("Goal" :use ((:instance rt-char-after-text-prefix (suffix (cons #\) rest))))
           :in-theory (e/d (rt-forms-at) (boymoo::string-forms))
           :expand ((:free (k) (boymoo::string-forms s start (len prefix) k 1 :form acc))))))

(defthm rt-forms-at-consume-newline
  (implies (equal (coerce s 'list) (append prefix (cons #\Newline rest)))
           (equal (rt-forms-at s start prefix (cons #\Newline rest) 0 :after acc)
                  (rt-forms-at s start (append prefix '(#\Newline)) rest 0 :space acc)))
  :hints (("Goal" :use ((:instance rt-char-after-text-prefix (suffix (cons #\Newline rest))))
           :in-theory (e/d (rt-forms-at) (boymoo::string-forms))
           :expand ((:free (k) (boymoo::string-forms s start (len prefix) k 0 :after acc))))))

(defthm rt-forms-at-end
  (equal (rt-forms-at s start prefix nil 0 mode acc)
         (revappend acc nil))
  :hints (("Goal" :in-theory (enable rt-forms-at))))

(defthm rt-forms-at-closed-form
  (let ((form (cons #\( (append body '(#\))))))
    (implies (and (true-listp prefix) (true-listp body)
                  (equal (rt-scan-interior body 1 :form) '(1 . :form))
                  (equal (coerce s 'list) (append prefix (append form rest))))
             (equal (rt-forms-at s start prefix (append form rest) 0 :space acc)
                    (rt-forms-at s (len prefix) (append prefix form) rest 0 :after
                                 (cons (rt-text-span s prefix form) acc)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rt-forms-at-scan-interior
                            (start (len prefix)) (prefix (append prefix '(#\()))
                            (bytes body) (rest (cons #\) rest)) (depth 1) (mode :form)))
           :in-theory (enable rt-text-span))))

(local
 (defthm rt-length-reverse-with-suffix
   (equal (len (revappend x y)) (+ (len x) (len y)))))

(local
 (defun rt-span-chars-induction (reversed rest acc)
   (if (consp reversed)
       (rt-span-chars-induction (cdr reversed) (cons (car reversed) rest)
                               (cons (car reversed) acc))
     (cons rest acc))))

(local
 (defthm rt-string-chars-of-reversed-span
   (implies (equal (coerce s 'list) (append prefix (revappend reversed rest)))
            (equal (boymoo::string-chars s (+ (len prefix) (len reversed)) (len reversed) acc)
                   (revappend reversed acc)))
   :hints (("Goal" :induct (rt-span-chars-induction reversed rest acc)
            :in-theory (disable char rt-char-after-text-prefix))
           ("Subgoal *1/1"
            :use ((:instance rt-char-after-text-prefix
                             (prefix (append prefix (revappend (cdr reversed) nil)))
                             (suffix (cons (car reversed) rest))))))))

(defthm rt-form-chars-of-span
  (implies (and (stringp s) (true-listp form)
                (equal (coerce s 'list) (append prefix (append form rest))))
           (equal (boymoo::form-chars (rt-text-span s prefix form)) form))
  :rule-classes nil
  :hints (("Goal" :use ((:instance rt-string-chars-of-reversed-span
                                   (reversed (revappend form nil)) (acc nil)))
           :in-theory (e/d (rt-text-span length) (boymoo::string-chars)))))
