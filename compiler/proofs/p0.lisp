(in-package "BOYMOO-COMPILER")

(include-book "../data")
(include-book "values")

(logic)
(set-verify-guards-eagerness 0)

(defthm p0-write-immediate-integer
  (implies (model-immediate-integer-p value)
           (and (equal (mv-nth 0 (data-write-integer value length block))
                       (cons :integer value))
                (equal (mv-nth 1 (data-write-integer value length block)) block)))
  :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p))))

(defthm p0-cached-list-constant
  (implies (and (equal (char text 0) #\()
                (index-get text (cadr state-data)))
           (equal (data-constant text packages state-data) state-data))
  :hints (("Goal" :in-theory (disable index-get char))))

(defthm p0-resolve-chain-uses-cache
  (implies (and (index-get name resolved)
                (not (equal (index-get name resolved) :pending)))
           (and (equal (mv-nth 0 (resolve-chain name attachments resolved fuel))
                       (index-get name resolved))
                (equal (mv-nth 1 (resolve-chain name attachments resolved fuel)) resolved)))
  :hints (("Goal" :expand ((resolve-chain name attachments resolved fuel))
           :in-theory (disable index-get))))

; An in-package statement looks for its package among the forms read
; before it, so earlier forms beyond the accumulator must declare no
; package visible.
(defun p0-no-package-forms-p (forms)
  (or (atom forms)
      (and (not (equal (caar forms) "package"))
           (p0-no-package-forms-p (cdr forms)))))

(local
 (defthm p0-visible-package-ignores-older-forms
   (implies (p0-no-package-forms-p older)
            (equal (read-visible-package text (append forms older))
                   (read-visible-package text forms)))))

(local
 (defthm p0-next-terms-ignores-older-forms
   (implies (p0-no-package-forms-p older)
            (equal (read-next-terms item (append forms older) terms)
                   (read-next-terms item forms terms)))))

(defthmd p0-read-forms-keeps-accumulator
  (implies (and (p0-no-package-forms-p older)
                (consp (read-forms text i end frames forms terms fuel)))
           (equal (read-forms text i end frames (append forms older) terms fuel)
                  (append (read-forms text i end frames forms terms fuel) older)))
  :hints (("Goal" :induct (read-forms text i end frames forms terms fuel)
           :in-theory (disable read-after token-end read-push read-list-role read-token
                               read-item whitespace-end char subseq reverse-onto
                               read-passive-event-p read-next-terms
                               decode-part package-prefix read-import-table))))
