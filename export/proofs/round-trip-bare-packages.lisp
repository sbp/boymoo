; The reader and ACL2 consult the same imports for a bare name.

(in-package "ACL2")

(include-book "round-trip-bare-lexical")
(include-book "round-trip-packages")

(defund rt-current-package (pkg)
  (let ((name (coerce pkg 'list)))
    (cons name (rt-part-text name))))

(local
 (defthm rt-current-part-characters
   (implies (character-listp name)
            (character-listp (rt-part-text name)))
   :hints (("Goal" :in-theory (enable rt-part-text)))))

(defthm rt-current-package-satisfies-reader-guard
  (implies (stringp pkg)
           (boymoo::guard-current-package-p (rt-current-package pkg)))
  :hints (("Goal" :in-theory (enable rt-current-package))))

(defund rt-visible-current-package-p (pkg pkgs)
  (let ((record (boymoo::trie-get (coerce pkg 'list) pkgs)))
    (and (stringp pkg) (not (equal pkg "")) record
         (not (boymoo::prec-hidden record)))))

; The index holds a singleton even when the imported symbol is NIL.
(defund rt-native-import-value (name imports)
  (let ((suffix (member-symbol-name name imports)))
    (if suffix (list (rt-datum-form (car suffix))) nil)))

(defun rt-import-index-covers-native-p (imports index)
  (if (consp imports)
      (and (equal (boymoo::trie-get (coerce (symbol-name (car imports)) 'list)
                                   index)
                  (list (rt-datum-form (car imports))))
           (rt-import-index-covers-native-p (cdr imports) index))
    t))

(mutual-recursion
 (defun rt-import-node-uses-native-names-p (node reversed-key imports)
   (if (consp node)
       (and (or (not (car node))
                (member-symbol-name (coerce (revappend reversed-key nil) 'string)
                                    imports))
            (rt-import-children-use-native-names-p (cdr node) reversed-key imports))
     t))
 (defun rt-import-children-use-native-names-p (children reversed-key imports)
   (if (consp children)
       (and (or (not (consp (car children)))
                (rt-import-node-uses-native-names-p
                 (cdar children) (cons (caar children) reversed-key) imports))
            (rt-import-children-use-native-names-p (cdr children) reversed-key imports))
     t)))

; Check the lookup for every native import and the name of every
; entry stored in the index.
(defund rt-current-package-imports-agree-p (pkg pkgs)
  (let ((index (boymoo::prec-trie (boymoo::trie-get (coerce pkg 'list) pkgs)))
        (imports (pkg-imports pkg)))
    (and (rt-import-index-covers-native-p imports index)
         (rt-import-node-uses-native-names-p index nil imports))))

(local
 (defthm rt-covered-native-import-value
   (implies (and (member-symbol-name name imports)
                 (rt-import-index-covers-native-p imports index))
            (equal (boymoo::trie-get (coerce name 'list) index)
                   (rt-native-import-value name imports)))
   :rule-classes nil
   :hints (("Goal" :induct (rt-import-index-covers-native-p imports index)
            :in-theory (e/d (member-symbol-name rt-native-import-value)
                            (boymoo::trie-get rt-datum-form))))))

(local
 (defthm rt-import-node-native-name-child
   (implies (rt-import-children-use-native-names-p children reversed-key imports)
            (rt-import-node-uses-native-names-p
             (boymoo::trie-child c children) (cons c reversed-key) imports))
   :hints (("Goal" :induct (boymoo::trie-child c children)))))

(local
 (defun rt-import-lookup-induction (key node reversed-key)
   (if (and (consp key) (consp node))
       (rt-import-lookup-induction (cdr key)
                                   (boymoo::trie-child (car key) (cdr node))
                                   (cons (car key) reversed-key))
     reversed-key)))

(local
 (defthm rt-import-index-hit-is-native-name
   (implies (and (true-listp key)
                 (rt-import-node-uses-native-names-p node reversed-key imports)
                 (boymoo::trie-get key node))
            (member-symbol-name (coerce (revappend reversed-key key) 'string)
                                imports))
   :rule-classes nil
   :hints (("Goal" :induct (rt-import-lookup-induction key node reversed-key)
            :in-theory (disable rt-import-children-use-native-names-p)
            :expand ((rt-import-node-uses-native-names-p node reversed-key imports))))))

(defthm rt-current-import-index-agrees-for-name
  (implies (and (stringp name) (rt-current-package-imports-agree-p pkg pkgs))
           (equal (boymoo::trie-get
                   (coerce name 'list)
                   (boymoo::prec-trie (boymoo::trie-get (coerce pkg 'list) pkgs)))
                  (rt-native-import-value name (pkg-imports pkg))))
  :rule-classes nil
  :hints (("Goal"
           :cases ((member-symbol-name name (pkg-imports pkg)))
           :use ((:instance rt-import-index-hit-is-native-name
                            (key (coerce name 'list)) (reversed-key nil)
                            (node (boymoo::prec-trie
                                   (boymoo::trie-get (coerce pkg 'list) pkgs)))
                            (imports (pkg-imports pkg)))
                 (:instance rt-covered-native-import-value
                            (index (boymoo::prec-trie
                                    (boymoo::trie-get (coerce pkg 'list) pkgs)))
                            (imports (pkg-imports pkg))))
           :in-theory (e/d (rt-current-package-imports-agree-p rt-native-import-value)
                           (boymoo::trie-get rt-import-node-uses-native-names-p
                            rt-import-index-covers-native-p))
           :do-not-induct t)))

; A single bare name needs only the lookup that the reader will use.
(defund rt-bare-symbol-resolves-p (pkg x pkgs)
  (let* ((record (boymoo::trie-get (coerce pkg 'list) pkgs))
         (import (boymoo::trie-get (coerce (symbol-name x) 'list)
                                   (boymoo::prec-trie record))))
    (and record
         (if import
             (equal (car import) (rt-datum-form x))
           (equal pkg (symbol-package-name x))))))

(local
 (defthm rt-lex-bare-of-native-symbol
   (implies (and (stringp pkg) (symbolp x)
                 (rt-bare-symbol-resolves-p pkg x pkgs))
            (let ((name (coerce (symbol-name x) 'list)))
              (equal (boymoo::lex-bare (list* name (rt-part-text name) rest)
                                       pkgs (rt-current-package pkg))
                     (cons (rt-datum-form x) rest))))
   :hints (("Goal" :in-theory (e/d (rt-bare-symbol-resolves-p rt-current-package
                                   rt-reader-symbol rt-symbol-text)
                                  (boymoo::trie-get))))))

(defthm rt-lex-atom-of-bare-symbol
  (implies (and (stringp pkg) (symbolp x)
                (rt-bare-symbol-resolves-p pkg x pkgs)
                (bm-bare-name-p (coerce (symbol-name x) 'list))
                (rt-atom-boundary-p rest))
           (equal (boymoo::lex-atom
                   (append (rt-part-text (coerce (symbol-name x) 'list)) rest)
                   pkgs (rt-current-package pkg))
                  (cons (rt-datum-form x) rest)))
  :hints (("Goal"
           :use ((:instance rt-lex-atom-of-bare-part
                            (name (coerce (symbol-name x) 'list))
                            (cur (rt-current-package pkg)))
                 rt-lex-bare-of-native-symbol)
           :in-theory (e/d (rt-atom-boundary-p rt-plain-char-p)
                           (bm-bare-name-p rt-bare-name-selects-readable-text
                            boymoo::lex-bare rt-datum-form
                            rt-lex-atom-of-bare-part rt-lex-bare-of-native-symbol))
           :do-not-induct t)))

(local
 (defthm rt-selected-bare-symbol-resolves-with-native-imports
   (implies (and (rt-visible-current-package-p pkg pkgs)
                 (rt-current-package-imports-agree-p pkg pkgs)
                 (symbolp x)
                 (bm-bare-symbol-p (pkg-witness pkg) x))
            (rt-bare-symbol-resolves-p pkg x pkgs))
   :hints (("Goal"
            :use ((:instance rt-current-import-index-agrees-for-name
                             (name (symbol-name x)))
                  (:instance symbol-package-name-intern-in-package-of-symbol
                             (x (symbol-name x)) (y (pkg-witness pkg)))
                  (:instance intern-in-package-of-symbol-is-identity
                             (x (symbol-name x)) (y (pkg-witness pkg))))
            :in-theory (e/d (rt-bare-symbol-resolves-p rt-visible-current-package-p
                             rt-native-import-value)
                            (bm-bare-name-p boymoo::trie-get rt-datum-form
                             symbol-package-name-intern-in-package-of-symbol
                             intern-in-package-of-symbol-is-identity))))))

(defun rt-written-symbols-readable-in-p (pkg x pkgs)
  (cond ((consp x)
         (and (rt-written-symbols-readable-in-p pkg (car x) pkgs)
              (or (null (cdr x))
                  (rt-written-symbols-readable-in-p pkg (cdr x) pkgs))))
        ((symbolp x)
         (if (bm-bare-symbol-p (pkg-witness pkg) x)
             (rt-bare-symbol-resolves-p pkg x pkgs)
           (rt-symbol-passes-index-p (symbol-package-name x) (symbol-name x) pkgs)))
        (t t)))

(local
 (defthm rt-declared-name-passes-index
   (implies (and (rt-package-index-of-its-imports-p home pkgs)
                 (rt-declared-symbol-p home name pkgs))
            (rt-symbol-passes-index-p home name pkgs))
   :hints (("Goal" :use ((:instance rt-package-index-agrees-with-declarations
                                    (package home)))))))

(defthm rt-declarations-supply-printed-symbol-lookups
  (implies (and (rt-visible-current-package-p pkg pkgs)
                (rt-current-package-imports-agree-p pkg pkgs)
                (rt-declarations-cover-written-symbols-p x pkgs))
           (rt-written-symbols-readable-in-p pkg x pkgs))
  :rule-classes nil
  :hints (("Goal" :induct (rt-written-symbols-readable-in-p pkg x pkgs)
           :in-theory (disable bm-bare-symbol-p rt-declared-symbol-p
                               rt-package-index-of-its-imports-p))))
