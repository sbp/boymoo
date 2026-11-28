(in-package "BOYMOO")

(include-book "guards-run-invariants")

(local
 (in-theory (disable guard-world-p trie-get name-entry put-entry count-one
                     declare-package guard-sized-clause-p size)))

(verify-guards ground-form
  :hints (("Goal" :in-theory (disable package-rule-name
                                     symbol-names import-trie set-acl2 set-sfacts
                                     set-specials specials-trie))))

(verify-guards load-ground
  :hints (("Goal" :in-theory (disable next-form forms-remain-p ground-form
                                     guard-ground-form-p))))

(defthm cg-ground-loader-keeps-world
  (implies (and (guard-world-p w) (not (equal (load-ground forms cur w) :bad)))
           (guard-world-p (load-ground forms cur w)))
  :hints (("Goal" :induct (load-ground forms cur w)
           :in-theory (disable next-form forms-remain-p ground-form
                               guard-ground-form-p))))

(local
 (defthm cg-function-pairs-are-list
   (implies (guard-function-arities-p fns) (true-listp fns))))

(local
 (defthm cg-function-pairs-head
   (implies (and (guard-function-arities-p fns) (not (consp (car fns))))
            (equal (car fns) nil))
   :hints (("Goal" :expand ((guard-function-arities-p fns))))))

(verify-guards finish
  :hints (("Goal" :in-theory (disable add-facts add-definitions add-constraint
                                     formula-names formula-terms unit-fact
                                     guard-definition-list-p))))

(local
 (defthm cg-pending-is-list
   (implies (guard-pending-p p) (true-listp p))
   :rule-classes :forward-chaining))

(verify-guards give-statement
  :hints (("Goal" :in-theory (disable finish guard-pending-p))))

(verify-guards admit
  :hints (("Goal" :in-theory (disable prepare-statement give-statement guard-pending-p))))

(local
 (defthm cg-measures-are-list
   (implies (measures-p measures defs w) (true-listp measures))
   :hints (("Goal" :induct (measures-p measures defs w)
            :in-theory (disable term-p defs-shape-p)))))

(verify-guards measure-entry
  :hints (("Goal" :in-theory (disable measures-p termination-obligations
                                     pending-name def-arities enable-fns
                                     guard-definition-list-p))))

(verify-guards witness-entry
  :hints (("Goal" :in-theory (disable pending-name witnesses-p witness-obligations
                                     formula-terms formula-names def-names))))

(verify-guards pending-entry
  :hints (("Goal" :in-theory (disable finish give-statement measure-entry witness-entry
                                     pending-name guard-definition-list-p))))

(verify-guards lemma-head
  :hints (("Goal" :in-theory (disable term-p terms-p new-name-p))))

(verify-guards entry-head
  :hints (("Goal" :in-theory (disable prepare-statement pending-entry lemma-head))))

(local
 (defthm cg-proof-context-spine
   (implies (guard-proof-context-p ctx)
            (true-listp ctx))
   :rule-classes :forward-chaining))

(verify-guards proof-step
  :hints (("Goal" :in-theory (disable check-step sum finish start-proofs member-p))))

(verify-guards proof-form
  :hints (("Goal" :expand ((guard-proof-context-p ctx))
           :in-theory (disable proof-step entry-head pending-entry))))

(local
 (defthm cg-entry-context-shape
   (implies (guard-pending-p p)
            (guard-proof-context-p (list :entry p)))))

(verify-guards run
  :hints (("Goal" :in-theory (disable prepare-statement next-form forms-remain-p proof-form
                                     give-statement guard-proof-context-p))))

(verify-guards check-library)

(local
 (defthm cg-world-is-not-rejection
   (implies (guard-world-p w)
            (not (rejected-p w)))
   :hints (("Goal" :expand ((guard-world-p w))
            :cases ((equal (car w) :rejected))))))

(local
 (defthm cg-rejection-record
   (implies (stringp input)
            (let ((r (rejection input n reason)))
              (and (rejected-p r)
                   (true-listp r)
                   (stringp (cadr r)))))))

(local
 (defthm cg-run-rejection-record
   (implies (and (guard-world-p w) (guard-proof-context-p ctx)
                 (rejected-p (run sforms sn scur pforms pn pcur ctx input w)))
            (let ((r (run sforms sn scur pforms pn pcur ctx input w)))
              (and (true-listp r)
                   (stringp (cadr r)))))
   :hints (("Goal" :induct (run sforms sn scur pforms pn pcur ctx input w)
            :in-theory (disable prepare-statement next-form forms-remain-p proof-form give-statement
                                guard-proof-context-p rejected-p rejection)))))

(local
 (defthm cg-world-counts-are-list
   (implies (guard-world-p w) (true-listp (w-counts w)))))

(local (in-theory (disable (:executable-counterpart initial-world))))

(verify-guards check-four
  :hints (("Goal" :in-theory (disable load-ground text-forms initial-world
                                     run rejected-p rejection-verdict verdict))))

(verify-guards check)
