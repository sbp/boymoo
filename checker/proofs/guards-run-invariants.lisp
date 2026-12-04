(in-package "BOYMOO")

(include-book "guards-admission")

(local
 (in-theory (disable guard-world-p guard-sized-clause-p guard-definition-list-p
                     add-facts add-definitions add-constraint enable-fns
                     count-one put-entry unit-fact new-name-p def-arities
                     terms-p term-p witness-obligations witnesses-p measures-p
                     termination-obligations pending-name cg-reader-stack-is-list)))

(defthm cg-finish-keeps-world
  (implies (and (guard-world-p w) (guard-pending-p p))
           (guard-world-p (finish p w))))

(defthm cg-give-statement-keeps-world
  (implies (and (guard-world-p w) (guard-pending-p p))
           (guard-world-p (give-statement p w)))
  :hints (("Goal" :in-theory (disable finish))))

(local
 (defthm cg-start-proofs-keeps-state
   (implies (and (guard-world-p w)
                 (guard-pending-p p)
                 (true-listp goals)
                 (guard-proof-context-p back))
            (let ((r (start-proofs goals p back w)))
              (and (guard-proof-context-p (car r))
                   (guard-world-p (cdr r)))))))

(local
 (in-theory (disable finish give-statement start-proofs)))

(local
 (defthm cg-measure-entry-keeps-state
   (implies (and (guard-world-p w)
                 (guard-pending-p p)
                 (equal (car p) :define)
                 (guard-proof-context-p back)
                 (not (stringp (measure-entry data p back w))))
            (let ((r (measure-entry data p back w)))
              (and (guard-proof-context-p (car r))
                   (guard-world-p (cdr r)))))))

(local
 (defthm cg-witness-entry-keeps-state
   (implies (and (guard-world-p w)
                 (guard-pending-p p)
                 (guard-proof-context-p back)
                 (not (stringp (witness-entry data p back w))))
            (let ((r (witness-entry data p back w)))
              (and (guard-proof-context-p (car r))
                   (guard-world-p (cdr r)))))))

(local
 (in-theory (disable measure-entry witness-entry guard-pending-p)))

(local
 (defthm cg-pending-entry-keeps-state
   (implies (and (guard-world-p w)
                 (guard-pending-p p)
                 (guard-proof-context-p back)
                 (not (stringp (pending-entry form p back give-on-skip w))))
            (let ((r (pending-entry form p back give-on-skip w)))
              (and (guard-proof-context-p (car r))
                   (guard-world-p (cdr r)))))))

(local
 (defthm cg-lemma-head-keeps-state
   (implies (and (guard-world-p w)
                 (guard-pending-p p)
                 (true-listp data)
                 (not (stringp (lemma-head data p w))))
            (let ((r (lemma-head data p w)))
              (and (guard-proof-context-p (car r))
                   (guard-world-p (cdr r)))))
   :hints (("Goal" :in-theory (enable guard-pending-p)))))

(local
 (defthm cg-entry-head-keeps-state
   (implies (and (guard-world-p w)
                 (guard-pending-p p)
                 (true-listp form)
                 (not (stringp (entry-head form p library w))))
            (let ((r (entry-head form p library w)))
              (and (guard-proof-context-p (car r))
                   (guard-world-p (cdr r)))))
   :hints (("Goal" :in-theory (disable prepare-statement lemma-head pending-entry)))))

(local
 (defthm cg-check-step-total-size
   (implies (and (proof-clauses-p steps) (guard-world-p w))
            (integerp (sum (cdr (check-step word data steps count room w)))))
   :hints (("Goal" :use ((:instance cg-size-list-sum
                                   (xs (cdr (check-step word data steps count room w)))))
            :in-theory (disable check-step cg-size-list-sum sum)))
   :rule-classes :type-prescription))

(local
 (defthm cg-proof-step-keeps-state
   (implies (and (guard-world-p w)
                 (guard-proof-context-p ctx)
                 (equal (car ctx) :proof)
                 (not (stringp (proof-step form ctx w))))
            (let ((r (proof-step form ctx w)))
              (and (guard-proof-context-p (car r))
                   (guard-world-p (cdr r)))))
   :hints (("Goal" :in-theory (disable check-step sum member-p)))))

(defthm cg-proof-form-keeps-state
  (implies (and (guard-world-p w)
                (guard-proof-context-p ctx)
                (consp ctx)
                (true-listp form)
                (not (stringp (proof-form form ctx library w))))
           (let ((r (proof-form form ctx library w)))
             (and (guard-proof-context-p (car r))
                  (guard-world-p (cdr r)))))
  :hints (("Goal" :expand ((guard-proof-context-p ctx))
           :in-theory (disable proof-step entry-head pending-entry))))

(local
 (defthm cg-context-is-cons
   (implies (and (guard-proof-context-p ctx) ctx)
            (consp ctx))
   :rule-classes :forward-chaining))

(local
 (defthm cg-empty-context
   (guard-proof-context-p nil)))

(local
 (defthm cg-entry-context
   (implies (guard-pending-p p)
            (guard-proof-context-p (list :entry p)))))

(local
 (defthm cg-rejection-is-rejected
   (rejected-p (rejection input n reason))))

(defthm cg-run-keeps-world
  (implies (and (guard-world-p w)
                (guard-proof-context-p ctx)
                (not (rejected-p (run sforms sn scur pforms pn pcur ctx input w))))
           (guard-world-p (run sforms sn scur pforms pn pcur ctx input w)))
  :hints (("Goal" :induct (run sforms sn scur pforms pn pcur ctx input w)
           :in-theory (disable prepare-statement next-form forms-remain-p proof-form
                               next-core-form core-forms-remain-p core-event-data
                               guard-proof-context-p rejected-p rejection))))
