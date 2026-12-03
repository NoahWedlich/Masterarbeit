;; General simplification engine

;; 1. Data storage and management

;; A generic equivalence relation on a type is of the form
;; (eqv tau refl sym trans), where:
;;    - eqv is a predicate of arity (tau, tau)
;;    - tau is the type over which the equivalence relation is defined
;;    - refl is the name of a theorem or global assumption
;;      for the formula "all tau(eqv tau tau)"
;;    - sym is the name of a theorem or global assumption
;;      for the formula "all tau0,tau1(eqv tau0 tau1 -> eqv tau1 tau0)"
;;    - trans is the name of a theorem or global assumption
;;      for the formula "all tau0,tau1,tau2(
;;          eqv tau0 tau1 -> eqv tau1 tau2 -> eqv tau0 tau2)"

(define EQUIVALENCES '())

(define (ensure-possible-equivalence eqv)
    (cond
        ((term? eqv)
            
        )
    )
)

(define (equivalence-as-predicate eqv lhs rhs)
    (if (term? eqv)
        (make-atomic-formula
            (mk-term-in-app-form eqv lhs rhs))
        (make-predicate-formula eqv lhs rhs)
    )
)

(define (valid-reflexivity-formula? eqv refl)
    (if (not (all-form? refl)) #f
        (let* (
            (vars (all-form-to-vars refl))
            (formula (all-form-to-final-kernel refl))
        ) (if (not (= (length vars) 1)) #f
            (let* (
                (var (car vars))
                (term (make-term-in-var-form var))
                (equality (equivalence-as-predicate eqv term term))
            ) (if (imp-form? formula)
                (equal? equality (imp-form-to-final-conclusion formula))
                (equal? equality formula)
            ))
        ))
    )
)

(define (valid-symmetry-formula? eqv sym)
    (if (not (all-form? sym)) #f
        (let* (
            (vars (all-form-to-vars sym))
            (formula (all-form-to-final-kernel sym))
        ) (if (not (= (length vars) 2)) #f
            (let* (
                (var0 (car vars))
                (var1 (cadr vars))
                (term0 (make-term-in-var-form var0))
                (term1 (make-term-in-var-form var1))
                (equality0 (equivalence-as-predicate eqv term0 term1))
                (equality1 (equivalence-as-predicate eqv term1 term0))
            ) (if (not (imp-form? formula)) #f
                (let* (
                    (prems (imp-form-to-premises formula))
                    (conclusion (imp-form-to-final-conclusion formula))
                ) (and
                    (member equality0 prems)
                    (equal? equality1 conclusion)
                ))
            ))
        ))
    )
)

(define (valid-transitivity-formula? eqv trans)
    (if (not (all-form? trans)) #f
        (let* (
            (vars (all-form-to-vars trans))
            (formula (all-form-to-final-kernel trans))
        ) (if (not (= (length vars) 3)) #f
            (let* (
                (var0 (car vars))
                (var1 (cadr vars))
                (var2 (caddr vars))
                (term0 (make-term-in-var-form var0))
                (term1 (make-term-in-var-form var1))
                (term2 (make-term-in-var-form var2))
                (equality0 (equivalence-as-predicate eqv term0 term1))
                (equality1 (equivalence-as-predicate eqv term1 term2))
                (equality2 (equivalence-as-predicate eqv term0 term2))
            ) (if (not (imp-form? formula)) #f
                (let* (
                    (prems (imp-form-to-premises formula))
                    (conclusion (imp-form-to-final-conclusion formula))
                ) (and
                    (member equality0 prems)
                    (member equality1 prems)
                    (equal? equality2 conclusion)
                ))
            ))
        ))
    )
)

(define (thm-or-ass-to-formula name)
    (let ((info (assoc name (append THEOREMS GLOBAL-ASSUMPTIONS))))
        (if info (aconst-to-formula (cadr info))
            (apply myerror "thm-or-ass-to-formula" name "not found")
        )
    )
)

;; Add an equivalence relation. Eqv should be a binary predicate 
;; and refl, sym, trans are the names of theorems or global assumptions
;; stating the properties of an equivalence relation
(define (add-equivalence eqv refl sym trans)
    (let* (
        (arity (predicate-to-arity eqv))
        (types (arity-to-types arity))
    ) (if (not (= (length types) 2))
        (apply myerror "make-equivalence" eqv
            "should be a binary predicate")
    ) (let* (
        (tau0 (car types))
        (tau1 (cadr types))
        (types-equal (equal? tau0 tau1))
        (refl-valid
            (valid-reflexivity-formula? eqv (thm-or-ass-to-formula refl)))
        (sym-valid
            (valid-symmetry-formula? eqv (thm-or-ass-to-formula sym)))
        (trans-valid
            (valid-transitivity-formula? eqv (thm-or-ass-to-formula trans)))
    ) (cond
        ((not types-equal)
            (apply myerror "make-equivalence" eqv
                "should be a binary predicate on the same type"))
        ((not refl-valid)
            (apply myerror "make-equivalence" eqv
                "reflexivity formula is not valid"))
        ((not sym-valid)
            (apply myerror "make-equivalence" eqv
                "symmetry formula is not valid"))
        ((not trans-valid)
            (apply myerror "make-equivalence" eqv
                "transitivity formula is not valid"))
        (else (set! EQUIVALENCES
            (cons (eqv tau0 refl sym trans) EQUIVALENCES)))
    ))
))