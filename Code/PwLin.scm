(load "minlog/init.scm")

(set! COMMENT-FLAG #f)
(libload "nat.scm")
(libload "list.scm")
(libload "pos.scm")
(libload "int.scm")
(libload "rat.scm")
(libload "rea.scm")
(set! COMMENT-FLAG #t)

; Piecewise Linear Functions are defined by an algebra
;     pwlin:
;       - Start: rat -> pwlin
;       - Ext: pwlin -> rat -> rat -> pwlin
; Start is the zero function, but stores where a following
; segment would start. Ext extends a function by adding
; a new segment.

(add-algs "pwlin"
    '("rat=>pwlin" "Start")
    '("pwlin=>rat=>rat=>pwlin" "Ext"))
    
(add-var-name "f" "g" "h" (py "pwlin"))

; We will only work with total piecewise linear functions

(add-totality "pwlin")

;; PwlinTotalVar
(set-goal "all f TotalPwlin f")
(use "AllTotalIntro")
(assume "f^" "TF")
(use "TF")
(save "PwlinTotalVar")

; From any total piecewise linear function, we can extract the
; upper bound of its support, i.e. the last x-value up to
; which an explicit segment was defined.

(add-program-constant "PwlinSuppUB" (py "pwlin => rat"))
(add-computation-rules
    "PwlinSuppUB (Start a)" "a"
    "PwlinSuppUB (Ext f a b)" "a max PwlinSuppUB f")
    
;; PwlinSuppUBTotal
(set-totality-goal "PwlinSuppUB")
(fold-alltotal)
(ind)
(assume "a")
(use "RatTotalVar")
(assume "f" "IH" "a" "b")
(use "RatMaxTotal")
(use "RatTotalVar")
(use "IH")
(save "PwlinSuppUBTotal")

;; PwlinExtSuppUBLe
(set-goal "all f,a,b((PwlinSuppUB f <= PwlinSuppUB (Ext f a b)))")
(assume "f" "a" "b")
(ng #t)
(use "RatMaxUB2")
(save "PwlinExtSuppUBLe")

; We can also determine the value of the function at the supremum of its
; support, which is the right value of the rightmost segment.

(add-program-constant "PwlinSuppUBVal" (py "pwlin => rat"))
(add-computation-rules
    "PwlinSuppUBVal (Start a)" "0"
    "PwlinSuppUBVal (Ext f a b)" "b")
    
;; PwlinSuppUBValTotal
(set-totality-goal "PwlinSuppUBVal")
(fold-alltotal)
(cases)
(assume "a")
(use "RatTotalVar")
(assume "f" "a" "b")
(use "RatTotalVar")
(save "PwlinSuppUBValTotal")

; Given a total piecewise linear function f, we call f ordered, if
; the x-values of its segments are strictly increasing and if the

(add-program-constant "PwlinOrdered" (py "pwlin => boole"))
(add-computation-rules
    "PwlinOrdered (Start a)" "True"
    "PwlinOrdered (Ext f a b)" "(PwlinOrdered f) andb (PwlinSuppUB f < a)")
        
;; PwlinOrderedTotal
(set-totality-goal "PwlinOrdered")
(fold-alltotal)
(ind)
(assume "a")
(use "BooleTotalVar")
(assume "f" "IH" "a0" "b0")
(use "AndConstTotal")
(use "IH")
(use "RatLtTotal")
(use "PwlinSuppUBTotal")
(use "PwlinTotalVar")
(use "RatTotalVar")
(save "PwlinOrderedTotal")

;; PwlinExtOrderedToOrdered
(set-goal "all f,a,b( (PwlinOrdered (Ext f a b)) -> (PwlinOrdered f))")
(assume "f" "a" "b" "ExtOrdered")
(ng "ExtOrdered")
(use "AndbElim0" (pt "PwlinSuppUB f<a"))
(use "ExtOrdered")
(save "PwlinExtOrderedToOrdered")

; We now say that a total piecewise linear function is valid, if it
; is ordered and its value at the supremum of its support is zero.

(add-program-constant "PwlinValid" (py "pwlin => boole"))
(add-computation-rules
    "PwlinValid f" "(PwlinOrdered f) andb (PwlinSuppUBVal f = 0)")
    
;; PwlinValidTotal
(set-totality-goal "PwlinValid")
(fold-alltotal)
(assume "f")
(use "AndConstTotal")
(use "PwlinOrderedTotal")
(use "PwlinTotalVar")
(use "RatEqTotal")
(use "PwlinSuppUBValTotal")
(use "PwlinTotalVar")
(use "RatTotalVar")
(save "PwlinValidTotal")

;; PwlinValidOrdered
(set-goal "all f( (PwlinValid f) -> (PwlinOrdered f))")
(assume "f" "fValid")
(ng "fValid")
(use "AndbElim0" (pt "PwlinSuppUBVal f=0"))
(use "fValid")
(save "PwlinValidOrdered")

;; PwlinExtValidToOrdered
(set-goal "all f,a,b( (PwlinValid (Ext f a b)) -> (PwlinOrdered f))")
(assume "f" "a" "b" "ExtValid")
(use "PwlinExtOrderedToOrdered" (pt "a") (pt "b"))
(use "PwlinValidOrdered")
(use "ExtValid")
(save "PwlinExtValidToOrdered")

; To view a piecewise linear function as an actual
; function on the reals, we first need to define its
; behavior on the rationals.

; First we define how to evaluate a single segment:
;    SegmSlope(a0,b0,a1,b1) := (b1 - b0) / (a1 - a0)
;    SegmEval(a0,b0,a1,b1,c) := b0 + (c - a0) * SegmSlope(a0,b0,a1,b1)

; We also define a helper for checking if the rational
; is in the domain of the rightmost segment:
;    PwlinInRMSegm(f, a, c) := (a <= c andb c < PwlinSuppUB f)

; Given a rational c, we then define the evaluation of a
; piecewise linear function f at c as follows:
;     (Start a)(c) := 0
;     (Ext f a b) := {
;       SegmEval(PwlinSuppUB f, PwlinSuppUBVal f, a, b, c) if PwlinInRMSegm(f, a, c)
;       f(c)                                               otherwise
;     }

(add-program-constant "SegmSlope" (py "rat => rat => rat => rat => rat"))
(add-computation-rules
    "SegmSlope a0 b0 a1 b1" "(b1 - b0) / (a1 - a0)")
    
;; SegmSlopeTotal
(set-totality-goal "SegmSlope")
(fold-alltotal)
(assume "a0")
(fold-alltotal)
(assume "b0")
(fold-alltotal)
(assume "a1")
(fold-alltotal)
(assume "b1")
(use "RatTotalVar")
(save "SegmSlopeTotal")

(add-program-constant "SegmEval" (py "rat => rat => rat => rat => rat => rat"))
(add-computation-rules
    "SegmEval a0 b0 a1 b1 c" "b0 + (c - a0) * (SegmSlope a0 b0 a1 b1)")
    
;; SegmEvalTotal
(set-totality-goal "SegmEval")
(fold-alltotal)
(assume "a0")
(fold-alltotal)
(assume "b0")
(fold-alltotal)
(assume "a1")
(fold-alltotal)
(assume "b1")
(fold-alltotal)
(assume "c")
(use "RatTotalVar")
(save "SegmEvalTotal")

;; SegmEvalLB
(set-goal "all a0,b0,a1,b1( (SegmEval a0 b0 a1 b1 a0) == b0)")
(assume "a0" "b0" "a1" "b1")
(ng)
(simprat (pf "(a0+ ~a0)==0"))
(simprat "RatTimesZeroL")
(simprat "RatTimesZeroL")
(use "Truth")
(use "Truth")
(save "SegmEvalLB")

;; SegmEvalUB
(set-goal "all a0,b0,a1,b1( (a0 == a1 -> F) -> (SegmEval a0 b0 a1 b1 a1) == b1)")
(assume "a0" "b0" "a1" "b1" "a0!=a1")
(ng)
(simp "RatTimesComm")
(simp "RatTimesAssoc")
(simprat (pf "RatUDiv(a1+ ~a0)*(a1+ ~a0) == 1"))
(ng)
(simp "RatPlusComm")
(ng)
(simp "RatPlusComm")
(ng)
(use "RatEqvPlusMinus")
(simp "RatTimesComm")
(use "RatTimesUDivR")
(use "RatNotZeroToZeroLtAbs")
(assume "a1-a0=0")
(use "a0!=a1")
(simprat (pf "a0 == a0 + 0"))
(simprat "<-" "a1-a0=0")
(simp "RatPlusComm")
(use "RatEqvPlusMinus")
(use "Truth")
(save "SegmEvalUB")

(add-program-constant "PwlinInRMSegm" (py "pwlin => rat => rat => boole"))
(add-computation-rules
    "PwlinInRMSegm f a c" "(PwlinSuppUB f <= c) andb (c <= a)")
    
;; PwlinInRMSegmTotal
(set-totality-goal "PwlinInRMSegm")
(fold-alltotal)
(assume "f")
(fold-alltotal)
(assume "a")
(fold-alltotal)
(assume "c")
(use "BooleTotalVar")
(save "PwlinInRMSegmTotal")

(add-program-constant "PwlinEvalRat" (py "pwlin => rat => rat"))
(add-computation-rules
    "PwlinEvalRat (Start a) c" "0"
    "PwlinEvalRat (Ext f a b) c"
        "[if (PwlinInRMSegm f a c)
            (SegmEval (PwlinSuppUB f) (PwlinSuppUBVal f) a b c)
            (PwlinEvalRat f c)]")
            
;; PwlinEvalRatTotal
(set-totality-goal "PwlinEvalRat")
(fold-alltotal)
(assume "f")
(fold-alltotal)
(assume "c")
(ind (pt "f"))
(assume "a")
(use "RatTotalVar")
(assume "g" "IH" "a" "b")
(use "BooleIfTotal")
(use "BooleTotalVar")
(use "RatTotalVar")
(use "IH")
(save "PwlinEvalRatTotal")

;; RatLeToNotLt (External)
(set-goal "all a,b( (a <= b) -> (b < a) -> F)")
(assume "a" "b" "a<=b" "b<a")
(assert (pf "a<a"))
(use "RatLeLtTrans" (pt "b"))
(use "a<=b")
(use "b<a")
(assume "Absurd")
(use "Absurd")
(save "RatLeToNotLt")

;; PwlinEvalRatSuppLtZero
(set-goal "all f,c( (PwlinSuppUB f < c) -> (PwlinEvalRat f c = 0))")
(ind)
(assume "a" "c" "cSuppUB")
(use "Truth")
(assume "f" "IH" "a1" "b1" "c" "cSuppUB")
(simp "PwlinEvalRat1CompRule")
(simp (pf "(PwlinInRMSegm f a1 c) -> F"))
(ng #t)
(use "IH")
(use "RatLeLtTrans" (pt "PwlinSuppUB (Ext f a1 b1)"))
(use "PwlinExtSuppUBLe")
(use "cSuppUB")
(ng #t)
(assume "Absurd")
(ng "cSuppUB")
(use "RatLeToNotLt" (pt "c") (pt "a1"))
(use "AndbElim1" (pt "PwlinSuppUB f <= c"))
(use "Absurd")
(use "RatLeLtTrans" (pt "a1 max PwlinSuppUB f"))
(use "RatMaxUB1")
(use "cSuppUB")
(save "PwlinEvalRatSuppLtZero")

;; RatEqvRefl (External)
(set-goal "all a,b(a=b -> a==b)")
(assume "a" "b" "a=b")
(simp "a=b")
(use "Truth")
(save "RatEqvRefl")

;; PwlinOrderedEvalRatSuppUBSuppUBVal
(set-goal "all f( PwlinOrdered f ->
    PwlinEvalRat f (PwlinSuppUB f) == PwlinSuppUBVal f)")
(cases)
(assume "a" "fOrd")
(use "Truth")
(assume "f" "a" "b" "ExtOrd")
(assert "PwlinSuppUB f < a")
(ng "ExtOrd")
(use "AndbElim1" (pt "PwlinOrdered f"))
(use "ExtOrd")
(assume "PwlinSuppUB f<a")
(simp "PwlinEvalRat1CompRule")
(simp (pf "PwlinInRMSegm f a (PwlinSuppUB(Ext f a b))"))
(simp "PwlinSuppUB1CompRule")
(simp "PwlinSuppUBVal1CompRule")
(simp (pf "a max PwlinSuppUB f = a"))
(use "SegmEvalUB")
(assume "PwlinSuppUB f==a")
(use "RatLeToNotLt" (pt "a") (pt "PwlinSuppUB f"))
(use "RatLeRefl")
(use "RatEqvSym")
(use "PwlinSuppUB f==a")
(use "PwlinSuppUB f<a")
(use "RatMaxEq1")
(use "RatLtToLe")
(use "PwlinSuppUB f<a")
(ng #t)
(split)
(use "RatMaxUB2")
(use "RatLeRefl")
(use "RatEqvRefl")
(use "RatMaxEq1")
(use "RatLtToLe")
(use "PwlinSuppUB f<a")
(save "PwlinOrderedEvalRatSuppUBSuppUBVal")

;; PwlinEvalRatExtLt
(set-goal "all f,a,b,c(
    c<PwlinSuppUB f -> PwlinEvalRat (Ext f a b) c = PwlinEvalRat f c)")
(assume "f" "a" "b" "c" "cUB")
(assume "c<PwlinSuppUB f")
(simp "PwlinEvalRat1CompRule")
(simp (pf "(PwlinInRMSegm f a c) -> F"))
(use "Truth")
(ng #t)
(assume "Absurd")
(use "RatLeToNotLt" (pt "PwlinSuppUB f") (pt "c"))
(use "AndbElim0" (pt "c<=a"))
(use "Absurd")
(use "cUB")
(save "PwlinEvalRatExtLt")

;; PwlinOrderedEvalRatExtLe
(set-goal "all f,a,b,c(
    PwlinOrdered (Ext f a b) -> c <= PwlinSuppUB f ->
        PwlinEvalRat (Ext f a b) c = PwlinEvalRat f c)")
(assume "f" "a" "b" "c" "ExtOrd" "c<=PwlinSuppUB f")
(cases (pt "c<PwlinSuppUB f"))
(strip)
(assert "PwlinSuppUB f<=c")
(use "RatNotLtToLe")
(use 2) (drop 2)
(assume "PwlinSuppUB f<=c")
(assert "PwlinSuppUB f==c")
(use "RatLeAntiSym")
(use "PwlinSuppUB f<=c")
(use "cUB")
(assume "PwlinSuppUB f==c")

; To evaluate a piecewise linear function at a real number, and get
; a real number as a result, we need to explicity prove the continuity
; of it. For this, we need to first show that any valid piecewise
; linear function is Lipschitz-continuous.

;; SegmLipschitz
(set-goal "all a0,b0,a1,b1,c0,c1(
    abs ((SegmEval a0 b0 a1 b1 c0) - (SegmEval a0 b0 a1 b1 c1))
        <= abs (SegmSlope a0 b0 a1 b1) * abs (c0 - c1))")
(assume "a0" "b0" "a1" "b1" "c0" "c1")
(simp "SegmEval0CompRule")
(simp "SegmEval0CompRule")
(def "d" "SegmSlope a0 b0 a1 b1")
(simp "<-" "dDef")
(use "RatLeRefl")
(use "RatEqvTrans" (pt "abs((c0 - c1) * d)"))
(use "RatAbsCompat")
(use "RatEqvTrans" (pt "b0+(c0-a0)*d-b0-(c1-a0)*d"))
(use "Truth")
(use "RatEqvTrans" (pt "(b0+ ~b0)+((c0-a0)*d-(c1-a0)*d)"))
(ng #t)
(simp "<-" "RatPlusAssoc")
(simp "<-" "RatPlusAssoc")
(use "RatPlusCompat")
(use "Truth")
(use "RatEqvRefl")
(use "RatPlusComm")
(simp "RatPlusComm")
(simprat (pf "b0+ ~b0 == 0"))
(ng #t)
(simprat (pf "~((c1+ ~a0)*d) == ~(c1+ ~a0)*d"))
(ng #t)
(simprat (pf "(c0+ ~a0)*d+(~c1+a0)*d == (c0+ ~a0 + ~c1 + a0)*d"))
(ng #t)
(simprat "RatEqvPlusMinusPlus")
(use "Truth")
(simprat "<-" "RatTimesPlusDistrLeft")
(use "Truth")
(use "RatEqvRefl")
(simp "RatTimes4RewRule")
(use "Truth")
(use "Truth")
(simp "RatTimesComm")
(use "RatEqvRefl")
(use "RatAbsTimes")
(save "SegmLipschitz")

; The Lipschitz constant of a piecewise linear function is given
; by the maximum of the Lipschitz constants of its segments, which
; are each given by the absolute value of their slopes.

(add-program-constant "PwlinLipC" (py "pwlin => rat"))
(add-computation-rules
    "PwlinLipC (Start a)" "0"
    "PwlinLipC (Ext f a b)"
        "PwlinLipC f max
            abs (SegmSlope (PwlinSuppUB f) (PwlinSuppUBVal f) a b)")
            
;; PwlinLipCTotal
(set-totality-goal "PwlinLipC")
(fold-alltotal)
(ind)
(assume "a")
(ng #t)
(use "RatTotalVar")
(assume "f" "IH" "a" "b")
(ng #t)
(use "RatMaxTotal")
(use "IH")
(use "RatTotalVar")
(save "PwlinLipCTotal")

;; PwlinLipCExtLe
(set-goal "all f,a,b( PwlinLipC f <= PwlinLipC (Ext f a b))")
(assume "f" "a" "b")
(simp "PwlinLipC1CompRule")
(use "RatMaxUB1")
(save "PwlinLipCExtLe")

; We now move to prove Lipschitz continuity of entire piecewise linear
; functions. For this, we first prove it for all a,b that are smaller
; than the upper bound of the function's support. This holds true for
; all ordered piecewise linear functions, not only valid ones.

;; PwlinLipschitzAux0
(set-goal "all d0,d1( d0 <= d1 -> all f((PwlinOrdered f) ->
    d0 < (PwlinSuppUB f) -> d1 < (PwlinSuppUB f) ->
        abs ((PwlinEvalRat f d0) - (PwlinEvalRat f d1)) <=
            (PwlinLipC f) * abs (d0 - d1)))")
(assume "d0" "d1" "d0<=d1")
(ind)
(assume "a" "fOrd" "d0UB" "d1UB")
(use "RatLeRefl")
(ng #t)
(use "RatEqvSym")
(use "RatTimesZeroL")
(assume "f" "IH" "a" "b" "ExtOrd" "d0UB" "d1UB")
(cases (pt "d0 <= PwlinSuppUB f"))
(assume "d0<=PwlinSuppUB f")
(cases (pt "d1<=PwlinSuppUB f"))
(assume "d1<=PwlinSuppUB f")
(simp "PwlinEvalRatExtLe")
(simp "PwlinEvalRatExtLe")
(use "RatLeTrans" (pt "PwlinLipC f * abs (d0 - d1)"))
(use "IH")
(use "PwlinExtOrderedToOrdered" (pt "a") (pt "b"))
(use "ExtOrd")
(use "d0<PwlinSuppUB f")
(use "d1<PwlinSuppUB f")
(use "RatLeMonTimes")
(use "Truth")
(use "PwlinLipCExtLe")
(use "d1<PwlinSuppUB f")
(use "d0<PwlinSuppUB f")
(strip)
(assert "PwlinSuppUB f<=d1")
(use "RatNotLtToLe")
(use 7) (drop 7)
(assume "PwlinSuppUB f<=d1")