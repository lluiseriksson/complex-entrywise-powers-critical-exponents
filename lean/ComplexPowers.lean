/-!
Formal verification (Lean 4.36.0, Init-only) of the exact algebraic, arithmetic,
combinatorial, and polynomial-identity cores for:
  "Exact Linear Lower Bounds, Master Peeling Positivity, and Low-Order Resolution
   for Complex Entrywise Power Preservers" (Lluis Eriksson, 2026).

Scope:
  All theorems below are proved strictly from Lean 4 `Init` (no Mathlib, no `sorry`,
  no `admit`, no `native_decide`; standard axioms subset of `{propext, Quot.sound}`).
  Analytic steps (complex differentiation, integral peeling, continuity at boundary,
  Grace-Walsh-Szego coincidence) are proved in the manuscript and checked separately
  in `verify/verify_zero_float.py` and `verify/hp_check.py`.
-/

namespace ComplexPowers

/-! ## 0. Constructive Integer Polynomial Reflection (Zero Classical.choice) -/

/-- Univariate integer polynomials represented as coefficient lists `[c0, c1, ...]`. -/
abbrev UPoly := List Int

def uEval (p : UPoly) (x : Int) : Int :=
  match p with
  | [] => 0
  | c :: rest => c + x * uEval rest x

def uAdd : UPoly → UPoly → UPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => Int.add a b :: uAdd p q

def uScale (c : Int) : UPoly → UPoly
  | [] => []
  | a :: p => Int.mul c a :: uScale c p

def uMul : UPoly → UPoly → UPoly
  | [], _ => []
  | a :: p, q => uAdd (uScale a q) (0 :: uMul p q)

def uNeg : UPoly → UPoly
  | [] => []
  | a :: p => Int.neg a :: uNeg p

def uSub (p q : UPoly) : UPoly := uAdd p (uNeg q)

def uPow (p : UPoly) : Nat → UPoly
  | 0 => [1]
  | n + 1 => uMul p (uPow p n)

def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

theorem eq_zero_of_isZeroInt : ∀ {c : Int}, isZeroInt c = true → c = 0
  | Int.ofNat 0, _ => rfl

def uTrim (p : UPoly) : UPoly :=
  match p with
  | [] => []
  | c :: rest =>
    match uTrim rest with
    | [] => if isZeroInt c then [] else [c]
    | r => c :: r

theorem uEval_uAdd (p q : UPoly) (x : Int) :
    uEval (uAdd p q) x = uEval p x + uEval q x := by
  induction p generalizing q with
  | nil => simp [uAdd, uEval]
  | cons a p ih =>
    cases q with
    | nil => simp [uAdd, uEval]
    | cons b q =>
      change (a + b) + x * uEval (uAdd p q) x = (a + x * uEval p x) + (b + x * uEval q x)
      rw [ih, Int.mul_add]
      rw [Int.add_assoc a b, ← Int.add_assoc b (x * uEval p x), Int.add_comm b (x * uEval p x),
          Int.add_assoc (x * uEval p x) b, ← Int.add_assoc a (x * uEval p x)]

theorem uEval_uScale (c : Int) (p : UPoly) (x : Int) :
    uEval (uScale c p) x = c * uEval p x := by
  induction p with
  | nil => simp [uScale, uEval]
  | cons a p ih =>
    change c * a + x * uEval (uScale c p) x = c * (a + x * uEval p x)
    rw [ih, Int.mul_add]
    rw [← Int.mul_assoc c x, Int.mul_comm c x, Int.mul_assoc x c]

theorem uEval_uMul (p q : UPoly) (x : Int) :
    uEval (uMul p q) x = uEval p x * uEval q x := by
  induction p with
  | nil => simp [uMul, uEval]
  | cons a p ih =>
    simp only [uMul, uEval_uAdd, uEval_uScale, uEval, ih, Int.zero_add, Int.add_mul, Int.mul_assoc]

theorem uEval_uNeg (p : UPoly) (x : Int) :
    uEval (uNeg p) x = -uEval p x := by
  induction p with
  | nil => simp [uNeg, uEval]
  | cons a p ih =>
    change -a + x * uEval (uNeg p) x = -(a + x * uEval p x)
    rw [ih, Int.mul_neg, Int.neg_add]

theorem uEval_uSub (p q : UPoly) (x : Int) :
    uEval (uSub p q) x = uEval p x - uEval q x := by
  simp only [uSub, uEval_uAdd, uEval_uNeg, Int.sub_eq_add_neg]

theorem uEval_uPow (p : UPoly) (n : Nat) (x : Int) :
    uEval (uPow p n) x = (uEval p x) ^ n := by
  induction n with
  | zero => simp [uPow, uEval]
  | succ n ih =>
    rw [uPow, uEval_uMul, ih, Int.pow_succ, Int.mul_comm]

theorem uEval_uTrim (p : UPoly) (x : Int) :
    uEval (uTrim p) x = uEval p x := by
  induction p with
  | nil => rfl
  | cons c rest ih =>
    simp only [uTrim]
    cases hr : uTrim rest with
    | nil =>
      rw [hr] at ih
      simp only [uEval] at ih
      cases hc : isZeroInt c
      · simp only [Bool.false_eq_true, ↓reduceIte, uEval, ← ih, Int.mul_zero, Int.add_zero]
      · simp only [↓reduceIte, uEval]
        have hc0 : c = 0 := eq_zero_of_isZeroInt hc
        rw [hc0, ← ih, Int.mul_zero, Int.add_zero]
    | cons r rs =>
      rw [hr] at ih
      change c + x * uEval (r :: rs) x = c + x * uEval rest x
      rw [ih]

/-- Bivariate polynomials `Z[x][y]`, represented as `List UPoly`. -/
abbrev BPoly := List UPoly

def bEval (p : BPoly) (x y : Int) : Int :=
  match p with
  | [] => 0
  | c :: rest => uEval c x + y * bEval rest x y

def bAdd : BPoly → BPoly → BPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => uAdd a b :: bAdd p q

def bScale (c : UPoly) : BPoly → BPoly
  | [] => []
  | a :: p => uMul c a :: bScale c p

def bMul : BPoly → BPoly → BPoly
  | [], _ => []
  | a :: p, q => bAdd (bScale a q) ([] :: bMul p q)

def bNeg (p : BPoly) : BPoly := bScale [-1] p
def bSub (p q : BPoly) : BPoly := bAdd p (bNeg q)

def bPow (p : BPoly) : Nat → BPoly
  | 0 => [[1]]
  | n + 1 => bMul p (bPow p n)

def isNilUPoly : UPoly → Bool
  | [] => true
  | _ => false

theorem eq_nil_of_isNilUPoly : ∀ {p : UPoly}, isNilUPoly p = true → p = []
  | [], _ => rfl

def bTrim (p : BPoly) : BPoly :=
  match p with
  | [] => []
  | c :: rest =>
    let ct := uTrim c
    match bTrim rest with
    | [] => if isNilUPoly ct then [] else [ct]
    | r => ct :: r

theorem bEval_bAdd (p q : BPoly) (x y : Int) :
    bEval (bAdd p q) x y = bEval p x y + bEval q x y := by
  induction p generalizing q with
  | nil => simp [bAdd, bEval]
  | cons a p ih =>
    cases q with
    | nil => simp [bAdd, bEval]
    | cons b q =>
      simp only [bAdd, bEval, uEval_uAdd, ih, Int.mul_add]
      rw [Int.add_assoc (uEval a x) (uEval b x),
          ← Int.add_assoc (uEval b x) (y * bEval p x y),
          Int.add_comm (uEval b x) (y * bEval p x y),
          Int.add_assoc (y * bEval p x y) (uEval b x),
          ← Int.add_assoc (uEval a x) (y * bEval p x y)]

theorem bEval_bScale (c : UPoly) (p : BPoly) (x y : Int) :
    bEval (bScale c p) x y = uEval c x * bEval p x y := by
  induction p with
  | nil => simp [bScale, bEval]
  | cons a p ih =>
    simp only [bScale, bEval, uEval_uMul, ih, Int.mul_add]
    rw [← Int.mul_assoc (uEval c x) y, Int.mul_comm (uEval c x) y, Int.mul_assoc y (uEval c x)]

theorem bEval_bMul (p q : BPoly) (x y : Int) :
    bEval (bMul p q) x y = bEval p x y * bEval q x y := by
  induction p with
  | nil => simp [bMul, bEval]
  | cons a p ih =>
    simp only [bMul, bEval_bAdd, bEval_bScale, bEval, uEval, ih, Int.zero_add, Int.add_mul, Int.mul_assoc]

theorem bEval_bNeg (p : BPoly) (x y : Int) :
    bEval (bNeg p) x y = -bEval p x y := by
  simp only [bNeg, bEval_bScale, uEval, Int.mul_zero, Int.add_zero, Int.neg_mul, Int.one_mul]

theorem bEval_bSub (p q : BPoly) (x y : Int) :
    bEval (bSub p q) x y = bEval p x y - bEval q x y := by
  simp only [bSub, bEval_bAdd, bEval_bNeg, Int.sub_eq_add_neg]

theorem bEval_bPow (p : BPoly) (n : Nat) (x y : Int) :
    bEval (bPow p n) x y = (bEval p x y) ^ n := by
  induction n with
  | zero => simp [bPow, bEval, uEval]
  | succ n ih =>
    rw [bPow, bEval_bMul, ih, Int.pow_succ, Int.mul_comm]

theorem bEval_bTrim (p : BPoly) (x y : Int) :
    bEval (bTrim p) x y = bEval p x y := by
  induction p with
  | nil => rfl
  | cons c rest ih =>
    simp only [bTrim]
    cases hr : bTrim rest with
    | nil =>
      rw [hr] at ih
      simp only [bEval] at ih
      cases hc : isNilUPoly (uTrim c)
      · simp only [Bool.false_eq_true, ↓reduceIte, bEval, uEval_uTrim, ← ih, Int.mul_zero, Int.add_zero]
      · simp only [↓reduceIte, bEval]
        have hc0 : uTrim c = [] := eq_nil_of_isNilUPoly hc
        have hu : uEval c x = 0 := by rw [← uEval_uTrim c x, hc0]; rfl
        rw [hu, ← ih, Int.mul_zero, Int.add_zero]
    | cons r rs =>
      rw [hr] at ih
      change uEval (uTrim c) x + y * bEval (r :: rs) x y = uEval c x + y * bEval rest x y
      rw [uEval_uTrim, ih]

theorem uPoly_eq_zero (p : UPoly) (h : uTrim p = []) (x : Int) : uEval p x = 0 := by
  rw [← uEval_uTrim, h]; rfl

theorem bPoly_eq_zero (p : BPoly) (h : bTrim p = []) (x y : Int) : bEval p x y = 0 := by
  rw [← bEval_bTrim, h]; rfl

theorem eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have h1 : a - b + b = 0 + b := congrArg (· + b) h
  rw [Int.sub_add_cancel, Int.zero_add] at h1
  exact h1

/-! ## 1. Pythagorean Unit-Circle Identity and Lower-Bound Witnesses (Theorem 1) -/

/-- Exact Pythagorean unit-circle parameterization: `(1 - t^2)^2 + (2t)^2 = (1 + t^2)^2` for all `t : Int`. -/
theorem pythagorean_circle_id (t : Int) :
    (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 = (1 + t ^ 2) ^ 2 := by
  apply eq_of_sub_eq_zero
  let pt : UPoly := [0, 1]
  let lhs : UPoly := uAdd (uPow (uSub [1] (uPow pt 2)) 2) (uPow (uMul [2] pt) 2)
  let rhs : UPoly := uPow (uAdd [1] (uPow pt 2)) 2
  have h : uEval (uSub lhs rhs) t = 0 := uPoly_eq_zero _ rfl t
  simpa only [lhs, rhs, pt, uEval_uSub, uEval_uAdd, uEval_uPow, uEval_uMul, uEval,
              Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h

/-- Exact Gaussian-integer arithmetic helpers `(re, im) : Int × Int`. -/
def gAdd (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)
def gMul (a b : Int × Int) : Int × Int := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def gConj (a : Int × Int) : Int × Int := (a.1, -a.2)
def gNormSq (a : Int × Int) : Int := a.1 * a.1 + a.2 * a.2

/-- Exact `n = 3` (`k = 0`) Pythagorean-circle witness cleared by denominator `5`. -/
theorem pythagorean_witness_n3 :
    let v0 : Int × Int := (1, -2)
    let v1 : Int × Int := (-6, 2)
    let v2 : Int × Int := (5, 0)
    gAdd (gAdd (gConj v0) (gConj v1)) (gConj v2) = (0, 0) ∧
    gAdd (gAdd (gMul (5, 0) (gMul (gConj v0) (1, 0)))
               (gMul (5, 0) (gMul (gConj v1) (0, 1))))
         (gMul (gConj v2) (-3, 4)) = (0, 0) ∧
    gNormSq (gAdd (gAdd (gMul (5, 0) (gMul (gConj v0) (1, 0)))
                        (gMul (5, 0) (gMul (gConj v1) (0, -1))))
                  (gMul (gConj v2) (-3, -4))) = 25 * 32 := by
  decide

/-- Exact `n = 5` (`k = 1`) Pythagorean-circle witness cleared by denominator `7225 = 25 * 289`. -/
theorem pythagorean_witness_n5 :
    let v0 : Int × Int := (1, -4)
    let v1 : Int × Int := (-40, 24)
    let v2 : Int × Int := (270, -60)
    let v3 : Int × Int := (-520, 40)
    let v4 : Int × Int := (289, 0)
    let sum0 := gAdd (gAdd (gAdd (gAdd (gConj v0) (gConj v1)) (gConj v2)) (gConj v3)) (gConj v4)
    let sum1 := gAdd (gAdd (gAdd (gAdd
                  (gMul (gConj v0) (85, 0))
                  (gMul (gConj v1) (0, 85)))
                  (gMul (gConj v2) (-51, 68)))
                  (gMul (gConj v3) (-68, 51)))
                  (gMul (gConj v4) (-75, 40))
    let summ1 := gAdd (gAdd (gAdd (gAdd
                  (gMul (gConj v0) (85, 0))
                  (gMul (gConj v1) (0, -85)))
                  (gMul (gConj v2) (-51, -68)))
                  (gMul (gConj v3) (-68, -51)))
                  (gMul (gConj v4) (-75, -40))
    let sum2 := gAdd (gAdd (gAdd (gAdd
                  (gMul (gConj v0) (7225, 0))
                  (gMul (gConj v1) (-7225, 0)))
                  (gMul (gConj v2) (-2023, -6936)))
                  (gMul (gConj v3) (2023, -6936)))
                  (gMul (gConj v4) (4025, -6000))
    let summ2 := gAdd (gAdd (gAdd (gAdd
                  (gMul (gConj v0) (7225, 0))
                  (gMul (gConj v1) (-7225, 0)))
                  (gMul (gConj v2) (-2023, 6936)))
                  (gMul (gConj v3) (2023, 6936)))
                  (gMul (gConj v4) (4025, 6000))
    sum0 = (0, 0) ∧ sum1 = (0, 0) ∧ summ1 = (0, 0) ∧ sum2 = (0, 0) ∧
    25 * gNormSq summ2 = 7225 * 7225 * 36864 := by
  decide

/-! ## 2. All-Dimension Even-to-Odd Threshold Shifting and Schur Reduction (Theorem 2 & Theorem 4) -/

private theorem sub_two_ge {a b : Int} (h : a ≥ b) : a - 2 ≥ b - 2 :=
  Int.sub_le_sub_right h 2

private theorem le_of_sub_two_le {a b : Int} (h : a ≥ b) : a ≥ b - 2 :=
  Int.le_trans (Int.sub_le_self b (by decide : (0 : Int) ≤ 2)) h

private theorem add_sub_two_eq (a b : Int) : a - 2 + b = a + b - 2 := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-2) b, ← Int.add_assoc]

private theorem add_sub_two_right_eq (a b : Int) : a + (b - 2) = a + b - 2 := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]

private theorem sub_two_sub (c d : Int) : c - d - 2 = c - (d + 2) := by
  rw [Int.sub_sub]

/-- Even-to-Odd (`2k -> 2k + 1`) threshold shift in doubled coordinates `U = 2u, V = 2v`. -/
theorem even_to_odd_threshold_shift (k U V : Int)
    (hsum : U + V ≥ 4 * k - 2) (hU : U ≥ 2 * k - 2) (hV : V ≥ 2 * k - 2) :
    ((U - 2) + V ≥ 4 * k - 4 ∧ U - 2 ≥ 2 * k - 4 ∧ V ≥ 2 * k - 4) ∧
    (U + (V - 2) ≥ 4 * k - 4 ∧ U ≥ 2 * k - 4 ∧ V - 2 ≥ 2 * k - 4) := by
  have h1 : U + V - 2 ≥ 4 * k - 4 := by
    have := sub_two_ge hsum
    rwa [sub_two_sub] at this
  have hU2 : U - 2 ≥ 2 * k - 4 := by
    have := sub_two_ge hU
    rwa [sub_two_sub] at this
  have hV2 : V - 2 ≥ 2 * k - 4 := by
    have := sub_two_ge hV
    rwa [sub_two_sub] at this
  have hU0 : U ≥ 2 * k - 4 := by
    have := le_of_sub_two_le hU
    rwa [sub_two_sub] at this
  have hV0 : V ≥ 2 * k - 4 := by
    have := le_of_sub_two_le hV
    rwa [sub_two_sub] at this
  refine ⟨⟨?_, hU2, hV0⟩, ⟨?_, hU0, hV2⟩⟩
  · rw [add_sub_two_eq]; exact h1
  · rw [add_sub_two_right_eq]; exact h1

/-- Large-`v` reduction (`2k - 1 -> 2k`) in doubled coordinates `U = 2u, V = 2v`. -/
theorem odd_to_even_large_v_shift (k U V : Int)
    (hsum : U + V ≥ 4 * k - 4) (hUV : U ≥ V) (hV : V ≥ 2 * k - 2) :
    ((U - 2) + V ≥ 4 * k - 6 ∧ U - 2 ≥ 2 * k - 4 ∧ V ≥ 2 * k - 4) ∧
    (U + (V - 2) ≥ 4 * k - 6 ∧ U ≥ 2 * k - 4 ∧ V - 2 ≥ 2 * k - 4) := by
  have hU : U ≥ 2 * k - 2 := Int.le_trans hV hUV
  have h1 : U + V - 2 ≥ 4 * k - 6 := by
    have := sub_two_ge hsum
    rwa [sub_two_sub] at this
  have hU2 : U - 2 ≥ 2 * k - 4 := by
    have := sub_two_ge hU
    rwa [sub_two_sub] at this
  have hV2 : V - 2 ≥ 2 * k - 4 := by
    have := sub_two_ge hV
    rwa [sub_two_sub] at this
  have hU0 : U ≥ 2 * k - 4 := by
    have := le_of_sub_two_le hU
    rwa [sub_two_sub] at this
  have hV0 : V ≥ 2 * k - 4 := by
    have := le_of_sub_two_le hV
    rwa [sub_two_sub] at this
  refine ⟨⟨?_, hU2, hV0⟩, ⟨?_, hU0, hV2⟩⟩
  · rw [add_sub_two_eq]; exact h1
  · rw [add_sub_two_right_eq]; exact h1

/-- Schur-product strip reduction in doubled coordinates `U = 2u, V = 2v`. -/
theorem schur_beta_strip_reduction (k beta U V : Int)
    (hbeta : beta ≥ 2) (hdiff : U - V = 2 * beta) (hV : V ≥ 2 * k - 4) :
    let U0 := V + 4
    U0 + V ≥ 4 * k - 4 ∧ V ≥ 2 * k - 4 ∧ U - U0 = 2 * (beta - 2) ∧ beta - 2 ≥ 0 := by
  refine ⟨?_, hV, ?_, Int.sub_nonneg.mpr hbeta⟩
  · have h2 : (2 * k - 4) + (2 * k - 4) ≤ V + V := Int.add_le_add hV hV
    have h3 : (2 * k - 4) + (2 * k - 4) + 4 ≤ V + V + 4 := Int.add_le_add_right h2 4
    have hl : (2 * k - 4) + (2 * k - 4) + 4 = 4 * k - 4 := by
      apply eq_of_sub_eq_zero
      let pk : UPoly := [0, 1]
      let p := uSub (uAdd (uAdd (uSub (uMul [2] pk) [4]) (uSub (uMul [2] pk) [4])) [4])
                    (uSub (uMul [4] pk) [4])
      have h0 : uEval p k = 0 := uPoly_eq_zero _ rfl k
      simpa only [p, pk, uEval_uSub, uEval_uAdd, uEval_uMul, uEval,
                  Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0
    have hr : V + V + 4 = (V + 4) + V := by
      rw [Int.add_comm (V + V) 4, ← Int.add_assoc 4 V V, Int.add_comm 4 V]
    rw [hl, hr] at h3
    exact h3
  · have hU : U = V + 2 * beta := by
      have := congrArg (V + ·) hdiff
      rw [Int.add_comm V (U - V), Int.sub_add_cancel] at this
      exact this
    rw [hU]
    apply eq_of_sub_eq_zero
    let pV : BPoly := [[0, 1]]
    let pB : BPoly := [[], [1]]
    let lhs := bSub (bAdd pV (bMul [[2]] pB)) (bAdd pV [[4]])
    let rhs := bMul [[2]] (bSub pB [[2]])
    have h0 : bEval (bSub lhs rhs) V beta = 0 := bPoly_eq_zero _ rfl V beta
    simpa only [lhs, rhs, pV, pB, bEval_bSub, bEval_bAdd, bEval_bMul, bEval, uEval,
                Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0

/-- Improved all-dimension upper bound (`n >= 8`): `beta + 2n - 10 >= n - 2` and `< beta + 2n - 6`. -/
theorem improved_upper_bound_strict (n beta : Int) (hn : n ≥ 8) (hb : beta ≥ 0) :
    beta + 2 * n - 10 ≥ n - 2 ∧ beta + 2 * n - 10 < beta + 2 * n - 6 := by
  constructor
  · have h1 : n - 8 ≥ 0 := Int.sub_nonneg.mpr hn
    have h2 : beta + (n - 8) ≥ 0 := Int.add_nonneg hb h1
    have h3 : (n - 2) + 0 ≤ (n - 2) + (beta + (n - 8)) := Int.add_le_add_left h2 (n - 2)
    rw [Int.add_zero] at h3
    have heq : (n - 2) + (beta + (n - 8)) = beta + 2 * n - 10 := by
      apply eq_of_sub_eq_zero
      let pn : BPoly := [[0, 1]]
      let pb : BPoly := [[], [1]]
      let p := bSub (bAdd (bSub pn [[2]]) (bAdd pb (bSub pn [[8]])))
                    (bSub (bAdd pb (bMul [[2]] pn)) [[10]])
      have h0 : bEval p n beta = 0 := bPoly_eq_zero _ rfl n beta
      simpa only [p, pn, pb, bEval_bSub, bEval_bAdd, bEval_bMul, bEval, uEval,
                  Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0
    rw [heq] at h3
    exact h3
  · have h4 : (beta + 2 * n - 10) + 4 = beta + 2 * n - 6 := by
      apply eq_of_sub_eq_zero
      let pn : BPoly := [[0, 1]]
      let pb : BPoly := [[], [1]]
      let p := bSub (bAdd (bSub (bAdd pb (bMul [[2]] pn)) [[10]]) [[4]])
                    (bSub (bAdd pb (bMul [[2]] pn)) [[6]])
      have h0 : bEval p n beta = 0 := bPoly_eq_zero _ rfl n beta
      simpa only [p, pn, pb, bEval_bSub, bEval_bAdd, bEval_bMul, bEval, uEval,
                  Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0
    have hlt : (beta + 2 * n - 10) + 0 < (beta + 2 * n - 10) + 4 :=
      Int.add_lt_add_left (by decide : (0 : Int) < 4) _
    rw [Int.add_zero, h4] at hlt
    exact hlt

/-! ## 3. Master Peeling Algebraic Identities (Theorem 3(a) & Theorem 3(b)) -/

/-- Exact `k = 2` (`n = 4`) peeling identity. -/
theorem k2_peeling_identity (u v : Int) :
    u * (u - 1) + (v - 1) * (2 * u + v - 2) = (u + v - 1) * (u + v - 2) := by
  apply eq_of_sub_eq_zero
  let pu : BPoly := [[0, 1]]
  let pv : BPoly := [[], [1]]
  let lhs := bAdd (bMul pu (bSub pu [[1]]))
                  (bMul (bSub pv [[1]]) (bSub (bAdd (bMul [[2]] pu) pv) [[2]]))
  let rhs := bMul (bSub (bAdd pu pv) [[1]]) (bSub (bAdd pu pv) [[2]])
  have h : bEval (bSub lhs rhs) u v = 0 := bPoly_eq_zero _ rfl u v
  simpa only [lhs, rhs, pu, pv, bEval_bSub, bEval_bAdd, bEval_bMul, bEval, uEval,
              Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h

/-- Explicit falling factorial over `Int` avoiding `Nat -> Int` coercions for small degrees. -/
def ff (x : Int) : Nat → Int
  | 0 => 1
  | 1 => x
  | 2 => x * (x - 1)
  | 3 => x * (x - 1) * (x - 2)
  | 4 => x * (x - 1) * (x - 2) * (x - 3)
  | 5 => x * (x - 1) * (x - 2) * (x - 3) * (x - 4)
  | n + 1 => ff x n * (x - Int.ofNat n)

/-- Denominator-cleared Chu-Vandermonde identity (Theorem 3(a), `k = 2`). -/
theorem chu_vandermonde_k2 (u v : Int) (h : u + v = 2) :
    u * (u - 1) + 2 * (u - 1) * (v - 1) + v * (v - 1) = 0 := by
  have hv : v = 2 - u := by
    have := congrArg (· - u) h
    rw [Int.add_comm u v, Int.add_sub_cancel] at this
    exact this
  rw [hv]
  let pu : UPoly := [0, 1]
  let pv : UPoly := uSub [2] pu
  let p := uAdd (uAdd (uMul pu (uSub pu [1]))
                      (uMul (uMul [2] (uSub pu [1])) (uSub pv [1])))
                (uMul pv (uSub pv [1]))
  have h0 : uEval p u = 0 := uPoly_eq_zero _ rfl u
  simpa only [p, pu, pv, uEval_uAdd, uEval_uSub, uEval_uMul, uEval,
              Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0

/-- Denominator-cleared Chu-Vandermonde identity (Theorem 3(a), `k = 3`). -/
theorem chu_vandermonde_k3 (u v : Int) (h : u + v = 4) :
    ff u 3
    + 3 * (u - 1) * (u - 2) * (v - 2)
    + 3 * (u - 2) * (v - 1) * (v - 2)
    + ff v 3 = 0 := by
  have hv : v = 4 - u := by
    have := congrArg (· - u) h
    rw [Int.add_comm u v, Int.add_sub_cancel] at this
    exact this
  rw [hv]
  simp only [ff]
  let pu : UPoly := [0, 1]
  let pv : UPoly := uSub [4] pu
  let u1 := uSub pu [1]; let u2 := uSub pu [2]
  let v1 := uSub pv [1]; let v2 := uSub pv [2]
  let p := uAdd (uAdd (uAdd (uMul (uMul pu u1) u2)
                            (uMul (uMul (uMul [3] u1) u2) v2))
                      (uMul (uMul (uMul [3] u2) v1) v2))
                (uMul (uMul pv v1) v2)
  have h0 : uEval p u = 0 := uPoly_eq_zero _ rfl u
  simpa only [p, pu, pv, u1, u2, v1, v2, uEval_uAdd, uEval_uSub, uEval_uMul, uEval,
              Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0

/-- Denominator-cleared Chu-Vandermonde identity (Theorem 3(a), `k = 4`). -/
theorem chu_vandermonde_k4 (u v : Int) (h : u + v = 6) :
    ff u 4
    + 4 * (u - 1) * (u - 2) * (u - 3) * (v - 3)
    + 6 * (u - 2) * (u - 3) * (v - 2) * (v - 3)
    + 4 * (u - 3) * (v - 1) * (v - 2) * (v - 3)
    + ff v 4 = 0 := by
  have hv : v = 6 - u := by
    have := congrArg (· - u) h
    rw [Int.add_comm u v, Int.add_sub_cancel] at this
    exact this
  rw [hv]
  simp only [ff]
  let pu : UPoly := [0, 1]
  let pv : UPoly := uSub [6] pu
  let u1 := uSub pu [1]; let u2 := uSub pu [2]; let u3 := uSub pu [3]
  let v1 := uSub pv [1]; let v2 := uSub pv [2]; let v3 := uSub pv [3]
  let p := uAdd (uAdd (uAdd (uAdd (uMul (uMul (uMul pu u1) u2) u3)
                                  (uMul (uMul (uMul (uMul [4] u1) u2) u3) v3))
                            (uMul (uMul (uMul (uMul [6] u2) u3) v2) v3))
                      (uMul (uMul (uMul (uMul [4] u3) v1) v2) v3))
                (uMul (uMul (uMul pv v1) v2) v3)
  have h0 : uEval p u = 0 := uPoly_eq_zero _ rfl u
  simpa only [p, pu, pv, u1, u2, u3, v1, v2, v3, uEval_uAdd, uEval_uSub, uEval_uMul, uEval,
              Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0

/-- The four explicit Bernstein polynomials `B_{4,1}(w) .. B_{4,4}(w)` for `k = 3, beta = 2`. -/
def B41 (w : Int) : Int := 128 * w * (w + 1) ^ 3 * (w + 3) * (2 * w + 1) ^ 2 * (2 * w + 3)
def B42 (w : Int) : Int := 384 * w * (w + 1) ^ 2 * (w + 3) * (2 * w + 1) * (2 * w ^ 3 + 9 * w ^ 2 + 13 * w + 3)
def B43 (w : Int) : Int := 128 * w * (w + 1) ^ 2 * (w + 3) * (2 * w + 1) * (4 * w ^ 3 + 18 * w ^ 2 + 33 * w + 17)
def B44 (w : Int) : Int := 128 * w * (w + 1) ^ 2 * (w + 3) * (w ^ 2 + w + 1) * (2 * w ^ 2 + 8 * w + 11)

/-- The four `y^r`-coefficients `C1(w)..C4(w)` of `(2v+2)_4^2 - |P_4(v+2, v; e^{i theta})|^2` (`v = 1 + w`). -/
def C41 (w : Int) : Int := 16 * ff (3 + 2 * w) 3 * ff (2 + 2 * w) 3 * ff (3 + w) 1 * ff (1 + w) 1
def C42 (w : Int) : Int := -96 * ff (2 + 2 * w) 2 * ff (2 * w) 2 * ff (3 + w) 2 * ff (1 + w) 2
def C43 (w : Int) : Int := 256 * ff (1 + 2 * w) 1 * ff (-2 + 2 * w) 1 * ff (3 + w) 3 * ff (1 + w) 3
def C44 (w : Int) : Int := -256 * ff (3 + w) 4 * ff (1 + w) 4

private theorem sq_nonneg_of_nonneg {x : Int} (hx : 0 ≤ x) : 0 ≤ x ^ 2 := by
  have : x ^ 2 = x * x := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [this]; exact Int.mul_nonneg hx hx

private theorem cube_nonneg_of_nonneg {x : Int} (hx : 0 ≤ x) : 0 ≤ x ^ 3 := by
  have : x ^ 3 = x ^ 2 * x := by rw [Int.pow_succ]
  rw [this]; exact Int.mul_nonneg (sq_nonneg_of_nonneg hx) hx

/-- Nonnegativity of all four Bernstein polynomials for all `w >= 0` (Theorem 3(b) & Theorem 4 for `n = 6`). -/
theorem bernstein_k3_beta2_nonneg (w : Int) (hw : 0 ≤ w) :
    0 ≤ B41 w ∧ 0 ≤ B42 w ∧ 0 ≤ B43 w ∧ 0 ≤ B44 w := by
  have h1 : 0 ≤ w + 1 := Int.add_nonneg hw (by decide)
  have h3 : 0 ≤ w + 3 := Int.add_nonneg hw (by decide)
  have h2w : 0 ≤ 2 * w := Int.mul_nonneg (by decide) hw
  have h21 : 0 ≤ 2 * w + 1 := Int.add_nonneg h2w (by decide)
  have h23 : 0 ≤ 2 * w + 3 := Int.add_nonneg h2w (by decide)
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg_of_nonneg hw
  have hw3 : 0 ≤ w ^ 3 := cube_nonneg_of_nonneg hw
  have hpow2 : 0 ≤ (w + 1) ^ 2 := sq_nonneg_of_nonneg h1
  have hpow3 : 0 ≤ (w + 1) ^ 3 := cube_nonneg_of_nonneg h1
  have h21sq : 0 ≤ (2 * w + 1) ^ 2 := sq_nonneg_of_nonneg h21
  have hp2 : 0 ≤ 2 * w ^ 3 + 9 * w ^ 2 + 13 * w + 3 :=
    Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
      (Int.mul_nonneg (by decide) hw3) (Int.mul_nonneg (by decide) hw2))
      (Int.mul_nonneg (by decide) hw)) (by decide)
  have hp3 : 0 ≤ 4 * w ^ 3 + 18 * w ^ 2 + 33 * w + 17 :=
    Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
      (Int.mul_nonneg (by decide) hw3) (Int.mul_nonneg (by decide) hw2))
      (Int.mul_nonneg (by decide) hw)) (by decide)
  have hp4a : 0 ≤ w ^ 2 + w + 1 := Int.add_nonneg (Int.add_nonneg hw2 hw) (by decide)
  have hp4b : 0 ≤ 2 * w ^ 2 + 8 * w + 11 :=
    Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) hw2) (Int.mul_nonneg (by decide) hw)) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold B41
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hw) hpow3) h3) h21sq) h23
  · unfold B42
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hw) hpow2) h3) h21) hp2
  · unfold B43
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hw) hpow2) h3) h21) hp3
  · unfold B44
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hw) hpow2) h3) hp4a) hp4b

/-- Exact univariate polynomial identities matching the 4 Bernstein basis projections of `C41..C44`
    with `B41..B44` for ALL `w : Int`:
    - coeff of `a b^3`: `C41(w) = B41(w)`
    - coeff of `a^2 b^2`: `3 C41(w) + C42(w) = B42(w)`
    - coeff of `a^3 b`: `3 C41(w) + 2 C42(w) + C43(w) = B43(w)`
    - coeff of `a^4`: `C41(w) + C42(w) + C43(w) + C44(w) = B44(w)`. -/
private def uff (p : UPoly) : Nat → UPoly
  | 0 => [1]
  | 1 => p
  | 2 => uMul p (uSub p [1])
  | 3 => uMul (uMul p (uSub p [1])) (uSub p [2])
  | _ => uMul (uMul (uMul p (uSub p [1])) (uSub p [2])) (uSub p [3])

private def pwU : UPoly := [0, 1]
private def puU : UPoly := uAdd [3] pwU
private def pvU : UPoly := uAdd [1] pwU
private def p2wU : UPoly := uMul [2] pwU
private def pw1U : UPoly := uAdd pwU [1]
private def pw3U : UPoly := uAdd pwU [3]
private def p2w1U : UPoly := uAdd p2wU [1]
private def p2w3U : UPoly := uAdd p2wU [3]

private def pC1U : UPoly := uMul (uMul (uMul (uMul [16] (uff (uAdd [3] p2wU) 3)) (uff (uAdd [2] p2wU) 3)) (uff puU 1)) (uff pvU 1)
private def pC2U : UPoly := uMul (uMul (uMul (uMul [-96] (uff (uAdd [2] p2wU) 2)) (uff p2wU 2)) (uff puU 2)) (uff pvU 2)
private def pC3U : UPoly := uMul (uMul (uMul (uMul [256] (uff (uAdd [1] p2wU) 1)) (uff (uAdd [-2] p2wU) 1)) (uff puU 3)) (uff pvU 3)
private def pC4U : UPoly := uMul (uMul [-256] (uff puU 4)) (uff pvU 4)

private def pB1U : UPoly := uMul (uMul (uMul (uMul (uMul [128] pwU) (uPow pw1U 3)) pw3U) (uPow p2w1U 2)) p2w3U
private def pB2U : UPoly := uMul (uMul (uMul (uMul (uMul [384] pwU) (uPow pw1U 2)) pw3U) p2w1U)
  (uAdd (uAdd (uAdd (uMul [2] (uPow pwU 3)) (uMul [9] (uPow pwU 2))) (uMul [13] pwU)) [3])
private def pB3U : UPoly := uMul (uMul (uMul (uMul (uMul [128] pwU) (uPow pw1U 2)) pw3U) p2w1U)
  (uAdd (uAdd (uAdd (uMul [4] (uPow pwU 3)) (uMul [18] (uPow pwU 2))) (uMul [33] pwU)) [17])
private def pB4U : UPoly := uMul (uMul (uMul (uMul (uMul [128] pwU) (uPow pw1U 2)) pw3U)
  (uAdd (uAdd (uPow pwU 2) pwU) [1]))
  (uAdd (uAdd (uMul [2] (uPow pwU 2)) (uMul [8] pwU)) [11])

private theorem bernstein_coeff1 (w : Int) : C41 w = B41 w := by
  apply eq_of_sub_eq_zero
  have h0 : uEval (uSub pC1U pB1U) w = 0 := uPoly_eq_zero (uSub pC1U pB1U) (by decide) w
  simpa only [C41, B41, ff, pC1U, pB1U, uff, puU, pvU, p2wU, pw1U, pw3U, p2w1U, p2w3U, pwU,
              uEval_uSub, uEval_uAdd, uEval_uMul, uEval_uPow, uEval,
              Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0

private theorem bernstein_coeff2 (w : Int) : 3 * C41 w + C42 w = B42 w := by
  apply eq_of_sub_eq_zero
  have h0 : uEval (uSub (uAdd (uMul [3] pC1U) pC2U) pB2U) w = 0 :=
    uPoly_eq_zero (uSub (uAdd (uMul [3] pC1U) pC2U) pB2U) (by decide) w
  simpa only [C41, C42, B42, ff, pC1U, pC2U, pB2U, uff, puU, pvU, p2wU, pw1U, pw3U, p2w1U, pwU,
              uEval_uSub, uEval_uAdd, uEval_uMul, uEval_uPow, uEval,
              Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0

private theorem bernstein_coeff3 (w : Int) : 3 * C41 w + 2 * C42 w + C43 w = B43 w := by
  apply eq_of_sub_eq_zero
  have h0 : uEval (uSub (uAdd (uAdd (uMul [3] pC1U) (uMul [2] pC2U)) pC3U) pB3U) w = 0 :=
    uPoly_eq_zero (uSub (uAdd (uAdd (uMul [3] pC1U) (uMul [2] pC2U)) pC3U) pB3U) (by decide) w
  simpa only [C41, C42, C43, B43, ff, pC1U, pC2U, pC3U, pB3U, uff, puU, pvU, p2wU, pw1U, pw3U, p2w1U, pwU,
              uEval_uSub, uEval_uAdd, uEval_uMul, uEval_uPow, uEval,
              Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0

private theorem bernstein_coeff4 (w : Int) : C41 w + C42 w + C43 w + C44 w = B44 w := by
  apply eq_of_sub_eq_zero
  have h0 : uEval (uSub (uAdd (uAdd (uAdd pC1U pC2U) pC3U) pC4U) pB4U) w = 0 :=
    uPoly_eq_zero (uSub (uAdd (uAdd (uAdd pC1U pC2U) pC3U) pC4U) pB4U) (by decide) w
  simpa only [C41, C42, C43, C44, B44, ff, pC1U, pC2U, pC3U, pC4U, pB4U, uff, puU, pvU, p2wU, pw1U, pw3U, pwU,
              uEval_uSub, uEval_uAdd, uEval_uMul, uEval_uPow, uEval,
              Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0

theorem bernstein_k3_beta2_coeff_identities (w : Int) :
    C41 w = B41 w ∧
    3 * C41 w + C42 w = B42 w ∧
    3 * C41 w + 2 * C42 w + C43 w = B43 w ∧
    C41 w + C42 w + C43 w + C44 w = B44 w :=
  ⟨bernstein_coeff1 w, bernstein_coeff2 w, bernstein_coeff3 w, bernstein_coeff4 w⟩

/-- Homogenized binomial change-of-basis identity for ALL `c1 c2 c3 c4 a b : Int`:
    `c1 a (a+b)^3 + c2 a^2 (a+b)^2 + c3 a^3 (a+b) + c4 a^4
     = c1 a b^3 + (3 c1 + c2) a^2 b^2 + (3 c1 + 2 c2 + c3) a^3 b + (c1 + c2 + c3 + c4) a^4`. -/
theorem bernstein_homog_basis (c1 c2 c3 c4 a b : Int) :
    c1 * a * (a + b) ^ 3 + c2 * a ^ 2 * (a + b) ^ 2 + c3 * a ^ 3 * (a + b) + c4 * a ^ 4
    = c1 * a * b ^ 3
      + (3 * c1 + c2) * a ^ 2 * b ^ 2
      + (3 * c1 + 2 * c2 + c3) * a ^ 3 * b
      + (c1 + c2 + c3 + c4) * a ^ 4 := by
  have ha1 : a * (a + b) ^ 3 = a * b ^ 3 + 3 * a ^ 2 * b ^ 2 + 3 * a ^ 3 * b + a ^ 4 := by
    apply eq_of_sub_eq_zero
    let pa : BPoly := [[0, 1]]
    let pb : BPoly := [[], [1]]
    let p := bSub (bMul pa (bPow (bAdd pa pb) 3))
                  (bAdd (bAdd (bAdd (bMul pa (bPow pb 3))
                                    (bMul (bMul [[3]] (bPow pa 2)) (bPow pb 2)))
                              (bMul (bMul [[3]] (bPow pa 3)) pb))
                        (bPow pa 4))
    have h0 : bEval p a b = 0 := bPoly_eq_zero p (by decide) a b
    simpa only [p, pa, pb, bEval_bSub, bEval_bAdd, bEval_bMul, bEval_bPow, bEval, uEval,
                Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0
  have ha2 : a ^ 2 * (a + b) ^ 2 = a ^ 2 * b ^ 2 + 2 * a ^ 3 * b + a ^ 4 := by
    apply eq_of_sub_eq_zero
    let pa : BPoly := [[0, 1]]
    let pb : BPoly := [[], [1]]
    let p := bSub (bMul (bPow pa 2) (bPow (bAdd pa pb) 2))
                  (bAdd (bAdd (bMul (bPow pa 2) (bPow pb 2))
                              (bMul (bMul [[2]] (bPow pa 3)) pb))
                        (bPow pa 4))
    have h0 : bEval p a b = 0 := bPoly_eq_zero p (by decide) a b
    simpa only [p, pa, pb, bEval_bSub, bEval_bAdd, bEval_bMul, bEval_bPow, bEval, uEval,
                Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0
  have ha3 : a ^ 3 * (a + b) = a ^ 3 * b + a ^ 4 := by
    apply eq_of_sub_eq_zero
    let pa : BPoly := [[0, 1]]
    let pb : BPoly := [[], [1]]
    let p := bSub (bMul (bPow pa 3) (bAdd pa pb))
                  (bAdd (bMul (bPow pa 3) pb) (bPow pa 4))
    have h0 : bEval p a b = 0 := bPoly_eq_zero p (by decide) a b
    simpa only [p, pa, pb, bEval_bSub, bEval_bAdd, bEval_bMul, bEval_bPow, bEval, uEval,
                Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0
  rw [Int.mul_assoc c1 a ((a + b) ^ 3), Int.mul_assoc c2 (a ^ 2) ((a + b) ^ 2),
      Int.mul_assoc c3 (a ^ 3) (a + b), ha1, ha2, ha3]
  simp only [Int.mul_add, Int.add_mul]
  have m1 : c1 * (3 * a ^ 2 * b ^ 2) = 3 * c1 * a ^ 2 * b ^ 2 := by ac_rfl
  have m2 : c1 * (3 * a ^ 3 * b) = 3 * c1 * a ^ 3 * b := by ac_rfl
  have m3 : c2 * (2 * a ^ 3 * b) = 2 * c2 * a ^ 3 * b := by ac_rfl
  have m4 : c1 * (a * b ^ 3) = c1 * a * b ^ 3 := by ac_rfl
  have m5 : c2 * (a ^ 2 * b ^ 2) = c2 * a ^ 2 * b ^ 2 := by ac_rfl
  have m6 : c3 * (a ^ 3 * b) = c3 * a ^ 3 * b := by ac_rfl
  rw [m1, m2, m3, m4, m5, m6]
  ac_rfl

/-- Full homogenized Bernstein decomposition for `k = 3, beta = 2` (`v = 1 + w, u = 3 + w`) for ALL `w, a, b : Int`. -/
theorem bernstein_k3_beta2_identity (w a b : Int) :
    C41 w * a * (a + b) ^ 3 + C42 w * a ^ 2 * (a + b) ^ 2 + C43 w * a ^ 3 * (a + b) + C44 w * a ^ 4
    = B41 w * a * b ^ 3 + B42 w * a ^ 2 * b ^ 2 + B43 w * a ^ 3 * b + B44 w * a ^ 4 := by
  have ⟨h1, h2, h3, h4⟩ := bernstein_k3_beta2_coeff_identities w
  rw [bernstein_homog_basis, h4, h3, h2, h1]

/-! ## 4. Exact Haynsworth Vanishing-Moment Identities (Theorem 5) -/

/-- Theorem 5 (`k = 3, j = 4, m = 2`): denominator-cleared vanishing moments `r = 0, 1, 2` at `u + v = 4`. -/
theorem haynsworth_j4_m2 (u v : Int) (h : u + v = 4) :
    (ff u 4 + 4 * (u - 1) * (u - 2) * (u - 3) * (v - 3)
            + 6 * (u - 2) * (u - 3) * (v - 2) * (v - 3)
            + 4 * (u - 3) * (v - 1) * (v - 2) * (v - 3)
            + ff v 4 = 0) ∧
    (4 * (u - 1) * (u - 2) * (u - 3)
     + 12 * (u - 2) * (u - 3) * (v - 2)
     + 12 * (u - 3) * (v - 1) * (v - 2)
     + 4 * ff v 3 = 0) ∧
    (12 * (u - 2) * (u - 3) + 24 * (u - 3) * (v - 1) + 12 * ff v 2 = 0) := by
  have hv : v = 4 - u := by
    have := congrArg (· - u) h
    rw [Int.add_comm u v, Int.add_sub_cancel] at this
    exact this
  rw [hv]
  simp only [ff]
  let pu : UPoly := [0, 1]
  let pv : UPoly := uSub [4] pu
  let u1 := uSub pu [1]; let u2 := uSub pu [2]; let u3 := uSub pu [3]
  let v1 := uSub pv [1]; let v2 := uSub pv [2]; let v3 := uSub pv [3]
  refine ⟨?_, ?_, ?_⟩
  · let p := uAdd (uAdd (uAdd (uAdd (uMul (uMul (uMul pu u1) u2) u3)
                                    (uMul (uMul (uMul (uMul [4] u1) u2) u3) v3))
                              (uMul (uMul (uMul (uMul [6] u2) u3) v2) v3))
                        (uMul (uMul (uMul (uMul [4] u3) v1) v2) v3))
                  (uMul (uMul (uMul pv v1) v2) v3)
    have h0 : uEval p u = 0 := uPoly_eq_zero _ rfl u
    simpa only [p, pu, pv, u1, u2, u3, v1, v2, v3, uEval_uAdd, uEval_uSub, uEval_uMul, uEval,
                Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0
  · let p := uAdd (uAdd (uAdd (uMul (uMul (uMul [4] u1) u2) u3)
                              (uMul (uMul (uMul [12] u2) u3) v2))
                        (uMul (uMul (uMul [12] u3) v1) v2))
                  (uMul [4] (uMul (uMul pv v1) v2))
    have h0 : uEval p u = 0 := uPoly_eq_zero _ rfl u
    simpa only [p, pu, pv, u1, u2, u3, v1, v2, uEval_uAdd, uEval_uSub, uEval_uMul, uEval,
                Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0
  · let p := uAdd (uAdd (uMul (uMul [12] u2) u3)
                        (uMul (uMul [24] u3) v1))
                  (uMul [12] (uMul pv v1))
    have h0 : uEval p u = 0 := uPoly_eq_zero _ rfl u
    simpa only [p, pu, pv, u2, u3, v1, uEval_uAdd, uEval_uSub, uEval_uMul, uEval,
                Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0

private theorem haynsworth_j5_m3_r0 (u : Int) :
    ff u 5
    + 5 * (u - 1) * (u - 2) * (u - 3) * (u - 4) * ((6 - u) - 4)
    + 10 * (u - 2) * (u - 3) * (u - 4) * ((6 - u) - 3) * ((6 - u) - 4)
    + 10 * (u - 3) * (u - 4) * ((6 - u) - 2) * ((6 - u) - 3) * ((6 - u) - 4)
    + 5 * (u - 4) * ((6 - u) - 1) * ((6 - u) - 2) * ((6 - u) - 3) * ((6 - u) - 4)
    + ff (6 - u) 5 = 0 := by
  simp only [ff]
  let pu : UPoly := [0, 1]
  let pv : UPoly := uSub [6] pu
  let u1 := uSub pu [1]; let u2 := uSub pu [2]; let u3 := uSub pu [3]; let u4 := uSub pu [4]
  let v1 := uSub pv [1]; let v2 := uSub pv [2]; let v3 := uSub pv [3]; let v4 := uSub pv [4]
  let p := uAdd (uAdd (uAdd (uAdd (uAdd
        (uMul (uMul (uMul (uMul pu u1) u2) u3) u4)
        (uMul (uMul (uMul (uMul (uMul [5] u1) u2) u3) u4) v4))
        (uMul (uMul (uMul (uMul (uMul [10] u2) u3) u4) v3) v4))
        (uMul (uMul (uMul (uMul (uMul [10] u3) u4) v2) v3) v4))
        (uMul (uMul (uMul (uMul (uMul [5] u4) v1) v2) v3) v4))
        (uMul (uMul (uMul (uMul pv v1) v2) v3) v4)
  have h0 : uEval p u = 0 := uPoly_eq_zero p (by decide) u
  simpa only [p, pu, pv, u1, u2, u3, u4, v1, v2, v3, v4, uEval_uAdd, uEval_uSub, uEval_uMul, uEval,
              Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0

private theorem haynsworth_j5_m3_r1 (u : Int) :
    5 * (u - 1) * (u - 2) * (u - 3) * (u - 4)
    + 20 * (u - 2) * (u - 3) * (u - 4) * ((6 - u) - 3)
    + 30 * (u - 3) * (u - 4) * ((6 - u) - 2) * ((6 - u) - 3)
    + 20 * (u - 4) * ((6 - u) - 1) * ((6 - u) - 2) * ((6 - u) - 3)
    + 5 * ff (6 - u) 4 = 0 := by
  simp only [ff]
  let pu : UPoly := [0, 1]
  let pv : UPoly := uSub [6] pu
  let u1 := uSub pu [1]; let u2 := uSub pu [2]; let u3 := uSub pu [3]; let u4 := uSub pu [4]
  let v1 := uSub pv [1]; let v2 := uSub pv [2]; let v3 := uSub pv [3]
  let p := uAdd (uAdd (uAdd (uAdd
        (uMul (uMul (uMul (uMul [5] u1) u2) u3) u4)
        (uMul (uMul (uMul (uMul [20] u2) u3) u4) v3))
        (uMul (uMul (uMul (uMul [30] u3) u4) v2) v3))
        (uMul (uMul (uMul (uMul [20] u4) v1) v2) v3))
        (uMul [5] (uMul (uMul (uMul pv v1) v2) v3))
  have h0 : uEval p u = 0 := uPoly_eq_zero p (by decide) u
  simpa only [p, pu, pv, u1, u2, u3, u4, v1, v2, v3, uEval_uAdd, uEval_uSub, uEval_uMul, uEval,
              Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0

private theorem haynsworth_j5_m3_r2 (u : Int) :
    20 * (u - 2) * (u - 3) * (u - 4)
    + 60 * (u - 3) * (u - 4) * ((6 - u) - 2)
    + 60 * (u - 4) * ((6 - u) - 1) * ((6 - u) - 2)
    + 20 * ff (6 - u) 3 = 0 := by
  simp only [ff]
  let pu : UPoly := [0, 1]
  let pv : UPoly := uSub [6] pu
  let u2 := uSub pu [2]; let u3 := uSub pu [3]; let u4 := uSub pu [4]
  let v1 := uSub pv [1]; let v2 := uSub pv [2]
  let p := uAdd (uAdd (uAdd
        (uMul (uMul (uMul [20] u2) u3) u4)
        (uMul (uMul (uMul [60] u3) u4) v2))
        (uMul (uMul (uMul [60] u4) v1) v2))
        (uMul [20] (uMul (uMul pv v1) v2))
  have h0 : uEval p u = 0 := uPoly_eq_zero p (by decide) u
  simpa only [p, pu, pv, u2, u3, u4, v1, v2, uEval_uAdd, uEval_uSub, uEval_uMul, uEval,
              Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] using h0

/-- Theorem 5 (`k = 4, j = 5, m = 3`): denominator-cleared vanishing moments `r = 0, 1, 2` at `u + v = 6`. -/
theorem haynsworth_j5_m3 (u v : Int) (h : u + v = 6) :
    (ff u 5
     + 5 * (u - 1) * (u - 2) * (u - 3) * (u - 4) * (v - 4)
     + 10 * (u - 2) * (u - 3) * (u - 4) * (v - 3) * (v - 4)
     + 10 * (u - 3) * (u - 4) * (v - 2) * (v - 3) * (v - 4)
     + 5 * (u - 4) * (v - 1) * (v - 2) * (v - 3) * (v - 4)
     + ff v 5 = 0) ∧
    (5 * (u - 1) * (u - 2) * (u - 3) * (u - 4)
     + 20 * (u - 2) * (u - 3) * (u - 4) * (v - 3)
     + 30 * (u - 3) * (u - 4) * (v - 2) * (v - 3)
     + 20 * (u - 4) * (v - 1) * (v - 2) * (v - 3)
     + 5 * ff v 4 = 0) ∧
    (20 * (u - 2) * (u - 3) * (u - 4)
     + 60 * (u - 3) * (u - 4) * (v - 2)
     + 60 * (u - 4) * (v - 1) * (v - 2)
     + 20 * ff v 3 = 0) := by
  have hv : v = 6 - u := by
    have := congrArg (· - u) h
    rw [Int.add_comm u v, Int.add_sub_cancel] at this
    exact this
  rw [hv]
  exact ⟨haynsworth_j5_m3_r0 u, haynsworth_j5_m3_r1 u, haynsworth_j5_m3_r2 u⟩

end ComplexPowers
