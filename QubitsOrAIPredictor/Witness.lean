/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import QubitsOrAIPredictor.MaxLaw
public import QubitsOrAIPredictor.Complement
public import QubitsOrAIPredictor.GameGh
public import QubitsOrAIPredictor.ExactTest

/-!
# One Bell pair, local measurements: the values reached

Corollary 4, Theorems 5, 6 and 10 and Proposition 8 of the paper say that a value is "reached by
one Bell pair". This file gives each witness: the state is the Bell pair (`bellω`), Alice's
measurements act on her qubit only (`OnAlice`) and Bob's on his (`OnBob`), and each is a
two-outcome measurement. It also proves the value that Theorem 10's test compares with: in CHSH
with a forecast of Bob's answer through any kernel `K`, the best plan wins `(1 + p̄)/2`
(`VA_chsh`).
-/

@[expose] public section

namespace QubitsOrAIPredictor

open Finset
open scoped Kronecker InnerProductSpace

/-! ### Strategies on a Hilbert space, case 1 -/

section Case1

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A case-1 strategy on a Hilbert space: a unit vector `ψ`, Alice's operator `A x z` for input `x`
and forecast `z`, and Bob's `B y`. It serves to compute the winning probability of the Bell-pair
strategies; the bounds are proved for any state in `maxLaw_bound`. -/
structure QStrategy1 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The shared state, a unit vector. -/
  ψ : H
  /-- Alice's two-outcome measurement for input `x` and forecast `z`. -/
  A : Bool → Bool → H →L[ℂ] H
  /-- Bob's two-outcome measurement for his private bit `y`. -/
  B : Bool → H →L[ℂ] H
  hψ : ‖ψ‖ = 1

/-- The case-1 winning probability of a strategy on a Hilbert space: `x, y` fair, Bob's outcome `b`
from `B y`, the forecast `z ~ channel p b`, Alice's outcome `a` from `A x z`; the joint law of
`(a, b)` is `Re⟨ψ, P_a Q_b ψ⟩`. -/
noncomputable def qWinProb1 (p : ℝ) (S : QStrategy1 H) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, ∑ b : Bool, ∑ z : Bool,
    (1 / 4 : ℝ) * channel p (Case.answer.target y b) z *
    ∑ a : Bool, (if wins x y a b then RCLike.re ⟪S.ψ, outcomeProj (S.A x z) a
      (outcomeProj (S.B y) b S.ψ)⟫_ℂ else 0)

/-- The case-1 winning probability is `1/2 + Re⟨ψ, J ψ⟩/16`. -/
theorem qWinProb1_eq (p : ℝ) (S : QStrategy1 H) :
    qWinProb1 p S = 1 / 2 + 1 / 16 * RCLike.re ⟪S.ψ, biasOp (2 * p - 1) S.A S.B S.ψ⟫_ℂ := by
  have hψ : RCLike.re ⟪S.ψ, S.ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), S.hψ]; norm_num
  have hr : ∀ (r : ℝ) (v : H), (algebraMap ℝ (H →L[ℂ] H) r) v = (r : ℂ) • v := by
    intro r v
    simp [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  simp only [qWinProb1, Fintype.sum_bool, re_outcomeProj_outcomeProj, hψ, wins, channel,
    Case.target, sgn, biasOp]
  simp only [mul_apply_eq_comp, add_apply,
    sub_apply, map_add, map_sub, inner_add_right, inner_sub_right, hr, map_smul, inner_smul_right]
  simp
  ring

/-- The plan of Theorem 3 as a strategy with scalar operators: no entanglement is used. -/
noncomputable def forecastStrategy (ψ : H) (hψ : ‖ψ‖ = 1) : QStrategy1 H where
  ψ := ψ
  A x z := if x then 1 else algebraMap ℝ (H →L[ℂ] H) (sgn z)
  B y := algebraMap ℝ (H →L[ℂ] H) (sgn y)
  hψ := hψ

/-- **Theorem 5, the second term is reached**: the plan of Theorem 3, with scalar operators, wins
with probability `(1 + p)/2` on any unit vector. -/
theorem forecastStrategy_value (p : ℝ) (ψ : H) (hψ : ‖ψ‖ = 1) :
    qWinProb1 p (forecastStrategy ψ hψ) = (1 + p) / 2 := by
  have hψ' : RCLike.re ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), hψ]; norm_num
  rw [qWinProb1_eq]
  simp only [biasOp, forecastStrategy, Bool.false_eq_true, ↓reduceIte, one_mul, ← map_add,
    ← map_sub, ← map_mul, re_inner_algebraMap, hψ', sgn]
  norm_num; ring

end Case1

section Case1Bell

attribute [local instance] InnerProductSpace.complexToReal

/-- Tsirelson's strategy as a case-1 strategy: the Bell pair, Alice `Z` or `X` (she ignores the
forecast), Bob `(Z ± X)/√2`. -/
noncomputable def bellStrategy : QStrategy1 Q2 where
  ψ := bellPair
  A x _ := chshAlice x
  B y := chshBob y
  hψ := norm_bellPair

/-- **Theorem 5, the first term is reached**: `bellStrategy` wins with probability `(2 + √2)/4`, for
every `p`. The four correlations are `±1/√2`, and the two forecast terms cancel because Alice
ignores `z`. -/
theorem bellStrategy_value (p : ℝ) : qWinProb1 p bellStrategy = (2 + Real.sqrt 2) / 4 := by
  have hr : ∀ (r : ℝ) (v : Q2), (algebraMap ℝ (Q2 →L[ℂ] Q2) r) v = (r : ℂ) • v := by
    intro r v
    simp [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  rw [qWinProb1_eq]
  simp only [biasOp, bellStrategy, chshAlice, chshBob, Bool.false_eq_true, ↓reduceIte,
    mul_apply_eq_comp, add_apply, sub_apply,
    map_add, map_sub, inner_add_right, inner_sub_right, hr, map_smul, inner_smul_right,
    RCLike.re_to_complex, Complex.re_ofReal_mul, bell_correlation', sgn]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by field_simp; linarith
  rw [hs]
  ring

end Case1Bell

/-! ### Strategies on a Hilbert space, case 2 -/

section Case2

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A case-2 strategy on a Hilbert space: a unit vector `ψ`, Alice's operator `A x z` for input `x`
and forecast `z`, and Bob's `B y`. It serves to compute the winning probability of the Bell-pair
strategies; the bounds are proved for any state in `complement_bound`. -/
structure QStrategy2 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The shared state, a unit vector. -/
  ψ : H
  /-- Alice's ±1 observable for input `x` and forecast `z`. -/
  A : Bool → Bool → H →L[ℂ] H
  /-- Bob's ±1 observable for his private bit `y`. -/
  B : Bool → H →L[ℂ] H
  hψ : ‖ψ‖ = 1

/-- The case-2 winning probability of a strategy on a Hilbert space: `x, y` fair, `z ~ channel p y`,
the outcomes `a`, `b` from the projectors of `A x z` and `B y`; the team wins when
`a ⊕ b = x·y`. -/
noncomputable def qWinProb2 (p : ℝ) (S : QStrategy2 H) : ℝ :=
  ∑ x : Bool, ∑ z : Bool, ∑ y : Bool, (1 / 4 : ℝ) * channel p y z *
    ∑ a : Bool, ∑ b : Bool, (if wins x y a b then RCLike.re ⟪S.ψ, outcomeProj (S.A x z) a
      (outcomeProj (S.B y) b S.ψ)⟫_ℂ else 0)

/-- The case-2 winning probability is `1/2 + 1/2 ∑ π(x, z, y) (−1)^{xy} Re⟨ψ, A_xz B_y ψ⟩`, with
`π(x, z, y) = ¼ K_p(z | y)`. -/
theorem qWinProb2_xor_form (p : ℝ) (S : QStrategy2 H) :
    qWinProb2 p S = 1 / 2 + 1 / 2 * ∑ x : Bool, ∑ z : Bool, ∑ y : Bool,
      (1 / 4 : ℝ) * channel p y z * sgn (x && y) * RCLike.re ⟪S.ψ, S.A x z (S.B y S.ψ)⟫_ℂ := by
  have hψ : RCLike.re ⟪S.ψ, S.ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), S.hψ]; norm_num
  simp only [qWinProb2, Fintype.sum_bool, re_outcomeProj_outcomeProj, hψ, wins, channel, sgn]
  simp
  ring

end Case2

section Case2Bell

open Matrix

attribute [local instance] InnerProductSpace.complexToReal

/-- A CHSH strategy, read as a case-2 strategy in which Alice ignores the forecast. -/
def chshStrategy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : H) (hψ : ‖ψ‖ = 1) (A B : Bool → H →L[ℂ] H) : QStrategy2 H :=
  ⟨ψ, fun x _ => A x, B, hψ⟩

/-- **Tsirelson's bound is reached by one Bell pair** (Tsirelson 1980): the Bell pair with Alice
measuring `Z` or `X` and Bob `(Z ± X)/√2` wins CHSH with probability `(2 + √2)/4`, in the
correlation form and as the winning probability `qWinProb2` for every `p` (Alice ignores the
forecast). -/
theorem bellPair_attains_tsirelson :
    1 / 2 + 1 / 2 * ∑ x : Bool, ∑ y : Bool, (1 / 4 : ℝ) * sgn (x && y) *
      RCLike.re ⟪bellPair, chshAlice x (chshBob y bellPair)⟫_ℂ = (2 + Real.sqrt 2) / 4 ∧
    ∀ p : ℝ, qWinProb2 p (chshStrategy bellPair norm_bellPair chshAlice chshBob) =
      (2 + Real.sqrt 2) / 4 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have key : ∑ x : Bool, ∑ y : Bool, (1 / 4 : ℝ) * sgn (x && y) *
      RCLike.re ⟪bellPair, chshAlice x (chshBob y bellPair)⟫_ℂ = Real.sqrt 2 / 2 := by
    have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      rw [eq_div_iff two_ne_zero, inv_mul_eq_iff_eq_mul₀ h2.ne']; exact hs.symm
    simp [chshAlice, chshBob, bell_correlation', sgn, hinv]
    ring
  refine ⟨by rw [key]; ring, fun p => ?_⟩
  rw [qWinProb2_xor_form]
  have he : ∑ x : Bool, ∑ z : Bool, ∑ y : Bool, (1 / 4 : ℝ) * channel p y z * sgn (x && y) *
      RCLike.re ⟪bellPair, chshAlice x (chshBob y bellPair)⟫_ℂ =
      ∑ x : Bool, ∑ y : Bool, (1 / 4 : ℝ) * sgn (x && y) *
        RCLike.re ⟪bellPair, chshAlice x (chshBob y bellPair)⟫_ℂ := by
    simp only [Fintype.sum_bool, channel]; simp; ring
  simp only [chshStrategy]
  rw [he, key]; ring

/-- The constant `s = √(p² + (1 − p)²)` of Theorem 6. -/
noncomputable def case2Norm (p : ℝ) : ℝ := Real.sqrt (p ^ 2 + (1 - p) ^ 2)

/-- The constant `s = √(p² + (1 − p)²)` is positive. -/
theorem case2Norm_pos (p : ℝ) : 0 < case2Norm p :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (p - 1 / 2)])

/-- `s² = p² + (1 − p)²`. -/
theorem case2Norm_sq (p : ℝ) : case2Norm p ^ 2 = p ^ 2 + (1 - p) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Alice's measurements of Theorem 6 on the Bell pair: on `(x, z)` she measures
`(α_z Z + (−1)^x β_z X)/s`, with `(α_z, β_z) = (p, 1 − p)` for `z = 0` and `(1 − p, p)` for
`z = 1`. -/
noncomputable def case2Alice (p : ℝ) (x z : Bool) : Q2 →L[ℂ] Q2 :=
  aliceObs ((if z then 1 - p else p) / case2Norm p) (sgn x * (if z then p else 1 - p) / case2Norm p)

/-- Bob's measurements of Theorem 6 on the Bell pair: `Z` when `y = 0`, `X` when `y = 1`. -/
noncomputable def case2Bob (y : Bool) : Q2 →L[ℂ] Q2 := if y then bobObs 0 1 else bobObs 1 0

/-- Alice's measurements of Theorem 6 are ±1 observables. -/
theorem case2Alice_isObservable (p : ℝ) (x z : Bool) : IsObservable (case2Alice p x z) := by
  have hs := case2Norm_pos p
  have hs2 := case2Norm_sq p
  have hsg : sgn x ^ 2 = 1 := by cases x <;> simp [sgn]
  apply aliceObs_isObservable
  rw [div_pow, div_pow, mul_pow, hsg, one_mul, ← add_div, div_eq_one_iff_eq (by positivity), hs2]
  cases z
  · simp
  · simp; ring

/-- Bob's measurements of Theorem 6 are ±1 observables. -/
theorem case2Bob_isObservable (y : Bool) : IsObservable (case2Bob y) := by
  cases y
  · exact bobObs_isObservable (by norm_num)
  · exact bobObs_isObservable (by norm_num)

/-- The Bell-pair strategy of Theorem 6. -/
noncomputable def case2Strategy (p : ℝ) : QStrategy2 Q2 :=
  ⟨bellPair, case2Alice p, case2Bob, norm_bellPair⟩

/-- **Theorem 6, the value is reached**: on the Bell pair, with Bob measuring `Z` or `X` and Alice
`(α_z Z + (−1)^x β_z X)/s`, the team wins with probability `(1 + √(p² + (1 − p)²))/2`. -/
theorem bellPair_attains_case2 (p : ℝ) :
    qWinProb2 p (case2Strategy p) = (1 + Real.sqrt (p ^ 2 + (1 - p) ^ 2)) / 2 := by
  have hs := case2Norm_pos p
  have hs2 := case2Norm_sq p
  rw [qWinProb2_xor_form, show Real.sqrt (p ^ 2 + (1 - p) ^ 2) = case2Norm p from rfl]
  simp [case2Strategy, case2Alice, case2Bob, bell_correlation', channel, sgn]
  field_simp
  linear_combination (-4 : ℝ) * hs2

end Case2Bell

/-! ### The values reached on one Bell pair -/

open Matrix

/-- Corollary 4: one Bell pair, Alice `Z` or `X` (she ignores the forecast), Bob `(Z ± X)/√2`, wins
with probability `(2 + √2)/4` for every forecast accuracy. -/
theorem bell_chsh_value (q : ℝ) :
    stateWinProb2 bellω q (fun x _ => chshAlice x) chshBob = (2 + Real.sqrt 2) / 4 := by
  have h := bellPair_attains_tsirelson.2 q
  rw [qWinProb2_xor_form] at h
  rw [stateWinProb2_xor_form bellω bellω_one]
  exact h

/-- Theorem 6: one Bell pair, Bob `Z` or `X`, Alice `(α_z Z + (−1)^x β_z X)/s`, wins with
probability `(1 + √(p² + (1 − p)²))/2`. -/
theorem bell_case2_value (p : ℝ) :
    stateWinProb2 bellω p (case2Alice p) case2Bob = (1 + Real.sqrt (p ^ 2 + (1 - p) ^ 2)) / 2 := by
  have h := bellPair_attains_case2 p
  rw [qWinProb2_xor_form] at h
  rw [stateWinProb2_xor_form bellω bellω_one]
  exact h

/-- Corollary 4, without a forecast: one Bell pair wins CHSH with probability `(2 + √2)/4`. -/
theorem bell_chsh_value_no_forecast :
    ∑ x : Bool, ∑ y : Bool, (1 / 4 : ℝ) * ∑ a : Bool, ∑ b : Bool,
      (if wins x y a b then bellω (outc (chshAlice x) a * outc (chshBob y) b) else 0) =
      (2 + Real.sqrt 2) / 4 := by
  have h := bell_chsh_value (1 / 2)
  simp only [stateWinProb2, Fintype.sum_bool, channel] at h ⊢
  norm_num at h ⊢
  linarith

/-- Alice's measurements of Theorem 6 act on her qubit only. -/
theorem onAlice_case2Alice (p : ℝ) (x z : Bool) : OnAlice (case2Alice p x z) :=
  onAlice_aliceObs _ _

/-- Bob's measurements of Theorem 6 act on his qubit only. -/
theorem onBob_case2Bob (y : Bool) : OnBob (case2Bob y) := by
  cases y <;> exact onBob_bobObs _ _

/-- Theorem 5, the first term: the Bell pair with Alice ignoring the forecast. -/
theorem bell_case1_value (p : ℝ) :
    stateWinProb1 bellω p (fun x _ => chshAlice x) chshBob = (2 + Real.sqrt 2) / 4 := by
  have h := bellStrategy_value p
  rw [qWinProb1_eq] at h
  rw [stateWinProb1_eq bellω bellω_one]
  exact h

/-- Theorem 5, the second term: the plan of Theorem 3, with scalar measurements, on the Bell pair.
-/
theorem bell_forecast_value (p : ℝ) :
    stateWinProb1 bellω p (fun x z => if x then 1 else algebraMap ℝ (Q2 →L[ℂ] Q2) (sgn z))
      (fun y => algebraMap ℝ (Q2 →L[ℂ] Q2) (sgn y)) = (1 + p) / 2 := by
  have h := forecastStrategy_value p bellPair norm_bellPair
  rw [qWinProb1_eq] at h
  rw [stateWinProb1_eq bellω bellω_one]
  exact h

/-- **Theorem 5, the value is reached on one Bell pair**: `max{(2 + √2)/4, (1 + p)/2}`, with local
two-outcome measurements. -/
theorem bell_case1_attains (p : ℝ) :
    ∃ (Aop : Bool → Bool → Q2 →L[ℂ] Q2) (B : Bool → Q2 →L[ℂ] Q2),
      (∀ x z, IsMeas (Aop x z) ∧ OnAlice (Aop x z)) ∧ (∀ y, IsMeas (B y) ∧ OnBob (B y)) ∧
      stateWinProb1 bellω p Aop B = max ((2 + Real.sqrt 2) / 4) ((1 + p) / 2) := by
  rcases le_total ((2 + Real.sqrt 2) / 4) ((1 + p) / 2) with h | h
  · refine ⟨_, _, fun x z => ⟨?_, ?_⟩, fun y => ⟨isMeas_algebraMap_sgn y, onBob_algebraMap _⟩,
      by rw [bell_forecast_value, max_eq_right h]⟩
    · cases x
      · exact isMeas_algebraMap_sgn z
      · exact isMeas_of_isObservable ⟨IsSelfAdjoint.one _, by simp⟩
    · cases x
      · exact onAlice_algebraMap _
      · exact onAlice_one
  · exact ⟨_, _,
      fun x _ => ⟨isMeas_of_isObservable (chshAlice_isObservable x), onAlice_chshAlice x⟩,
      fun y => ⟨isMeas_of_isObservable (chshBob_isObservable y), onBob_chshBob y⟩,
      by rw [bell_case1_value, max_eq_left h]⟩

/-- Bob's measurement in `G_h` on the Bell pair: his CHSH observable for `y`, with the sign flipped
when `h = 1`. -/
noncomputable def ghBob (y h : Bool) : Q2 →L[ℂ] Q2 := if h then -chshBob y else chshBob y

/-- **Proposition 8, the bound is reached**: one Bell pair, Alice measuring `Z` or `X` (she ignores
the signal) and Bob his CHSH observables, flipped when `h = 1`, wins `G_h` with probability
`(2 + √2)/4`, for every action kernel `K`; the Bell state is a state, and the operators are
commuting two-outcome measurements. -/
theorem gh_bell_value {Z : Type*} [Fintype Z] {K : Bool → Z → ℝ} (hK : IsChannel K) :
    ghWinProb bellω K (fun x _ => chshAlice x) ghBob = (2 + Real.sqrt 2) / 4 ∧
      bellω 1 = 1 ∧ (∀ T, 0 ≤ T → 0 ≤ bellω T) ∧ (∀ x, IsMeas (chshAlice x)) ∧
      (∀ y h, IsMeas (ghBob y h)) ∧ ∀ x y h, Commute (chshAlice x) (ghBob y h) := by
  have hc : ∀ x y, Commute (chshAlice x) (chshBob y) := fun x y => by
    cases x <;> exact aliceObs_commute_bobObs _ _ _ _
  refine ⟨?_, bellω_one, bellω_nonneg, fun x => isMeas_of_isObservable (chshAlice_isObservable x),
    fun y h => ?_, fun x y h => ?_⟩
  · rw [ghWinProb_eq bellω bellω_one hK]
    have hA : ∀ x, ghAvgA K (fun x (_ : Z) => chshAlice x) x = chshAlice x := fun x => by
      rw [ghAvgA, ← sum_smul, ← sum_div, sum_add_distrib, hK.2 false, hK.2 true]; norm_num
    have hB : ∀ y, ghAvgB ghBob y = chshBob y := fun y => by
      simp only [ghAvgB, ghBob, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add]
      rw [← two_smul ℝ, smul_smul]; norm_num
    simp only [hA, hB]
    have h := bellPair_attains_tsirelson.1
    have he : ∀ x y, bellω (chshAlice x * chshBob y) =
        RCLike.re ⟪bellPair, chshAlice x (chshBob y bellPair)⟫_ℂ := fun x y => rfl
    simp only [he]
    simp only [Fintype.sum_bool] at h ⊢
    linarith
  · have := isMeas_of_isObservable (chshBob_isObservable y)
    unfold ghBob; split_ifs
    · exact isMeas_neg this
    · exact this
  · unfold ghBob; split_ifs
    · exact (hc x y).neg_right
    · exact hc x y

/-- Bob's measurements in `G_h` act on his qubit only. -/
theorem onBob_ghBob (y h : Bool) : OnBob (ghBob y h) := by
  unfold ghBob; split_ifs
  · exact (onBob_chshBob y).neg
  · exact onBob_chshBob y

/-! ### The classical value of CHSH with a forecast of Bob's answer -/

section Classical

variable {Z : Type*} [Fintype Z]

/-- The payoff of a pair of plans in CHSH with a forecast of Bob's answer. -/
theorem chshGame_UA (K : Bool → Z → ℝ) (f : Bool → Z → Bool) (g : Bool → Bool) :
    UA chshGame K f g = ∑ x : Bool, ∑ y : Bool, ∑ z, 1 / 4 * K (g y) z *
      (if (f x z ^^ g y) = (x && y) then 1 else 0) := rfl

variable [DecidableEq Z]

/-- In CHSH no pair of fixed plans wins with probability above `3/4`. -/
theorem VC_chsh_le : VC chshGame ≤ 3 / 4 := by
  refine sup'_le _ _ fun fg _ => ?_
  obtain ⟨f, g⟩ := fg
  simp only [UC, chshGame, xorGame, Fintype.sum_bool]
  cases hf0 : f false <;> cases hf1 : f true <;> cases hg0 : g false <;> cases hg1 : g true <;>
    simp <;> norm_num

/-- In CHSH, `R_A = 1/2`. -/
theorem xorRA_chsh : xorRA (fun _ _ => (1 / 4 : ℝ)) (fun x y => x && y) = 1 / 2 := by
  simp [xorRA, xorRow, xorW, sgn]
  norm_num

/-- **Theorem 10, the predictor alone**: in CHSH, with a forecast of Bob's answer through any kernel
`K`, the best plan wins `(1 + p̄)/2`, with `p̄ = (1 + η(K))/2`. -/
theorem VA_chsh {K : Bool → Z → ℝ} (hK : IsChannel K) :
    VA chshGame K = (1 + (1 + kerEta K) / 2) / 2 := by
  refine le_antisymm ?_ ?_
  · have h := (xor_gain_bounds (μ := fun _ _ => (1 / 4 : ℝ)) (hμ0 := fun _ _ => by norm_num)
      (hμ1 := by simp; norm_num) (f := fun x y => x && y) hK).2
    rw [xorRA_chsh] at h
    have hc : VC chshGame ≤ 3 / 4 := VC_chsh_le
    change VA chshGame K ≤ VC chshGame + kerEta K * (1 / 2) / 2 at h
    linarith
  · -- Bob answers `b = y`; Alice answers `0` when `x = 1` and the likelier `b` when `x = 0`.
    have hz : ∀ z, ∑ x : Bool, ∑ y : Bool, 1 / 4 * K y z *
        (if ((if x then false else decide (kerDiff K z < 0)) ^^ y) = (x && y) then (1 : ℝ) else 0) =
        1 / 4 * ((K false z + K true z) / 2 + |kerDiff K z|) + 1 / 4 * (K false z + K true z) := by
      intro z
      simp only [Fintype.sum_bool]
      unfold kerDiff
      by_cases h : (K false z - K true z) / 2 < 0
      · rw [abs_of_neg h]; simp [h]; ring
      · rw [abs_of_nonneg (not_lt.1 h)]; simp [h]; ring
    have e2 : ∑ z, ((K false z + K true z) / 2 + |kerDiff K z|) = 1 + kerEta K := by
      rw [sum_add_distrib, ← sum_div, sum_add_distrib, hK.2, hK.2, kerEta]; norm_num
    have e3 : ∑ z, (K false z + K true z) = 2 := by
      rw [sum_add_distrib, hK.2, hK.2]; norm_num
    refine le_trans (le_of_eq ?_)
      (UA_le_VA chshGame K (fun x z => if x then false else decide (kerDiff K z < 0)) id)
    rw [chshGame_UA]
    simp only [id]
    rw [sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm, sum_congr rfl fun z _ => hz z,
      sum_add_distrib, ← mul_sum, ← mul_sum, e2, e3]
    ring

end Classical

end QubitsOrAIPredictor
