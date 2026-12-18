/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import QubitsOrAIPredictor.OperatorBounds

/-!
# The max law: an AI predictor of Bob's answer plus any shared state

The upper bound of Theorem 5 of the paper: with a forecast of Bob's answer of accuracy `p ≥ 1/2`,
any state on any unital C⋆-algebra and any commuting two-outcome measurements, the team wins CHSH
with probability at most `max{(2 + √2)/4, (1 + p)/2}`; the tensor-product model with a density
matrix is a special case. The winning probability is `1/2 + ω(J)/16` for one operator `J`, and
`J ≤ 4 max{√2, 2p}` by Alice's best reply and the bound on Bob's two measurements.
-/

@[expose] public section

namespace QubitsOrAIPredictor

open Finset

/-! ### The winning probability through one operator -/

section BiasOp

variable {A : Type*} [CStarAlgebra A]

/-- The operator `J` of case 1, with `c = 2p − 1`: the team wins with probability `1/2 + ω(J)/16`.
Here `Aop x z` is Alice's measurement on input `x` and forecast `z`, and `B y` is Bob's. -/
noncomputable def biasOp (c : ℝ) (Aop : Bool → Bool → A) (B : Bool → A) : A :=
  Aop false false * (B false + B true + algebraMap ℝ A (2 * c)) +
    Aop true false * (B false - B true) +
    (Aop false true * (B false + B true + algebraMap ℝ A (-(2 * c))) +
    Aop true true * (B false - B true))

/-- **Theorem 5, the winning probability**: `Pr[win] = 1/2 + ω(J)/16`, for any normalized linear
functional `ω`. -/
theorem stateWinProb1_eq (ω : A →ₗ[ℝ] ℝ) (hω1 : ω 1 = 1) (p : ℝ) (Aop : Bool → Bool → A)
    (B : Bool → A) :
    stateWinProb1 ω p Aop B = 1 / 2 + 1 / 16 * ω (biasOp (2 * p - 1) Aop B) := by
  have hr : ∀ (T : A) (r : ℝ), ω (T * algebraMap ℝ A r) = r * ω T := by
    intro T r
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
  simp only [stateWinProb1, Fintype.sum_bool, omega_outc, hω1, wins, channel, Case.target, sgn,
    biasOp, mul_add, mul_sub, map_add, map_sub, hr]
  simp
  ring

end BiasOp

/-! ### The bound for any state -/

section AnyState

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- `1/2 + ¼ max{√2, 2p} = max{(2 + √2)/4, (1 + p)/2}`. -/
theorem maxLaw_value_eq (p : ℝ) :
    1 / 2 + 1 / 4 * max (Real.sqrt 2) (2 * p) = max ((2 + Real.sqrt 2) / 4) ((1 + p) / 2) := by
  rcases le_total (Real.sqrt 2) (2 * p) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring

/-- **Theorem 5, the operator inequality**: for commuting two-outcome measurements,
`J ≤ 4 max{√2, 1 + c}` in the order of the C⋆-algebra, for `c ≥ 0`. -/
theorem biasOp_le {c : ℝ} (hc : 0 ≤ c) (Aop : Bool → Bool → A) (B : Bool → A)
    (hA : ∀ x z, IsMeas (Aop x z)) (hB : ∀ y, IsMeas (B y))
    (hcomm : ∀ x z y, Commute (Aop x z) (B y)) :
    biasOp c Aop B ≤ algebraMap ℝ A (4 * max (Real.sqrt 2) (1 + c)) := by
  have hS : IsSelfAdjoint (B false + B true) := (hB false).1.add (hB true).1
  have hD : IsSelfAdjoint (B false - B true) := (hB false).1.sub (hB true).1
  have hK : ∀ r : ℝ, IsSelfAdjoint (B false + B true + algebraMap ℝ A r) :=
    fun r => hS.add (IsSelfAdjoint.algebraMap A (.all r))
  have cK : ∀ x z (r : ℝ), Commute (Aop x z) (B false + B true + algebraMap ℝ A r) :=
    fun x z r => ((hcomm x z false).add_right (hcomm x z true)).add_right
      (Algebra.commute_algebraMap_right r _)
  have cD : ∀ x z, Commute (Aop x z) (B false - B true) :=
    fun x z => (hcomm x z false).sub_right (hcomm x z true)
  have t1 := mul_le_abs_of_commute (hA false false) (hK (2 * c)) (cK _ _ _)
  have t2 := mul_le_abs_of_commute (hA true false) hD (cD _ _)
  have t3 := mul_le_abs_of_commute (hA false true) (hK (-(2 * c))) (cK _ _ _)
  have t4 := mul_le_abs_of_commute (hA true true) hD (cD _ _)
  have hb := bob_bound (hB false) (hB true) hc
  calc biasOp c Aop B ≤ CFC.abs (B false + B true + algebraMap ℝ A (2 * c)) +
        CFC.abs (B false - B true) + (CFC.abs (B false + B true + algebraMap ℝ A (-(2 * c))) +
        CFC.abs (B false - B true)) :=
          add_le_add (add_le_add t1 t2) (add_le_add t3 t4)
    _ = CFC.abs (B false + B true + algebraMap ℝ A (2 * c)) +
        CFC.abs (B false + B true + algebraMap ℝ A (-(2 * c))) +
        (CFC.abs (B false - B true) + CFC.abs (B false - B true)) := by abel
    _ ≤ _ := hb

/-- **Theorem 5, the upper bound for any state**: for any state `ω` on any unital C⋆-algebra and
any two-outcome measurements, Alice's commuting with Bob's, the case-1 winning probability is at
most `max{(2 + √2)/4, (1 + p)/2}`, for every real `p ≥ 1/2`. -/
theorem maxLaw_bound {p : ℝ} (hp : 1 / 2 ≤ p) (ω : A →ₗ[ℝ] ℝ)
    (hω : ∀ T, 0 ≤ T → 0 ≤ ω T) (hω1 : ω 1 = 1) (Aop : Bool → Bool → A) (B : Bool → A)
    (hA : ∀ x z, IsMeas (Aop x z)) (hB : ∀ y, IsMeas (B y))
    (hcomm : ∀ x z y, Commute (Aop x z) (B y)) :
    stateWinProb1 ω p Aop B ≤ max ((2 + Real.sqrt 2) / 4) ((1 + p) / 2) := by
  have hle := biasOp_le (c := 2 * p - 1) (by linarith) Aop B hA hB hcomm
  have h := hω _ (sub_nonneg.2 hle)
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, hω1, smul_eq_mul, mul_one,
    show (1 + (2 * p - 1)) = 2 * p by ring] at h
  rw [stateWinProb1_eq ω hω1, ← maxLaw_value_eq]
  linarith

end AnyState

/-! ### The tensor-product model -/

section Density

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker ComplexOrder

/-- **Theorem 5, the upper bound in the tensor-product model**: Alice and Bob hold
finite-dimensional systems `ι` and `κ` and share any density matrix `ρ` on `ι × κ`; Alice measures
`a x z ⊗ I` and Bob `I ⊗ b y`, any two-outcome measurements. The case-1 winning probability, by
Born's rule, is at most `max{(2 + √2)/4, (1 + p)/2}`. -/
theorem maxLaw_bound_tensor {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {p : ℝ} (hp : 1 / 2 ≤ p) (ρ : Matrix (ι × κ) (ι × κ) ℂ)
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (a : Bool → Bool → Matrix ι ι ℂ)
    (b : Bool → Matrix κ κ ℂ) (ha : ∀ x z, IsMeas (a x z)) (hb : ∀ y, IsMeas (b y)) :
    stateWinProb1 (densityState ρ) p (fun x z => a x z ⊗ₖ (1 : Matrix κ κ ℂ))
        (fun y => (1 : Matrix ι ι ℂ) ⊗ₖ b y) ≤ max ((2 + Real.sqrt 2) / 4) ((1 + p) / 2) :=
  maxLaw_bound hp (densityState ρ)
    (fun _ hT => densityState_nonneg hρ hT) (densityState_one hρ1) _ _
    (fun x z => isMeas_kron_one (ha x z)) (fun y => isMeas_one_kron (hb y))
    (fun x z y => commute_kron_one_one_kron (a x z) (b y))

end Density

end QubitsOrAIPredictor
