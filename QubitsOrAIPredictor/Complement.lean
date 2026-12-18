/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import QubitsOrAIPredictor.OperatorBounds

/-!
# Complements: an AI predictor of Bob's private bit plus any shared state

The upper bound of Theorem 6 of the paper: with a forecast of Bob's private bit, any state on any
unital C⋆-algebra and any commuting two-outcome measurements, the team wins CHSH with probability
at most `(1 + √(p² + (1 − p)²))/2` (given the forecast, the value is that of Lawson, Linden
and Popescu, arXiv:1011.6245), which exceeds both `(1 + p)/2` and `(2 + √2)/4` for
`1/2 < p < 1`. At `p = 1/2` the forecast carries nothing and the bound is Tsirelson's (Lett. Math.
Phys. 4 (1980)), used in Corollary 4 and Proposition 8.
-/

@[expose] public section

namespace QubitsOrAIPredictor

open Finset

/-! ### The winning probability as a sum of correlations -/

section XorForm

variable {A : Type*} [CStarAlgebra A]

/-- **Theorem 6, the winning probability**: `Pr[win] = 1/2 + 1/2 ∑ π(x, z, y) (−1)^{xy} ω(A_xz B_y)`
with `π(x, z, y) = ¼ K_p(z | y)`, for any normalized linear functional `ω`; the single-party
terms cancel. -/
theorem stateWinProb2_xor_form (ω : A →ₗ[ℝ] ℝ) (hω1 : ω 1 = 1) (p : ℝ) (Aop : Bool → Bool → A)
    (B : Bool → A) :
    stateWinProb2 ω p Aop B = 1 / 2 + 1 / 2 * ∑ x : Bool, ∑ z : Bool, ∑ y : Bool,
      (1 / 4 : ℝ) * channel p y z * sgn (x && y) * ω (Aop x z * B y) := by
  simp only [stateWinProb2, Fintype.sum_bool, omega_outc, hω1, wins, channel, sgn]
  simp
  ring

/-- The parallelogram law for Bob's combinations: `ω(L₊²) + ω(L₋²) = 2α² ω(B₀²) + 2β² ω(B₁²)` for
`L± = α B₀ ± β B₁`; the cross terms cancel, with no commutation needed. -/
theorem state_parallelogram (ω : A →ₗ[ℝ] ℝ) (B0 B1 : A) (α β : ℝ) :
    ω ((α • B0 + β • B1) * (α • B0 + β • B1)) + ω ((α • B0 - β • B1) * (α • B0 - β • B1)) =
      2 * α ^ 2 * ω (B0 * B0) + 2 * β ^ 2 * ω (B1 * B1) := by
  have e : (α • B0 + β • B1) * (α • B0 + β • B1) + (α • B0 - β • B1) * (α • B0 - β • B1) =
      (2 * α ^ 2) • (B0 * B0) + (2 * β ^ 2) • (B1 * B1) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    module
  rw [← map_add, e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

end XorForm

/-! ### The bound for any state, and Tsirelson's bound -/

section AnyState

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A Cauchy–Schwarz step for a state: if a two-outcome measurement `T` commutes with a self-adjoint
`L`, then `2t ω(T L) ≤ t² + ω(L²)` for every real `t`, from `0 ≤ ω((t T − L)²)` and `T² ≤ 1`. -/
theorem two_mul_state_le (ω : A →ₗ[ℝ] ℝ) (hω : ∀ T, 0 ≤ T → 0 ≤ ω T) (hω1 : ω 1 = 1) {T L : A}
    (hT : IsMeas T) (hL : IsSelfAdjoint L) (hc : Commute T L) (t : ℝ) :
    2 * t * ω (T * L) ≤ t ^ 2 + ω (L * L) := by
  have h1 : 0 ≤ ω (star (t • T - L) * (t • T - L)) := hω _ (star_mul_self_nonneg _)
  have h2 : 0 ≤ ω (1 - T * T) := hω _ (one_sub_sq_nonneg hT)
  have hLT : L * T = T * L := hc.eq.symm
  have e : star (t • T - L) * (t • T - L) = t ^ 2 • (T * T) - (2 * t) • (T * L) + L * L := by
    rw [star_sub, star_smul, star_trivial, hT.1.star_eq, hL.star_eq]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hLT]
    module
  rw [e, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
  rw [map_sub, hω1] at h2
  nlinarith [sq_nonneg t]

/-- **Theorem 6, the upper bound for any state**: for any state `ω` on any unital C⋆-algebra and any
two-outcome measurements, Alice's commuting with Bob's, the case-2 winning probability is at most
`(1 + √(p² + (1 − p)²))/2`, for every real `p`. -/
theorem complement_bound (p : ℝ) (ω : A →ₗ[ℝ] ℝ)
    (hω : ∀ T, 0 ≤ T → 0 ≤ ω T) (hω1 : ω 1 = 1) (Aop : Bool → Bool → A) (B : Bool → A)
    (hA : ∀ x z, IsMeas (Aop x z)) (hB : ∀ y, IsMeas (B y))
    (hcomm : ∀ x z y, Commute (Aop x z) (B y)) :
    stateWinProb2 ω p Aop B ≤ (1 + Real.sqrt (p ^ 2 + (1 - p) ^ 2)) / 2 := by
  set s := Real.sqrt (p ^ 2 + (1 - p) ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (p - 1 / 2)])
  have hs2 : s ^ 2 = p ^ 2 + (1 - p) ^ 2 := Real.sq_sqrt (by positivity)
  set B0 := B false
  set B1 := B true
  -- Bob's combinations are self-adjoint and commute with each of Alice's operators
  have sa : ∀ α β : ℝ, IsSelfAdjoint (α • B0 + β • B1) ∧ IsSelfAdjoint (α • B0 - β • B1) :=
    fun α β => ⟨((IsSelfAdjoint.all α).smul (hB false).1).add
        ((IsSelfAdjoint.all β).smul (hB true).1),
      ((IsSelfAdjoint.all α).smul (hB false).1).sub ((IsSelfAdjoint.all β).smul (hB true).1)⟩
  have cm : ∀ x z (α β : ℝ), Commute (Aop x z) (α • B0 + β • B1) ∧
      Commute (Aop x z) (α • B0 - β • B1) := fun x z α β =>
    ⟨((hcomm x z false).smul_right α).add_right ((hcomm x z true).smul_right β),
      ((hcomm x z false).smul_right α).sub_right ((hcomm x z true).smul_right β)⟩
  -- the Cauchy–Schwarz step for each of Alice's four operators, with `t = s`
  have k1 := two_mul_state_le ω hω hω1 (hA false false) (sa p (1 - p)).1 (cm _ _ _ _).1 s
  have k2 := two_mul_state_le ω hω hω1 (hA true false) (sa p (1 - p)).2 (cm _ _ _ _).2 s
  have k3 := two_mul_state_le ω hω hω1 (hA false true) (sa (1 - p) p).1 (cm _ _ _ _).1 s
  have k4 := two_mul_state_le ω hω hω1 (hA true true) (sa (1 - p) p).2 (cm _ _ _ _).2 s
  -- the parallelogram law and `B_y² ≤ 1`
  have q1 := state_parallelogram ω B0 B1 p (1 - p)
  have q2 := state_parallelogram ω B0 B1 (1 - p) p
  have b0 : ω (B0 * B0) ≤ 1 := by
    have := hω _ (one_sub_sq_nonneg (hB false)); rw [map_sub, hω1] at this; linarith
  have b1 : ω (B1 * B1) ≤ 1 := by
    have := hω _ (one_sub_sq_nonneg (hB true)); rw [map_sub, hω1] at this; linarith
  have he : ∑ x : Bool, ∑ z : Bool, ∑ y : Bool,
      (1 / 4 : ℝ) * channel p y z * sgn (x && y) * ω (Aop x z * B y) =
      1 / 4 * (ω (Aop false false * (p • B0 + (1 - p) • B1)) +
        ω (Aop true false * (p • B0 - (1 - p) • B1)) +
        ω (Aop false true * ((1 - p) • B0 + p • B1)) +
        ω (Aop true true * ((1 - p) • B0 - p • B1))) := by
    simp only [Fintype.sum_bool, channel, sgn, mul_add, mul_sub, mul_smul_comm, map_add, map_sub,
      map_smul, smul_eq_mul, B0, B1]
    simp
    ring
  rw [stateWinProb2_xor_form ω hω1, he]
  have hsum : 2 * s * (ω (Aop false false * (p • B0 + (1 - p) • B1)) +
        ω (Aop true false * (p • B0 - (1 - p) • B1)) +
        ω (Aop false true * ((1 - p) • B0 + p • B1)) +
        ω (Aop true true * ((1 - p) • B0 - p • B1))) ≤ 8 * s ^ 2 := by
    nlinarith [sq_nonneg p, sq_nonneg (1 - p)]
  have : ω (Aop false false * (p • B0 + (1 - p) • B1)) +
        ω (Aop true false * (p • B0 - (1 - p) • B1)) +
        ω (Aop false true * ((1 - p) • B0 + p • B1)) +
        ω (Aop true true * ((1 - p) • B0 - p • B1)) ≤ 4 * s := by
    by_contra hc
    nlinarith [not_le.1 hc]
  linarith

/-- **Tsirelson's bound for any state** (Tsirelson 1980): for any state `ω` on any unital C⋆-algebra
and any two-outcome measurements `A x`, `B y`, Alice's commuting with Bob's, the CHSH winning
probability is at most `(2 + √2)/4`. This is the bound of Theorem 6 at `p = 1/2`, where the
forecast carries nothing. -/
theorem tsirelson_anyState (ω : A →ₗ[ℝ] ℝ) (hω : ∀ T, 0 ≤ T → 0 ≤ ω T) (hω1 : ω 1 = 1)
    (Aop : Bool → A) (B : Bool → A) (hA : ∀ x, IsMeas (Aop x)) (hB : ∀ y, IsMeas (B y))
    (hcomm : ∀ x y, Commute (Aop x) (B y)) :
    ∑ x : Bool, ∑ y : Bool, (1 / 4 : ℝ) *
      ∑ a : Bool, ∑ b : Bool, (if wins x y a b then ω (outc (Aop x) a * outc (B y) b) else 0) ≤
      (2 + Real.sqrt 2) / 4 := by
  have h := complement_bound (1 / 2) ω hω hω1 (fun x _ => Aop x) B
    (fun x _ => hA x) hB (fun x _ y => hcomm x y)
  have he : stateWinProb2 ω (1 / 2) (fun x _ => Aop x) B = ∑ x : Bool, ∑ y : Bool, (1 / 4 : ℝ) *
      ∑ a : Bool, ∑ b : Bool, (if wins x y a b then ω (outc (Aop x) a * outc (B y) b) else 0) := by
    simp only [stateWinProb2, Fintype.sum_bool, channel]; simp; ring
  have hs : Real.sqrt ((1 / 2 : ℝ) ^ 2 + (1 - 1 / 2) ^ 2) = Real.sqrt 2 / 2 := by
    rw [show ((1 / 2 : ℝ) ^ 2 + (1 - 1 / 2) ^ 2) = 2 / 4 by norm_num, Real.sqrt_div' _
        (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [he, hs] at h
  linarith

end AnyState

/-! ### The value exceeds both others -/

/-- **Theorem 6, the comparison**: for `1/2 < p < 1`, `(1 + √(p² + (1 − p)²))/2` exceeds both
`(1 + p)/2`, the value of the predictor alone, and `(2 + √2)/4`, the value of a shared state
alone. -/
theorem complement_value_gt {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    (1 + p) / 2 < (1 + Real.sqrt (p ^ 2 + (1 - p) ^ 2)) / 2 ∧
      (2 + Real.sqrt 2) / 4 < (1 + Real.sqrt (p ^ 2 + (1 - p) ^ 2)) / 2 := by
  constructor
  · have : p < Real.sqrt (p ^ 2 + (1 - p) ^ 2) := by
      rw [Real.lt_sqrt (by linarith)]; nlinarith
    linarith
  · have h2 : Real.sqrt 2 / 2 < Real.sqrt (p ^ 2 + (1 - p) ^ 2) := by
      rw [Real.lt_sqrt (by positivity), div_pow, Real.sq_sqrt (by norm_num)]; nlinarith
    linarith

/-! ### The tensor-product model -/

section Density

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker ComplexOrder

/-- **Theorem 6, the upper bound in the tensor-product model**: for any density matrix `ρ` on a
pair of finite-dimensional systems and local two-outcome measurements `a x z ⊗ I` and `I ⊗ b y`,
the case-2 winning probability is at most `(1 + √(p² + (1 − p)²))/2`. -/
theorem complement_bound_tensor {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ℝ) (ρ : Matrix (ι × κ) (ι × κ) ℂ)
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (a : Bool → Bool → Matrix ι ι ℂ)
    (b : Bool → Matrix κ κ ℂ) (ha : ∀ x z, IsMeas (a x z)) (hb : ∀ y, IsMeas (b y)) :
    stateWinProb2 (densityState ρ) p (fun x z => a x z ⊗ₖ (1 : Matrix κ κ ℂ))
        (fun y => (1 : Matrix ι ι ℂ) ⊗ₖ b y) ≤ (1 + Real.sqrt (p ^ 2 + (1 - p) ^ 2)) / 2 :=
  complement_bound p (densityState ρ)
    (fun _ hT => densityState_nonneg hρ hT) (densityState_one hρ1) _ _
    (fun x z => isMeas_kron_one (ha x z)) (fun y => isMeas_one_kron (hb y))
    (fun x z y => commute_kron_one_one_kron (a x z) (b y))

end Density

end QubitsOrAIPredictor
