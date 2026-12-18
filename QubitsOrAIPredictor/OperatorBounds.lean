/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import QubitsOrAIPredictor.Defs

/-!
# States and two-outcome measurements: operator bounds

Facts about two-outcome measurements `−1 ≤ T ≤ 1` and states on a unital C⋆-algebra that the
quantum bounds of Theorems 5, 6, 9 and 10 and of Proposition 8 share: Alice's best reply
`T K ≤ |K|`, the bound on Bob's two measurements (`bob_abs_le`), the POVM elements of a
measurement, and the tensor-product model (density matrices, `a ⊗ I` and `I ⊗ b`) as a special
case of the commuting-operator model. The bound on Bob's measurements uses the operator
monotonicity of the square root (Löwner, Math. Z. 38 (1934); Heinz, Math. Ann. 123 (1951)),
through Mathlib's `CFC.sqrt_le_sqrt`.
-/

@[expose] public section

namespace QubitsOrAIPredictor

open Finset

/-! ### Two scalar facts -/

/-- **Theorem 5, the scalar inequality**: for `|s| ≤ 2` and `c ≥ 0`,
`|s + 2c| + |s − 2c| + 2√(4 − s²) ≤ 4 max{√2, 1 + c}`. -/
theorem scalar_bound {s c : ℝ} (hs1 : -2 ≤ s) (hs2 : s ≤ 2) (hc : 0 ≤ c) :
    |s + 2 * c| + |s - 2 * c| + 2 * Real.sqrt (4 - s * s) ≤ 4 * max (Real.sqrt 2) (1 + c) := by
  set t := Real.sqrt (4 - s * s) with ht_def
  have h4 : 0 ≤ 4 - s * s := by nlinarith
  have ht2 : t ^ 2 = 4 - s * s := Real.sq_sqrt h4
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2' : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hpair : |s| + t ≤ 2 * Real.sqrt 2 := by
    have hsq : (|s| + t) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
      have := sq_abs s
      nlinarith [sq_nonneg (|s| - t)]
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2 |> fun h => by
      have := abs_nonneg s; linarith [le_abs_self (|s| + t)]
  have ht2' : t ≤ 2 := by nlinarith
  have hm1 := le_max_left (Real.sqrt 2) (1 + c)
  have hm2 := le_max_right (Real.sqrt 2) (1 + c)
  rcases le_total (|s|) (2 * c) with h | h
  · have e : |s + 2 * c| + |s - 2 * c| = 4 * c := by
      rw [abs_le] at h
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
    rw [e]; nlinarith
  · have e : |s + 2 * c| + |s - 2 * c| = 2 * |s| := by
      rcases le_total 0 s with h0 | h0
      · rw [abs_of_nonneg h0] at h ⊢
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_nonpos h0] at h ⊢
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    rw [e]; nlinarith

/-- `√(4 − s²) = 2 √(1 − (|s|/2)²)`. -/
theorem sqrt_four_sub (s : ℝ) : Real.sqrt (4 - s * s) = 2 * Real.sqrt (1 - (|s| / 2) ^ 2) := by
  have h : 4 - s * s = 2 ^ 2 * (1 - (|s| / 2) ^ 2) := by
    have : |s| ^ 2 = s * s := by rw [sq_abs]; ring
    nlinarith [this]
  rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

section Measurement

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {Z : Type*} [Fintype Z]

/-! ### Two-outcome measurements -/

/-- The identity is a two-outcome measurement (a constant answer). -/
theorem isMeas_one : IsMeas (1 : A) :=
  ⟨IsSelfAdjoint.one A, (neg_nonpos.2 zero_le_one).trans zero_le_one, le_rfl⟩

/-- The negative of a two-outcome measurement is one (the answers exchanged). -/
theorem isMeas_neg {T : A} (hT : IsMeas T) : IsMeas (-T) :=
  ⟨hT.1.neg, neg_le_neg hT.2.2, by simpa using neg_le_neg hT.2.1⟩

/-- A convex combination of two-outcome measurements is one. -/
theorem isMeas_convex_sum (c : Z → ℝ) (hc0 : ∀ z, 0 ≤ c z) (hc1 : ∑ z, c z = 1) (T : Z → A)
    (hT : ∀ z, IsMeas (T z)) : IsMeas (∑ z, c z • T z) := by
  have hone : ∑ z, c z • (1 : A) = 1 := by rw [← sum_smul, hc1, one_smul]
  refine ⟨isSelfAdjoint_sum _ fun z _ => (IsSelfAdjoint.all (c z)).smul (hT z).1, ?_, ?_⟩
  · have : ∑ z, c z • T z - -1 = ∑ z, c z • (T z - -1) := by
      rw [eq_comm]; simp only [smul_sub, sum_sub_distrib, smul_neg, sum_neg_distrib, hone]
    rw [← sub_nonneg, this]
    exact sum_nonneg fun z _ => smul_nonneg (hc0 z) (sub_nonneg.2 (hT z).2.1)
  · have : 1 - ∑ z, c z • T z = ∑ z, c z • (1 - T z) := by
      rw [eq_comm]; simp only [smul_sub, sum_sub_distrib, hone]
    rw [← sub_nonneg, this]
    exact sum_nonneg fun z _ => smul_nonneg (hc0 z) (sub_nonneg.2 (hT z).2.2)

/-- Half the difference of two two-outcome measurements is one. -/
theorem isMeas_half_sub {T U : A} (hT : IsMeas T) (hU : IsMeas U) :
    IsMeas ((1 / 2 : ℝ) • (T - U)) := by
  refine ⟨(IsSelfAdjoint.all _).smul (hT.1.sub hU.1), ?_, ?_⟩
  · have : (1 / 2 : ℝ) • (T - U) - -1 = (1 / 2 : ℝ) • ((T - -1) + (1 - U)) := by
      module
    rw [← sub_nonneg, this]
    exact smul_nonneg (by norm_num) (add_nonneg (sub_nonneg.2 hT.2.1) (sub_nonneg.2 hU.2.2))
  · have : 1 - (1 / 2 : ℝ) • (T - U) = (1 / 2 : ℝ) • ((1 - T) + (U - -1)) := by
      module
    rw [← sub_nonneg, this]
    exact smul_nonneg (by norm_num) (add_nonneg (sub_nonneg.2 hT.2.2) (sub_nonneg.2 hU.2.1))

/-- `T² ≤ 1` for a two-outcome measurement. -/
theorem one_sub_sq_nonneg {B : A} (hB : IsMeas B) : 0 ≤ 1 - B * B := by
  have h1 : 0 ≤ 1 - B := sub_nonneg.2 hB.2.2
  have h2 : 0 ≤ 1 + B := by have := hB.2.1; rw [neg_le_iff_add_nonneg'] at this; exact this
  have : 1 - B * B = (1 - B) * (1 + B) := by noncomm_ring
  rw [this]
  exact Commute.mul_nonneg h1 h2
    ((Commute.one_right _).add_right ((Commute.one_left B).sub_left (Commute.refl B)))

/-! ### Alice's best reply and the bound on Bob's two measurements -/

/-- `|S + r| = f(S)` with `f(s) = |s + r|` (continuous functional calculus). -/
theorem abs_eq_cfc_shift {S : A} (hS : IsSelfAdjoint S) (r : ℝ) :
    CFC.abs (S + algebraMap ℝ A r) = cfc (fun s : ℝ => |s + r|) S := by
  have h1 : S + algebraMap ℝ A r = cfc (fun s : ℝ => s + r) S := by
    rw [cfc_add_const r (fun s => s) S, cfc_id' ℝ S]
  have hsa : IsSelfAdjoint (S + algebraMap ℝ A r) := by
    rw [h1]; exact cfc_predicate _ _
  rw [CFC.abs_eq_cfc_norm _ hsa, h1, ← cfc_comp' (fun s : ℝ => ‖s‖) (fun s : ℝ => s + r) S]
  rfl

/-- `√(4 − S²) = f(S)` with `f(s) = √(4 − s²)`. -/
theorem sqrt_eq_cfc {S : A} (hS : IsSelfAdjoint S) (h : 0 ≤ algebraMap ℝ A 4 - S * S) :
    CFC.sqrt (algebraMap ℝ A 4 - S * S) = cfc (fun s : ℝ => Real.sqrt (4 - s * s)) S := by
  have h1 : algebraMap ℝ A 4 - S * S = cfc (fun s : ℝ => 4 - s * s) S := by
    rw [cfc_sub (fun _ => (4 : ℝ)) (fun s : ℝ => s * s) S, cfc_const 4 S,
      cfc_mul (fun s : ℝ => s) (fun s : ℝ => s) S, cfc_id' ℝ S]
  rw [CFC.sqrt_eq_real_sqrt _ h, cfcₙ_eq_cfc, h1,
    ← cfc_comp' Real.sqrt (fun s : ℝ => 4 - s * s) S]

/-- **Bob's two measurements**: for two-outcome measurements `B₀` and `B₁`, with `S = B₀ + B₁`
and `D = B₀ − B₁`, `|D| ≤ √(4 − S²)`, the right side a function of `S`. From
`S² + D² = 2 B₀² + 2 B₁² ≤ 4` and the operator monotonicity of the square root. -/
theorem bob_abs_le {B0 B1 : A} (h0 : IsMeas B0) (h1 : IsMeas B1) :
    CFC.abs (B0 - B1) ≤ cfc (fun s : ℝ => Real.sqrt (4 - s * s)) (B0 + B1) := by
  set S := B0 + B1 with hSdef
  set D := B0 - B1 with hDdef
  have hS : IsSelfAdjoint S := h0.1.add h1.1
  have hD : IsSelfAdjoint D := h0.1.sub h1.1
  have h4 : (algebraMap ℝ A 4 : A) = 4 := map_ofNat _ 4
  have hDD : D * D ≤ algebraMap ℝ A 4 - S * S := by
    have e : algebraMap ℝ A 4 - S * S - D * D = (1 - B0 * B0) + (1 - B0 * B0) +
        ((1 - B1 * B1) + (1 - B1 * B1)) := by
      rw [h4, hSdef, hDdef, show (4 : A) = 1 + 1 + 1 + 1 by norm_num]; noncomm_ring
    have := add_nonneg (add_nonneg (one_sub_sq_nonneg h0) (one_sub_sq_nonneg h0))
      (add_nonneg (one_sub_sq_nonneg h1) (one_sub_sq_nonneg h1))
    rw [← e] at this
    exact sub_nonneg.1 this
  have hpos : 0 ≤ algebraMap ℝ A 4 - S * S := by
    have : 0 ≤ D * D := by
      have := star_mul_self_nonneg D; rwa [hD.star_eq] at this
    exact this.trans hDD
  rw [← sqrt_eq_cfc hS hpos]
  change CFC.sqrt (star D * D) ≤ _
  rw [hD.star_eq]
  exact CFC.sqrt_le_sqrt _ _ hDD

/-- The spectrum of the sum of two two-outcome measurements lies in `[−2, 2]`. -/
theorem bob_spectrum {B0 B1 : A} (h0 : IsMeas B0) (h1 : IsMeas B1) :
    ∀ x ∈ spectrum ℝ (B0 + B1), -2 ≤ x ∧ x ≤ 2 := by
  have hS : IsSelfAdjoint (B0 + B1) := h0.1.add h1.1
  have hle : B0 + B1 ≤ algebraMap ℝ A 2 := by
    rw [show (algebraMap ℝ A 2 : A) = 1 + 1 by rw [map_ofNat]; norm_num]
    exact add_le_add h0.2.2 h1.2.2
  have hge : algebraMap ℝ A (-2) ≤ B0 + B1 := by
    rw [show (algebraMap ℝ A (-2) : A) = -1 + -1 by rw [map_neg, map_ofNat]; norm_num]
    exact add_le_add h0.2.1 h1.2.1
  intro x hx
  exact ⟨(algebraMap_le_iff_le_spectrum hS).1 hge x hx,
    (le_algebraMap_iff_spectrum_le hS).1 hle x hx⟩

/-- **Theorem 5, Bob's two measurements**: with `S = B₀ + B₁` and `D = B₀ − B₁`,
`|S + 2c| + |S − 2c| + 2|D| ≤ 4 max{√2, 1 + c}` for `c ≥ 0`. -/
theorem bob_bound {B0 B1 : A} (h0 : IsMeas B0) (h1 : IsMeas B1) {c : ℝ} (hc : 0 ≤ c) :
    CFC.abs (B0 + B1 + algebraMap ℝ A (2 * c)) + CFC.abs (B0 + B1 + algebraMap ℝ A (-(2 * c))) +
      (CFC.abs (B0 - B1) + CFC.abs (B0 - B1)) ≤
      algebraMap ℝ A (4 * max (Real.sqrt 2) (1 + c)) := by
  set S := B0 + B1 with hSdef
  set D := B0 - B1 with hDdef
  have hS : IsSelfAdjoint S := h0.1.add h1.1
  have habsD : CFC.abs D ≤ cfc (fun s : ℝ => Real.sqrt (4 - s * s)) S := bob_abs_le h0 h1
  rw [abs_eq_cfc_shift hS, abs_eq_cfc_shift hS]
  have hspec : ∀ x ∈ spectrum ℝ S, -2 ≤ x ∧ x ≤ 2 := bob_spectrum h0 h1
  calc _ ≤ cfc (fun s : ℝ => |s + 2 * c|) S + cfc (fun s : ℝ => |s + -(2 * c)|) S +
        (cfc (fun s : ℝ => Real.sqrt (4 - s * s)) S + cfc (fun s : ℝ => Real.sqrt (4 - s * s)) S) :=
          add_le_add le_rfl (add_le_add habsD habsD)
    _ = cfc (fun s : ℝ => |s + 2 * c| + |s + -(2 * c)| +
          (Real.sqrt (4 - s * s) + Real.sqrt (4 - s * s))) S := by
        have k1 : Continuous (fun s : ℝ => |s + 2 * c|) := by fun_prop
        have k2 : Continuous (fun s : ℝ => |s + -(2 * c)|) := by fun_prop
        have k3 : Continuous (fun s : ℝ => Real.sqrt (4 - s * s)) := by fun_prop
        rw [← cfc_add (a := S) (fun s : ℝ => |s + 2 * c|) (fun s : ℝ => |s + -(2 * c)|)
            k1.continuousOn k2.continuousOn,
          ← cfc_add (a := S) (fun s : ℝ => Real.sqrt (4 - s * s))
            (fun s : ℝ => Real.sqrt (4 - s * s)) k3.continuousOn k3.continuousOn,
          ← cfc_add (a := S) (fun s : ℝ => |s + 2 * c| + |s + -(2 * c)|)
            (fun s : ℝ => Real.sqrt (4 - s * s) + Real.sqrt (4 - s * s))
            (k1.add k2).continuousOn (k3.add k3).continuousOn]
    _ ≤ algebraMap ℝ A (4 * max (Real.sqrt 2) (1 + c)) := by
        have k : Continuous (fun s : ℝ => |s + 2 * c| + |s + -(2 * c)| +
            (Real.sqrt (4 - s * s) + Real.sqrt (4 - s * s))) := by fun_prop
        apply cfc_le_algebraMap _ _ _ _ k.continuousOn hS
        intro x hx
        obtain ⟨a, b⟩ := hspec x hx
        have := scalar_bound a b hc
        rw [← sub_eq_add_neg]; linarith

/-- **Alice's best reply**: a two-outcome measurement `T` that commutes with a self-adjoint `K` has
`T K ≤ |K|`, in any unital C⋆-algebra. -/
theorem mul_le_abs_of_commute {T K : A} (hT : IsMeas T) (hK : IsSelfAdjoint K) (hc : Commute T K) :
    T * K ≤ CFC.abs K := by
  have hp : Commute T K⁺ := ((hc.symm).cfcₙ_real _).symm
  have hn : Commute T K⁻ := ((hc.symm).cfcₙ_real _).symm
  have h1 : 0 ≤ (1 - T) * K⁺ :=
    Commute.mul_nonneg (sub_nonneg.2 hT.2.2) (CFC.posPart_nonneg K)
      ((Commute.one_left _).sub_left hp)
  have h2 : 0 ≤ (1 + T) * K⁻ :=
    Commute.mul_nonneg (by have := hT.2.1; rw [neg_le_iff_add_nonneg'] at this; exact this)
      (CFC.negPart_nonneg K) ((Commute.one_left _).add_left hn)
  have e1 : T * K = T * K⁺ - T * K⁻ := by rw [← mul_sub, CFC.posPart_sub_negPart K hK]
  have e2 : CFC.abs K = K⁺ + K⁻ := (CFC.posPart_add_negPart K hK).symm
  have : CFC.abs K - T * K = (1 - T) * K⁺ + (1 + T) * K⁻ := by
    rw [e1, e2]; noncomm_ring
  exact sub_nonneg.1 (this ▸ add_nonneg h1 h2)

/-! ### States on a measurement -/

/-- The POVM element `(1 ± T)/2` of a two-outcome measurement `T` is positive. -/
theorem outc_nonneg {T : A} (hT : IsMeas T) (a : Bool) : 0 ≤ outc T a := by
  unfold outc sgn
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    have h2 : 0 ≤ 1 + T := by
      have := hT.2.1; rw [neg_le_iff_add_nonneg'] at this; exact this
    exact smul_nonneg (by norm_num) h2
  · simp only [↓reduceIte, neg_smul, one_smul, ← sub_eq_add_neg]
    exact smul_nonneg (by norm_num) (sub_nonneg.2 hT.2.2)

/-- A state is at most one in absolute value on a two-outcome measurement. -/
theorem abs_state_le_one (ω : A →ₗ[ℝ] ℝ) (hω : ∀ T, 0 ≤ T → 0 ≤ ω T) (hω1 : ω 1 = 1) {T : A}
    (hT : IsMeas T) : |ω T| ≤ 1 := by
  have h1 := hω (1 - T) (sub_nonneg.2 hT.2.2)
  have h2 := hω (T - -1) (sub_nonneg.2 hT.2.1)
  rw [map_sub, hω1] at h1
  rw [map_sub, map_neg, hω1] at h2
  rw [abs_le]; constructor <;> linarith

end Measurement

/-! ### The POVM elements of a measurement under a linear functional -/

section Effects

variable {A : Type*} [CStarAlgebra A]

/-- The two POVM elements of a two-outcome measurement sum to `1`. -/
theorem outc_sum (T : A) : ∑ a : Bool, outc T a = 1 := by
  simp only [outc, sgn, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, neg_smul, one_smul,
    ← smul_add]
  rw [show (1 + -T + (1 + T) : A) = (2 : ℝ) • (1 : A) by rw [two_smul]; abel, smul_smul]
  norm_num

/-- The effects of commuting observables commute. -/
theorem commute_outc {T U : A} (h : Commute T U) (a b : Bool) : Commute (outc T a) (outc U b) := by
  unfold outc
  apply Commute.smul_left; apply Commute.smul_right
  apply Commute.add_left
  · exact Commute.one_left _
  · apply Commute.smul_left
    apply Commute.add_right
    · exact Commute.one_right _
    · exact h.smul_right _

/-- A state on a product of two outcome effects, expanded in `1`, `T`, `U` and `TU`. -/
theorem omega_outc (ω : A →ₗ[ℝ] ℝ) (T U : A) (a b : Bool) :
    ω (outc T a * outc U b) =
      1 / 4 * (ω 1 + sgn b * ω U + sgn a * ω T + sgn a * sgn b * ω (T * U)) := by
  simp only [outc, smul_mul_smul_comm, mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm,
    map_add, map_smul, smul_eq_mul]
  ring

/-- The winning part of the joint law in CHSH:
`∑_{a ⊕ b = x y} ω(E_a F_b) = ½ (1 + (−1)^{xy} ω(T U))`. -/
theorem win_sum_outc (ω : A →ₗ[ℝ] ℝ) (hω1 : ω 1 = 1) (x y : Bool) (T U : A) :
    ∑ a : Bool, ∑ b : Bool, (if wins x y a b then ω (outc T a * outc U b) else 0) =
      1 / 2 * (1 + sgn (x && y) * ω (T * U)) := by
  cases x <;> cases y <;> simp [omega_outc, hω1, wins, sgn] <;> ring

/-- The winning part of the joint law for a target parity `c`:
`∑_{a ⊕ b = c} ω(E_a F_b) = ½ (1 + (−1)^c ω(T U))`. -/
theorem xor_win_sum_outc (ω : A →ₗ[ℝ] ℝ) (hω1 : ω 1 = 1) (c : Bool) (T U : A) :
    ∑ a : Bool, ∑ b : Bool, (if (a ^^ b) = c then ω (outc T a * outc U b) else 0) =
      1 / 2 * (1 + sgn c * ω (T * U)) := by
  cases c <;> simp [omega_outc, hω1, sgn] <;> ring

end Effects

/-! ### The tensor-product model -/

section Density

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker ComplexOrder

variable {n : Type*} [Fintype n]

/-- Local operators commute: `(a ⊗ I)(I ⊗ b) = a ⊗ b = (I ⊗ b)(a ⊗ I)`, in any finite dimensions.
So the commuting-operator model contains the tensor-product model. -/
theorem commute_kron_one_one_kron {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (a : Matrix ι ι ℂ) (b : Matrix κ κ ℂ) :
    Commute (a ⊗ₖ (1 : Matrix κ κ ℂ)) ((1 : Matrix ι ι ℂ) ⊗ₖ b) := by
  change (a ⊗ₖ 1) * (1 ⊗ₖ b) = (1 ⊗ₖ b) * (a ⊗ₖ 1)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]

/-- A density matrix gives a positive functional: `Tr(ρ T) ≥ 0` for `ρ, T ≥ 0`. With
`ρ = ∑ vᵢ vᵢ*`, `Tr(ρ T) = ∑ vᵢ* T vᵢ ≥ 0`. -/
theorem densityState_nonneg {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) {T : Matrix n n ℂ}
    (hT : 0 ≤ T) : 0 ≤ densityState ρ T := by
  rw [nonneg_iff_posSemidef] at hT
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hρ
  simp only [densityState, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, trace_sum,
    Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec]
  exact (Complex.nonneg_iff.mp (hT.dotProduct_mulVec_nonneg (v i))).1

/-- A density matrix gives a normalized functional: `Tr ρ = 1`. -/
theorem densityState_one [DecidableEq n] {ρ : Matrix n n ℂ} (hρ1 : ρ.trace = 1) :
    densityState ρ 1 = 1 := by
  simp [densityState, hρ1]

/-- A density matrix is a state (Born's rule). -/
theorem isState_density [DecidableEq n] {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) : IsState (densityState ρ) :=
  ⟨fun _ hT => densityState_nonneg hρ hT, densityState_one hρ1⟩

/-- `a ⊗ I` is a two-outcome measurement when `a` is: `I ∓ a ⊗ I = (I ∓ a) ⊗ I` and the Kronecker
product of positive semidefinite matrices is positive semidefinite. -/
theorem isMeas_kron_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {a : Matrix ι ι ℂ} (ha : IsMeas a) : IsMeas (a ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  obtain ⟨h0, h1, h2⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← star_eq_conjTranspose, h0.star_eq]
  · rw [le_iff] at h1 ⊢
    have e : a ⊗ₖ (1 : Matrix κ κ ℂ) - -1 = (a - -1) ⊗ₖ (1 : Matrix κ κ ℂ) := by
      rw [sub_neg_eq_add, sub_neg_eq_add, add_kronecker, one_kronecker_one]
    rw [e]; exact h1.kronecker PosSemidef.one
  · rw [le_iff] at h2 ⊢
    have e : (1 : Matrix (ι × κ) (ι × κ) ℂ) - a ⊗ₖ (1 : Matrix κ κ ℂ) =
        (1 - a) ⊗ₖ (1 : Matrix κ κ ℂ) :=
      (eq_sub_of_add_eq (by rw [← add_kronecker, sub_add_cancel, one_kronecker_one])).symm
    rw [e]; exact h2.kronecker PosSemidef.one

/-- `I ⊗ b` is a two-outcome measurement when `b` is. -/
theorem isMeas_one_kron {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {b : Matrix κ κ ℂ} (hb : IsMeas b) : IsMeas ((1 : Matrix ι ι ℂ) ⊗ₖ b) := by
  obtain ⟨h0, h1, h2⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← star_eq_conjTranspose, h0.star_eq]
  · rw [le_iff] at h1 ⊢
    have e : (1 : Matrix ι ι ℂ) ⊗ₖ b - -1 = (1 : Matrix ι ι ℂ) ⊗ₖ (b - -1) := by
      rw [sub_neg_eq_add, sub_neg_eq_add, kronecker_add, one_kronecker_one]
    rw [e]; exact PosSemidef.one.kronecker h1
  · rw [le_iff] at h2 ⊢
    have e : (1 : Matrix (ι × κ) (ι × κ) ℂ) - (1 : Matrix ι ι ℂ) ⊗ₖ b =
        (1 : Matrix ι ι ℂ) ⊗ₖ (1 - b) :=
      (eq_sub_of_add_eq (by rw [← kronecker_add, sub_add_cancel, one_kronecker_one])).symm
    rw [e]; exact PosSemidef.one.kronecker h2

/-- Some density matrix exists: the one-dimensional one. -/
instance : Nonempty DensityOn :=
  ⟨⟨1, 1, 1, PosSemidef.one, by simp⟩⟩

/-- The state of a density matrix on a pair of systems is a state. -/
theorem DensityOn.isState (s : DensityOn) : IsState (densityState s.ρ) :=
  isState_density s.psd s.tr

end Density

end QubitsOrAIPredictor
