/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import QubitsOrAIPredictor.GameClassical

/-!
# The row-sum test: kernels of a binary target and classical plans

The classical half of Theorem 9 of the paper. A kernel `K(z | b)` of a binary target splits as
`K(z | b) = k_z + (−1)^b d_z`, with `η(K) = ∑_z |d_z| = 1 − δ(K)`. In an XOR game with signed
weights `w_xy` and row sums `m_x`, a pair of plans with a forecast of Bob's answer wins
`1/2 + 1/2 ∑_{x,z} [k_z s_xz ∑_y w_xy (−1)^{g(y)} + d_z m_x s_xz]`, so the forecast adds at most
`η(K) R_A(G)/2`, and nothing when every row sum is zero.
-/

@[expose] public section

namespace QubitsOrAIPredictor

open Finset

/-! ### Signs -/

/-- `(−1)^0 = 1`. -/
theorem sgn_false : sgn false = 1 := by simp [sgn]

/-- `(−1)^1 = −1`. -/
theorem sgn_true : sgn true = -1 := by simp [sgn]

/-- A sign squares to one. -/
theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- A sign has absolute value one. -/
theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

/-- `(−1)^{[t < 0]} t = |t|`. -/
theorem sgn_decide_mul (t : ℝ) : sgn (decide (t < 0)) * t = |t| := by
  by_cases h : t < 0
  · simp [sgn, h, abs_of_neg h]
  · simp [sgn, h, abs_of_nonneg (not_lt.1 h)]

/-- The XOR payoff as a product of signs: `[a ⊕ b = c] = (1 + (−1)^{a + b + c})/2`. -/
theorem xor_pay_eq (a b c : Bool) :
    (if (a ^^ b) = c then (1 : ℝ) else 0) = (1 + sgn a * sgn b * sgn c) / 2 := by
  cases a <;> cases b <;> cases c <;> simp [sgn]

/-! ### A kernel of a binary target -/

section Kernel

variable {Z : Type*}

/-- The kernel identity `K(z | b) = k_z + (−1)^b d_z`. -/
theorem kernel_split (K : Bool → Z → ℝ) (b : Bool) (z : Z) :
    K b z = kerMean K z + sgn b * kerDiff K z := by
  cases b <;> simp [kerMean, kerDiff, sgn] <;> ring

variable [Fintype Z]

/-- The mean row of a kernel is nonnegative. -/
theorem kerMean_nonneg {K : Bool → Z → ℝ} (hK : IsChannel K) (z : Z) : 0 ≤ kerMean K z := by
  have := hK.1 false z; have := hK.1 true z; unfold kerMean; positivity

/-- The mean row of a kernel sums to one. -/
theorem kerMean_sum {K : Bool → Z → ℝ} (hK : IsChannel K) : ∑ z, kerMean K z = 1 := by
  unfold kerMean; rw [← sum_div, sum_add_distrib, hK.2 false, hK.2 true]; norm_num

/-- The half differences of the rows of a kernel sum to zero. -/
theorem kerDiff_sum {K : Bool → Z → ℝ} (hK : IsChannel K) : ∑ z, kerDiff K z = 0 := by
  unfold kerDiff; rw [← sum_div, sum_sub_distrib, hK.2 false, hK.2 true]; norm_num

/-- `η(K) ≥ 0`. -/
theorem kerEta_nonneg (K : Bool → Z → ℝ) : 0 ≤ kerEta K := sum_nonneg fun _ _ => abs_nonneg _

/-- `η(K) = 1 − δ(K)` for a kernel of a binary target, `δ` its common mass. -/
theorem kerEta_eq_one_sub_delta {K : Bool → Z → ℝ} (hK : IsChannel K) :
    kerEta K = 1 - delta K := by
  have h : ∀ z, min (K false z) (K true z) = kerMean K z - |kerDiff K z| := by
    intro z
    unfold kerMean kerDiff
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rcases le_total (K false z) (K true z) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  rw [delta_bool]
  simp only [h, sum_sub_distrib, kerMean_sum hK]
  unfold kerEta; ring

end Kernel

/-- `R_A = 0` exactly when every row sum is zero. -/
theorem xorRA_eq_zero_iff {X Y : Type*} [Fintype X] [Fintype Y] (μ : X → Y → ℝ) (f : X → Y → Bool) :
    xorRA μ f = 0 ↔ ∀ x, xorRow μ f x = 0 := by
  unfold xorRA
  rw [sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _]
  simp

/-! ### Fixed plans in an XOR game -/

section Classical

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

variable {μ : X → Y → ℝ} {hμ0 : ∀ x y, 0 ≤ μ x y} {hμ1 : ∑ x, ∑ y, μ x y = 1} {f : X → Y → Bool}

/-- A pair of fixed plans without a forecast wins with probability
`1/2 + 1/2 ∑_x (−1)^{a(x)} ∑_y w_xy (−1)^{g(y)}`. -/
theorem xorGame_UC_eq (a : X → Bool) (g : Y → Bool) :
    UC (xorGame μ hμ0 hμ1 f) a g =
      1 / 2 + 1 / 2 * ∑ x, sgn (a x) * ∑ y, xorW μ f x y * sgn (g y) := by
  have h : ∀ x y, μ x y * (if (a x ^^ g y) = f x y then (1 : ℝ) else 0) =
      μ x y / 2 + 1 / 2 * (sgn (a x) * (xorW μ f x y * sgn (g y))) := by
    intro x y; rw [xor_pay_eq]; unfold xorW; ring
  calc UC (xorGame μ hμ0 hμ1 f) a g
      = ∑ x, ∑ y, (μ x y / 2 + 1 / 2 * (sgn (a x) * (xorW μ f x y * sgn (g y)))) :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => h x y
    _ = (∑ x, ∑ y, μ x y) / 2 + 1 / 2 * ∑ x, sgn (a x) * ∑ y, xorW μ f x y * sgn (g y) := by
        simp only [sum_add_distrib, sum_div, mul_sum]
    _ = _ := by rw [hμ1]

/-- **The bias identity for fixed plans**, for any XOR game and any action kernel: with
`s_xz = (−1)^{f_A(x, z)}`,
`Pr[win] = 1/2 + 1/2 ∑_{x,z} [k_z s_xz ∑_y w_xy (−1)^{g(y)} + d_z m_x s_xz]`. -/
theorem xorGame_UA_eq {K : Bool → Z → ℝ} (hK : IsChannel K) (fA : X → Z → Bool) (g : Y → Bool) :
    UA (xorGame μ hμ0 hμ1 f) K fA g =
      1 / 2 + 1 / 2 * ∑ x, ∑ z, (kerMean K z * sgn (fA x z) * ∑ y, xorW μ f x y * sgn (g y) +
        kerDiff K z * xorRow μ f x * sgn (fA x z)) := by
  have h : ∀ x y z, μ x y * K (g y) z * (if (fA x z ^^ g y) = f x y then (1 : ℝ) else 0) =
      μ x y * K (g y) z / 2 + 1 / 2 * (kerMean K z * sgn (fA x z) * (xorW μ f x y * sgn (g y)) +
        kerDiff K z * xorW μ f x y * sgn (fA x z)) := by
    intro x y z
    rw [xor_pay_eq]
    have hk := kernel_split K (g y) z
    have hb := sgn_mul_self (g y)
    unfold xorW
    linear_combination (μ x y * sgn (fA x z) * sgn (g y) * sgn (f x y) / 2) * hk +
      (μ x y * kerDiff K z * sgn (fA x z) * sgn (f x y) / 2) * hb
  have h1 : ∀ x y, ∑ z, μ x y * K (g y) z / 2 = μ x y / 2 := by
    intro x y; rw [← sum_div, ← mul_sum, hK.2, mul_one]
  have h2 : ∀ x, ∑ y, ∑ z, 1 / 2 * (kerMean K z * sgn (fA x z) * (xorW μ f x y * sgn (g y)) +
        kerDiff K z * xorW μ f x y * sgn (fA x z)) =
      1 / 2 * ∑ z, (kerMean K z * sgn (fA x z) * ∑ y, xorW μ f x y * sgn (g y) +
        kerDiff K z * xorRow μ f x * sgn (fA x z)) := by
    intro x
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold xorRow
    rw [← mul_sum, sum_add_distrib, ← mul_sum, mul_sum (a := kerDiff K z), sum_mul]
  calc UA (xorGame μ hμ0 hμ1 f) K fA g
      = ∑ x, ∑ y, ∑ z, (μ x y * K (g y) z / 2 +
          1 / 2 * (kerMean K z * sgn (fA x z) * (xorW μ f x y * sgn (g y)) +
            kerDiff K z * xorW μ f x y * sgn (fA x z))) :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => h x y z
    _ = ∑ x, ((∑ y, μ x y) / 2 + 1 / 2 * ∑ z,
          (kerMean K z * sgn (fA x z) * ∑ y, xorW μ f x y * sgn (g y) +
            kerDiff K z * xorRow μ f x * sgn (fA x z))) := by
        refine sum_congr rfl fun x _ => ?_
        rw [← h2 x, sum_div, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_add_distrib, h1]
    _ = (∑ x, ∑ y, μ x y) / 2 + 1 / 2 * ∑ x, ∑ z,
          (kerMean K z * sgn (fA x z) * ∑ y, xorW μ f x y * sgn (g y) +
            kerDiff K z * xorRow μ f x * sgn (fA x z)) := by
        rw [sum_add_distrib, ← sum_div, ← mul_sum]
    _ = _ := by rw [hμ1]

/-- With the forecast, a pair of fixed plans wins at most `η R_A / 2` more than some pair without
it (Alice's plan `a`, the same plan of Bob). -/
theorem xorGame_UA_le {K : Bool → Z → ℝ} (hK : IsChannel K) (fA : X → Z → Bool) (g : Y → Bool) :
    ∃ a : X → Bool, UA (xorGame μ hμ0 hμ1 f) K fA g ≤
      UC (xorGame μ hμ0 hμ1 f) a g + kerEta K * xorRA μ f / 2 := by
  classical
  let c : X → ℝ := fun x => ∑ y, xorW μ f x y * sgn (g y)
  refine ⟨fun x => decide (c x < 0), ?_⟩
  rw [xorGame_UA_eq hK, xorGame_UC_eq]
  change 1 / 2 + 1 / 2 * ∑ x, ∑ z, (kerMean K z * sgn (fA x z) * c x +
      kerDiff K z * xorRow μ f x * sgn (fA x z)) ≤
    1 / 2 + 1 / 2 * ∑ x, sgn (decide (c x < 0)) * c x + kerEta K * xorRA μ f / 2
  have hx : ∀ x, ∑ z, (kerMean K z * sgn (fA x z) * c x +
      kerDiff K z * xorRow μ f x * sgn (fA x z)) ≤ |c x| + kerEta K * |xorRow μ f x| := by
    intro x
    calc ∑ z, (kerMean K z * sgn (fA x z) * c x + kerDiff K z * xorRow μ f x * sgn (fA x z))
        ≤ ∑ z, (kerMean K z * |c x| + |kerDiff K z| * |xorRow μ f x|) := by
          refine sum_le_sum fun z _ => add_le_add ?_ ?_
          · rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (kerMean_nonneg hK z)
            exact (le_abs_self _).trans (by rw [abs_mul, abs_sgn, one_mul])
          · exact (le_abs_self _).trans (by rw [abs_mul, abs_mul, abs_sgn, mul_one])
      _ = |c x| + kerEta K * |xorRow μ f x| := by
          rw [sum_add_distrib, ← sum_mul, ← sum_mul, kerMean_sum hK, one_mul]; rfl
  have : ∑ x, ∑ z, (kerMean K z * sgn (fA x z) * c x +
      kerDiff K z * xorRow μ f x * sgn (fA x z)) ≤ ∑ x, |c x| + kerEta K * xorRA μ f := by
    refine (sum_le_sum fun x _ => hx x).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum]; rfl
  simp only [sgn_decide_mul]
  linarith

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- **Theorem 9, classical plans**: for every finite XOR game with binary answers and every action
kernel, `V_C(G) ≤ V_P^A(G, K) ≤ V_C(G) + η(K) R_A(G)/2`. -/
theorem xor_gain_bounds {K : Bool → Z → ℝ} (hK : IsChannel K) :
    VC (xorGame μ hμ0 hμ1 f) ≤ VA (xorGame μ hμ0 hμ1 f) K ∧
      VA (xorGame μ hμ0 hμ1 f) K ≤
        VC (xorGame μ hμ0 hμ1 f) + kerEta K * xorRA μ f / 2 := by
  refine ⟨VC_le_VA _ hK, VA_le fun fA g => ?_⟩
  obtain ⟨a, h⟩ := xorGame_UA_le (hμ0 := hμ0) (hμ1 := hμ1) (f := f) hK fA g
  linarith [UC_le_VC (xorGame μ hμ0 hμ1 f) a g]

/-- **Theorem 9, classical plans, zero row sums**: if `m_x = 0` for every `x`, then
`V_P^A(G, K) = V_C(G)` for every action kernel. -/
theorem xor_zero_rows_classical {K : Bool → Z → ℝ} (hK : IsChannel K)
    (h0 : ∀ x, xorRow μ f x = 0) :
    VA (xorGame μ hμ0 hμ1 f) K = VC (xorGame μ hμ0 hμ1 f) := by
  have h := xor_gain_bounds (hμ0 := hμ0) (hμ1 := hμ1) (f := f) hK
  rw [(xorRA_eq_zero_iff μ f).2 h0] at h
  linarith [h.1, h.2]

end Classical

end QubitsOrAIPredictor
