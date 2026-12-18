/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import QubitsOrAIPredictor.GameClassical
public import QubitsOrAIPredictor.Complement

/-!
# Perfect action prediction fails: the game `G_h`

Proposition 8 of the paper. In `G_h` Bob holds a second fair bit `h` and the team wins when
`a ⊕ b = x y ⊕ h`. Classically `V_C = 3/4`, and a forecast of Bob's answer, even a perfect one,
adds nothing; with any state and any forecast of his answer the team wins with probability at
most `(2 + √2)/4`, because the winning probability depends on Alice's measurements only through
their average over the forecast, and Tsirelson's bound applies; one Bell pair reaches it. A
perfect forecast of Bob's input wins surely.
-/

@[expose] public section

namespace QubitsOrAIPredictor

open Finset

/-! ### Classical plans -/

/-- The number of the eight cells `(x, y, h)` that a pair of plans of `G_h` wins with the perfect
predictor of Bob's answer. -/
def ghCount (f : Bool → Bool → Bool) (g : Bool × Bool → Bool) : ℕ :=
  ∑ x : Bool, ∑ y : Bool, ∑ h : Bool,
    if (f x (g (y, h)) ^^ g (y, h)) = ((x && y) ^^ h) then 1 else 0

/-- At most `6` of the `8` cells are won, for every pair of plans. The proof checks all pairs. -/
theorem ghCount_le (f : Bool → Bool → Bool) (g : Bool × Bool → Bool) : ghCount f g ≤ 6 := by
  revert f g; decide

/-- With the perfect predictor of Bob's answer, a pair of plans wins `G_h` with probability
`ghCount / 8`. -/
theorem gh_UA_idCh (f : Bool → Bool → Bool) (g : Bool × Bool → Bool) :
    UA ghGame (idCh Bool) f g = ghCount f g / 8 := by
  rw [UA_idCh]
  simp only [ghGame, ghCount, Fintype.sum_prod_type, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  simp only [Fintype.sum_bool]
  ring

/-- **Proposition 8, classical plans**: `V_C(G_h) = 3/4`, and for every action kernel `K` on a
finite set of signals, the perfect one included, `V_P^A(G_h, K) = 3/4`. -/
theorem gh_classical_values {Z : Type*} [Fintype Z] [DecidableEq Z] {K : Bool → Z → ℝ}
    (hK : IsChannel K) :
    VC ghGame = 3 / 4 ∧ VA ghGame K = 3 / 4 ∧ VA ghGame (idCh Bool) = 3 / 4 := by
  have hid : VA ghGame (idCh Bool) ≤ 3 / 4 := VA_le fun f g => by
    rw [gh_UA_idCh]
    have := ghCount_le f g
    have : (ghCount f g : ℝ) ≤ 6 := by exact_mod_cast this
    linarith
  have hVC : VC ghGame = 3 / 4 := by
    refine VC_eq_of (fun f g => ?_) (fun _ => false) (fun yh => yh.2) ?_
    · exact (VC_le_VA ghGame (idCh_isChannel Bool)).trans' (UC_le_VC _ f g) |>.trans hid
    · simp [UC, ghGame, Fintype.sum_prod_type]; norm_num
  -- every kernel is a garbling of the perfect one
  have hg : VA ghGame K = VA ghGame (fun b w => ∑ z, idCh Bool b z * K z w) := by
    congr 1; funext b w; simp [idCh]
  have hK' : VA ghGame K ≤ 3 / 4 := by
    rw [hg]; exact (VA_garble_le ghGame (idCh Bool) K hK).trans hid
  refine ⟨hVC, le_antisymm hK' (hVC ▸ VC_le_VA ghGame hK), le_antisymm hid
    (hVC ▸ VC_le_VA ghGame (idCh_isChannel Bool))⟩

/-- **Proposition 8, a perfect forecast of Bob's input** wins `G_h` surely: Alice answers `x y ⊕ h`
and Bob `0`. -/
theorem gh_perfect_input : VI ghGame (idCh (Bool × Bool)) = 1 := by
  refine le_antisymm (VI_le_one _ (idCh_isChannel _)) ?_
  have : UI ghGame (idCh (Bool × Bool)) (fun x z => (x && z.1) ^^ z.2) (fun _ => false) = 1 := by
    simp [UI, ghGame, idCh, Fintype.sum_prod_type]; norm_num
  exact this ▸ UI_le_VI _ _ _ _

/-! ### The winning probability on a state -/

section WinProb

variable {A : Type*} [CStarAlgebra A] {Z : Type*} [Fintype Z]

/-- Alice's averaged observable `Ā_x = ∑_z k_z A_xz`, with `k_z = (K(z | 0) + K(z | 1))/2`. -/
noncomputable def ghAvgA (K : Bool → Z → ℝ) (Aop : Bool → Z → A) (x : Bool) : A :=
  ∑ z, ((K false z + K true z) / 2) • Aop x z

/-- Bob's halved difference `B̂_y = (B_y0 − B_y1)/2`. -/
noncomputable def ghAvgB (B : Bool → Bool → A) (y : Bool) : A :=
  (1 / 2 : ℝ) • (B y false - B y true)

/-- The sum over `h` and `a` of the winning terms, for fixed `x`, `y`, `b` and Alice's `T`. -/
theorem gh_inner (ω : A →ₗ[ℝ] ℝ) (hω1 : ω 1 = 1) (x y b : Bool) (T : A) (U : Bool → A) :
    ∑ h : Bool, ∑ a : Bool,
        (if (a ^^ b) = ((x && y) ^^ h) then ω (outc T a * outc (U h) b) else 0) =
      1 / 4 * (2 + sgn b * ω (U false + U true) +
        sgn (x && y) * ω (T * (U false - U true))) := by
  cases x <;> cases y <;> cases b <;>
    simp [omega_outc, hω1, sgn, mul_add, mul_sub, map_add, map_sub] <;> ring

/-- **Proposition 8, the winning probability**: `Pr[win] = 1/2 + ⅛ ∑_{x,y} (−1)^{xy} ω(Ā_x B̂_y)`,
for every kernel `K`. It depends on Alice's observables only through their average: Bob's marginal
cancels in the sum over `h`, and the forecast's terms in the sum over `b`. -/
theorem ghWinProb_eq (ω : A →ₗ[ℝ] ℝ) (hω1 : ω 1 = 1) {K : Bool → Z → ℝ} (hK : IsChannel K)
    (Aop : Bool → Z → A) (B : Bool → Bool → A) :
    ghWinProb ω K Aop B =
      1 / 2 + 1 / 8 * ∑ x : Bool, ∑ y : Bool, sgn (x && y) * ω (ghAvgA K Aop x * ghAvgB B y) := by
  have h0 := hK.2 false
  have h1 := hK.2 true
  -- move the sums over `h` and `a` inside
  have e1 : ghWinProb ω K Aop B = ∑ x : Bool, ∑ y : Bool, ∑ b : Bool, ∑ z : Z, (1 / 8 : ℝ) * K b z *
      (1 / 4 * (2 + sgn b * ω (B y false + B y true) +
        sgn (x && y) * ω (Aop x z * (B y false - B y true)))) := by
    unfold ghWinProb
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← gh_inner ω hω1 x y b (Aop x z) (B y), mul_sum]
  have e2 : ∀ x y : Bool, ω (ghAvgA K Aop x * ghAvgB B y) =
      ∑ z, (K false z + K true z) / 4 * ω (Aop x z * (B y false - B y true)) := by
    intro x y
    simp only [ghAvgA, ghAvgB, sum_mul, smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    refine sum_congr rfl fun z _ => by ring
  have e3 : ∀ x y : Bool, ∑ b : Bool, ∑ z : Z, (1 / 8 : ℝ) * K b z *
      (1 / 4 * (2 + sgn b * ω (B y false + B y true) +
        sgn (x && y) * ω (Aop x z * (B y false - B y true)))) =
      1 / 8 + 1 / 8 * (sgn (x && y) * ω (ghAvgA K Aop x * ghAvgB B y)) := by
    intro x y
    rw [e2, Fintype.sum_bool]
    set c1 := ω (B y false + B y true)
    set s := sgn (x && y)
    have k : ∀ (k0 : Z → ℝ) (c : ℝ), ∑ z, 1 / 8 * k0 z * (1 / 4 * (2 + c +
        s * ω (Aop x z * (B y false - B y true)))) =
        (2 + c) / 32 * ∑ z, k0 z + ∑ z, k0 z / 32 * (s * ω (Aop x z * (B y false - B y true))) := by
      intro k0 c; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun z _ => by ring
    rw [k, k, h0, h1, mul_sum]
    have hs : 1 / 8 * ∑ i, s * ((K false i + K true i) / 4 * ω (Aop x i * (B y false - B y true))) =
        ∑ z, K true z / 32 * (s * ω (Aop x z * (B y false - B y true))) +
        ∑ z, K false z / 32 * (s * ω (Aop x z * (B y false - B y true))) := by
      rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun z _ => by ring
    rw [hs]; simp only [sgn, Bool.false_eq_true, ↓reduceIte]; ring
  rw [e1]
  simp only [e3, Fintype.sum_bool]
  ring

end WinProb

/-! ### The bound for any state -/

/-- **Proposition 8, the quantum upper bound**: in `G_h`, with a forecast of Bob's answer through
any kernel `K` on a finite set of signals (the perfect one included, or a single signal: no
forecast), any state on any unital C⋆-algebra and two-outcome measurements, Alice's commuting with
Bob's, the team wins with probability at most `(2 + √2)/4`. By `ghWinProb_eq` this is a CHSH winning
probability with Alice's averaged and Bob's halved observables, and Tsirelson's bound applies. -/
theorem gh_quantum_bound {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {Z : Type*} [Fintype Z] (ω : A →ₗ[ℝ] ℝ) (hω : ∀ T, 0 ≤ T → 0 ≤ ω T) (hω1 : ω 1 = 1)
    {K : Bool → Z → ℝ} (hK : IsChannel K) (Aop : Bool → Z → A) (B : Bool → Bool → A)
    (hA : ∀ x z, IsMeas (Aop x z)) (hB : ∀ y h, IsMeas (B y h))
    (hcomm : ∀ x z y h, Commute (Aop x z) (B y h)) :
    ghWinProb ω K Aop B ≤ (2 + Real.sqrt 2) / 4 := by
  have hk0 : ∀ z, 0 ≤ (K false z + K true z) / 2 := fun z => by
    have := hK.1 false z; have := hK.1 true z; positivity
  have hk1 : ∑ z, (K false z + K true z) / 2 = 1 := by
    rw [← sum_div, sum_add_distrib, hK.2 false, hK.2 true]; norm_num
  have hA' : ∀ x, IsMeas (ghAvgA K Aop x) := fun x =>
    isMeas_convex_sum _ hk0 hk1 _ fun z => hA x z
  have hB' : ∀ y, IsMeas (ghAvgB B y) := fun y => isMeas_half_sub (hB y false) (hB y true)
  have hc' : ∀ x y, Commute (ghAvgA K Aop x) (ghAvgB B y) := fun x y =>
    (Commute.sum_left _ _ _ fun z _ =>
      (((hcomm x z y false).sub_right (hcomm x z y true)).smul_right _).smul_left _)
  have t := tsirelson_anyState ω hω hω1 (ghAvgA K Aop) (ghAvgB B) hA' hB' hc'
  simp only [win_sum_outc ω hω1] at t
  rw [ghWinProb_eq ω hω1 hK]
  simp only [Fintype.sum_bool] at t ⊢
  linarith

/-! ### The tensor-product model -/

section Density

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker ComplexOrder

/-- **Proposition 8, the quantum upper bound in the tensor-product model**: for any density
matrix `ρ` on a pair of finite-dimensional systems and local two-outcome measurements
`a x z ⊗ I` and `I ⊗ b y h`, the team wins `G_h` with probability at most `(2 + √2)/4`, for every
action kernel `K`. -/
theorem gh_quantum_bound_tensor {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {Z : Type*} [Fintype Z] {K : Bool → Z → ℝ} (hK : IsChannel K)
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (a : Bool → Z → Matrix ι ι ℂ) (b : Bool → Bool → Matrix κ κ ℂ)
    (ha : ∀ x z, IsMeas (a x z)) (hb : ∀ y h, IsMeas (b y h)) :
    ghWinProb (densityState ρ) K (fun x z => a x z ⊗ₖ (1 : Matrix κ κ ℂ))
        (fun y h => (1 : Matrix ι ι ℂ) ⊗ₖ b y h) ≤ (2 + Real.sqrt 2) / 4 :=
  gh_quantum_bound (densityState ρ) (fun _ hT => densityState_nonneg hρ hT)
    (densityState_one hρ1) hK _ _ (fun x z => isMeas_kron_one (ha x z))
    (fun y h => isMeas_one_kron (hb y h))
    (fun x z y h => commute_kron_one_one_kron (a x z) (b y h))

end Density

end QubitsOrAIPredictor
