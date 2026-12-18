/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import QubitsOrAIPredictor.GameQuantum
public import QubitsOrAIPredictor.OperatorBounds

/-!
# What a predictor adds: the quantum values

The quantum half of Theorem 7 of the paper, for the values: on a fixed state,
`V_Q(G, ρ) ≤ V_PQ^j(G, K, ρ) ≤ δ V_Q(G, ρ) + (1 − δ) V_PQ^j(G, id, ρ)`, in the commuting-operator
model and in the tensor-product model (density matrix, local POVMs); the same over all
finite-dimensional states; `V_P^j(G, K) ≤ V_PQ^j(G, K)`; and
`V_PQ^I(G, id, ρ) = V_PQ^I(G, id) = V_P^I(G, id)`. The bound is proved strategy by strategy
(`QU_le_mass_slices`): slicing and garbling a strategy keep Alice's effects in any set of
operators closed under real linear combinations, so they keep them local.
-/

@[expose] public section

namespace QubitsOrAIPredictor

open Finset

/-! ### Sets of operators closed under linear combinations -/

section LinearClosed

variable {𝔄 : Type*} [CStarAlgebra 𝔄]

/-- A set of operators closed under real linear combinations and containing `0` and `1`. -/
def LinearClosed (S : Set 𝔄) : Prop :=
  (0 : 𝔄) ∈ S ∧ (1 : 𝔄) ∈ S ∧ (∀ a b, a ∈ S → b ∈ S → a + b ∈ S) ∧ ∀ (c : ℝ) a, a ∈ S → c • a ∈ S

/-- The set of all operators is closed (the commuting-operator model). -/
theorem linearClosed_univ : LinearClosed (Set.univ : Set 𝔄) :=
  ⟨trivial, trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩

/-- A closed set contains every finite real linear combination of its elements. -/
theorem LinearClosed.sum {S : Set 𝔄} (hS : LinearClosed S) {W : Type*} [Fintype W] (c : W → ℝ)
    (e : W → 𝔄) (he : ∀ w, e w ∈ S) : ∑ w, c w • e w ∈ S :=
  Finset.sum_induction _ (· ∈ S) (fun a b ha hb => hS.2.2.1 a b ha hb) hS.1
    fun w _ => hS.2.2.2 (c w) (e w) (he w)

end LinearClosed

section Within

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄]
variable {X Y A B Z : Type*} [Fintype A] [Fintype B]

/-- Ignoring the forecast keeps the effects in the same sets. -/
theorem within_ignore {SA SB : Set 𝔄} {S : QStrat 𝔄 X Y A B} (h : Within SA SB S) :
    Within SA SB (S.ignore Z) :=
  ⟨fun xz a => h.1 xz.1 a, h.2⟩

/-- Slicing a strategy at a forecast keeps the effects in the same sets. -/
theorem within_slice {SA SB : Set 𝔄} {S : QStrat 𝔄 (X × Z) Y A B} (h : Within SA SB S) (z : Z) :
    Within SA SB (S.slice z) :=
  ⟨fun x a => h.1 (x, z) a, h.2⟩

/-- Garbling a strategy keeps Alice's effects in a closed set. -/
theorem within_garble {SA SB : Set 𝔄} (hA : LinearClosed SA) {W : Type*} [Fintype W]
    {S : QStrat 𝔄 (X × W) Y A B} (h : Within SA SB S) (Q : Z → W → ℝ) (hQ : IsChannel Q) :
    Within SA SB (S.garble Q hQ) :=
  ⟨fun _ a => hA.sum _ _ fun _ => h.1 _ a, h.2⟩

/-- The effects of a fixed plan, `0` and `1`, lie in every closed set. -/
theorem within_ofPlan [DecidableEq A] [DecidableEq B] {SA SB : Set 𝔄} (hA : LinearClosed SA)
    (hB : LinearClosed SB) (ω : 𝔄 →ₗ[ℝ] ℝ) (hω : ∀ T, 0 ≤ T → 0 ≤ ω T) (hω1 : ω 1 = 1) (f : X → A)
    (g : Y → B) : Within SA SB (QStrat.ofPlan ω hω hω1 f g) := by
  refine ⟨fun x a => ?_, fun y b => ?_⟩
  · simp only [QStrat.ofPlan]; split_ifs
    exacts [hA.2.1, hA.1]
  · simp only [QStrat.ofPlan]; split_ifs
    exacts [hB.2.1, hB.1]

end Within

section Values

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄]
variable {X Y A B Z T : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Z]

/-! ### The bound strategy by strategy -/

/-- Every payoff of a strategy with a forecast is at most `1`. -/
theorem QU_le_one (G : Game X Y A B) (τ : Y → B → T) {K : T → Z → ℝ} (hK : IsChannel K)
    (S : QStrat 𝔄 (X × Z) Y A B) : QU G τ K S ≤ 1 := by
  have inner : ∀ x y, ∑ a, ∑ b, ∑ z, K (τ y b) z * S.p (x, z) y a b = 1 := by
    intro x y
    rw [Finset.sum_comm]
    calc ∑ b, ∑ a, ∑ z, K (τ y b) z * S.p (x, z) y a b
        = ∑ b, ∑ z, K (τ y b) z * S.pB y b := by
          refine sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun z _ => ?_
          rw [← Finset.mul_sum, S.p_sum_a]
      _ = ∑ b, S.pB y b := by
          refine sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_mul, hK.2, one_mul]
      _ = 1 := S.pB_sum y
  calc QU G τ K S ≤ ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * ∑ z, K (τ y b) z * S.p (x, z) y a b := by
        unfold QU
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun a _ =>
          sum_le_sum fun b _ => ?_
        have h0 : 0 ≤ ∑ z, K (τ y b) z * S.p (x, z) y a b :=
          sum_nonneg fun z _ => mul_nonneg (hK.1 _ _) (S.p_nonneg _ _ _ _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (G.μ_nonneg x y) (G.u_le_one x y a b)) h0
    _ = ∑ x, ∑ y, G.μ x y * ∑ a, ∑ b, ∑ z, K (τ y b) z * S.p (x, z) y a b := by
        simp only [Finset.mul_sum]
    _ = 1 := by simp only [inner, mul_one]; exact G.μ_sum

/-- Every payoff of a strategy without a forecast is at most `1`. -/
theorem QU0_le_one (G : Game X Y A B) (S : QStrat 𝔄 X Y A B) : QU0 G S ≤ 1 := by
  have hK : IsChannel (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) :=
    ⟨fun _ _ => zero_le_one, fun _ => by simp⟩
  rw [← QU_ignore G (fun _ _ => ()) hK S]
  exact QU_le_one G _ hK _

/-- **Theorem 7, the common-mass bound for one strategy**: if every slice of `S` pays at most `c₀`
without a forecast and every garbling of `S` pays at most `c₁` with the perfect predictor, then
`S` pays at most `δ c₀ + (1 − δ) c₁` with the kernel `K`. The kernel splits into its common part
(`QU_split`) and a rest which, normalized, is a kernel, hence a garbling of the perfect one
(`QU_eq_perfect`). -/
theorem QU_le_mass_slices [Fintype T] [Nonempty T] [DecidableEq T] (G : Game X Y A B)
    (τ : Y → B → T) {K : T → Z → ℝ} (hK : IsChannel K) (S : QStrat 𝔄 (X × Z) Y A B)
    {c₀ c₁ : ℝ} (h₀ : ∀ z, QU0 G (S.slice z) ≤ c₀)
    (h₁ : ∀ (Q : T → Z → ℝ) (hQ : IsChannel Q), QU G τ (idCh T) (S.garble Q hQ) ≤ c₁) :
    QU G τ K S ≤ delta K * c₀ + (1 - delta K) * c₁ := by
  set ν : Z → ℝ := fun z => univ.inf' univ_nonempty fun t => K t z with hν
  have hν0 : ∀ z, 0 ≤ ν z := fun z => le_inf' _ _ fun t _ => hK.1 t z
  have hνK : ∀ t z, ν z ≤ K t z := fun t z => inf'_le _ (mem_univ t)
  have hδ : ∑ z, ν z = delta K := rfl
  have hrow : ∀ t, ∑ z, (K t z - ν z) = 1 - delta K := fun t => by
    rw [Finset.sum_sub_distrib, hK.2, hδ]
  have h1 : ∑ z, ν z * QU0 G (S.slice z) ≤ delta K * c₀ := by
    rw [← hδ, Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h₀ z) (hν0 z)
  have h2 : QU G τ (fun t z => K t z - ν z) S ≤ (1 - delta K) * c₁ := by
    rcases (delta_le_one hK).lt_or_eq with hlt | heq
    · have hpos : 0 < 1 - delta K := by linarith
      set Kt : T → Z → ℝ := fun t z => (K t z - ν z) / (1 - delta K) with hKt
      have hKtc : IsChannel Kt := ⟨fun t z => div_nonneg (by linarith [hνK t z]) hpos.le,
        fun t => by rw [← Finset.sum_div, hrow, div_self hpos.ne']⟩
      have e : QU G τ (fun t z => K t z - ν z) S = (1 - delta K) * QU G τ Kt S := by
        have := QU_affine G τ Kt (fun _ _ => 0) (1 - delta K) S
        have z0 : QU G τ (fun (_ : T) (_ : Z) => (0 : ℝ)) S = 0 := by simp [QU]
        rw [z0, mul_zero, add_zero] at this
        rw [← this]
        congr 1
        funext t z
        simp only [hKt]
        field_simp
        ring
      rw [e, QU_eq_perfect G τ Kt hKtc S]
      exact mul_le_mul_of_nonneg_left (h₁ Kt hKtc) hpos.le
    · have hz : ∀ t z, K t z - ν z = 0 := fun t z => by
        have hs := hrow t
        rw [heq, sub_self] at hs
        exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => by linarith [hνK t z]).mp hs z
          (mem_univ z)
      have z0 : QU G τ (fun t z => K t z - ν z) S = 0 := by simp [QU, hz]
      rw [z0, heq]; simp
  rw [QU_split G τ K ν S]
  exact add_le_add h1 h2

/-! ### On a fixed state -/

section Fixed

variable {SA SB : Set 𝔄} {ω : 𝔄 →ₗ[ℝ] ℝ}

/-- The payoffs without a forecast are bounded by `1`. -/
theorem paySet_bdd (G : Game X Y A B) : BddAbove (paySet SA SB ω G) :=
  ⟨1, by rintro r ⟨S, -, -, rfl⟩; exact QU0_le_one G S⟩

/-- The payoffs with a forecast are bounded by `1`. -/
theorem payPSet_bdd (G : Game X Y A B) (τ : Y → B → T) {K : T → Z → ℝ} (hK : IsChannel K) :
    BddAbove (payPSet SA SB ω G τ K) :=
  ⟨1, by rintro r ⟨S, -, -, rfl⟩; exact QU_le_one G τ hK S⟩

variable (hA : LinearClosed SA) (hB : LinearClosed SB) (hω : IsState ω)
include hA hB hω

/-- A fixed plan is a strategy on any state, so its payoff is at most `V_PQ^j(G, K, ρ)`. -/
theorem planPay_le_VPQon (G : Game X Y A B) (τ : Y → B → T) {K : T → Z → ℝ} (hK : IsChannel K)
    (f : X → Z → A) (g : Y → B) : planPay G τ K f g ≤ VPQon SA SB ω G τ K := by
  classical
  exact QU_ofPlan G τ K ω hω.1 hω.2 f g ▸ le_csSup (payPSet_bdd G τ hK)
    ⟨_, rfl, within_ofPlan hA hB _ _ _ _ _, rfl⟩

variable [Nonempty A] [Nonempty B]

/-- Some strategy exists on every state: a fixed plan. -/
theorem paySet_nonempty (G : Game X Y A B) : (paySet SA SB ω G).Nonempty := by
  classical
  exact ⟨_, QStrat.ofPlan ω hω.1 hω.2 (fun _ => Classical.arbitrary A)
    (fun _ => Classical.arbitrary B), rfl, within_ofPlan hA hB _ _ _ _ _, rfl⟩

/-- Some strategy with a forecast exists on every state: a fixed plan. -/
theorem payPSet_nonempty (G : Game X Y A B) (τ : Y → B → T) (K : T → Z → ℝ) :
    (payPSet SA SB ω G τ K).Nonempty := by
  classical
  exact ⟨_, QStrat.ofPlan ω hω.1 hω.2 (fun _ => Classical.arbitrary A)
    (fun _ => Classical.arbitrary B), rfl, within_ofPlan hA hB _ _ _ _ _, rfl⟩

/-- `V_Q(G, ρ) ≤ 1`. -/
theorem VQon_le_one (G : Game X Y A B) : VQon SA SB ω G ≤ 1 :=
  csSup_le (paySet_nonempty hA hB hω G) fun _ ⟨S, _, _, hr⟩ => hr ▸ QU0_le_one G S

/-- `V_PQ^j(G, K, ρ) ≤ 1`. -/
theorem VPQon_le_one (G : Game X Y A B) (τ : Y → B → T) {K : T → Z → ℝ} (hK : IsChannel K) :
    VPQon SA SB ω G τ K ≤ 1 :=
  csSup_le (payPSet_nonempty hA hB hω G τ K) fun _ ⟨S, _, _, hr⟩ => hr ▸ QU_le_one G τ hK S

/-- **Theorem 7 on a fixed state, the lower bound**: `V_Q(G, ρ) ≤ V_PQ^j(G, K, ρ)`, since Alice may
ignore the forecast. -/
theorem VQon_le_VPQon (G : Game X Y A B) (τ : Y → B → T) {K : T → Z → ℝ} (hK : IsChannel K) :
    VQon SA SB ω G ≤ VPQon SA SB ω G τ K :=
  csSup_le (paySet_nonempty hA hB hω G) fun _ ⟨S, hS, hW, hr⟩ =>
    hr ▸ (QU_ignore G τ hK S) ▸
      le_csSup (payPSet_bdd G τ hK) ⟨S.ignore Z, hS, within_ignore hW, rfl⟩

/-- **Theorem 7 on a fixed state, the common-mass bound**:
`V_PQ^j(G, K, ρ) ≤ δ V_Q(G, ρ) + (1 − δ) V_PQ^j(G, id, ρ)`. -/
theorem VPQon_le_mass [Fintype T] [Nonempty T] [DecidableEq T] (G : Game X Y A B)
    (τ : Y → B → T) {K : T → Z → ℝ} (hK : IsChannel K) :
    VPQon SA SB ω G τ K ≤
      delta K * VQon SA SB ω G + (1 - delta K) * VPQon SA SB ω G τ (idCh T) :=
  csSup_le (payPSet_nonempty hA hB hω G τ K) fun _ ⟨S, hS, hW, hr⟩ => hr ▸
    QU_le_mass_slices G τ hK S
      (fun z => le_csSup (paySet_bdd G) ⟨S.slice z, hS, within_slice hW z, rfl⟩)
      (fun Q hQ => le_csSup (payPSet_bdd G τ (idCh_isChannel T))
        ⟨S.garble Q hQ, hS, within_garble hA hW Q hQ, rfl⟩)

/-- `V_P^I(G, K) ≤ V_PQ^I(G, K, ρ)`. -/
theorem VI_le_VPQon [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (G : Game X Y A B)
    {K : Y → Z → ℝ} (hK : IsChannel K) : VI G K ≤ VPQon SA SB ω G (fun y _ => y) K :=
  Finset.sup'_le _ _ fun fg _ => planPay_le_VPQon hA hB hω G (fun y _ => y) hK fg.1 fg.2

/-- `V_P^A(G, K) ≤ V_PQ^A(G, K, ρ)`. -/
theorem VA_le_VPQon [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (G : Game X Y A B)
    {K : B → Z → ℝ} (hK : IsChannel K) : VA G K ≤ VPQon SA SB ω G (fun _ b => b) K :=
  Finset.sup'_le _ _ fun fg _ => planPay_le_VPQon hA hB hω G (fun _ b => b) hK fg.1 fg.2

/-- **Theorem 7, a perfect forecast of Bob's input, on a fixed state**:
`V_PQ^I(G, id, ρ) = V_P^I(G, id)`. -/
theorem VPQon_perfect_input [DecidableEq X] [DecidableEq Y] [Nonempty X] (G : Game X Y A B) :
    VPQon SA SB ω G (fun y _ => y) (idCh Y) = VI G (idCh Y) :=
  le_antisymm
    (csSup_le (payPSet_nonempty hA hB hω G _ _) fun _ ⟨S, _, _, hr⟩ =>
      hr ▸ QU_perfect_input_le G S)
    (VI_le_VPQon hA hB hω G (idCh_isChannel Y))

end Fixed

end Values

/-! ### The tensor-product model, and all finite-dimensional states -/

section Tensor

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker ComplexOrder

variable {X Y A B Z T : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Z]

/-- Alice's local operators `e ⊗ I` form a closed set. -/
theorem linearClosed_locA (n m : ℕ) : LinearClosed (locA n m) := by
  refine ⟨⟨0, zero_kronecker _⟩, ⟨1, one_kronecker_one⟩, ?_, ?_⟩
  · rintro _ _ ⟨e, rfl⟩ ⟨e', rfl⟩
    exact ⟨e + e', add_kronecker _ _ _⟩
  · rintro c _ ⟨e, rfl⟩
    exact ⟨c • e, smul_kronecker _ _ _⟩

/-- Bob's local operators `I ⊗ f` form a closed set. -/
theorem linearClosed_locB (n m : ℕ) : LinearClosed (locB n m) := by
  refine ⟨⟨0, kronecker_zero _⟩, ⟨1, one_kronecker_one⟩, ?_, ?_⟩
  · rintro _ _ ⟨e, rfl⟩ ⟨e', rfl⟩
    exact ⟨e + e', kronecker_add _ _ _⟩
  · rintro c _ ⟨e, rfl⟩
    exact ⟨c • e, kronecker_smul _ _ _⟩

variable [Nonempty A] [Nonempty B]

/-- The values `V_Q(G, ρ)` over all density matrices are bounded by `1`. -/
theorem bddAbove_VQon (G : Game X Y A B) :
    BddAbove (Set.range fun s : DensityOn =>
      VQon (locA s.n s.m) (locB s.n s.m) (densityState s.ρ) G) :=
  ⟨1, by
    rintro _ ⟨s, rfl⟩
    exact VQon_le_one (linearClosed_locA _ _) (linearClosed_locB _ _) s.isState G⟩

/-- The values `V_PQ^j(G, K, ρ)` over all density matrices are bounded by `1`. -/
theorem bddAbove_VPQon (G : Game X Y A B) (τ : Y → B → T) {K : T → Z → ℝ} (hK : IsChannel K) :
    BddAbove (Set.range fun s : DensityOn =>
      VPQon (locA s.n s.m) (locB s.n s.m) (densityState s.ρ) G τ K) :=
  ⟨1, by
    rintro _ ⟨s, rfl⟩
    exact VPQon_le_one (linearClosed_locA _ _) (linearClosed_locB _ _) s.isState G τ hK⟩

/-- **Theorem 7 over all finite-dimensional states, the lower bound**: `V_Q(G) ≤ V_PQ^j(G, K)`. -/
theorem tpVQG_le (G : Game X Y A B) (τ : Y → B → T) {K : T → Z → ℝ} (hK : IsChannel K) :
    tpVQG G ≤ tpVPQG G τ K :=
  ciSup_mono (bddAbove_VPQon G τ hK) fun s =>
    VQon_le_VPQon (linearClosed_locA _ _) (linearClosed_locB _ _) s.isState G τ hK

/-- **Theorem 7 over all finite-dimensional states, the common-mass bound**:
`V_PQ^j(G, K) ≤ δ V_Q(G) + (1 − δ) V_PQ^j(G, id)`. -/
theorem tpVPQG_le_mass [Fintype T] [Nonempty T] [DecidableEq T] (G : Game X Y A B)
    (τ : Y → B → T) {K : T → Z → ℝ} (hK : IsChannel K) :
    tpVPQG G τ K ≤ delta K * tpVQG G + (1 - delta K) * tpVPQG G τ (idCh T) :=
  ciSup_le fun s =>
    (VPQon_le_mass (linearClosed_locA _ _) (linearClosed_locB _ _) s.isState G τ hK).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_VQon G) s) (delta_nonneg hK))
        (mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_VPQon G τ (idCh_isChannel T)) s)
          (sub_nonneg.2 (delta_le_one hK))))

/-- **Theorem 7**: `V_P^I(G, K) ≤ V_PQ^I(G, K)`. -/
theorem VI_le_tpVPQG [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (G : Game X Y A B)
    {K : Y → Z → ℝ} (hK : IsChannel K) : VI G K ≤ tpVPQG G (fun y _ => y) K :=
  let s : DensityOn := Classical.arbitrary _
  (VI_le_VPQon (linearClosed_locA _ _) (linearClosed_locB _ _) s.isState G hK).trans
    (le_ciSup (bddAbove_VPQon G _ hK) s)

/-- **Theorem 7**: `V_P^A(G, K) ≤ V_PQ^A(G, K)`. -/
theorem VA_le_tpVPQG [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (G : Game X Y A B)
    {K : B → Z → ℝ} (hK : IsChannel K) : VA G K ≤ tpVPQG G (fun _ b => b) K :=
  let s : DensityOn := Classical.arbitrary _
  (VA_le_VPQon (linearClosed_locA _ _) (linearClosed_locB _ _) s.isState G hK).trans
    (le_ciSup (bddAbove_VPQon G _ hK) s)

/-- **Theorem 7, a perfect forecast of Bob's input**: `V_PQ^I(G, id) = V_P^I(G, id)`. -/
theorem tpVPQG_perfect_input [DecidableEq X] [DecidableEq Y] [Nonempty X] (G : Game X Y A B) :
    tpVPQG G (fun y _ => y) (idCh Y) = VI G (idCh Y) := by
  unfold tpVPQG
  simp only [VPQon_perfect_input (linearClosed_locA _ _) (linearClosed_locB _ _)
    (DensityOn.isState _) G, ciSup_const]

end Tensor

end QubitsOrAIPredictor
