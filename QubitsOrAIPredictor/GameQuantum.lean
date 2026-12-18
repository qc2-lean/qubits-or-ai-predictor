/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import QubitsOrAIPredictor.GameClassical

/-!
# What a predictor adds: quantum strategies in a finite game

Quantum strategies in any finite game in the commuting-operator model (`QStrat`: a state on a
unital C⋆-algebra, finite POVMs, Alice's effects commuting with Bob's), for the quantum half of
Theorem 7 of the paper. A strategy's payoff with a kernel is that of a garbled strategy with the
perfect kernel (`QU_eq_perfect`); it splits along the kernel's common part (`QU_split`); a
strategy that ignores the forecast pays what it pays without one (`QU_ignore`); a fixed plan is a
strategy on any state (`QU_ofPlan`); and a perfect forecast of Bob's input leaves a state nothing
to add (`QU_perfect_input_le`).
-/

@[expose] public section

namespace QubitsOrAIPredictor

open Finset

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄]

/-! ### Strategies built from a strategy -/

namespace QStrat

variable {X Y A B Z W : Type*} [Fintype A] [Fintype B]

/-- Bob's law `P(b | y) = ω(F^b_y)`. -/
def pB (S : QStrat 𝔄 X Y A B) (y : Y) (b : B) : ℝ := S.ω (S.F y b)

/-- A correlation is nonnegative: commuting positive effects have a positive product. -/
theorem p_nonneg (S : QStrat 𝔄 X Y A B) (x : X) (y : Y) (a : A) (b : B) : 0 ≤ S.p x y a b :=
  S.ω_nonneg _ (Commute.mul_nonneg ((S.hE x).1 a) ((S.hF y).1 b) (S.comm x a y b))

/-- No signaling from Alice to Bob: summing out Alice's answer leaves `ω(F^b_y)`. -/
theorem p_sum_a (S : QStrat 𝔄 X Y A B) (x : X) (y : Y) (b : B) :
    ∑ a, S.p x y a b = S.pB y b := by
  simp only [p, pB]
  rw [← map_sum, ← Finset.sum_mul, (S.hE x).2, one_mul]

/-- Bob's law sums to one. -/
theorem pB_sum (S : QStrat 𝔄 X Y A B) (y : Y) : ∑ b, S.pB y b = 1 := by
  simp only [pB]
  rw [← map_sum, (S.hF y).2, S.ω_one]

/-- The strategy Alice uses when the forecast is `z`. -/
def slice (S : QStrat 𝔄 (X × Z) Y A B) (z : Z) : QStrat 𝔄 X Y A B where
  ω := S.ω
  E x := S.E (x, z)
  F := S.F
  ω_nonneg := S.ω_nonneg
  ω_one := S.ω_one
  hE x := S.hE (x, z)
  hF := S.hF
  comm x := S.comm (x, z)

/-- Alice simulates a garbled forecast: on `z` she draws `w ~ Q(· | z)` and measures as she would on
`w`; her effect is `∑_w Q(w | z) E^a_{xw}`. -/
noncomputable def garble [Fintype W] (S : QStrat 𝔄 (X × W) Y A B) (Q : Z → W → ℝ)
    (hQ : IsChannel Q) : QStrat 𝔄 (X × Z) Y A B where
  ω := S.ω
  E xz a := ∑ w, Q xz.2 w • S.E (xz.1, w) a
  F := S.F
  ω_nonneg := S.ω_nonneg
  ω_one := S.ω_one
  hE xz := by
    refine ⟨fun a => Finset.sum_nonneg fun w _ => smul_nonneg (hQ.1 _ w) ((S.hE _).1 a), ?_⟩
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, (S.hE _).2]
    rw [← Finset.sum_smul, hQ.2, one_smul]
  hF := S.hF
  comm xz a y b := Commute.sum_left _ _ _ fun w _ => (S.comm (xz.1, w) a y b).smul_left _

/-- The correlation of the garbled strategy is the `Q`-average of the correlations. -/
theorem garble_p [Fintype W] (S : QStrat 𝔄 (X × W) Y A B) (Q : Z → W → ℝ) (hQ : IsChannel Q)
    (x : X) (z : Z) (y : Y) (a : A) (b : B) :
    (S.garble Q hQ).p (x, z) y a b = ∑ w, Q z w * S.p (x, w) y a b := by
  simp only [p, garble, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]

/-- A fixed plan `a = f x`, `b = g y` as a quantum strategy on any state: the effects are `0` and
`1`. -/
def ofPlan [DecidableEq A] [DecidableEq B] (ω : 𝔄 →ₗ[ℝ] ℝ) (hω : ∀ T, 0 ≤ T → 0 ≤ ω T)
    (hω1 : ω 1 = 1) (f : X → A) (g : Y → B) : QStrat 𝔄 X Y A B where
  ω := ω
  E x a := if a = f x then 1 else 0
  F y b := if b = g y then 1 else 0
  ω_nonneg := hω
  ω_one := hω1
  hE x := ⟨fun a => by dsimp only; split_ifs <;> simp, by simp⟩
  hF y := ⟨fun b => by dsimp only; split_ifs <;> simp, by simp⟩
  comm x a y b := by split_ifs <;> simp

/-- The correlation of a fixed plan is deterministic. -/
theorem ofPlan_p [DecidableEq A] [DecidableEq B] (ω : 𝔄 →ₗ[ℝ] ℝ) (hω : ∀ T, 0 ≤ T → 0 ≤ ω T)
    (hω1 : ω 1 = 1) (f : X → A) (g : Y → B) (x : X) (y : Y) (a : A) (b : B) :
    (ofPlan ω hω hω1 f g).p x y a b = if a = f x ∧ b = g y then 1 else 0 := by
  simp only [p, ofPlan]
  by_cases h1 : a = f x <;> by_cases h2 : b = g y <;> simp [h1, h2, hω1]

end QStrat

/-! ### Payoffs of strategies -/

section Payoffs

variable {X Y A B Z T : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Z]

/-- Alice ignores the forecast: on input `(x, z)` she measures as `S` does on `x`. -/
def QStrat.ignore (S : QStrat 𝔄 X Y A B) (Z : Type*) : QStrat 𝔄 (X × Z) Y A B where
  ω := S.ω
  E xz := S.E xz.1
  F := S.F
  ω_nonneg := S.ω_nonneg
  ω_one := S.ω_one
  hE xz := S.hE xz.1
  hF := S.hF
  comm xz := S.comm xz.1

/-- A strategy that ignores the forecast pays what it pays without one, for every kernel. -/
theorem QU_ignore (G : Game X Y A B) (τ : Y → B → T) {K : T → Z → ℝ} (hK : IsChannel K)
    (S : QStrat 𝔄 X Y A B) : QU G τ K (S.ignore Z) = QU0 G S := by
  unfold QU QU0
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => ?_
  have h : ∀ z, (S.ignore Z).p (x, z) y a b = S.p x y a b := fun _ => rfl
  simp only [h, ← Finset.sum_mul, hK.2, one_mul]

/-- Moving the outer of four finite sums inside. -/
private theorem sum_inward {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ z, ∑ y, ∑ a, ∑ b, f z y a b = ∑ y, ∑ a, ∑ b, ∑ z, f z y a b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

/-- With the garbled kernel `K'(w | t) = ∑_z K(z | t) Q(w | z)`, a strategy pays what the simulating
strategy `S.garble Q` pays with the kernel `K`: same state, same measurements of Bob. -/
theorem QU_garble {W : Type*} [Fintype W] (G : Game X Y A B) (τ : Y → B → T) (K : T → Z → ℝ)
    (Q : Z → W → ℝ) (hQ : IsChannel Q) (S : QStrat 𝔄 (X × W) Y A B) :
    QU G τ (fun t w => ∑ z, K t z * Q z w) S = QU G τ K (S.garble Q hQ) := by
  unfold QU
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp only [QStrat.garble_p, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring

/-- Every kernel is a garbling of the perfect one, so a strategy with the kernel `K` pays what its
garbling by `K` pays with the perfect predictor. -/
theorem QU_eq_perfect [Fintype T] [DecidableEq T] (G : Game X Y A B) (τ : Y → B → T)
    (K : T → Z → ℝ) (hK : IsChannel K) (S : QStrat 𝔄 (X × Z) Y A B) :
    QU G τ K S = QU G τ (idCh T) (S.garble K hK) := by
  rw [← QU_garble G τ (idCh T) K hK S]
  congr 1
  funext t z
  simp [idCh]

/-- The payoff of a fixed strategy is affine in the kernel. -/
theorem QU_affine (G : Game X Y A B) (τ : Y → B → T) (K₁ K₂ : T → Z → ℝ) (s : ℝ)
    (S : QStrat 𝔄 (X × Z) Y A B) :
    QU G τ (fun t z => s * K₁ t z + (1 - s) * K₂ t z) S =
      s * QU G τ K₁ S + (1 - s) * QU G τ K₂ S := by
  unfold QU
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun z _ => by ring

/-- The split of a payoff along a common part `ν` of the kernel: the part `ν` pays what the slices
of the strategy pay without a forecast, and the rest is the payoff with the kernel `K − ν`. -/
theorem QU_split (G : Game X Y A B) (τ : Y → B → T) (K : T → Z → ℝ) (ν : Z → ℝ)
    (S : QStrat 𝔄 (X × Z) Y A B) :
    QU G τ K S = ∑ z, ν z * QU0 G (S.slice z) + QU G τ (fun t z => K t z - ν z) S := by
  have e : ∑ z, ν z * QU0 G (S.slice z) = QU G τ (fun _ z => ν z) S := by
    unfold QU QU0
    simp only [Finset.mul_sum, QStrat.slice, QStrat.p]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_inward]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => by ring
  rw [e]
  unfold QU
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun z _ => by ring

/-- **Theorem 7, a perfect forecast of Bob's input**: with it, no quantum strategy pays more than
the best plan, `V_P^I(G, id)`. -/
theorem QU_perfect_input_le [DecidableEq X] [DecidableEq Y] [Nonempty A] [Nonempty B]
    [Nonempty X] (G : Game X Y A B) (S : QStrat 𝔄 (X × Y) Y A B) :
    QU G (fun y _ => y) (idCh Y) S ≤ VI G (idCh Y) := by
  have e : QU G (fun y _ => y) (idCh Y) S =
      ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * G.u x y a b * S.p (x, y) y a b := by
    unfold QU
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [idCh]
  rw [e]
  exact ns_perfect_input_le G (fun x z y a b => S.p (x, z) y a b)
    (fun x z y a b => S.p_nonneg _ _ _ _) S.pB (fun x z y b => S.p_sum_a (x, z) y b) S.pB_sum

/-- A fixed plan, as a quantum strategy on any state, pays its classical payoff. So every value with
a state is at least the value with the predictor alone. -/
theorem QU_ofPlan [DecidableEq A] [DecidableEq B] (G : Game X Y A B) (τ : Y → B → T)
    (K : T → Z → ℝ) (ω : 𝔄 →ₗ[ℝ] ℝ) (hω : ∀ T, 0 ≤ T → 0 ≤ ω T) (hω1 : ω 1 = 1)
    (f : X → Z → A) (g : Y → B) :
    QU G τ K (QStrat.ofPlan ω hω hω1 (fun xz : X × Z => f xz.1 xz.2) g) = planPay G τ K f g := by
  unfold QU planPay
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [QStrat.ofPlan_p, Finset.mul_sum]
  have : ∀ a, ∑ b, ∑ z, G.μ x y * G.u x y a b *
      (K (τ y b) z * if a = f x z ∧ b = g y then 1 else 0) =
      ∑ z, G.μ x y * G.u x y a (g y) * (K (τ y (g y)) z * if a = f x z then 1 else 0) := by
    intro a
    rw [Finset.sum_eq_single (g y)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (f x z)]
  · simp; ring
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

end Payoffs

end QubitsOrAIPredictor
