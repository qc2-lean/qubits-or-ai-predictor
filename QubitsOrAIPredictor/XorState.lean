/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import QubitsOrAIPredictor.XorClassical
public import QubitsOrAIPredictor.OperatorBounds

/-!
# The row-sum test: values on a state

The quantum half of Theorem 9 of the paper. In an XOR game, on any state, the winning probability
with a forecast of Bob's answer is that of the strategy in which Alice ignores the forecast (she
averages her measurements over it) plus `1/2 ∑_x m_x ∑_z d_z ω(A_xz)`; so the forecast adds at
most `η(K) R_A(G)/2` to the value on each fixed state, in the commuting-operator model and in the
tensor-product model, and over all finite-dimensional states, and nothing when every row sum is
zero. XOR games in operator form are due to Tsirelson (Lett. Math. Phys. 4 (1980)) and Cleve,
Høyer, Toner and Watrous (CCC 2004).
-/

@[expose] public section

namespace QubitsOrAIPredictor

open Finset

/-! ### The bias identity on a state -/

section Bias

variable {A : Type*} [CStarAlgebra A] {X Y Z : Type*}

/-- The winning part of the joint law with the signal drawn from Bob's outcome:
`∑_b K(z | b) ∑_{a ⊕ b = c} ω(E_a F_b)` is
`½ (k_z + d_z ω(U) + (−1)^c d_z ω(T) + (−1)^c k_z ω(T U))`. -/
theorem xor_win_sum_kernel (ω : A →ₗ[ℝ] ℝ) (hω1 : ω 1 = 1) (K : Bool → Z → ℝ) (z : Z) (c : Bool)
    (T U : A) :
    ∑ b : Bool, K b z * ∑ a : Bool, (if (a ^^ b) = c then ω (outc T a * outc U b) else 0) =
      1 / 2 * (kerMean K z + kerDiff K z * ω U + sgn c * kerDiff K z * ω T +
        sgn c * kerMean K z * ω (T * U)) := by
  cases c <;> simp [omega_outc, hω1, sgn, kerMean, kerDiff] <;> ring

variable [Fintype Z]

/-- Alice's measurement that ignores the forecast, `Ā_x = ∑_z k_z A_xz`: she draws `z` from the mean
row herself. -/
noncomputable def xorAvgA (K : Bool → Z → ℝ) (Aop : X → Z → A) (x : X) : A :=
  ∑ z, kerMean K z • Aop x z

/-- The measurement that ignores the forecast commutes with Bob's measurements when Alice's do. -/
theorem commute_xorAvgA (K : Bool → Z → ℝ) (Aop : X → Z → A) (B : Y → A)
    (hcomm : ∀ x z y, Commute (Aop x z) (B y)) (x : X) (y : Y) :
    Commute (xorAvgA K Aop x) (B y) :=
  Commute.sum_left _ _ _ fun z _ => (hcomm x z y).smul_left _

variable [Fintype X] [Fintype Y]

/-- The winning probability without a forecast: `1/2 + 1/2 ∑_{x,y} w_xy ω(A_x B_y)`. -/
theorem xorWin_eq (ω : A →ₗ[ℝ] ℝ) (hω1 : ω 1 = 1) {μ : X → Y → ℝ} (hμ1 : ∑ x, ∑ y, μ x y = 1)
    (f : X → Y → Bool) (Aop : X → A) (B : Y → A) :
    xorWin ω μ f Aop B = 1 / 2 + 1 / 2 * ∑ x, ∑ y, xorW μ f x y * ω (Aop x * B y) := by
  calc xorWin ω μ f Aop B
      = ∑ x, ∑ y, (μ x y / 2 + 1 / 2 * (xorW μ f x y * ω (Aop x * B y))) :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
          rw [xor_win_sum_outc ω hω1]; unfold xorW; ring
    _ = (∑ x, ∑ y, μ x y) / 2 + 1 / 2 * ∑ x, ∑ y, xorW μ f x y * ω (Aop x * B y) := by
        simp only [sum_add_distrib, sum_div, mul_sum]
    _ = _ := by rw [hμ1]

/-- **The bias identity on a state**, for any XOR game, any action kernel, any normalized linear
functional `ω` and any operators (no positivity or commutation is used):
`Pr[win] = 1/2 + 1/2 ∑_{x,z} [k_z ∑_y w_xy ω(A_xz B_y) + d_z m_x ω(A_xz)]`. Bob's marginal cancels
because `∑_z d_z = 0`. -/
theorem xorWinA_eq (ω : A →ₗ[ℝ] ℝ) (hω1 : ω 1 = 1) {μ : X → Y → ℝ} (hμ1 : ∑ x, ∑ y, μ x y = 1)
    (f : X → Y → Bool) {K : Bool → Z → ℝ} (hK : IsChannel K) (Aop : X → Z → A) (B : Y → A) :
    xorWinA ω μ f K Aop B =
      1 / 2 + 1 / 2 * ∑ x, ∑ z, (kerMean K z * ∑ y, xorW μ f x y * ω (Aop x z * B y) +
        kerDiff K z * xorRow μ f x * ω (Aop x z)) := by
  have h : ∀ x y z, ∑ b : Bool, μ x y * K b z * ∑ a : Bool,
        (if (a ^^ b) = f x y then ω (outc (Aop x z) a * outc (B y) b) else 0) =
      μ x y / 2 * kerMean K z + μ x y / 2 * ω (B y) * kerDiff K z +
        1 / 2 * (kerMean K z * (xorW μ f x y * ω (Aop x z * B y)) +
          kerDiff K z * xorW μ f x y * ω (Aop x z)) := by
    intro x y z
    simp only [mul_assoc]
    rw [← mul_sum, xor_win_sum_kernel ω hω1]
    unfold xorW; ring
  have h1 : ∀ x y, ∑ z, (μ x y / 2 * kerMean K z + μ x y / 2 * ω (B y) * kerDiff K z) =
      μ x y / 2 := by
    intro x y
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, kerMean_sum hK, kerDiff_sum hK]; ring
  have h2 : ∀ x, ∑ y, ∑ z, 1 / 2 * (kerMean K z * (xorW μ f x y * ω (Aop x z * B y)) +
        kerDiff K z * xorW μ f x y * ω (Aop x z)) =
      1 / 2 * ∑ z, (kerMean K z * ∑ y, xorW μ f x y * ω (Aop x z * B y) +
        kerDiff K z * xorRow μ f x * ω (Aop x z)) := by
    intro x
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold xorRow
    rw [← mul_sum, sum_add_distrib, ← mul_sum, mul_sum (a := kerDiff K z), sum_mul]
  calc xorWinA ω μ f K Aop B
      = ∑ x, ∑ y, ∑ z, (μ x y / 2 * kerMean K z + μ x y / 2 * ω (B y) * kerDiff K z +
          1 / 2 * (kerMean K z * (xorW μ f x y * ω (Aop x z * B y)) +
            kerDiff K z * xorW μ f x y * ω (Aop x z))) :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => h x y z
    _ = ∑ x, ((∑ y, μ x y) / 2 + 1 / 2 * ∑ z,
          (kerMean K z * ∑ y, xorW μ f x y * ω (Aop x z * B y) +
            kerDiff K z * xorRow μ f x * ω (Aop x z))) := by
        refine sum_congr rfl fun x _ => ?_
        rw [← h2 x, sum_div, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_add_distrib, h1]
    _ = (∑ x, ∑ y, μ x y) / 2 + 1 / 2 * ∑ x, ∑ z,
          (kerMean K z * ∑ y, xorW μ f x y * ω (Aop x z * B y) +
            kerDiff K z * xorRow μ f x * ω (Aop x z)) := by
        rw [sum_add_distrib, ← sum_div, ← mul_sum]
    _ = _ := by rw [hμ1]

/-- The forecast enters through Alice's marginals only: the winning probability with the forecast is
that of the strategy that ignores it, `(ω, Ā, B)`, plus `1/2 ∑_x m_x ∑_z d_z ω(A_xz)`. -/
theorem xorWinA_eq_avg (ω : A →ₗ[ℝ] ℝ) (hω1 : ω 1 = 1) {μ : X → Y → ℝ}
    (hμ1 : ∑ x, ∑ y, μ x y = 1) (f : X → Y → Bool) {K : Bool → Z → ℝ} (hK : IsChannel K)
    (Aop : X → Z → A) (B : Y → A) :
    xorWinA ω μ f K Aop B = xorWin ω μ f (xorAvgA K Aop) B +
      1 / 2 * ∑ x, xorRow μ f x * ∑ z, kerDiff K z * ω (Aop x z) := by
  rw [xorWinA_eq ω hω1 hμ1 f hK, xorWin_eq ω hω1 hμ1]
  have e : ∀ x, ∑ y, xorW μ f x y * ω (xorAvgA K Aop x * B y) =
      ∑ z, kerMean K z * ∑ y, xorW μ f x y * ω (Aop x z * B y) := by
    intro x
    simp only [xorAvgA, sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
  simp only [e, sum_add_distrib, mul_add, mul_sum]
  rw [add_assoc]
  congr 2
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring

/-- A strategy that ignores the forecast is a strategy with it: if Alice's measurement does not
depend on the signal, the winning probability is the one without a forecast. -/
theorem xorWinA_ignore (ω : A →ₗ[ℝ] ℝ) (hω1 : ω 1 = 1) {μ : X → Y → ℝ}
    (hμ1 : ∑ x, ∑ y, μ x y = 1) (f : X → Y → Bool) {K : Bool → Z → ℝ} (hK : IsChannel K)
    (Aop : X → A) (B : Y → A) :
    xorWinA ω μ f K (fun x _ => Aop x) B = xorWin ω μ f Aop B := by
  rw [xorWinA_eq ω hω1 hμ1 f hK, xorWin_eq ω hω1 hμ1]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, kerMean_sum hK, kerDiff_sum hK]
  ring

end Bias

/-! ### What the forecast adds to one strategy -/

section Gain

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {X Y Z : Type*} [Fintype Z]

/-- The measurement that ignores the forecast is a two-outcome measurement. -/
theorem isMeas_xorAvgA {K : Bool → Z → ℝ} (hK : IsChannel K) (Aop : X → Z → A)
    (hA : ∀ x z, IsMeas (Aop x z)) (x : X) : IsMeas (xorAvgA K Aop x) :=
  isMeas_convex_sum _ (kerMean_nonneg hK) (kerMean_sum hK) _ fun z => hA x z

variable [Fintype X] [Fintype Y]

/-- **Theorem 9 for one strategy**: for every finite XOR game with binary answers, every action
kernel and every state, the strategy with the forecast wins at most `η(K) R_A(G)/2` more than
the strategy `(ω, Ā, B)` that ignores it, on the same state. -/
theorem xor_gain_le_anyState (ω : A →ₗ[ℝ] ℝ) (hω : ∀ T, 0 ≤ T → 0 ≤ ω T) (hω1 : ω 1 = 1)
    {μ : X → Y → ℝ} (hμ1 : ∑ x, ∑ y, μ x y = 1) (f : X → Y → Bool) {K : Bool → Z → ℝ}
    (hK : IsChannel K) (Aop : X → Z → A) (B : Y → A) (hA : ∀ x z, IsMeas (Aop x z)) :
    xorWinA ω μ f K Aop B ≤ xorWin ω μ f (xorAvgA K Aop) B + kerEta K * xorRA μ f / 2 := by
  rw [xorWinA_eq_avg ω hω1 hμ1 f hK]
  have hz : ∀ x, |∑ z, kerDiff K z * ω (Aop x z)| ≤ kerEta K := fun x =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_state_le_one ω hω hω1 (hA x z)))
  have : ∑ x, xorRow μ f x * ∑ z, kerDiff K z * ω (Aop x z) ≤ kerEta K * xorRA μ f := by
    unfold xorRA
    rw [mul_sum]
    refine sum_le_sum fun x _ => (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hz x) (abs_nonneg _)
  linarith

end Gain

/-! ### Two sets of winning probabilities -/

/-- What the proof of Theorem 9 uses about the set `S` of winning probabilities with the forecast
and the set `T` without it: some strategy exists; a probability is at most one; a strategy without
the forecast is one with it (Alice ignores the signal); and a strategy with the forecast wins at
most `c` more than some strategy without it. -/
structure GainPair (S T : Set ℝ) (c : ℝ) : Prop where
  ne : T.Nonempty
  le_one : ∀ s ∈ S, s ≤ 1
  ts : ∀ t ∈ T, ∃ s ∈ S, t ≤ s
  st : ∀ s ∈ S, ∃ t ∈ T, s ≤ t + c

namespace GainPair

variable {S T : Set ℝ} {c : ℝ}

/-- Some strategy with the forecast exists. -/
theorem neS (h : GainPair S T c) : S.Nonempty := by
  obtain ⟨t, ht⟩ := h.ne
  obtain ⟨s, hs, _⟩ := h.ts t ht
  exact ⟨s, hs⟩

/-- The winning probabilities with the forecast are bounded. -/
theorem bddS (h : GainPair S T c) : BddAbove S := ⟨1, h.le_one⟩

/-- The winning probabilities without the forecast are bounded. -/
theorem bddT (h : GainPair S T c) : BddAbove T :=
  ⟨1, fun t ht => by obtain ⟨s, hs, hts⟩ := h.ts t ht; exact hts.trans (h.le_one s hs)⟩

/-- The value with the forecast is at least the value without it. -/
theorem sSup_le_sSup (h : GainPair S T c) : sSup T ≤ sSup S :=
  csSup_le h.ne fun t ht => by
    obtain ⟨s, hs, hts⟩ := h.ts t ht
    exact hts.trans (le_csSup h.bddS hs)

/-- The value with the forecast is at most the value without it plus `c`. -/
theorem sSup_le_add (h : GainPair S T c) : sSup S ≤ sSup T + c :=
  csSup_le h.neS fun s hs => by
    obtain ⟨t, ht, hst⟩ := h.st s hs
    linarith [le_csSup h.bddT ht]

/-- The hypotheses pass to unions over a nonempty family (all states, all dimensions). -/
theorem iUnion {ι : Sort*} [Nonempty ι] {S T : ι → Set ℝ} {c : ℝ}
    (h : ∀ i, GainPair (S i) (T i) c) : GainPair (⋃ i, S i) (⋃ i, T i) c where
  ne := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨t, ht⟩ := (h i).ne
    exact ⟨t, Set.mem_iUnion.2 ⟨i, ht⟩⟩
  le_one s hs := by obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hs; exact (h i).le_one s hi
  ts t ht := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    obtain ⟨s, hs, hts⟩ := (h i).ts t hi
    exact ⟨s, Set.mem_iUnion.2 ⟨i, hs⟩, hts⟩
  st s hs := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hs
    obtain ⟨t, ht, hst⟩ := (h i).st s hi
    exact ⟨t, Set.mem_iUnion.2 ⟨i, ht⟩, hst⟩

end GainPair

/-! ### The values on a fixed state -/

section State

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- What is asked of a model `(SA, SB)`: Alice may mix her measurements (she can draw the signal
herself), and both may answer a constant. -/
structure XorLocal (SA SB : Set A) : Prop where
  conv : Convex ℝ SA
  oneA : (1 : A) ∈ SA
  oneB : (1 : A) ∈ SB

/-- A winning probability is at most one: for a state and commuting two-outcome measurements,
`ω(E_a F_b) ≥ 0`, and the law of `(z, a, b)` given `(x, y)` sums to one. -/
theorem xorWinA_le_one {ω : A →ₗ[ℝ] ℝ} (hω : IsState ω) {μ : X → Y → ℝ} (hμ0 : ∀ x y, 0 ≤ μ x y)
    (hμ1 : ∑ x, ∑ y, μ x y = 1) (f : X → Y → Bool) {K : Bool → Z → ℝ} (hK : IsChannel K)
    (Aop : X → Z → A) (B : Y → A) (hA : ∀ x z, IsMeas (Aop x z)) (hB : ∀ y, IsMeas (B y))
    (hcomm : ∀ x z y, Commute (Aop x z) (B y)) : xorWinA ω μ f K Aop B ≤ 1 := by
  have h1 : ∀ x y z (b : Bool),
      ∑ a : Bool, (if (a ^^ b) = f x y then ω (outc (Aop x z) a * outc (B y) b) else 0) ≤
        ω (outc (B y) b) := by
    intro x y z b
    calc ∑ a : Bool, (if (a ^^ b) = f x y then ω (outc (Aop x z) a * outc (B y) b) else 0)
        ≤ ∑ a : Bool, ω (outc (Aop x z) a * outc (B y) b) := by
          refine sum_le_sum fun a _ => ?_
          have h0 : 0 ≤ ω (outc (Aop x z) a * outc (B y) b) :=
            hω.1 _ (Commute.mul_nonneg (outc_nonneg (hA x z) a) (outc_nonneg (hB y) b)
              (commute_outc (hcomm x z y) a b))
          split_ifs
          · exact le_rfl
          · exact h0
      _ = ω (outc (B y) b) := by rw [← map_sum, ← sum_mul, outc_sum, one_mul]
  have h2 : ∀ x y, ∑ z, ∑ b : Bool, μ x y * K b z *
      ∑ a : Bool, (if (a ^^ b) = f x y then ω (outc (Aop x z) a * outc (B y) b) else 0) ≤
        μ x y := by
    intro x y
    calc ∑ z, ∑ b : Bool, μ x y * K b z *
          ∑ a : Bool, (if (a ^^ b) = f x y then ω (outc (Aop x z) a * outc (B y) b) else 0)
        ≤ ∑ z, ∑ b : Bool, μ x y * K b z * ω (outc (B y) b) :=
          sum_le_sum fun z _ => sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (h1 x y z b) (mul_nonneg (hμ0 x y) (hK.1 b z))
      _ = ∑ b : Bool, μ x y * ω (outc (B y) b) * ∑ z, K b z := by
          rw [sum_comm]
          refine sum_congr rfl fun b _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun z _ => by ring
      _ = μ x y * ω (∑ b : Bool, outc (B y) b) := by
          simp only [hK.2, mul_one, map_sum, mul_sum]
      _ = μ x y := by rw [outc_sum, hω.2, mul_one]
  unfold xorWinA
  calc _ ≤ ∑ x, ∑ y, μ x y := sum_le_sum fun x _ => sum_le_sum fun y _ => h2 x y
    _ = 1 := hμ1

variable {μ : X → Y → ℝ} {f : X → Y → Bool} {K : Bool → Z → ℝ}

/-- The sets of winning probabilities on a state, with and without the forecast, satisfy the
hypotheses with `c = η(K) R_A(G)/2`: a strategy that ignores the forecast is a strategy with it
(`xorWinA_ignore`), and a strategy with the forecast wins at most `c` more than the one that
averages Alice's measurements over it (`xor_gain_le_anyState`), admissible by convexity. -/
theorem gainPair_state {SA SB : Set A} (hL : XorLocal SA SB) {ω : A →ₗ[ℝ] ℝ} (hω : IsState ω)
    (hμ0 : ∀ x y, 0 ≤ μ x y) (hμ1 : ∑ x, ∑ y, μ x y = 1) (f : X → Y → Bool) (hK : IsChannel K) :
    GainPair (xorWinASet SA SB ω μ f K) (xorWinSet SA SB ω μ f) (kerEta K * xorRA μ f / 2) := by
  have hconst : XorAdm SA SB (fun _ : X => (1 : A)) (fun _ : Y => (1 : A)) :=
    ⟨fun _ => hL.oneA, fun _ => isMeas_one, fun _ => hL.oneB, fun _ => isMeas_one,
      fun _ _ => Commute.one_right _⟩
  refine ⟨⟨_, _, _, hconst, rfl⟩, ?_, ?_, ?_⟩
  · rintro s ⟨Aop, B, ⟨-, hA, -, hB, hc⟩, rfl⟩
    exact xorWinA_le_one hω hμ0 hμ1 f hK Aop B (fun x z => hA (x, z)) hB
      (fun x z y => hc (x, z) y)
  · rintro t ⟨Aop, B, ⟨hA1, hA2, hB1, hB2, hc⟩, rfl⟩
    exact ⟨_, ⟨fun x _ => Aop x, B, ⟨fun p => hA1 p.1, fun p => hA2 p.1, hB1, hB2,
      fun p y => hc p.1 y⟩, rfl⟩, (xorWinA_ignore ω hω.2 hμ1 f hK Aop B).ge⟩
  · rintro s ⟨Aop, B, ⟨hA1, hA2, hB1, hB2, hc⟩, rfl⟩
    refine ⟨_, ⟨xorAvgA K Aop, B, ⟨fun x => ?_, fun x => ?_, hB1, hB2, fun x y => ?_⟩, rfl⟩,
      xor_gain_le_anyState ω hω.1 hω.2 hμ1 f hK Aop B fun x z => hA2 (x, z)⟩
    · exact hL.conv.sum_mem (fun z _ => kerMean_nonneg hK z) (kerMean_sum hK)
        fun z _ => hA1 (x, z)
    · exact isMeas_xorAvgA hK Aop (fun x z => hA2 (x, z)) x
    · exact commute_xorAvgA K Aop B (fun x z y => hc (x, z) y) x y

/-- **Theorem 9 on a fixed state**: for every finite XOR game with binary answers, every action
kernel `K` and every state `ω`, in any model `(SA, SB)` (the commuting-operator model,
`xorLocal_univ`; the tensor-product model, `xorLocal_tens`),
`V_Q(G, ρ) ≤ V_PQ^A(G, K, ρ) ≤ V_Q(G, ρ) + η(K) R_A(G)/2`. -/
theorem xorVAQ_bound {SA SB : Set A} (hL : XorLocal SA SB) {ω : A →ₗ[ℝ] ℝ} (hω : IsState ω)
    (hμ0 : ∀ x y, 0 ≤ μ x y) (hμ1 : ∑ x, ∑ y, μ x y = 1) (f : X → Y → Bool) (hK : IsChannel K) :
    xorVQ SA SB ω μ f ≤ xorVAQ SA SB ω μ f K ∧
      xorVAQ SA SB ω μ f K ≤ xorVQ SA SB ω μ f + kerEta K * xorRA μ f / 2 :=
  ⟨(gainPair_state hL hω hμ0 hμ1 f hK).sSup_le_sSup,
    (gainPair_state hL hω hμ0 hμ1 f hK).sSup_le_add⟩

/-- **Theorem 9 on a fixed state, zero row sums**: if every row sum vanishes, then for every
action kernel and every state, `V_PQ^A(G, K, ρ) = V_Q(G, ρ)`. -/
theorem xorVAQ_eq_of_zero_rows {SA SB : Set A} (hL : XorLocal SA SB) {ω : A →ₗ[ℝ] ℝ}
    (hω : IsState ω) (hμ0 : ∀ x y, 0 ≤ μ x y) (hμ1 : ∑ x, ∑ y, μ x y = 1) (f : X → Y → Bool)
    (hK : IsChannel K) (h0 : ∀ x, xorRow μ f x = 0) :
    xorVAQ SA SB ω μ f K = xorVQ SA SB ω μ f := by
  have h := xorVAQ_bound hL hω hμ0 hμ1 f hK
  rw [(xorRA_eq_zero_iff μ f).2 h0] at h
  linarith [h.1, h.2]

end State

/-- The commuting-operator model: no restriction beyond commutation. -/
theorem xorLocal_univ {A : Type*} [CStarAlgebra A] : XorLocal (Set.univ : Set A) Set.univ :=
  ⟨convex_univ, trivial, trivial⟩

/-! ### The tensor-product model, and all finite-dimensional states -/

section Tensor

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker ComplexOrder

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- The tensor-product model is a model: Alice's local measurements form a convex set containing
the identity, and Bob may answer a constant. -/
theorem xorLocal_tens {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    XorLocal (tensA ι κ) (tensB ι κ) where
  conv := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s t hs ht hst
    refine ⟨s • a + t • b, ?_, ?_⟩
    · have h := isMeas_convex_sum (fun i : Bool => if i then s else t)
        (fun i => by cases i <;> simp [hs, ht]) (by simp [hst])
        (fun i : Bool => if i then a else b) (fun i => by cases i <;> simpa)
      simpa using h
    · simp only [add_kronecker, smul_kronecker]
  oneA := ⟨1, isMeas_one, one_kronecker_one⟩
  oneB := ⟨1, isMeas_one, one_kronecker_one⟩

variable {μ : X → Y → ℝ} {f : X → Y → Bool} {K : Bool → Z → ℝ}

/-- The sets of winning probabilities over all density matrices satisfy the hypotheses. -/
theorem gainPair_tp (hμ0 : ∀ x y, 0 ≤ μ x y) (hμ1 : ∑ x, ∑ y, μ x y = 1) (f : X → Y → Bool)
    (hK : IsChannel K) :
    GainPair (⋃ s : DensityOn, xorWinASet (tensA (Fin s.n) (Fin s.m)) (tensB (Fin s.n) (Fin s.m))
        (densityState s.ρ) μ f K)
      (⋃ s : DensityOn, xorWinSet (tensA (Fin s.n) (Fin s.m)) (tensB (Fin s.n) (Fin s.m))
        (densityState s.ρ) μ f) (kerEta K * xorRA μ f / 2) :=
  GainPair.iUnion fun s : DensityOn => gainPair_state xorLocal_tens s.isState hμ0 hμ1 f hK

/-- **Theorem 9 over all finite-dimensional states**:
`V_Q(G) ≤ V_PQ^A(G, K) ≤ V_Q(G) + η(K) R_A(G)/2`. -/
theorem tpVAQ_bound (hμ0 : ∀ x y, 0 ≤ μ x y) (hμ1 : ∑ x, ∑ y, μ x y = 1) (f : X → Y → Bool)
    (hK : IsChannel K) :
    tpVQ μ f ≤ tpVAQ μ f K ∧ tpVAQ μ f K ≤ tpVQ μ f + kerEta K * xorRA μ f / 2 :=
  ⟨(gainPair_tp hμ0 hμ1 f hK).sSup_le_sSup, (gainPair_tp hμ0 hμ1 f hK).sSup_le_add⟩

/-- **Theorem 9 over all finite-dimensional states, zero row sums**: if every row sum vanishes,
`V_PQ^A(G, K) = V_Q(G)` for every action kernel. -/
theorem tpVAQ_eq_of_zero_rows (hμ0 : ∀ x y, 0 ≤ μ x y) (hμ1 : ∑ x, ∑ y, μ x y = 1)
    (f : X → Y → Bool) (hK : IsChannel K) (h0 : ∀ x, xorRow μ f x = 0) :
    tpVAQ μ f K = tpVQ μ f := by
  have h := tpVAQ_bound hμ0 hμ1 f hK
  rw [(xorRA_eq_zero_iff μ f).2 h0] at h
  linarith [h.1, h.2]

end Tensor

end QubitsOrAIPredictor
