/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import QubitsOrAIPredictor.CHSHClassical
public import QubitsOrAIPredictor.MaxLaw
public import QubitsOrAIPredictor.Complement

/-!
# Shared coins of any law

"With any coins" in Theorems 3, 5 and 6 of the paper: a seed drawn from any probability space
picks the plans, or the state and the measurements, and each bound holds on average. The average
is Lean's Bochner integral, which is `0` when the integrand is not integrable, so the bounds need
no measurability assumption.
-/

@[expose] public section

namespace QubitsOrAIPredictor

open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If a winning probability is at most `c ≥ 0` for every value of the seed, its average over the
seed is at most `c`. If the integrand is not integrable, Lean's integral is `0`, and the bound
still holds. -/
theorem integral_le_of_le (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Ω → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ l, W l ≤ c) : ∫ l, W l ∂μ ≤ c := by
  by_cases hi : Integrable W μ
  · calc ∫ l, W l ∂μ ≤ ∫ _, c ∂μ := integral_mono hi (integrable_const c) h
      _ = c := by simp
  · rw [integral_undef hi]; exact hc

/-- **Theorem 3, with any coins**: in either case, every classical plan whose coins are a seed of
any law `μ` on any measurable space wins with probability at most `(1 + p)/2`. -/
theorem forecast_bound_coins (k : Case) {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → Bool → Bool → Bool) (g : Ω → Bool → Bool) :
    seedWinProb k p μ f g ≤ (1 + p) / 2 :=
  integral_le_of_le μ (by linarith) fun _ => forecast_bound k hp hp1 _ _

/-- **Theorem 5, with shared coins of any law**: the seed `l ~ μ` chooses a unital C⋆-algebra `A l`,
a state `ω l` on it and two-outcome measurements `Aop l`, `B l`, Alice's commuting with Bob's
(private coins are part of the measurements). The team wins with the average of `stateWinProb1`
over the seed, so with probability at most `max{(2 + √2)/4, (1 + p)/2}`. -/
theorem maxLaw_bound_coins {p : ℝ} (hp : 1 / 2 ≤ p) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → Type*} [∀ l, CStarAlgebra (A l)] [∀ l, PartialOrder (A l)]
    [∀ l, StarOrderedRing (A l)] (ω : ∀ l, A l →ₗ[ℝ] ℝ) (hω : ∀ l T, 0 ≤ T → 0 ≤ ω l T)
    (hω1 : ∀ l, ω l 1 = 1) (Aop : ∀ l, Bool → Bool → A l) (B : ∀ l, Bool → A l)
    (hA : ∀ l x z, IsMeas (Aop l x z)) (hB : ∀ l y, IsMeas (B l y))
    (hcomm : ∀ l x z y, Commute (Aop l x z) (B l y)) :
    ∫ l, stateWinProb1 (ω l) p (Aop l) (B l) ∂μ ≤ max ((2 + Real.sqrt 2) / 4) ((1 + p) / 2) :=
  integral_le_of_le μ (le_max_of_le_left (by positivity)) fun l =>
    maxLaw_bound hp (ω l) (hω l) (hω1 l) (Aop l) (B l) (hA l) (hB l)
      (hcomm l)

/-- **Theorem 6, with shared coins of any law**: as `maxLaw_bound_coins`, the team wins with
probability at most `(1 + √(p² + (1 − p)²))/2`. -/
theorem complement_bound_coins (p : ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → Type*} [∀ l, CStarAlgebra (A l)] [∀ l, PartialOrder (A l)]
    [∀ l, StarOrderedRing (A l)] (ω : ∀ l, A l →ₗ[ℝ] ℝ) (hω : ∀ l T, 0 ≤ T → 0 ≤ ω l T)
    (hω1 : ∀ l, ω l 1 = 1) (Aop : ∀ l, Bool → Bool → A l) (B : ∀ l, Bool → A l)
    (hA : ∀ l x z, IsMeas (Aop l x z)) (hB : ∀ l y, IsMeas (B l y))
    (hcomm : ∀ l x z y, Commute (Aop l x z) (B l y)) :
    ∫ l, stateWinProb2 (ω l) p (Aop l) (B l) ∂μ ≤ (1 + Real.sqrt (p ^ 2 + (1 - p) ^ 2)) / 2 :=
  integral_le_of_le μ (by positivity) fun l =>
    complement_bound p (ω l) (hω l) (hω1 l) (Aop l) (B l) (hA l) (hB l)
      (hcomm l)

end QubitsOrAIPredictor
