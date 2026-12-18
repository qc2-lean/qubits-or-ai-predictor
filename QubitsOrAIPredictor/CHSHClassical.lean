/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import QubitsOrAIPredictor.Defs

/-!
# CHSH with an AI predictor: classical plans

Fixed plans in the CHSH game with a forecast of Bob's answer (case 1) or of his private bit
(case 2): of the eight cells of a plan's table at most six are won, so no plan wins with
probability above `(1 + p)/2`, and the paper's plans reach it. This is Theorem 3 of the paper
(the value is known: Pawłowski et al., New J. Phys. 12 (2010); Pütz et al., Phys. Rev. Lett. 113
(2014)) and the classical side of Corollary 4.
-/

@[expose] public section

namespace QubitsOrAIPredictor

open Finset

/-! ### Fixed plans and their best value -/

/-- Every fixed pair of plans wins with probability at most `V k p`. -/
theorem winProb_le_V (k : Case) (p : ℝ) (f : Bool → Bool → Bool) (g : Bool → Bool) :
    winProb k p f g ≤ V k p :=
  le_sup' (fun fg : (Bool → Bool → Bool) × (Bool → Bool) => winProb k p fg.1 fg.2)
    (mem_univ (f, g))

/-- An upper bound on every fixed pair of plans bounds `V k p`. -/
theorem V_le {k : Case} {p c : ℝ} (h : ∀ f g, winProb k p f g ≤ c) : V k p ≤ c :=
  sup'_le _ _ fun fg _ => h fg.1 fg.2

/-- An upper bound reached by one pair of plans is the value `V k p`. -/
theorem V_eq_of {k : Case} {p c : ℝ} (h : ∀ f g, winProb k p f g ≤ c) (f : Bool → Bool → Bool)
    (g : Bool → Bool) (he : winProb k p f g = c) : V k p = c :=
  le_antisymm (V_le h) (he ▸ winProb_le_V k p f g)

/-! ### Eight cells, at most six wins -/

/-- The cell `(x, y, e)` of a fixed plan's table is won; the forecast is `z = t ⊕ e`, so it is
right when `e = false`. -/
def cellWon (k : Case) (f : Bool → Bool → Bool) (g : Bool → Bool) (x y e : Bool) : Bool :=
  wins x y (f x (k.target y (g y) ^^ e)) (g y)

/-- The number of cells won in the row `e`: `N₀` when the forecast is right (`e = false`), `N₁`
when it is wrong. -/
def rowWins (k : Case) (f : Bool → Bool → Bool) (g : Bool → Bool) (e : Bool) : ℕ :=
  (if cellWon k f g false false e then 1 else 0) + (if cellWon k f g false true e then 1 else 0) +
    (if cellWon k f g true false e then 1 else 0) + (if cellWon k f g true true e then 1 else 0)

/-- Averaging over the forecast: `∑_z K_p(z | t) F z = p F t + (1 − p) F (¬t)`. -/
theorem channel_sum (p : ℝ) (t : Bool) (F : Bool → ℝ) :
    ∑ z : Bool, channel p t z * F z = p * F t + (1 - p) * F (!t) := by
  cases t <;> simp [channel]; ring

/-- A pair of fixed plans wins with probability `(p N₀ + (1 − p) N₁)/4`. -/
theorem winProb_eq_rows (k : Case) (p : ℝ) (f : Bool → Bool → Bool) (g : Bool → Bool) :
    winProb k p f g = (p * rowWins k f g false + (1 - p) * rowWins k f g true) / 4 := by
  have h : ∀ x y : Bool, ∑ z : Bool, (1 / 4 : ℝ) * channel p (k.target y (g y)) z * winPay x y
      (f x z) (g y)
      = (1 / 4) * (p * (if cellWon k f g x y false then 1 else 0) +
          (1 - p) * (if cellWon k f g x y true then 1 else 0)) := by
    intro x y
    have := channel_sum p (k.target y (g y)) (fun z => winPay x y (f x z) (g y))
    simp only [cellWon, Bool.xor_false, Bool.xor_true, winPay] at this ⊢
    rw [← this, mul_sum]; exact sum_congr rfl fun z _ => by ring
  simp only [winProb, h, rowWins, Fintype.sum_bool]
  push_cast
  split_ifs <;> ring

/-- Each row has at most four winning cells. -/
theorem rowWins_le_four (k : Case) (f : Bool → Bool → Bool) (g : Bool → Bool) (e : Bool) :
    rowWins k f g e ≤ 4 := by
  unfold rowWins; split_ifs <;> simp

/-- **Eight cells, at most six wins**: in either case, for every pair of fixed plans,
`N₀ + N₁ ≤ 6`. The proof checks all pairs of fixed plans. -/
theorem eight_cells_six_wins (k : Case) (f : Bool → Bool → Bool) (g : Bool → Bool) :
    rowWins k f g false + rowWins k f g true ≤ 6 := by
  cases k
  · revert f g; decide
  · revert f g; decide

/-- **Theorem 3, the bound**: in either case every pair of fixed plans wins with probability at
most `(1 + p)/2`, for `1/2 ≤ p ≤ 1`. -/
theorem forecast_bound (k : Case) {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (f : Bool → Bool → Bool)
    (g : Bool → Bool) : winProb k p f g ≤ (1 + p) / 2 := by
  rw [winProb_eq_rows]
  have h6 : (rowWins k f g false : ℝ) + rowWins k f g true ≤ 6 := by
    exact_mod_cast eight_cells_six_wins k f g
  have h4 : (rowWins k f g false : ℝ) ≤ 4 := by exact_mod_cast rowWins_le_four k f g false
  nlinarith

/-! ### The value and the plans that reach it -/

/-- **Theorem 3, the plan of case 1**: Bob answers `b = y`, and Alice copies the forecast when
`x = 0` and answers `0` when `x = 1`; they win with probability `(1 + p)/2`. -/
theorem winProb_plan_answer (p : ℝ) :
    winProb .answer p (fun x z => if x then false else z) id = (1 + p) / 2 := by
  simp [winProb, channel, winPay, wins, Case.target]; ring

/-- **Theorem 3, the plan of case 2**: Bob answers `0`, and Alice answers `0` when `x = 0` and
copies the forecast when `x = 1`; they win with probability `(1 + p)/2`. -/
theorem winProb_plan_bit (p : ℝ) :
    winProb .bit p (fun x z => if x then z else false) (fun _ => false) = (1 + p) / 2 := by
  simp [winProb, channel, winPay, wins, Case.target]; ring

/-- **Theorem 3, the value**: in either case the best winning probability over fixed plans is
`(1 + p)/2`. -/
theorem V_eq (k : Case) {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) : V k p = (1 + p) / 2 := by
  cases k
  · exact V_eq_of (forecast_bound _ hp hp1) _ _ (winProb_plan_answer p)
  · exact V_eq_of (forecast_bound _ hp hp1) _ _ (winProb_plan_bit p)

/-- **Corollary 4, the threshold**: `(1 + p)/2 ≥ (2 + √2)/4` exactly when `p ≥ 1/√2`, in either
case. -/
theorem V_ge_tsirelson_iff (k : Case) {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    (2 + Real.sqrt 2) / 4 ≤ V k p ↔ 1 / Real.sqrt 2 ≤ p := by
  rw [V_eq _ hp hp1]
  have hs : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hs]; constructor <;> intro h <;> linarith

end QubitsOrAIPredictor
