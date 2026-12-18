/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import QubitsOrAIPredictor.Defs

/-!
# What a predictor adds: finite games, classical plans

The classical half of Theorem 7 of the paper. For a finite common-payoff game `G` and a kernel `K`
with common mass `δ = δ(K)` (Doeblin, Ann. Sci. École Norm. Sup. 57 (1940)):
`V_C(G) ≤ V_P^j(G, K) ≤ δ V_C(G) + (1 − δ) V_P^j(G, id)`, for a forecast of Bob's input and of his
answer. Also: Alice's best reply to a plan of Bob, garbling (Blackwell, Ann. Math. Statist. 24
(1953)), and the fact that with a perfect forecast of Bob's input no no-signaling correlation
pays more than the best plan.
-/

@[expose] public section

namespace QubitsOrAIPredictor

open Finset

/-! ### Kernels and their common mass -/

/-- The common mass of a kernel is nonnegative. -/
theorem delta_nonneg {T Z : Type*} [Fintype T] [Fintype Z] [Nonempty T] {K : T → Z → ℝ}
    (hK : IsChannel K) : 0 ≤ delta K :=
  sum_nonneg fun z _ => le_inf' _ _ fun t _ => hK.1 t z

/-- The common mass of a kernel is at most one. -/
theorem delta_le_one {T Z : Type*} [Fintype T] [Fintype Z] [Nonempty T] {K : T → Z → ℝ}
    (hK : IsChannel K) : delta K ≤ 1 := by
  obtain ⟨t⟩ := ‹Nonempty T›
  calc delta K ≤ ∑ z, K t z := sum_le_sum fun z _ => inf'_le _ (mem_univ t)
    _ = 1 := hK.2 t

/-- The infimum over the two bits is the minimum of the two values. -/
theorem inf'_bool (h : Bool → ℝ) :
    (univ : Finset Bool).inf' univ_nonempty h = min (h false) (h true) := by
  apply le_antisymm
  · exact le_min (inf'_le h (mem_univ _)) (inf'_le h (mem_univ _))
  · exact le_inf' _ _ fun b _ => by cases b <;> simp

/-- For a kernel of a binary target, `δ(K) = ∑_z min{K(z | 0), K(z | 1)}`. -/
theorem delta_bool {Z : Type*} [Fintype Z] (K : Bool → Z → ℝ) :
    delta K = ∑ z, min (K false z) (K true z) := by
  unfold delta; simp_rw [inf'_bool]

/-- The perfect predictor is a kernel. -/
theorem idCh_isChannel (T : Type*) [Fintype T] [DecidableEq T] : IsChannel (idCh T) :=
  ⟨fun t z => by unfold idCh; split_ifs <;> norm_num,
   fun t => by simp [idCh]⟩

/-! ### Payoffs of plans -/

section Payoffs

variable {X Y A B Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- The payoff of fixed plans with a forecast of the target `τ y b`; `UI` (target `y`) and `UA`
(target `b`) are its two cases. -/
def planPay {T : Type*} (G : Game X Y A B) (τ : Y → B → T) (K : T → Z → ℝ) (f : X → Z → A)
    (g : Y → B) : ℝ :=
  ∑ x, ∑ y, ∑ z, G.μ x y * K (τ y (g y)) z * G.u x y (f x z) (g y)

/-- The input-predictor payoff with the sums over `y` and `z` exchanged. -/
theorem UI_eq_sum_xz (G : Game X Y A B) (K : Y → Z → ℝ) (f : X → Z → A) (g : Y → B) :
    UI G K f g = ∑ x, ∑ z, ∑ y, G.μ x y * K y z * G.u x y (f x z) (g y) := by
  unfold UI; exact sum_congr rfl fun x _ => sum_comm

/-- A payoff is at most `1`. -/
theorem UC_le_one (G : Game X Y A B) (f : X → A) (g : Y → B) : UC G f g ≤ 1 := by
  calc UC G f g ≤ ∑ x, ∑ y, G.μ x y := sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_of_le_one_right (G.μ_nonneg x y) (G.u_le_one _ _ _ _)
    _ = 1 := G.μ_sum

/-- With the perfect predictor of Bob's input, Alice's plan is evaluated at `z = y`. -/
theorem UI_idCh [DecidableEq Y] (G : Game X Y A B) (f : X → Y → A) (g : Y → B) :
    UI G (idCh Y) f g = ∑ x, ∑ y, G.μ x y * G.u x y (f x y) (g y) := by
  unfold UI idCh
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

/-- With the perfect predictor of Bob's answer, Alice's plan is evaluated at `z = g y`. -/
theorem UA_idCh [Fintype B] [DecidableEq B] (G : Game X Y A B) (f : X → B → A) (g : Y → B) :
    UA G (idCh B) f g = ∑ x, ∑ y, G.μ x y * G.u x y (f x (g y)) (g y) := by
  unfold UA idCh
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

/-- For a nonnegative kernel `L` with row mass `c` on a target `τ y`, Alice's payoff with any plan
`f` is at most `c` times her payoff with a perfect forecast of `τ y` and a suitable plan `f'`. -/
theorem sum_le_perf [Finite A] [Nonempty A] {T : Type*} [Finite T] (G : Game X Y A B)
    (L : T → Z → ℝ) (hL0 : ∀ t z, 0 ≤ L t z) (c : ℝ) (hL1 : ∀ t, ∑ z, L t z = c)
    (τ : Y → T) (f : X → Z → A) (g : Y → B) :
    ∃ f' : X → T → A, ∑ x, ∑ y, ∑ z, G.μ x y * L (τ y) z * G.u x y (f x z) (g y) ≤
      c * ∑ x, ∑ y, G.μ x y * G.u x y (f' x (τ y)) (g y) := by
  classical
  cases nonempty_fintype A
  cases nonempty_fintype T
  -- Alice's conditional payoff at `(x, t)` for the answer `a`
  let F : X → T → A → ℝ := fun x t a =>
    ∑ y, if τ y = t then G.μ x y * G.u x y a (g y) else 0
  have hbest : ∀ x t, ∃ a, ∀ a', F x t a' ≤ F x t a := fun x t => by
    obtain ⟨a, -, ha⟩ := exists_max_image univ (F x t) univ_nonempty
    exact ⟨a, fun a' => ha a' (mem_univ a')⟩
  choose f' hf' using hbest
  refine ⟨f', ?_⟩
  -- regroup a sum over `y` by the value `τ y`
  have regroup : ∀ (h : Y → T → ℝ), ∑ y, h y (τ y) = ∑ t, ∑ y, if τ y = t then h y t else 0 := by
    intro h
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [sum_ite_eq]; simp
  calc ∑ x, ∑ y, ∑ z, G.μ x y * L (τ y) z * G.u x y (f x z) (g y)
      = ∑ x, ∑ z, ∑ t, L t z * F x t (f x z) := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [regroup fun y t => G.μ x y * L t z * G.u x y (f x z) (g y)]
        refine sum_congr rfl fun t _ => ?_
        simp only [F, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ x, ∑ z, ∑ t, L t z * F x t (f' x t) := by
        gcongr with x _ z _ t _
        · exact hL0 t z
        · exact hf' x t _
    _ = ∑ x, ∑ t, c * F x t (f' x t) := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [← sum_mul, hL1]
    _ = c * ∑ x, ∑ y, G.μ x y * G.u x y (f' x (τ y)) (g y) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum, regroup fun y t => G.μ x y * G.u x y (f' x t) (g y)]

end Payoffs

/-! ### Alice's best reply to a plan of Bob -/

section BestReply

variable {X Y A B Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]

/-- Alice's best reply to Bob's plan `g` with a forecast of his input:
`∑_{x,z} max_a ∑_y μ(x, y) K(z | y) u(x, y, a, g y)`. -/
noncomputable def bestReplyI (G : Game X Y A B) (K : Y → Z → ℝ) (g : Y → B) : ℝ :=
  ∑ x, ∑ z, univ.sup' univ_nonempty fun a : A => ∑ y, G.μ x y * K y z * G.u x y a (g y)

/-- Alice's best reply to Bob's plan `g` with a forecast of his answer. -/
noncomputable def bestReplyA (G : Game X Y A B) (K : B → Z → ℝ) (g : Y → B) : ℝ :=
  bestReplyI G (fun y => K (g y)) g

/-- No plan of Alice pays more than her best reply (input predictor). -/
theorem UI_le_bestReplyI (G : Game X Y A B) (K : Y → Z → ℝ) (f : X → Z → A) (g : Y → B) :
    UI G K f g ≤ bestReplyI G K g := by
  rw [UI_eq_sum_xz]
  exact sum_le_sum fun x _ => sum_le_sum fun z _ =>
    le_sup' (fun a : A => ∑ y, G.μ x y * K y z * G.u x y a (g y)) (mem_univ (f x z))

/-- Some plan of Alice pays her best reply (input predictor). -/
theorem exists_UI_eq_bestReplyI (G : Game X Y A B) (K : Y → Z → ℝ) (g : Y → B) :
    ∃ f, UI G K f g = bestReplyI G K g := by
  choose F _ hF using fun (x : X) (z : Z) =>
    exists_mem_eq_sup' (univ_nonempty (α := A))
      (fun a : A => ∑ y, G.μ x y * K y z * G.u x y a (g y))
  exact ⟨F, by rw [UI_eq_sum_xz]; exact sum_congr rfl fun x _ => sum_congr rfl fun z _ =>
    (hF x z).symm⟩

/-- No plan of Alice pays more than her best reply (action predictor). -/
theorem UA_le_bestReplyA (G : Game X Y A B) (K : B → Z → ℝ) (f : X → Z → A) (g : Y → B) :
    UA G K f g ≤ bestReplyA G K g := UI_le_bestReplyI _ _ f g

/-- Some plan of Alice pays her best reply (action predictor). -/
theorem exists_UA_eq_bestReplyA (G : Game X Y A B) (K : B → Z → ℝ) (g : Y → B) :
    ∃ f, UA G K f g = bestReplyA G K g := exists_UI_eq_bestReplyI _ _ g

/-- Garbling against a fixed plan of Bob: with the garbled kernel `∑_z K(z | y) Q(w | z)` Alice does
no better than her best reply with `K`, since she can garble the forecast herself. -/
theorem UI_garble_le_bestReplyI (G : Game X Y A B) {W : Type*} [Fintype W]
    (K : Y → Z → ℝ) (Q : Z → W → ℝ) (hQ : IsChannel Q) (f : X → W → A) (g : Y → B) :
    UI G (fun y w => ∑ z, K y z * Q z w) f g ≤ bestReplyI G K g := by
  -- the score of answer `a` at `(x, z)` under the original channel
  set c : X → Z → A → ℝ := fun x z a => ∑ y, G.μ x y * K y z * G.u x y a (g y)
  have e : UI G (fun y w => ∑ z, K y z * Q z w) f g = ∑ x, ∑ z, ∑ w, Q z w * c x z (f x w) := by
    rw [UI_eq_sum_xz]
    refine sum_congr rfl fun x _ => ?_
    simp only [c, mul_sum, sum_mul]
    calc ∑ w, ∑ y, ∑ z, G.μ x y * (K y z * Q z w) * G.u x y (f x w) (g y)
        = ∑ w, ∑ z, ∑ y, G.μ x y * (K y z * Q z w) * G.u x y (f x w) (g y) :=
          sum_congr rfl fun w _ => sum_comm
      _ = ∑ z, ∑ w, ∑ y, G.μ x y * (K y z * Q z w) * G.u x y (f x w) (g y) := sum_comm
      _ = _ := sum_congr rfl fun z _ => sum_congr rfl fun w _ => sum_congr rfl fun y _ => by ring
  rw [e]
  unfold bestReplyI
  refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
  calc ∑ w, Q z w * c x z (f x w) ≤ ∑ w, Q z w * univ.sup' univ_nonempty (c x z) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (le_sup' _ (mem_univ _)) (hQ.1 z w)
    _ = univ.sup' univ_nonempty (c x z) := by rw [← sum_mul, hQ.2 z, one_mul]

/-- Alice's best reply to `g` when she sees Bob's input: `∑_{x,y} μ(x, y) max_a u(x, y, a, g y)`. -/
noncomputable def fullInfoReply (G : Game X Y A B) (g : Y → B) : ℝ :=
  ∑ x, ∑ y, G.μ x y * univ.sup' univ_nonempty fun a : A => G.u x y a (g y)

/-- With the perfect predictor of Bob's input, Alice's best reply is the one of full information. -/
theorem bestReplyI_idCh [DecidableEq Y] (G : Game X Y A B) (g : Y → B) :
    bestReplyI G (idCh Y) g = fullInfoReply G g := by
  unfold bestReplyI fullInfoReply idCh
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  rw [Finset.mul₀_sup' (G.μ_nonneg x z)]
  congr 1; funext a
  rw [sum_eq_single z (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp

end BestReply

/-! ### The classical values -/

section Values

variable {X Y A B Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]
  [DecidableEq X] [DecidableEq Y] [Fintype B] [Nonempty B]

/-- A classical payoff is at most the classical value. -/
theorem UC_le_VC (G : Game X Y A B) (f : X → A) (g : Y → B) : UC G f g ≤ VC G :=
  le_sup' (fun fg : (X → A) × (Y → B) => UC G fg.1 fg.2) (mem_univ (f, g))

/-- A bound on every classical payoff bounds the classical value. -/
theorem VC_le {G : Game X Y A B} {c : ℝ} (h : ∀ f g, UC G f g ≤ c) : VC G ≤ c :=
  sup'_le _ _ fun fg _ => h fg.1 fg.2

/-- A bound on every classical payoff that one pair of plans reaches is the classical value. -/
theorem VC_eq_of {G : Game X Y A B} {c : ℝ} (h : ∀ f g, UC G f g ≤ c) (f : X → A) (g : Y → B)
    (he : UC G f g = c) : VC G = c :=
  le_antisymm (VC_le h) (he ▸ UC_le_VC G f g)

/-- The classical value is at most `1`. -/
theorem VC_le_one (G : Game X Y A B) : VC G ≤ 1 := VC_le fun f g => UC_le_one G f g

/-- The common part of a kernel pays at most the classical value:
`∑_z ν(z) U_C(f(·, z), g) ≤ (∑_z ν(z)) V_C`. -/
theorem common_part_le (G : Game X Y A B) (ν : Z → ℝ) (hν0 : ∀ z, 0 ≤ ν z) (f : X → Z → A)
    (g : Y → B) :
    ∑ x, ∑ y, ∑ z, G.μ x y * ν z * G.u x y (f x z) (g y) ≤ (∑ z, ν z) * VC G := by
  calc ∑ x, ∑ y, ∑ z, G.μ x y * ν z * G.u x y (f x z) (g y)
      = ∑ x, ∑ z, ∑ y, G.μ x y * ν z * G.u x y (f x z) (g y) :=
        sum_congr rfl fun x _ => sum_comm
    _ = ∑ z, ∑ x, ∑ y, G.μ x y * ν z * G.u x y (f x z) (g y) := sum_comm
    _ = ∑ z, ν z * UC G (fun x => f x z) g := by
        refine sum_congr rfl fun z _ => ?_
        unfold UC
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ ≤ ∑ z, ν z * VC G := by
        gcongr with z
        · exact hν0 z
        · exact UC_le_VC G _ g
    _ = (∑ z, ν z) * VC G := by rw [sum_mul]

/-- For any `ν ≤ K(· | y)` for all `y`: `U^I ≤ (∑ν) V_C + (1 − ∑ν)`, payoffs being at most `1`. -/
theorem UI_le_minor (G : Game X Y A B) {K : Y → Z → ℝ} (hK : IsChannel K) (ν : Z → ℝ)
    (hν0 : ∀ z, 0 ≤ ν z) (hνK : ∀ y z, ν z ≤ K y z) (f : X → Z → A) (g : Y → B) :
    UI G K f g ≤ (∑ z, ν z) * VC G + (1 - ∑ z, ν z) := by
  have key : ∀ x y z, G.μ x y * K y z * G.u x y (f x z) (g y) ≤
      ν z * (G.μ x y * G.u x y (f x z) (g y)) + G.μ x y * (K y z - ν z) := by
    intro x y z
    have h1 := G.u_le_one x y (f x z) (g y)
    have h2 : 0 ≤ G.μ x y * (K y z - ν z) := mul_nonneg (G.μ_nonneg x y) (by linarith [hνK y z])
    nlinarith
  calc UI G K f g ≤ ∑ x, ∑ y, ∑ z, (ν z * (G.μ x y * G.u x y (f x z) (g y)) +
        G.μ x y * (K y z - ν z)) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => key x y z
    _ = ∑ z, ν z * UC G (fun x => f x z) g + (1 - ∑ z, ν z) := by
        have hA : ∑ x, ∑ y, ∑ z, ν z * (G.μ x y * G.u x y (f x z) (g y)) =
            ∑ z, ν z * UC G (fun x => f x z) g := by
          calc _ = ∑ x, ∑ z, ∑ y, ν z * (G.μ x y * G.u x y (f x z) (g y)) :=
                sum_congr rfl fun x _ => sum_comm
            _ = ∑ z, ∑ x, ∑ y, ν z * (G.μ x y * G.u x y (f x z) (g y)) := sum_comm
            _ = _ := by unfold UC; simp only [mul_sum]
        have hB : ∑ x, ∑ y, ∑ z, G.μ x y * (K y z - ν z) = 1 - ∑ z, ν z := by
          simp_rw [← mul_sum, sum_sub_distrib, hK.2, ← sum_mul]
          rw [G.μ_sum, one_mul]
        simp only [sum_add_distrib]
        rw [hA, hB]
    _ ≤ ∑ z, ν z * VC G + (1 - ∑ z, ν z) := by
        gcongr with z
        · exact hν0 z
        · exact UC_le_VC G _ g
    _ = (∑ z, ν z) * VC G + (1 - ∑ z, ν z) := by rw [sum_mul]

/-- The split of a payoff along the common mass of the kernel, for a target `τ y`: the common part
pays at most `δ V_C`, and the rest at most `1 − δ` times a payoff with a perfect forecast. -/
theorem split_le {T : Type*} [Fintype T] [Nonempty T] (G : Game X Y A B)
    {K : T → Z → ℝ} (hK : IsChannel K) (τ : Y → T) (f : X → Z → A) (g : Y → B) :
    ∃ f' : X → T → A, ∑ x, ∑ y, ∑ z, G.μ x y * K (τ y) z * G.u x y (f x z) (g y) ≤
      delta K * VC G + (1 - delta K) * ∑ x, ∑ y, G.μ x y * G.u x y (f' x (τ y)) (g y) := by
  set ν : Z → ℝ := fun z => univ.inf' univ_nonempty fun t => K t z
  have hν0 : ∀ z, 0 ≤ ν z := fun z => le_inf' _ _ fun t _ => hK.1 t z
  have hνK : ∀ t z, ν z ≤ K t z := fun t z => inf'_le _ (mem_univ t)
  have hδ : delta K = ∑ z, ν z := rfl
  obtain ⟨f', hf'⟩ := sum_le_perf G (fun t z => K t z - ν z) (fun t z => by linarith [hνK t z])
    (1 - delta K) (fun t => by rw [sum_sub_distrib, hK.2 t, hδ]) τ f g
  refine ⟨f', ?_⟩
  have hsplit : ∑ x, ∑ y, ∑ z, G.μ x y * K (τ y) z * G.u x y (f x z) (g y) =
      ∑ x, ∑ y, ∑ z, G.μ x y * ν z * G.u x y (f x z) (g y) +
      ∑ x, ∑ y, ∑ z, G.μ x y * (K (τ y) z - ν z) * G.u x y (f x z) (g y) := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  rw [hsplit, hδ]
  have := common_part_le G ν hν0 f g
  rw [← hδ] at this ⊢
  linarith

variable [DecidableEq Z]

/-- An input-predictor payoff is at most the value `V_P^I`. -/
theorem UI_le_VI (G : Game X Y A B) (K : Y → Z → ℝ) (f : X → Z → A) (g : Y → B) :
    UI G K f g ≤ VI G K :=
  le_sup' (fun fg : (X → Z → A) × (Y → B) => UI G K fg.1 fg.2) (mem_univ (f, g))

/-- An action-predictor payoff is at most the value `V_P^A`. -/
theorem UA_le_VA (G : Game X Y A B) (K : B → Z → ℝ) (f : X → Z → A) (g : Y → B) :
    UA G K f g ≤ VA G K :=
  le_sup' (fun fg : (X → Z → A) × (Y → B) => UA G K fg.1 fg.2) (mem_univ (f, g))

/-- A bound on every input-predictor payoff bounds `V_P^I`. -/
theorem VI_le {G : Game X Y A B} {K : Y → Z → ℝ} {c : ℝ} (h : ∀ f g, UI G K f g ≤ c) :
    VI G K ≤ c :=
  sup'_le _ _ fun fg _ => h fg.1 fg.2

/-- A bound on every action-predictor payoff bounds `V_P^A`. -/
theorem VA_le {G : Game X Y A B} {K : B → Z → ℝ} {c : ℝ} (h : ∀ f g, UA G K f g ≤ c) :
    VA G K ≤ c :=
  sup'_le _ _ fun fg _ => h fg.1 fg.2

/-- `V_P^I` is the maximum over Bob's plans of Alice's best reply. -/
theorem VI_eq_sup'_bestReplyI (G : Game X Y A B) (K : Y → Z → ℝ) :
    VI G K = univ.sup' univ_nonempty (bestReplyI G K) := by
  apply le_antisymm
  · exact VI_le fun f g => (UI_le_bestReplyI G K f g).trans (le_sup' (bestReplyI G K) (mem_univ g))
  · refine sup'_le _ _ fun g _ => ?_
    obtain ⟨f, hf⟩ := exists_UI_eq_bestReplyI G K g
    exact hf ▸ UI_le_VI G K f g

/-- `V_P^A` is the maximum over Bob's plans of Alice's best reply. -/
theorem VA_eq_sup'_bestReplyA (G : Game X Y A B) (K : B → Z → ℝ) :
    VA G K = univ.sup' univ_nonempty (bestReplyA G K) := by
  apply le_antisymm
  · exact VA_le fun f g => (UA_le_bestReplyA G K f g).trans (le_sup' (bestReplyA G K) (mem_univ g))
  · refine sup'_le _ _ fun g _ => ?_
    obtain ⟨f, hf⟩ := exists_UA_eq_bestReplyA G K g
    exact hf ▸ UA_le_VA G K f g

/-- `V_P^I(G, K) ≤ δ V_C(G) + (1 − δ)`: the common-mass bound with the perfect forecast worth at
most `1`. -/
theorem VI_le_mass_one [Nonempty Y] (G : Game X Y A B) {K : Y → Z → ℝ} (hK : IsChannel K) :
    VI G K ≤ delta K * VC G + (1 - delta K) :=
  VI_le fun f g => UI_le_minor G hK _ (fun z => le_inf' _ _ fun t _ => hK.1 t z)
    (fun y _ => inf'_le _ (mem_univ y)) f g

/-- `V_P^I(G, K) ≤ 1`. -/
theorem VI_le_one [Nonempty Y] (G : Game X Y A B) {K : Y → Z → ℝ} (hK : IsChannel K) :
    VI G K ≤ 1 := by
  have := VI_le_mass_one G hK
  have := VC_le_one G
  have := delta_nonneg hK
  nlinarith

/-! ### Ignoring the forecast -/

/-- **Theorem 7, ignoring the forecast**: `V_C(G) ≤ V_P^I(G, K)`. -/
theorem VC_le_VI (G : Game X Y A B) {K : Y → Z → ℝ} (hK : IsChannel K) : VC G ≤ VI G K := by
  refine VC_le fun f g => ?_
  have : UI G K (fun x _ => f x) g = UC G f g := by
    unfold UI UC
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← sum_mul, ← mul_sum, hK.2 y, mul_one]
  exact this ▸ UI_le_VI G K _ g

/-- **Theorem 7, ignoring the forecast**: `V_C(G) ≤ V_P^A(G, K)`. -/
theorem VC_le_VA (G : Game X Y A B) {K : B → Z → ℝ} (hK : IsChannel K) : VC G ≤ VA G K := by
  refine VC_le fun f g => ?_
  have : UA G K (fun x _ => f x) g = UC G f g := by
    unfold UA UC
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← sum_mul, ← mul_sum, hK.2 (g y), mul_one]
  exact this ▸ UA_le_VA G K _ g

/-! ### The common-mass bound -/

/-- **Theorem 7, the common-mass bound, input predictor**:
`V_P^I(G, K) ≤ δ V_C(G) + (1 − δ) V_P^I(G, id)`. -/
theorem VI_le_mass [Nonempty Y] (G : Game X Y A B) {K : Y → Z → ℝ} (hK : IsChannel K) :
    VI G K ≤ delta K * VC G + (1 - delta K) * VI G (idCh Y) := by
  refine VI_le fun f g => ?_
  obtain ⟨f', hf'⟩ := split_le G hK id f g
  have h1 : 0 ≤ 1 - delta K := by linarith [delta_le_one hK]
  have h2 : ∑ x, ∑ y, G.μ x y * G.u x y (f' x y) (g y) ≤ VI G (idCh Y) := by
    rw [← UI_idCh]; exact UI_le_VI G _ f' g
  calc UI G K f g ≤ _ := hf'
    _ ≤ delta K * VC G + (1 - delta K) * VI G (idCh Y) := by gcongr; exact h2

/-- **Theorem 7, the common-mass bound, action predictor**:
`V_P^A(G, K) ≤ δ V_C(G) + (1 − δ) V_P^A(G, id)`. -/
theorem VA_le_mass [DecidableEq B] (G : Game X Y A B) {K : B → Z → ℝ} (hK : IsChannel K) :
    VA G K ≤ delta K * VC G + (1 - delta K) * VA G (idCh B) := by
  refine VA_le fun f g => ?_
  obtain ⟨f', hf'⟩ := split_le G hK g f g
  have h1 : 0 ≤ 1 - delta K := by linarith [delta_le_one hK]
  have h2 : ∑ x, ∑ y, G.μ x y * G.u x y (f' x (g y)) (g y) ≤ VA G (idCh B) := by
    rw [← UA_idCh]; exact UA_le_VA G _ f' g
  calc UA G K f g ≤ _ := hf'
    _ ≤ delta K * VC G + (1 - delta K) * VA G (idCh B) := by gcongr

/-! ### Garbling -/

/-- A garbling of the forecast of Bob's answer does not raise the value (Blackwell). -/
theorem VA_garble_le (G : Game X Y A B) {W : Type*} [Fintype W] [DecidableEq W]
    (K : B → Z → ℝ) (Q : Z → W → ℝ) (hQ : IsChannel Q) :
    VA G (fun b w => ∑ z, K b z * Q z w) ≤ VA G K :=
  VA_le fun f g => (UI_garble_le_bestReplyI G (fun y => K (g y)) Q hQ f g).trans
    ((VA_eq_sup'_bestReplyA G K).symm ▸ le_sup' (bestReplyA G K) (mem_univ g))

/-! ### A perfect forecast of Bob's input -/

/-- `V_P^I(G, id)` is the maximum over Bob's plans of Alice's best reply of full information. -/
theorem VI_idCh_eq_sup'_fullInfoReply (G : Game X Y A B) :
    VI G (idCh Y) = univ.sup' univ_nonempty (fullInfoReply G) := by
  rw [VI_eq_sup'_bestReplyI]; simp_rw [bestReplyI_idCh]

/-- **Theorem 7, a perfect forecast of Bob's input**: with `z = y`, every correlation `Pt` in which
Bob's law `PB` does not depend on Alice's input pays at most `V_P^I(G, id)`. So a shared state
adds nothing. -/
theorem ns_perfect_input_le [Nonempty X] (G : Game X Y A B) (Pt : X → Y → Y → A → B → ℝ)
    (hPt : ∀ x z y a b, 0 ≤ Pt x z y a b) (PB : Y → B → ℝ)
    (hPB : ∀ x z y b, ∑ a, Pt x z y a b = PB y b) (hPB1 : ∀ y, ∑ b, PB y b = 1) :
    ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * G.u x y a b * Pt x y y a b ≤ VI G (idCh Y) := by
  set m : X → Y → B → ℝ := fun x y b => univ.sup' univ_nonempty fun a : A => G.u x y a b
  set c : Y → B → ℝ := fun y b => ∑ x, G.μ x y * m x y b
  obtain ⟨g, hg⟩ : ∃ g : Y → B, ∀ y b, c y b ≤ c y (g y) := by
    choose g _ hg using fun y : Y => exists_max_image univ (c y) univ_nonempty
    exact ⟨g, fun y b => hg y b (mem_univ b)⟩
  have hPB0 : ∀ y b, 0 ≤ PB y b := fun y b => by
    obtain ⟨x⟩ := ‹Nonempty X›
    rw [← hPB x y y b]; exact sum_nonneg fun a _ => hPt x y y a b
  calc ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * G.u x y a b * Pt x y y a b
      ≤ ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * m x y b * Pt x y y a b := by
        exact sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun a _ =>
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_sup' (fun a => G.u x y a b) (mem_univ a)) (G.μ_nonneg x y)) (hPt x y y a b)
    _ = ∑ x, ∑ y, ∑ b, G.μ x y * m x y b * PB y b := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
        rw [← hPB x y y b, mul_sum]
    _ = ∑ y, ∑ b, PB y b * c y b := by
        rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
        simp only [c, mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ ≤ ∑ y, c y (g y) := by
        refine sum_le_sum fun y _ => ?_
        calc ∑ b, PB y b * c y b ≤ ∑ b, PB y b * c y (g y) :=
              sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hg y b) (hPB0 y b)
          _ = c y (g y) := by rw [← sum_mul, hPB1, one_mul]
    _ = fullInfoReply G g := by
        unfold fullInfoReply; rw [sum_comm]
    _ ≤ VI G (idCh Y) := by
        rw [VI_idCh_eq_sup'_fullInfoReply]; exact le_sup' (fullInfoReply G) (mem_univ g)

end Values

end QubitsOrAIPredictor
