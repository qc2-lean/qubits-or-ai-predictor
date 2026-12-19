/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import QubitsOrAIPredictor

/-!
# A Pair of Qubits or an AI Predictor? The results of the paper, proved

The statements of `Challenge.lean`, each under the same name and with the same type, proved from
the library `QubitsOrAIPredictor`. The library's first module holds the Challenge's definitions,
so both files speak of the same constants; `comparator.json` lists the ten theorems.
-/

@[expose] public section

namespace QubitsOrAIPredictor

open Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

/-! ## The results of the main text -/

/-- **Theorem 3 (value alone; known: Pawłowski et al., Pütz et al.).** Let the forecast be right
with probability `p`, where `1/2 ≤ p ≤ 1`. In either case, every classical plan, with any coins (a
seed of any law), wins with probability at most `(1 + p)/2`, and this is reached: in case 1 Bob
answers `b = y` and Alice copies the forecast when `x = 0` and answers `0` when `x = 1`; in case 2
Bob answers `0` and Alice answers `0` when `x = 0` and copies the forecast when `x = 1`. The average
over the seed is Lean's Bochner integral, which is `0` when the integrand is not integrable, so the
plans need not be assumed measurable. -/
theorem predictor_value_alone {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    (∀ k : Case, V k p = (1 + p) / 2) ∧
    (∀ (k : Case) {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] (f : Ω → Bool → Bool → Bool) (g : Ω → Bool → Bool),
      seedWinProb k p μ f g ≤ (1 + p) / 2) ∧
    winProb .answer p (fun x z => if x then false else z) id = (1 + p) / 2 ∧
    winProb .bit p (fun x z => if x then z else false) (fun _ => false) = (1 + p) / 2 := by
  exact ⟨fun k => V_eq k hp hp1, fun k _ _ μ _ f g => forecast_bound_coins k hp hp1 μ f g,
    winProb_plan_answer p, winProb_plan_bit p⟩

/-- **Corollary 4 (replace).** Let the forecast be right with probability `p`, where
`1/2 ≤ p ≤ 1`. In either case the AI predictor does at least as well as a Bell pair, or any shared
state, exactly when `(1 + p)/2 ≥ (2 + √2)/4`, that is `p ≥ 1/√2`. The second part is Tsirelson's
bound for every state, and the third that one Bell pair reaches it, with Alice's measurements on
her qubit (`a ⊗ I`) and Bob's on his (`I ⊗ b`). -/
theorem predictor_matches_entanglement_iff {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    (∀ k : Case, (2 + Real.sqrt 2) / 4 ≤ V k p ↔ 1 / Real.sqrt 2 ≤ p) ∧
    (∀ {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (ω : A →ₗ[ℝ] ℝ),
      IsState ω → ∀ (Aop B : Bool → A), (∀ x, IsMeas (Aop x)) → (∀ y, IsMeas (B y)) →
      (∀ x y, Commute (Aop x) (B y)) →
      ∑ x : Bool, ∑ y : Bool, (1 / 4 : ℝ) * ∑ a : Bool, ∑ b : Bool,
        (if wins x y a b then ω (outc (Aop x) a * outc (B y) b) else 0) ≤ (2 + Real.sqrt 2) / 4) ∧
    IsState bellω ∧
    ∃ (Aop B : Bool → Q2 →L[ℂ] Q2), (∀ x, IsMeas (Aop x) ∧ OnAlice (Aop x)) ∧
      (∀ y, IsMeas (B y) ∧ OnBob (B y)) ∧
      ∑ x : Bool, ∑ y : Bool, (1 / 4 : ℝ) * ∑ a : Bool, ∑ b : Bool,
        (if wins x y a b then bellω (outc (Aop x) a * outc (B y) b) else 0) =
        (2 + Real.sqrt 2) / 4 := by
  refine ⟨fun k => V_ge_tsirelson_iff k hp hp1, ?_, ⟨bellω_nonneg, bellω_one⟩, ⟨chshAlice, chshBob,
    fun x => ⟨isMeas_of_isObservable (chshAlice_isObservable x), onAlice_chshAlice x⟩,
    fun y => ⟨isMeas_of_isObservable (chshBob_isObservable y), onBob_chshBob y⟩,
    bell_chsh_value_no_forecast⟩⟩
  intro A _ _ _ ω hω Aop B hA hB hc
  exact tsirelson_anyState ω hω.1 hω.2 Aop B hA hB hc

/-- **Theorem 5 (the max law).** With an AI predictor of Bob's answer plus any shared state, any
two-outcome measurements (Alice's may depend on the forecast) and shared coins of any law, in the
commuting-operator and in the tensor-product model, the best winning probability is
`max{(2 + √2)/4, (1 + p)/2}`, and it is reached on one Bell pair with local measurements (`a ⊗ I`,
`I ⊗ b`). On a fixed Bell pair with qubit measurements the value is due to Baruah, Teli and
Kulkarni (arXiv:2606.08645). The bounds hold for every real `p ≥ 1/2`; for `1/2 ≤ p ≤ 1` they are
the paper's statement. The average over the coins is Lean's Bochner integral (`0` when the
integrand is not integrable, so nothing is assumed measurable). -/
theorem max_law {p : ℝ} (hp : 1 / 2 ≤ p) :
    (∀ {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (ω : A →ₗ[ℝ] ℝ),
      IsState ω → ∀ (Aop : Bool → Bool → A) (B : Bool → A),
      (∀ x z, IsMeas (Aop x z)) → (∀ y, IsMeas (B y)) → (∀ x z y, Commute (Aop x z) (B y)) →
      stateWinProb1 ω p Aop B ≤ max ((2 + Real.sqrt 2) / 4) ((1 + p) / 2)) ∧
    (∀ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (ρ : Matrix (ι × κ) (ι × κ) ℂ), ρ.PosSemidef → ρ.trace = 1 →
      ∀ (a : Bool → Bool → Matrix ι ι ℂ) (b : Bool → Matrix κ κ ℂ),
      (∀ x z, IsMeas (a x z)) → (∀ y, IsMeas (b y)) →
      stateWinProb1 (densityState ρ) p (fun x z => a x z ⊗ₖ (1 : Matrix κ κ ℂ))
        (fun y => (1 : Matrix ι ι ℂ) ⊗ₖ b y) ≤ max ((2 + Real.sqrt 2) / 4) ((1 + p) / 2)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] {A : Ω → Type*} [∀ l, CStarAlgebra (A l)]
      [∀ l, PartialOrder (A l)] [∀ l, StarOrderedRing (A l)] (ω : ∀ l, A l →ₗ[ℝ] ℝ),
      (∀ l, IsState (ω l)) → ∀ (Aop : ∀ l, Bool → Bool → A l) (B : ∀ l, Bool → A l),
      (∀ l x z, IsMeas (Aop l x z)) → (∀ l y, IsMeas (B l y)) →
      (∀ l x z y, Commute (Aop l x z) (B l y)) →
      ∫ l, stateWinProb1 (ω l) p (Aop l) (B l) ∂μ ≤ max ((2 + Real.sqrt 2) / 4) ((1 + p) / 2)) ∧
    ∃ (Aop : Bool → Bool → Q2 →L[ℂ] Q2) (B : Bool → Q2 →L[ℂ] Q2),
      (∀ x z, IsMeas (Aop x z) ∧ OnAlice (Aop x z)) ∧ (∀ y, IsMeas (B y) ∧ OnBob (B y)) ∧
      stateWinProb1 bellω p Aop B = max ((2 + Real.sqrt 2) / 4) ((1 + p) / 2) := by
  refine ⟨?_, ?_, ?_, bell_case1_attains p⟩
  · intro A _ _ _ ω hω Aop B hA hB hc
    exact maxLaw_bound hp ω hω.1 hω.2 Aop B hA hB hc
  · intro ι κ _ _ _ _ ρ hρ hρ1 a b ha hb
    exact maxLaw_bound_tensor hp ρ hρ hρ1 a b ha hb
  · intro Ω _ μ _ A _ _ _ ω hω Aop B hA hB hc
    exact maxLaw_bound_coins hp μ ω (fun l => (hω l).1) (fun l => (hω l).2)
      Aop B hA hB hc

/-- **Theorem 6 (complements; given the forecast, the value is that of Lawson, Linden and
Popescu).** With an AI predictor of Bob's private bit plus any shared state (same generality as
Theorem 5), the best winning probability is `(1 + √(p² + (1 − p)²))/2`, reached by one Bell
pair with local measurements; it exceeds both `(2 + √2)/4` and `(1 + p)/2` at every
`1/2 < p < 1`. The bounds and the Bell-pair value hold for every real `p`; for `0 ≤ p ≤ 1` they
are the paper's statement. -/
theorem predictor_complements_entanglement {p : ℝ} :
    (∀ {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (ω : A →ₗ[ℝ] ℝ),
      IsState ω → ∀ (Aop : Bool → Bool → A) (B : Bool → A),
      (∀ x z, IsMeas (Aop x z)) → (∀ y, IsMeas (B y)) → (∀ x z y, Commute (Aop x z) (B y)) →
      stateWinProb2 ω p Aop B ≤ (1 + Real.sqrt (p ^ 2 + (1 - p) ^ 2)) / 2) ∧
    (∀ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (ρ : Matrix (ι × κ) (ι × κ) ℂ), ρ.PosSemidef → ρ.trace = 1 →
      ∀ (a : Bool → Bool → Matrix ι ι ℂ) (b : Bool → Matrix κ κ ℂ),
      (∀ x z, IsMeas (a x z)) → (∀ y, IsMeas (b y)) →
      stateWinProb2 (densityState ρ) p (fun x z => a x z ⊗ₖ (1 : Matrix κ κ ℂ))
        (fun y => (1 : Matrix ι ι ℂ) ⊗ₖ b y) ≤ (1 + Real.sqrt (p ^ 2 + (1 - p) ^ 2)) / 2) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] {A : Ω → Type*} [∀ l, CStarAlgebra (A l)]
      [∀ l, PartialOrder (A l)] [∀ l, StarOrderedRing (A l)] (ω : ∀ l, A l →ₗ[ℝ] ℝ),
      (∀ l, IsState (ω l)) → ∀ (Aop : ∀ l, Bool → Bool → A l) (B : ∀ l, Bool → A l),
      (∀ l x z, IsMeas (Aop l x z)) → (∀ l y, IsMeas (B l y)) →
      (∀ l x z y, Commute (Aop l x z) (B l y)) →
      ∫ l, stateWinProb2 (ω l) p (Aop l) (B l) ∂μ ≤ (1 + Real.sqrt (p ^ 2 + (1 - p) ^ 2)) / 2) ∧
    (∃ (Aop : Bool → Bool → Q2 →L[ℂ] Q2) (B : Bool → Q2 →L[ℂ] Q2),
      (∀ x z, IsMeas (Aop x z) ∧ OnAlice (Aop x z)) ∧ (∀ y, IsMeas (B y) ∧ OnBob (B y)) ∧
      stateWinProb2 bellω p Aop B = (1 + Real.sqrt (p ^ 2 + (1 - p) ^ 2)) / 2) ∧
    (1 / 2 < p → p < 1 →
      (1 + p) / 2 < (1 + Real.sqrt (p ^ 2 + (1 - p) ^ 2)) / 2 ∧
        (2 + Real.sqrt 2) / 4 < (1 + Real.sqrt (p ^ 2 + (1 - p) ^ 2)) / 2) := by
  refine ⟨?_, ?_, ?_, ⟨case2Alice p, case2Bob,
    fun x z => ⟨isMeas_of_isObservable (case2Alice_isObservable p x z), onAlice_case2Alice p x z⟩,
    fun y => ⟨isMeas_of_isObservable (case2Bob_isObservable y), onBob_case2Bob y⟩,
    bell_case2_value p⟩, fun h1 h2 => complement_value_gt h1 h2⟩
  · intro A _ _ _ ω hω Aop B hA hB hc
    exact complement_bound p ω hω.1 hω.2 Aop B hA hB hc
  · intro ι κ _ _ _ _ ρ hρ hρ1 a b ha hb
    exact complement_bound_tensor p ρ hρ hρ1 a b ha hb
  · intro Ω _ μ _ A _ _ _ ω hω Aop B hA hB hc
    exact complement_bound_coins p μ ω (fun l => (hω l).1) (fun l => (hω l).2)
      Aop B hA hB hc

/-- **Theorem 7 (what a predictor adds), classical part.** For every finite common-payoff game `G`
and every input or action kernel `K`, with `δ = δ(K)`:
`V_C(G) ≤ V_P^j(G, K) ≤ δ V_C(G) + (1 − δ) V_P^j(G, id)`. -/
theorem predictor_gain_classical {X Y A B Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype A] [Fintype B] [Nonempty A]
    [Nonempty B] [Nonempty Y] [DecidableEq B] (G : Game X Y A B) :
    (∀ {K : Y → Z → ℝ}, IsChannel K →
      VC G ≤ VI G K ∧ VI G K ≤ delta K * VC G + (1 - delta K) * VI G (idCh Y)) ∧
    (∀ {K : B → Z → ℝ}, IsChannel K →
      VC G ≤ VA G K ∧ VA G K ≤ delta K * VC G + (1 - delta K) * VA G (idCh B)) := by
  exact ⟨fun hK => ⟨VC_le_VI G hK, VI_le_mass G hK⟩, fun hK => ⟨VC_le_VA G hK, VA_le_mass G hK⟩⟩

/-- **Theorem 7 (what a predictor adds), quantum part.** For every finite common-payoff game `G`
and every kernel `K` of a target `τ y b`, any function of Bob's input and answer (the paper's
cases are `τ y b = y` and `τ y b = b`), with `δ = δ(K)`: on each fixed state,
`V_Q(G, ρ) ≤ V_PQ^j(G, K, ρ) ≤ δ V_Q(G, ρ) + (1 − δ) V_PQ^j(G, id, ρ)`, in the commuting-operator
model (any state on any unital C⋆-algebra) and in the tensor-product model (any density matrix,
local POVMs); and over all finite-dimensional states,
`V_Q(G) ≤ V_PQ^j(G, K) ≤ δ V_Q(G) + (1 − δ) V_PQ^j(G, id)`. -/
theorem predictor_gain_quantum {X Y A B Z T : Type*} [Fintype X] [Fintype Y] [Fintype A]
    [Fintype B] [Fintype Z] [Fintype T] [Nonempty T] [DecidableEq T] [Nonempty A] [Nonempty B]
    (G : Game X Y A B) (τ : Y → B → T) {K : T → Z → ℝ} (hK : IsChannel K) :
    (∀ {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] (ω : 𝔄 →ₗ[ℝ] ℝ),
      IsState ω →
      VQon Set.univ Set.univ ω G ≤ VPQon Set.univ Set.univ ω G τ K ∧
      VPQon Set.univ Set.univ ω G τ K ≤ delta K * VQon Set.univ Set.univ ω G +
        (1 - delta K) * VPQon Set.univ Set.univ ω G τ (idCh T)) ∧
    (∀ s : DensityOn,
      VQon (locA s.n s.m) (locB s.n s.m) (densityState s.ρ) G ≤
        VPQon (locA s.n s.m) (locB s.n s.m) (densityState s.ρ) G τ K ∧
      VPQon (locA s.n s.m) (locB s.n s.m) (densityState s.ρ) G τ K ≤
        delta K * VQon (locA s.n s.m) (locB s.n s.m) (densityState s.ρ) G +
        (1 - delta K) * VPQon (locA s.n s.m) (locB s.n s.m) (densityState s.ρ) G τ (idCh T)) ∧
    tpVQG G ≤ tpVPQG G τ K ∧
    tpVPQG G τ K ≤ delta K * tpVQG G + (1 - delta K) * tpVPQG G τ (idCh T) := by
  refine ⟨?_, fun s =>
    ⟨VQon_le_VPQon (linearClosed_locA _ _) (linearClosed_locB _ _) s.isState G τ hK,
    VPQon_le_mass (linearClosed_locA _ _) (linearClosed_locB _ _) s.isState G τ hK⟩,
    tpVQG_le G τ hK, tpVPQG_le_mass G τ hK⟩
  intro 𝔄 _ _ _ ω hω
  exact ⟨VQon_le_VPQon linearClosed_univ linearClosed_univ hω G τ hK,
    VPQon_le_mass linearClosed_univ linearClosed_univ hω G τ hK⟩

/-- **Theorem 7 (what a predictor adds), the last two claims.** Over all finite-dimensional states,
`V_PQ^j(G, K) ≥ V_P^j(G, K)` for an input and for an action predictor (with the quantum part,
`V_PQ^j(G, K) ≥ max{V_P^j(G, K), V_Q(G)}`); and `V_PQ^I(G, id, ρ) = V_P^I(G, id)` on each fixed
state, in both models, and over all states. -/
theorem predictor_gain_quantum_lower {X Y A B Z : Type*} [Fintype X] [Fintype Y] [Fintype A]
    [Fintype B] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Nonempty X]
    [Nonempty A] [Nonempty B] (G : Game X Y A B) :
    (∀ {K : Y → Z → ℝ}, IsChannel K → VI G K ≤ tpVPQG G (fun y _ => y) K) ∧
    (∀ {K : B → Z → ℝ}, IsChannel K → VA G K ≤ tpVPQG G (fun _ b => b) K) ∧
    (∀ {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] (ω : 𝔄 →ₗ[ℝ] ℝ),
      IsState ω → VPQon Set.univ Set.univ ω G (fun y _ => y) (idCh Y) = VI G (idCh Y)) ∧
    (∀ s : DensityOn, VPQon (locA s.n s.m) (locB s.n s.m) (densityState s.ρ) G (fun y _ => y)
      (idCh Y) = VI G (idCh Y)) ∧
    tpVPQG G (fun y _ => y) (idCh Y) = VI G (idCh Y) := by
  refine ⟨fun hK => VI_le_tpVPQG G hK, fun hK => VA_le_tpVPQG G hK, ?_,
    fun s => VPQon_perfect_input (linearClosed_locA _ _) (linearClosed_locB _ _) s.isState G,
    tpVPQG_perfect_input G⟩
  intro 𝔄 _ _ _ ω hω
  exact VPQon_perfect_input linearClosed_univ linearClosed_univ hω G

/-- **Proposition 8 (perfect action prediction fails).** In `G_h`, `V_C = 3/4`; for every action
kernel `K`, the perfect one included, `V_P^A(G_h, K) = 3/4`; with any shared state, with or without
any forecast of Bob's answer, the team wins with probability at most `(2 + √2)/4` (with no
forecast: a one-letter kernel, `Z = Unit`), in the commuting-operator model and in the
tensor-product model with density matrices, and one Bell pair with local measurements reaches it,
Alice ignoring the forecast; a perfect forecast of Bob's input wins surely. -/
theorem perfect_action_prediction_fails {Z : Type*} [Fintype Z] [DecidableEq Z]
    {K : Bool → Z → ℝ} (hK : IsChannel K) :
    VC ghGame = 3 / 4 ∧ VA ghGame K = 3 / 4 ∧ VA ghGame (idCh Bool) = 3 / 4 ∧
    (∀ {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (ω : A →ₗ[ℝ] ℝ),
      IsState ω → ∀ (Aop : Bool → Z → A) (B : Bool → Bool → A),
      (∀ x z, IsMeas (Aop x z)) → (∀ y h, IsMeas (B y h)) →
      (∀ x z y h, Commute (Aop x z) (B y h)) → ghWinProb ω K Aop B ≤ (2 + Real.sqrt 2) / 4) ∧
    (∀ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (ρ : Matrix (ι × κ) (ι × κ) ℂ), ρ.PosSemidef → ρ.trace = 1 →
      ∀ (a : Bool → Z → Matrix ι ι ℂ) (b : Bool → Bool → Matrix κ κ ℂ),
      (∀ x z, IsMeas (a x z)) → (∀ y h, IsMeas (b y h)) →
      ghWinProb (densityState ρ) K (fun x z => a x z ⊗ₖ (1 : Matrix κ κ ℂ))
        (fun y h => (1 : Matrix ι ι ℂ) ⊗ₖ b y h) ≤ (2 + Real.sqrt 2) / 4) ∧
    (∃ (Aop : Bool → Q2 →L[ℂ] Q2) (B : Bool → Bool → Q2 →L[ℂ] Q2),
      (∀ x, IsMeas (Aop x) ∧ OnAlice (Aop x)) ∧ (∀ y h, IsMeas (B y h) ∧ OnBob (B y h)) ∧
      ghWinProb bellω K (fun x _ => Aop x) B = (2 + Real.sqrt 2) / 4) ∧
    VI ghGame (idCh (Bool × Bool)) = 1 := by
  obtain ⟨h1, h2, h3⟩ := gh_classical_values hK
  obtain ⟨hv, -, -, hA, hB, -⟩ := gh_bell_value hK
  refine ⟨h1, h2, h3, ?_, ?_, ⟨chshAlice, ghBob, fun x => ⟨hA x, onAlice_chshAlice x⟩,
    fun y h => ⟨hB y h, onBob_ghBob y h⟩, hv⟩, gh_perfect_input⟩
  · intro A _ _ _ ω hω Aop B hA hB hc
    exact gh_quantum_bound ω hω.1 hω.2 hK Aop B hA hB hc
  · intro ι κ _ _ _ _ ρ hρ hρ1 a b ha hb
    exact gh_quantum_bound_tensor hK ρ hρ hρ1 a b ha hb

/-- **Theorem 9 (the row-sum test).** In every XOR game `G` with binary answers (inputs
`(x, y) ~ μ`, win when `a ⊕ b = f x y`), a forecast of Bob's answer with kernel `K` adds at most
`(1 − δ) R_A(G)/2`, alone and beside a shared state: classically; on each fixed state, in the
commuting-operator model and in the tensor-product model (any density matrix, local measurements);
and over all finite-dimensional states. If every row sum is zero, no forecast of the answer adds
anything, in each of these senses. -/
theorem row_sum_test {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    [DecidableEq Y] [DecidableEq Z] {μ : X → Y → ℝ} (hμ0 : ∀ x y, 0 ≤ μ x y)
    (hμ1 : ∑ x, ∑ y, μ x y = 1) (f : X → Y → Bool) {K : Bool → Z → ℝ} (hK : IsChannel K) :
    (VC (xorGame μ hμ0 hμ1 f) ≤ VA (xorGame μ hμ0 hμ1 f) K ∧
      VA (xorGame μ hμ0 hμ1 f) K ≤ VC (xorGame μ hμ0 hμ1 f) + (1 - delta K) * xorRA μ f / 2) ∧
    (∀ {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {ω : A →ₗ[ℝ] ℝ},
      IsState ω →
      xorVQ Set.univ Set.univ ω μ f ≤ xorVAQ Set.univ Set.univ ω μ f K ∧
      xorVAQ Set.univ Set.univ ω μ f K ≤
        xorVQ Set.univ Set.univ ω μ f + (1 - delta K) * xorRA μ f / 2) ∧
    (∀ s : DensityOn, tpVQon s μ f ≤ tpVAQon s μ f K ∧
      tpVAQon s μ f K ≤ tpVQon s μ f + (1 - delta K) * xorRA μ f / 2) ∧
    (tpVQ μ f ≤ tpVAQ μ f K ∧ tpVAQ μ f K ≤ tpVQ μ f + (1 - delta K) * xorRA μ f / 2) ∧
    ((∀ x, xorRow μ f x = 0) →
      VA (xorGame μ hμ0 hμ1 f) K = VC (xorGame μ hμ0 hμ1 f) ∧
      (∀ {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {ω : A →ₗ[ℝ] ℝ},
        IsState ω → xorVAQ Set.univ Set.univ ω μ f K = xorVQ Set.univ Set.univ ω μ f) ∧
      (∀ s : DensityOn, tpVAQon s μ f K = tpVQon s μ f) ∧
      tpVAQ μ f K = tpVQ μ f) := by
  have hη := kerEta_eq_one_sub_delta hK
  have hc := xor_gain_bounds (hμ0 := hμ0) (hμ1 := hμ1) (f := f) hK
  have htp := tpVAQ_bound hμ0 hμ1 f hK
  have hs := fun s : DensityOn => xorVAQ_bound (K := K) xorLocal_tens s.isState hμ0 hμ1 f hK
  rw [hη] at hc htp
  simp only [hη] at hs
  refine ⟨hc, ?_, hs, htp, fun h0 => ⟨xor_zero_rows_classical hK h0, ?_,
    fun s => xorVAQ_eq_of_zero_rows xorLocal_tens s.isState hμ0 hμ1 f hK h0,
    tpVAQ_eq_of_zero_rows hμ0 hμ1 f hK h0⟩⟩
  · intro A _ _ _ ω hω
    have h := xorVAQ_bound (K := K) xorLocal_univ hω hμ0 hμ1 f hK
    rwa [hη] at h
  · intro A _ _ _ ω hω
    exact xorVAQ_eq_of_zero_rows xorLocal_univ hω hμ0 hμ1 f hK h0

/-- **Theorem 10 (the exact test).** In CHSH, with an AI predictor of Bob's answer with a
flip-symmetric kernel `K` plus any shared state, the best winning probability is
`(1 + p̄)/2 + ¼ max_{0 ≤ C ≤ 1} [E (C − Γ)⁺ − (1 − √(1 − C²))]`, `p̄ = (1 + η(K))/2`, in the same
generality as Theorem 5 (commuting-operator model, tensor-product model with density matrices,
shared coins of any law, averaged by Lean's Bochner integral), reached by one Bell pair with local
measurements. The predictor alone wins at best `V_P^A(K) = (1 + p̄)/2` (the first conjunct, for the
same flip-symmetric kernel `K`). So a Bell pair adds to the predictor exactly when
`E (C − Γ)⁺ > 1 − √(1 − C²)` for some `C ∈ (0, 1]`. -/
theorem exact_test {Z : Type*} [Fintype Z] [DecidableEq Z] {K : Bool → Z → ℝ} (hK : IsChannel K)
    {σ : Z → Z} (hσ : FlipSymm K σ) :
    VA chshGame K = (1 + (1 + kerEta K) / 2) / 2 ∧
    (∃ C : ℝ, 0 ≤ C ∧ C ≤ 1 ∧ (∀ C', 0 ≤ C' → C' ≤ 1 → gainBracket K C' ≤ gainBracket K C) ∧
      (∀ {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (ω : A →ₗ[ℝ] ℝ),
        IsState ω → ∀ (Aop : Bool → Z → A) (B : Bool → A),
        (∀ x z, IsMeas (Aop x z)) → (∀ y, IsMeas (B y)) → (∀ x z y, Commute (Aop x z) (B y)) →
        stateWinProbK ω K Aop B ≤ (1 + (1 + kerEta K) / 2) / 2 + 1 / 4 * gainBracket K C) ∧
      (∀ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
        (ρ : Matrix (ι × κ) (ι × κ) ℂ), ρ.PosSemidef → ρ.trace = 1 →
        ∀ (a : Bool → Z → Matrix ι ι ℂ) (b : Bool → Matrix κ κ ℂ),
        (∀ x z, IsMeas (a x z)) → (∀ y, IsMeas (b y)) →
        stateWinProbK (densityState ρ) K (fun x z => a x z ⊗ₖ (1 : Matrix κ κ ℂ))
          (fun y => (1 : Matrix ι ι ℂ) ⊗ₖ b y) ≤
          (1 + (1 + kerEta K) / 2) / 2 + 1 / 4 * gainBracket K C) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ] {A : Ω → Type*} [∀ l, CStarAlgebra (A l)]
        [∀ l, PartialOrder (A l)] [∀ l, StarOrderedRing (A l)] (ω : ∀ l, A l →ₗ[ℝ] ℝ),
        (∀ l, IsState (ω l)) → ∀ (Aop : ∀ l, Bool → Z → A l) (B : ∀ l, Bool → A l),
        (∀ l x z, IsMeas (Aop l x z)) → (∀ l y, IsMeas (B l y)) →
        (∀ l x z y, Commute (Aop l x z) (B l y)) →
        ∫ l, stateWinProbK (ω l) K (Aop l) (B l) ∂μ ≤
          (1 + (1 + kerEta K) / 2) / 2 + 1 / 4 * gainBracket K C) ∧
      ∃ (Aop : Bool → Z → Q2 →L[ℂ] Q2) (B : Bool → Q2 →L[ℂ] Q2),
        (∀ x z, IsMeas (Aop x z) ∧ OnAlice (Aop x z)) ∧ (∀ y, IsMeas (B y) ∧ OnBob (B y)) ∧
        stateWinProbK bellω K Aop B = (1 + (1 + kerEta K) / 2) / 2 + 1 / 4 * gainBracket K C) ∧
    ((∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧
        1 - Real.sqrt (1 - C ^ 2) < ∑ z, max (kerMean K z * C - |kerDiff K z|) 0) ↔
      ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
        (ω : A →ₗ[ℝ] ℝ) (Aop : Bool → Z → A) (B : Bool → A),
        IsState ω ∧ (∀ x z, IsMeas (Aop x z)) ∧ (∀ y, IsMeas (B y)) ∧
        (∀ x z y, Commute (Aop x z) (B y)) ∧
        (1 + (1 + kerEta K) / 2) / 2 < stateWinProbK ω K Aop B) := by
  obtain ⟨C, hC0, hC1, hmax⟩ := gainBracket_max_exists K
  refine ⟨VA_chsh hK, ⟨C, hC0, hC1, hmax, ?_, ?_, ?_, kernelAlice K C, exactTestBob C,
    fun x z => ⟨kernelAlice_isMeas K C x z, onAlice_kernelAlice K C x z⟩,
    fun y => ⟨isMeas_of_isObservable (exactTestBob_isObservable hC0 hC1 y),
      onBob_exactTestBob C y⟩, exactTest_bell_value_gain hK C⟩, ⟨?_, ?_⟩⟩
  · intro A _ _ _ ω hω Aop B hA hB hc
    exact exactTest_bound ω hω.1 hω.2 hK hσ hmax Aop B hA hB hc
  · intro ι κ _ _ _ _ ρ hρ hρ1 a b ha hb
    exact exactTest_bound (densityState ρ) (fun _ hT => densityState_nonneg hρ hT)
      (densityState_one hρ1) hK hσ hmax _ _ (fun x z => isMeas_kron_one (ha x z))
      (fun y => isMeas_one_kron (hb y)) (fun x z y => commute_kron_one_one_kron (a x z) (b y))
  · intro Ω _ μ _ A _ _ _ ω hω Aop B hA hB hc
    exact integral_le_of_le μ (exactTest_bound_nonneg K hmax) fun l =>
      exactTest_bound (ω l) (hω l).1 (hω l).2 hK hσ hmax (Aop l) (B l) (hA l) (hB l) (hc l)
  · rintro ⟨C', hC'0, hC'1, h⟩
    obtain ⟨l1, l2, l3, l4, l5⟩ := kernelStrategy_admissible K hC'0.le hC'1
    exact ⟨Q2 →L[ℂ] Q2, inferInstance, inferInstance, inferInstance, bellω, kernelAlice K C',
      exactTestBob C', ⟨l1, l2⟩, l3, l4, l5, exactTest_sufficient hK h⟩
  · rintro ⟨A, _, _, _, ω, Aop, B, hω, hA, hB, hc, hgain⟩
    exact exactTest_necessary ω hω.1 hω.2 hK hσ Aop B hA hB hc hgain

end QubitsOrAIPredictor
