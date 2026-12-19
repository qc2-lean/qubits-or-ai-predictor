/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import Mathlib

/-!
# A Pair of Qubits or an AI Predictor? The results of the paper, stated

H. Azari Soufiani, *A Pair of Qubits or an AI Predictor? When Predictive Intelligence Replaces or
Complements Quantum Entanglement* (2026). This file states the eight numbered results of the
paper's main text (Theorems 3, 5, 6, 7, 9 and 10, Corollary 4 and Proposition 8), as ten theorems,
with only the definitions they need. `Solution.lean` proves every statement, under the same name.

Setting. Alice and Bob receive inputs and answer without talking. Alice also holds an *AI
predictor*: a forecast `z` of Bob's answer (case 1) or of his input (case 2), drawn from a kernel
`K(z | t)` (`IsChannel`). In CHSH the binary symmetric predictor `channel p` is right with
probability `p`. Quantum strategies are in the commuting-operator model: a state `ω` (`IsState`)
on a unital C⋆-algebra and two-outcome measurements `−1 ≤ T ≤ 1` (`IsMeas`, any POVM), Alice's
commuting with Bob's. This contains the tensor-product model with density matrices and local
measurements, which is stated separately where the paper names it.
-/

@[expose] public section

namespace QubitsOrAIPredictor

open Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

/-! ## The CHSH game and the AI predictor -/

/-- The CHSH winning condition `a ⊕ b = x·y`. -/
def wins (x y a b : Bool) : Bool := (a ^^ b) == (x && y)

/-- The payoff `[a ⊕ b = x·y]` as a real number. -/
def winPay (x y a b : Bool) : ℝ := if wins x y a b then 1 else 0

/-- The two cases: the AI predictor forecasts Bob's answer (case 1) or his private bit (case 2). -/
inductive Case
  | answer
  | bit
  deriving DecidableEq

/-- What the AI predictor forecasts, `t`: Bob's answer `b` (case 1) or his private bit `y`
(case 2). -/
def Case.target : Case → Bool → Bool → Bool
  | .answer, _, b => b
  | .bit, y, _ => y

/-- The binary symmetric predictor `K_p(z | t)`: right with probability `p`. -/
def channel (p : ℝ) (t z : Bool) : ℝ := if z = t then p else 1 - p

/-- Winning probability of a pair of fixed plans: `x, y` fair and independent, Bob answers `g y`,
the forecast `z` is drawn from `channel p t`, Alice answers `f x z`. -/
noncomputable def winProb (k : Case) (p : ℝ) (f : Bool → Bool → Bool) (g : Bool → Bool) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, ∑ z : Bool, (1 / 4 : ℝ) * channel p (k.target y (g y)) z * winPay x y
      (f x z) (g y)

/-- The best winning probability over pairs of fixed plans. -/
noncomputable def V (k : Case) (p : ℝ) : ℝ :=
  (univ : Finset ((Bool → Bool → Bool) × (Bool → Bool))).sup' univ_nonempty
    fun fg => winProb k p fg.1 fg.2

/-- The winning probability of plans with coins of any law: the seed `l ~ μ` picks the fixed plans
`f l` (Alice) and `g l` (Bob); the forecast's noise is independent of the seed. -/
noncomputable def seedWinProb {Ω : Type*} [MeasurableSpace Ω] (k : Case) (p : ℝ)
    (μ : MeasureTheory.Measure Ω) (f : Ω → Bool → Bool → Bool) (g : Ω → Bool → Bool) : ℝ :=
  ∫ l, winProb k p (f l) (g l) ∂μ

/-! ## States and two-outcome measurements -/

/-- The sign `(−1)^b`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

section Measurement

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A two-outcome measurement, written as `T = E₀ − E₁` for a POVM `{E₀, E₁}`: self-adjoint with
`−1 ≤ T ≤ 1`. -/
def IsMeas (T : A) : Prop := IsSelfAdjoint T ∧ -1 ≤ T ∧ T ≤ 1

/-- A state: a positive, normalized real-linear functional. -/
def IsState (ω : A →ₗ[ℝ] ℝ) : Prop := (∀ T, 0 ≤ T → 0 ≤ ω T) ∧ ω 1 = 1

/-- The POVM element `E_a = (1 + (−1)^a T)/2` of a two-outcome measurement `T`. -/
noncomputable def outc (T : A) (a : Bool) : A := (1 / 2 : ℝ) • (1 + sgn a • T)

/-- The case-1 winning probability for a state `ω`: `x, y` fair, `b` from `B y`,
`z ~ channel p b`, `a` from `Aop x z`; the joint law of `(a, b)` is `ω(E_a F_b)`. -/
noncomputable def stateWinProb1 (ω : A →ₗ[ℝ] ℝ) (p : ℝ) (Aop : Bool → Bool → A) (B : Bool → A) :
    ℝ :=
  ∑ x : Bool, ∑ y : Bool, ∑ b : Bool, ∑ z : Bool,
    (1 / 4 : ℝ) * channel p (Case.answer.target y b) z *
      ∑ a : Bool, (if wins x y a b then ω (outc (Aop x z) a * outc (B y) b) else 0)

/-- The case-2 winning probability for a state `ω`: `x, y` fair, `z ~ channel p y`, `a` from
`Aop x z`, `b` from `B y`; the joint law of `(a, b)` is `ω(E_a F_b)`. -/
noncomputable def stateWinProb2 (ω : A →ₗ[ℝ] ℝ) (p : ℝ) (Aop : Bool → Bool → A) (B : Bool → A) :
    ℝ :=
  ∑ x : Bool, ∑ z : Bool, ∑ y : Bool, (1 / 4 : ℝ) * channel p y z *
    ∑ a : Bool, ∑ b : Bool, (if wins x y a b then ω (outc (Aop x z) a * outc (B y) b) else 0)

end Measurement

/-- The state of a density matrix `ρ`: `T ↦ Re Tr(ρ T)` (Born's rule). -/
noncomputable def densityState {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℝ] ℝ where
  toFun T := (Matrix.trace (ρ * T)).re
  map_add' T U := by simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' r T := by simp [Matrix.trace_smul]

/-- A density matrix on a pair of finite-dimensional systems of dimensions `n`, `m`. -/
structure DensityOn : Type where
  /-- The dimension of Alice's system. -/
  n : ℕ
  /-- The dimension of Bob's system. -/
  m : ℕ
  /-- The density matrix. -/
  ρ : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ
  psd : ρ.PosSemidef
  tr : ρ.trace = 1

/-! ## One Bell pair, local measurements -/

/-- Two qubits: `ℂ² ⊗ ℂ²`, basis `|i j⟩`, `i` Alice's qubit and `j` Bob's. -/
abbrev Q2 := EuclideanSpace ℂ (Fin 2 × Fin 2)

/-- The Bell pair `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`. -/
noncomputable def bellPair : Q2 :=
  WithLp.toLp 2 fun ij => if ij.1 = ij.2 then ((Real.sqrt 2)⁻¹ : ℂ) else 0

/-- The vector state of the Bell pair on the operators of `ℂ² ⊗ ℂ²`, `T ↦ Re⟨Φ⁺, T Φ⁺⟩`. -/
noncomputable def bellω : (Q2 →L[ℂ] Q2) →ₗ[ℝ] ℝ where
  toFun T := RCLike.re ⟪bellPair, T bellPair⟫_ℂ
  map_add' S T := by simp
  map_smul' r T := by
    simp only [FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← Complex.coe_smul, inner_smul_right]; simp

/-- An operator on two qubits that acts on Alice's qubit only: `a ⊗ I`. -/
def OnAlice (T : Q2 →L[ℂ] Q2) : Prop :=
  ∃ a : Matrix (Fin 2) (Fin 2) ℂ,
    T = Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) (a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- An operator on two qubits that acts on Bob's qubit only: `I ⊗ b`. -/
def OnBob (T : Q2 →L[ℂ] Q2) : Prop :=
  ∃ b : Matrix (Fin 2) (Fin 2) ℂ,
    T = Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ b)

/-! ## Finite games, kernels and classical values -/

/-- A finite common-payoff game: input law `μ` (a probability on `X × Y`) and payoff `u ∈ [0,1]`. -/
structure Game (X Y A B : Type*) [Fintype X] [Fintype Y] where
  /-- The law of the inputs `(x, y)`. -/
  μ : X → Y → ℝ
  /-- The common payoff `u(x, y, a, b)`. -/
  u : X → Y → A → B → ℝ
  μ_nonneg : ∀ x y, 0 ≤ μ x y
  μ_sum : ∑ x, ∑ y, μ x y = 1
  u_nonneg : ∀ x y a b, 0 ≤ u x y a b
  u_le_one : ∀ x y a b, u x y a b ≤ 1

/-- A kernel (Markov kernel) `K t z = K(z | t)`: nonnegative rows summing to one. -/
def IsChannel {T Z : Type*} [Fintype Z] (K : T → Z → ℝ) : Prop :=
  (∀ t z, 0 ≤ K t z) ∧ ∀ t, ∑ z, K t z = 1

/-- The perfect predictor `K(z | t) = [z = t]`. -/
def idCh (T : Type*) [DecidableEq T] : T → T → ℝ := fun t z => if z = t then 1 else 0

/-- The common mass (Doeblin coefficient) `δ(K) = ∑_z min_t K(z | t)`. -/
noncomputable def delta {T Z : Type*} [Fintype T] [Fintype Z] [Nonempty T] (K : T → Z → ℝ) : ℝ :=
  ∑ z, univ.inf' univ_nonempty fun t => K t z

section FiniteGame

variable {X Y A B Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Input-predictor payoff of plans `a = f x z`, `b = g y`; the forecast `z ~ K(· | y)`. -/
def UI (G : Game X Y A B) (K : Y → Z → ℝ) (f : X → Z → A) (g : Y → B) : ℝ :=
  ∑ x, ∑ y, ∑ z, G.μ x y * K y z * G.u x y (f x z) (g y)

/-- Action-predictor payoff: the forecast `z ~ K(· | g y)`. -/
def UA (G : Game X Y A B) (K : B → Z → ℝ) (f : X → Z → A) (g : Y → B) : ℝ :=
  ∑ x, ∑ y, ∑ z, G.μ x y * K (g y) z * G.u x y (f x z) (g y)

/-- Classical payoff of a deterministic pair `a = f x`, `b = g y`. -/
def UC (G : Game X Y A B) (f : X → A) (g : Y → B) : ℝ :=
  ∑ x, ∑ y, G.μ x y * G.u x y (f x) (g y)

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B]

/-- `V_P^I(G, K)`: the best input-predictor payoff over deterministic plans (shared coins do not
help: a mixture is an average). `V_P^I(G, id)` is `VI G (idCh Y)`. -/
noncomputable def VI (G : Game X Y A B) (K : Y → Z → ℝ) : ℝ :=
  (univ : Finset ((X → Z → A) × (Y → B))).sup' univ_nonempty fun fg => UI G K fg.1 fg.2

/-- `V_P^A(G, K)`: the best action-predictor payoff over deterministic plans. `V_P^A(G, id)` is
`VA G (idCh B)`. -/
noncomputable def VA (G : Game X Y A B) (K : B → Z → ℝ) : ℝ :=
  (univ : Finset ((X → Z → A) × (Y → B))).sup' univ_nonempty fun fg => UA G K fg.1 fg.2

/-- `V_C(G)`: the best classical payoff over deterministic plans. -/
noncomputable def VC (G : Game X Y A B) : ℝ :=
  (univ : Finset ((X → A) × (Y → B))).sup' univ_nonempty fun fg => UC G fg.1 fg.2

end FiniteGame

/-! ## Quantum strategies and values in a finite game -/

section QuantumGame

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄]

/-- A finite POVM in a C⋆-algebra: nonnegative effects that sum to one. -/
def IsPOVM {O : Type*} [Fintype O] (E : O → 𝔄) : Prop := (∀ o, 0 ≤ E o) ∧ ∑ o, E o = 1

/-- A quantum strategy in the commuting-operator model: a state `ω` on a unital C⋆-algebra,
Alice's POVMs `E x`, Bob's POVMs `F y`, each of Alice's effects commuting with each of Bob's. -/
structure QStrat (𝔄 : Type*) [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄]
    (X Y A B : Type*) [Fintype A] [Fintype B] where
  /-- The state. -/
  ω : 𝔄 →ₗ[ℝ] ℝ
  /-- Alice's effects. -/
  E : X → A → 𝔄
  /-- Bob's effects. -/
  F : Y → B → 𝔄
  ω_nonneg : ∀ T, 0 ≤ T → 0 ≤ ω T
  ω_one : ω 1 = 1
  hE : ∀ x, IsPOVM (E x)
  hF : ∀ y, IsPOVM (F y)
  comm : ∀ x a y b, Commute (E x a) (F y b)

variable {X Y A B Z T : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Z]

/-- The correlation `P(a, b | x, y) = ω(E^a_x F^b_y)`. -/
def QStrat.p (S : QStrat 𝔄 X Y A B) (x : X) (y : Y) (a : A) (b : B) : ℝ := S.ω (S.E x a * S.F y b)

/-- The expected payoff of a quantum strategy with an AI predictor: Alice's input is `(x, z)`, and
the forecast `z ~ K(· | τ y b)` of the target `τ y b`, any function of Bob's input and answer. -/
def QU (G : Game X Y A B) (τ : Y → B → T) (K : T → Z → ℝ) (S : QStrat 𝔄 (X × Z) Y A B) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * G.u x y a b * ∑ z, K (τ y b) z * S.p (x, z) y a b

/-- The expected payoff of a quantum strategy in the game `G` without an AI predictor. -/
def QU0 (G : Game X Y A B) (S : QStrat 𝔄 X Y A B) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * G.u x y a b * S.p x y a b

/-- A strategy whose effects lie in `SA` (Alice's) and `SB` (Bob's). -/
def Within (SA SB : Set 𝔄) {X' : Type*} (S : QStrat 𝔄 X' Y A B) : Prop :=
  (∀ x a, S.E x a ∈ SA) ∧ ∀ y b, S.F y b ∈ SB

/-- The payoffs in `G` of the strategies on the state `ω` with effects in `SA`, `SB`. -/
def paySet (SA SB : Set 𝔄) (ω : 𝔄 →ₗ[ℝ] ℝ) (G : Game X Y A B) : Set ℝ :=
  {r | ∃ S : QStrat 𝔄 X Y A B, S.ω = ω ∧ Within SA SB S ∧ QU0 G S = r}

/-- The payoffs in `G` with the kernel `K` of the target `τ y b`, of the strategies on the state
`ω` with effects in `SA`, `SB`. -/
def payPSet (SA SB : Set 𝔄) (ω : 𝔄 →ₗ[ℝ] ℝ) (G : Game X Y A B) (τ : Y → B → T)
    (K : T → Z → ℝ) : Set ℝ :=
  {r | ∃ S : QStrat 𝔄 (X × Z) Y A B, S.ω = ω ∧ Within SA SB S ∧ QU G τ K S = r}

/-- `V_Q(G, ρ)`: the value of `G` on the state `ω`, effects in `SA`, `SB`. -/
noncomputable def VQon (SA SB : Set 𝔄) (ω : 𝔄 →ₗ[ℝ] ℝ) (G : Game X Y A B) : ℝ :=
  sSup (paySet SA SB ω G)

/-- `V_PQ^j(G, K, ρ)`: the value of `G` with the kernel `K` on the state `ω`, effects in `SA`,
`SB`. -/
noncomputable def VPQon (SA SB : Set 𝔄) (ω : 𝔄 →ₗ[ℝ] ℝ) (G : Game X Y A B) (τ : Y → B → T)
    (K : T → Z → ℝ) : ℝ :=
  sSup (payPSet SA SB ω G τ K)

end QuantumGame

section TensorGame

variable {X Y A B Z T : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Z]

/-- Alice's local operators `e ⊗ I` on `ℂⁿ ⊗ ℂᵐ`. -/
def locA (n m : ℕ) : Set (Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :=
  Set.range fun e : Matrix (Fin n) (Fin n) ℂ => e ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)

/-- Bob's local operators `I ⊗ f` on `ℂⁿ ⊗ ℂᵐ`. -/
def locB (n m : ℕ) : Set (Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :=
  Set.range fun f : Matrix (Fin m) (Fin m) ℂ => (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ f

/-- `V_Q(G)`: the supremum over all finite dimensions, density matrices and local POVMs. -/
noncomputable def tpVQG (G : Game X Y A B) : ℝ :=
  ⨆ s : DensityOn, VQon (locA s.n s.m) (locB s.n s.m) (densityState s.ρ) G

/-- `V_PQ^j(G, K)`: the supremum over all finite dimensions, density matrices and local POVMs. -/
noncomputable def tpVPQG (G : Game X Y A B) (τ : Y → B → T) (K : T → Z → ℝ) : ℝ :=
  ⨆ s : DensityOn, VPQon (locA s.n s.m) (locB s.n s.m) (densityState s.ρ) G τ K

end TensorGame

/-! ## The game `G_h` -/

/-- The game `G_h`: Alice gets a fair bit `x`, Bob two fair bits `(y, h)`, all independent, and the
team wins when `a ⊕ b = x y ⊕ h`. -/
noncomputable def ghGame : Game Bool (Bool × Bool) Bool Bool where
  μ _ _ := 1 / 8
  u x yh a b := if (a ^^ b) = ((x && yh.1) ^^ yh.2) then 1 else 0
  μ_nonneg _ _ := by norm_num
  μ_sum := by simp only [Fintype.sum_bool, Fintype.sum_prod_type]; norm_num
  u_nonneg _ _ _ _ := by split_ifs <;> norm_num
  u_le_one _ _ _ _ := by split_ifs <;> norm_num

/-- The winning probability of `G_h` with an action predictor `K(z | b)` and a state `ω`: Bob
measures `B y h`, the signal `z ~ K(· | b)`, Alice measures `Aop x z`. With a single signal
(`Z = Unit`) this is the winning probability of `G_h` with a shared state alone. -/
noncomputable def ghWinProb {A : Type*} [CStarAlgebra A] {Z : Type*} [Fintype Z] (ω : A →ₗ[ℝ] ℝ)
    (K : Bool → Z → ℝ) (Aop : Bool → Z → A) (B : Bool → Bool → A) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, ∑ h : Bool, ∑ b : Bool, ∑ z : Z, (1 / 8 : ℝ) * K b z *
    ∑ a : Bool, (if (a ^^ b) = ((x && y) ^^ h) then ω (outc (Aop x z) a * outc (B y h) b) else 0)

/-! ## XOR games and kernels of a binary target -/

section XorWeights

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- The signed weight `w_xy = μ(x, y) (−1)^{f(x, y)}` of an XOR game. -/
noncomputable def xorW (μ : X → Y → ℝ) (f : X → Y → Bool) (x : X) (y : Y) : ℝ :=
  μ x y * sgn (f x y)

/-- The row sum `m_x = ∑_y w_xy`. -/
noncomputable def xorRow (μ : X → Y → ℝ) (f : X → Y → Bool) (x : X) : ℝ := ∑ y, xorW μ f x y

/-- The index `R_A(G) = ∑_x |m_x|`. -/
noncomputable def xorRA (μ : X → Y → ℝ) (f : X → Y → Bool) : ℝ := ∑ x, |xorRow μ f x|

/-- The mean row of a kernel on a binary target, `k_z = (K(z|0) + K(z|1))/2`. -/
noncomputable def kerMean (K : Bool → Z → ℝ) (z : Z) : ℝ := (K false z + K true z) / 2

/-- The half difference of the rows, `d_z = (K(z|0) − K(z|1))/2`. -/
noncomputable def kerDiff (K : Bool → Z → ℝ) (z : Z) : ℝ := (K false z - K true z) / 2

/-- `η(K) = ∑_z |d_z|`; the accuracy is `p̄ = (1 + η(K))/2`, and `η(K) = 1 − δ(K)` for a kernel
`K`. -/
noncomputable def kerEta (K : Bool → Z → ℝ) : ℝ := ∑ z, |kerDiff K z|

/-- A kernel is flip-symmetric if an involution `z ↦ z̄` of the signals exchanges the two answers:
`K(z̄ | t) = K(z | 1 ⊕ t)`. -/
def FlipSymm (K : Bool → Z → ℝ) (σ : Z → Z) : Prop :=
  Function.Involutive σ ∧ ∀ b z, K b (σ z) = K (!b) z

/-- The gain bracket `E (C − Γ)⁺ − (1 − √(1 − C²))`, with `E (C − Γ)⁺ = ∑_z max{k_z C − |d_z|, 0}`.
-/
noncomputable def gainBracket (K : Bool → Z → ℝ) (C : ℝ) : ℝ :=
  ∑ z, max (kerMean K z * C - |kerDiff K z|) 0 - (1 - Real.sqrt (1 - C ^ 2))

/-- A finite XOR game with binary answers: inputs with law `μ`, win when `a ⊕ b = f x y`. -/
noncomputable def xorGame (μ : X → Y → ℝ) (hμ0 : ∀ x y, 0 ≤ μ x y) (hμ1 : ∑ x, ∑ y, μ x y = 1)
    (f : X → Y → Bool) : Game X Y Bool Bool where
  μ := μ
  u x y a b := if (a ^^ b) = f x y then 1 else 0
  μ_nonneg := hμ0
  μ_sum := hμ1
  u_nonneg _ _ _ _ := by split_ifs <;> norm_num
  u_le_one _ _ _ _ := by split_ifs <;> norm_num

end XorWeights

/-- The CHSH game: fair bits `x`, `y`; the team wins when `a ⊕ b = x y`. -/
noncomputable def chshGame : Game Bool Bool Bool Bool :=
  xorGame (fun _ _ => 1 / 4) (fun _ _ => by norm_num) (by simp; norm_num)
    (fun x y => x && y)

section XorState

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- The winning probability of an XOR game with an action predictor `K(z | b)` and a state `ω`:
`(x, y) ~ μ`, Bob measures `B y`, `z ~ K(· | b)`, Alice measures `Aop x z`. -/
noncomputable def xorWinA (ω : A →ₗ[ℝ] ℝ) (μ : X → Y → ℝ) (f : X → Y → Bool) (K : Bool → Z → ℝ)
    (Aop : X → Z → A) (B : Y → A) : ℝ :=
  ∑ x, ∑ y, ∑ z, ∑ b : Bool, μ x y * K b z *
    ∑ a : Bool, (if (a ^^ b) = f x y then ω (outc (Aop x z) a * outc (B y) b) else 0)

/-- The winning probability of an XOR game with a state `ω` and no forecast. -/
noncomputable def xorWin (ω : A →ₗ[ℝ] ℝ) (μ : X → Y → ℝ) (f : X → Y → Bool) (Aop : X → A)
    (B : Y → A) : ℝ :=
  ∑ x, ∑ y, μ x y *
    ∑ a : Bool, ∑ b : Bool, (if (a ^^ b) = f x y then ω (outc (Aop x) a * outc (B y) b) else 0)

/-- The winning probability of CHSH with an action kernel `K(z | b)` on a finite signal set and a
state `ω`: `x, y` fair, `b` from `B y`, `z ~ K(· | b)`, `a` from `Aop x z`. -/
noncomputable def stateWinProbK (ω : A →ₗ[ℝ] ℝ) (K : Bool → Z → ℝ) (Aop : Bool → Z → A)
    (B : Bool → A) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, ∑ b : Bool, ∑ z : Z,
    (1 / 4 : ℝ) * K b z *
      ∑ a : Bool, (if wins x y a b then ω (outc (Aop x z) a * outc (B y) b) else 0)

/-- An admissible strategy: Alice's observables lie in `SA`, Bob's in `SB`, all are two-outcome
measurements, and Alice's commute with Bob's. -/
def XorAdm {I J : Type*} (SA SB : Set A) (Aop : I → A) (B : J → A) : Prop :=
  (∀ i, Aop i ∈ SA) ∧ (∀ i, IsMeas (Aop i)) ∧ (∀ j, B j ∈ SB) ∧ (∀ j, IsMeas (B j)) ∧
    ∀ i j, Commute (Aop i) (B j)

/-- The winning probabilities of the admissible strategies without a forecast on the state `ω`. -/
def xorWinSet (SA SB : Set A) (ω : A →ₗ[ℝ] ℝ) (μ : X → Y → ℝ) (f : X → Y → Bool) : Set ℝ :=
  {r | ∃ (Aop : X → A) (B : Y → A), XorAdm SA SB Aop B ∧ xorWin ω μ f Aop B = r}

/-- The winning probabilities of the admissible strategies with the forecast `K` on the state
`ω`. -/
def xorWinASet (SA SB : Set A) (ω : A →ₗ[ℝ] ℝ) (μ : X → Y → ℝ) (f : X → Y → Bool)
    (K : Bool → Z → ℝ) : Set ℝ :=
  {r | ∃ (Aop : X → Z → A) (B : Y → A),
    XorAdm SA SB (fun p : X × Z => Aop p.1 p.2) B ∧ xorWinA ω μ f K Aop B = r}

/-- `V_Q(G, ρ)`: the value of the XOR game on the state `ω`, no forecast. -/
noncomputable def xorVQ (SA SB : Set A) (ω : A →ₗ[ℝ] ℝ) (μ : X → Y → ℝ) (f : X → Y → Bool) : ℝ :=
  sSup (xorWinSet SA SB ω μ f)

/-- `V_PQ^A(G, K, ρ)`: the value on the state `ω` with a forecast of Bob's answer through `K`. -/
noncomputable def xorVAQ (SA SB : Set A) (ω : A →ₗ[ℝ] ℝ) (μ : X → Y → ℝ) (f : X → Y → Bool)
    (K : Bool → Z → ℝ) : ℝ :=
  sSup (xorWinASet SA SB ω μ f K)

end XorState

section XorTensor

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Alice's observables in the tensor-product model: `a ⊗ I`, `a` a two-outcome measurement. -/
def tensA (ι κ : Type*) [Fintype ι] [DecidableEq ι] [DecidableEq κ] :
    Set (Matrix (ι × κ) (ι × κ) ℂ) :=
  (fun a : Matrix ι ι ℂ => a ⊗ₖ (1 : Matrix κ κ ℂ)) '' {a | IsMeas a}

/-- Bob's observables in the tensor-product model: `I ⊗ b`, `b` a two-outcome measurement. -/
def tensB (ι κ : Type*) [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    Set (Matrix (ι × κ) (ι × κ) ℂ) :=
  (fun b : Matrix κ κ ℂ => (1 : Matrix ι ι ℂ) ⊗ₖ b) '' {b | IsMeas b}

/-- `V_Q(G, ρ)` in the tensor-product model, on the density matrix `s`: local two-outcome
measurements. -/
noncomputable def tpVQon (s : DensityOn) (μ : X → Y → ℝ) (f : X → Y → Bool) : ℝ :=
  xorVQ (tensA (Fin s.n) (Fin s.m)) (tensB (Fin s.n) (Fin s.m)) (densityState s.ρ) μ f

/-- `V_PQ^A(G, K, ρ)` in the tensor-product model, on the density matrix `s`. -/
noncomputable def tpVAQon (s : DensityOn) (μ : X → Y → ℝ) (f : X → Y → Bool)
    (K : Bool → Z → ℝ) : ℝ :=
  xorVAQ (tensA (Fin s.n) (Fin s.m)) (tensB (Fin s.n) (Fin s.m)) (densityState s.ρ) μ f K

/-- `V_Q(G)` in the tensor-product model: the supremum over all finite dimensions, all density
matrices and all local two-outcome measurements. -/
noncomputable def tpVQ (μ : X → Y → ℝ) (f : X → Y → Bool) : ℝ :=
  sSup (⋃ s : DensityOn, xorWinSet (tensA (Fin s.n) (Fin s.m)) (tensB (Fin s.n) (Fin s.m))
    (densityState s.ρ) μ f)

/-- `V_PQ^A(G, K)` in the tensor-product model, over all dimensions and density matrices. -/
noncomputable def tpVAQ (μ : X → Y → ℝ) (f : X → Y → Bool) (K : Bool → Z → ℝ) : ℝ :=
  sSup (⋃ s : DensityOn, xorWinASet (tensA (Fin s.n) (Fin s.m)) (tensB (Fin s.n) (Fin s.m))
    (densityState s.ρ) μ f K)

end XorTensor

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end QubitsOrAIPredictor
