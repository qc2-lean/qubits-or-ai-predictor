/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import QubitsOrAIPredictor.OperatorBounds

/-!
# Two qubits and the Bell pair

The Bell pair `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` on `ℂ² ⊗ ℂ²`, the observables `(a Z + b X) ⊗ I` of Alice
and `I ⊗ (c Z + d X)` of Bob, their correlation `a c + b d` on the Bell pair, and the measurements
that reach Tsirelson's bound in CHSH (Tsirelson, Lett. Math. Phys. 4 (1980)). These are the
witnesses behind every "reached by one Bell pair" in the paper.
-/

@[expose] public section

namespace QubitsOrAIPredictor

open Finset
open scoped Kronecker InnerProductSpace

/-! ### ±1 observables on a Hilbert space -/

section Observable

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The projector on outcome `a` of a ±1 observable, `(1 + (−1)^a T)/2`. -/
noncomputable def outcomeProj (T : H →L[ℂ] H) (a : Bool) : H →L[ℂ] H :=
  (1 / 2 : ℂ) • (1 + ((sgn a : ℝ) : ℂ) • T)

/-- `Re⟨ψ, P_a Q_b ψ⟩` for the outcome projectors of two ±1 observables. -/
theorem re_outcomeProj_outcomeProj (ψ : H) (A B : H →L[ℂ] H) (a b : Bool) :
    RCLike.re ⟪ψ, outcomeProj A a (outcomeProj B b ψ)⟫_ℂ = 1 / 4 * (RCLike.re ⟪ψ, ψ⟫_ℂ +
      sgn b * RCLike.re ⟪ψ, B ψ⟫_ℂ + sgn a * RCLike.re ⟪ψ, A ψ⟫_ℂ +
      sgn a * sgn b * RCLike.re ⟪ψ, A (B ψ)⟫_ℂ) := by
  simp only [outcomeProj, smul_apply, add_apply,
    one_apply_eq_self, map_add, map_smul, inner_add_right, inner_smul_right]
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im]
  simp [Complex.add_re, Complex.mul_re]
  ring

/-- A real scalar operator pulls out of `Re⟨ψ, · v⟩`. -/
theorem re_inner_algebraMap (ψ : H) (r : ℝ) (v : H) :
    RCLike.re ⟪ψ, (algebraMap ℝ (H →L[ℂ] H) r) v⟫_ℂ = r * RCLike.re ⟪ψ, v⟫_ℂ := by
  have : (algebraMap ℝ (H →L[ℂ] H) r) v = (r : ℂ) • v := by
    simp [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  rw [this, inner_smul_right]; simp

variable [CompleteSpace H]

/-- A ±1 observable: a self-adjoint involution. -/
def IsObservable (T : H →L[ℂ] H) : Prop := IsSelfAdjoint T ∧ T * T = 1

/-- A ±1 observable (a self-adjoint involution) is a two-outcome measurement. -/
theorem isMeas_of_isObservable {T : H →L[ℂ] H} (hT : IsObservable T) : IsMeas T := by
  have key : ∀ U : H →L[ℂ] H, IsSelfAdjoint U → U * U = 1 → 0 ≤ 1 - U := by
    intro U hU hUU
    have e : 1 - U = star ((Real.sqrt 2)⁻¹ • (1 - U)) * ((Real.sqrt 2)⁻¹ • (1 - U)) := by
      rw [star_smul, star_sub, star_one, hU.star_eq, smul_mul_smul_comm, star_trivial,
        sub_mul, mul_sub, mul_sub, hUU, one_mul, mul_one, one_mul]
      rw [← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have : (1 : H →L[ℂ] H) - U - (U - 1) = (2 : ℝ) • (1 - U) := by
        rw [two_smul]; abel
      rw [this, smul_smul]; norm_num
    rw [e]; exact star_mul_self_nonneg _
  refine ⟨hT.1, ?_, sub_nonneg.1 (key T hT.1 hT.2)⟩
  have := key (-T) hT.1.neg (by rw [neg_mul_neg, hT.2])
  rw [sub_neg_eq_add] at this
  rw [neg_le_iff_add_nonneg']; exact this

end Observable

/-! ### Pauli observables on two qubits -/

open Matrix

/-- The real combination `a Z + b X` of the Pauli matrices `Z = diag(1, −1)` and `X`. -/
def pauli (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), (b : ℂ); (b : ℂ), -(a : ℂ)]

/-- Alice's observable `(a Z + b X) ⊗ I`, acting on her qubit only. -/
noncomputable def aliceObs (a b : ℝ) : Q2 →L[ℂ] Q2 :=
  Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) (pauli a b ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Bob's observable `I ⊗ (c Z + d X)`, acting on his qubit only. -/
noncomputable def bobObs (c d : ℝ) : Q2 →L[ℂ] Q2 :=
  Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauli c d)

/-- Alice's and Bob's qubit observables commute. -/
theorem aliceObs_commute_bobObs (a b c d : ℝ) : Commute (aliceObs a b) (bobObs c d) :=
  (commute_kron_one_one_kron (pauli a b) (pauli c d)).map Matrix.toEuclideanCLM

/-- The matrix `pauli a b` is Hermitian. -/
theorem pauli_conjTranspose (a b : ℝ) : (pauli a b)ᴴ = pauli a b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]

/-- The matrix `pauli a b` squares to `I` when `a² + b² = 1`. -/
theorem pauli_mul_self {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : pauli a b * pauli a b = 1 := by
  have h' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast h
  ext i j; fin_cases i <;> fin_cases j <;> simp only [pauli, Fin.zero_eta,
      Fin.isValue, Fin.mk_one, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one,
      cons_val_zero, cons_val_one, Fin.sum_univ_two, mul_neg, neg_mul, neg_neg, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_eq, one_apply_ne] <;>
    first | linear_combination h' | ring

/-- A Hermitian involution on two qubits gives a ±1 observable on `Q2`. -/
theorem isObservable_of_matrix {T : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (h1 : Tᴴ = T)
    (h2 : T * T = 1) : IsObservable (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) T) := by
  refine ⟨?_, ?_⟩
  · unfold IsSelfAdjoint
    rw [← map_star, star_eq_conjTranspose, h1]
  · rw [← map_mul, h2, map_one]

/-- Alice's `(a Z + b X) ⊗ I` is a ±1 observable when `a² + b² = 1`. -/
theorem aliceObs_isObservable {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : IsObservable (aliceObs a b) :=
  isObservable_of_matrix (by rw [conjTranspose_kronecker, pauli_conjTranspose, conjTranspose_one])
    (by rw [← mul_kronecker_mul, pauli_mul_self h, mul_one, one_kronecker_one])

/-- Bob's `I ⊗ (c Z + d X)` is a ±1 observable when `c² + d² = 1`. -/
theorem bobObs_isObservable {c d : ℝ} (h : c ^ 2 + d ^ 2 = 1) : IsObservable (bobObs c d) :=
  isObservable_of_matrix (by rw [conjTranspose_kronecker, pauli_conjTranspose, conjTranspose_one])
    (by rw [← mul_kronecker_mul, pauli_mul_self h, mul_one, one_kronecker_one])

/-! ### The Bell pair: a state, and its correlations -/

/-- The Bell vector is a unit vector. -/
theorem norm_bellPair : ‖bellPair‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [bellPair, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp
  norm_num

/-- **The Bell-pair correlation**: `⟨Φ⁺| (a Z + b X) ⊗ (c Z + d X) |Φ⁺⟩ = a c + b d`. -/
theorem bell_correlation (a b c d : ℝ) :
    RCLike.re ⟪bellPair, aliceObs a b (bobObs c d bellPair)⟫_ℂ = a * c + b * d := by
  unfold aliceObs bobObs bellPair
  rw [Matrix.toEuclideanCLM_toLp, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, mulVec, pauli, kroneckerMap_apply, of_apply, cons_val', cons_val_fin_one,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type,
    sum_ite_eq, mem_univ, ↓reduceIte, Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one,
    Pi.star_apply, RCLike.star_def, neg_mul, mul_neg, map_inv₀, Complex.conj_ofReal, zero_ne_one,
    map_zero, add_zero, one_ne_zero, neg_neg, zero_add, RCLike.re_to_complex, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.inv_re, Complex.normSq_ofReal, Nat.ofNat_nonneg,
    Real.mul_self_sqrt, Complex.ofReal_im, Complex.inv_im, neg_zero, zero_div, sub_zero,
    Complex.mul_im, Complex.add_im]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (a * c + b * d) / 2 * h2

/-- `bell_correlation` with `Complex.re` in place of `RCLike.re` (the form `simp` produces). -/
theorem bell_correlation' (a b c d : ℝ) :
    (⟪bellPair, aliceObs a b (bobObs c d bellPair)⟫_ℂ).re = a * c + b * d :=
  bell_correlation a b c d

/-- `⟨Φ⁺| (a Z + b X) ⊗ I |Φ⁺⟩ = 0`: Alice's marginal on the Bell pair. -/
theorem bell_alice_marginal (a b : ℝ) : RCLike.re ⟪bellPair, aliceObs a b bellPair⟫_ℂ = 0 := by
  unfold aliceObs bellPair
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, Matrix.mulVec, pauli, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]

/-- `⟨Φ⁺| I ⊗ (c Z + d X) |Φ⁺⟩ = 0`: Bob's marginal on the Bell pair. -/
theorem bell_bob_marginal (c d : ℝ) : RCLike.re ⟪bellPair, bobObs c d bellPair⟫_ℂ = 0 := by
  unfold bobObs bellPair
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, Matrix.mulVec, pauli, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The Bell state is normalized. -/
theorem bellω_one : bellω 1 = 1 := by
  change RCLike.re ⟪bellPair, bellPair⟫_ℂ = 1
  rw [inner_self_eq_norm_sq (𝕜 := ℂ), norm_bellPair]; norm_num

/-- The Bell state is positive. -/
theorem bellω_nonneg (T : Q2 →L[ℂ] Q2) (hT : 0 ≤ T) : 0 ≤ bellω T :=
  (ContinuousLinearMap.nonneg_iff_isPositive.1 hT).re_inner_nonneg_right bellPair

/-- The Bell-pair correlation, for the state `bellω`. -/
theorem bellω_corr (a b c d : ℝ) : bellω (aliceObs a b * bobObs c d) = a * c + b * d :=
  bell_correlation a b c d

/-- Alice's marginal on the Bell pair vanishes. -/
theorem bellω_alice (a b : ℝ) : bellω (aliceObs a b) = 0 := bell_alice_marginal a b

/-- Bob's marginal on the Bell pair vanishes. -/
theorem bellω_bob (c d : ℝ) : bellω (bobObs c d) = 0 := bell_bob_marginal c d

/-- The Bell state on a real scalar. -/
theorem bellω_alg (r : ℝ) : bellω (algebraMap ℝ (Q2 →L[ℂ] Q2) r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, bellω_one, smul_eq_mul, mul_one]

/-- A scalar on Alice's side leaves Bob's marginal, which vanishes. -/
theorem bellω_alg_mul_bob (r c d : ℝ) :
    bellω (algebraMap ℝ (Q2 →L[ℂ] Q2) r * bobObs c d) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, bellω_bob, smul_zero]

/-! ### Tsirelson's measurements for CHSH -/

/-- Tsirelson's measurements on the Bell pair: Alice `Z` (`x = 0`) or `X` (`x = 1`). -/
noncomputable def chshAlice (x : Bool) : Q2 →L[ℂ] Q2 := if x then aliceObs 0 1 else aliceObs 1 0

/-- Tsirelson's measurements on the Bell pair: Bob `(Z + X)/√2` (`y = 0`) or `(Z − X)/√2`
(`y = 1`). -/
noncomputable def chshBob (y : Bool) : Q2 →L[ℂ] Q2 :=
  bobObs (Real.sqrt 2)⁻¹ (sgn y * (Real.sqrt 2)⁻¹)

/-- Alice's CHSH measurements are ±1 observables. -/
theorem chshAlice_isObservable (x : Bool) : IsObservable (chshAlice x) := by
  cases x
  · exact aliceObs_isObservable (by norm_num)
  · exact aliceObs_isObservable (by norm_num)

/-- Bob's CHSH measurements are ±1 observables. -/
theorem chshBob_isObservable (y : Bool) : IsObservable (chshBob y) := by
  have h : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  apply bobObs_isObservable
  cases y <;> simp [sgn, h] <;> norm_num

/-! ### Local operators: `a ⊗ I` and `I ⊗ b` -/

/-- `(a Z + b X) ⊗ I` acts on Alice's qubit only. -/
theorem onAlice_aliceObs (a b : ℝ) : OnAlice (aliceObs a b) := ⟨pauli a b, rfl⟩

/-- `I ⊗ (c Z + d X)` acts on Bob's qubit only. -/
theorem onBob_bobObs (c d : ℝ) : OnBob (bobObs c d) := ⟨pauli c d, rfl⟩

/-- A real multiple of the identity matrix is the scalar operator. -/
theorem toEuclideanCLM_smul_one (r : ℝ) :
    Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) ((r : ℂ) • (1 : Matrix (Fin 2 × Fin 2)
      (Fin 2 × Fin 2) ℂ)) = algebraMap ℝ (Q2 →L[ℂ] Q2) r := by
  rw [map_smul, map_one, Algebra.algebraMap_eq_smul_one]
  exact Complex.coe_smul r (1 : Q2 →L[ℂ] Q2)

/-- A real scalar is `(r I) ⊗ I`: Alice answers without measuring. -/
theorem onAlice_algebraMap (r : ℝ) : OnAlice (algebraMap ℝ (Q2 →L[ℂ] Q2) r) :=
  ⟨(r : ℂ) • 1, by rw [smul_kronecker, one_kronecker_one, toEuclideanCLM_smul_one]⟩

/-- The identity acts on Alice's qubit only. -/
theorem onAlice_one : OnAlice (1 : Q2 →L[ℂ] Q2) := by
  simpa using onAlice_algebraMap 1

/-- A real scalar is `I ⊗ (r I)`: Bob answers without measuring. -/
theorem onBob_algebraMap (r : ℝ) : OnBob (algebraMap ℝ (Q2 →L[ℂ] Q2) r) :=
  ⟨(r : ℂ) • 1, by rw [kronecker_smul, one_kronecker_one, toEuclideanCLM_smul_one]⟩

/-- The negative of an operator on Bob's qubit acts on Bob's qubit. -/
theorem OnBob.neg {T : Q2 →L[ℂ] Q2} (h : OnBob T) : OnBob (-T) := by
  obtain ⟨b, rfl⟩ := h
  refine ⟨-b, ?_⟩
  rw [← neg_one_smul ℂ b, kronecker_smul, map_smul]
  exact (neg_one_smul ℂ _).symm

/-- Alice's CHSH measurements act on her qubit only. -/
theorem onAlice_chshAlice (x : Bool) : OnAlice (chshAlice x) := by
  cases x <;> exact onAlice_aliceObs _ _

/-- Bob's CHSH measurements act on his qubit only. -/
theorem onBob_chshBob (y : Bool) : OnBob (chshBob y) := onBob_bobObs _ _

/-- The constant answer `(−1)^b` is a two-outcome measurement. -/
theorem isMeas_algebraMap_sgn (b : Bool) : IsMeas (algebraMap ℝ (Q2 →L[ℂ] Q2) (sgn b)) := by
  apply isMeas_of_isObservable
  refine ⟨IsSelfAdjoint.algebraMap _ (.all _), ?_⟩
  rw [← map_mul]; cases b <;> simp [sgn]

end QubitsOrAIPredictor
