/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import QubitsOrAIPredictor.BellPair
public import QubitsOrAIPredictor.XorClassical

/-!
# The exact test: an AI predictor that reports its doubt

Theorem 10 of the paper. In CHSH, with a forecast of Bob's answer given by a flip-symmetric kernel
`K(z | b)` on a finite signal set, plus any state, the best winning probability is
`(1 + p̄)/2 + ¼ max_C [E (C − Γ)⁺ − (1 − √(1 − C²))]`, reached by one Bell pair; so a Bell pair
adds to the predictor exactly when `E (C − Γ)⁺ > 1 − √(1 − C²)` for some `C ∈ (0, 1]`. Here
`kerMean K z = k_z`, `kerDiff K z = d_z`, `E (C − Γ)⁺ = ∑_z max{k_z C − |d_z|, 0}` and
`p̄ = (1 + η(K))/2`. The upper bound uses the operator monotonicity of the square root (Löwner,
Math. Z. 38 (1934); Heinz, Math. Ann. 123 (1951)) through `bob_abs_le`.
-/

@[expose] public section

namespace QubitsOrAIPredictor

open Finset
open scoped InnerProductSpace

/-! ### The winning probability for a kernel -/

section WinProb

variable {A : Type*} [CStarAlgebra A] {Z : Type*}

/-- The part of the winning probability with Bob's outcome `b`, for Alice's measurements `T x` at a
fixed signal: `∑_{x,y} ¼ ∑_{a : a ⊕ b = xy} ω(E_a F_b)`. -/
noncomputable def kernelCell (ω : A →ₗ[ℝ] ℝ) (T : Bool → A) (B : Bool → A) (b : Bool) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, (1 / 4 : ℝ) *
    ∑ a : Bool, (if wins x y a b then ω (outc (T x) a * outc (B y) b) else 0)

/-- A cell in terms of the marginals and the correlations. -/
theorem kernelCell_eq (ω : A →ₗ[ℝ] ℝ) (hω1 : ω 1 = 1) (T B : Bool → A) (b : Bool) :
    kernelCell ω T B b = 1 / 4 + 1 / 8 * sgn b * (ω (B false) + ω (B true)) +
      1 / 8 * sgn b * ω (T false) +
      1 / 16 * (ω (T false * B false) + ω (T false * B true) + ω (T true * B false) -
        ω (T true * B true)) := by
  cases b <;> simp [kernelCell, omega_outc, hω1, wins, sgn] <;> ring

/-- One signal's term of the operator `J_K`: `A_0z (2 k_z B₊ + 4 d_z) + 2 k_z A_1z B₋`, with
`B± = B₀ ± B₁`. -/
noncomputable def kernelBiasTerm (K : Bool → Z → ℝ) (Aop : Bool → Z → A) (B : Bool → A) (z : Z) :
    A :=
  Aop false z * ((2 * kerMean K z) • (B false + B true) + algebraMap ℝ A (4 * kerDiff K z)) +
    (2 * kerMean K z) • (Aop true z * (B false - B true))

/-- A linear functional on one signal's term of `J_K`. -/
theorem omega_kernelBiasTerm (ω : A →ₗ[ℝ] ℝ) (K : Bool → Z → ℝ)
    (Aop : Bool → Z → A) (B : Bool → A) (z : Z) :
    ω (kernelBiasTerm K Aop B z) =
      2 * kerMean K z * (ω (Aop false z * B false) + ω (Aop false z * B true)) +
        4 * kerDiff K z * ω (Aop false z) +
        2 * kerMean K z * (ω (Aop true z * B false) - ω (Aop true z * B true)) := by
  have hr : ∀ (T : A) (r : ℝ), ω (T * algebraMap ℝ A r) = r * ω T := by
    intro T r
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
  simp only [kernelBiasTerm, mul_add, mul_sub, mul_smul_comm, map_add, map_sub, map_smul,
    smul_eq_mul, smul_add, smul_sub, hr]

variable [Fintype Z]

/-- The winning probability is the sum over the signals and Bob's outcomes of the cells, weighted by
the kernel. -/
theorem stateWinProbK_eq_cells (ω : A →ₗ[ℝ] ℝ) (K : Bool → Z → ℝ) (Aop : Bool → Z → A)
    (B : Bool → A) :
    stateWinProbK ω K Aop B = ∑ z, ∑ b : Bool, K b z * kernelCell ω (fun x => Aop x z) B b := by
  simp only [stateWinProbK, kernelCell, Fintype.sum_bool, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => by ring

/-- The operator `J_K = ∑_z [A_0z (2 k_z B₊ + 4 d_z) + 2 k_z A_1z B₋]`: the team wins with
probability `1/2 + ω(J_K)/16`. -/
noncomputable def kernelBiasOp (K : Bool → Z → ℝ) (Aop : Bool → Z → A) (B : Bool → A) : A :=
  ∑ z, kernelBiasTerm K Aop B z

/-- **Theorem 10, the winning probability**: `Pr[win] = 1/2 + ω(J_K)/16`, for any kernel and any
normalized linear functional `ω`. -/
theorem stateWinProbK_eq (ω : A →ₗ[ℝ] ℝ) (hω1 : ω 1 = 1) {K : Bool → Z → ℝ} (hK : IsChannel K)
    (Aop : Bool → Z → A) (B : Bool → A) :
    stateWinProbK ω K Aop B = 1 / 2 + 1 / 16 * ω (kernelBiasOp K Aop B) := by
  have hterm : ∀ z, ∑ b : Bool, K b z * kernelCell ω (fun x => Aop x z) B b =
      kerMean K z / 2 + kerDiff K z / 4 * (ω (B false) + ω (B true)) +
        1 / 16 * ω (kernelBiasTerm K Aop B z) := by
    intro z
    rw [omega_kernelBiasTerm ω]
    simp only [Fintype.sum_bool, kernelCell_eq ω hω1, sgn_false, sgn_true, kerMean, kerDiff]
    ring
  have h1 : ∑ z, kerMean K z / 2 = 1 / 2 := by rw [← sum_div, kerMean_sum hK]
  have h2 : ∑ z, kerDiff K z / 4 * (ω (B false) + ω (B true)) = 0 := by
    rw [← sum_mul, ← sum_div, kerDiff_sum hK]; ring
  have h3 : ∑ z, 1 / 16 * ω (kernelBiasTerm K Aop B z) = 1 / 16 * ω (kernelBiasOp K Aop B) := by
    rw [kernelBiasOp, map_sum, mul_sum]
  rw [stateWinProbK_eq_cells, sum_congr rfl fun z _ => hterm z, sum_add_distrib, sum_add_distrib,
    h1, h2, h3]
  ring

end WinProb

/-! ### The upper bound for every kernel -/

section Upper

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {Z : Type*} [Fintype Z]

/-- `|a S + r| = f(S)` with `f(s) = |a s + r|` (continuous functional calculus). -/
theorem abs_eq_cfc_affine {S : A} (hS : IsSelfAdjoint S) (a r : ℝ) :
    CFC.abs (a • S + algebraMap ℝ A r) = cfc (fun s : ℝ => |a * s + r|) S := by
  have h1 : a • S + algebraMap ℝ A r = cfc (fun s : ℝ => a * s + r) S := by
    rw [cfc_add_const r (fun s => a * s) S, cfc_const_mul a (fun s => s) S, cfc_id' ℝ S]
  have hsa : IsSelfAdjoint (a • S + algebraMap ℝ A r) := by
    rw [h1]; exact cfc_predicate _ _
  rw [CFC.abs_eq_cfc_norm _ hsa, h1, ← cfc_comp' (fun s : ℝ => ‖s‖) (fun s : ℝ => a * s + r) S]
  rfl

/-- `f_K(s) = ∑_z |2 k_z s + 4 d_z| + 2 √(4 − s²)`. -/
noncomputable def exactTestF (K : Bool → Z → ℝ) (s : ℝ) : ℝ :=
  ∑ z, |2 * kerMean K z * s + 4 * kerDiff K z| + 2 * Real.sqrt (4 - s ^ 2)

/-- **Theorem 10, the operator inequality**, for any kernel: if `M` bounds `f_K` on `[−2, 2]`, then
`J_K ≤ M` in the order of the C⋆-algebra. Alice's best reply is taken signal by signal, and the
signals are summed inside one function of the single operator `B₊ = B₀ + B₁`. -/
theorem kernelBiasOp_le {K : Bool → Z → ℝ} (hK : IsChannel K) {M : ℝ}
    (hM : ∀ s : ℝ, -2 ≤ s → s ≤ 2 → exactTestF K s ≤ M)
    (Aop : Bool → Z → A) (B : Bool → A) (hA : ∀ x z, IsMeas (Aop x z))
    (hB : ∀ y, IsMeas (B y)) (hcomm : ∀ x z y, Commute (Aop x z) (B y)) :
    kernelBiasOp K Aop B ≤ algebraMap ℝ A M := by
  set S := B false + B true with hSdef
  set D := B false - B true with hDdef
  have hS : IsSelfAdjoint S := (hB false).1.add (hB true).1
  have hD : IsSelfAdjoint D := (hB false).1.sub (hB true).1
  have habsD : CFC.abs D ≤ cfc (fun s : ℝ => Real.sqrt (4 - s * s)) S :=
    bob_abs_le (hB false) (hB true)
  have hspec : ∀ x ∈ spectrum ℝ S, -2 ≤ x ∧ x ≤ 2 := bob_spectrum (hB false) (hB true)
  -- the per-signal functions of S
  set φ : Z → ℝ → ℝ := fun z s => |2 * kerMean K z * s + 4 * kerDiff K z| with hφ
  have hφc : ∀ z, Continuous (φ z) := fun z => by simp only [hφ]; fun_prop
  have hk3 : Continuous (fun s : ℝ => Real.sqrt (4 - s * s)) := by fun_prop
  -- Alice's reply, signal by signal
  have hterm : ∀ z, kernelBiasTerm K Aop B z ≤ cfc (φ z) S + (2 * kerMean K z) • CFC.abs D := by
    intro z
    have hKz : IsSelfAdjoint ((2 * kerMean K z) • S + algebraMap ℝ A (4 * kerDiff K z)) :=
      ((IsSelfAdjoint.all (2 * kerMean K z)).smul hS).add (IsSelfAdjoint.algebraMap A (.all _))
    have cK : Commute (Aop false z) ((2 * kerMean K z) • S + algebraMap ℝ A (4 * kerDiff K z)) :=
      (((hcomm false z false).add_right (hcomm false z true)).smul_right _).add_right
        (Algebra.commute_algebraMap_right _ _)
    have cD : Commute (Aop true z) D := (hcomm true z false).sub_right (hcomm true z true)
    have t1 := mul_le_abs_of_commute (hA false z) hKz cK
    have t2 := mul_le_abs_of_commute (hA true z) hD cD
    rw [abs_eq_cfc_affine hS] at t1
    have hk : 0 ≤ 2 * kerMean K z := by have := kerMean_nonneg hK z; positivity
    exact add_le_add t1 (smul_le_smul_of_nonneg_left t2 hk)
  calc kernelBiasOp K Aop B
      = ∑ z, kernelBiasTerm K Aop B z := rfl
    _ ≤ ∑ z, (cfc (φ z) S + (2 * kerMean K z) • CFC.abs D) := sum_le_sum fun z _ => hterm z
    _ = ∑ z, cfc (φ z) S + (CFC.abs D + CFC.abs D) := by
        rw [sum_add_distrib, ← sum_smul, ← mul_sum, kerMean_sum hK, mul_one, two_smul]
    _ ≤ ∑ z, cfc (φ z) S + (cfc (fun s : ℝ => Real.sqrt (4 - s * s)) S +
          cfc (fun s : ℝ => Real.sqrt (4 - s * s)) S) :=
        add_le_add le_rfl (add_le_add habsD habsD)
    _ = cfc (fun s : ℝ => ∑ z, φ z s + (Real.sqrt (4 - s * s) + Real.sqrt (4 - s * s))) S := by
        have hsum : cfc (∑ z, φ z) S = cfc (fun s => ∑ z, φ z s) S := by
          congr 1; funext s; simp [Finset.sum_apply]
        rw [← cfc_sum_univ φ S (fun z => (hφc z).continuousOn), hsum,
          ← cfc_add (a := S) (fun s : ℝ => Real.sqrt (4 - s * s))
            (fun s : ℝ => Real.sqrt (4 - s * s)) hk3.continuousOn hk3.continuousOn,
          ← cfc_add (a := S) (fun s => ∑ z, φ z s)
            (fun s : ℝ => Real.sqrt (4 - s * s) + Real.sqrt (4 - s * s))
            (continuous_finsetSum _ fun z _ => hφc z).continuousOn (hk3.add hk3).continuousOn]
    _ ≤ algebraMap ℝ A M := by
        have k : Continuous
            (fun s : ℝ => ∑ z, φ z s + (Real.sqrt (4 - s * s) + Real.sqrt (4 - s * s))) :=
          (continuous_finsetSum _ fun z _ => hφc z).add (hk3.add hk3)
        apply cfc_le_algebraMap _ _ _ _ k.continuousOn hS
        intro x hx
        obtain ⟨a, b⟩ := hspec x hx
        change ∑ z, φ z x + (Real.sqrt (4 - x * x) + Real.sqrt (4 - x * x)) ≤ M
        have hb := hM x a b
        unfold exactTestF at hb
        rw [show x ^ 2 = x * x by ring] at hb
        simp only [hφ]
        linarith

/-- **Theorem 10, the upper bound for every action kernel and any state**: if `M` bounds `f_K` on
`[−2, 2]`, every strategy (any state on any unital C⋆-algebra, commuting two-outcome
measurements) wins with probability at most `1/2 + M/16`. -/
theorem exactTest_bound_of_le (ω : A →ₗ[ℝ] ℝ) (hω : ∀ T, 0 ≤ T → 0 ≤ ω T) (hω1 : ω 1 = 1)
    {K : Bool → Z → ℝ} (hK : IsChannel K) {M : ℝ}
    (hM : ∀ s : ℝ, -2 ≤ s → s ≤ 2 → exactTestF K s ≤ M)
    (Aop : Bool → Z → A) (B : Bool → A) (hA : ∀ x z, IsMeas (Aop x z))
    (hB : ∀ y, IsMeas (B y)) (hcomm : ∀ x z y, Commute (Aop x z) (B y)) :
    stateWinProbK ω K Aop B ≤ 1 / 2 + M / 16 := by
  have hle := kernelBiasOp_le hK hM Aop B hA hB hcomm
  have h := hω _ (sub_nonneg.2 hle)
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, hω1, smul_eq_mul, mul_one] at h
  rw [stateWinProbK_eq ω hω1 hK]
  linarith

end Upper

/-! ### Flip symmetry and the bracket -/

/-- `|a + b| + |a − b| = 2 max{|a|, |b|}`. -/
theorem abs_add_abs_sub_max (a b : ℝ) : |a + b| + |a - b| = 2 * max |a| |b| := by
  rcases abs_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases abs_cases (a + b) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases abs_cases (a - b) with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;>
    rcases max_cases |a| |b| with ⟨h9, h10⟩ | ⟨h9, h10⟩ <;> linarith

/-- `max C c = c + (C − c)⁺`. -/
theorem max_eq_add_pos (C c : ℝ) : max C c = c + max (C - c) 0 := by
  rcases le_total C c with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring

section Flip

variable {Z : Type*}

/-- The mean row of a flip-symmetric kernel is invariant under the flip. -/
theorem kerMean_flip {K : Bool → Z → ℝ} {σ : Z → Z} (h : FlipSymm K σ) (z : Z) :
    kerMean K (σ z) = kerMean K z := by
  unfold kerMean; rw [h.2 false z, h.2 true z]
  simp only [Bool.not_false, Bool.not_true]; ring

/-- The half difference of a flip-symmetric kernel changes sign under the flip. -/
theorem kerDiff_flip {K : Bool → Z → ℝ} {σ : Z → Z} (h : FlipSymm K σ) (z : Z) :
    kerDiff K (σ z) = -kerDiff K z := by
  unfold kerDiff; rw [h.2 false z, h.2 true z]
  simp only [Bool.not_false, Bool.not_true]; ring

variable [Fintype Z]

/-- The bracket `E max{C, Γ} + √(1 − C²)` of a kernel, with `E max{C, Γ} = ∑_z max{k_z C, |d_z|}`.
-/
noncomputable def valueBracket (K : Bool → Z → ℝ) (C : ℝ) : ℝ :=
  ∑ z, max (kerMean K z * C) |kerDiff K z| + Real.sqrt (1 - C ^ 2)

/-- For a flip-symmetric kernel, `∑_z |2 k_z s + 4 d_z| = 4 E max{|s|/2, Γ}`. -/
theorem flip_sum {K : Bool → Z → ℝ} (hK : IsChannel K) {σ : Z → Z} (h : FlipSymm K σ) (s : ℝ) :
    ∑ z, |2 * kerMean K z * s + 4 * kerDiff K z| =
      4 * ∑ z, max (kerMean K z * (|s| / 2)) |kerDiff K z| := by
  have hre : ∑ z, |2 * kerMean K z * s + 4 * kerDiff K z| =
      ∑ z, |2 * kerMean K z * s - 4 * kerDiff K z| := by
    refine Fintype.sum_equiv (h.1.toPerm σ) _ _ fun z => ?_
    change _ = |2 * kerMean K (σ z) * s - 4 * kerDiff K (σ z)|
    rw [kerMean_flip h, kerDiff_flip h]; congr 1; ring
  have hz : ∀ z, |2 * kerMean K z * s + 4 * kerDiff K z| + |2 * kerMean K z * s - 4 * kerDiff K z| =
      8 * max (kerMean K z * (|s| / 2)) |kerDiff K z| := by
    intro z
    have hk := kerMean_nonneg hK z
    have e1 : |2 * kerMean K z * s| = 2 * kerMean K z * |s| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    have e2 : |4 * kerDiff K z| = 4 * |kerDiff K z| := by
      rw [abs_mul, abs_of_pos (by norm_num)]
    rw [abs_add_abs_sub_max, e1, e2]
    rcases max_cases (2 * kerMean K z * |s|) (4 * |kerDiff K z|) with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rcases max_cases (kerMean K z * (|s| / 2)) |kerDiff K z| with ⟨e', _⟩ | ⟨e', _⟩ <;>
      rw [e, e'] <;> linarith
  have h2 : ∑ z, |2 * kerMean K z * s + 4 * kerDiff K z| +
      ∑ z, |2 * kerMean K z * s - 4 * kerDiff K z| =
      8 * ∑ z, max (kerMean K z * (|s| / 2)) |kerDiff K z| := by
    rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun z _ => hz z
  rw [← hre] at h2; linarith

/-- For a flip-symmetric kernel, `f_K(s) = 4 [E max{|s|/2, Γ} + √(1 − s²/4)]`. -/
theorem exactTestF_flip {K : Bool → Z → ℝ} (hK : IsChannel K) {σ : Z → Z} (h : FlipSymm K σ)
    (s : ℝ) : exactTestF K s = 4 * valueBracket K (|s| / 2) := by
  unfold exactTestF valueBracket
  rw [flip_sum hK h, show s ^ 2 = s * s by ring, sqrt_four_sub]; ring

/-- The bracket is continuous in `C`. -/
theorem valueBracket_continuous (K : Bool → Z → ℝ) : Continuous (valueBracket K) := by
  change Continuous fun C : ℝ => ∑ z, max (kerMean K z * C) |kerDiff K z| + Real.sqrt (1 - C ^ 2)
  exact (continuous_finsetSum _ fun z _ =>
    (continuous_const.mul continuous_id).max continuous_const).add
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))

/-- The bracket has a maximizer on `[0, 1]`: it is continuous on a compact interval. -/
theorem valueBracket_max_exists (K : Bool → Z → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ 1 ∧ ∀ C' : ℝ, 0 ≤ C' → C' ≤ 1 → valueBracket K C' ≤ valueBracket K C := by
  obtain ⟨C, hC, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one)
    (valueBracket_continuous K).continuousOn
  exact ⟨C, hC.1, hC.2, fun C' h0 h1 => isMaxOn_iff.1 hmax C' ⟨h0, h1⟩⟩

/-- **Theorem 10, the upper bound for a flip-symmetric kernel and any state**: if `M` bounds the
bracket `E max{C, Γ} + √(1 − C²)` on `[0, 1]`, every strategy (any state on any unital
C⋆-algebra, commuting two-outcome measurements, Alice's depending on the signal) wins with
probability at most `1/2 + M/4`. -/
theorem exactTest_bound_of_flip {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ω : A →ₗ[ℝ] ℝ) (hω : ∀ T, 0 ≤ T → 0 ≤ ω T) (hω1 : ω 1 = 1)
    {K : Bool → Z → ℝ} (hK : IsChannel K) {σ : Z → Z} (hσ : FlipSymm K σ) {M : ℝ}
    (hM : ∀ C : ℝ, 0 ≤ C → C ≤ 1 → valueBracket K C ≤ M)
    (Aop : Bool → Z → A) (B : Bool → A) (hA : ∀ x z, IsMeas (Aop x z))
    (hB : ∀ y, IsMeas (B y)) (hcomm : ∀ x z y, Commute (Aop x z) (B y)) :
    stateWinProbK ω K Aop B ≤ 1 / 2 + M / 4 := by
  refine (exactTest_bound_of_le ω hω hω1 hK (M := 4 * M) (fun s hs1 hs2 => ?_) Aop B hA hB
    hcomm).trans (le_of_eq (by ring))
  rw [exactTestF_flip hK hσ]
  have hx2 : |s| ≤ 2 := abs_le.2 ⟨hs1, hs2⟩
  have hb := hM (|s| / 2) (by positivity) (by linarith)
  linarith

end Flip

/-! ### One Bell pair reaches the bracket, for every kernel -/

/-- Bob's measurements in Theorem 10: `C Z ± √(1 − C²) X`, the paper's `cos(φ/2) Z ± sin(φ/2) X`. -/
noncomputable def exactTestBob (C : ℝ) (y : Bool) : Q2 →L[ℂ] Q2 :=
  bobObs C (sgn y * Real.sqrt (1 - C ^ 2))

/-- Bob's measurements in Theorem 10 are ±1 observables, for `0 ≤ C ≤ 1`. -/
theorem exactTestBob_isObservable {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (y : Bool) :
    IsObservable (exactTestBob C y) := by
  apply bobObs_isObservable
  have hS := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - C ^ 2 by nlinarith)
  have hsg : sgn y ^ 2 = 1 := by cases y <;> simp [sgn]
  rw [mul_pow, hsg, one_mul, hS]; ring

/-- Bob's measurements in Theorem 10 act on his qubit only. -/
theorem onBob_exactTestBob (C : ℝ) (y : Bool) : OnBob (exactTestBob C y) := onBob_bobObs _ _

section Bell

variable {Z : Type*}

/-- Alice's measurements in Theorem 10: `X` when `x = 1`; when `x = 0`, if the confidence exceeds
`C` (`|d_z| > k_z C`) she answers the more likely value of `b` (the scalar observable `sgn(d_z) I`),
and otherwise she measures `Z`. -/
noncomputable def kernelAlice (K : Bool → Z → ℝ) (C : ℝ) (x : Bool) (z : Z) : Q2 →L[ℂ] Q2 :=
  if x then aliceObs 0 1
  else if kerMean K z * C < |kerDiff K z| then
    algebraMap ℝ (Q2 →L[ℂ] Q2) (if 0 ≤ kerDiff K z then 1 else -1)
  else aliceObs 1 0

/-- Alice's measurements in Theorem 10 are two-outcome measurements. -/
theorem kernelAlice_isMeas (K : Bool → Z → ℝ) (C : ℝ) (x : Bool) (z : Z) :
    IsMeas (kernelAlice K C x z) := by
  apply isMeas_of_isObservable
  unfold kernelAlice
  cases x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact ⟨IsSelfAdjoint.algebraMap _ (.all _), by rw [← map_mul]; simp⟩
    · exact ⟨IsSelfAdjoint.algebraMap _ (.all _), by rw [← map_mul]; simp⟩
    · exact aliceObs_isObservable (by norm_num)
  · exact aliceObs_isObservable (by norm_num)

/-- Alice's measurements in Theorem 10 commute with Bob's. -/
theorem kernelAlice_commute (K : Bool → Z → ℝ) (C : ℝ) (x : Bool) (z : Z) (y : Bool) :
    Commute (kernelAlice K C x z) (exactTestBob C y) := by
  unfold kernelAlice exactTestBob
  cases x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact Algebra.commute_algebraMap_left _ _
    · exact Algebra.commute_algebraMap_left _ _
    · exact aliceObs_commute_bobObs _ _ _ _
  · exact aliceObs_commute_bobObs _ _ _ _

/-- Alice's measurements in Theorem 10 act on her qubit only. -/
theorem onAlice_kernelAlice (K : Bool → Z → ℝ) (C : ℝ) (x : Bool) (z : Z) :
    OnAlice (kernelAlice K C x z) := by
  unfold kernelAlice
  split_ifs <;> first | exact onAlice_aliceObs _ _ | exact onAlice_algebraMap _

/-- The Bell-pair strategy of Theorem 10 is admissible for `0 ≤ C ≤ 1`: the Bell state is a state,
Alice's and Bob's operators are two-outcome measurements, and Alice's commute with Bob's. -/
theorem kernelStrategy_admissible (K : Bool → Z → ℝ) {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ 1) :
    (∀ T : Q2 →L[ℂ] Q2, 0 ≤ T → 0 ≤ bellω T) ∧ bellω 1 = 1 ∧
      (∀ x z, IsMeas (kernelAlice K C x z)) ∧ (∀ y, IsMeas (exactTestBob C y)) ∧
      ∀ x z y, Commute (kernelAlice K C x z) (exactTestBob C y) :=
  ⟨bellω_nonneg, bellω_one, kernelAlice_isMeas K C,
    fun y => isMeas_of_isObservable (exactTestBob_isObservable hC0 hC1 y), kernelAlice_commute K C⟩

/-- The Bell-pair value of one signal's term of `J_K`: `4 max{k_z C, |d_z|} + 4 k_z √(1 − C²)`. -/
theorem bellω_kernelBiasTerm (K : Bool → Z → ℝ) (C : ℝ) (z : Z) :
    bellω (kernelBiasTerm K (kernelAlice K C) (exactTestBob C) z) =
      4 * max (kerMean K z * C) |kerDiff K z| + 4 * kerMean K z * Real.sqrt (1 - C ^ 2) := by
  rw [omega_kernelBiasTerm bellω]
  have h1 : kernelAlice K C true z = aliceObs 0 1 := by simp [kernelAlice]
  rw [h1]
  by_cases hc : kerMean K z * C < |kerDiff K z|
  · rw [max_eq_right hc.le]
    by_cases hd : 0 ≤ kerDiff K z
    · have h0 : kernelAlice K C false z = algebraMap ℝ (Q2 →L[ℂ] Q2) 1 := by
        simp [kernelAlice, hc, hd]
      rw [h0, abs_of_nonneg hd]
      simp only [exactTestBob, bellω_alg_mul_bob, bellω_alg, bellω_corr, sgn_false, sgn_true]
      ring
    · have h0 : kernelAlice K C false z = algebraMap ℝ (Q2 →L[ℂ] Q2) (-1) := by
        simp [kernelAlice, hc, hd]
      rw [h0, abs_of_neg (not_le.1 hd)]
      simp only [exactTestBob, bellω_alg_mul_bob, bellω_alg, bellω_corr, sgn_false, sgn_true]
      ring
  · have h0 : kernelAlice K C false z = aliceObs 1 0 := by simp [kernelAlice, hc]
    rw [h0, max_eq_left (not_lt.1 hc)]
    simp only [exactTestBob, bellω_corr, bellω_alice, sgn_false, sgn_true]
    ring

variable [Fintype Z]

/-- **Theorem 10, one Bell pair**: for every action kernel and every `C`, with Bob measuring
`C Z ± √(1 − C²) X` and Alice as in `kernelAlice`, the team wins with probability
`1/2 + ¼ [E max{C, Γ} + √(1 − C²)]`. -/
theorem exactTest_bell_value {K : Bool → Z → ℝ} (hK : IsChannel K) (C : ℝ) :
    stateWinProbK bellω K (kernelAlice K C) (exactTestBob C) =
      1 / 2 + 1 / 4 * valueBracket K C := by
  have h1 : ∑ z, 4 * kerMean K z * Real.sqrt (1 - C ^ 2) = 4 * Real.sqrt (1 - C ^ 2) := by
    rw [← sum_mul, ← mul_sum, kerMean_sum hK]; ring
  rw [stateWinProbK_eq bellω bellω_one hK, kernelBiasOp, map_sum,
    sum_congr rfl fun z _ => bellω_kernelBiasTerm K C z, sum_add_distrib, h1, ← mul_sum,
    valueBracket]
  ring

end Bell

/-! ### The value and the test -/

section Main

variable {Z : Type*} [Fintype Z]

/-- For any kernel and every `C`, the bracket form of the value is the value alone `(1 + p̄)/2`
plus a quarter of the gain bracket:
`1/2 + ¼ [E max{C, Γ} + √(1 − C²)] = (1 + p̄)/2 + ¼ [E (C − Γ)⁺ − (1 − √(1 − C²))]`, with
`p̄ = (1 + η(K))/2`. -/
theorem valueBracket_eq_gainBracket (K : Bool → Z → ℝ) (C : ℝ) :
    1 / 2 + 1 / 4 * valueBracket K C = (1 + (1 + kerEta K) / 2) / 2 + 1 / 4 * gainBracket K C := by
  have h : ∀ z, max (kerMean K z * C) |kerDiff K z| =
      |kerDiff K z| + max (kerMean K z * C - |kerDiff K z|) 0 := fun z => max_eq_add_pos _ _
  unfold valueBracket kerEta gainBracket
  rw [sum_congr rfl fun z _ => h z, sum_add_distrib]; ring

/-- At `C = 0` the gain bracket is `0`. -/
theorem gainBracket_zero (K : Bool → Z → ℝ) : gainBracket K 0 = 0 := by
  unfold gainBracket
  have : ∀ z, max (kerMean K z * 0 - |kerDiff K z|) 0 = 0 := fun z =>
    max_eq_right (by have := abs_nonneg (kerDiff K z); linarith)
  rw [sum_congr rfl fun z _ => this z]; simp

/-- The gain bracket has a maximizer on `[0, 1]`. -/
theorem gainBracket_max_exists (K : Bool → Z → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ 1 ∧ ∀ C' : ℝ, 0 ≤ C' → C' ≤ 1 → gainBracket K C' ≤ gainBracket K C := by
  obtain ⟨C, hC0, hC1, hmax⟩ := valueBracket_max_exists K
  refine ⟨C, hC0, hC1, fun C' h0 h1 => ?_⟩
  have := hmax C' h0 h1
  have := valueBracket_eq_gainBracket K C'
  have := valueBracket_eq_gainBracket K C
  linarith

/-- **Theorem 10, the upper bound**: for a flip-symmetric kernel and a maximizer `C ∈ [0, 1]` of
the gain bracket, every strategy (any state on any unital C⋆-algebra, commuting two-outcome
measurements, Alice's depending on the signal) wins with probability at most
`(1 + p̄)/2 + ¼ [E (C − Γ)⁺ − (1 − √(1 − C²))]`. -/
theorem exactTest_bound {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ω : A →ₗ[ℝ] ℝ) (hω : ∀ T, 0 ≤ T → 0 ≤ ω T) (hω1 : ω 1 = 1)
    {K : Bool → Z → ℝ} (hK : IsChannel K) {σ : Z → Z} (hσ : FlipSymm K σ) {C : ℝ}
    (hmax : ∀ C' : ℝ, 0 ≤ C' → C' ≤ 1 → gainBracket K C' ≤ gainBracket K C)
    (Aop : Bool → Z → A) (B : Bool → A) (hA : ∀ x z, IsMeas (Aop x z))
    (hB : ∀ y, IsMeas (B y)) (hcomm : ∀ x z y, Commute (Aop x z) (B y)) :
    stateWinProbK ω K Aop B ≤ (1 + (1 + kerEta K) / 2) / 2 + 1 / 4 * gainBracket K C := by
  have hM : ∀ C' : ℝ, 0 ≤ C' → C' ≤ 1 → valueBracket K C' ≤ valueBracket K C :=
    fun C' h0 h1 => by
      have := hmax C' h0 h1
      have := valueBracket_eq_gainBracket K C'
      have := valueBracket_eq_gainBracket K C
      linarith
  have := exactTest_bound_of_flip ω hω hω1 hK hσ hM Aop B hA hB hcomm
  have := valueBracket_eq_gainBracket K C
  linarith

/-- The bound of Theorem 10 is nonnegative (so it also bounds an average over shared coins). -/
theorem exactTest_bound_nonneg (K : Bool → Z → ℝ) {C : ℝ}
    (hmax : ∀ C' : ℝ, 0 ≤ C' → C' ≤ 1 → gainBracket K C' ≤ gainBracket K C) :
    0 ≤ (1 + (1 + kerEta K) / 2) / 2 + 1 / 4 * gainBracket K C := by
  have h0 := hmax 0 le_rfl zero_le_one
  rw [gainBracket_zero] at h0
  have := kerEta_nonneg K
  linarith

/-- **Theorem 10, the value is reached**: for every kernel and every `C`, the Bell-pair strategy
at `C` wins with probability `(1 + p̄)/2 + ¼ [E (C − Γ)⁺ − (1 − √(1 − C²))]`. -/
theorem exactTest_bell_value_gain {K : Bool → Z → ℝ} (hK : IsChannel K) (C : ℝ) :
    stateWinProbK bellω K (kernelAlice K C) (exactTestBob C) =
      (1 + (1 + kerEta K) / 2) / 2 + 1 / 4 * gainBracket K C := by
  rw [exactTest_bell_value hK C, valueBracket_eq_gainBracket]

/-- **Theorem 10, the test is sufficient**, for every kernel: if
`E (C − Γ)⁺ > 1 − √(1 − C²)` at some `C`, the Bell-pair strategy at `C` wins with probability
above the value of the predictor alone, `(1 + p̄)/2`. -/
theorem exactTest_sufficient {K : Bool → Z → ℝ} (hK : IsChannel K) {C : ℝ}
    (hC : 1 - Real.sqrt (1 - C ^ 2) < ∑ z, max (kerMean K z * C - |kerDiff K z|) 0) :
    (1 + (1 + kerEta K) / 2) / 2 < stateWinProbK bellω K (kernelAlice K C) (exactTestBob C) := by
  rw [exactTest_bell_value_gain hK C]
  unfold gainBracket
  linarith

/-- **Theorem 10, the test is necessary**, for a flip-symmetric kernel: if some strategy, with any
state on any unital C⋆-algebra, wins with probability above the value of the predictor alone,
`(1 + p̄)/2`, then `E (C − Γ)⁺ > 1 − √(1 − C²)` for some `C ∈ (0, 1]`. -/
theorem exactTest_necessary {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ω : A →ₗ[ℝ] ℝ) (hω : ∀ T, 0 ≤ T → 0 ≤ ω T) (hω1 : ω 1 = 1)
    {K : Bool → Z → ℝ} (hK : IsChannel K) {σ : Z → Z} (hσ : FlipSymm K σ)
    (Aop : Bool → Z → A) (B : Bool → A) (hA : ∀ x z, IsMeas (Aop x z))
    (hB : ∀ y, IsMeas (B y)) (hcomm : ∀ x z y, Commute (Aop x z) (B y))
    (hgain : (1 + (1 + kerEta K) / 2) / 2 < stateWinProbK ω K Aop B) :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧
      1 - Real.sqrt (1 - C ^ 2) < ∑ z, max (kerMean K z * C - |kerDiff K z|) 0 := by
  obtain ⟨C, hC0, hC1, hmax⟩ := gainBracket_max_exists K
  have hb := exactTest_bound ω hω hω1 hK hσ hmax Aop B hA hB hcomm
  have hpos : 0 < gainBracket K C := by linarith
  rcases hC0.eq_or_lt with h0 | h0
  · rw [← h0, gainBracket_zero] at hpos; exact absurd hpos (lt_irrefl _)
  · exact ⟨C, h0, hC1, by unfold gainBracket at hpos; linarith⟩

end Main

end QubitsOrAIPredictor
