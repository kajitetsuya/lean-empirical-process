/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLVectorVariance
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Double/debiased machine learning: the matrix-studentized limit

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

Theorem 3.2 (p. C27) states that the variance estimator `σ̂²` "can replace `σ²` in the statement
of Theorem 3.1", i.e. `√N σ̂⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)` for a suitable choice of the square root
`σ̂` of `σ̂²`, here the continuous positive semidefinite root `σ̂ = (σ̂²)^{1/2}`
(Mathlib's `CFC.sqrt` for the order on real symmetric matrices), whose continuity on the cone of
positive semidefinite matrices is Mathlib's `CFC.continuousOn_sqrt` (isometric continuous
functional calculus for the operator norm).

## Main statements

* `tendstoInDistribution_sqrt_inv_studentized_of_vecJacobian_expansion`,
  `tendstoInDistribution_sqrt_inv_studentized_dml2`,
  `tendstoInDistribution_sqrt_inv_studentized_dml1`: **Theorem 3.2, second assertion, matrix
  form**: `√N ((σ̂²)^{1/2})⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)` for DML2 and DML1, along an arbitrary
  sequence of laws, under the hypotheses of the vector Theorem 3.1 (`VecCLTAssumptions`).
* `posSemidef_dmlVarianceEstVec`: `σ̂²` is positive semidefinite for every sample.
* `tendstoInMeasure_apply_sub_of_continuousWithinAt`: the plug-in principle for a map
  continuous (within a set containing the estimates) at the points of a compact set containing
  the targets.
* `continuousWithinAt_inv_sqrt`: `A ↦ (A^{1/2})⁻¹` is continuous within the positive
  semidefinite cone at every positive definite `A`.
* Non-vacuity: `tendstoInDistribution_sqrt_inv_studentized_signLawPi` (independent two-point
  coordinates, `E ψψ′ = I_d`).

## Deviations from the paper

* The square root is fixed to be the positive semidefinite one. The paper leaves it unspecified,
  but the statement depends on the choice: replacing `σ̂` by `σ̂ Q̂` with an orthogonal `Q̂` that
  depends on the data can change the limit law. Any continuous function of `σ̂²` that is a square
  root, such as this one or the Cholesky factor, works.
* `(·)⁻¹` is the matrix inverse, which is `0` for singular matrices; `σ̂²` is positive definite
  with probability tending to one, so this convention does not affect the limit.
* The `o_P(1)` form of Theorem 3.2 is used (`tendstoInMeasure_dmlVarianceEstVec_sub`); the rate
  `O_P(ϱ_N)` of the second assertion is not formalized.
* As in the vector Theorem 3.1, the paper's eigenvalue conditions enter through
  `VecCLTAssumptions` (with `c₀/√d` in place of `c₀`); the eigenvalues of `σ²` are bounded below
  by `c₀ / (d² (1 + c₁^q))` (`VecCLTAssumptions.mul_dotProduct_le_dmlVarianceVec`), not by the
  paper's `c₀ / c₁²`.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal MatrixOrder

/-! ### The positive semidefinite square root of a real matrix -/

section MatrixSqrt

variable {d : ℕ}

/-- The positive semidefinite square root is continuous on the positive semidefinite cone. -/
theorem continuousOn_sqrt_matrix :
    ContinuousOn (CFC.sqrt : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
      {A | 0 ≤ A} := by
  open scoped Matrix.Norms.L2Operator in exact CFC.continuousOn_sqrt

theorem measurable_sqrt_matrix :
    Measurable (CFC.sqrt : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  open scoped Matrix.Norms.L2Operator in exact CFC.measurable_sqrt

theorem posSemidef_sqrt_matrix (A : Matrix (Fin d) (Fin d) ℝ) : (CFC.sqrt A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)

theorem transpose_sqrt_matrix (A : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  have h := (posSemidef_sqrt_matrix A).isHermitian
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.eq

/-- `A^{1/2} (A^{1/2})′ = A` for positive semidefinite `A`. -/
theorem sqrt_mul_transpose_sqrt_matrix {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    CFC.sqrt A * (CFC.sqrt A)ᵀ = A := by
  rw [transpose_sqrt_matrix]
  exact CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.2 hA)

theorem isUnit_det_sqrt_matrix {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A).det := by
  have h := congrArg Matrix.det
    (CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.2 hA.posSemidef))
  rw [det_mul] at h
  have hpos := hA.det_pos
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h0, zero_mul] at h
  linarith

/-- `B ↦ (B^{1/2})⁻¹` is continuous within the positive semidefinite cone at positive definite
matrices. -/
theorem continuousWithinAt_inv_sqrt {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ContinuousWithinAt (fun B : Matrix (Fin d) (Fin d) ℝ => (CFC.sqrt B)⁻¹) {B | 0 ≤ B} A := by
  have h1 : ContinuousAt Inv.inv (CFC.sqrt A) := by
    refine continuousAt_matrix_inv _ ?_
    have hne : (CFC.sqrt A).det ≠ 0 := (isUnit_det_sqrt_matrix hA).ne_zero
    simp only [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hne
  exact h1.comp_continuousWithinAt
    (continuousOn_sqrt_matrix A (Matrix.nonneg_iff_posSemidef.2 hA.posSemidef))

/-- Symmetric matrices with `λ v′v ≤ v′Av`, `λ > 0`, are positive definite. -/
theorem posDef_of_mul_dotProduct_le {A : Matrix (Fin d) (Fin d) ℝ} (hsymm : Aᵀ = A) {c : ℝ}
    (hc : 0 < c) (hA : ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) : A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · simpa [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsymm
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have hxx : 0 < x ⬝ᵥ x := by
      have : x i * x i ≤ x ⬝ᵥ x := by
        simp only [dotProduct]
        exact Finset.single_le_sum (f := fun j => x j * x j)
          (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
      have hpos : 0 < x i * x i := mul_self_pos.2 hi
      linarith
    simpa using lt_of_lt_of_le (mul_pos hc hxx) (hA x)

/-- `B A B′` is positive semidefinite for positive semidefinite `A`. -/
theorem posSemidef_mul_mul_transpose {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (B : Matrix (Fin d) (Fin d) ℝ) : (B * A * Bᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same B

end MatrixSqrt

/-! ### The plug-in principle on a compact set -/

section PlugIn

/-- **Uniform continuity at a compact set** (Lebesgue number lemma): if `f` is continuous within
`S` at every point of a compact `C ⊆ S`, then for every `ε > 0` there is `η > 0` with
`dist (f b) (f x) < ε` whenever `x ∈ C`, `b ∈ S` and `dist b x < η`. -/
theorem exists_forall_dist_lt_of_continuousWithinAt {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {f : α → β} {S C : Set α} (hC : IsCompact C) (hCS : C ⊆ S)
    (hf : ∀ a ∈ C, ContinuousWithinAt f S a) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ C, ∀ b ∈ S, dist b x < η → dist (f b) (f x) < ε := by
  have h : ∀ a ∈ C, ∃ η > 0, ∀ b ∈ S, dist b a < η → dist (f b) (f a) < ε / 2 :=
    fun a ha => Metric.continuousWithinAt_iff.1 (hf a ha) _ (half_pos hε)
  choose! η hη hηf using h
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric hC
    (c := fun a : C => Metric.ball (a : α) (η a)) (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hη x hx)⟩)
  refine ⟨δ, hδ, fun x hx b hb hbx => ?_⟩
  obtain ⟨a, ha⟩ := hcov x hx
  have hb' : dist b a < η a := ha (Metric.mem_ball.2 hbx)
  have hx' : dist x a < η a := ha (Metric.mem_ball_self hδ)
  calc dist (f b) (f x) ≤ dist (f b) (f a) + dist (f x) (f a) := dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hηf a a.2 b hb hb') (hηf a a.2 x (hCS hx) hx')
    _ = ε := add_halves ε

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open scoped Matrix.Norms.Elementwise in
/-- **The plug-in principle** (entrywise convergence in probability): let `f` be continuous
within `S` at every point of a compact `C ⊆ S`, let the deterministic `Aₙ` lie in `C` and the
random `Bₙ` in `S`, with `Bₙ − Aₙ → 0` in probability entrywise. Then
`f(Bₙ) − f(Aₙ) → 0` in probability entrywise. -/
theorem tendstoInMeasure_apply_sub_of_continuousWithinAt
    {f : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {S C : Set (Matrix (Fin d) (Fin d) ℝ)} (hC : IsCompact C) (hCS : C ⊆ S)
    (hf : ∀ a ∈ C, ContinuousWithinAt f S a) {A : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ n, A n ∈ C) {B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} (hB : ∀ n ω, B n ω ∈ S)
    (hBA : ∀ i j, TendstoInMeasure μ (fun n ω => B n ω i j - A n i j) atTop 0) (i j : Fin d) :
    TendstoInMeasure μ (fun n ω => f (B n ω) i j - f (A n) i j) atTop 0 := by
  rw [tendstoInMeasure_zero_iff_abs]
  intro ε hε
  obtain ⟨η, hη, hu⟩ := exists_forall_dist_lt_of_continuousWithinAt hC hCS hf hε
  have hsum : Tendsto (fun n => ∑ p : Fin d × Fin d,
      μ {ω | η ≤ |B n ω p.1 p.2 - A n p.1 p.2|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun (p : Fin d × Fin d) _ =>
      (tendstoInMeasure_zero_iff_abs.1 (hBA p.1 p.2)) η hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le μ _)
  intro ω hω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  have hdist : dist (B n ω) (A n) < η := by
    rw [dist_eq_norm]
    refine (Matrix.norm_lt_iff hη).2 fun i' j' => ?_
    rw [Matrix.sub_apply, Real.norm_eq_abs]
    exact hcon (i', j')
  have h2 := hu (A n) (hA n) (B n ω) (hB n ω) hdist
  rw [dist_eq_norm] at h2
  have h3 := Matrix.norm_entry_le_entrywise_sup_norm (f (B n ω) - f (A n)) (i := i) (j := j)
  rw [Matrix.sub_apply, Real.norm_eq_abs] at h3
  linarith

end PlugIn

/-! ### The variance matrices -/

section VarianceMatrices

variable {d : ℕ} {𝒲 𝒵 : Type*}

/-- The variance estimator `σ̂² = Ĵ₀⁻¹ Ω̂ (Ĵ₀⁻¹)′` is positive semidefinite for every sample:
`Ω̂ = K⁻¹ ∑ₖ n⁻¹ ∑_{i ∈ I_k} ψ̂ᵢ ψ̂ᵢ′`. -/
theorem posSemidef_dmlVarianceEstVec {K n : ℕ} (ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ)
    (ψb : 𝒵 → 𝒲 → Fin d → ℝ) (y : Fin K × Fin n → 𝒲) (z : Fin K → 𝒵) (θ : Fin d → ℝ) :
    (dmlVarianceEstVec ψa ψb y z θ).PosSemidef := by
  set ψ : Fin K → Fin n → Fin d → ℝ := fun k i => vecScore ψa ψb θ (z k) (y (k, i)) with hψ
  have hΩ : dmlScoreCovEstVec ψa ψb y z θ =
      ∑ k, ∑ i, ((K : ℝ)⁻¹ * (n : ℝ)⁻¹) • vecMulVec (ψ k i) (ψ k i) := by
    ext a b
    simp only [dmlScoreCovEstVec, foldMean, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, Finset.mul_sum, hψ]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hpsd : (dmlScoreCovEstVec ψa ψb y z θ).PosSemidef := by
    rw [hΩ]
    refine posSemidef_sum _ fun k _ => posSemidef_sum _ fun i _ => ?_
    have h := posSemidef_vecMulVec_self_star (ψ k i)
    rw [star_trivial] at h
    exact h.smul (by positivity)
  exact posSemidef_mul_mul_transpose hpsd _

variable [MeasurableSpace 𝒲] [MeasurableSpace 𝒵] {P : ℕ → Measure 𝒲}
  [∀ n, IsProbabilityMeasure (P n)] {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ}
  {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵}
  {c₀ c₁ q : ℝ} {δ : ℕ → ℝ}

omit [MeasurableSpace 𝒵] [∀ n, IsProbabilityMeasure (P n)] in
theorem transpose_vecScoreCov (n : ℕ) :
    (vecScoreCov P ψa ψb θ₀ η₀ n)ᵀ = vecScoreCov P ψa ψb θ₀ η₀ n := by
  ext a b
  simp only [transpose_apply, vecScoreCov, mul_comm]

omit [MeasurableSpace 𝒵] [∀ n, IsProbabilityMeasure (P n)] in
theorem transpose_dmlVarianceVec (n : ℕ) :
    (dmlVarianceVec P ψa ψb θ₀ η₀ n)ᵀ = dmlVarianceVec P ψa ψb θ₀ η₀ n := by
  simp only [dmlVarianceVec, transpose_mul, transpose_transpose, transpose_vecScoreCov,
    Matrix.mul_assoc]

omit [∀ n, IsProbabilityMeasure (P n)] in
theorem VecCLTAssumptions.posSemidef_dmlVarianceVec
    (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) (n : ℕ) :
    (dmlVarianceVec P ψa ψb θ₀ η₀ n).PosSemidef := by
  have hΩ : (vecScoreCov P ψa ψb θ₀ η₀ n).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · simpa [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        transpose_vecScoreCov (P := P) (ψa := ψa) (ψb := ψb) (θ₀ := θ₀) (η₀ := η₀) n
    · have h1 := hA.variance_lower n x
      have h2 : 0 ≤ x ⬝ᵥ x := by
        simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have := mul_nonneg hA.c₀_pos.le h2
      simpa using this.trans h1
  exact posSemidef_mul_mul_transpose hΩ _

/-- The entries of `σ² = J₀⁻¹ Ωₙ (J₀⁻¹)′` are bounded by `d² c₀⁻² (1 + c₁^q)`. -/
theorem VecCLTAssumptions.abs_dmlVarianceVec_le
    (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) (n : ℕ) (a b : Fin d) :
    |dmlVarianceVec P ψa ψb θ₀ η₀ n a b| ≤ (d : ℝ) ^ 2 * (c₀⁻¹ * (1 + c₁ ^ q) * c₀⁻¹) := by
  have hc₀ := hA.c₀_pos
  have hJ : ∀ i l, |(vecJacobian P ψa η₀ n)⁻¹ i l| ≤ c₀⁻¹ := fun i l =>
    abs_inv_apply_le_of_le_norm_mulVec hc₀ (hA.jacobian_lower n) i l
  have hO := hA.toVecLinearScoreAssumptions.abs_vecScoreCov_le n
  simp only [dmlVarianceVec, mul_mul_transpose_apply]
  calc |∑ p, ∑ m, (vecJacobian P ψa η₀ n)⁻¹ a m * vecScoreCov P ψa ψb θ₀ η₀ n m p *
        (vecJacobian P ψa η₀ n)⁻¹ b p|
      ≤ ∑ p : Fin d, ∑ m : Fin d, c₀⁻¹ * (1 + c₁ ^ q) * c₀⁻¹ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [abs_mul, abs_mul]
        have h0 : 0 ≤ 1 + c₁ ^ q := (abs_nonneg _).trans (hO m p)
        exact mul_le_mul (mul_le_mul (hJ a m) (hO m p) (abs_nonneg _) (by positivity))
          (hJ b p) (abs_nonneg _) (by positivity)
    _ = (d : ℝ) ^ 2 * (c₀⁻¹ * (1 + c₁ ^ q) * c₀⁻¹) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **The variance matrices stay in a compact set of positive definite matrices**: under
`VecCLTAssumptions` there is a compact set `C` of positive definite matrices containing
every `σ²ₙ` (symmetry, the entry bound `abs_dmlVarianceVec_le` and the eigenvalue bound
`mul_dotProduct_le_dmlVarianceVec`). -/
theorem VecCLTAssumptions.exists_isCompact_dmlVarianceVec
    (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) :
    ∃ C : Set (Matrix (Fin d) (Fin d) ℝ), IsCompact C ∧ (∀ A ∈ C, A.PosDef) ∧
      ∀ n, dmlVarianceVec P ψa ψb θ₀ η₀ n ∈ C := by
  set R := (d : ℝ) ^ 2 * (c₀⁻¹ * (1 + c₁ ^ q) * c₀⁻¹) with hR
  set D := (d : ℝ) ^ 2 * (1 + c₁ ^ q) with hD
  set c := c₀ / (|D| + 1) with hc
  have hcpos : 0 < c := div_pos hA.c₀_pos (by positivity)
  set C : Set (Matrix (Fin d) (Fin d) ℝ) := {A | Aᵀ = A} ∩ {A | ∀ i j, A i j ∈ Set.Icc (-R) R} ∩
    {A | ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)} with hCdef
  refine ⟨C, ?_, ?_, fun n => ?_⟩
  · have hcube : IsCompact {A : Matrix (Fin d) (Fin d) ℝ | ∀ i j, A i j ∈ Set.Icc (-R) R} := by
      have h := isCompact_univ_pi (fun _ : Fin d =>
        isCompact_univ_pi (fun _ : Fin d => isCompact_Icc (a := -R) (b := R)))
      have hset : {A : Matrix (Fin d) (Fin d) ℝ | ∀ i j, A i j ∈ Set.Icc (-R) R} =
          Set.pi Set.univ fun _ : Fin d => Set.pi Set.univ fun _ : Fin d => Set.Icc (-R) R := by
        ext A
        exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ i) j (Set.mem_univ j)⟩
      rw [hset]
      exact h
    have hsymm : IsClosed {A : Matrix (Fin d) (Fin d) ℝ | Aᵀ = A} :=
      isClosed_eq continuous_id.matrix_transpose continuous_id
    have hquad : IsClosed {A : Matrix (Fin d) (Fin d) ℝ | ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const
        (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
    have h1 : IsCompact ({A : Matrix (Fin d) (Fin d) ℝ | Aᵀ = A} ∩
        {A | ∀ i j, A i j ∈ Set.Icc (-R) R}) := hcube.inter_left hsymm
    exact h1.inter_right hquad
  · rintro A ⟨⟨hs, -⟩, hq⟩
    exact posDef_of_mul_dotProduct_le hs hcpos hq
  · refine ⟨⟨transpose_dmlVarianceVec n, fun i j => abs_le.1 (hA.abs_dmlVarianceVec_le n i j)⟩,
      fun v => ?_⟩
    have h1 := hA.mul_dotProduct_le_dmlVarianceVec n v
    have h2 : 0 ≤ v ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ v) := by
      simpa using (hA.posSemidef_dmlVarianceVec n).dotProduct_mulVec_nonneg v
    have h3 : D * (v ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ v)) ≤
        (|D| + 1) * (v ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ v)) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) h2
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [h1, h3, mul_comm (|D| + 1) (v ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ v))]

end VarianceMatrices

/-! ### The matrix-studentized limit -/

section Studentized

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ} {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ}
  {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ} {δ : ℕ → ℝ}

/-- **Theorem 3.2, second assertion, matrix form** (p. C27), from the Jacobian-form expansion of
Theorem 3.1: under the cross-fitting scheme, `VecCLTAssumptions` and
`Pr(η̂_{0,k} ∉ T_N) → 0`, if `θ̃` is measurable and
`J₀ √N (θ̃ − θ₀) + N^{-1/2} ∑ᵢ ψ(Wᵢ; θ₀, η₀) → 0` in probability, then
`√N ((σ̂²)^{1/2})⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)`, where
`σ̂² = Ĵ₀⁻¹ K⁻¹ ∑ₖ E_{n,k}[ψ(W; θ̃, η̂_{0,k}) ψ(W; θ̃, η̂_{0,k})′] (Ĵ₀⁻¹)′` and `(·)^{1/2}` is the
positive semidefinite square root; `(·)⁻¹` is the matrix inverse, `0` for singular matrices
(`σ̂²` is positive definite with probability tending to one, so this convention does not affect
the limit). The proof combines the vector Theorem 3.1 for
`σₙ = (σ²ₙ)^{1/2}`, consistency of `σ̂²` (Theorem 3.2), continuity of `A ↦ (A^{1/2})⁻¹` on a
compact set of positive definite matrices containing all `σ²ₙ`, and Slutsky's lemma. -/
theorem tendstoInDistribution_sqrt_inv_studentized_of_vecJacobian_expansion (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n))
    (hw : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) atTop 0) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      WithLp.toLp 2 (Real.sqrt (K * n) • ((CFC.sqrt (dmlVarianceEstVec ψa ψb
        (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)))⁻¹ *ᵥ (θh n ω - θ₀ n))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  have hA' := hA.toVecLinearScoreAssumptions
  set Sig := dmlVarianceVec P ψa ψb θ₀ η₀ with hSig
  set Sh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω =>
    dmlVarianceEstVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) with hSh
  have hσ : ∀ n, CFC.sqrt (Sig n) * (CFC.sqrt (Sig n))ᵀ = Sig n := fun n =>
    sqrt_mul_transpose_sqrt_matrix (hA.posSemidef_dmlVarianceVec n)
  have hbase := tendstoInDistribution_of_vecJacobian_expansion hK hS hA hθm hw hσ
  have hcons : ∀ a b, TendstoInMeasure μ (fun n ω => Sh n ω a b - Sig n a b) atTop 0 :=
    tendstoInMeasure_dmlVarianceEstVec_sub hK hS hA' hA.two_lt_q hZT
      (tendstoInMeasure_sub_of_vecJacobian_expansion hK hS hA' hw)
  obtain ⟨C, hC, hCpd, hSigC⟩ := hA.exists_isCompact_dmlVarianceVec
  have hinv : ∀ i l, TendstoInMeasure μ (fun n ω =>
      (CFC.sqrt (Sh n ω))⁻¹ i l - (CFC.sqrt (Sig n))⁻¹ i l) atTop 0 :=
    tendstoInMeasure_apply_sub_of_continuousWithinAt
      (f := fun B => (CFC.sqrt B)⁻¹) (S := {B | 0 ≤ B}) hC
      (fun a ha => Matrix.nonneg_iff_posSemidef.2 (hCpd a ha).posSemidef)
      (fun a ha => continuousWithinAt_inv_sqrt (hCpd a ha)) hSigC
      (fun n ω => Matrix.nonneg_iff_posSemidef.2 (posSemidef_dmlVarianceEstVec _ _ _ _ _))
      hcons
  have hDb : ∀ l, IsBoundedInProbability μ
      (fun (n : ℕ) ω => Real.sqrt (K * n) * (θh n ω l - θ₀ n l)) :=
    isBoundedInProbability_sqrt_mul_sub_of_vecJacobian_expansion hS hA' hw
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id hbase ?_ fun n => ?_
  · refine tendstoInMeasure_euclidean_of_forall fun i => ?_
    have hsum : TendstoInMeasure μ (fun (n : ℕ) ω => ∑ l,
        Real.sqrt (K * n) * (θh n ω l - θ₀ n l) *
          ((CFC.sqrt (Sh n ω))⁻¹ i l - (CFC.sqrt (Sig n))⁻¹ i l)) atTop 0 :=
      tendstoInMeasure_zero_sum _ fun l _ =>
        tendstoInMeasure_zero_mul_of_isBoundedInProbability (hDb l) (hinv i l)
    refine hsum.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [Pi.sub_apply, PiLp.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      hSh, hSig]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  · have hShm : Measurable (Sh n) := Measurable.of_eval_matrix _ fun a b =>
      measurable_dmlVarianceEstVec_apply hA'.measurable_ψa hA'.measurable_ψb
        (hS.measurable_sample n) (hS.measurable_nuisance n) (hθm n) a b
    have hFm : ∀ i l, Measurable fun ω => (CFC.sqrt (Sh n ω))⁻¹ i l :=
      measurable_inv_apply_of_forall (M := fun ω => CFC.sqrt (Sh n ω))
        fun i l => (measurable_sqrt_matrix.comp hShm).eval_matrix
    refine ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)).aemeasurable
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Pi.sub_apply]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ => (hFm i l).mul
      (((measurable_pi_apply l).comp (hθm n)).sub measurable_const))

/-- **Theorem 3.2, second assertion, matrix form, DML2** (p. C27): under the hypotheses of the
vector Theorem 3.1 for DML2 (`tendstoInDistribution_dml2Vec`),
`√N ((σ̂²)^{1/2})⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)` (`(·)⁻¹` the matrix inverse, `0` for singular
matrices, which does not affect the limit). -/
theorem tendstoInDistribution_sqrt_inv_studentized_dml2 (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n)) {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML2EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n)
      (θh n ω)) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      WithLp.toLp 2 (Real.sqrt (K * n) • ((CFC.sqrt (dmlVarianceEstVec ψa ψb
        (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)))⁻¹ *ᵥ (θh n ω - θ₀ n))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) :=
  tendstoInDistribution_sqrt_inv_studentized_of_vecJacobian_expansion hK hS hA hZT hθm
    (tendstoInMeasure_vecJacobian_mulVec_dml2_add hK hS hA.toVecLinearScoreAssumptions hZT hε
      fun n ω hu => (hθ n ω).norm_le hu)

/-- **Theorem 3.2, second assertion, matrix form, DML1** (p. C27), for `θ̃ = K⁻¹ ∑ₖ θ̌ₖ` with
measurable fold estimates. -/
theorem tendstoInDistribution_sqrt_inv_studentized_dml1 (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θc : ℕ → Ω → Fin K → Fin d → ℝ} (hθm : ∀ n k, Measurable fun ω => θc n ω k)
    {ε : ℕ → ℝ} (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML1EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n)
      (θc n ω)) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      WithLp.toLp 2 (Real.sqrt (K * n) • ((CFC.sqrt (dmlVarianceEstVec ψa ψb
        (fun j => X n j ω) (fun k => Z n k ω) ((K : ℝ)⁻¹ • ∑ k, θc n ω k)))⁻¹ *ᵥ
          ((K : ℝ)⁻¹ • ∑ k, θc n ω k - θ₀ n))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) :=
  tendstoInDistribution_sqrt_inv_studentized_of_vecJacobian_expansion hK hS hA hZT
    (θh := fun n ω => (K : ℝ)⁻¹ • ∑ k, θc n ω k)
    (fun n => (Finset.measurable_sum Finset.univ (fun k _ => hθm n k)).const_smul
      ((K : ℝ)⁻¹))
    (tendstoInMeasure_vecJacobian_mulVec_dml1_add hK hS hA.toVecLinearScoreAssumptions hZT hε
      hθ)

end Studentized

/-! ### Non-vacuity -/

section Example

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Non-vacuity of the matrix-studentized limit**: for an i.i.d. array with `d` independent
two-point coordinates, the score `−θ + w` and the trivial nuisance, the DML2 estimator is the
sample mean `θ̃` and `√N ((σ̂²)^{1/2})⁻¹ θ̃ ⇝ N(0, I_d)`, with `σ̂²` the estimator of
Theorem 3.2 (`E ψψ′ = I_d`) and `(·)⁻¹` the matrix inverse (`0` for singular matrices, which
does not affect the limit). The nuisance is trivial, so the example does not exercise the
estimation of a nuisance. -/
theorem tendstoInDistribution_sqrt_inv_studentized_signLawPi {d : ℕ}
    {Y : ℕ × ℕ × ℕ → Ω → Fin d → ℝ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hlaw : ∀ i, μ.map (Y i) = signLawPi d) {K : ℕ} (hK : 0 < K) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      WithLp.toLp 2 (Real.sqrt (K * n) • ((CFC.sqrt (dmlVarianceEstVec
        (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w => w)
        (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ())
        (fun r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)))⁻¹ *ᵥ
          fun r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  have h := tendstoInDistribution_sqrt_inv_studentized_dml2 hK
    (crossFitSample_of_iid hY hind hlaw K) (vecCLTAssumptions_signLawPi d) (fun k => by simp)
    (θh := fun n ω r => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)
    (fun n => measurable_pi_iff.2 fun r => measurable_const.mul (Finset.measurable_sum Finset.univ
      fun k : Fin K => fun _ => measurable_const.mul (Finset.measurable_sum Finset.univ
        fun i : Fin n => fun _ => (measurable_pi_apply r).comp (hY (n, k, i)))))
    (ε := fun _ => 0) (by simp) (fun n ω => isDML2EstimateVec_signLawPi_mean hK n ω)
  simpa using h

end Example

end EmpiricalProcess.DoubleML
