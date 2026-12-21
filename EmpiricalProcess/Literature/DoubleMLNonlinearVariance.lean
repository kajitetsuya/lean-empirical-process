/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLNonlinearDML2
import EmpiricalProcess.Literature.DoubleMLStudentized

/-!
# Double/debiased machine learning with a non-linear score: the variance estimator

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

Theorem 3.3 (p. C29) ends: "`σ²` can be replaced by a consistent estimator `σ̂²`, obeying
`σ̂² = σ² + o_P(ϱ_N)` … Furthermore, Corollaries 3.1 and 3.2 continue to hold". For non-linear
scores the paper does not specify `σ̂²` (for linear scores it is the estimator of Theorem 3.2,
`EmpiricalProcess.Literature.DoubleMLVectorVariance`); the variance part of Theorem 3.3 is
therefore a statement about an arbitrary estimator `σ̂²` with `σ̂² − σ² → 0` entrywise in
probability. This file proves it, for the DML1 and DML2 estimators, in three forms:
studentized limits of `ℓ′θ̃`, the confidence interval of Corollary 3.1 for `ℓ′θ₀`, and the
matrix-studentized limit `√N (σ̂²)^{-1/2} (θ̃ − θ₀) ⇝ N(0, I_d)`.

## Main statements

* `tendstoInDistribution_studentized_dotProduct_of_tendstoInMeasure`,
  `tendsto_measure_abs_dotProduct_sub_le_of_tendstoInMeasure`,
  `tendstoInDistribution_sqrt_inv_studentized_of_tendstoInMeasure`: the studentized limits and
  the coverage statement of Theorem 3.2 / Corollary 3.1 for the linear-score framework
  (`VecCLTAssumptions`) with an **arbitrary** consistent variance estimator in place of the
  estimator of Theorem 3.2 (the library's versions with that estimator are
  `tendstoInDistribution_studentized_dotProduct_of_expansion`,
  `tendsto_measure_abs_dotProduct_sub_le_of_expansion`,
  `tendstoInDistribution_sqrt_inv_studentized_of_vecJacobian_expansion`).
* `nonlinearDmlVariance`: `σ² = J₀⁻¹ E[ψψ′] (J₀⁻¹)′` of Theorem 3.3.
* `isBoundedInProbability_sqrt_mul_sub_nonlinear_of_expansion`,
  `tendstoInMeasure_sub_nonlinear_of_expansion`: the estimator concentrates in a
  `N^{-1/2}`-neighbourhood of `θ₀` (the first assertion of Theorem 3.3).
* `tendstoInDistribution_studentized_dotProduct_nonlinear_of_expansion`,
  `tendsto_measure_abs_dotProduct_sub_le_nonlinear_of_expansion`,
  `tendstoInDistribution_sqrt_inv_studentized_nonlinear_of_expansion`: **the variance part of
  Theorem 3.3** and **Corollary 3.1 under Theorem 3.3**, from the Jacobian-form expansion.
* `tendstoInMeasure_mulVec_dml2_add_of_pooled_bound`: the DML2 expansion from the pooled bound
  of Lemma 6.3; with `tendstoInMeasure_mulVec_dml1_add_of_fold_bound` (DML1) it feeds the
  previous item, as in `tendsto_measure_abs_dotProduct_sub_le_dml2_nonlinear` and
  `tendsto_measure_abs_dotProduct_sub_le_dml1_nonlinear`.
* Non-vacuity: `tendsto_measure_abs_dotProduct_sub_le_dml2_nonlinear_example`
  (`EmpiricalProcess.Literature.DoubleMLNonlinearDML2Example`), with the plug-in estimator
  `σ̂² = Ĵ⁻¹ K⁻¹ ∑ₖ E_{n,k}[ψ(W; θ̃) ψ(W; θ̃)′] (Ĵ⁻¹)′`.

## Paper finding (an underspecification, p. C29)

The variance clause of Theorem 3.3 requires `σ̂² = σ² + o_P(ϱ_N)` and updates the remainder to
`ρ_N + ϱ_N`, but `ϱ_N` is defined only in Theorem 3.2 (linear scores,
`ϱ_N = N^{-[(1-2/q) ∧ 1/2]} + r_N + r′_N`), and no estimator `σ̂²` is defined for non-linear
scores (nor an estimator of `J₀`). Since `r_N` and `r′_N` are also defined, with different
meanings, in Assumption 3.4(c), `ϱ_N` admits a reading for non-linear scores, but the paper
does not state it. The statements here therefore take `σ̂²` as given and use only its
consistency.

## Deviations from the paper

* Only `σ̂² − σ² = o_P(1)` is used here. The rate form of the clause (remainder `ρ_N + a_N` for
  `σ̂² = σ² + O_P(a_N)`, which covers the paper's `o_P(ϱ_N)`) is
  `isBigOInProbability_studentized_dotProduct_nonlinear_of_varianceRate`
  (`EmpiricalProcess.Literature.DoubleMLNonlinearVarianceRate`).
* The coverage statement is Corollary 3.1 along an arbitrary sequence of laws, with a general
  critical value `z ≥ 0` and limit `Pr(|G| ≤ z)`; the paper's uniformity over `P ∈ 𝒫_N` is its
  own reduction to sequences.
* For the matrix form, the square root is the positive semidefinite one and `σ̂²` is required
  to be positive semidefinite (as the plug-in estimator is); the choice of square root matters
  (see `EmpiricalProcess.Literature.DoubleMLStudentized`).
* Corollary 3.2 (efficiency) for non-linear scores is not treated here; it is
  `nonlinearDmlVariance_eq_inv_infoMatrix_of_efficient` and
  `tendstoInDistribution_dml2_of_pooled_bound_of_efficient`
  (`EmpiricalProcess.Literature.DoubleMLNonlinearVarianceRate`).
* The estimators and `σ̂²` are assumed measurable.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal MatrixOrder

/-! ### Studentization with an arbitrary consistent variance estimator -/

section General

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ} {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ}
  {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ} {δ : ℕ → ℝ}

/-- **Theorem 3.2, second assertion, for `ℓ′θ`, with an arbitrary consistent variance
estimator** (p. C27): under the cross-fitting scheme and `VecCLTAssumptions`, if `θ̃` is
measurable with the Jacobian-form expansion of Theorem 3.1 and `V̂ₙ` is a measurable matrix with
`V̂ₙ − σ²ₙ → 0` entrywise in probability, then for `ℓ ≠ 0`,
`√N ℓ′(θ̃ − θ₀) / (ℓ′V̂ₙℓ)^{1/2} ⇝ N(0, 1)` (the statistic is `0` where `ℓ′V̂ₙℓ ≤ 0`). The proof
is that of `tendstoInDistribution_studentized_dotProduct_of_expansion` with the consistency of
the estimator of Theorem 3.2 replaced by the hypothesis. Non-vacuity: through
`tendsto_measure_abs_dotProduct_sub_le_dml2_nonlinear_example`. -/
theorem tendstoInDistribution_studentized_dotProduct_of_tendstoInMeasure (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n))
    (hw : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) atTop 0)
    {Vh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} (hVm : ∀ n a b, Measurable fun ω => Vh n ω a b)
    (hV : ∀ a b, TendstoInMeasure μ (fun n ω => Vh n ω a b -
      dmlVarianceVec P ψa ψb θ₀ η₀ n a b) atTop 0)
    {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n)) /
      Real.sqrt (ℓ ⬝ᵥ (Vh n ω *ᵥ ℓ))) atTop id (fun _ => μ) (gaussianReal 0 1) := by
  have hc₀ := hA.c₀_pos
  have hA' := hA.toVecLinearScoreAssumptions
  set J := vecJacobian P ψa η₀ with hJ
  set s2 : ℕ → ℝ := fun n => ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ) with hs2def
  set S2 : ℕ → Ω → ℝ := fun n ω => ℓ ⬝ᵥ (Vh n ω *ᵥ ℓ) with hS2def
  have hℓℓ : 0 < ℓ ⬝ᵥ ℓ := by
    refine lt_of_le_of_ne (by simpa using dotProduct_self_star_nonneg ℓ) fun h => hℓ ?_
    exact dotProduct_self_eq_zero.1 h.symm
  have hlow := hA.mul_dotProduct_le_dmlVarianceVec
  have hc₁ : 0 < ((d : ℝ) ^ 2 * (1 + c₁ ^ q)) := by
    have hs0 : 0 ≤ ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ 0 *ᵥ ℓ) := by
      rw [dotProduct_dmlVarianceVec_mulVec]
      have h1 := hA.variance_lower 0 (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹)
      have h2 : 0 ≤ (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹) ⬝ᵥ (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹) := by
        simpa using dotProduct_self_star_nonneg (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹)
      nlinarith [hA.c₀_pos]
    by_contra hB
    push Not at hB
    nlinarith [hlow 0 ℓ, hA.c₀_pos]
  set cℓ : ℝ := c₀ * (ℓ ⬝ᵥ ℓ) / ((d : ℝ) ^ 2 * (1 + c₁ ^ q)) with hcℓ
  have hcℓ0 : 0 < cℓ := by positivity
  have hs2 : ∀ n, cℓ ≤ s2 n := fun n => by
    rw [hcℓ, div_le_iff₀ hc₁]; linarith [hlow n ℓ]
  have hs2pos : ∀ n, 0 < s2 n := fun n => hcℓ0.trans_le (hs2 n)
  set s : ℕ → ℝ := fun n => Real.sqrt (s2 n) with hsdef
  have hspos : ∀ n, 0 < s n := fun n => Real.sqrt_pos.2 (hs2pos n)
  have hsinv : ∀ n, |(s n)⁻¹| ≤ (Real.sqrt cℓ)⁻¹ := fun n => by
    rw [abs_of_pos (inv_pos.2 (hspos n))]
    exact inv_anti₀ (Real.sqrt_pos.2 hcℓ0) (Real.sqrt_le_sqrt (hs2 n))
  -- consistency of `ℓ′V̂ℓ`
  have hV' : TendstoInMeasure μ (fun n ω => S2 n ω - s2 n) atTop 0 := by
    have h := tendstoInMeasure_zero_sum Finset.univ fun a _ =>
      tendstoInMeasure_zero_sum Finset.univ fun b _ =>
        tendstoInMeasure_zero_const_mul (c := fun _ => ℓ a * ℓ b) (C := |ℓ a * ℓ b|)
          (hV a b) fun _ => le_rfl
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [hS2def, hs2def, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  -- the influence term in direction `ℓ`
  set u : ℕ → Fin d → ℝ := fun n => ℓ ᵥ* (J n)⁻¹ with hudef
  set Cu : ℝ := ∑ a, |ℓ a| * c₀⁻¹ with hCu
  have hub : ∀ n l, |u n l| ≤ Cu := fun n l => by
    simp only [hudef, vecMul, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_inv_apply_le_of_le_norm_mulVec hc₀ (hA.jacobian_lower n) a l) (abs_nonneg _)
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg fun a _ => by positivity
  set cv : ℕ → Fin d → ℝ := fun n => (-(s n)⁻¹) • u n with hcv
  have hcvb : ∀ n l, |cv n l| ≤ (Real.sqrt cℓ)⁻¹ * Cu := fun n l => by
    simp only [hcv, Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg]
    exact mul_le_mul (hsinv n) (hub n l) (abs_nonneg _) (by positivity)
  set g : ℕ → 𝒲 → ℝ := fun n w => cv n ⬝ᵥ vecScore ψa ψb (θ₀ n) (η₀ n) w with hgdef
  have hmom := fun n => hA.integrable_and_integral_abs_dotProduct_score_rpow_le n
    (by positivity : 0 ≤ (Real.sqrt cℓ)⁻¹ * Cu) (hcvb n)
  have hVin : TendstoInDistribution (fun (n : ℕ) ω =>
      (Real.sqrt (K * n))⁻¹ * ∑ j, g n (X n j ω)) atTop id (fun _ => μ) (gaussianReal 0 1) := by
    have h := tendstoInDistribution_inv_sqrt_mul_sum_of_rpow hK hS.measurable_sample
      hS.iIndepFun_sample hS.map_sample (g := g)
      (fun n => VecCLTAssumptions.measurable_dotProduct_score hA' n _) hA.two_lt_q
      (fun n => (hmom n).1) (fun n => (hmom n).2)
      (fun n => hA.integral_dotProduct_score n _) (v := 1) (fun n => by
        simp only [hgdef]
        rw [hA.integral_dotProduct_score_sq, hcv, mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, hudef, ← dotProduct_dmlVarianceVec_mulVec]
        show -(s n)⁻¹ * (-(s n)⁻¹ * s2 n) = 1
        rw [hsdef]
        have h1 : Real.sqrt (s2 n) * Real.sqrt (s2 n) = s2 n := Real.mul_self_sqrt (hs2pos n).le
        have h2 : Real.sqrt (s2 n) ≠ 0 := (hspos n).ne'
        field_simp
        linarith)
    simpa using h
  -- `U = √N ℓ′(θ̃ − θ₀)/s` has the same limit
  set U : ℕ → Ω → ℝ := fun n ω => Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n)) / s n with hU
  have hUV : TendstoInMeasure μ (fun n ω => U n ω -
      (Real.sqrt (K * n))⁻¹ * ∑ j, g n (X n j ω)) atTop 0 := by
    have h := tendstoInMeasure_zero_sum Finset.univ fun l _ =>
      tendstoInMeasure_zero_const_mul (c := fun n => (s n)⁻¹ * u n l)
        (C := (Real.sqrt cℓ)⁻¹ * Cu) (hw l) fun n => by
          rw [abs_mul]; exact mul_le_mul (hsinv n) (hub n l) (abs_nonneg _) (by positivity)
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    have hdet : IsUnit (J n).det := (isUnit_iff_isUnit_det _).1 (hA.isUnit_vecJacobian n)
    have hl : u n ᵥ* J n = ℓ := by
      rw [hudef]; simp only; rw [vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]
    set Dv : Fin d → ℝ := Real.sqrt (K * n) • (θh n ω - θ₀ n) with hDv
    set Sv : Fin d → ℝ := ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) with hSv
    have e1 : ℓ ⬝ᵥ Dv = u n ⬝ᵥ (J n *ᵥ Dv) := by rw [dotProduct_mulVec, hl]
    have e1' : ℓ ⬝ᵥ Dv = Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n)) := by
      rw [hDv, dotProduct_smul, smul_eq_mul]
    have e2 : ∑ j, g n (X n j ω) = -(s n)⁻¹ * (u n ⬝ᵥ Sv) := by
      simp only [hgdef, hSv, dotProduct_sum, hcv, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
    have e3 : ∑ l, (s n)⁻¹ * u n l * ((J n *ᵥ Dv) l +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l) =
        (s n)⁻¹ * (u n ⬝ᵥ (J n *ᵥ Dv)) + (s n)⁻¹ * (Real.sqrt (K * n))⁻¹ * (u n ⬝ᵥ Sv) := by
      simp only [dotProduct, hSv, Finset.sum_apply, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun l _ => by ring_nf
    show ∑ l, (s n)⁻¹ * u n l * ((J n *ᵥ Dv) l +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l) = _
    rw [e3, hU]
    simp only
    rw [e2, ← e1', e1, div_eq_inv_mul]
    ring
  have hUin : TendstoInDistribution U atTop id (fun _ => μ) (gaussianReal 0 1) :=
    tendstoInDistribution_of_tendstoInMeasure_sub _ id hVin hUV fun n =>
      ((measurable_const.mul (Finset.measurable_sum _ fun a _ => measurable_const.mul
        (((measurable_pi_apply a).comp (hθm n)).sub measurable_const))).div_const _).aemeasurable
  -- studentization
  have hUb : IsBoundedInProbability μ U := by
    have h := IsBoundedInProbability.sum Finset.univ fun a _ =>
      (isBoundedInProbability_sqrt_mul_sub_of_vecJacobian_expansion hS hA' hw a).const_mul
        (c := fun n => (s n)⁻¹ * ℓ a) (C := (Real.sqrt cℓ)⁻¹ * |ℓ a|) fun n => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hsinv n) (abs_nonneg _)
    have heq : (fun (n : ℕ) ω => ∑ a, (s n)⁻¹ * ℓ a *
        (Real.sqrt (K * n) * (θh n ω a - θ₀ n a))) = U := by
      funext n ω
      simp only [hU, dotProduct, Pi.sub_apply, div_eq_inv_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [← heq]; exact h
  have hr := tendstoInMeasure_sqrt_div_sqrt_sub_one hcℓ0 hs2 hV'
  have hTU := tendstoInMeasure_zero_mul_of_isBoundedInProbability hUb hr
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id hUin
    (hTU.congr_left fun n => Eventually.of_forall fun ω => ?_) fun n => ?_
  · simp only [Pi.sub_apply, hU]
    rw [mul_sub, mul_one, div_mul_div_comm, mul_comm (s n), mul_div_mul_right _ _ (hspos n).ne']
  · refine ((measurable_const.mul (Finset.measurable_sum _ fun a _ => measurable_const.mul
      (((measurable_pi_apply a).comp (hθm n)).sub measurable_const))).div
      (Real.continuous_sqrt.measurable.comp ?_)).aemeasurable
    simp only [dotProduct, mulVec]
    exact Finset.measurable_sum _ fun a _ => measurable_const.mul
      (Finset.measurable_sum Finset.univ fun b _ => (hVm n a b).mul measurable_const)

/-- **Corollary 3.1 with an arbitrary consistent variance estimator** (p. C27), along an
arbitrary sequence of laws: under the hypotheses of
`tendstoInDistribution_studentized_dotProduct_of_tendstoInMeasure`, for every `z ≥ 0` the
interval `ℓ′θ̃ ± z (ℓ′V̂ₙℓ / N)^{1/2}` covers `ℓ′θ₀` with probability tending to `Pr(|G| ≤ z)`,
`G ~ N(0, 1)`; with `z = Φ⁻¹(1 − α/2)` the limit is `1 − α`. Non-vacuity:
`tendsto_measure_abs_dotProduct_sub_le_dml2_nonlinear_example`. -/
theorem tendsto_measure_abs_dotProduct_sub_le_of_tendstoInMeasure (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n))
    (hw : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) atTop 0)
    {Vh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} (hVm : ∀ n a b, Measurable fun ω => Vh n ω a b)
    (hV : ∀ a b, TendstoInMeasure μ (fun n ω => Vh n ω a b -
      dmlVarianceVec P ψa ψb θ₀ η₀ n a b) atTop 0)
    {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => μ {ω | |ℓ ⬝ᵥ θh n ω - ℓ ⬝ᵥ θ₀ n| ≤
      z * Real.sqrt (ℓ ⬝ᵥ (Vh n ω *ᵥ ℓ) / (K * n))}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  set s2 : ℕ → ℝ := fun n => ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ) with hs2def
  set S2 : ℕ → Ω → ℝ := fun n ω => ℓ ⬝ᵥ (Vh n ω *ᵥ ℓ) with hS2def
  have hℓℓ : 0 < ℓ ⬝ᵥ ℓ := by
    refine lt_of_le_of_ne (by simpa using dotProduct_self_star_nonneg ℓ) fun h => hℓ ?_
    exact dotProduct_self_eq_zero.1 h.symm
  have hlow := hA.mul_dotProduct_le_dmlVarianceVec
  have hc₁ : 0 < ((d : ℝ) ^ 2 * (1 + c₁ ^ q)) := by
    have hs0 : 0 ≤ ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ 0 *ᵥ ℓ) := by
      rw [dotProduct_dmlVarianceVec_mulVec]
      have h1 := hA.variance_lower 0 (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹)
      have h2 : 0 ≤ (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹) ⬝ᵥ (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹) := by
        simpa using dotProduct_self_star_nonneg (ℓ ᵥ* (vecJacobian P ψa η₀ 0)⁻¹)
      nlinarith [hA.c₀_pos]
    by_contra hB
    push Not at hB
    nlinarith [hlow 0 ℓ, hA.c₀_pos]
  set cℓ : ℝ := c₀ * (ℓ ⬝ᵥ ℓ) / ((d : ℝ) ^ 2 * (1 + c₁ ^ q)) with hcℓ
  have hcℓ0 : 0 < cℓ := by have := hA.c₀_pos; positivity
  have hs2 : ∀ n, cℓ ≤ s2 n := fun n => by
    rw [hcℓ, div_le_iff₀ hc₁]; linarith [hlow n ℓ]
  have hV' : TendstoInMeasure μ (fun n ω => S2 n ω - s2 n) atTop 0 := by
    have h := tendstoInMeasure_zero_sum Finset.univ fun a _ =>
      tendstoInMeasure_zero_sum Finset.univ fun b _ =>
        tendstoInMeasure_zero_const_mul (c := fun _ => ℓ a * ℓ b) (C := |ℓ a * ℓ b|)
          (hV a b) fun _ => le_rfl
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [hS2def, hs2def, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hE : Tendsto (fun n => μ {ω | S2 n ω ≤ 0}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendstoInMeasure_zero_iff_abs.1 hV') _ hcℓ0) (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    have hω' : S2 n ω ≤ 0 := hω
    simp only [Set.mem_ofPred_eq]
    rw [abs_sub_comm]
    exact ((hs2 n).trans (by linarith)).trans (le_abs_self _)
  have hTm : ∀ n : ℕ, Measurable fun ω =>
      Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n)) / Real.sqrt (S2 n ω) := fun n => by
    refine (measurable_const.mul (Finset.measurable_sum _ fun a _ => measurable_const.mul
      (((measurable_pi_apply a).comp (hθm n)).sub measurable_const))).div
      (Real.continuous_sqrt.measurable.comp ?_)
    simp only [hS2def, dotProduct, mulVec]
    exact Finset.measurable_sum _ fun a _ => measurable_const.mul
      (Finset.measurable_sum Finset.univ fun b _ => (hVm n a b).mul measurable_const)
  have h := tendsto_measure_abs_le_of_studentized hK (E := fun n ω => ℓ ⬝ᵥ (θh n ω - θ₀ n))
    (V := S2) (tendstoInDistribution_studentized_dotProduct_of_tendstoInMeasure hK hS hA hθm
      hw hVm hV hℓ) hTm hE hz
  simpa only [dotProduct_sub] using h

/-- **Theorem 3.2, second assertion, matrix form, with an arbitrary consistent positive
semidefinite variance estimator** (p. C27): under the hypotheses of
`tendstoInDistribution_studentized_dotProduct_of_tendstoInMeasure` with `V̂ₙ` positive
semidefinite, `√N ((V̂ₙ)^{1/2})⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)` (positive semidefinite square root;
`(·)⁻¹` the matrix inverse, `0` for singular matrices). The proof is that of
`tendstoInDistribution_sqrt_inv_studentized_of_vecJacobian_expansion` with the consistency of
the estimator of Theorem 3.2 replaced by the hypothesis. Non-vacuity: through
`tendstoInDistribution_sqrt_inv_studentized_dml2_nonlinear_example`. -/
theorem tendstoInDistribution_sqrt_inv_studentized_of_tendstoInMeasure (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n))
    (hw : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) atTop 0)
    {Vh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} (hVm : ∀ n a b, Measurable fun ω => Vh n ω a b)
    (hVpsd : ∀ n ω, (Vh n ω).PosSemidef)
    (hV : ∀ a b, TendstoInMeasure μ (fun n ω => Vh n ω a b -
      dmlVarianceVec P ψa ψb θ₀ η₀ n a b) atTop 0) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      WithLp.toLp 2 (Real.sqrt (K * n) • ((CFC.sqrt (Vh n ω))⁻¹ *ᵥ (θh n ω - θ₀ n))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  have hA' := hA.toVecLinearScoreAssumptions
  set Sig := dmlVarianceVec P ψa ψb θ₀ η₀ with hSig
  have hσ : ∀ n, CFC.sqrt (Sig n) * (CFC.sqrt (Sig n))ᵀ = Sig n := fun n =>
    sqrt_mul_transpose_sqrt_matrix (hA.posSemidef_dmlVarianceVec n)
  have hbase := tendstoInDistribution_of_vecJacobian_expansion hK hS hA hθm hw hσ
  obtain ⟨C, hC, hCpd, hSigC⟩ := hA.exists_isCompact_dmlVarianceVec
  have hinv : ∀ i l, TendstoInMeasure μ (fun n ω =>
      (CFC.sqrt (Vh n ω))⁻¹ i l - (CFC.sqrt (Sig n))⁻¹ i l) atTop 0 :=
    tendstoInMeasure_apply_sub_of_continuousWithinAt
      (f := fun B => (CFC.sqrt B)⁻¹) (S := {B | 0 ≤ B}) hC
      (fun a ha => Matrix.nonneg_iff_posSemidef.2 (hCpd a ha).posSemidef)
      (fun a ha => continuousWithinAt_inv_sqrt (hCpd a ha)) hSigC
      (fun n ω => Matrix.nonneg_iff_posSemidef.2 (hVpsd n ω)) hV
  have hDb : ∀ l, IsBoundedInProbability μ
      (fun (n : ℕ) ω => Real.sqrt (K * n) * (θh n ω l - θ₀ n l)) :=
    isBoundedInProbability_sqrt_mul_sub_of_vecJacobian_expansion hS hA' hw
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id hbase ?_ fun n => ?_
  · refine tendstoInMeasure_euclidean_of_forall fun i => ?_
    have hsum : TendstoInMeasure μ (fun (n : ℕ) ω => ∑ l,
        Real.sqrt (K * n) * (θh n ω l - θ₀ n l) *
          ((CFC.sqrt (Vh n ω))⁻¹ i l - (CFC.sqrt (Sig n))⁻¹ i l)) atTop 0 :=
      tendstoInMeasure_zero_sum _ fun l _ =>
        tendstoInMeasure_zero_mul_of_isBoundedInProbability (hDb l) (hinv i l)
    refine hsum.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [Pi.sub_apply, PiLp.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      hSig]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  · have hShm : Measurable (Vh n) := Measurable.of_eval_matrix _ fun a b => hVm n a b
    have hFm : ∀ i l, Measurable fun ω => (CFC.sqrt (Vh n ω))⁻¹ i l :=
      measurable_inv_apply_of_forall (M := fun ω => CFC.sqrt (Vh n ω))
        fun i l => (measurable_sqrt_matrix.comp hShm).eval_matrix
    refine ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)).aemeasurable
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Pi.sub_apply]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ => (hFm i l).mul
      (((measurable_pi_apply l).comp (hθm n)).sub measurable_const))

end General

/-! ### The variance part of Theorem 3.3 -/

section Nonlinear

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}

/-- The asymptotic variance `σ² = J₀⁻¹ E[ψ(W; θ₀, η₀) ψ(W; θ₀, η₀)′] (J₀⁻¹)′` of Theorem 3.3,
p. C29. -/
noncomputable def nonlinearDmlVariance (P : ℕ → Measure 𝒲)
    (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) (θ₀ : ℕ → Fin d → ℝ) (η₀ : ℕ → 𝒵)
    (J : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (J n)⁻¹ * nonlinearScoreCov P ψ θ₀ η₀ n * ((J n)⁻¹)ᵀ

omit [MeasurableSpace 𝒵] in
lemma dmlVarianceVec_encoded (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) (θ₀ : ℕ → Fin d → ℝ)
    (η₀ : ℕ → 𝒵) (J : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    dmlVarianceVec P (encodedScoreA J) (encodedScoreB ψ θ₀ η₀ J) θ₀ id n =
      nonlinearDmlVariance P ψ θ₀ η₀ J n := by
  simp only [dmlVarianceVec, vecJacobian_encoded, vecScoreCov_encoded, nonlinearDmlVariance]

omit [MeasurableSpace 𝒵] [IsProbabilityMeasure μ] in
/-- The Jacobian-form expansion of a non-linear score is that of its linear-score encoding
(`encodedScoreA`, `encodedScoreB`). -/
lemma tendstoInMeasure_encoded_of_expansion {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ}
    {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {θh : ℕ → Ω → Fin d → ℝ}
    (hw : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (J n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, ψ (θ₀ n) (η₀ n) (X n j ω) i) atTop 0) (i : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      (vecJacobian P (encodedScoreA J) id n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore (encodedScoreA J) (encodedScoreB ψ θ₀ η₀ J)
          (θ₀ n) (id n) (X n j ω) i) atTop 0 :=
  (hw i).congr_left fun n => Eventually.of_forall fun ω => by
    simp only [vecJacobian_encoded, vecScore_encoded, id]

omit [∀ n, IsProbabilityMeasure (P n)] in
/-- A cross-fitting sample with any nuisance estimates is one with the nuisance index `n`
(constant nuisance estimates), the nuisance used in the encoding of the influence term. -/
lemma crossFitSample_indexNuisance (hS : CrossFitSample μ K X P Z) :
    CrossFitSample μ K X P (fun n _ _ => n) where
  measurable_sample := hS.measurable_sample
  iIndepFun_sample := hS.iIndepFun_sample
  map_sample := hS.map_sample
  measurable_nuisance := fun _ _ => measurable_const
  indepFun_nuisance := fun n _ => indepFun_const_left n _

omit [MeasurableSpace 𝒲] [MeasurableSpace 𝒵] [IsProbabilityMeasure μ]
  [∀ n, IsProbabilityMeasure (P n)] in
/-- **The DML2 expansion from the pooled bound of Lemma 6.3**: if `ρₙ → 0` and
`Pr(ρₙ < √n ‖E_N ψ(W; θ₀, η₀) + J₀(θ̃ − θ₀)‖) → 0`, then
`(J₀ √N (θ̃ − θ₀))ᵢ + N^{-1/2} ∑ⱼ ψᵢ(Wⱼ; θ₀, η₀) → 0` in probability for every coordinate
(the DML1 counterpart is `tendstoInMeasure_mulVec_dml1_add_of_fold_bound`). Non-vacuity:
through `tendsto_measure_abs_dotProduct_sub_le_dml2_nonlinear_example`. -/
theorem tendstoInMeasure_mulVec_dml2_add_of_pooled_bound (hK : 0 < K)
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {θh : ℕ → Ω → Fin d → ℝ}
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hpool : Tendsto (fun n => μ {ω | ρ n < Real.sqrt n *
      ‖pooledEmpMoment ψ (fun j => X n j ω) (fun _ => η₀ n) (θ₀ n) +
        J n *ᵥ (θh n ω - θ₀ n)‖}) atTop (𝓝 0)) (i : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      (J n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, ψ (θ₀ n) (η₀ n) (X n j ω) i) atTop 0 := by
  have hpool' : Tendsto (fun n => μ {ω | max (ρ n) 0 < Real.sqrt n *
      ‖pooledEmpMoment ψ (fun j => X n j ω) (fun _ => η₀ n) (θ₀ n) +
        J n *ᵥ (θh n ω - θ₀ n)‖}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpool (fun _ => zero_le)
      fun n => measure_mono fun ω (hω : max (ρ n) 0 < _) => show ρ n < _ from
        lt_of_le_of_lt (le_max_left _ _) hω
  have hρ' : Tendsto (fun n => max (ρ n) 0) atTop (𝓝 0) := by
    simpa using hρ.max (tendsto_const_nhds (x := (0 : ℝ)))
  have h0 : ∀ᶠ n in atTop, 0 ≤ max (ρ n) 0 := Eventually.of_forall fun _ => le_max_right _ _
  exact (isBigOInProbability_mulVec_dml2_add_of_pooled_bound hK hpool' h0 i).tendstoInMeasure
    h0 hρ'

/-- **`√N`-consistency in Theorem 3.3** ("the DML1 and DML2 estimators concentrate in a
`1/√N` neighbourhood of `θ₀`", p. C29): under the moment conditions of Theorem 3.3 and the
Jacobian-form expansion, every coordinate of `√N (θ̃ − θ₀)` is bounded in probability.
Non-vacuity: through `tendsto_measure_abs_dotProduct_sub_le_dml2_nonlinear_example`. -/
theorem isBoundedInProbability_sqrt_mul_sub_nonlinear_of_expansion
    (hS : CrossFitSample μ K X P Z)
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ} (hc₀ : 0 < c₀)
    (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0) (hq : 2 < q)
    (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v))
    {θh : ℕ → Ω → Fin d → ℝ}
    (hw : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (J n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, ψ (θ₀ n) (η₀ n) (X n j ω) i) atTop 0) (i : Fin d) :
    IsBoundedInProbability μ (fun (n : ℕ) ω => Real.sqrt (K * n) * (θh n ω i - θ₀ n i)) := by
  have hA := vecCLTAssumptions_encoded (P := P) hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ
  exact isBoundedInProbability_sqrt_mul_sub_of_vecJacobian_expansion
    (crossFitSample_indexNuisance hS)
    hA.toVecLinearScoreAssumptions (tendstoInMeasure_encoded_of_expansion hw) i

/-- **Consistency in Theorem 3.3**: under the hypotheses of
`isBoundedInProbability_sqrt_mul_sub_nonlinear_of_expansion`, `θ̃ − θ₀ → 0` in probability,
coordinatewise. Non-vacuity: through
`tendsto_measure_abs_dotProduct_sub_le_dml2_nonlinear_example`. -/
theorem tendstoInMeasure_sub_nonlinear_of_expansion (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z)
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ} (hc₀ : 0 < c₀)
    (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0) (hq : 2 < q)
    (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v))
    {θh : ℕ → Ω → Fin d → ℝ}
    (hw : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (J n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, ψ (θ₀ n) (η₀ n) (X n j ω) i) atTop 0) (i : Fin d) :
    TendstoInMeasure μ (fun n ω => θh n ω i - θ₀ n i) atTop 0 := by
  have hA := vecCLTAssumptions_encoded (P := P) hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ
  exact tendstoInMeasure_sub_of_vecJacobian_expansion hK
    (crossFitSample_indexNuisance hS)
    hA.toVecLinearScoreAssumptions (tendstoInMeasure_encoded_of_expansion hw) i

/-- **The variance part of Theorem 3.3, for `ℓ′θ`** (p. C29: "`σ²` can be replaced by a
consistent estimator `σ̂²`"): under the moment conditions of Theorem 3.3 (`Pₙ ψ(·; θ₀, η₀) = 0`,
`c₀ ‖v‖ ≤ ‖J₀ v‖`, `|J₀,ᵢₗ| ≤ c₁`, `Pₙ |ψᵢ|^q ≤ c₁^q` with `q > 2`, eigenvalues of `E ψψ′` at
least `c₀`), the Jacobian-form expansion of a measurable estimator `θ̃` (DML1 or DML2, from
Lemma 6.3), and any measurable `σ̂²ₙ` with `σ̂²ₙ − σ²ₙ → 0` entrywise in probability,
`σ²ₙ = J₀⁻¹ E[ψψ′] (J₀⁻¹)′` (`nonlinearDmlVariance`), for every `ℓ ≠ 0`,
`√N ℓ′(θ̃ − θ₀) / (ℓ′σ̂²ₙℓ)^{1/2} ⇝ N(0, 1)`. Non-vacuity: through
`tendsto_measure_abs_dotProduct_sub_le_dml2_nonlinear_example`. -/
theorem tendstoInDistribution_studentized_dotProduct_nonlinear_of_expansion (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z)
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ} (hc₀ : 0 < c₀)
    (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0) (hq : 2 < q)
    (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v))
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n))
    (hw : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (J n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, ψ (θ₀ n) (η₀ n) (X n j ω) i) atTop 0)
    {Vh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} (hVm : ∀ n a b, Measurable fun ω => Vh n ω a b)
    (hV : ∀ a b, TendstoInMeasure μ (fun n ω => Vh n ω a b -
      nonlinearDmlVariance P ψ θ₀ η₀ J n a b) atTop 0)
    {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n)) /
      Real.sqrt (ℓ ⬝ᵥ (Vh n ω *ᵥ ℓ))) atTop id (fun _ => μ) (gaussianReal 0 1) := by
  have hA := vecCLTAssumptions_encoded (P := P) hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ
  exact tendstoInDistribution_studentized_dotProduct_of_tendstoInMeasure hK
    (crossFitSample_indexNuisance hS) hA
    hθm (tendstoInMeasure_encoded_of_expansion hw)
    hVm (fun a b => by simpa only [dmlVarianceVec_encoded] using hV a b) hℓ

/-- **Corollary 3.1 under Theorem 3.3** (p. C29: "Corollaries 3.1 and 3.2 continue to hold"),
for `ℓ′θ₀`, `ℓ ≠ 0`: under the hypotheses of
`tendstoInDistribution_studentized_dotProduct_nonlinear_of_expansion`, for every `z ≥ 0` the
interval `ℓ′θ̃ ± z (ℓ′σ̂²ₙℓ / N)^{1/2}` covers `ℓ′θ₀` with probability tending to
`Pr(|G| ≤ z)`, `G ~ N(0, 1)`. Non-vacuity:
`tendsto_measure_abs_dotProduct_sub_le_dml2_nonlinear_example`. -/
theorem tendsto_measure_abs_dotProduct_sub_le_nonlinear_of_expansion (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z)
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ} (hc₀ : 0 < c₀)
    (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0) (hq : 2 < q)
    (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v))
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n))
    (hw : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (J n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, ψ (θ₀ n) (η₀ n) (X n j ω) i) atTop 0)
    {Vh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} (hVm : ∀ n a b, Measurable fun ω => Vh n ω a b)
    (hV : ∀ a b, TendstoInMeasure μ (fun n ω => Vh n ω a b -
      nonlinearDmlVariance P ψ θ₀ η₀ J n a b) atTop 0)
    {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => μ {ω | |ℓ ⬝ᵥ θh n ω - ℓ ⬝ᵥ θ₀ n| ≤
      z * Real.sqrt (ℓ ⬝ᵥ (Vh n ω *ᵥ ℓ) / (K * n))}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have hA := vecCLTAssumptions_encoded (P := P) hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ
  exact tendsto_measure_abs_dotProduct_sub_le_of_tendstoInMeasure hK
    (crossFitSample_indexNuisance hS) hA
    hθm (tendstoInMeasure_encoded_of_expansion hw)
    hVm (fun a b => by simpa only [dmlVarianceVec_encoded] using hV a b) hℓ hz

/-- **The variance part of Theorem 3.3, matrix form** (p. C29): under the hypotheses of
`tendstoInDistribution_studentized_dotProduct_nonlinear_of_expansion` with `σ̂²ₙ` positive
semidefinite, `√N ((σ̂²ₙ)^{1/2})⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)` (positive semidefinite square root;
`(·)⁻¹` the matrix inverse, `0` for singular matrices). Non-vacuity:
`tendstoInDistribution_sqrt_inv_studentized_dml2_nonlinear_example`. -/
theorem tendstoInDistribution_sqrt_inv_studentized_nonlinear_of_expansion (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z)
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ} (hc₀ : 0 < c₀)
    (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0) (hq : 2 < q)
    (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v))
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n))
    (hw : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (J n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, ψ (θ₀ n) (η₀ n) (X n j ω) i) atTop 0)
    {Vh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} (hVm : ∀ n a b, Measurable fun ω => Vh n ω a b)
    (hVpsd : ∀ n ω, (Vh n ω).PosSemidef)
    (hV : ∀ a b, TendstoInMeasure μ (fun n ω => Vh n ω a b -
      nonlinearDmlVariance P ψ θ₀ η₀ J n a b) atTop 0) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      WithLp.toLp 2 (Real.sqrt (K * n) • ((CFC.sqrt (Vh n ω))⁻¹ *ᵥ (θh n ω - θ₀ n))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  have hA := vecCLTAssumptions_encoded (P := P) hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ
  exact tendstoInDistribution_sqrt_inv_studentized_of_tendstoInMeasure hK
    (crossFitSample_indexNuisance hS) hA
    hθm (tendstoInMeasure_encoded_of_expansion hw)
    hVm hVpsd (fun a b => by simpa only [dmlVarianceVec_encoded] using hV a b)

/-- **Corollary 3.1 under Theorem 3.3, DML2** (p. C29): if the DML2 estimate `θ̃` is
measurable and satisfies the pooled bound of Lemma 6.3
(`tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal`) with a level
`ρₙ → 0`, the moment conditions of Theorem 3.3 hold and `σ̂²ₙ − σ²ₙ → 0` entrywise in
probability, then `ℓ′θ̃ ± z (ℓ′σ̂²ₙℓ / N)^{1/2}` covers `ℓ′θ₀` with probability tending to
`Pr(|G| ≤ z)`. Non-vacuity: `tendsto_measure_abs_dotProduct_sub_le_dml2_nonlinear_example`. -/
theorem tendsto_measure_abs_dotProduct_sub_le_dml2_nonlinear (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z)
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ} (hc₀ : 0 < c₀)
    (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0) (hq : 2 < q)
    (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v))
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n))
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hpool : Tendsto (fun n => μ {ω | ρ n < Real.sqrt n *
      ‖pooledEmpMoment ψ (fun j => X n j ω) (fun _ => η₀ n) (θ₀ n) +
        J n *ᵥ (θh n ω - θ₀ n)‖}) atTop (𝓝 0))
    {Vh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} (hVm : ∀ n a b, Measurable fun ω => Vh n ω a b)
    (hV : ∀ a b, TendstoInMeasure μ (fun n ω => Vh n ω a b -
      nonlinearDmlVariance P ψ θ₀ η₀ J n a b) atTop 0)
    {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => μ {ω | |ℓ ⬝ᵥ θh n ω - ℓ ⬝ᵥ θ₀ n| ≤
      z * Real.sqrt (ℓ ⬝ᵥ (Vh n ω *ᵥ ℓ) / (K * n))}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) :=
  tendsto_measure_abs_dotProduct_sub_le_nonlinear_of_expansion hK hS hc₀ hJ hJ1 hψm hm0 hq hψq
    hψqC hΩ hθm (tendstoInMeasure_mulVec_dml2_add_of_pooled_bound hK hρ hpool) hVm hV hℓ hz

/-- **Corollary 3.1 under Theorem 3.3, DML1** (p. C29), for `θ̃ = K⁻¹ ∑ₖ θ̌ₖ` with measurable
fold estimates satisfying the fold bounds of Lemma 6.3
(`tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal`) with a level `ρₙ → 0`,
and `σ̂²ₙ − σ²ₙ → 0` entrywise in probability. Non-vacuity: as for the DML2 version (the step
from the fold bounds is `tendstoInMeasure_mulVec_dml1_add_of_fold_bound`, exercised in
`tendstoInDistribution_dml1_of_fold_bound_example`). -/
theorem tendsto_measure_abs_dotProduct_sub_le_dml1_nonlinear (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z)
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ} (hc₀ : 0 < c₀)
    (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0) (hq : 2 < q)
    (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v))
    {θc : ℕ → Ω → Fin K → Fin d → ℝ} (hθm : ∀ n k, Measurable fun ω => θc n ω k)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hfold : ∀ k, Tendsto (fun n => μ {ω | ρ n < Real.sqrt n *
      ‖empMoment ψ (foldSample (fun j => X n j ω) k) (θ₀ n) (η₀ n) +
        J n *ᵥ (θc n ω k - θ₀ n)‖}) atTop (𝓝 0))
    {Vh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} (hVm : ∀ n a b, Measurable fun ω => Vh n ω a b)
    (hV : ∀ a b, TendstoInMeasure μ (fun n ω => Vh n ω a b -
      nonlinearDmlVariance P ψ θ₀ η₀ J n a b) atTop 0)
    {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => μ {ω | |ℓ ⬝ᵥ ((K : ℝ)⁻¹ • ∑ k, θc n ω k) - ℓ ⬝ᵥ θ₀ n| ≤
      z * Real.sqrt (ℓ ⬝ᵥ (Vh n ω *ᵥ ℓ) / (K * n))}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) :=
  tendsto_measure_abs_dotProduct_sub_le_nonlinear_of_expansion hK hS hc₀ hJ hJ1 hψm hm0 hq hψq
    hψqC hΩ (θh := fun n ω => (K : ℝ)⁻¹ • ∑ k, θc n ω k)
    (fun n => (Finset.measurable_sum Finset.univ (fun k _ => hθm n k)).const_smul ((K : ℝ)⁻¹))
    (tendstoInMeasure_mulVec_dml1_add_of_fold_bound hK hρ hfold) hVm hV hℓ hz

end Nonlinear

end EmpiricalProcess.DoubleML
