/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLVectorRates
import EmpiricalProcess.Literature.DoubleMLNonlinearVariance
import EmpiricalProcess.Literature.DoubleMLEfficiency

/-!
# Double/debiased machine learning with a non-linear score: the variance clause of Theorem 3.3
# with a rate, and Corollary 3.2

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

Theorem 3.3 (p. C29) ends: "`σ²` can be replaced by a consistent estimator `σ̂²`, obeying
`σ̂² = σ² + o_P(ϱ_N)` uniformly in `P ∈ 𝒫_N`, with the size of the remainder term updated as
`ρ_N = ρ_N + ϱ_N`. Furthermore, Corollaries 3.1 and 3.2 continue to hold under the conditions
of this theorem." This file states and proves that clause in a precise, corrected form, and
Corollary 3.2 for non-linear scores.

## The corrected variance clause

The paper's clause has two defects. First, `ϱ_N` is defined only in Theorem 3.2 (linear
scores) and no `σ̂²` is defined for non-linear scores
(`EmpiricalProcess.Literature.DoubleMLNonlinearVariance`). Second, the requirement
`o_P(ϱ_N)` is stronger than what the estimator of Theorem 3.2 achieves even for linear scores
(`not_tendstoInMeasure_dmlVarianceEst_sub_div_varrho`,
`EmpiricalProcess.Literature.DoubleMLVarianceSharpness`), and stronger than the proof of the
update needs. The form proved here: for any estimator `σ̂²` that is consistent entrywise and
satisfies `σ̂² = σ² + O_P(a_N)` entrywise for a nonnegative rate `a_N` (for example the
reading `a_N = ϱ_N`), the studentized statistic of `ℓ′θ̃` obeys
`√N ℓ′(θ̃ − θ₀) / (ℓ′σ̂²ℓ)^{1/2} = N^{-1/2} ∑ᵢ ψ̄_ℓ(Wᵢ) + O_P(ρ_N + a_N)`,
`ψ̄_ℓ = −ℓ′J₀⁻¹ ψ(·; θ₀, η₀) / (ℓ′σ²ℓ)^{1/2}`, whenever the Jacobian-form remainder of `θ̃` is
`O_P(ρ_N)`. Since `o_P(a_N)` implies `O_P(a_N)`, the paper's hypothesis is a special case.

## Main statements

* `isBigOInProbability_studentized_dotProduct_of_varianceRate`: the update of the remainder in
  the linear-score framework (`VecCLTAssumptions`) for an arbitrary variance estimator (the
  library's version for the estimator of Theorem 3.2 is
  `isBigOInProbability_studentized_dotProduct_of_vecJacobian_rate`).
* `isBigOInProbability_studentized_dotProduct_nonlinear_of_varianceRate`: **the variance
  clause of Theorem 3.3**, corrected form, for a non-linear score.
* `nonlinearDmlVariance_eq_inv_infoMatrix_of_efficient`: **Corollary 3.2 under Theorem 3.3**,
  algebraic form: if the score is efficient (formalized as in
  `EmpiricalProcess.Literature.DoubleMLEfficiency`), `σ² = J₀⁻¹ E[ψψ′] (J₀⁻¹)′ = Ĩ⁻¹`.
* `tendstoInDistribution_dml2_of_pooled_bound_of_efficient`,
  `tendstoInDistribution_dml1_of_fold_bound_of_efficient`: **Corollary 3.2 under Theorem 3.3**
  for DML2 and DML1: `√N σₙ⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)` for any `σₙ σₙ′ = Ĩₙ⁻¹`.
* Non-vacuity: `nonlinearDmlVariance_signLawPi_eq_inv_infoMatrix`,
  `tendstoInDistribution_dml2_of_efficient_example` and
  `isBigOInProbability_studentized_dotProduct_dml2_nonlinear_example` (the example of
  `EmpiricalProcess.Literature.DoubleMLNonlinearDML2Example`: two-point data, the score
  `w − θ`, the clamped DML2 estimate and the plug-in `σ̂²`).

## Deviations from the paper

* `o_P(ϱ_N)` is weakened to `O_P(a_N)` with an arbitrary nonnegative rate (plus consistency),
  as explained above; the remainder is `ρ_N + a_N`.
* As in the library's other statements of Theorem 3.3, the expansion of `θ̃` enters in
  Jacobian form with its rate `ρ_N` (supplied for DML1 and DML2 by Lemma 6.3,
  `isBigOInProbability_mulVec_dml2_add_of_pooled_bound`), the statements are along an arbitrary
  sequence of laws, and the second assertion is for the scalar statistics `ℓ′θ̃`.
* Corollary 3.2: efficiency is encoded by `ψ(·; θ₀, η₀) = A ℓ̃` a.e. and `J₀ = −P[ψ ℓ̃′]`,
  hypotheses on the model, as in the linear case.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

/-! ### The update of the remainder for an arbitrary variance estimator, linear framework -/

section Linear

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ} {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ}
  {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ} {δ : ℕ → ℝ}

/-- **Studentization with a variance estimator of rate `a_N`**, linear framework (Theorem 3.2,
second assertion, p. C27, for an arbitrary `σ̂²`): under `VecCLTAssumptions`, for an estimator
`θ̃` whose Jacobian-form remainder `(J₀ √N (θ̃ − θ₀))ₗ + N^{-1/2} ∑ⱼ ψₗ(Wⱼ; θ₀, η₀)` tends to
`0` in probability and is `O_P(ρₙ)`, and any `σ̂²ₙ` with `σ̂²ₙ − σ²ₙ → 0` and
`σ̂²ₙ − σ²ₙ = O_P(aₙ)` entrywise (`aₙ ≥ 0`), for every `ℓ ≠ 0`,
`√N ℓ′(θ̃ − θ₀) / (ℓ′σ̂²ₙℓ)^{1/2} − N^{-1/2} ∑ⱼ ψ̄_ℓ(Wⱼ) = O_P(ρₙ + aₙ)`.
Non-vacuity: through `isBigOInProbability_studentized_dotProduct_dml2_nonlinear_example`. -/
theorem isBigOInProbability_studentized_dotProduct_of_varianceRate
    (hS : CrossFitSample μ K X P Z) (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    {θh : ℕ → Ω → Fin d → ℝ}
    (hwo : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) atTop 0)
    {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 ≤ ρ n)
    (hw : ∀ i, IsBigOInProbability μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) ρ)
    {Vh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (hV0 : ∀ i l, TendstoInMeasure μ (fun n ω => Vh n ω i l -
      dmlVarianceVec P ψa ψb θ₀ η₀ n i l) atTop 0)
    (hV : ∀ i l, IsBigOInProbability μ (fun n ω => Vh n ω i l -
      dmlVarianceVec P ψa ψb θ₀ η₀ n i l) a)
    {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n)) / Real.sqrt (ℓ ⬝ᵥ (Vh n ω *ᵥ ℓ)) -
      ((Real.sqrt (K * n))⁻¹ * ∑ j, -(ℓ ⬝ᵥ ((vecJacobian P ψa η₀ n)⁻¹ *ᵥ
        vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω)))) /
        Real.sqrt (ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ)))
      (fun n => ρ n + a n) := by
  have hc₀ := hA.c₀_pos
  set J := vecJacobian P ψa η₀ with hJ
  -- the lower bound on `ℓ′σ²ℓ`
  set B : ℝ := (d : ℝ) ^ 2 * (1 + c₁ ^ q) with hB
  have hℓℓ : 0 < ℓ ⬝ᵥ ℓ := by
    have h0 : 0 ≤ ℓ ⬝ᵥ ℓ := by simpa using dotProduct_self_star_nonneg ℓ
    exact lt_of_le_of_ne h0 (fun h => hℓ (dotProduct_self_eq_zero.1 h.symm))
  have hv0 : ∀ n, 0 ≤ ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ) := fun n => by
    rw [dotProduct_dmlVarianceVec_mulVec]
    have h1 := hA.variance_lower n (ℓ ᵥ* (J n)⁻¹)
    have h2 : 0 ≤ (ℓ ᵥ* (J n)⁻¹) ⬝ᵥ (ℓ ᵥ* (J n)⁻¹) := by
      simpa using dotProduct_self_star_nonneg (ℓ ᵥ* (J n)⁻¹)
    nlinarith
  have hBpos : 0 < B := by
    by_contra hneg
    push Not at hneg
    have h1 := hA.mul_dotProduct_le_dmlVarianceVec 0 ℓ
    have h2 : B * (ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ 0 *ᵥ ℓ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (hv0 0)
    nlinarith [mul_pos hc₀ hℓℓ]
  set cℓ : ℝ := c₀ * (ℓ ⬝ᵥ ℓ) / B with hcℓ
  have hcℓ0 : 0 < cℓ := by positivity
  have hvlow : ∀ n, cℓ ≤ ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ) := fun n => by
    have h := hA.mul_dotProduct_le_dmlVarianceVec n ℓ
    rw [← hB] at h
    rw [hcℓ, div_le_iff₀ hBpos]
    linarith
  -- `√N ℓ′(θ̃ − θ₀)` is bounded in probability
  have hθb : ∀ l, IsBoundedInProbability μ (fun (n : ℕ) ω => Real.sqrt (K * n) *
      (θh n ω l - θ₀ n l)) := fun l =>
    isBoundedInProbability_sqrt_mul_sub_of_vecJacobian_expansion hS hA.toVecLinearScoreAssumptions
      hwo l
  have hD : IsBoundedInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n))) := by
    have h := IsBoundedInProbability.sum Finset.univ fun l _ =>
      (hθb l).const_mul (c := fun _ => ℓ l) (C := |ℓ l|) fun _ => le_rfl
    convert h using 2 with n
    funext ω
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  -- `D − G` is a bounded combination of the Jacobian-form remainders
  set Cℓ : ℝ := ∑ i, |ℓ i| * c₀⁻¹ with hCℓ
  have hu : ∀ n l, |(ℓ ᵥ* (J n)⁻¹) l| ≤ Cℓ := fun n l => by
    simp only [vecMul, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_inv_apply_le_of_le_norm_mulVec hc₀ (hA.jacobian_lower n) i l) (abs_nonneg _)
  have hDG : IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n)) - (Real.sqrt (K * n))⁻¹ *
        ∑ j, -(ℓ ⬝ᵥ ((J n)⁻¹ *ᵥ vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω)))) ρ := by
    have h := IsBigOInProbability.sum Finset.univ (Eventually.of_forall hρ0) fun l _ =>
      (hw l).const_mul (Eventually.of_forall hρ0) (c := fun n => (ℓ ᵥ* (J n)⁻¹) l)
        (C := Cℓ) fun n => hu n l
    refine h.congr_left (Eventually.of_forall fun n ω => ?_)
    have hdet : IsUnit (J n).det :=
      (isUnit_iff_isUnit_det _).1 (hA.isUnit_vecJacobian n)
    have hl : (ℓ ᵥ* (J n)⁻¹) ᵥ* J n = ℓ := by
      rw [vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]
    set s := Real.sqrt (K * n)
    have hvec : (fun l => (J n *ᵥ (s • (θh n ω - θ₀ n))) l +
        s⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l) =
        J n *ᵥ (s • (θh n ω - θ₀ n)) + s⁻¹ • ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) := by
      funext l
      simp [Finset.sum_apply]
    have e1 : ∑ l, (ℓ ᵥ* (J n)⁻¹) l * ((J n *ᵥ (s • (θh n ω - θ₀ n))) l +
        s⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l) =
        (ℓ ᵥ* (J n)⁻¹) ⬝ᵥ (J n *ᵥ (s • (θh n ω - θ₀ n)) +
          s⁻¹ • ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω)) := by
      rw [← hvec]; rfl
    rw [e1, dotProduct_add, dotProduct_mulVec, hl, dotProduct_smul, dotProduct_smul,
      dotProduct_sum, smul_eq_mul, smul_eq_mul]
    have e2 : ∀ j, (ℓ ᵥ* (J n)⁻¹) ⬝ᵥ vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) =
        ℓ ⬝ᵥ ((J n)⁻¹ *ᵥ vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω)) := fun j =>
      (dotProduct_mulVec _ _ _).symm
    simp only [e2, Finset.sum_neg_distrib]
    ring
  -- the variance estimate
  have hquad : ∀ (M M' : Matrix (Fin d) (Fin d) ℝ), ℓ ⬝ᵥ (M *ᵥ ℓ) - ℓ ⬝ᵥ (M' *ᵥ ℓ) =
      ∑ a, ∑ b, (ℓ a * ℓ b) * (M a b - M' a b) := fun M M' => by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hW0 : TendstoInMeasure μ (fun (n : ℕ) ω => ℓ ⬝ᵥ (Vh n ω *ᵥ ℓ) -
      ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ)) atTop 0 := by
    have h := tendstoInMeasure_zero_sum Finset.univ fun a _ =>
      tendstoInMeasure_zero_sum Finset.univ fun b _ =>
        tendstoInMeasure_zero_const_mul (c := fun _ => ℓ a * ℓ b) (C := |ℓ a * ℓ b|)
          (hV0 a b) fun _ => le_rfl
    exact h.congr_left fun n => Eventually.of_forall fun ω => (hquad _ _).symm
  have hW : IsBigOInProbability μ (fun (n : ℕ) ω => ℓ ⬝ᵥ (Vh n ω *ᵥ ℓ) -
      ℓ ⬝ᵥ (dmlVarianceVec P ψa ψb θ₀ η₀ n *ᵥ ℓ)) a := by
    have h := IsBigOInProbability.sum Finset.univ (Eventually.of_forall ha0) fun a' _ =>
      IsBigOInProbability.sum Finset.univ (Eventually.of_forall ha0) fun b _ =>
        (hV a' b).const_mul (Eventually.of_forall ha0)
          (c := fun _ => ℓ a' * ℓ b) (C := |ℓ a' * ℓ b|) fun _ => le_rfl
    exact h.congr_left (Eventually.of_forall fun n ω => (hquad _ _).symm)
  exact isBigOInProbability_div_sqrt_sub_div_sqrt hcℓ0 hvlow hρ0 ha0 hD hDG hW0 hW

end Linear

/-! ### The variance clause of Theorem 3.3 -/

section Nonlinear

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}

/-- **The variance clause of Theorem 3.3, corrected form** (p. C29): under the moment
conditions of Theorem 3.3 (`Pₙ ψ(·; θ₀, η₀) = 0`, `c₀ ‖v‖ ≤ ‖J₀ v‖`, `|J₀,ᵢₗ| ≤ c₁`,
`Pₙ |ψᵢ(·; θ₀, η₀)|^q ≤ c₁^q` with `q > 2`, eigenvalues of `E ψψ′` at least `c₀`), if the
Jacobian-form remainder `(J₀ √N (θ̃ − θ₀))ₗ + N^{-1/2} ∑ⱼ ψₗ(Wⱼ; θ₀, η₀)` of `θ̃` (DML1 or DML2)
tends to `0` in probability and is `O_P(ρₙ)`, and the variance estimator `σ̂²ₙ` is consistent
and `σ̂²ₙ = σ²ₙ + O_P(aₙ)` entrywise, `σ²ₙ = J₀⁻¹ E[ψψ′] (J₀⁻¹)′`, then for every `ℓ ≠ 0`
`√N ℓ′(θ̃ − θ₀) / (ℓ′σ̂²ₙℓ)^{1/2} = N^{-1/2} ∑ⱼ ψ̄_ℓ(Wⱼ) + O_P(ρₙ + aₙ)`,
`ψ̄_ℓ = −ℓ′J₀⁻¹ ψ(·; θ₀, η₀) / (ℓ′σ²ₙℓ)^{1/2}`. The paper requires `σ̂² = σ² + o_P(ϱ_N)`
(a special case, with `aₙ = ϱ_N`); that requirement fails for the estimator of Theorem 3.2
(`not_tendstoInMeasure_dmlVarianceEst_sub_div_varrho`). Non-vacuity:
`isBigOInProbability_studentized_dotProduct_dml2_nonlinear_example`. -/
theorem isBigOInProbability_studentized_dotProduct_nonlinear_of_varianceRate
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
    (hwo : ∀ i, TendstoInMeasure μ (fun (n : ℕ) ω =>
      (J n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, ψ (θ₀ n) (η₀ n) (X n j ω) i) atTop 0)
    {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 ≤ ρ n)
    (hw : ∀ i, IsBigOInProbability μ (fun (n : ℕ) ω =>
      (J n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, ψ (θ₀ n) (η₀ n) (X n j ω) i) ρ)
    {Vh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (hV0 : ∀ i l, TendstoInMeasure μ (fun n ω => Vh n ω i l -
      nonlinearDmlVariance P ψ θ₀ η₀ J n i l) atTop 0)
    (hV : ∀ i l, IsBigOInProbability μ (fun n ω => Vh n ω i l -
      nonlinearDmlVariance P ψ θ₀ η₀ J n i l) a)
    {ℓ : Fin d → ℝ} (hℓ : ℓ ≠ 0) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (ℓ ⬝ᵥ (θh n ω - θ₀ n)) / Real.sqrt (ℓ ⬝ᵥ (Vh n ω *ᵥ ℓ)) -
      ((Real.sqrt (K * n))⁻¹ * ∑ j, -(ℓ ⬝ᵥ ((J n)⁻¹ *ᵥ ψ (θ₀ n) (η₀ n) (X n j ω)))) /
        Real.sqrt (ℓ ⬝ᵥ (nonlinearDmlVariance P ψ θ₀ η₀ J n *ᵥ ℓ)))
      (fun n => ρ n + a n) := by
  have hA := vecCLTAssumptions_encoded (P := P) hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ
  have h := isBigOInProbability_studentized_dotProduct_of_varianceRate
    (crossFitSample_indexNuisance hS) hA (θh := θh) (tendstoInMeasure_encoded_of_expansion hwo)
    hρ0 (fun l => (hw l).congr_left (Eventually.of_forall fun n ω => by
      simp only [vecJacobian_encoded, vecScore_encoded, id])) ha0
    (Vh := Vh) (fun i l => by simpa only [dmlVarianceVec_encoded] using hV0 i l)
    (fun i l => by simpa only [dmlVarianceVec_encoded] using hV i l) hℓ
  refine h.congr_left (Eventually.of_forall fun n ω => ?_)
  simp only [vecJacobian_encoded, vecScore_encoded, dmlVarianceVec_encoded, id]

end Nonlinear

/-! ### Corollary 3.2 under Theorem 3.3 -/

section Corollary32

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}

omit [MeasurableSpace 𝒵] in
/-- **Corollary 3.2 under Theorem 3.3** (p. C29, "Corollaries 3.1 and 3.2 continue to hold"),
algebraic form: if at `Pₙ` the score is efficient in the sense that
`ψ(·; θ₀, η₀) = A ℓ̃` `Pₙ`-a.e. for a matrix `A` and a square-integrable `ℓ̃` with
nonsingular information `Ĩ = Pₙ[ℓ̃ ℓ̃′]`, the matrix `J₀` (in the paper
`∂_θ Pₙ ψ(·; θ, η₀)|_{θ₀}`; here a free parameter, as in Theorem 3.3's statements in the
library) is nonsingular and equals `−Pₙ[ψ ℓ̃′]`, then the variance of Theorem 3.3 is the efficiency
bound: `σ² = J₀⁻¹ Pₙ[ψψ′] (J₀⁻¹)′ = Ĩ⁻¹`. The proof is that of the linear case
(`dmlVarianceVec_eq_inv_infoMatrix_of_efficient`) for the encoding of the influence term.
Non-vacuity: `nonlinearDmlVariance_signLawPi_eq_inv_infoMatrix`. -/
theorem nonlinearDmlVariance_eq_inv_infoMatrix_of_efficient
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {J : ℕ → Matrix (Fin d) (Fin d) ℝ} (n : ℕ) {ℓ : 𝒲 → Fin d → ℝ}
    (hℓ : ∀ i, MemLp (fun w => ℓ w i) 2 (P n)) (hI : IsUnit (infoMatrix (P n) ℓ))
    (hJu : IsUnit (J n)) {A : Matrix (Fin d) (Fin d) ℝ}
    (heff : ∀ᵐ w ∂(P n), ψ (θ₀ n) (η₀ n) w = A *ᵥ ℓ w)
    (hJ : ∀ i l, J n i l = -∫ w, ψ (θ₀ n) (η₀ n) w i * ℓ w l ∂(P n)) :
    nonlinearDmlVariance P ψ θ₀ η₀ J n = (infoMatrix (P n) ℓ)⁻¹ := by
  rw [← dmlVarianceVec_encoded (P := P)]
  refine dmlVarianceVec_eq_inv_infoMatrix_of_efficient n hℓ hI
    (by rwa [vecJacobian_encoded]) (A := A) ?_ ?_
  · simpa only [id, vecScore_encoded] using heff
  · intro i l
    rw [vecJacobian_encoded, hJ i l]
    simp only [id, vecScore_encoded]

/-- **Corollary 3.2 under Theorem 3.3, DML2** (p. C29): under the hypotheses of
`tendstoInDistribution_dml2_of_pooled_bound` (the pooled bound of Lemma 6.3 with a level
`ρₙ → 0`, and the moment conditions of Theorem 3.3), if at every `Pₙ` the score is efficient
in the sense of `nonlinearDmlVariance_eq_inv_infoMatrix_of_efficient`, then
`√N σₙ⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)` for any `σₙ` with `σₙ σₙ′ = Ĩₙ⁻¹`: the large-sample variance of
the DML2 estimator is the semiparametric efficiency bound. Non-vacuity:
`tendstoInDistribution_dml2_of_efficient_example`. -/
theorem tendstoInDistribution_dml2_of_pooled_bound_of_efficient (hK : 0 < K)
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
    {ℓ : ℕ → 𝒲 → Fin d → ℝ} (hℓ : ∀ n i, MemLp (fun w => ℓ n w i) 2 (P n))
    (hI : ∀ n, IsUnit (infoMatrix (P n) (ℓ n))) {A : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (heff : ∀ n, ∀ᵐ w ∂(P n), ψ (θ₀ n) (η₀ n) w = A n *ᵥ ℓ n w)
    (hJeff : ∀ n i l, J n i l = -∫ w, ψ (θ₀ n) (η₀ n) w i * ℓ n w l ∂(P n))
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ} (hσ : ∀ n, σ n * (σ n)ᵀ = (infoMatrix (P n) (ℓ n))⁻¹) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt (K * n) •
      ((σ n)⁻¹ *ᵥ (θh n ω - θ₀ n)))) atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  have hA := vecCLTAssumptions_encoded (P := P) hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ
  refine tendstoInDistribution_dml2_of_pooled_bound hK hS hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ hθm
    hρ hpool fun n => ?_
  have hJu : IsUnit (J n) := by
    have := hA.isUnit_vecJacobian n
    rwa [vecJacobian_encoded] at this
  rw [hσ n, ← nonlinearDmlVariance_eq_inv_infoMatrix_of_efficient n (hℓ n) (hI n) hJu
    (heff n) (hJeff n)]
  rfl

/-- **Corollary 3.2 under Theorem 3.3, DML1** (p. C29): as
`tendstoInDistribution_dml2_of_pooled_bound_of_efficient`, for the DML1 estimator
`θ̃ = K⁻¹ ∑ₖ θ̌ₖ` under the fold bounds of Lemma 6.3 (`tendstoInDistribution_dml1_of_fold_bound`).
Non-vacuity: the hypotheses other than efficiency are those of
`tendstoInDistribution_dml1_of_fold_bound`, exercised in
`tendstoInDistribution_dml1_of_fold_bound_example`, and efficiency holds there by
`nonlinearDmlVariance_signLawPi_eq_inv_infoMatrix`. -/
theorem tendstoInDistribution_dml1_of_fold_bound_of_efficient (hK : 0 < K)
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
    {ℓ : ℕ → 𝒲 → Fin d → ℝ} (hℓ : ∀ n i, MemLp (fun w => ℓ n w i) 2 (P n))
    (hI : ∀ n, IsUnit (infoMatrix (P n) (ℓ n))) {A : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (heff : ∀ n, ∀ᵐ w ∂(P n), ψ (θ₀ n) (η₀ n) w = A n *ᵥ ℓ n w)
    (hJeff : ∀ n i l, J n i l = -∫ w, ψ (θ₀ n) (η₀ n) w i * ℓ n w l ∂(P n))
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ} (hσ : ∀ n, σ n * (σ n)ᵀ = (infoMatrix (P n) (ℓ n))⁻¹) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt (K * n) •
      ((σ n)⁻¹ *ᵥ ((K : ℝ)⁻¹ • ∑ k, θc n ω k - θ₀ n))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  have hA := vecCLTAssumptions_encoded (P := P) hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ
  refine tendstoInDistribution_dml1_of_fold_bound hK hS hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ hθm
    hρ hfold fun n => ?_
  have hJu : IsUnit (J n) := by
    have := hA.isUnit_vecJacobian n
    rwa [vecJacobian_encoded] at this
  rw [hσ n, ← nonlinearDmlVariance_eq_inv_infoMatrix_of_efficient n (hℓ n) (hI n) hJu
    (heff n) (hJeff n)]
  rfl

end Corollary32

end EmpiricalProcess.DoubleML
