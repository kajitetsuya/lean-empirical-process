/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLMaximal
import EmpiricalProcess.Literature.DoubleMLVectorCLT

/-!
# Double/debiased machine learning with a non-linear score: Theorem 3.3 (DML1)

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

Theorem 3.3 (p. C29; proof p. C60) states that the DML1 and DML2 estimators for a non-linear
score `ψ(w; θ, η)` are asymptotically linear and Gaussian. Its proof (DML1) applies Lemma 6.3
to each fold and then argues as in the linear case (p. C57). This file carries out that step
for the DML1 estimator `θ̃ = K⁻¹ ∑ₖ θ̌ₖ`, along an arbitrary sequence of laws `Pₙ`.

## Main statements

* `tendstoInMeasure_mulVec_dml1_add_of_fold_bound`: the fold bounds of Lemma 6.3 with a rate
  `ρₙ → 0` give the Jacobian-form expansion
  `J₀ √N (θ̃ − θ₀) + N^{-1/2} ∑ᵢ ψ(Wᵢ; θ₀, η₀) → 0` in probability.
* `tendstoInDistribution_dml1_of_fold_bound`: from the fold bounds,
  `√N σ⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)`.
* `tendstoInDistribution_dml1_nonlinear`: **Theorem 3.3, DML1**, from the hypotheses of
  Lemma 6.3 with the maximal inequality
  (`tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal`) for every fold.
* `vecCLTAssumptions_encoded`: the influence term of a non-linear score written as a linear
  score (the nuisance index is `n`), so that the central limit theorem of Theorem 3.1
  (`tendstoInDistribution_of_vecJacobian_expansion`) applies.
* Non-vacuity: `tendstoInDistribution_dml1_of_fold_bound_example` (independent two-point
  coordinates, nontrivial limit). An example of `tendstoInDistribution_dml1_nonlinear` with all
  its hypotheses and a nontrivial limit is `tendstoInDistribution_dml1_nonlinear_example`
  (`EmpiricalProcess.Literature.DoubleMLExample`), with VC-type bounds for infinite parametric
  classes from `isVCType_of_lipschitz_param` and explicit level sequences.

## Deviations from the paper

* The remainder here is `o_P(1)`. The `O_P` form, with rate `Δ_N + √n (λ_N + λ′_N + ε_N)`
  (`Δ_N` bounding `vcMaximalDevBound`, which contains `σₙ √(2tₙ)`; see the paper finding in
  `EmpiricalProcess.Literature.DoubleMLMaximal`), is `isBigOInProbability_dml1_nonlinear`
  (`EmpiricalProcess.Literature.DoubleMLNonlinearDML2`); with the paper's rate `ρ_N` it is
  `isBigOInProbability_dml1_nonlinear_dmlNonlinearRate`
  (`EmpiricalProcess.Literature.DoubleMLNonlinearPaperRate`).
* Only the DML1 estimator is treated here. The DML2 estimator (pooled criterion
  `‖K⁻¹ ∑ₖ E_{n,k} ψ(W; θ, η̂ₖ)‖`) is `tendstoInDistribution_dml2_nonlinear`
  (`EmpiricalProcess.Literature.DoubleMLNonlinearDML2`); the variance part (`σ̂²`) and
  Corollary 3.1 for non-linear scores are in
  `EmpiricalProcess.Literature.DoubleMLNonlinearVariance`. Corollary 3.2 for non-linear scores
  is not treated.
* Norms on `ℝ^d` are sup norms; the paper's singular-value bounds give the hypotheses with
  `c₀/√d` in place of `c₀`, and the bound on the singular values of `J₀` by `c₁` is used only
  through `|J₀,ᵢₗ| ≤ c₁`. The fold estimates are assumed measurable.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

section Encoding

variable {d : ℕ} {𝒲 𝒵 : Type*} [MeasurableSpace 𝒲]

/-- The score covariance `Ωₙ = Pₙ[ψ(·; θ₀, η₀) ψ(·; θ₀, η₀)′]` of a (possibly non-linear) score,
the matrix of Assumption 3.4(d), p. C29. -/
noncomputable def nonlinearScoreCov (P : ℕ → Measure 𝒲) (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ)
    (θ₀ : ℕ → Fin d → ℝ) (η₀ : ℕ → 𝒵) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i l => ∫ w, ψ (θ₀ n) (η₀ n) w i * ψ (θ₀ n) (η₀ n) w l ∂(P n)

/-- The linear-score encoding of the influence term: the "nuisance" is the index `m ∈ ℕ`,
`ψᵃ(m, w) = J_m` and `ψᵇ(m, w) = ψ(w; θ₀ₘ, η₀ₘ) − J_m θ₀ₘ`, so that the linear score at
`(θ₀ₙ, n)` is `ψ(·; θ₀ₙ, η₀ₙ)` and its Jacobian is `Jₙ`. -/
def encodedScoreA (J : ℕ → Matrix (Fin d) (Fin d) ℝ) : ℕ → 𝒲 → Matrix (Fin d) (Fin d) ℝ :=
  fun m _ => J m

/-- See `encodedScoreA`. -/
def encodedScoreB (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) (θ₀ : ℕ → Fin d → ℝ) (η₀ : ℕ → 𝒵)
    (J : ℕ → Matrix (Fin d) (Fin d) ℝ) : ℕ → 𝒲 → Fin d → ℝ :=
  fun m w => ψ (θ₀ m) (η₀ m) w - J m *ᵥ θ₀ m

omit [MeasurableSpace 𝒲] in
lemma vecScore_encoded (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) (θ₀ : ℕ → Fin d → ℝ)
    (η₀ : ℕ → 𝒵) (J : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (w : 𝒲) :
    vecScore (encodedScoreA J) (encodedScoreB ψ θ₀ η₀ J) (θ₀ n) n w = ψ (θ₀ n) (η₀ n) w := by
  simp [vecScore, encodedScoreA, encodedScoreB]

lemma vecJacobian_encoded (P : ℕ → Measure 𝒲) [∀ n, IsProbabilityMeasure (P n)]
    (J : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    vecJacobian P (encodedScoreA (𝒲 := 𝒲) J) id n = J n := by
  funext i l
  simp [vecJacobian, encodedScoreA]

lemma vecScoreCov_encoded (P : ℕ → Measure 𝒲) (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ)
    (θ₀ : ℕ → Fin d → ℝ) (η₀ : ℕ → 𝒵) (J : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    vecScoreCov P (encodedScoreA J) (encodedScoreB ψ θ₀ η₀ J) θ₀ id n =
      nonlinearScoreCov P ψ θ₀ η₀ n := by
  funext i l
  simp only [vecScoreCov, nonlinearScoreCov, id, vecScore_encoded]

/-- **The influence term of a non-linear score as a linear score**: the conditions of the
vector central limit theorem (`VecCLTAssumptions`) hold for the encoding
(`encodedScoreA`, `encodedScoreB`) with the trivial nuisance sets `{n}` and `δ = 0`, given
`Pₙ ψ(·; θ₀, η₀) = 0`, `c₀ ‖v‖ ≤ ‖Jₙ v‖`, `|Jₙ,ᵢₗ| ≤ c₁`, `Pₙ |ψᵢ(·; θ₀, η₀)|^q ≤ c₁^q`
(`q > 2`) and `c₀ v′v ≤ v′ Ωₙ v`. Non-vacuity: it is applied in
`tendstoInDistribution_dml1_of_fold_bound_example`. -/
theorem vecCLTAssumptions_encoded {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)]
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ} (hc₀ : 0 < c₀)
    (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0) (hq : 2 < q)
    (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v)) :
    VecCLTAssumptions P (encodedScoreA J) (encodedScoreB ψ θ₀ η₀ J) θ₀ id (fun n => {n})
      c₀ c₁ q (fun _ => 0) where
  c₀_pos := hc₀
  two_le_q := hq.le
  tendsto_δ := tendsto_const_nhds
  measurable_ψa i l := measurable_from_prod_countable_right fun _ => by
    simp only [Function.uncurry, encodedScoreA]
    exact measurable_const
  measurable_ψb i := measurable_from_prod_countable_right fun m => by
    simp only [Function.uncurry, encodedScoreB, Pi.sub_apply]
    exact (hψm m i).sub measurable_const
  integral_score n i := by
    simp only [vecScore_encoded, id]
    exact congrFun (hm0 n) i
  jacobian_lower n v := by rw [vecJacobian_encoded]; exact hJ n v
  bias n i z hz := by
    rw [Set.mem_singleton_iff] at hz
    subst hz
    simp only [vecScore_encoded]
    have : ∫ w, ψ (θ₀ z) (η₀ z) w i ∂(P z) = 0 := congrFun (hm0 z) i
    rw [this, abs_zero, mul_zero]
  measurableSet_T n := MeasurableSet.singleton n
  mem_T n := Set.mem_singleton n
  integrable_score n i z hz := by
    rw [Set.mem_singleton_iff] at hz
    subst hz
    simpa only [vecScore_encoded] using hψq z i
  moment_score n i z hz := by
    rw [Set.mem_singleton_iff] at hz
    subst hz
    simpa only [vecScore_encoded] using hψqC z i
  integrable_ψa n i l z _ := by simp only [encodedScoreA]; exact integrable_const _
  moment_ψa n i l z _ := by
    simp only [encodedScoreA, integral_const, probReal_univ, one_smul]
    exact Real.rpow_le_rpow (abs_nonneg _) (hJ1 z i l) (by linarith)
  rate_jacobian n i l z hz := by
    rw [Set.mem_singleton_iff] at hz
    subst hz
    simp
  rate_score n i z hz := by
    rw [Set.mem_singleton_iff] at hz
    subst hz
    simp
  two_lt_q := hq
  variance_lower n v := by rw [vecScoreCov_encoded]; exact hΩ n v

end Encoding

/-! ### Theorem 3.3 for the DML1 estimator -/

section Theorem33

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}

omit [MeasurableSpace 𝒲] [MeasurableSpace 𝒵] in
/-- The fold term of the DML1 average: `J √n (θ − θ₀) + n^{-1/2} ∑_{i ∈ I_k} ψ(Wᵢ; θ₀, η₀) =
√n (E_{n,k} ψ(W; θ₀, η₀) + J (θ − θ₀))`. -/
lemma fold_term_eq_sqrt_mul_empMoment {n : ℕ} (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ)
    (θ₀ : Fin d → ℝ) (η₀ : 𝒵) (J : Matrix (Fin d) (Fin d) ℝ) (y : Fin K × Fin n → 𝒲)
    (k : Fin K) (θ : Fin d → ℝ) (i : Fin d) :
    (J *ᵥ (Real.sqrt n • (θ - θ₀))) i + (Real.sqrt n)⁻¹ * ∑ i' : Fin n, ψ θ₀ η₀ (y (k, i')) i =
      Real.sqrt n * (empMoment ψ (foldSample y k) θ₀ η₀ + J *ᵥ (θ - θ₀)) i := by
  have h : (Real.sqrt n)⁻¹ = Real.sqrt n * (n : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, Real.sqrt_div_self', one_div]
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.add_apply, h]
  simp only [empMoment, foldSample]
  ring

omit [MeasurableSpace 𝒲] [MeasurableSpace 𝒵] [IsProbabilityMeasure μ] in
/-- **The fold bounds of Lemma 6.3 give the Jacobian-form expansion** (the step from (A.28) to
(3.10) in the proof of Theorem 3.3, p. C60, "the proof is the same as that in the linear case",
p. C57, (A.18)–(A.22)): if for every fold `k`, with probability tending to one,
`√n ‖E_{n,k} ψ(W; θ₀, η₀) + J₀(θ̌ₖ − θ₀)‖ ≤ ρₙ` with `ρₙ → 0`, then for the DML1 estimator
`θ̃ = K⁻¹ ∑ₖ θ̌ₖ` and every coordinate `i`,
`(J₀ √N (θ̃ − θ₀))ᵢ + N^{-1/2} ∑ᵢ ψᵢ(Wᵢ; θ₀, η₀) → 0` in probability, `N = K n`.
Non-vacuity: through `tendstoInDistribution_dml1_of_fold_bound_example`. -/
theorem tendstoInMeasure_mulVec_dml1_add_of_fold_bound (hK : 0 < K)
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {θc : ℕ → Ω → Fin K → Fin d → ℝ} {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hfold : ∀ k, Tendsto (fun n => μ {ω | ρ n < Real.sqrt n *
      ‖empMoment ψ (foldSample (fun j => X n j ω) k) (θ₀ n) (η₀ n) +
        J n *ᵥ (θc n ω k - θ₀ n)‖}) atTop (𝓝 0)) (i : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      (J n *ᵥ (Real.sqrt (K * n) • ((K : ℝ)⁻¹ • ∑ k, θc n ω k - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, ψ (θ₀ n) (η₀ n) (X n j ω) i) atTop 0 := by
  have hk : ∀ k : Fin K, TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n *
      (empMoment ψ (foldSample (fun j => X n j ω) k) (θ₀ n) (η₀ n) +
        J n *ᵥ (θc n ω k - θ₀ n)) i) atTop 0 := by
    intro k
    rw [tendstoInMeasure_zero_iff_abs]
    intro e he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hfold k)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hρ.eventually (gt_mem_nhds he)] with n hn
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hi : |(empMoment ψ (foldSample (fun j => X n j ω) k) (θ₀ n) (η₀ n) +
        J n *ᵥ (θc n ω k - θ₀ n)) i| ≤ ‖empMoment ψ (foldSample (fun j => X n j ω) k) (θ₀ n)
          (η₀ n) + J n *ᵥ (θc n ω k - θ₀ n)‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (empMoment ψ (foldSample
        (fun j => X n j ω) k) (θ₀ n) (η₀ n) + J n *ᵥ (θc n ω k - θ₀ n)) i
    have hs := Real.sqrt_nonneg (n : ℝ)
    rw [abs_mul, abs_of_nonneg hs] at hω
    calc ρ n < e := hn
      _ ≤ _ := hω
      _ ≤ _ := mul_le_mul_of_nonneg_left hi hs
  have h := tendstoInMeasure_zero_const_mul (c := fun _ => (Real.sqrt K)⁻¹)
    (C := |(Real.sqrt K)⁻¹|) (tendstoInMeasure_zero_sum Finset.univ fun k _ => hk k)
    fun _ => le_rfl
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  have e := inv_sqrt_mul_sum_fold_eq hK n (J n) (θc n ω) (θ₀ n)
    (fun j => ψ (θ₀ n) (η₀ n) (X n j ω) i) i
  simp only at e ⊢
  rw [← e]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (fold_term_eq_sqrt_mul_empMoment ψ (θ₀ n) (η₀ n) (J n) (fun j => X n j ω) k
    (θc n ω k) i).symm

/-- **Theorem 3.3, DML1, from the fold bounds of Lemma 6.3** (p. C29): under the cross-fitting
scheme, if every fold estimate satisfies the high-probability bound of Lemma 6.3 with a rate
`ρₙ → 0`, `Pₙ ψ(·; θ₀, η₀) = 0`, `c₀ ‖v‖ ≤ ‖Jₙ v‖`, `|Jₙ,ᵢₗ| ≤ c₁`,
`Pₙ |ψᵢ(·; θ₀, η₀)|^q ≤ c₁^q` with `q > 2`, and all eigenvalues of `Ωₙ = Pₙ[ψψ′]` are at least
`c₀` (Assumption 3.4(d)), then for the DML1 estimator `θ̃ = K⁻¹ ∑ₖ θ̌ₖ` and any matrices `σₙ`
with `σₙ σₙ′ = Jₙ⁻¹ Ωₙ (Jₙ⁻¹)′`, `√N σₙ⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)`.

The central limit theorem is that of Theorem 3.1 (`tendstoInDistribution_of_vecJacobian_expansion`),
applied to the encoding of the influence term as a linear score
(`vecCLTAssumptions_encoded`). Non-vacuity: `tendstoInDistribution_dml1_of_fold_bound_example`.
-/
theorem tendstoInDistribution_dml1_of_fold_bound (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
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
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ n, σ n * (σ n)ᵀ = (J n)⁻¹ * nonlinearScoreCov P ψ θ₀ η₀ n * ((J n)⁻¹)ᵀ) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt (K * n) •
      ((σ n)⁻¹ *ᵥ ((K : ℝ)⁻¹ • ∑ k, θc n ω k - θ₀ n))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  have hA := vecCLTAssumptions_encoded (P := P) hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ
  have hS' : CrossFitSample μ K X P (fun n _ _ => n) :=
    { measurable_sample := hS.measurable_sample
      iIndepFun_sample := hS.iIndepFun_sample
      map_sample := hS.map_sample
      measurable_nuisance := fun _ _ => measurable_const
      indepFun_nuisance := fun n _ => indepFun_const_left n _ }
  have hθm' : ∀ n, Measurable fun ω => (K : ℝ)⁻¹ • ∑ k, θc n ω k := fun n =>
    (measurable_const_smul ((K : ℝ)⁻¹)).comp (Finset.measurable_sum _ fun k _ => hθm n k)
  refine tendstoInDistribution_of_vecJacobian_expansion hK hS' hA hθm' (fun i => ?_) fun n => ?_
  · have h := tendstoInMeasure_mulVec_dml1_add_of_fold_bound hK hρ hfold i
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [vecJacobian_encoded, vecScore_encoded, id]
  · rw [hσ n]
    simp only [dmlVarianceVec, vecJacobian_encoded, vecScoreCov_encoded]

/-- **Theorem 3.3, DML1** (p. C29; proof p. C60): the DML1 estimator for a non-linear score is
asymptotically normal, `√N σ⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)` along an arbitrary sequence of laws `Pₙ`,
with `σ² = J₀⁻¹ E[ψψ′] (J₀⁻¹)′` and any `σ` with `σσ′ = σ²`, under: the cross-fitting scheme
(`CrossFitSample`, `K` folds of size `n`, `N = K n`); for each fold the hypotheses of
`tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal` (Lemma 6.3 with the maximal
inequality: identification, linearization, entropy and envelope conditions for the score
class and the difference class, and the levels `ι_N`, `Δ_N`); the rate
`ρₙ = 2Δₙ + √n (2(λₙ + λ′ₙ) + εₙ) → 0`; `|J₀,ᵢₗ| ≤ c₁`; `Pₙ |ψᵢ(·; θ₀, η₀)|^q ≤ c₁^q` with
`q > 2`; and all eigenvalues of `E[ψψ′]` at least `c₀` (Assumption 3.4(d)).

Deviations: the remainder is `o_P(1)` (the `O_P` form is `isBigOInProbability_dml1_nonlinear`,
and DML2 is `tendstoInDistribution_dml2_nonlinear`, both in
`EmpiricalProcess.Literature.DoubleMLNonlinearDML2`); the paper's assumptions enter in the
forms of `ScoreClassConditions` and of
Lemma 6.3 (sup norms, `c₀/√d` for the paper's singular-value bounds). The measurability of the
fold estimates is assumed (for the convergence in distribution).

Non-vacuity: `tendstoInDistribution_dml1_nonlinear_example`
(`EmpiricalProcess.Literature.DoubleMLExample`), with all hypotheses, explicit level sequences
and a nontrivial limit; the step from the fold bounds is also exercised in
`tendstoInDistribution_dml1_of_fold_bound_example`. -/
theorem tendstoInDistribution_dml1_nonlinear (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {Θ : ℕ → Set (Fin d → ℝ)} {T : ℕ → Set 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ}
    {ε r ι τ lam lam' Δ R : ℕ → ℝ} {θc : ℕ → Ω → Fin K → Fin d → ℝ}
    (hc₀ : 0 < c₀) (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0)
    (hΘ : ∀ n θ, ‖θ - θ₀ n‖ ≤ R n → θ ∈ Θ n)
    (hident : ∀ n, ∀ θ ∈ Θ n,
      min ‖J n *ᵥ (θ - θ₀ n)‖ c₀ ≤ 2 * ‖popMoment (P n) ψ θ (η₀ n)‖)
    (hI1 : ∀ n, ∀ θ ∈ Θ n, ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - popMoment (P n) ψ θ (η₀ n)‖ ≤ r n)
    (hlin : ∀ n, ∀ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n → ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - J n *ᵥ (θ - θ₀ n)‖ ≤ lam n + lam' n)
    (hθc : ∀ n ω k, θc n ω k ∈ Θ n) (hθm : ∀ n k, Measurable fun ω => θc n ω k)
    (hopt : ∀ n ω k, ∀ θ ∈ Θ n,
      ‖empMoment ψ (foldSample (fun j => X n j ω) k) (θc n ω k) (Z n k ω)‖ ≤
        ‖empMoment ψ (foldSample (fun j => X n j ω) k) θ (Z n k ω)‖ + ε n)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    (hτR : Tendsto (fun n : ℕ => Real.sqrt n * min (τ n) (R n)) atTop atTop)
    (hsmall : ∀ᶠ n in atTop, 2 * (ε n + 2 * r n + 2 * ι n) ≤ c₀ * τ n)
    (hτ1 : ∀ᶠ n in atTop, τ n < 1)
    (hTm : ∀ n, MeasurableSet (T n)) (hη₀T : ∀ n, η₀ n ∈ T n) (hθ₀Θ : ∀ n, θ₀ n ∈ Θ n)
    {F₁ : ℕ → 𝒵 → 𝒲 → ℝ} {A₁ v₁ q₁ m₁ : ℝ} {a₁ σ₁ : ℕ → ℝ}
    (hC₁ : ScoreClassConditions P (fun _ => ψ) Θ T F₁ A₁ v₁ q₁ m₁ a₁ σ₁)
    {F₂ : ℕ → 𝒵 → 𝒲 → ℝ} {A₂ v₂ q₂ m₂ : ℝ} {a₂ σ₂ : ℕ → ℝ}
    (hC₂ : ScoreClassConditions P (fun n θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w)
      (fun n => Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) T F₂ A₂ v₂ q₂ m₂ a₂ σ₂)
    {C : ℝ} (hψ0 : ∀ n j, ∫ w, ψ (θ₀ n) (η₀ n) w j ^ 2 ∂(P n) ≤ C)
    {t γ : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop) (hγ0 : ∀ n, 0 < γ n)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hι : ∀ᶠ n in atTop,
      vcMaximalDevBound A₁ v₁ (a₁ n) (σ₁ n) m₁ q₁ n (t n) (γ n) ≤ Real.sqrt n * ι n)
    (hΔ : ∀ᶠ n in atTop, vcMaximalDevBound A₂ v₂ (a₂ n) (σ₂ n) m₂ q₂ n (t n) (γ n) ≤ Δ n)
    (hρ : Tendsto (fun n : ℕ => 2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) + ε n)) atTop
      (𝓝 0))
    (hq : 2 < q) (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v))
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ n, σ n * (σ n)ᵀ = (J n)⁻¹ * nonlinearScoreCov P ψ θ₀ η₀ n * ((J n)⁻¹)ᵀ) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt (K * n) •
      ((σ n)⁻¹ *ᵥ ((K : ℝ)⁻¹ • ∑ k, θc n ω k - θ₀ n))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  have hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i := fun n i =>
    (hC₁.measurable_score n (θ₀ n) i).comp (measurable_const.prodMk measurable_id)
  refine tendstoInDistribution_dml1_of_fold_bound hK hS hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ hθm
    hρ (fun k => ?_) hσ
  exact tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal ψ
    (S := fun n ω => foldSample (fun j => X n j ω) k) (Zh := fun n ω => Z n k ω)
    (θc := fun n ω => θc n ω k) hc₀ hJ hm0 hΘ hident hI1 hlin (fun n ω => hθc n ω k)
    (fun n ω => hopt n ω k) (hZT k) hτR hsmall hτ1
    (fun n => measurable_foldSample (hS.measurable_sample n) k)
    (fun n => map_foldSample_eq_pi (hS.measurable_sample n) (hS.iIndepFun_sample n)
      (hS.map_sample n) k)
    (fun n => hS.measurable_nuisance n k) (fun n => hS.indepFun_nuisance n k) hTm hη₀T hθ₀Θ
    hC₁ hC₂ hψ0 ht0 ht hγ0 hγ hι hΔ

end Theorem33

/-! ### Non-vacuity -/

section Example

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Non-vacuity of `tendstoInDistribution_dml1_of_fold_bound`**, with a nontrivial conclusion:
the score `ψ(w; θ, η) = w − θ` on `ℝ^d` under the law of `d` independent two-point coordinates
(`J₀ = −I`, `E ψψ′ = I`, `c₀ = c₁ = 1`, `q = 3`), the fold means as fold estimates (for which
the fold bound of Lemma 6.3 holds with `ρ = 0`), and `σ = I`: `√N θ̃ ⇝ N(0, I_d)`. The nuisance
is trivial and the score is linear, so the example does not exercise Lemma 6.3 itself. -/
theorem tendstoInDistribution_dml1_of_fold_bound_example {d : ℕ}
    {Y : ℕ × ℕ × ℕ → Ω → Fin d → ℝ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hlaw : ∀ i, μ.map (Y i) = signLawPi d) {K : ℕ} (hK : 0 < K) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt (K * n) •
      ((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ *ᵥ ((K : ℝ)⁻¹ • ∑ k : Fin K,
        (fun r => (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r) - 0))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  have hcov : ∀ n, nonlinearScoreCov (fun _ => signLawPi d)
      (fun (θ : Fin d → ℝ) (_ : Unit) (w : Fin d → ℝ) => w - θ) (fun _ => 0) (fun _ => ()) n =
        1 := fun n => by
    funext i l
    simp only [nonlinearScoreCov, sub_zero]
    rw [integral_mul_eval_signLawPi, Matrix.one_apply]
  refine tendstoInDistribution_dml1_of_fold_bound hK (crossFitSample_of_iid hY hind hlaw K)
    (ψ := fun (θ : Fin d → ℝ) (_ : Unit) (w : Fin d → ℝ) => w - θ) (θ₀ := fun _ => 0)
    (η₀ := fun _ => ()) (J := fun _ => -1) (c₀ := 1) (c₁ := 1) (q := 3) one_pos
    (fun n v => by rw [neg_mulVec, one_mulVec, norm_neg, one_mul])
    (fun n i l => by by_cases h : i = l <;> simp [Matrix.neg_apply, h])
    (fun n i => by simpa using measurable_pi_apply i)
    (fun n => by
      funext i
      have h := integral_comp_eval_signLawPi (d := d) (f := id) measurable_id i
      simpa [popMoment] using h)
    (by norm_num)
    (fun n i => by simpa using integrable_comp_eval_signLawPi (fun x => |x| ^ (3 : ℝ)) i)
    (fun n i => by
      simp only [sub_zero]
      rw [integral_comp_eval_signLawPi (f := fun x => |x| ^ (3 : ℝ))
        ((continuous_abs.measurable).pow_const _)]
      norm_num)
    (fun n v => by rw [hcov, one_mulVec, one_mul])
    (θc := fun n ω k r => (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)
    (fun n k => measurable_pi_iff.2 fun r => measurable_const.mul
      (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
        (measurable_pi_apply r).comp (hY (n, k, i))))
    (ρ := fun _ => 0) tendsto_const_nhds (fun k => ?_) (σ := fun _ => 1) (fun n => ?_)
  · have hz : ∀ (n : ℕ) (ω : Ω), empMoment
        (fun (θ : Fin d → ℝ) (_ : Unit) (w : Fin d → ℝ) => w - θ)
        (foldSample (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) k) 0 () +
        (-1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ
          ((fun r => (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r) - 0) = 0 := fun n ω => by
      funext r
      simp [empMoment, foldSample, neg_mulVec]
    simp only [hz, norm_zero, mul_zero, lt_self_iff_false, Set.ofPred_false, measure_empty]
    exact tendsto_const_nhds
  · rw [hcov, Matrix.inv_eq_left_inv (B := -1) (by simp)]
    simp

end Example

end EmpiricalProcess.DoubleML
