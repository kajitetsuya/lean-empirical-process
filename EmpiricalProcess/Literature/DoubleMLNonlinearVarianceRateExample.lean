/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLNonlinearVarianceRate
import EmpiricalProcess.Literature.DoubleMLNonlinearDML2Example

/-!
# Double machine learning with a non-linear score: examples for the variance clause with a
# rate and for Corollary 3.2

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

Non-vacuity of the statements of `EmpiricalProcess.Literature.DoubleMLNonlinearVarianceRate`
in the example of `EmpiricalProcess.Literature.DoubleMLNonlinearDML2Example`: `d = 1`,
observations with the two-point law `(δ₁ + δ₋₁)/2`, `K` folds of size `n`, the trivial
nuisance, the score `ψ(w; θ) = w − θ` on `Θ = [−1, 1]`, `θ₀ = 0`, `J₀ = −1`, the DML2 estimate
`θ̃` (the clamped mean of the fold means) and the plug-in variance estimator
`σ̂² = Ĵ⁻¹ K⁻¹ ∑ₖ E_{n,k}[ψ(W; θ̃)²] (Ĵ⁻¹)′`, `Ĵ = −1`.

## Main statements

* `isBigOInProbability_dmlVarianceEstVec_clamp_example`: `σ̂² = σ² + O_P(N^{-1/3})` in the
  example (`q = 3`), from the rate form of Theorem 3.2 at the DML2 estimate.
* `isBigOInProbability_studentized_dotProduct_dml2_nonlinear_example`: the corrected variance
  clause of Theorem 3.3 with every hypothesis discharged: the studentized `ℓθ̃` equals its
  linear term up to `O_P(2Δ_N + N^{-1/3})`, `Δ_N → 0` the level of the maximal inequality.
* `nonlinearDmlVariance_signLawPi_eq_inv_infoMatrix`: Corollary 3.2 (algebraic) for the score
  `w − θ` on `d` independent two-point coordinates (`ℓ̃(w) = w`, `A = I`, `Ĩ = I`).
* `tendstoInDistribution_dml2_of_efficient_example`: Corollary 3.2 under Theorem 3.3 for DML2,
  every hypothesis discharged, with the nontrivial conclusion `√N θ̃ ⇝ N(0, 1)`.

As in the underlying example, the score is linear in `θ` and the nuisance is trivial; the
efficiency hypotheses are checked as identities, without exhibiting a semiparametric model in
which `ℓ̃` is the efficient score.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixOrder

/-! ### Corollary 3.2, algebraic form -/

/-- **Non-vacuity of Corollary 3.2 under Theorem 3.3** (algebraic form,
`nonlinearDmlVariance_eq_inv_infoMatrix_of_efficient`): for `d` independent two-point
coordinates and the score `ψ(w; θ) = w − θ`, the efficiency hypotheses hold with `ℓ̃(w) = w`,
`A = I`, `J₀ = −I = −P[ψ ℓ̃′]`, and the conclusion is `σ² = Ĩ⁻¹`. -/
theorem nonlinearDmlVariance_signLawPi_eq_inv_infoMatrix (d n : ℕ) :
    nonlinearDmlVariance (fun _ => signLawPi d)
      (fun (θ : Fin d → ℝ) (_ : Unit) (w : Fin d → ℝ) => w - θ) (fun _ => 0) (fun _ => ())
      (fun _ => -1) n = (infoMatrix (signLawPi d) (fun w => w))⁻¹ := by
  have hL2 : ∀ i, MemLp (fun w : Fin d → ℝ => w i) 2 (signLawPi d) := fun i => by
    rw [memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable]
    exact integrable_comp_eval_signLawPi (fun x => x ^ 2) i
  refine nonlinearDmlVariance_eq_inv_infoMatrix_of_efficient (P := fun _ => signLawPi d) n
    (ℓ := fun w => w) hL2 (by rw [infoMatrix_signLawPi]; exact isUnit_one) isUnit_one.neg
    (A := 1) (Eventually.of_forall fun w => by simp) fun i l => ?_
  have h := integral_mul_eval_signLawPi (d := d) i l
  simp only [sub_zero]
  rw [h]
  by_cases hil : i = l <;> simp [hil, Matrix.neg_apply]

section Examples

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ### Corollary 3.2 with Theorem 3.3 -/

/-- **Non-vacuity of Corollary 3.2 under Theorem 3.3, DML2**
(`tendstoInDistribution_dml2_of_pooled_bound_of_efficient`), every hypothesis discharged: in
the example of `tendstoInDistribution_dml2_nonlinear_example`, with `ℓ̃(w) = w`, `A = 1`,
`Ĩ = 1` and `σ = 1`, `√(Kn) θ̃ ⇝ N(0, 1)`. -/
theorem tendstoInDistribution_dml2_of_efficient_example {Y : ℕ × ℕ × ℕ → Ω → Fin 1 → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLawPi 1)
    {K : ℕ} (hK : 0 < K) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt (K * n) •
      ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ ((fun r => max (-1) (min 1 ((K : ℝ)⁻¹ *
        ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) - 0))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  have hΔ := tendsto_vcMaximalDevBound_nonlinearExampleRadius 6 1
  have hL2 : ∀ (n : ℕ) i, MemLp (fun w : Fin 1 → ℝ => w i) 2 (signLawPi 1) := fun _ i => by
    rw [memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable]
    exact integrable_comp_eval_signLawPi (fun x => x ^ 2) i
  exact tendstoInDistribution_dml2_of_pooled_bound_of_efficient hK
    (crossFitSample_of_iid hY hind hlaw K)
    (ψ := fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ) (θ₀ := fun _ => 0)
    (η₀ := fun _ => ()) (J := fun _ => -1) (c₀ := 1) (c₁ := 1) (q := 3) one_pos
    (fun _ v => one_mul_norm_le_norm_neg_one_mulVec v)
    (fun n i l => by by_cases h : i = l <;> simp [Matrix.neg_apply, h])
    (fun n i => by simpa using measurable_pi_apply i)
    (fun _ => by rw [popMoment_signLawPi_sub, neg_zero]) (by norm_num)
    (fun n i => by simpa using integrable_comp_eval_signLawPi (fun x => |x| ^ (3 : ℝ)) i)
    (fun n i => by
      simp only [sub_zero]
      rw [integral_comp_eval_signLawPi (f := fun x => |x| ^ (3 : ℝ))
        ((continuous_abs.measurable).pow_const _)]
      norm_num)
    (fun n v => by rw [nonlinearScoreCov_signLawPi_sub_one, one_mulVec, one_mul])
    (fun n => measurable_clamp_pooledMean hY K n) (by simpa using hΔ.const_mul 2)
    (tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal_example hY hind
      hlaw hK)
    (ℓ := fun _ w => w) hL2 (fun _ => by rw [infoMatrix_signLawPi]; exact isUnit_one)
    (A := fun _ => 1) (fun _ => Eventually.of_forall fun w => by simp)
    (fun n i l => by
      have h := integral_mul_eval_signLawPi (d := 1) i l
      simp only [sub_zero]
      rw [h]
      by_cases hil : i = l <;> simp [hil, Matrix.neg_apply])
    (σ := fun _ => 1) (fun _ => by rw [infoMatrix_signLawPi]; simp)

/-! ### The variance clause with a rate -/

/-- **`σ̂² = σ² + O_P(N^{-1/3})` in the example**: the rate form of Theorem 3.2
(`isBigOInProbability_dmlVarianceEstVec_sub_varrho`, `q = 3`, `r_N = r′_N = 0`) at the DML2
estimate, which is `√N`-consistent by Theorem 3.3
(`isBoundedInProbability_sqrt_mul_sub_nonlinear_of_expansion`). -/
lemma isBigOInProbability_dmlVarianceEstVec_clamp_example {Y : ℕ × ℕ × ℕ → Ω → Fin 1 → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLawPi 1)
    {K : ℕ} (hK : 0 < K) (a b : Fin 1) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      dmlVarianceEstVec (fun (_ : Unit) _ => (-1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ w => w)
        (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ())
        (fun r => max (-1) (min 1 ((K : ℝ)⁻¹ *
          ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) a b -
        nonlinearDmlVariance (fun _ => signLawPi 1)
          (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ) (fun _ => 0) (fun _ => ())
          (fun _ => -1) n a b)
      (fun n => ((K : ℝ) * n) ^ (-min (1 - 2 / (3 : ℝ)) (1 / 2)) + 0 + 0) := by
  have hS := crossFitSample_of_iid hY hind hlaw K
  have hθ := fun l => isBoundedInProbability_sqrt_mul_sub_nonlinear_of_expansion hS
    (ψ := fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ) (θ₀ := fun _ => 0)
    (η₀ := fun _ => ()) (J := fun _ => -1) (c₀ := 1) (c₁ := 1) (q := 3) one_pos
    (fun _ v => one_mul_norm_le_norm_neg_one_mulVec v)
    (fun n i l => by by_cases h : i = l <;> simp [Matrix.neg_apply, h])
    (fun n i => by simpa using measurable_pi_apply i)
    (fun _ => by rw [popMoment_signLawPi_sub, neg_zero]) (by norm_num)
    (fun n i => by simpa using integrable_comp_eval_signLawPi (fun x => |x| ^ (3 : ℝ)) i)
    (fun n i => by
      simp only [sub_zero]
      rw [integral_comp_eval_signLawPi (f := fun x => |x| ^ (3 : ℝ))
        ((continuous_abs.measurable).pow_const _)]
      norm_num)
    (fun n v => by rw [nonlinearScoreCov_signLawPi_sub_one, one_mulVec, one_mul])
    (tendstoInMeasure_mulVec_dml2_add_example hY hind hlaw hK) l
  have h := isBigOInProbability_dmlVarianceEstVec_sub_varrho hK hS
    (vecCLTAssumptions_signLawPi 1).toVecLinearScoreAssumptions (by norm_num)
    (fun k => by simp) (r := fun _ => 0) (r' := fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun n i l z _ => by simp) (fun n i z _ => by simp) hθ a b
  simpa only [dmlVarianceVec_signLawPi, nonlinearDmlVariance_signLawPi_sub] using h

/-- **Non-vacuity of the corrected variance clause of Theorem 3.3, DML2**
(`isBigOInProbability_studentized_dotProduct_nonlinear_of_varianceRate`), every hypothesis
discharged: in the example of `tendstoInDistribution_dml2_nonlinear_example`, with the plug-in
`σ̂²` (`σ̂² = σ² + O_P(N^{-1/3})`, `isBigOInProbability_dmlVarianceEstVec_clamp_example`) and
the Jacobian-form remainder `O_P(2Δ_N)` from the pooled bound of Lemma 6.3, for every `ℓ ≠ 0`
the studentized statistic `√N ℓθ̃ / (ℓσ̂²ℓ)^{1/2}` equals `N^{-1/2} ∑ⱼ ℓWⱼ / |ℓ|` up to
`O_P(2Δ_N + N^{-1/3})`. -/
theorem isBigOInProbability_studentized_dotProduct_dml2_nonlinear_example
    {Y : ℕ × ℕ × ℕ → Ω → Fin 1 → ℝ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hlaw : ∀ i, μ.map (Y i) = signLawPi 1) {K : ℕ} (hK : 0 < K) {ℓ : Fin 1 → ℝ}
    (hℓ : ℓ ≠ 0) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (ℓ ⬝ᵥ ((fun r => max (-1) (min 1 ((K : ℝ)⁻¹ *
          ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) - 0)) /
        Real.sqrt (ℓ ⬝ᵥ (dmlVarianceEstVec
          (fun (_ : Unit) _ => (-1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ w => w)
          (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ())
          (fun r => max (-1) (min 1 ((K : ℝ)⁻¹ *
            ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) *ᵥ ℓ)) -
      ((Real.sqrt (K * n))⁻¹ * ∑ j : Fin K × Fin n,
          -(ℓ ⬝ᵥ ((-1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ (Y (n, j.1, j.2) ω - 0)))) /
        Real.sqrt (ℓ ⬝ᵥ (nonlinearDmlVariance (fun _ => signLawPi 1)
          (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ) (fun _ => 0)
          (fun _ => ()) (fun _ => -1) n *ᵥ ℓ)))
      (fun n => 2 * vcMaximalDevBound 6 1 (nonlinearExampleRadius n)
          (nonlinearExampleRadius n) 1 4 n (nonlinearExampleScale n ^ 4)
          (nonlinearExampleScale n ^ 4)⁻¹ + ((K : ℝ) * n) ^ (-(1 / 3 : ℝ))) := by
  have hS := crossFitSample_of_iid hY hind hlaw K
  have hΔ0 : ∀ n : ℕ, 0 ≤ 2 * vcMaximalDevBound 6 1 (nonlinearExampleRadius n)
      (nonlinearExampleRadius n) 1 4 n (nonlinearExampleScale n ^ 4)
      (nonlinearExampleScale n ^ 4)⁻¹ := fun n =>
    mul_nonneg zero_le_two (vcMaximalDevBound_nonneg _ _ _ (nonlinearExampleRadius_pos n).le
      zero_le_one _ _ (pow_nonneg (nonlinearExampleScale_pos n).le 4)
      (inv_nonneg.2 (pow_nonneg (nonlinearExampleScale_pos n).le 4)))
  have hpool := tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal_example
    hY hind hlaw hK
  simp only [mul_zero, add_zero] at hpool
  have hw := fun i => isBigOInProbability_mulVec_dml2_add_of_pooled_bound hK
    (X := fun n (j : Fin K × Fin n) => Y (n, j.1, j.2))
    (ψ := fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ) (θ₀ := fun _ => 0)
    (η₀ := fun _ => ()) (J := fun _ => -1) hpool (Eventually.of_forall hΔ0) i
  have hV := isBigOInProbability_dmlVarianceEstVec_clamp_example hY hind hlaw hK
  have hmin : min (1 - 2 / (3 : ℝ)) (1 / 2) = 1 / 3 := by norm_num
  simp only [hmin, add_zero] at hV
  exact isBigOInProbability_studentized_dotProduct_nonlinear_of_varianceRate hS
    (ψ := fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ) (θ₀ := fun _ => 0)
    (η₀ := fun _ => ()) (J := fun _ => -1) (c₀ := 1) (c₁ := 1) (q := 3) one_pos
    (fun _ v => one_mul_norm_le_norm_neg_one_mulVec v)
    (fun n i l => by by_cases h : i = l <;> simp [Matrix.neg_apply, h])
    (fun n i => by simpa using measurable_pi_apply i)
    (fun _ => by rw [popMoment_signLawPi_sub, neg_zero]) (by norm_num)
    (fun n i => by simpa using integrable_comp_eval_signLawPi (fun x => |x| ^ (3 : ℝ)) i)
    (fun n i => by
      simp only [sub_zero]
      rw [integral_comp_eval_signLawPi (f := fun x => |x| ^ (3 : ℝ))
        ((continuous_abs.measurable).pow_const _)]
      norm_num)
    (fun n v => by rw [nonlinearScoreCov_signLawPi_sub_one, one_mulVec, one_mul])
    (tendstoInMeasure_mulVec_dml2_add_example hY hind hlaw hK) hΔ0 hw
    (fun n => Real.rpow_nonneg (by positivity) _)
    (tendstoInMeasure_dmlVarianceEstVec_clamp_example hY hind hlaw hK) hV hℓ

end Examples

end EmpiricalProcess.DoubleML
