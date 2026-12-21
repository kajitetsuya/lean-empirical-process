/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLNonlinearVariance
import EmpiricalProcess.Literature.DoubleMLExample

/-!
# Double machine learning with a non-linear score: examples for DML2 and the rates

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

Non-vacuity of Theorem 3.3 for the DML2 estimator (`tendstoInDistribution_dml2_nonlinear`) and
of the `O_P` forms (`isBigOInProbability_dml2_nonlinear`, `isBigOInProbability_dml1_nonlinear`),
in the example of `EmpiricalProcess.Literature.DoubleMLExample`: `d = 1`, observations with the
two-point law `(δ₁ + δ₋₁)/2`, `K` folds of size `n`, the trivial nuisance, the score
`ψ(w; θ) = w − θ` on `Θ = [−1, 1]`, `θ₀ = 0`, `J₀ = −1`, `E ψ² = 1`, `σ = 1`, and the level
sequences `τₙ = n^{-1/4}`, `tₙ = n^{1/8}`, `γₙ = n^{-1/8}`, `ι_N = b₁ₙ/√n`, `Δ_N = b₂ₙ` of that
file (`b₁ₙ`, `b₂ₙ` the deviation levels of the maximal inequality for the score class and the
difference class). The DML2 estimate is the mean of the fold means clamped to `[−1, 1]`, which
minimizes the pooled criterion `|K⁻¹ ∑ₖ E_{n,k} W − θ|` over `Θ` exactly (`ε_N = 0`).

## Main statements

* `tendstoInDistribution_dml2_nonlinear_example`: `√(Kn) θ̃ ⇝ N(0, 1)` for the DML2 estimate,
  with every hypothesis of `tendstoInDistribution_dml2_nonlinear` discharged.
* `isBigOInProbability_dml2_nonlinear_example`, `isBigOInProbability_dml1_nonlinear_example`:
  the remainder `√N σ⁻¹ θ̃ − N^{-1/2} ∑ⱼ ψ̄(Wⱼ)` is `O_P(Δ_N)` with `Δ_N = b₂ₙ → 0`, for DML2
  and DML1. In this example the remainder vanishes almost surely (the estimates are the sample
  means), so the content is that all hypotheses hold together.
* `tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal_example`: Lemma 6.3
  for the pooled criterion with the maximal inequality, every hypothesis discharged.
* `tendsto_measure_abs_dotProduct_sub_le_dml2_nonlinear_example`,
  `tendstoInDistribution_sqrt_inv_studentized_dml2_nonlinear_example`: the variance part of
  Theorem 3.3 and Corollary 3.1 for DML2 with the plug-in estimator
  `σ̂² = Ĵ⁻¹ K⁻¹ ∑ₖ E_{n,k}[ψ(W; θ̃)²] (Ĵ⁻¹)′`, `Ĵ = −1`, whose consistency is derived (from the
  consistency of `θ̃` given by Theorem 3.3); nontrivial conclusions (coverage tends to
  `Pr(|G| ≤ z)`; `√N (σ̂²)^{-1/2} θ̃ ⇝ N(0, 1)`).

As in `EmpiricalProcess.Literature.DoubleMLExample`, the example is linear in `θ` and the
nuisance is trivial: it exercises the entropy, envelope, moment and rate conditions with
infinite classes, not the orthogonality conditions.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixOrder

/-! ### The pooled criterion of the score `w − θ` -/

section Score

/-- `K⁻¹ ∑ₖ E_{n,k} ψ(W; θ) = K⁻¹ ∑ₖ E_{n,k} W − θ` for `ψ(w; θ) = w − θ`, `n, K ≥ 1`. -/
lemma pooledEmpMoment_sub_eq {d K n : ℕ} (hK : 0 < K) (hn : 0 < n)
    (y : Fin K × Fin n → Fin d → ℝ) (z : Fin K → Unit) (θ : Fin d → ℝ) :
    pooledEmpMoment (fun (θ : Fin d → ℝ) (_ : Unit) (w : Fin d → ℝ) => w - θ) y z θ =
      (fun r => (K : ℝ)⁻¹ * ∑ k, (n : ℝ)⁻¹ * ∑ i, y (k, i) r) - θ := by
  simp only [pooledEmpMoment, fun k => empMoment_sub_eq hn (foldSample y k) θ (z k),
    Finset.sum_sub_distrib, smul_sub, inv_smul_sum_const hK θ]
  congr 1
  funext r
  simp [foldSample, Finset.sum_apply]

/-- The clamped mean of the fold means minimizes the pooled criterion over the unit ball
exactly. -/
lemma norm_pooledEmpMoment_clamp_le {d K n : ℕ} (hK : 0 < K) (y : Fin K × Fin n → Fin d → ℝ)
    (z : Fin K → Unit) (θ : Fin d → ℝ) (hθ : θ ∈ Metric.closedBall (0 : Fin d → ℝ) 1) :
    ‖pooledEmpMoment (fun (θ : Fin d → ℝ) (_ : Unit) (w : Fin d → ℝ) => w - θ) y z
        (fun r => max (-1) (min 1 ((K : ℝ)⁻¹ * ∑ k, (n : ℝ)⁻¹ * ∑ i, y (k, i) r)))‖ ≤
      ‖pooledEmpMoment (fun (θ : Fin d → ℝ) (_ : Unit) (w : Fin d → ℝ) => w - θ) y z θ‖ +
        0 := by
  rw [add_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ θ' : Fin d → ℝ, pooledEmpMoment
        (fun (θ : Fin d → ℝ) (_ : Unit) (w : Fin d → ℝ) => w - θ) y z θ' = 0 := fun θ' => by
      funext i
      simp [pooledEmpMoment, empMoment]
    rw [h0, h0]
  rw [pooledEmpMoment_sub_eq hK hn, pooledEmpMoment_sub_eq hK hn]
  exact norm_sub_clamp_le _ θ (mem_closedBall_zero_iff.1 hθ)

end Score

/-! ### The examples -/

section Examples

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma nonlinearScoreCov_signLawPi_sub_one (n : ℕ) :
    nonlinearScoreCov (fun _ => signLawPi 1)
      (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ) (fun _ => 0) (fun _ => ()) n =
        1 := by
  funext i l
  simp only [nonlinearScoreCov, sub_zero]
  rw [integral_mul_eval_signLawPi, Matrix.one_apply]

lemma measurable_clamp_pooledMean {Y : ℕ × ℕ × ℕ → Ω → Fin 1 → ℝ}
    (hY : ∀ i, Measurable (Y i)) (K n : ℕ) :
    Measurable fun ω => fun r => max (-1) (min 1 ((K : ℝ)⁻¹ *
      ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)) :=
  measurable_pi_iff.2 fun r => measurable_const.max (measurable_const.min
    (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin K)) fun k _ => measurable_const.mul
      (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
        (measurable_pi_apply r).comp (hY (n, k, i))))))

/-- **Non-vacuity of Theorem 3.3 for the DML2 estimator** (`tendstoInDistribution_dml2_nonlinear`,
p. C29), with every hypothesis discharged and a nontrivial conclusion: under the cross-fitting
scheme with i.i.d. observations from the two-point law on `ℝ¹`, the score `ψ(w; θ) = w − θ` on
`Θ = [−1, 1]`, the clamped mean of the fold means `θ̃` as DML2 estimate (an exact minimizer of
the pooled criterion), `J₀ = −1`, `E ψ² = 1`, `σ = 1`, `c₀ = c₁ = 1`, `q = 3`, and the level
sequences of `EmpiricalProcess.Literature.DoubleMLExample`, `√(Kn) θ̃ ⇝ N(0, 1)`. -/
theorem tendstoInDistribution_dml2_nonlinear_example {Y : ℕ × ℕ × ℕ → Ω → Fin 1 → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLawPi 1)
    {K : ℕ} (hK : 0 < K) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt (K * n) •
      ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ ((fun r => max (-1) (min 1 ((K : ℝ)⁻¹ *
        ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) - 0))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  set a₁ : ℝ := (eLpNorm (fun w : Fin 1 → ℝ => |w 0| + 1) 2 (signLawPi 1)).toReal
  have hsmall := eventually_four_mul_vcMaximalDevBound_div_le_nonlinearExampleRadius 6 1 a₁
    (show (0 : ℝ) ≤ 16 by norm_num)
  have hΔ := tendsto_vcMaximalDevBound_nonlinearExampleRadius 6 1
  refine tendstoInDistribution_dml2_nonlinear hK (crossFitSample_of_iid hY hind hlaw K)
    (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ)
    (θ₀ := fun _ => 0) (η₀ := fun _ => ()) (Θ := fun _ => Metric.closedBall 0 1)
    (T := fun _ => univ) (J := fun _ => -1) (c₀ := 1) (c₁ := 1) (q := 3)
    (ε := fun _ => 0) (r := fun _ => 0)
    (ι := fun n => vcMaximalDevBound 6 1 a₁ 2 16 4 n (nonlinearExampleScale n ^ 4)
      (nonlinearExampleScale n ^ 4)⁻¹ / Real.sqrt n)
    (τ := nonlinearExampleRadius) (lam := fun _ => 0) (lam' := fun _ => 0)
    (Δ := fun n => vcMaximalDevBound 6 1 (nonlinearExampleRadius n) (nonlinearExampleRadius n)
      1 4 n (nonlinearExampleScale n ^ 4) (nonlinearExampleScale n ^ 4)⁻¹) (R := fun _ => 1)
    (θh := fun n ω r => max (-1) (min 1 ((K : ℝ)⁻¹ *
      ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)))
    one_pos (fun _ v => one_mul_norm_le_norm_neg_one_mulVec v)
    (fun n i l => by by_cases h : i = l <;> simp [Matrix.neg_apply, h])
    (fun _ => by rw [popMoment_signLawPi_sub, neg_zero])
    (fun _ θ h => mem_closedBall_iff_norm.2 h)
    (fun _ θ _ => min_norm_le_two_mul_norm_popMoment_signLawPi_sub θ)
    (fun _ θ _ z _ => by rw [sub_self, norm_zero])
    (fun _ θ _ _ z _ => norm_popMoment_signLawPi_sub_sub_mulVec θ z)
    (fun _ _ => mem_closedBall_zero_iff.2 (norm_clamp_le_one _))
    (fun n => measurable_clamp_pooledMean hY K n)
    (fun n ω θ hθ => norm_pooledEmpMoment_clamp_le hK _ _ θ hθ)
    (fun _ => by simp) tendsto_sqrt_mul_min_nonlinearExampleRadius
    (hsmall.mono fun n hn => by linarith) eventually_nonlinearExampleRadius_lt_one
    (fun _ => MeasurableSet.univ) (fun _ => mem_univ _)
    (fun _ => Metric.mem_closedBall_self zero_le_one)
    scoreClassConditions_signLawPi_sub scoreClassConditions_signLawPi_sub_sub
    (C := 1) (fun _ j => integral_sq_signLawPi_one j)
    (fun n => pow_nonneg (nonlinearExampleScale_pos n).le 4)
    tendsto_nonlinearExampleScale_pow_four
    (fun n => inv_pos.2 (pow_pos (nonlinearExampleScale_pos n) 4))
    (tendsto_inv_atTop_zero.comp tendsto_nonlinearExampleScale_pow_four) ?_
    (Eventually.of_forall fun _ => le_rfl) ?_ (by norm_num)
    (fun n i => by simpa using integrable_comp_eval_signLawPi (fun x => |x| ^ (3 : ℝ)) i)
    (fun n i => by
      simp only [sub_zero]
      rw [integral_comp_eval_signLawPi (f := fun x => |x| ^ (3 : ℝ))
        ((continuous_abs.measurable).pow_const _)]
      norm_num)
    (fun n v => by rw [nonlinearScoreCov_signLawPi_sub_one, one_mulVec, one_mul])
    (σ := fun _ => 1) (fun n => ?_)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [mul_div_cancel₀ _ hs.ne']
  · simpa using hΔ.const_mul 2
  · rw [nonlinearScoreCov_signLawPi_sub_one, Matrix.inv_eq_left_inv (B := -1) (by simp)]
    simp

/-- **Non-vacuity of Theorem 3.3 for DML2 with the `O_P` remainder**
(`isBigOInProbability_dml2_nonlinear`), with every hypothesis discharged: in the example of
`tendstoInDistribution_dml2_nonlinear_example`, `√N θ̃ − N^{-1/2} ∑ⱼ Wⱼ = O_P(Δ_N)` with
`Δ_N = b₂ₙ → 0` (here `ψ̄(w) = −σ⁻¹ J₀⁻¹ w = w`). The remainder vanishes almost surely in this
example. -/
theorem isBigOInProbability_dml2_nonlinear_example {Y : ℕ × ℕ × ℕ → Ω → Fin 1 → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLawPi 1)
    {K : ℕ} (hK : 0 < K) (i : Fin 1) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ ((fun r => max (-1)
        (min 1 ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) - 0)) i -
        (Real.sqrt (K * n))⁻¹ * ∑ j : Fin K × Fin n,
          ((-((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * (-1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)) *ᵥ
            (Y (n, j.1, j.2) ω - 0)) i)
      (fun n => vcMaximalDevBound 6 1 (nonlinearExampleRadius n) (nonlinearExampleRadius n)
        1 4 n (nonlinearExampleScale n ^ 4) (nonlinearExampleScale n ^ 4)⁻¹ +
          Real.sqrt n * (0 + 0 + 0)) := by
  set a₁ : ℝ := (eLpNorm (fun w : Fin 1 → ℝ => |w 0| + 1) 2 (signLawPi 1)).toReal
  have hsmall := eventually_four_mul_vcMaximalDevBound_div_le_nonlinearExampleRadius 6 1 a₁
    (show (0 : ℝ) ≤ 16 by norm_num)
  exact isBigOInProbability_dml2_nonlinear hK (crossFitSample_of_iid hY hind hlaw K)
    (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ)
    (θ₀ := fun _ => 0) (η₀ := fun _ => ()) (Θ := fun _ => Metric.closedBall 0 1)
    (T := fun _ => univ) (J := fun _ => -1) (c₀ := 1) (c₁ := 1) (q := 3)
    (ε := fun _ => 0) (r := fun _ => 0)
    (ι := fun n => vcMaximalDevBound 6 1 a₁ 2 16 4 n (nonlinearExampleScale n ^ 4)
      (nonlinearExampleScale n ^ 4)⁻¹ / Real.sqrt n)
    (τ := nonlinearExampleRadius) (lam := fun _ => 0) (lam' := fun _ => 0)
    (Δ := fun n => vcMaximalDevBound 6 1 (nonlinearExampleRadius n) (nonlinearExampleRadius n)
      1 4 n (nonlinearExampleScale n ^ 4) (nonlinearExampleScale n ^ 4)⁻¹) (R := fun _ => 1)
    (θh := fun n ω r => max (-1) (min 1 ((K : ℝ)⁻¹ *
      ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)))
    one_pos (fun _ v => one_mul_norm_le_norm_neg_one_mulVec v)
    (fun n i l => by by_cases h : i = l <;> simp [Matrix.neg_apply, h])
    (fun _ => by rw [popMoment_signLawPi_sub, neg_zero])
    (fun _ θ h => mem_closedBall_iff_norm.2 h)
    (fun _ θ _ => min_norm_le_two_mul_norm_popMoment_signLawPi_sub θ)
    (fun _ θ _ z _ => by rw [sub_self, norm_zero])
    (fun _ θ _ _ z _ => norm_popMoment_signLawPi_sub_sub_mulVec θ z)
    (fun _ _ => mem_closedBall_zero_iff.2 (norm_clamp_le_one _))
    (fun n ω θ hθ => norm_pooledEmpMoment_clamp_le hK _ _ θ hθ)
    (fun _ => by simp) tendsto_sqrt_mul_min_nonlinearExampleRadius
    (hsmall.mono fun n hn => by linarith) eventually_nonlinearExampleRadius_lt_one
    (fun _ => MeasurableSet.univ) (fun _ => mem_univ _)
    (fun _ => Metric.mem_closedBall_self zero_le_one)
    scoreClassConditions_signLawPi_sub scoreClassConditions_signLawPi_sub_sub
    (C := 1) (fun _ j => integral_sq_signLawPi_one j)
    (fun n => pow_nonneg (nonlinearExampleScale_pos n).le 4)
    tendsto_nonlinearExampleScale_pow_four
    (fun n => inv_pos.2 (pow_pos (nonlinearExampleScale_pos n) 4))
    (tendsto_inv_atTop_zero.comp tendsto_nonlinearExampleScale_pow_four)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      rw [mul_div_cancel₀ _ hs.ne'])
    (Eventually.of_forall fun _ => le_rfl)
    (fun n => vcMaximalDevBound_nonneg _ _ _ (nonlinearExampleRadius_pos n).le zero_le_one _ _
      (pow_nonneg (nonlinearExampleScale_pos n).le 4)
      (inv_nonneg.2 (pow_nonneg (nonlinearExampleScale_pos n).le 4)))
    (fun _ => by norm_num) (fun _ => le_rfl) (by norm_num)
    (fun n i => by simpa using integrable_comp_eval_signLawPi (fun x => |x| ^ (3 : ℝ)) i)
    (fun n i => by
      simp only [sub_zero]
      rw [integral_comp_eval_signLawPi (f := fun x => |x| ^ (3 : ℝ))
        ((continuous_abs.measurable).pow_const _)]
      norm_num)
    (fun n v => by rw [nonlinearScoreCov_signLawPi_sub_one, one_mulVec, one_mul])
    (σ := fun _ => 1)
    (fun n => by
      rw [nonlinearScoreCov_signLawPi_sub_one, Matrix.inv_eq_left_inv (B := -1) (by simp)]
      simp) i

/-- **Non-vacuity of Theorem 3.3 for DML1 with the `O_P` remainder**
(`isBigOInProbability_dml1_nonlinear`), with every hypothesis discharged: in the example of
`tendstoInDistribution_dml1_nonlinear_example` (clamped fold means), the remainder
`√N θ̃ − N^{-1/2} ∑ⱼ Wⱼ` is `O_P(Δ_N)` with `Δ_N = b₂ₙ → 0`. The remainder vanishes almost
surely in this example. -/
theorem isBigOInProbability_dml1_nonlinear_example {Y : ℕ × ℕ × ℕ → Ω → Fin 1 → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLawPi 1)
    {K : ℕ} (hK : 0 < K) (i : Fin 1) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ ((K : ℝ)⁻¹ • ∑ k : Fin K,
        (fun r => max (-1) (min 1 ((n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) - 0)) i -
        (Real.sqrt (K * n))⁻¹ * ∑ j : Fin K × Fin n,
          ((-((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * (-1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)) *ᵥ
            (Y (n, j.1, j.2) ω - 0)) i)
      (fun n => vcMaximalDevBound 6 1 (nonlinearExampleRadius n) (nonlinearExampleRadius n)
        1 4 n (nonlinearExampleScale n ^ 4) (nonlinearExampleScale n ^ 4)⁻¹ +
          Real.sqrt n * (0 + 0 + 0)) := by
  set a₁ : ℝ := (eLpNorm (fun w : Fin 1 → ℝ => |w 0| + 1) 2 (signLawPi 1)).toReal
  have hsmall := eventually_four_mul_vcMaximalDevBound_div_le_nonlinearExampleRadius 6 1 a₁
    (show (0 : ℝ) ≤ 16 by norm_num)
  exact isBigOInProbability_dml1_nonlinear hK (crossFitSample_of_iid hY hind hlaw K)
    (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ)
    (θ₀ := fun _ => 0) (η₀ := fun _ => ()) (Θ := fun _ => Metric.closedBall 0 1)
    (T := fun _ => univ) (J := fun _ => -1) (c₀ := 1) (c₁ := 1) (q := 3)
    (ε := fun _ => 0) (r := fun _ => 0)
    (ι := fun n => vcMaximalDevBound 6 1 a₁ 2 16 4 n (nonlinearExampleScale n ^ 4)
      (nonlinearExampleScale n ^ 4)⁻¹ / Real.sqrt n)
    (τ := nonlinearExampleRadius) (lam := fun _ => 0) (lam' := fun _ => 0)
    (Δ := fun n => vcMaximalDevBound 6 1 (nonlinearExampleRadius n) (nonlinearExampleRadius n)
      1 4 n (nonlinearExampleScale n ^ 4) (nonlinearExampleScale n ^ 4)⁻¹) (R := fun _ => 1)
    (θc := fun n ω k r => max (-1) (min 1 ((n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)))
    one_pos (fun _ v => one_mul_norm_le_norm_neg_one_mulVec v)
    (fun n i l => by by_cases h : i = l <;> simp [Matrix.neg_apply, h])
    (fun _ => by rw [popMoment_signLawPi_sub, neg_zero])
    (fun _ θ h => mem_closedBall_iff_norm.2 h)
    (fun _ θ _ => min_norm_le_two_mul_norm_popMoment_signLawPi_sub θ)
    (fun _ θ _ z _ => by rw [sub_self, norm_zero])
    (fun _ θ _ _ z _ => norm_popMoment_signLawPi_sub_sub_mulVec θ z)
    (fun _ _ _ => mem_closedBall_zero_iff.2 (norm_clamp_le_one _))
    (fun n ω k θ hθ => norm_empMoment_clamp_le _ () θ hθ)
    (fun _ => by simp) tendsto_sqrt_mul_min_nonlinearExampleRadius
    (hsmall.mono fun n hn => by linarith) eventually_nonlinearExampleRadius_lt_one
    (fun _ => MeasurableSet.univ) (fun _ => mem_univ _)
    (fun _ => Metric.mem_closedBall_self zero_le_one)
    scoreClassConditions_signLawPi_sub scoreClassConditions_signLawPi_sub_sub
    (C := 1) (fun _ j => integral_sq_signLawPi_one j)
    (fun n => pow_nonneg (nonlinearExampleScale_pos n).le 4)
    tendsto_nonlinearExampleScale_pow_four
    (fun n => inv_pos.2 (pow_pos (nonlinearExampleScale_pos n) 4))
    (tendsto_inv_atTop_zero.comp tendsto_nonlinearExampleScale_pow_four)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      rw [mul_div_cancel₀ _ hs.ne'])
    (Eventually.of_forall fun _ => le_rfl)
    (fun n => vcMaximalDevBound_nonneg _ _ _ (nonlinearExampleRadius_pos n).le zero_le_one _ _
      (pow_nonneg (nonlinearExampleScale_pos n).le 4)
      (inv_nonneg.2 (pow_nonneg (nonlinearExampleScale_pos n).le 4)))
    (fun _ => by norm_num) (fun _ => le_rfl) (by norm_num)
    (fun n i => by simpa using integrable_comp_eval_signLawPi (fun x => |x| ^ (3 : ℝ)) i)
    (fun n i => by
      simp only [sub_zero]
      rw [integral_comp_eval_signLawPi (f := fun x => |x| ^ (3 : ℝ))
        ((continuous_abs.measurable).pow_const _)]
      norm_num)
    (fun n v => by rw [nonlinearScoreCov_signLawPi_sub_one, one_mulVec, one_mul])
    (σ := fun _ => 1)
    (fun n => by
      rw [nonlinearScoreCov_signLawPi_sub_one, Matrix.inv_eq_left_inv (B := -1) (by simp)]
      simp) i

end Examples

/-! ### The variance part: the plug-in estimator -/

section VarianceExamples

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `σ² = J₀⁻¹ E ψ² (J₀⁻¹)′ = 1` in the example. -/
lemma nonlinearDmlVariance_signLawPi_sub (n : ℕ) :
    nonlinearDmlVariance (fun _ => signLawPi 1)
      (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ) (fun _ => 0) (fun _ => ())
      (fun _ => -1) n = 1 := by
  rw [nonlinearDmlVariance, nonlinearScoreCov_signLawPi_sub_one,
    Matrix.inv_eq_left_inv (B := -1) (by simp)]
  simp

/-- **Lemma 6.3 for the DML2 estimator with the maximal inequality, with every hypothesis
discharged** (`tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal`): in
the example of `tendstoInDistribution_dml2_nonlinear_example`, with probability tending to
one, `√n |E_N W − θ̃| ≤ 2Δ_N`. Here `θ̃` equals the overall sample mean almost surely, so the
event is null; the nontrivial conclusions built on it are
`tendstoInDistribution_dml2_nonlinear_example` and
`tendsto_measure_abs_dotProduct_sub_le_dml2_nonlinear_example`. -/
theorem tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal_example
    {Y : ℕ × ℕ × ℕ → Ω → Fin 1 → ℝ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hlaw : ∀ i, μ.map (Y i) = signLawPi 1) {K : ℕ} (hK : 0 < K) :
    Tendsto (fun n : ℕ => μ {ω | 2 * vcMaximalDevBound 6 1 (nonlinearExampleRadius n)
        (nonlinearExampleRadius n) 1 4 n (nonlinearExampleScale n ^ 4)
        (nonlinearExampleScale n ^ 4)⁻¹ + Real.sqrt n * (2 * (0 + 0) + 0) <
      Real.sqrt n * ‖pooledEmpMoment (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ)
        (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ()) 0 +
        (-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ((fun r => max (-1) (min 1 ((K : ℝ)⁻¹ *
          ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) - 0)‖}) atTop (𝓝 0) := by
  set a₁ : ℝ := (eLpNorm (fun w : Fin 1 → ℝ => |w 0| + 1) 2 (signLawPi 1)).toReal
  have hsmall := eventually_four_mul_vcMaximalDevBound_div_le_nonlinearExampleRadius 6 1 a₁
    (show (0 : ℝ) ≤ 16 by norm_num)
  exact tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal hK
    (crossFitSample_of_iid hY hind hlaw K)
    (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ)
    (θ₀ := fun _ => 0) (η₀ := fun _ => ()) (Θ := fun _ => Metric.closedBall 0 1)
    (T := fun _ => univ) (J := fun _ => -1) (c₀ := 1)
    (ε := fun _ => 0) (r := fun _ => 0)
    (ι := fun n => vcMaximalDevBound 6 1 a₁ 2 16 4 n (nonlinearExampleScale n ^ 4)
      (nonlinearExampleScale n ^ 4)⁻¹ / Real.sqrt n)
    (τ := nonlinearExampleRadius) (lam := fun _ => 0) (lam' := fun _ => 0)
    (Δ := fun n => vcMaximalDevBound 6 1 (nonlinearExampleRadius n) (nonlinearExampleRadius n)
      1 4 n (nonlinearExampleScale n ^ 4) (nonlinearExampleScale n ^ 4)⁻¹) (R := fun _ => 1)
    (θh := fun n ω r => max (-1) (min 1 ((K : ℝ)⁻¹ *
      ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)))
    one_pos (fun _ v => one_mul_norm_le_norm_neg_one_mulVec v)
    (fun _ => by rw [popMoment_signLawPi_sub, neg_zero])
    (fun _ θ h => mem_closedBall_iff_norm.2 h)
    (fun _ θ _ => min_norm_le_two_mul_norm_popMoment_signLawPi_sub θ)
    (fun _ θ _ z _ => by rw [sub_self, norm_zero])
    (fun _ θ _ _ z _ => norm_popMoment_signLawPi_sub_sub_mulVec θ z)
    (fun _ _ => mem_closedBall_zero_iff.2 (norm_clamp_le_one _))
    (fun n ω θ hθ => norm_pooledEmpMoment_clamp_le hK _ _ θ hθ)
    (fun _ => by simp) tendsto_sqrt_mul_min_nonlinearExampleRadius
    (hsmall.mono fun n hn => by linarith) eventually_nonlinearExampleRadius_lt_one
    (fun _ => MeasurableSet.univ) (fun _ => mem_univ _)
    (fun _ => Metric.mem_closedBall_self zero_le_one)
    scoreClassConditions_signLawPi_sub scoreClassConditions_signLawPi_sub_sub
    (C := 1) (fun _ j => integral_sq_signLawPi_one j)
    (fun n => pow_nonneg (nonlinearExampleScale_pos n).le 4)
    tendsto_nonlinearExampleScale_pow_four
    (fun n => inv_pos.2 (pow_pos (nonlinearExampleScale_pos n) 4))
    (tendsto_inv_atTop_zero.comp tendsto_nonlinearExampleScale_pow_four)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      rw [mul_div_cancel₀ _ hs.ne'])
    (Eventually.of_forall fun _ => le_rfl)

/-- The DML2 expansion in the example, from the pooled bound
(`tendstoInMeasure_mulVec_dml2_add_of_pooled_bound`). -/
lemma tendstoInMeasure_mulVec_dml2_add_example {Y : ℕ × ℕ × ℕ → Ω → Fin 1 → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLawPi 1)
    {K : ℕ} (hK : 0 < K) (i : Fin 1) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (Real.sqrt (K * n) • ((fun r => max (-1) (min 1
        ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) - 0))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j : Fin K × Fin n, (Y (n, j.1, j.2) ω - 0) i) atTop 0 := by
  have hΔ := tendsto_vcMaximalDevBound_nonlinearExampleRadius 6 1
  exact tendstoInMeasure_mulVec_dml2_add_of_pooled_bound
    (X := fun n (j : Fin K × Fin n) => Y (n, j.1, j.2))
    (ψ := fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ) (θ₀ := fun _ => 0)
    (η₀ := fun _ => ()) (J := fun _ => -1) hK (by simpa using hΔ.const_mul 2)
    (tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal_example hY hind
      hlaw hK) i

/-- The plug-in variance estimator `σ̂² = Ĵ⁻¹ K⁻¹ ∑ₖ E_{n,k}[ψ(W; θ̃)²] (Ĵ⁻¹)′`, `Ĵ = −1`, at the
DML2 estimate is consistent for `σ² = 1` in the example: the consistency of the estimator of
Theorem 3.2 (`tendstoInMeasure_dmlVarianceEstVec_sub`) at `θ̃`, whose consistency comes from
Theorem 3.3 (`tendstoInMeasure_sub_nonlinear_of_expansion`). -/
lemma tendstoInMeasure_dmlVarianceEstVec_clamp_example {Y : ℕ × ℕ × ℕ → Ω → Fin 1 → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLawPi 1)
    {K : ℕ} (hK : 0 < K) (a b : Fin 1) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      dmlVarianceEstVec (fun (_ : Unit) _ => (-1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ w => w)
        (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ())
        (fun r => max (-1) (min 1 ((K : ℝ)⁻¹ *
          ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) a b -
        nonlinearDmlVariance (fun _ => signLawPi 1)
          (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ) (fun _ => 0) (fun _ => ())
          (fun _ => -1) n a b) atTop 0 := by
  have hS := crossFitSample_of_iid hY hind hlaw K
  have hθ := tendstoInMeasure_sub_nonlinear_of_expansion hK hS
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
    (tendstoInMeasure_mulVec_dml2_add_example hY hind hlaw hK)
  have h := tendstoInMeasure_dmlVarianceEstVec_sub hK hS
    (vecCLTAssumptions_signLawPi 1).toVecLinearScoreAssumptions (by norm_num)
    (fun k => by simp) hθ a b
  simpa only [dmlVarianceVec_signLawPi, nonlinearDmlVariance_signLawPi_sub] using h

/-- **Non-vacuity of Corollary 3.1 under Theorem 3.3, DML2, with the plug-in variance
estimator** (`tendsto_measure_abs_dotProduct_sub_le_dml2_nonlinear`, p. C29), with every
hypothesis discharged and a nontrivial conclusion: in the example of
`tendstoInDistribution_dml2_nonlinear_example`, with
`σ̂² = Ĵ⁻¹ K⁻¹ ∑ₖ E_{n,k}[ψ(W; θ̃)²] (Ĵ⁻¹)′` and `Ĵ = −1`, for every `ℓ ≠ 0` and `z ≥ 0` the
interval `ℓθ̃ ± z (ℓσ̂²ℓ / N)^{1/2}` covers `ℓθ₀ = 0` with probability tending to
`Pr(|G| ≤ z)`. -/
theorem tendsto_measure_abs_dotProduct_sub_le_dml2_nonlinear_example
    {Y : ℕ × ℕ × ℕ → Ω → Fin 1 → ℝ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hlaw : ∀ i, μ.map (Y i) = signLawPi 1) {K : ℕ} (hK : 0 < K) {ℓ : Fin 1 → ℝ} (hℓ : ℓ ≠ 0)
    {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => μ {ω | |ℓ ⬝ᵥ (fun r => max (-1) (min 1 ((K : ℝ)⁻¹ *
        ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) - ℓ ⬝ᵥ 0| ≤
      z * Real.sqrt (ℓ ⬝ᵥ (dmlVarianceEstVec
        (fun (_ : Unit) _ => (-1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ w => w)
        (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ())
        (fun r => max (-1) (min 1 ((K : ℝ)⁻¹ *
          ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) *ᵥ ℓ) / (K * n))})
      atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have hS := crossFitSample_of_iid hY hind hlaw K
  have hA' := (vecCLTAssumptions_signLawPi 1).toVecLinearScoreAssumptions
  exact tendsto_measure_abs_dotProduct_sub_le_nonlinear_of_expansion hK hS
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
    (fun n => measurable_clamp_pooledMean hY K n)
    (tendstoInMeasure_mulVec_dml2_add_example hY hind hlaw hK)
    (fun n a b => measurable_dmlVarianceEstVec_apply hA'.measurable_ψa hA'.measurable_ψb
      (hS.measurable_sample n) (hS.measurable_nuisance n) (measurable_clamp_pooledMean hY K n)
      a b)
    (tendstoInMeasure_dmlVarianceEstVec_clamp_example hY hind hlaw hK) hℓ hz

/-- **Non-vacuity of the matrix form of the variance part of Theorem 3.3, DML2**
(`tendstoInDistribution_sqrt_inv_studentized_nonlinear_of_expansion`), with every hypothesis
discharged and a nontrivial conclusion: in the example of
`tendstoInDistribution_dml2_nonlinear_example`, with the plug-in estimator `σ̂²` (positive
semidefinite by `posSemidef_dmlVarianceEstVec`), `√N ((σ̂²)^{1/2})⁻¹ θ̃ ⇝ N(0, 1)`. -/
theorem tendstoInDistribution_sqrt_inv_studentized_dml2_nonlinear_example
    {Y : ℕ × ℕ × ℕ → Ω → Fin 1 → ℝ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hlaw : ∀ i, μ.map (Y i) = signLawPi 1) {K : ℕ} (hK : 0 < K) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      WithLp.toLp 2 (Real.sqrt (K * n) • ((CFC.sqrt (dmlVarianceEstVec
        (fun (_ : Unit) _ => (-1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ w => w)
        (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ())
        (fun r => max (-1) (min 1 ((K : ℝ)⁻¹ *
          ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)))))⁻¹ *ᵥ
        ((fun r => max (-1) (min 1 ((K : ℝ)⁻¹ *
          ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) - 0))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  have hS := crossFitSample_of_iid hY hind hlaw K
  have hA' := (vecCLTAssumptions_signLawPi 1).toVecLinearScoreAssumptions
  exact tendstoInDistribution_sqrt_inv_studentized_nonlinear_of_expansion hK hS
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
    (fun n => measurable_clamp_pooledMean hY K n)
    (tendstoInMeasure_mulVec_dml2_add_example hY hind hlaw hK)
    (fun n a b => measurable_dmlVarianceEstVec_apply hA'.measurable_ψa hA'.measurable_ψb
      (hS.measurable_sample n) (hS.measurable_nuisance n) (measurable_clamp_pooledMean hY K n)
      a b)
    (fun n ω => posSemidef_dmlVarianceEstVec _ _ _ _ _)
    (tendstoInMeasure_dmlVarianceEstVec_clamp_example hY hind hlaw hK)

end VarianceExamples

end EmpiricalProcess.DoubleML
