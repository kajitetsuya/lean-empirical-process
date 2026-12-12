/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLNonlinearPaperRate
import EmpiricalProcess.Literature.DoubleMLNonlinearDML2Example

/-!
# Double machine learning with a non-linear score: examples for the rate `ρ_N`

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

Non-vacuity of Theorem 3.3 with the paper's rate `ρ_N`
(`isBigOInProbability_dml2_nonlinear_dmlNonlinearRate`,
`isBigOInProbability_dml1_nonlinear_dmlNonlinearRate`) and of the derivation of the conditions
on the difference class (`ScoreClassConditions.diffClass_of_rate`), in the example of
`EmpiricalProcess.Literature.DoubleMLNonlinearDML2Example`: `d = 1`, observations with the
two-point law `(δ₁ + δ₋₁)/2`, `K` folds of size `n`, the trivial nuisance, the score
`ψ(w; θ) = w − θ` on `Θ = [−1, 1]`, `θ₀ = 0`, `J₀ = −1`, `σ = 1`, `τₙ = n^{-1/4}`, and
`r′ₙ = τₙ`.

## Main statements

* `scoreClassConditions_diffClass_of_rate_signLawPi`: the difference class
  `{w ↦ −θ : |θ| ≤ τₙ}` satisfies `ScoreClassConditions` with `σ₂ₙ = max(r′ₙ, n^{-1/2})`,
  derived from the conditions on the score class, the bound
  `E ‖ψ(W; θ) − ψ(W; θ₀)‖² = θ² ≤ r′ₙ²` and the continuity of the score in `θ`.
* `isBigOInProbability_dml2_nonlinear_dmlNonlinearRate_example`,
  `isBigOInProbability_dml1_nonlinear_dmlNonlinearRate_example`: the remainder
  `√N σ⁻¹ θ̃ − N^{-1/2} ∑ⱼ ψ̄(Wⱼ)` is `O_P(ρ_N)` with
  `ρ_N = N^{-1/4} log N + τₙ log^{1/2}(1/τₙ)` (`q = 4`, `λ = λ′ = ε = 0`), for DML2 and DML1,
  with every hypothesis discharged. The rate is positive for `N ≥ 2`. As in
  `EmpiricalProcess.Literature.DoubleMLNonlinearDML2Example`, the remainder vanishes almost
  surely here (the estimates are clamped sample means), so the content is that all hypotheses
  hold together; the example is linear in `θ` with a trivial nuisance.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

lemma tendsto_nonlinearExampleRadius : Tendsto nonlinearExampleRadius atTop (𝓝 0) := by
  have h := tendsto_inv_nonlinearExampleScale.pow 8
  rw [zero_pow (by norm_num)] at h
  exact h

/-- **Non-vacuity of `ScoreClassConditions.diffClass_of_rate`**: for the score `w − θ` on
two-point data, with `τₙ = r′ₙ = n^{-1/4}`, the difference class
`{w ↦ (w − θ) − (w − 0) : |θ| ≤ 1, |θ| ≤ τₙ}` satisfies `ScoreClassConditions` with envelope
`2(|w| + 1)`, VC-type constants `(1^{1/1} · 6, 1)`, `q = 4`, `m_q = 2⁴ · 16` and
`σ₂ₙ = max(τₙ, n^{-1/2})`, derived from `scoreClassConditions_signLawPi_sub`. -/
theorem scoreClassConditions_diffClass_of_rate_signLawPi :
    ScoreClassConditions (fun _ => signLawPi 1)
      (fun n (θ : Fin 1 → ℝ) (z : Unit) (w : Fin 1 → ℝ) =>
        (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ) θ z w -
          (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ) ((fun _ => 0) n)
            ((fun _ => ()) n) w)
      (fun n => Metric.closedBall 0 1 ∩ {θ | ‖θ - (fun _ => (0 : Fin 1 → ℝ)) n‖ ≤
        nonlinearExampleRadius n}) (fun _ => univ)
      (fun _ _ w => |w 0| + 1 + (|w 0| + 1)) (((1 : ℕ) : ℝ) ^ (1 / (1 : ℝ)) * 6) 1 4
      (2 ^ (4 : ℝ) * 16)
      (fun _ => 2 * (eLpNorm (fun w : Fin 1 → ℝ => |w 0| + 1) 2 (signLawPi 1)).toReal)
      (fun n => max (nonlinearExampleRadius n) (Real.sqrt n)⁻¹) :=
  scoreClassConditions_signLawPi_sub.diffClass_of_rate (by norm_num) one_pos
    (fun _ _ w => by positivity) (θ₀ := fun _ => 0) (η₀ := fun _ => ()) (fun _ => mem_univ _)
    (fun _ => Metric.mem_closedBall_self zero_le_one) (τ := nonlinearExampleRadius)
    (r' := nonlinearExampleRadius)
    (fun _ => scoreSeparable_of_continuousOn fun _ _ _ =>
      (continuous_const.sub continuous_id).continuousOn)
    (fun n => (nonlinearExampleRadius_pos n).le)
    (fun n z _ θ _ hθ => by
      have e : ∀ w : Fin 1 → ℝ, ∑ j, ((w - θ) j - (w - 0) j) ^ 2 = θ 0 ^ 2 := fun w => by
        simp
      simp only [e, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have h0 := norm_le_pi_norm θ 0
      rw [Real.norm_eq_abs] at h0
      rw [sub_zero] at hθ
      rw [← sq_abs (θ 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h0.trans hθ) 2)
    (fun n => lt_of_lt_of_le (nonlinearExampleRadius_pos n) (le_max_left _ _))
    (fun n => le_max_left _ _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Non-vacuity of Theorem 3.3 for DML2 with the paper's rate**
(`isBigOInProbability_dml2_nonlinear_dmlNonlinearRate`), with every hypothesis discharged: in
the example of `tendstoInDistribution_dml2_nonlinear_example`,
`√N θ̃ − N^{-1/2} ∑ⱼ Wⱼ = O_P(ρ_N)` with
`ρ_N = N^{1/4}/√N · log N + τₙ log^{1/2}(1/τₙ)`, `N = K n`, `τₙ = n^{-1/4}`; the difference
class is obtained from `scoreClassConditions_diffClass_of_rate_signLawPi`. This shows joint
satisfiability of the hypotheses only: the remainder vanishes almost surely here. -/
theorem isBigOInProbability_dml2_nonlinear_dmlNonlinearRate_example
    {Y : ℕ × ℕ × ℕ → Ω → Fin 1 → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLawPi 1)
    {K : ℕ} (hK : 0 < K) (i : Fin 1) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ ((fun r => max (-1)
        (min 1 ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) - 0)) i -
        (Real.sqrt (K * n))⁻¹ * ∑ j : Fin K × Fin n,
          ((-((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * (-1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)) *ᵥ
            (Y (n, j.1, j.2) ω - 0)) i)
      (fun n => dmlNonlinearRate 4 (K * n) (nonlinearExampleRadius n) (0 + 0 + 0)) := by
  set a₁ : ℝ := (eLpNorm (fun w : Fin 1 → ℝ => |w 0| + 1) 2 (signLawPi 1)).toReal
  have hsmall := eventually_four_mul_vcMaximalDevBound_div_le_nonlinearExampleRadius 6 1 a₁
    (show (0 : ℝ) ≤ 16 by norm_num)
  exact isBigOInProbability_dml2_nonlinear_dmlNonlinearRate hK
    (crossFitSample_of_iid hY hind hlaw K)
    (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ)
    (θ₀ := fun _ => 0) (η₀ := fun _ => ()) (Θ := fun _ => Metric.closedBall 0 1)
    (T := fun _ => univ) (J := fun _ => -1) (c₀ := 1) (c₁ := 1) (q := 3)
    (ε := fun _ => 0) (r := fun _ => 0)
    (ι := fun n => vcMaximalDevBound 6 1 a₁ 2 16 4 n (nonlinearExampleScale n ^ 4)
      (nonlinearExampleScale n ^ 4)⁻¹ / Real.sqrt n)
    (τ := nonlinearExampleRadius) (lam := fun _ => 0) (lam' := fun _ => 0) (R := fun _ => 1)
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
    scoreClassConditions_signLawPi_sub scoreClassConditions_diffClass_of_rate_signLawPi
    (C := 1) (fun _ j => integral_sq_signLawPi_one j)
    (fun n => pow_nonneg (nonlinearExampleScale_pos n).le 4)
    tendsto_nonlinearExampleScale_pow_four
    (fun n => inv_pos.2 (pow_pos (nonlinearExampleScale_pos n) 4))
    (tendsto_inv_atTop_zero.comp tendsto_nonlinearExampleScale_pow_four)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      rw [mul_div_cancel₀ _ hs.ne'])
    (fun n => (nonlinearExampleRadius_pos n).le) tendsto_nonlinearExampleRadius
    (Eventually.of_forall fun _ => rfl) (fun _ => le_rfl)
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

/-- **Non-vacuity of Theorem 3.3 for DML1 with the paper's rate**
(`isBigOInProbability_dml1_nonlinear_dmlNonlinearRate`), with every hypothesis discharged: in
the example of `isBigOInProbability_dml1_nonlinear_example` (clamped fold means), the
remainder `√N θ̃ − N^{-1/2} ∑ⱼ Wⱼ` is `O_P(ρ_N)` with
`ρ_N = N^{1/4}/√N · log N + τₙ log^{1/2}(1/τₙ)`, `N = K n`, `τₙ = n^{-1/4}`. This shows
joint satisfiability of the hypotheses only: the remainder vanishes almost surely here. -/
theorem isBigOInProbability_dml1_nonlinear_dmlNonlinearRate_example
    {Y : ℕ × ℕ × ℕ → Ω → Fin 1 → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLawPi 1)
    {K : ℕ} (hK : 0 < K) (i : Fin 1) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ ((K : ℝ)⁻¹ • ∑ k : Fin K,
        (fun r => max (-1) (min 1 ((n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) - 0)) i -
        (Real.sqrt (K * n))⁻¹ * ∑ j : Fin K × Fin n,
          ((-((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * (-1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)) *ᵥ
            (Y (n, j.1, j.2) ω - 0)) i)
      (fun n => dmlNonlinearRate 4 (K * n) (nonlinearExampleRadius n) (0 + 0 + 0)) := by
  set a₁ : ℝ := (eLpNorm (fun w : Fin 1 → ℝ => |w 0| + 1) 2 (signLawPi 1)).toReal
  have hsmall := eventually_four_mul_vcMaximalDevBound_div_le_nonlinearExampleRadius 6 1 a₁
    (show (0 : ℝ) ≤ 16 by norm_num)
  exact isBigOInProbability_dml1_nonlinear_dmlNonlinearRate hK
    (crossFitSample_of_iid hY hind hlaw K)
    (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ)
    (θ₀ := fun _ => 0) (η₀ := fun _ => ()) (Θ := fun _ => Metric.closedBall 0 1)
    (T := fun _ => univ) (J := fun _ => -1) (c₀ := 1) (c₁ := 1) (q := 3)
    (ε := fun _ => 0) (r := fun _ => 0)
    (ι := fun n => vcMaximalDevBound 6 1 a₁ 2 16 4 n (nonlinearExampleScale n ^ 4)
      (nonlinearExampleScale n ^ 4)⁻¹ / Real.sqrt n)
    (τ := nonlinearExampleRadius) (lam := fun _ => 0) (lam' := fun _ => 0) (R := fun _ => 1)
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
    scoreClassConditions_signLawPi_sub scoreClassConditions_diffClass_of_rate_signLawPi
    (C := 1) (fun _ j => integral_sq_signLawPi_one j)
    (fun n => pow_nonneg (nonlinearExampleScale_pos n).le 4)
    tendsto_nonlinearExampleScale_pow_four
    (fun n => inv_pos.2 (pow_pos (nonlinearExampleScale_pos n) 4))
    (tendsto_inv_atTop_zero.comp tendsto_nonlinearExampleScale_pow_four)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      rw [mul_div_cancel₀ _ hs.ne'])
    (fun n => (nonlinearExampleRadius_pos n).le) tendsto_nonlinearExampleRadius
    (Eventually.of_forall fun _ => rfl) (fun _ => le_rfl)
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

end EmpiricalProcess.DoubleML
