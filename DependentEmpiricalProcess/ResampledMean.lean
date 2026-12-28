/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.InProbability
import MartingaleLimit.ScalarCLT

/-!
# The central limit theorem for resampling from a finite population

A sample of size `k` is drawn with replacement from a finite population of `M` vectors. Neither the population nor the
relation between `k` and `M` is restricted, except through the condition of Lindeberg.

* `resampledMean`, `resampledMeanLaw`: the normalized sum of the draws, centered at the mean of the population, and its
  distribution.
* `tendsto_resampledMeanLaw`: **the central limit theorem**, for populations whose means tend to zero, whose second
  moments converge, and which satisfy the condition of Lindeberg.
* `exists_forall_dBL_resampledMeanLaw_le`: the quantitative form. The distance to the normal distribution is small as soon
  as the conditions hold approximately. It transfers convergence in probability of the moments of a random population to
  convergence in probability of the conditional distribution.
-/

open MeasureTheory ProbabilityTheory Filter Topology EmpiricalProcess Complex
open scoped ENNReal RealInnerProductSpace Matrix

namespace DependentEmpiricalProcess

section Def

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M k : ℕ}

/-- The mean of a finite population. -/
noncomputable def populationMean (v : Fin M → E) : E := (M : ℝ)⁻¹ • ∑ i, v i

/-- The normalized sum of the draws `v (I j)`, centered at the mean of the population. -/
noncomputable def resampledMean (v : Fin M → E) (I : Fin k → Fin M) : E := (√(k : ℝ))⁻¹ • ∑ j, (v (I j) - populationMean v)

/-- The distribution of `resampledMean v I` if `I` consists of `k` independent uniform draws. -/
noncomputable def resampledMeanLaw [MeasurableSpace E] (v : Fin M → E) (k : ℕ) : Measure E :=
  unifLaw (resampledMean v : (Fin k → Fin M) → E)

instance [MeasurableSpace E] [NeZero M] (v : Fin M → E) (k : ℕ) : IsProbabilityMeasure (resampledMeanLaw v k) :=
  isProbabilityMeasure_unifLaw _

theorem charFun_resampledMeanLaw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (v : Fin M → E) (k : ℕ) (t : E) :
    charFun (resampledMeanLaw v k) t =
      ((M : ℂ)⁻¹ * ∑ m : Fin M, exp (((√(k : ℝ))⁻¹ * ⟪v m - populationMean v, t⟫ : ℝ) * I)) ^ k := by
  rw [resampledMeanLaw, charFun_unifLaw]
  have h : ∀ J : Fin k → Fin M, exp (⟪resampledMean v J, t⟫ * I) =
      ∏ j, exp (((√(k : ℝ))⁻¹ * ⟪v (J j) - populationMean v, t⟫ : ℝ) * I) := by
    intro J
    rw [resampledMean, real_inner_smul_left, sum_inner, Finset.mul_sum, ofReal_sum, Finset.sum_mul, exp_sum]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (m : Fin M) => exp (((√(k : ℝ))⁻¹ * ⟪v m - populationMean v, t⟫ : ℝ) * I))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    mul_pow, Nat.cast_pow, inv_pow]

end Def

theorem norm_pow_sub_pow_le_mul {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (k : ℕ) : ‖z ^ k - w ^ k‖ ≤ k * ‖z - w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : z ^ (k + 1) - w ^ (k + 1) = z ^ k * (z - w) + (z ^ k - w ^ k) * w := by ring
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, Nat.cast_add_one, add_mul, one_mul, add_comm]
    refine add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hw).trans ih) ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

/-- **The scalar central limit theorem** in terms of characteristic functions. The numbers `a n m` have the sum zero, their
squares have the sum `σ² M / k` approximately, and few of them are large. -/
theorem tendsto_mean_exp_pow_of_lindeberg {ι : Type*} {l : Filter ι} {M k : ι → ℕ} [∀ n, NeZero (M n)]
    (hk : Tendsto k l atTop) {a : ∀ n, Fin (M n) → ℝ} {σ2 : ℝ} (hσ : 0 ≤ σ2) (hsum : ∀ n, ∑ m, a n m = 0)
    (hsq : Tendsto (fun n => (k n : ℝ) * ((M n : ℝ)⁻¹ * ∑ m, a n m ^ 2)) l (𝓝 σ2))
    (hlind : ∀ ε > 0, Tendsto (fun n => (k n : ℝ) * ((M n : ℝ)⁻¹ * ∑ m, if ε < |a n m| then a n m ^ 2 else 0)) l (𝓝 0)) :
    Tendsto (fun n => ((M n : ℂ)⁻¹ * ∑ m, exp (a n m * I)) ^ k n) l (𝓝 (exp (-(σ2 : ℂ) / 2))) := by
  have hM : ∀ n, (0 : ℝ) < M n := fun n => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (M n))
  set ψ : ι → ℂ := fun n => (M n : ℂ)⁻¹ * ∑ m, exp (a n m * I) with hψ
  set w : ι → ℂ := fun n => exp (((-(σ2 / 2) / k n : ℝ) : ℂ)) with hw
  have hψ1 : ∀ n, ‖ψ n‖ ≤ 1 := fun n => by
    rw [hψ, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (hM n), mul_one]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_exp_ofReal_mul_I]
  have hw1 : ∀ n, ‖w n‖ ≤ 1 := fun n => by
    rw [hw, norm_exp_ofReal, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  -- the second-order expansion
  have hq : Tendsto (fun n => (k n : ℝ) * ‖ψ n - 1 + ((((M n : ℝ)⁻¹ * ∑ m, a n m ^ 2) / 2 : ℝ) : ℂ)‖) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    set ε : ℝ := min 1 (η / (4 * (σ2 + 1))) with hε
    have hε0 : 0 < ε := lt_min one_pos (by positivity)
    filter_upwards [(hsq.eventually (gt_mem_nhds (show σ2 < σ2 + 1 by linarith))),
      (hlind ε hε0).eventually (gt_mem_nhds (show (0 : ℝ) < η / 16 by positivity))] with n h1 h2
    have h3 : ψ n - 1 + ((((M n : ℝ)⁻¹ * ∑ m, a n m ^ 2) / 2 : ℝ) : ℂ) =
        (M n : ℂ)⁻¹ * ∑ m, (exp (a n m * I) - 1 - a n m * I + (a n m : ℂ) ^ 2 / 2) := by
      have h4 : (∑ m, (a n m : ℂ)) = 0 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (hsum n)
      have hMc : (M n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne (M n))
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, h4, hψ]
      push_cast
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, zero_mul, sub_zero]
      have hcomm : ∀ x, exp (I * a n x) = exp (a n x * I) := fun x => by rw [mul_comm]
      field_simp
      simp only [hcomm]
      ring
    have h5 : ‖ψ n - 1 + ((((M n : ℝ)⁻¹ * ∑ m, a n m ^ 2) / 2 : ℝ) : ℂ)‖ ≤ (M n : ℝ)⁻¹ *
        ∑ m, (ε * a n m ^ 2 + 4 * if ε < |a n m| then a n m ^ 2 else 0) := by
      rw [h3, norm_mul, norm_inv, Complex.norm_natCast]
      have := hM n
      gcongr
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      exact MartingaleLimit.norm_cexp_mul_I_sub_taylor_le_lindeberg hε0.le (min_le_left _ _) _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h5
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
    have h6 : (k n : ℝ) * ‖ψ n - 1 + ((((M n : ℝ)⁻¹ * ∑ m, a n m ^ 2) / 2 : ℝ) : ℂ)‖ ≤
        ε * ((k n : ℝ) * ((M n : ℝ)⁻¹ * ∑ m, a n m ^ 2)) +
        4 * ((k n : ℝ) * ((M n : ℝ)⁻¹ * ∑ m, if ε < |a n m| then a n m ^ 2 else 0)) :=
      (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
    have h7 : ε * (σ2 + 1) ≤ η / 4 := by
      calc ε * (σ2 + 1) ≤ η / (4 * (σ2 + 1)) * (σ2 + 1) := by gcongr; exact min_le_right _ _
        _ = η / 4 := by field_simp
    have h8 : ε * ((k n : ℝ) * ((M n : ℝ)⁻¹ * ∑ m, a n m ^ 2)) ≤ ε * (σ2 + 1) := by gcongr
    linarith
  have hwq : Tendsto (fun n => (k n : ℝ) * ‖w n - 1 + (((σ2 / 2) / k n : ℝ) : ℂ)‖) l (𝓝 0) := by
    have h1 : Tendsto (fun n => (σ2 / 2) ^ 2 / (k n : ℝ)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
    rcases Nat.eq_zero_or_pos (k n) with h0 | h0
    · simp [h0]
    have hk0 : (0 : ℝ) < k n := by exact_mod_cast h0
    have h2 := MartingaleLimit.abs_exp_neg_sub_one_add_le (x := σ2 / 2 / k n) (by positivity)
    have h3 : w n - 1 + (((σ2 / 2) / k n : ℝ) : ℂ) = ((Real.exp (-(σ2 / 2 / k n)) - 1 + σ2 / 2 / k n : ℝ) : ℂ) := by
      simp only [hw, neg_div]; push_cast; ring
    rw [h3, norm_real, Real.norm_eq_abs]
    calc (k n : ℝ) * |Real.exp (-(σ2 / 2 / k n)) - 1 + σ2 / 2 / k n| ≤ k n * ((σ2 / 2 / k n) ^ 2 / 2) := by gcongr
      _ = (σ2 / 2) ^ 2 / k n / 2 := by field_simp
      _ ≤ _ := half_le_self (by positivity)
  have hs : Tendsto (fun n => |(k n : ℝ) * ((M n : ℝ)⁻¹ * ∑ m, a n m ^ 2) - σ2|) l (𝓝 0) := by
    simpa using (hsq.sub_const σ2).abs
  have hall : Tendsto (fun n => ψ n ^ k n - w n ^ k n) l (𝓝 0) := by
    have hlim3 := (hq.add hwq).add hs
    rw [add_zero, add_zero] at hlim3
    refine squeeze_zero_norm' ?_ hlim3
    filter_upwards [hk.eventually_gt_atTop 0] with n h0
    have hk0 : (0 : ℝ) < k n := by exact_mod_cast h0
    refine (norm_pow_sub_pow_le_mul (hψ1 n) (hw1 n) _).trans ?_
    set q := (M n : ℝ)⁻¹ * ∑ m, a n m ^ 2
    have h1 : ψ n - w n = (ψ n - 1 + ((q / 2 : ℝ) : ℂ)) - (w n - 1 + (((σ2 / 2) / k n : ℝ) : ℂ)) -
        (((q - σ2 / k n) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1]
    have h2 : (k n : ℝ) * ‖(((q - σ2 / k n) / 2 : ℝ) : ℂ)‖ ≤ |(k n : ℝ) * q - σ2| := by
      rw [norm_real, Real.norm_eq_abs, abs_div, abs_two]
      have h3 : |(k n : ℝ) * q - σ2| = k n * |q - σ2 / k n| := by
        conv_rhs => rw [← abs_of_pos hk0, ← abs_mul, abs_of_pos hk0]
        congr 1; field_simp
      rw [h3]
      have := abs_nonneg (q - σ2 / k n)
      nlinarith
    calc (k n : ℝ) * ‖(ψ n - 1 + ((q / 2 : ℝ) : ℂ)) - (w n - 1 + (((σ2 / 2) / k n : ℝ) : ℂ)) - (((q - σ2 / k n) / 2 : ℝ) : ℂ)‖
        ≤ k n * (‖ψ n - 1 + ((q / 2 : ℝ) : ℂ)‖ + ‖w n - 1 + (((σ2 / 2) / k n : ℝ) : ℂ)‖ + ‖(((q - σ2 / k n) / 2 : ℝ) : ℂ)‖) := by
          gcongr; exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ _ := by rw [mul_add, mul_add]; exact add_le_add le_rfl h2
  have hwk : ∀ᶠ n in l, w n ^ k n = exp (-(σ2 : ℂ) / 2) := by
    filter_upwards [hk.eventually_gt_atTop 0] with n h0
    have hk0 : (k n : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    rw [hw, ← Complex.exp_natCast_mul]
    congr 1; push_cast; field_simp
  have := hall.add_const (exp (-(σ2 : ℂ) / 2))
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [hwk] with n hn
  rw [hn, sub_add_cancel]

section Vector

variable {d : ℕ}

/-- **The central limit theorem for resampling from finite populations.** The population means tend to zero, the second
moments converge, and the population satisfies the condition of Lindeberg at the scale `√k`. -/
theorem tendsto_resampledMeanLaw {M k : ℕ → ℕ} [∀ n, NeZero (M n)] (hk : Tendsto k atTop atTop)
    {v : ∀ n, Fin (M n) → EuclideanSpace ℝ (Fin d)} {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosSemidef)
    (h1 : ∀ i, Tendsto (fun n => (M n : ℝ)⁻¹ * ∑ m, v n m i) atTop (𝓝 0))
    (h2 : ∀ i j, Tendsto (fun n => (M n : ℝ)⁻¹ * ∑ m, v n m i * v n m j) atTop (𝓝 (Γ i j)))
    (h3 : ∀ δ > 0, Tendsto (fun n => (M n : ℝ)⁻¹ * ∑ m, if δ * √(k n) < ‖v n m‖ then ‖v n m‖ ^ 2 else 0) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (fun n => ⟨resampledMeanLaw (v n) (k n), inferInstance⟩) atTop
      (𝓝 ⟨(multivariateGaussian 0 Γ : Measure (EuclideanSpace ℝ (Fin d))), inferInstance⟩) := by
  have hM : ∀ n, (0 : ℝ) < M n := fun n => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (M n))
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk]
  rw [charFun_multivariateGaussian hΓ, inner_zero_right]
  set σ2 := t ⬝ᵥ Γ *ᵥ t with hσ2
  have hσ : 0 ≤ σ2 := by simpa using hΓ.dotProduct_mulVec_nonneg t.ofLp
  -- the projections of the population
  set y : ∀ n, Fin (M n) → ℝ := fun n m => ⟪v n m, t⟫ with hy
  have hbar : ∀ n, ⟪populationMean (v n), t⟫ = (M n : ℝ)⁻¹ * ∑ m, y n m := fun n => by
    rw [populationMean, real_inner_smul_left, sum_inner]
  have hy1 : Tendsto (fun n => (M n : ℝ)⁻¹ * ∑ m, y n m) atTop (𝓝 0) := by
    have h : ∀ n, (M n : ℝ)⁻¹ * ∑ m, y n m = ∑ i, t i * ((M n : ℝ)⁻¹ * ∑ m, v n m i) := fun n => by
      simp only [hy, inner_euclidean_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
    simp only [h]
    simpa using tendsto_finsetSum Finset.univ fun i _ => (h1 i).const_mul (t i)
  have hy2 : Tendsto (fun n => (M n : ℝ)⁻¹ * ∑ m, y n m ^ 2) atTop (𝓝 σ2) := by
    have h : ∀ n, (M n : ℝ)⁻¹ * ∑ m, y n m ^ 2 = ∑ i, ∑ j, t i * t j * ((M n : ℝ)⁻¹ * ∑ m, v n m i * v n m j) := fun n => by
      simp only [hy, inner_sq_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
    have h' : σ2 = ∑ i, ∑ j, t i * t j * Γ i j := by
      simp only [hσ2, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [h, h']
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (h2 i j).const_mul _
  set c : ℕ → ℝ := fun n => (M n : ℝ)⁻¹ * ∑ m, y n m with hc
  set a : ∀ n, Fin (M n) → ℝ := fun n m => (√(k n : ℝ))⁻¹ * (y n m - c n) with ha
  have hcM : ∀ n, ∑ m, y n m = M n * c n := fun n => by rw [hc]; field_simp [(hM n).ne']
  have hsum : ∀ n, ∑ m, a n m = 0 := fun n => by
    simp only [ha]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcM n]; simp
  have hsk : ∀ n, 0 < k n → (k n : ℝ) * ((√(k n : ℝ))⁻¹) ^ 2 = 1 := fun n h => by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact mul_inv_cancel₀ (by exact_mod_cast h.ne')
  have hsq : Tendsto (fun n => (k n : ℝ) * ((M n : ℝ)⁻¹ * ∑ m, a n m ^ 2)) atTop (𝓝 σ2) := by
    have h := hy2.sub (hy1.pow 2)
    rw [zero_pow two_ne_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hk.eventually_gt_atTop 0] with n h0
    have e1 : ∑ m, a n m ^ 2 = ((√(k n : ℝ))⁻¹) ^ 2 * (∑ m, y n m ^ 2 - M n * c n ^ 2) := by
      have : ∀ m, a n m ^ 2 = ((√(k n : ℝ))⁻¹) ^ 2 * (y n m ^ 2 - 2 * c n * y n m + c n ^ 2) := fun m => by
        simp only [ha]; ring
      simp only [this]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcM n]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have e2 := hM n
    rw [e1, show (k n : ℝ) * ((M n : ℝ)⁻¹ * (((√(k n : ℝ))⁻¹) ^ 2 * (∑ m, y n m ^ 2 - M n * c n ^ 2))) =
      ((k n : ℝ) * ((√(k n : ℝ))⁻¹) ^ 2) * ((M n : ℝ)⁻¹ * (∑ m, y n m ^ 2 - M n * c n ^ 2)) by ring, hsk n h0]
    change _ - c n ^ 2 = _
    field_simp
  have hlind : ∀ ε > 0, Tendsto (fun n => (k n : ℝ) * ((M n : ℝ)⁻¹ * ∑ m, if ε < |a n m| then a n m ^ 2 else 0)) atTop (𝓝 0) := by
    intro ε hε
    set δ : ℝ := ε / (2 * (‖t‖ + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    have h := (h3 δ hδ0).const_mul (4 * ‖t‖ ^ 2)
    rw [mul_zero] at h
    refine squeeze_zero' (.of_forall fun n => by
      have := hM n
      refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => ?_))
      split_ifs <;> positivity) ?_ h
    filter_upwards [hk.eventually_ge_atTop 1, hy1.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < ε / 2 by simpa using hε))]
      with n h0 hcn
    have hk1 : (1 : ℝ) ≤ √(k n) := Real.one_le_sqrt.2 (by exact_mod_cast h0)
    have hk0 : 0 < √(k n : ℝ) := by linarith
    have hM0 := hM n
    rw [show (k n : ℝ) * ((M n : ℝ)⁻¹ * ∑ m, if ε < |a n m| then a n m ^ 2 else 0) =
      (M n : ℝ)⁻¹ * ∑ m, k n * (if ε < |a n m| then a n m ^ 2 else 0) by rw [← Finset.mul_sum]; ring,
      show 4 * ‖t‖ ^ 2 * ((M n : ℝ)⁻¹ * ∑ m, if δ * √(k n) < ‖v n m‖ then ‖v n m‖ ^ 2 else 0) =
      (M n : ℝ)⁻¹ * ∑ m, 4 * ‖t‖ ^ 2 * (if δ * √(k n) < ‖v n m‖ then ‖v n m‖ ^ 2 else 0) by rw [← Finset.mul_sum]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity)
    have hyv : |y n m| ≤ ‖v n m‖ * ‖t‖ := abs_real_inner_le_norm _ _
    split_ifs with h4 h5
    · have h6 : |a n m| = (√(k n : ℝ))⁻¹ * |y n m - c n| := by
        simp only [ha]; rw [abs_mul, abs_of_pos (inv_pos.2 hk0)]
      rw [h6, lt_inv_mul_iff₀ hk0] at h4
      have h7 := abs_sub (y n m) (c n)
      have h8 : |c n| ≤ |y n m| := by nlinarith
      have h9 : (k n : ℝ) * a n m ^ 2 = (y n m - c n) ^ 2 := by
        simp only [ha]; rw [mul_pow, ← mul_assoc, hsk n (by omega), one_mul]
      rw [h9, ← sq_abs]
      calc |y n m - c n| ^ 2 ≤ (2 * (‖v n m‖ * ‖t‖)) ^ 2 := by gcongr; linarith
        _ = _ := by ring
    · exfalso
      have h6 : |a n m| = (√(k n : ℝ))⁻¹ * |y n m - c n| := by
        simp only [ha]; rw [abs_mul, abs_of_pos (inv_pos.2 hk0)]
      rw [h6, lt_inv_mul_iff₀ hk0] at h4
      have h7 := abs_sub (y n m) (c n)
      have h8 : ‖v n m‖ * ‖t‖ ≤ δ * √(k n) * (‖t‖ + 1) :=
        mul_le_mul (not_lt.1 h5) (by linarith) (norm_nonneg _) (by positivity)
      have h9 : δ * √(k n) * (‖t‖ + 1) = √(k n) * ε / 2 := by rw [hδ]; field_simp
      have h10 : ε / 2 * 1 ≤ ε / 2 * √(k n) := by gcongr
      have h11 : |c n| < ε / 2 := hcn
      nlinarith
    · rw [mul_zero]; positivity
    · simp
  have key := tendsto_mean_exp_pow_of_lindeberg hk hσ hsum hsq hlind
  have e : ∀ n, charFun (resampledMeanLaw (v n) (k n)) t = ((M n : ℂ)⁻¹ * ∑ m, exp (a n m * I)) ^ k n := fun n => by
    rw [charFun_resampledMeanLaw]
    simp only [ha, inner_sub_left, hbar]
    rfl
  simp only [e]
  convert key using 2
  push_cast
  ring_nf

/-- **The quantitative form.** The distance between the distribution of the resampled mean and the normal distribution is
small if the moment conditions and the condition of Lindeberg hold up to a small enough error. -/
theorem exists_forall_dBL_resampledMeanLaw_le {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (M k : ℕ) [NeZero M] (v : Fin M → EuclideanSpace ℝ (Fin d)), δ⁻¹ ≤ k →
      (∀ i, |(M : ℝ)⁻¹ * ∑ m, v m i| ≤ δ) → (∀ i j, |(M : ℝ)⁻¹ * ∑ m, v m i * v m j - Γ i j| ≤ δ) →
      ((M : ℝ)⁻¹ * ∑ m, if δ * √k < ‖v m‖ then ‖v m‖ ^ 2 else 0) ≤ δ →
      dBL (resampledMeanLaw v k) (multivariateGaussian 0 Γ) ≤ ε := by
  by_contra! hcon
  choose M k hM v h0 h1 h2 h3 h4 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hk : Tendsto k atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono (fun n : ℕ => (?_ : (n : ℝ) ≤ k n)) tendsto_natCast_atTop_atTop)
    have := h0 n
    rw [one_div, inv_inv] at this
    linarith
  have key := tendsto_dBL_of_tendsto (tendsto_resampledMeanLaw hk (v := v) hΓ
    (fun i => squeeze_zero_norm (fun n => h1 n i) hlim)
    (fun i j => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => h2 n i j) hlim))
    fun δ hδ => ?_)
  · obtain ⟨n, hn⟩ := (key.eventually (gt_mem_nhds hε)).exists
    exact absurd (h4 n) (not_lt.2 hn.le)
  · refine squeeze_zero' (.of_forall fun n => ?_) ?_ hlim
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => by split_ifs <;> positivity)
    · filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
      refine le_trans ?_ (h3 n)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity)
      split_ifs with h5 h6 h6
      · exact le_rfl
      · exact absurd (lt_of_le_of_lt (by gcongr) h5) h6
      · positivity
      · exact le_rfl

end Vector

end DependentEmpiricalProcess
