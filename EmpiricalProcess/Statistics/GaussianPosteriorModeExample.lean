/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.GaussianPosteriorMode
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Lemma 3.4.8 for the standard normal prior on `ℝ`

van der Vaart and Wellner (2023), §3.4.3.2 and Lemma 3.4.8 (pp. 438–440). For the standard normal
prior `N(0, 1)` on `ℝ` the reproducing kernel Hilbert space is `ℝ` with `‖h‖_H = |h|`, and
`σ(μ) = 1`. This file proves the properties `IsDecenteringPair` used by
`GaussianPosteriorMode.lean` for this prior, with elementary one-dimensional arguments, and checks
Lemma 3.4.8 on the posterior with log-likelihood `M(θ) = aθ`.

## Main results

* `ballMass_le_ballMass_zero`: Anderson's inequality on `ℝ`, `μ(B(c, ε)) ≤ μ(B(0, ε))`.
* `exp_mul_ballMass_zero_le`: the second inequality of (3.4.9), `μ(B(c, ε)) ≥ e^{−c²/2}
  μ(B(0, ε))`.
* `ballMass_le_of_lt`: the first inequality of (3.4.9) for `c > ε`,
  `μ(B(c, ε)) ≤ e^{−(c − ε)²/2} μ(B(0, ε))`.
* `isDecenteringPair_stdGaussian`: `IsDecenteringPair (N(0, 1)) ℝ |·| 1`.
* `isBallMode_postMeasure_linear`: for `M(θ) = aθ`, `a` is an `ε`-mode of the posterior for
  every `ε > 0` (the posterior is `N(a, 1)`).
* `posterior_mode_lemma_nonvacuous`: the hypotheses of `posterior_mode_lemma` (the book's form of
  Lemma 3.4.8) hold for this prior and likelihood, with `M̄ = 5a²/2`, and its conclusion is that
  `θ̄ = a` maximizes `aθ − θ²/2`.
-/

namespace EmpiricalProcess.GaussianPosteriorMode

open MeasureTheory Metric Filter Set Topology ProbabilityTheory intervalIntegral
open scoped ENNReal

/-- The unnormalized standard normal density `e^{−x²/2}`. -/
noncomputable def stdDens (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2)

/-- `F(c) = ∫_{c−ε}^{c+ε} e^{−x²/2} dx`, proportional to the `N(0, 1)` mass of `B(c, ε)`. -/
noncomputable def ballMass (ε c : ℝ) : ℝ := ∫ x in (c - ε)..(c + ε), stdDens x

@[fun_prop]
theorem continuous_stdDens : Continuous stdDens := by unfold stdDens; fun_prop

theorem stdDens_pos (x : ℝ) : 0 < stdDens x := Real.exp_pos _

theorem stdDens_neg (x : ℝ) : stdDens (-x) = stdDens x := by simp [stdDens]

theorem intervalIntegrable_stdDens_comp (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun x => stdDens (f x)) volume a b :=
  (continuous_stdDens.comp hf).intervalIntegrable a b

theorem ballMass_eq_shift (ε c : ℝ) : ballMass ε c = ∫ x in (-ε)..ε, stdDens (c + x) := by
  rw [integral_comp_add_left (fun x => stdDens x), ballMass, sub_eq_add_neg]

theorem ballMass_neg (ε c : ℝ) : ballMass ε (-c) = ballMass ε c := by
  rw [ballMass, ballMass]
  have := integral_comp_neg (a := c - ε) (b := c + ε) (fun x => stdDens x)
  simp only [stdDens_neg] at this
  rw [this]
  congr 1 <;> ring

theorem ballMass_pos {ε : ℝ} (hε : 0 < ε) (c : ℝ) : 0 < ballMass ε c :=
  intervalIntegral_pos_of_pos_on (continuous_stdDens.intervalIntegrable _ _)
    (fun x _ => stdDens_pos x) (by linarith)

/-- **Anderson's inequality on `ℝ`**: `F(c) ≤ F(0)`. -/
theorem ballMass_le_ballMass_zero {ε : ℝ} (hε : 0 < ε) (c : ℝ) : ballMass ε c ≤ ballMass ε 0 := by
  wlog hc : 0 ≤ c generalizing c
  · rw [← ballMass_neg]; exact this (-c) (by linarith)
  have hi : ∀ a b, IntervalIntegrable stdDens volume a b :=
    fun a b => continuous_stdDens.intervalIntegrable a b
  have h1 : ballMass ε c = (∫ x in (c - ε)..ε, stdDens x) + ∫ x in ε..(c + ε), stdDens x :=
    (integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
  have h2 : ballMass ε 0 = (∫ x in (-ε)..(c - ε), stdDens x) + ∫ x in (c - ε)..ε, stdDens x := by
    rw [integral_add_adjacent_intervals (hi _ _) (hi _ _), ballMass]
    congr 1 <;> ring
  have h3 : ∫ x in (-ε)..(c - ε), stdDens x = ∫ t in (0 : ℝ)..c, stdDens (t - ε) := by
    rw [integral_comp_sub_right (fun x => stdDens x), zero_sub]
  have h4 : ∫ x in ε..(c + ε), stdDens x = ∫ t in (0 : ℝ)..c, stdDens (t + ε) := by
    rw [integral_comp_add_right (fun x => stdDens x), zero_add]
  have h5 : ∫ t in (0 : ℝ)..c, stdDens (t + ε) ≤ ∫ t in (0 : ℝ)..c, stdDens (t - ε) :=
    integral_mono_on hc (intervalIntegrable_stdDens_comp _ (by fun_prop) _ _)
      (intervalIntegrable_stdDens_comp _ (by fun_prop) _ _) fun t ht => by
        unfold stdDens
        refine Real.exp_le_exp.2 ?_
        nlinarith [ht.1]
  linarith

/-- **The second decentering inequality (3.4.9) on `ℝ`** (Cameron–Martin and symmetry):
`e^{−c²/2} F(0) ≤ F(c)`. -/
theorem exp_mul_ballMass_zero_le {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    Real.exp (-(c ^ 2) / 2) * ballMass ε 0 ≤ ballMass ε c := by
  have hc := ballMass_eq_shift ε c
  have hc' := ballMass_eq_shift ε (-c)
  rw [ballMass_neg] at hc'
  have h0 := ballMass_eq_shift ε 0
  simp only [zero_add] at h0
  have hpt : ∀ x ∈ Icc (-ε) ε, 2 * (Real.exp (-(c ^ 2) / 2) * stdDens x) ≤
      stdDens (c + x) + stdDens (-c + x) := fun x _ => by
    have e1 : stdDens (c + x) = Real.exp (-(c ^ 2) / 2) * stdDens x * Real.exp (-(c * x)) := by
      unfold stdDens; rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have e2 : stdDens (-c + x) = Real.exp (-(c ^ 2) / 2) * stdDens x * Real.exp (c * x) := by
      unfold stdDens; rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [e1, e2]
    have hE : 0 < Real.exp (-(c ^ 2) / 2) * stdDens x := mul_pos (Real.exp_pos _) (stdDens_pos x)
    nlinarith [Real.add_one_le_exp (c * x), Real.add_one_le_exp (-(c * x))]
  have hint : ∫ x in (-ε)..ε, 2 * (Real.exp (-(c ^ 2) / 2) * stdDens x) ≤
      ∫ x in (-ε)..ε, (stdDens (c + x) + stdDens (-c + x)) :=
    integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← h0, ← hc, ← hc'] at hint
  linarith

/-- **The first decentering inequality (3.4.9) on `ℝ`**, at the minimizer `h = c − ε` of `|h|`
over the closed ball: `F(c) ≤ e^{−(c−ε)²/2} F(0)` for `c > ε`. -/
theorem ballMass_le_of_lt {ε c : ℝ} (hε : 0 < ε) (hc : ε < c) :
    ballMass ε c ≤ Real.exp (-((c - ε) ^ 2) / 2) * ballMass ε 0 := by
  have hpt : ∀ x ∈ Icc (-ε) ε, stdDens (c + x) ≤
      Real.exp (-((c - ε) ^ 2) / 2) * stdDens (ε + x) := fun x hx => by
    unfold stdDens
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [hx.1]
  have hint : ∫ x in (-ε)..ε, stdDens (c + x) ≤
      ∫ x in (-ε)..ε, Real.exp (-((c - ε) ^ 2) / 2) * stdDens (ε + x) :=
    integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
  rw [intervalIntegral.integral_const_mul, ← ballMass_eq_shift, ← ballMass_eq_shift] at hint
  exact hint.trans (mul_le_mul_of_nonneg_left (ballMass_le_ballMass_zero hε ε)
    (Real.exp_pos _).le)

/-- `(c − ε)²/2 ≤ log (F(0)/F(c))` for `c > ε`. -/
theorem sq_div_two_le_log_ballMass {ε c : ℝ} (hε : 0 < ε) (hc : ε < c) :
    (c - ε) ^ 2 / 2 ≤ Real.log (ballMass ε 0 / ballMass ε c) := by
  have h0 := ballMass_pos hε 0
  have hc' := ballMass_pos hε c
  rw [Real.le_log_iff_exp_le (div_pos h0 hc'), le_div_iff₀ hc']
  have := mul_le_mul_of_nonneg_left (ballMass_le_of_lt hε hc) (Real.exp_pos ((c - ε) ^ 2 / 2)).le
  rw [← mul_assoc, ← Real.exp_add] at this
  have he : (c - ε) ^ 2 / 2 + -((c - ε) ^ 2) / 2 = 0 := by ring
  rw [he, Real.exp_zero, one_mul] at this
  linarith

/-! ### The standard normal measure -/

/-- A continuous nonnegative density integrates over a ball as an interval integral. -/
theorem withDensity_ball {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ x, 0 ≤ ψ x) {ε : ℝ}
    (hε : 0 < ε) (c : ℝ) :
    (volume.withDensity fun x => ENNReal.ofReal (ψ x)) (ball c ε) =
      ENNReal.ofReal (∫ x in (c - ε)..(c + ε), ψ x) := by
  rw [withDensity_apply _ measurableSet_ball, Real.ball_eq_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal
      ((hψ.integrableOn_Icc (a := c - ε) (b := c + ε)).mono_set Ioo_subset_Icc_self)
      (ae_of_all _ hψ0),
    integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

/-- The normalizing constant `(2π)^{−1/2}`. -/
noncomputable def stdConst : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

theorem stdConst_pos : 0 < stdConst := inv_pos.2 (Real.sqrt_pos.2 (by positivity))

theorem gaussianPDFReal_eq (a x : ℝ) : gaussianPDFReal a 1 x = stdConst * stdDens (x - a) := by
  simp [gaussianPDFReal, stdConst, stdDens]

theorem gaussianReal_zero_one_eq :
    gaussianReal 0 1 = volume.withDensity fun x => ENNReal.ofReal (stdConst * stdDens x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  apply congrArg (fun f : ℝ → ℝ≥0∞ => volume.withDensity f)
  funext x
  rw [gaussianPDF, gaussianPDFReal_eq, sub_zero]

theorem gaussianReal_ball {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    gaussianReal 0 1 (ball c ε) = ENNReal.ofReal (stdConst * ballMass ε c) := by
  rw [gaussianReal_zero_one_eq, withDensity_ball (ψ := fun x => stdConst * stdDens x)
    (by fun_prop) (fun x => (mul_pos stdConst_pos (stdDens_pos x)).le) hε,
    intervalIntegral.integral_const_mul, ballMass]

theorem gaussianReal_real_ball {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    (gaussianReal 0 1).real (ball c ε) = stdConst * ballMass ε c := by
  rw [measureReal_def, gaussianReal_ball hε,
    ENNReal.toReal_ofReal (mul_pos stdConst_pos (ballMass_pos hε c)).le]

/-- **`IsDecenteringPair` for the standard normal prior** on `ℝ`, with RKHS `ℝ`, `‖h‖_H = |h|` and
`σ = 1`. -/
theorem isDecenteringPair_stdGaussian :
    IsDecenteringPair (gaussianReal 0 1) univ (fun h => |h|) 1 where
  small_ball_pos ε hε := by
    rw [gaussianReal_ball hε]
    exact ENNReal.ofReal_pos.2 (mul_pos stdConst_pos (ballMass_pos hε 0))
  lower θ ε hε _ η hη := by
    rw [gaussianReal_real_ball hε, gaussianReal_real_ball hε,
      mul_div_mul_left _ _ stdConst_pos.ne']
    have h0 := ballMass_pos hε 0
    have hθ := ballMass_pos hε θ
    rcases le_or_gt |θ| ε with hle | hlt
    · refine ⟨0, mem_univ _, by simpa [Real.dist_eq] using hle, ?_⟩
      have : 0 ≤ Real.log (ballMass ε 0 / ballMass ε θ) :=
        Real.log_nonneg ((one_le_div hθ).2 (ballMass_le_ballMass_zero hε θ))
      simp only [abs_zero]
      linarith
    · rcases lt_abs.1 hlt with hpos | hneg
      · refine ⟨θ - ε, mem_univ _, by simp [abs_of_pos hε], ?_⟩
        rw [abs_of_pos (by linarith)]
        linarith [sq_div_two_le_log_ballMass hε hpos]
      · refine ⟨θ + ε, mem_univ _, by simp [abs_of_pos hε], ?_⟩
        have := sq_div_two_le_log_ballMass hε hneg
        rw [ballMass_neg] at this
        rw [sq_abs]
        have he : (θ + ε) ^ 2 = (-θ - ε) ^ 2 := by ring
        rw [he]
        linarith
  upper θ _ ε hε := by
    rw [gaussianReal_real_ball hε, gaussianReal_real_ball hε, sq_abs]
    have := exp_mul_ballMass_zero_le hε θ
    rw [neg_div] at this
    nlinarith [stdConst_pos]
  norm_le h _ := by rw [Real.norm_eq_abs, one_mul]
  isCompact_ball r := by
    have : {h : ℝ | h ∈ univ ∧ |h| ≤ r} = closedBall 0 r := by
      ext h; simp
    rw [this]
    exact isCompact_closedBall 0 r

/-! ### The posterior for the log-likelihood `M(θ) = aθ` -/

theorem postMeasure_linear_eq (a : ℝ) :
    postMeasure (gaussianReal 0 1) (fun t => a * t) =
      volume.withDensity fun x =>
        ENNReal.ofReal (stdConst * Real.exp (a ^ 2 / 2) * stdDens (x - a)) := by
  rw [postMeasure, gaussianReal_zero_one_eq, ← withDensity_mul]
  · congr 1
    funext x
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (mul_pos stdConst_pos (stdDens_pos x)).le]
    congr 1
    unfold stdDens
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  · exact ENNReal.measurable_ofReal.comp (continuous_const.mul continuous_stdDens).measurable
  · exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (by fun_prop)).measurable

theorem postMeasure_linear_ball (a : ℝ) {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    postMeasure (gaussianReal 0 1) (fun t => a * t) (ball c ε) =
      ENNReal.ofReal (stdConst * Real.exp (a ^ 2 / 2) * ballMass ε (c - a)) := by
  rw [postMeasure_linear_eq,
    withDensity_ball (ψ := fun x => stdConst * Real.exp (a ^ 2 / 2) * stdDens (x - a))
    (by fun_prop)
    (fun x => (mul_pos (mul_pos stdConst_pos (Real.exp_pos _)) (stdDens_pos _)).le) hε,
    intervalIntegral.integral_const_mul, integral_comp_sub_right (fun x => stdDens x), ballMass]
  congr 3 <;> ring

/-- For `M(θ) = aθ`, the point `a` is an `ε`-mode of the posterior `e^{aθ} N(0, 1)(dθ)` for
every `ε > 0`. -/
theorem isBallMode_postMeasure_linear (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsBallMode (postMeasure (gaussianReal 0 1) (fun t => a * t)) ε a := by
  intro c
  rw [postMeasure_linear_ball a hε, postMeasure_linear_ball a hε, sub_self]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (ballMass_le_ballMass_zero hε _)
    (mul_pos stdConst_pos (Real.exp_pos _)).le)

theorem postMeasure_linear_univ (a : ℝ) :
    postMeasure (gaussianReal 0 1) (fun t => a * t) univ =
      ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
  rw [postMeasure_linear_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have : (fun x => ENNReal.ofReal (stdConst * Real.exp (a ^ 2 / 2) * stdDens (x - a))) =
      fun x => ENNReal.ofReal (Real.exp (a ^ 2 / 2)) * gaussianPDF a 1 x := by
    funext x
    rw [gaussianPDF, gaussianPDFReal_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring_nf
  rw [this, lintegral_const_mul _ (measurable_gaussianPDF a 1), lintegral_gaussianPDF_eq_one _
    one_ne_zero, mul_one]

/-- **Non-vacuity of `posterior_mode_lemma`** (Lemma 3.4.8): for the standard normal prior on
`ℝ` (RKHS `ℝ`, `‖h‖_H = |h|`, `σ = 1`) and `M(θ) = aθ` (which satisfies
`M(θ) ≤ 5a²/2 + θ²/10`), the constant sequence `θₘ = a` consists of `εₘ`-modes of the
normalized posterior `N(a, 1)` for any `εₘ ↓ 0`, all hypotheses of `posterior_mode_lemma` hold,
and its conclusion identifies the limit `a` as the maximizer of the penalized criterion
`θ ↦ aθ − θ²/2`. -/
theorem posterior_mode_lemma_nonvacuous (a : ℝ) {ε : ℕ → ℝ} (hε : ∀ m, 0 < ε m)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    (∀ m, IsBallMode ((postMeasure (gaussianReal 0 1) (fun t => a * t) univ)⁻¹ •
      postMeasure (gaussianReal 0 1) (fun t => a * t)) (ε m) a) ∧
    IsCompact (closure (range fun _ : ℕ => a)) ∧
    ∀ θ' : ℝ, a * θ' - |θ'| ^ 2 / 2 ≤ a * a - |a| ^ 2 / 2 := by
  have huniv := postMeasure_linear_univ a
  have h0 : 0 < postMeasure (gaussianReal 0 1) (fun t => a * t) univ := by
    rw [huniv]; exact ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have ht : postMeasure (gaussianReal 0 1) (fun t => a * t) univ ≠ ∞ := by
    rw [huniv]; exact ENNReal.ofReal_ne_top
  have hmode : ∀ m, IsBallMode ((postMeasure (gaussianReal 0 1) (fun t => a * t) univ)⁻¹ •
      postMeasure (gaussianReal 0 1) (fun t => a * t)) (ε m) a := fun m =>
    (isBallMode_smul_iff _ (ENNReal.inv_ne_zero.2 ht) (ENNReal.inv_ne_top.2 h0.ne') _ _).2
      (isBallMode_postMeasure_linear a (hε m))
  have hMb : ∀ t : ℝ, a * t ≤ 5 * a ^ 2 / 2 + ‖t‖ ^ 2 / (10 * 1 ^ 2) := fun t => by
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (t - 5 * a)]
  obtain ⟨hcpt, hmax⟩ := posterior_mode_lemma (θ := fun _ => a) isDecenteringPair_stdGaussian
    one_pos (by fun_prop) hMb h0 ht hε hε0 hmode
  refine ⟨hmode, hcpt, fun θ' => ?_⟩
  exact (hmax a tendsto_const_nhds.mapClusterPt).2 θ' (mem_univ _)

end EmpiricalProcess.GaussianPosteriorMode
