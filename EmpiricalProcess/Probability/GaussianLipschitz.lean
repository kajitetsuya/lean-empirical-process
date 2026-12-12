/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianConcentration
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Gaussian concentration for Lipschitz functions

van der Vaart and Wellner (2023), Lemma A.2.2 (p. 604), second inequality, for an arbitrary
Lipschitz function of a standard Gaussian vector in a finite-dimensional real inner product
space `E`, with the Maurey–Pisier constant.

## Main results

* `exists_differentiable_lipschitzWith_approx`: an `L`-Lipschitz `F : E → ℝ` is uniformly
  within `L ε` of a differentiable `L`-Lipschitz function (convolution with a normed smooth bump
  of radius `ε`). This is the approximation step of the proof of Lemma A.2.2 (smooth
  approximation without increasing the Lipschitz norm).
* `lintegral_exp_mul_sub_integral_le_of_lipschitzWith`: if `F` is `L`-Lipschitz and
  `X ~ N(0, I_E)`, then `E exp(r (F(X) − E F(X))) ≤ exp(π² r² L² / 8)` for every real `r`.
* `hasSubgaussianMGF_sub_integral_of_lipschitzWith`: the same in Mathlib's form
  (`HasSubgaussianMGF` with parameter `π² L² / 4`).
* `measure_le_sub_integral_le_of_lipschitzWith`,
  `measure_sub_integral_le_neg_le_of_lipschitzWith`,
  `measure_le_abs_sub_integral_le_of_lipschitzWith`: `P(F − EF ≥ t) ≤ exp(−2t²/(π²L²))`,
  `P(F − EF ≤ −t) ≤ exp(−2t²/(π²L²))` and `P(|F − EF| ≥ t) ≤ 2 exp(−2t²/(π²L²))`.

## Deviations from the book

* **Constant.** The book's Lemma A.2.2 gives `P(f(Z) − E f(Z) > λ) ≤ exp(−λ²/2)` for
  `‖f‖_Lip ≤ 1` (Ornstein–Uhlenbeck semigroup, sharp moment generating function constant `1/2`).
  Here the constant in the moment generating function is `π²/8` (Maurey–Pisier interpolation,
  `EmpiricalProcess.GaussianConcentration.lintegral_exp_mul_sub_integral_le`), so the tail
  exponent is `2λ²/(π²L²)`, smaller than the book's `λ²/(2L²)` by the factor `4/π²`. The book's
  constant is proved in `EmpiricalProcess.Probability.GaussianConcentrationSharp`
  (`GaussianConcentrationSharp.lintegral_exp_mul_sub_integral_le_of_lipschitzWith_sharp`).
* **Generality.** Any finite-dimensional real inner product space `E` (the book: `ℝ^d`), any
  Lipschitz constant `L` (the book: `L ≤ 1`, which is the same up to scaling), and the
  inequalities `≥ t` rather than `> t` (stronger).
* The first inequality of Lemma A.2.2 (about the median, via the Gaussian isoperimetric
  inequality) is not formalized.
-/

namespace EmpiricalProcess
namespace GaussianLipschitz

open MeasureTheory ProbabilityTheory Real Set Filter Metric ContinuousLinearMap
open GaussianConcentration
open scoped ENNReal NNReal Topology Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Smoothing a Lipschitz function -/

/-- **Smooth approximation of Lipschitz functions.** For `F : E → ℝ` `L`-Lipschitz and `ε > 0`
there is a differentiable `L`-Lipschitz `G` with `|G x − F x| ≤ L ε` for all `x`
(the convolution of `F` with a normed smooth bump function supported in the ball of radius
`ε`, with respect to an additive Haar measure). -/
theorem exists_differentiable_lipschitzWith_approx {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : E → ℝ, Differentiable ℝ G ∧ LipschitzWith L G ∧ ∀ x, |G x - F x| ≤ L * ε := by
  let μ : Measure E := Measure.addHaar
  let φ : ContDiffBump (0 : E) := ⟨ε / 2, ε, by positivity, by linarith⟩
  let ψ : E → ℝ := φ.normed μ
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport_normed
  have hψd : ContDiff ℝ 1 ψ := φ.contDiff_normed
  have hFc : Continuous F := hF.continuous
  have hFl : LocallyIntegrable F μ := hFc.locallyIntegrable
  set G : E → ℝ := ψ ⋆[lsmul ℝ ℝ, μ] F with hGdef
  refine ⟨G, fun x => (hψc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hψd hFl x).differentiableAt,
    ?_, fun x => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hx := hψc.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hFl x
    have hy := hψc.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hFl y
    rw [Real.dist_eq, hGdef, convolution_def, convolution_def, ← integral_sub hx hy]
    calc |∫ t, (lsmul ℝ ℝ (ψ t) (F (x - t)) - lsmul ℝ ℝ (ψ t) (F (y - t))) ∂μ|
        ≤ ∫ t, ψ t * (L * dist x y) ∂μ := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
            (ae_of_all _ fun t => ?_)
          simp only [lsmul_apply, smul_eq_mul, ← mul_sub, norm_mul, Real.norm_eq_abs]
          rw [abs_of_nonneg (show 0 ≤ ψ t from φ.nonneg_normed t)]
          refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
          have := hF.dist_le_mul (x - t) (y - t)
          rwa [dist_sub_right, Real.dist_eq] at this
      _ = L * dist x y := by rw [integral_mul_const, φ.integral_normed, one_mul]
  · rw [← Real.dist_eq]
    refine ContDiffBump.dist_normed_convolution_le hFc.aestronglyMeasurable fun y hy => ?_
    refine (hF.dist_le_mul y x).trans ?_
    exact mul_le_mul_of_nonneg_left (mem_ball.1 hy).le L.coe_nonneg

/-! ### Concentration -/

/-- A Lipschitz function of a standard Gaussian vector is integrable. -/
theorem integrable_stdGaussian_of_lipschitzWith {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) :
    Integrable F (stdGaussian E) :=
  Integrable.mono' ((integrable_const |F 0|).add (integrable_norm_stdGaussian.const_mul L))
    hF.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => by
      have h := hF.dist_le_mul x 0
      rw [dist_zero_right, Real.dist_eq] at h
      rw [Real.norm_eq_abs]
      have := abs_sub_abs_le_abs_sub (F x) (F 0)
      show |F x| ≤ |F 0| + L * ‖x‖
      linarith)

/-- **Gaussian concentration for Lipschitz functions (Maurey–Pisier constant).** If `F : E → ℝ`
is `L`-Lipschitz and `X ~ N(0, I_E)`, then for every real `r`,
`E exp(r (F(X) − E F(X))) ≤ exp(π² r² L² / 8)`.

This is the moment generating function bound of vdV&W (2023), Lemma A.2.2 (p. 604), with the
constant `π²/8` in place of the book's `1/2`. The proof follows the book's reduction to smooth
functions (proof of Lemma A.2.2, pp. 604–605):
`exists_differentiable_lipschitzWith_approx` gives a differentiable `L`-Lipschitz
`G` within `L ε` of `F`, to which the Maurey–Pisier bound for functions with bounded gradient
applies, and `ε → 0`. -/
theorem lintegral_exp_mul_sub_integral_le_of_lipschitzWith {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) (r : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (r * (F x - ∫ y, F y ∂stdGaussian E))) ∂stdGaussian E
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * L ^ 2 / 8)) := by
  set γ := stdGaussian E
  set c := π ^ 2 * r ^ 2 * (L : ℝ) ^ 2 / 8
  have hFi := integrable_stdGaussian_of_lipschitzWith hF
  have key : ∀ ε : ℝ, 0 < ε →
      ∫⁻ x, ENNReal.ofReal (Real.exp (r * (F x - ∫ y, F y ∂γ))) ∂γ
        ≤ ENNReal.ofReal (Real.exp (2 * |r| * L * ε + c)) := by
    intro ε hε
    obtain ⟨G, hGd, hGL, hGF⟩ := exists_differentiable_lipschitzWith_approx hF hε
    have hGi := integrable_stdGaussian_of_lipschitzWith hGL
    have hfd : ∀ x, ‖fderiv ℝ G x‖ ≤ L := fun x => norm_fderiv_le_of_lipschitz ℝ hGL
    have hint : |∫ y, F y ∂γ - ∫ y, G y ∂γ| ≤ L * ε := by
      rw [← integral_sub hFi hGi, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (integrable_const ((L : ℝ) * ε))
        (ae_of_all _ fun x => ?_)).trans (by simp)
      rw [Real.norm_eq_abs, abs_sub_comm]; exact hGF x
    have hpt : ∀ x, r * (F x - ∫ y, F y ∂γ)
        ≤ 2 * |r| * L * ε + r * (G x - ∫ y, G y ∂γ) := by
      intro x
      have h1 : |(F x - ∫ y, F y ∂γ) - (G x - ∫ y, G y ∂γ)| ≤ 2 * (L * ε) := by
        have h2 := hGF x
        rw [abs_sub_comm] at h2
        calc |(F x - ∫ y, F y ∂γ) - (G x - ∫ y, G y ∂γ)|
            = |(F x - G x) - (∫ y, F y ∂γ - ∫ y, G y ∂γ)| := by ring_nf
          _ ≤ |F x - G x| + |∫ y, F y ∂γ - ∫ y, G y ∂γ| := abs_sub _ _
          _ ≤ 2 * (L * ε) := by linarith
      have h3 : r * ((F x - ∫ y, F y ∂γ) - (G x - ∫ y, G y ∂γ)) ≤ |r| * (2 * (L * ε)) :=
        (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      nlinarith
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (r * (F x - ∫ y, F y ∂γ))) ∂γ
        ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (2 * |r| * L * ε)) *
            ENNReal.ofReal (Real.exp (r * (G x - ∫ y, G y ∂γ))) ∂γ := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hpt x))
      _ = ENNReal.ofReal (Real.exp (2 * |r| * L * ε)) *
            ∫⁻ x, ENNReal.ofReal (Real.exp (r * (G x - ∫ y, G y ∂γ))) ∂γ := by
          rw [lintegral_const_mul]
          have := hGd.continuous
          exact (by fun_prop : Continuous fun x =>
            Real.exp (r * (G x - ∫ y, G y ∂γ))).measurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal (Real.exp (2 * |r| * L * ε)) * ENNReal.ofReal (Real.exp c) := by
          gcongr
          exact lintegral_exp_mul_sub_integral_le hGd hfd r
      _ = ENNReal.ofReal (Real.exp (2 * |r| * L * ε + c)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * |r| * L * ε + c)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp c))) := by
    have hc : Continuous fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * |r| * L * ε + c)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

/-- The Lipschitz Maurey–Pisier bound in Mathlib's form: `F(X) − E F(X)` has a sub-Gaussian
moment generating function with parameter `π² L² / 4`. -/
theorem hasSubgaussianMGF_sub_integral_of_lipschitzWith {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) :
    HasSubgaussianMGF (fun x => F x - ∫ y, F y ∂stdGaussian E)
      ⟨π ^ 2 * L ^ 2 / 4, by positivity⟩ (stdGaussian E) :=
  hasSubgaussianMGF_of_lintegral_exp_le
    (hF.continuous.sub continuous_const).measurable.aemeasurable _ fun t => by
      have h := lintegral_exp_mul_sub_integral_le_of_lipschitzWith hF t
      convert h using 3
      show π ^ 2 * (L : ℝ) ^ 2 / 4 * t ^ 2 / 2 = π ^ 2 * t ^ 2 * L ^ 2 / 8
      ring

/-- **Upper tail of a Lipschitz function of a Gaussian vector** (vdV&W (2023), Lemma A.2.2,
second inequality, p. 604, with the Maurey–Pisier constant): for `F` `L`-Lipschitz and `t ≥ 0`,
`P(F(X) − E F(X) ≥ t) ≤ exp(−2t²/(π²L²))`. The book has `exp(−t²/(2L²))` (for `> t`). -/
theorem measure_le_sub_integral_le_of_lipschitzWith {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) {t : ℝ} (ht : 0 ≤ t) :
    stdGaussian E {x | t ≤ F x - ∫ y, F y ∂stdGaussian E}
      ≤ ENNReal.ofReal (Real.exp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))) := by
  have hX : AEMeasurable (fun x => F x - ∫ y, F y ∂stdGaussian E) (stdGaussian E) :=
    (hF.continuous.sub continuous_const).measurable.aemeasurable
  have := measure_le_le_of_lintegral_exp_le hX (K := π ^ 2 * L ^ 2 / 8) (by positivity)
    (fun r _ => by
      have h := lintegral_exp_mul_sub_integral_le_of_lipschitzWith hF r
      convert h using 3; ring) ht
  convert this using 4
  ring

/-- **Lower tail of a Lipschitz function of a Gaussian vector** (Maurey–Pisier constant):
`P(F(X) − E F(X) ≤ −t) ≤ exp(−2t²/(π²L²))` for `t ≥ 0`. -/
theorem measure_sub_integral_le_neg_le_of_lipschitzWith {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) {t : ℝ} (ht : 0 ≤ t) :
    stdGaussian E {x | F x - ∫ y, F y ∂stdGaussian E ≤ -t}
      ≤ ENNReal.ofReal (Real.exp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))) := by
  have h := measure_le_sub_integral_le_of_lipschitzWith hF.neg ht
  refine le_of_eq_of_le (congrArg _ ?_) h
  ext x
  simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg]
  constructor <;> intro hx <;> linarith

/-- **Two-sided concentration of a Lipschitz function of a Gaussian vector** (vdV&W (2023),
Lemma A.2.2, p. 604, applied to `F` and `−F`, Maurey–Pisier constant):
`P(|F(X) − E F(X)| ≥ t) ≤ 2 exp(−2t²/(π²L²))` for `t ≥ 0`. -/
theorem measure_le_abs_sub_integral_le_of_lipschitzWith {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) {t : ℝ} (ht : 0 ≤ t) :
    stdGaussian E {x | t ≤ |F x - ∫ y, F y ∂stdGaussian E|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))) := by
  have hX : AEMeasurable (fun x => F x - ∫ y, F y ∂stdGaussian E) (stdGaussian E) :=
    (hF.continuous.sub continuous_const).measurable.aemeasurable
  have := measure_le_abs_le_of_lintegral_exp_le hX (K := π ^ 2 * L ^ 2 / 8) (by positivity)
    (fun r => by
      have h := lintegral_exp_mul_sub_integral_le_of_lipschitzWith hF r
      convert h using 3; ring) ht
  convert this using 4
  ring

/-! ### Non-vacuity -/

/-- The Lipschitz theorem applies to the Euclidean norm on `ℝ²`, which is `1`-Lipschitz but not
differentiable at the origin (so the gradient form of the bound does not apply directly). -/
example (t : ℝ) (ht : 0 ≤ t) :
    stdGaussian (EuclideanSpace ℝ (Fin 2))
        {x | t ≤ |‖x‖ - ∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 2))|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * t ^ 2 / (π ^ 2 * (1 : ℝ≥0) ^ 2)))) :=
  measure_le_abs_sub_integral_le_of_lipschitzWith (F := fun x => ‖x‖) lipschitzWith_one_norm ht

end GaussianLipschitz
end EmpiricalProcess
