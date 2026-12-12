/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianBanachIsoperimetry
import EmpiricalProcess.Probability.LogConcaveBorell

/-!
# Gaussian measures are log-concave

Every Gaussian measure on a separable real Banach space (in particular every Gaussian law on
`ℝᵖ`, degenerate or not, with any mean) is log-concave in the sense of
`LogConcave.IsLogConcaveMeasure`: `μ(λA + (1 − λ)B) ≥ μ(A)^λ μ(B)^{1−λ}` for compact `A, B`.

## Main results

* `neg_mul_cdf_le_gaussianPDFReal`: the Mills-ratio bound `−x Φ(x) ≤ φ(x)` for all real `x`.
* `concaveOn_log_cdf_stdGaussian`: `log Φ` is concave on `ℝ`.
* `cdf_rpow_mul_rpow_le`: `Φ(a)^λ Φ(b)^{1−λ} ≤ Φ(λa + (1 − λ)b)` for `λ ∈ [0, 1]`.
* `isLogConcaveMeasure_of_isGaussian`: Gaussian measures are log-concave.

## Method

Ehrhard's inequality (van der Vaart and Wellner (2023), Proposition A.2.7, proved for Gaussian
measures on separable Banach spaces in `GaussianBanachIsoperimetry`) gives
`μ(λA + (1 − λ)B) ≥ Φ(λΦ⁻¹(μ(A)) + (1 − λ)Φ⁻¹(μ(B)))`, and the log-concavity of `Φ` turns the
right side into a lower bound `μ(A)^λ μ(B)^{1−λ}`. For the log-concavity of `Φ`: the derivative
of `log Φ` is `φ/Φ`, whose derivative `−φ(xΦ + φ)/Φ²` is nonpositive by the Mills-ratio bound,
obtained from the antitone function `x ↦ Φ(x) + φ(x)/x` on `(−∞, 0)`, which tends to `0` at
`−∞`.
-/

namespace EmpiricalProcess
namespace LogConcave

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Pointwise Topology

/-- `Φ`, the distribution function of `N(0, 1)`. -/
local notation "Φ" => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
/-- `φ`, the density of `N(0, 1)`. -/
local notation "φ" => ProbabilityTheory.gaussianPDFReal 0 1

/-- **Mills-ratio bound**: `−x Φ(x) ≤ φ(x)` for every real `x` (for `x < 0`:
`Φ(x) ≤ φ(x)/|x|`). -/
theorem neg_mul_cdf_le_gaussianPDFReal (x : ℝ) : -x * Φ x ≤ φ x := by
  have hφ := GaussianIsoperimetry.gaussianPDFReal_zero_one_pos x
  rcases le_or_gt 0 x with hx | hx
  · nlinarith [GaussianIsoperimetry.cdf_stdGaussian_pos x]
  set K : ℝ → ℝ := fun y => Φ y + φ y / y with hK
  have hd : ∀ y, y < 0 → HasDerivAt K (-(φ y) / y ^ 2) y := fun y hy => by
    have h1 := (GaussianIsoperimetry.hasDerivAt_cdf_stdGaussian y).add
      ((GaussianComparison.hasDerivAt_gaussianPDFReal_std y).div (hasDerivAt_id y) hy.ne)
    convert h1 using 1 <;>
      first
      | (funext z; simp only [hK, Pi.add_apply, Pi.div_apply, id])
      | (have hy0 : y ≠ 0 := hy.ne; simp only [id]; field_simp; ring)
  have hanti : AntitoneOn K (Iio 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => -(φ y) / y ^ 2) (convex_Iio 0)
      ?_ ?_ ?_
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · rw [interior_Iio]; exact fun y hy => (hd y hy).hasDerivWithinAt
    · rw [interior_Iio]
      exact fun y hy => div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (GaussianIsoperimetry.gaussianPDFReal_zero_one_pos y).le) (sq_nonneg _)
  have hlim : Tendsto K atBot (𝓝 0) := by
    have h1 := tendsto_cdf_atBot (gaussianReal 0 1)
    have h2 := GaussianIsoperimetry.tendsto_gaussianPDFReal_zero_one_atBot.mul
      tendsto_inv_atBot_zero
    simpa [hK, div_eq_mul_inv] using h1.add h2
  have hKx : K x ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [eventually_le_atBot x] with y hy
    exact hanti (mem_Iio.2 (hy.trans_lt hx)) (mem_Iio.2 hx) hy)
  have hKx' : Φ x + φ x / x ≤ 0 := hKx
  have : φ x / x * x = φ x := div_mul_cancel₀ _ hx.ne
  nlinarith

/-- **`log Φ` is concave on `ℝ`.** -/
theorem concaveOn_log_cdf_stdGaussian : ConcaveOn ℝ univ fun x => Real.log (Φ x) := by
  have hpos := GaussianIsoperimetry.cdf_stdGaussian_pos
  have hd : ∀ x, HasDerivAt (fun x => Real.log (Φ x)) (φ x / Φ x) x := fun x =>
    (GaussianIsoperimetry.hasDerivAt_cdf_stdGaussian x).log (hpos x).ne'
  have hr : ∀ x, HasDerivAt (fun x => φ x / Φ x)
      ((-(x * φ x) * Φ x - φ x * φ x) / Φ x ^ 2) x := fun x =>
    (GaussianComparison.hasDerivAt_gaussianPDFReal_std x).div
      (GaussianIsoperimetry.hasDerivAt_cdf_stdGaussian x) (hpos x).ne'
  have hanti : Antitone fun x => φ x / Φ x := by
    refine antitone_of_hasDerivAt_nonpos hr fun x => ?_
    have hm := neg_mul_cdf_le_gaussianPDFReal x
    have hφ := GaussianIsoperimetry.gaussianPDFReal_zero_one_pos x
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    nlinarith
  have hderiv : deriv (fun x => Real.log (Φ x)) = fun x => φ x / Φ x :=
    funext fun x => (hd x).deriv
  refine AntitoneOn.concaveOn_of_deriv convex_univ
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
  rw [hderiv]
  exact hanti.antitoneOn _

/-- **`Φ` is log-concave**: `Φ(a)^λ Φ(b)^{1−λ} ≤ Φ(λa + (1 − λ)b)` for `0 ≤ λ ≤ 1`. -/
theorem cdf_rpow_mul_rpow_le (a b : ℝ) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    Φ a ^ lam * Φ b ^ (1 - lam) ≤ Φ (lam * a + (1 - lam) * b) := by
  have hpos := GaussianIsoperimetry.cdf_stdGaussian_pos
  have h := concaveOn_log_cdf_stdGaussian.2 (mem_univ a) (mem_univ b) hl0
    (show (0 : ℝ) ≤ 1 - lam by linarith) (by ring)
  simp only [smul_eq_mul] at h
  rw [Real.rpow_def_of_pos (hpos a), Real.rpow_def_of_pos (hpos b), ← Real.exp_add,
    ← Real.exp_log (hpos (lam * a + (1 - lam) * b))]
  exact Real.exp_le_exp.2 (by linarith)

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian measures are log-concave.** Every Gaussian measure (Mathlib's `IsGaussian`, any
mean, possibly degenerate) on a separable real Banach space satisfies
`μ(λA + (1 − λ)B) ≥ μ(A)^λ μ(B)^{1−λ}` for compact `A, B` and `0 < λ < 1`. -/
theorem isLogConcaveMeasure_of_isGaussian (μ : Measure E) [IsGaussian μ] :
    IsLogConcaveMeasure μ := by
  refine isLogConcaveMeasure_of_measureReal fun A B hA hB lam hl0 hl1 => ?_
  refine rpow_mul_rpow_le_of_forall_lt measureReal_nonneg measureReal_nonneg measureReal_nonneg
    hl0 hl1 fun a b ha haA hb hbB => ?_
  have ha1 : a < 1 := haA.trans_le measureReal_le_one
  have hb1 : b < 1 := hbB.trans_le measureReal_le_one
  have hΦa := GaussianIsoperimetry.cdf_stdGaussianQuantile ha ha1
  have hΦb := GaussianIsoperimetry.cdf_stdGaussianQuantile hb hb1
  obtain ⟨K, hKc, hKS, hKm⟩ := GaussianBanach.exists_sigmaCompact_subset_add_of_isGaussian μ
    hA.measurableSet hB.measurableSet hl0 hl1
    (a := GaussianIsoperimetry.stdGaussianQuantile a)
    (b := GaussianIsoperimetry.stdGaussianQuantile b) (by rw [hΦa]; exact haA.le)
    (by rw [hΦb]; exact hbB.le)
  calc a ^ lam * b ^ (1 - lam)
      = Φ (GaussianIsoperimetry.stdGaussianQuantile a) ^ lam
        * Φ (GaussianIsoperimetry.stdGaussianQuantile b) ^ (1 - lam) := by rw [hΦa, hΦb]
    _ ≤ _ := cdf_rpow_mul_rpow_le _ _ hl0.le hl1.le
    _ ≤ μ.real (⋃ k, K k) := hKm
    _ ≤ μ.real (lam • A + (1 - lam) • B) := measureReal_mono hKS

end Gaussian

end LogConcave
end EmpiricalProcess
