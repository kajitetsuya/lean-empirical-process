/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianIsoperimetryHigher
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import EmpiricalProcess.Probability.LindebergFeller
import EmpiricalProcess.Donsker.Rademacher
import EmpiricalProcess.Bootstrap.Inequality
import EmpiricalProcess.Probability.GaussianComparison

/-!
# Bobkov's inequality: the two-point space, the discrete cube and the Gaussian line

Toward van der Vaart and Wellner (2023), Appendix A.2, Corollary A.2.12 (p. 611), the Gaussian
isoperimetric inequality, along the route of S. G. Bobkov, *An isoperimetric inequality on the
discrete cube, and an elementary proof of the isoperimetric inequality in Gauss space*, Ann.
Probab. 25 (1997), 206–214. Throughout `Φ` and `φ` are the distribution function and the density
of `N(0, 1)`, `Φ⁻¹` is the standard normal quantile function (`stdGaussianQuantile`) and
`I = φ ∘ Φ⁻¹` is the **Gaussian isoperimetric profile** (`gaussianIsoperimetricProfile`), extended
by `0` outside `(0, 1)`; `I(γ(H))` is the Gaussian perimeter of a half-space `H`.

## Main results

* `gaussianIsoperimetricProfile`: continuous on `ℝ`, `I(Φ(x)) = φ(x)`, `I' = −Φ⁻¹` on `(0, 1)`,
  `0 ≤ I ≤ 1`.
* `gaussianIsoperimetricProfile_midpoint_le` (**the two-point inequality**): for `a, b ∈ [0, 1]`,
  `I((a + b)/2) ≤ ½ √(I(a)² + ((a − b)/2)²) + ½ √(I(b)² + ((a − b)/2)²)`.
* `gaussianIsoperimetricProfile_mean_le_cube` (**Bobkov's inequality on the discrete cube**): for
  `f : {0, 1}ⁿ → [0, 1]` and the uniform measure, `I(E f) ≤ E √(I(f)² + |∇f|²)` with the
  discrete gradient `|∇f|²(x) = ∑ᵢ ((f(x) − f(x ⊕ eᵢ))/2)²` (`cubeGradSq`).
* `tendstoInDistribution_rademacherSum`: `n^{-1/2} ∑ᵢ εᵢ ⇝ N(0, 1)` under the uniform measure on
  the cube.
* `gaussianIsoperimetricProfile_integral_le` (**Bobkov's functional inequality on the Gaussian
  line**): for `g : ℝ → [0, 1]` differentiable with a uniformly continuous derivative and
  `Z ~ N(0, 1)`, `I(E g(Z)) ≤ E √(I(g(Z))² + g'(Z)²)`.

## Method

* **Two points.** With `x = (a + b)/2` and `h = (a − b)/2 ≥ 0`, the function
  `G(h) = √(I(x + h)² + h²) + √(I(x − h)² + h²)` is nondecreasing on `[0, min(x, 1 − x)]`, so
  `G(h) ≥ G(0) = 2 I(x)`. With `p = Φ⁻¹(x + h)`, `q = Φ⁻¹(x − h)`, so that `2h = Φ(p) − Φ(q)`,
  `G'(h) = (h − p φ(p))/√(φ(p)² + h²) + (h + q φ(q))/√(φ(q)² + h²)`. Put `a' = h + q φ(q)`,
  `b' = p φ(p) − h`. Then `a' − b' = ∫_q^p t² φ(t) dt ≥ 0` (monotonicity of `Φ(t) − t φ(t)`), and
  `a' φ(p) − b' φ(q) = h (φ(p) + φ(q)) − (p − q) φ(p) φ(q) ≥ 0`, which says that the mean of `φ`
  over `[q, p]` is at least the harmonic mean of `φ(p)` and `φ(q)`; this follows from the
  convexity of `1/φ` (with `λ` the harmonic mean, `φ − 2λ + λ²/φ = (φ − λ)²/φ ≥ 0`, and `1/φ`
  lies below its chord). The two facts give `b'/√(φ(p)² + h²) ≤ a'/√(φ(q)² + h²)`, i.e.
  `G' ≥ 0`.
* **Tensorization.** Induction on `n`: averaging over the last `n` coordinates and applying the
  two-point inequality to the two conditional means, the inductive hypothesis and Minkowski's
  inequality `√((∑ aᵢ)² + (∑ bᵢ)²) ≤ ∑ √(aᵢ² + bᵢ²)` give the claim.
* **Central limit theorem.** The cube inequality is applied to `x ↦ g(n^{-1/2} ∑ᵢ εᵢ(x))`.
  Flipping a coordinate moves the sum by `2 n^{-1/2}`, so by a first-order Taylor bound each
  squared discrete partial derivative is at most `n⁻¹ (|g'| + ε)²` once `g'` oscillates by less
  than `ε` over distances `2 n^{-1/2}`; hence the right side exceeds `E √(I(g)² + g'²)` of the
  Rademacher sum by at most `ε`. The Lindeberg–Feller theorem gives the limit.

## From the functional inequality to sets

Writing `g = Φ ∘ u`, `E √(I(g)² + g'²) = E φ(u) √(1 + u'²)` is the Gaussian perimeter of the
subgraph `{(x, s) : s < u(x)}` and `I(E g)` is `I` of its Gaussian measure, so
`gaussianIsoperimetricProfile_integral_le` is the perimeter (infinitesimal) form of the Gaussian
isoperimetric inequality for smooth subgraphs. The extension to Lipschitz `g` is in
`EmpiricalProcess.Probability.BobkovLipschitz`, and the passage to sets, which gives
`GaussianSubgraphIsoperimetricInequality ℝ` and hence the isoperimetric inequality in every
dimension, is in `EmpiricalProcess.Probability.BobkovSets`.

## Deviations from the source

* The book proves Corollary A.2.12 from the Ehrhard–Latała–Borell inequality
  (Proposition A.2.7, pp. 607–609); Bobkov's functional route is not the book's argument.
* The Gaussian functional inequality is stated in dimension one, for `g` with values in `[0, 1]`,
  differentiable everywhere with a uniformly continuous derivative (bounded derivative then
  follows, `exists_abs_deriv_le_of_uniformContinuous`); Bobkov states it for smooth `g` in every
  dimension.
* The cube is `Fin n → Bool` with flips `x ⊕ eᵢ = Function.update x i (!x i)`, and the cube
  inequality is for real `f` with values in `[0, 1]`.
-/

namespace EmpiricalProcess
namespace GaussianIsoperimetry

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal BoundedContinuousFunction

/-- `Φ`, the distribution function of `N(0, 1)`. -/
local notation "Φ" => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)

/-- `φ`, the density of `N(0, 1)`. -/
local notation "φ" => ProbabilityTheory.gaussianPDFReal 0 1

/-! ### The density and the distribution function of `N(0, 1)` -/

lemma gaussianPDFReal_zero_one_pos (x : ℝ) : 0 < φ x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

lemma continuous_gaussianPDFReal_zero_one : Continuous φ :=
  continuous_iff_continuousAt.2 fun x =>
    (GaussianComparison.hasDerivAt_gaussianPDFReal_std x).continuousAt

/-- `Φ(y) − Φ(0) = ∫₀^y φ`. -/
lemma cdf_stdGaussian_sub_cdf_zero (y : ℝ) : Φ y - Φ 0 = ∫ x in (0 : ℝ)..y, φ x := by
  have hset : ∀ {a b : ℝ}, a ≤ b → Φ b - Φ a = ∫ x in a..b, φ x := fun {a b} hab => by
    rw [cdf_stdGaussian_sub_eq hab, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ =>
        gaussianPDFReal_nonneg 0 1 x), intervalIntegral.integral_of_le hab]
  rcases le_total 0 y with hy | hy
  · exact hset hy
  · rw [intervalIntegral.integral_symm, ← hset hy]; ring

/-- `Φ' = φ`. -/
lemma hasDerivAt_cdf_stdGaussian (x : ℝ) : HasDerivAt Φ (φ x) x := by
  have h := (continuous_gaussianPDFReal_zero_one.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hfun : Φ = fun y => Φ 0 + ∫ t in (0 : ℝ)..y, φ t := by
    ext y; rw [← cdf_stdGaussian_sub_cdf_zero]; ring
  rw [hfun]
  simpa using h.const_add (Φ 0)

/-! ### The standard normal quantile function -/

/-- The quantile function `Φ⁻¹` of `N(0, 1)` on `(0, 1)`, extended by `0` outside `(0, 1)`. -/
noncomputable def stdGaussianQuantile (u : ℝ) : ℝ :=
  if h : 0 < u ∧ u < 1 then (exists_cdf_stdGaussian_eq h.1 h.2).choose else 0

lemma cdf_stdGaussianQuantile {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Φ (stdGaussianQuantile u) = u := by
  simp only [stdGaussianQuantile, hu0, hu1, and_self, ↓reduceDIte]
  exact (exists_cdf_stdGaussian_eq hu0 hu1).choose_spec

lemma stdGaussianQuantile_cdf (x : ℝ) : stdGaussianQuantile (Φ x) = x :=
  strictMono_cdf_stdGaussian.injective
    (cdf_stdGaussianQuantile (cdf_stdGaussian_pos x) (cdf_stdGaussian_lt_one x))

lemma stdGaussianQuantile_lt_iff {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (x : ℝ) :
    stdGaussianQuantile u < x ↔ u < Φ x := by
  conv_rhs => rw [← cdf_stdGaussianQuantile hu0 hu1]
  exact strictMono_cdf_stdGaussian.lt_iff_lt.symm

lemma lt_stdGaussianQuantile_iff {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (x : ℝ) :
    x < stdGaussianQuantile u ↔ Φ x < u := by
  conv_rhs => rw [← cdf_stdGaussianQuantile hu0 hu1]
  exact strictMono_cdf_stdGaussian.lt_iff_lt.symm

lemma strictMonoOn_stdGaussianQuantile : StrictMonoOn stdGaussianQuantile (Ioo 0 1) := by
  intro u hu v hv huv
  rw [← cdf_stdGaussianQuantile hu.1 hu.2, ← cdf_stdGaussianQuantile hv.1 hv.2] at huv
  exact strictMono_cdf_stdGaussian.lt_iff_lt.1 huv

lemma continuousAt_stdGaussianQuantile {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ContinuousAt stdGaussianQuantile u := by
  refine continuousAt_of_monotoneOn_of_image_mem_nhds strictMonoOn_stdGaussianQuantile.monotoneOn
    (Ioo_mem_nhds hu0 hu1) ?_
  have : stdGaussianQuantile '' Ioo 0 1 = univ := eq_univ_of_forall fun x =>
    ⟨Φ x, ⟨cdf_stdGaussian_pos x, cdf_stdGaussian_lt_one x⟩, stdGaussianQuantile_cdf x⟩
  rw [this]
  exact univ_mem

lemma hasDerivAt_stdGaussianQuantile {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt stdGaussianQuantile (φ (stdGaussianQuantile u))⁻¹ u := by
  refine HasDerivAt.of_local_left_inverse (continuousAt_stdGaussianQuantile hu0 hu1)
    (hasDerivAt_cdf_stdGaussian _) (gaussianPDFReal_zero_one_pos _).ne' ?_
  filter_upwards [Ioo_mem_nhds hu0 hu1] with v hv using cdf_stdGaussianQuantile hv.1 hv.2

lemma tendsto_stdGaussianQuantile_nhdsGT_zero :
    Tendsto stdGaussianQuantile (𝓝[>] 0) atBot := by
  refine tendsto_atBot.2 fun M => ?_
  filter_upwards [Ioo_mem_nhdsGT (cdf_stdGaussian_pos M)] with v hv
  exact ((stdGaussianQuantile_lt_iff hv.1 (hv.2.trans (cdf_stdGaussian_lt_one M)) M).2 hv.2).le

lemma tendsto_stdGaussianQuantile_nhdsLT_one :
    Tendsto stdGaussianQuantile (𝓝[<] 1) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [Ioo_mem_nhdsLT (cdf_stdGaussian_lt_one M)] with v hv
  exact ((lt_stdGaussianQuantile_iff ((cdf_stdGaussian_pos M).trans hv.1) hv.2 M).2 hv.1).le

lemma tendsto_gaussianPDFReal_zero_one_of_sq {l : Filter ℝ}
    (hl : Tendsto (fun x : ℝ => x ^ 2) l atTop) : Tendsto φ l (𝓝 0) := by
  have hfun : φ = fun y => (√(2 * π))⁻¹ * rexp (-y ^ 2 / 2) := by
    ext y; simp [gaussianPDFReal_def]
  rw [hfun]
  have h1 : Tendsto (fun y : ℝ => -y ^ 2 / 2) l atBot := by
    have := (tendsto_neg_atTop_atBot.comp hl).atBot_div_const (r := 2) two_pos
    simpa [Function.comp_def, neg_div] using this
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (√(2 * π))⁻¹

lemma tendsto_gaussianPDFReal_zero_one_atBot : Tendsto φ atBot (𝓝 0) := by
  refine tendsto_gaussianPDFReal_zero_one_of_sq ?_
  have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using this

lemma tendsto_gaussianPDFReal_zero_one_atTop : Tendsto φ atTop (𝓝 0) :=
  tendsto_gaussianPDFReal_zero_one_of_sq (tendsto_pow_atTop two_ne_zero)

/-! ### The Gaussian isoperimetric profile -/

/-- **The Gaussian isoperimetric profile** `I = φ ∘ Φ⁻¹` on `(0, 1)`, extended by `0` outside
`(0, 1)`. It is continuous on `ℝ`, positive on `(0, 1)`, and `I' = −Φ⁻¹` on `(0, 1)`, so that
`I · I'' = −1` there. `I(γ(A))` is the Gaussian perimeter of a half-space `A`. -/
noncomputable def gaussianIsoperimetricProfile (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then φ (stdGaussianQuantile u) else 0

/-- `I`, the Gaussian isoperimetric profile. -/
local notation "𝓘" => gaussianIsoperimetricProfile

lemma gaussianIsoperimetricProfile_of_mem {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    𝓘 u = φ (stdGaussianQuantile u) := by
  simp only [gaussianIsoperimetricProfile, hu0, hu1, and_self, ↓reduceIte]

lemma gaussianIsoperimetricProfile_of_le_zero {u : ℝ} (hu : u ≤ 0) : 𝓘 u = 0 := by
  rw [gaussianIsoperimetricProfile, ite_eq_right_iff]
  exact fun h => absurd (h.1.trans_le hu) (lt_irrefl _)

lemma gaussianIsoperimetricProfile_of_one_le {u : ℝ} (hu : 1 ≤ u) : 𝓘 u = 0 := by
  rw [gaussianIsoperimetricProfile, ite_eq_right_iff]
  exact fun h => absurd (h.2.trans_le hu) (lt_irrefl _)

lemma gaussianIsoperimetricProfile_cdf (x : ℝ) : 𝓘 (Φ x) = φ x := by
  rw [gaussianIsoperimetricProfile_of_mem (cdf_stdGaussian_pos x) (cdf_stdGaussian_lt_one x),
    stdGaussianQuantile_cdf]

lemma gaussianIsoperimetricProfile_nonneg (u : ℝ) : 0 ≤ 𝓘 u := by
  unfold gaussianIsoperimetricProfile
  split_ifs
  · exact gaussianPDFReal_nonneg 0 1 _
  · exact le_rfl

lemma gaussianIsoperimetricProfile_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < 𝓘 u := by
  rw [gaussianIsoperimetricProfile_of_mem hu0 hu1]
  exact gaussianPDFReal_zero_one_pos _

/-- `I' = −Φ⁻¹` on `(0, 1)`. -/
lemma hasDerivAt_gaussianIsoperimetricProfile {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt 𝓘 (-stdGaussianQuantile u) u := by
  have h := (GaussianComparison.hasDerivAt_gaussianPDFReal_std (stdGaussianQuantile u)).comp u
    (hasDerivAt_stdGaussianQuantile hu0 hu1)
  have hval : -(stdGaussianQuantile u * φ (stdGaussianQuantile u)) *
      (φ (stdGaussianQuantile u))⁻¹ = -stdGaussianQuantile u := by
    field_simp [(gaussianPDFReal_zero_one_pos (stdGaussianQuantile u)).ne']
  rw [hval] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu0 hu1] with v hv
  exact gaussianIsoperimetricProfile_of_mem hv.1 hv.2

lemma continuous_gaussianIsoperimetricProfile : Continuous 𝓘 := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hu] with v hv
    exact (gaussianIsoperimetricProfile_of_le_zero hv.le).symm
  · rw [ContinuousAt, gaussianIsoperimetricProfile_of_le_zero le_rfl]
    refine Tendsto.mono_left (Tendsto.sup ?_ ?_) (nhdsLE_sup_nhdsGT (0 : ℝ)).ge
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (gaussianIsoperimetricProfile_of_le_zero hv).symm
    · refine (tendsto_gaussianPDFReal_zero_one_atBot.comp
        tendsto_stdGaussianQuantile_nhdsGT_zero).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with v hv
      exact (gaussianIsoperimetricProfile_of_mem hv.1 hv.2).symm
  rcases lt_trichotomy u 1 with hu1 | rfl | hu1
  · exact (hasDerivAt_gaussianIsoperimetricProfile hu hu1).continuousAt
  · rw [ContinuousAt, gaussianIsoperimetricProfile_of_one_le le_rfl]
    refine Tendsto.mono_left (Tendsto.sup ?_ ?_) (nhdsLT_sup_nhdsGE (1 : ℝ)).ge
    · refine (tendsto_gaussianPDFReal_zero_one_atTop.comp
        tendsto_stdGaussianQuantile_nhdsLT_one).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
      exact (gaussianIsoperimetricProfile_of_mem hv.1 hv.2).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (gaussianIsoperimetricProfile_of_one_le hv).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds hu1] with v hv
    exact (gaussianIsoperimetricProfile_of_one_le hv.le).symm

/-! ### Two inequalities for the normal distribution -/

lemma inv_gaussianPDFReal_zero_one (t : ℝ) : (φ t)⁻¹ = √(2 * π) * rexp (t ^ 2 / 2) := by
  have h : φ t = (√(2 * π))⁻¹ * rexp (-t ^ 2 / 2) := by simp [gaussianPDFReal_def]
  rw [h, mul_inv, inv_inv, ← Real.exp_neg]
  congr 2
  ring

/-- `1/φ` lies below its chords (it is convex). -/
lemma inv_gaussianPDFReal_le_chord {q p t : ℝ} (hqp : q < p) (hqt : q ≤ t) (htp : t ≤ p) :
    (φ t)⁻¹ ≤ ((p - t) * (φ q)⁻¹ + (t - q) * (φ p)⁻¹) / (p - q) := by
  simp only [inv_gaussianPDFReal_zero_one]
  have hpq : 0 < p - q := sub_pos.2 hqp
  set a := (p - t) / (p - q) with ha_def
  set b := (t - q) / (p - q) with hb_def
  have ha : 0 ≤ a := div_nonneg (by linarith) hpq.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hpq.le
  have hab : a + b = 1 := by
    rw [ha_def, hb_def, ← add_div, div_eq_one_iff_eq hpq.ne']
    ring
  have h1 : t ^ 2 / 2 ≤ a * (q ^ 2 / 2) + b * (p ^ 2 / 2) := by
    have : a * (q ^ 2 / 2) + b * (p ^ 2 / 2) - t ^ 2 / 2 = (p - t) * (t - q) / 2 := by
      rw [ha_def, hb_def]
      field_simp
      ring
    nlinarith [mul_nonneg (sub_nonneg.2 htp) (sub_nonneg.2 hqt)]
  have h2 := convexOn_exp.2 (mem_univ (q ^ 2 / 2)) (mem_univ (p ^ 2 / 2)) ha hb hab
  simp only [smul_eq_mul] at h2
  calc √(2 * π) * rexp (t ^ 2 / 2)
      ≤ √(2 * π) * (a * rexp (q ^ 2 / 2) + b * rexp (p ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left ((exp_le_exp.2 h1).trans h2) (sqrt_nonneg _)
    _ = ((p - t) * (√(2 * π) * rexp (q ^ 2 / 2)) + (t - q) * (√(2 * π) * rexp (p ^ 2 / 2))) /
        (p - q) := by
      rw [ha_def, hb_def]
      field_simp

/-- **The mean of `φ` over `[q, p]` is at least the harmonic mean of `φ(q)` and `φ(p)`**:
`(p − q) φ(p) φ(q) ≤ ½ (Φ(p) − Φ(q)) (φ(p) + φ(q))` for `q ≤ p`. This holds because `1/φ` is
convex. -/
lemma gaussianPDFReal_harmonicMean_le_avg {q p : ℝ} (hqp : q ≤ p) :
    (p - q) * (φ p * φ q) ≤ (Φ p - Φ q) / 2 * (φ p + φ q) := by
  rcases hqp.eq_or_lt with rfl | hqp
  · simp
  have hP : 0 < φ p := gaussianPDFReal_zero_one_pos p
  have hQ : 0 < φ q := gaussianPDFReal_zero_one_pos q
  have hpq : 0 < p - q := sub_pos.2 hqp
  set P := φ p with hP_def
  set Q := φ q with hQ_def
  set c := 2 * P * Q / (P + Q) with hc_def
  have hc0 : 0 < c := by positivity
  set D : ℝ → ℝ := fun t => Φ t - 2 * c * t +
    c ^ 2 * ((t - q) ^ 2 * P⁻¹ - (p - t) ^ 2 * Q⁻¹) / (2 * (p - q)) with hD_def
  have hD : ∀ t, HasDerivAt D
      (φ t - 2 * c + c ^ 2 * ((t - q) * P⁻¹ + (p - t) * Q⁻¹) / (p - q)) t := by
    intro t
    have h2 : HasDerivAt (fun t => (t - q) ^ 2 * P⁻¹ - (p - t) ^ 2 * Q⁻¹)
        (2 * (t - q) * P⁻¹ + 2 * (p - t) * Q⁻¹) t := by
      have := ((((hasDerivAt_id t).sub_const q).pow 2).mul_const P⁻¹).sub
        ((((hasDerivAt_const t p).sub (hasDerivAt_id t)).pow 2).mul_const Q⁻¹)
      convert this using 1
      · funext x; simp only [Pi.sub_apply, Pi.pow_apply, id]
      · simp only [id, Pi.sub_apply]; norm_num
    have := ((hasDerivAt_cdf_stdGaussian t).sub ((hasDerivAt_id t).const_mul (2 * c))).add
      ((h2.const_mul (c ^ 2)).div_const (2 * (p - q)))
    convert this using 1
    · funext x; simp only [hD_def, Pi.add_apply, Pi.sub_apply, id]
    · field_simp
  have hD' : ∀ t ∈ Ioo q p,
      0 ≤ φ t - 2 * c + c ^ 2 * ((t - q) * P⁻¹ + (p - t) * Q⁻¹) / (p - q) := by
    intro t ht
    have hl := inv_gaussianPDFReal_le_chord hqp ht.1.le ht.2.le
    have hφt : 0 < φ t := gaussianPDFReal_zero_one_pos t
    have hsq : 0 ≤ (φ t - c) ^ 2 / φ t := div_nonneg (sq_nonneg _) hφt.le
    have heq : (φ t - c) ^ 2 / φ t = φ t - 2 * c + c ^ 2 * (φ t)⁻¹ := by
      field_simp
      ring
    have hl' : (φ t)⁻¹ ≤ ((t - q) * P⁻¹ + (p - t) * Q⁻¹) / (p - q) := by
      rw [add_comm]; exact hl
    have := mul_le_mul_of_nonneg_left hl' (sq_nonneg c)
    rw [mul_div_assoc]
    linarith
  have hmono : MonotoneOn D (Icc q p) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc q p)
      (fun t _ => (hD t).continuousAt.continuousWithinAt) (fun t _ => (hD t).hasDerivWithinAt) ?_
    rw [interior_Icc]
    exact hD'
  have hDpq := hmono ⟨le_rfl, hqp.le⟩ ⟨hqp.le, le_rfl⟩ hqp.le
  have key : D p - D q = Φ p - Φ q - c * (p - q) := by
    simp only [hD_def, hc_def]
    field_simp
    ring
  have h3 : c * (p - q) ≤ Φ p - Φ q := by linarith
  have h4 : c * (p - q) * ((P + Q) / 2) = (p - q) * (P * Q) := by
    rw [hc_def]
    field_simp
  calc (p - q) * (P * Q) = c * (p - q) * ((P + Q) / 2) := h4.symm
    _ ≤ (Φ p - Φ q) * ((P + Q) / 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (Φ p - Φ q) / 2 * (P + Q) := by ring

/-- `t ↦ Φ(t) − t φ(t)` is nondecreasing (its derivative is `t² φ(t)`). -/
lemma monotone_cdf_sub_mul_gaussianPDFReal : Monotone fun t => Φ t - t * φ t := by
  refine monotone_of_hasDerivAt_nonneg (f' := fun t => t ^ 2 * φ t) (fun t => ?_)
    fun t => mul_nonneg (sq_nonneg t) (gaussianPDFReal_nonneg 0 1 t)
  have := (hasDerivAt_cdf_stdGaussian t).sub ((hasDerivAt_id t).mul
    (GaussianComparison.hasDerivAt_gaussianPDFReal_std t))
  convert this using 1
  · funext x; simp only [Pi.sub_apply, Pi.mul_apply, id]
  · simp only [id]; ring

lemma div_sqrt_le_div_sqrt {a b P Q h : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hba : b ≤ a)
    (hbaPQ : b * Q ≤ a * P) : b / √(P ^ 2 + h ^ 2) ≤ a / √(Q ^ 2 + h ^ 2) := by
  have hX : 0 < √(P ^ 2 + h ^ 2) := sqrt_pos.2 (by positivity)
  have hY : 0 < √(Q ^ 2 + h ^ 2) := sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ hX hY]
  have hh : 0 ≤ h ^ 2 := sq_nonneg h
  rcases le_or_gt b 0 with hb | hb
  · rcases le_or_gt 0 a with ha | ha
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hb hY.le, mul_nonneg ha hX.le]
    · have e1 : 0 ≤ -(a * P) := by nlinarith
      have e2 : -(a * P) ≤ -(b * Q) := by linarith
      have e3 : (a * P) ^ 2 ≤ (b * Q) ^ 2 := by nlinarith [mul_le_mul e2 e2 e1 (e1.trans e2)]
      have e4 : a ^ 2 ≤ b ^ 2 := by nlinarith
      have h3 : (-a) ^ 2 * (P ^ 2 + h ^ 2) ≤ (-b) ^ 2 * (Q ^ 2 + h ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_right e4 hh]
      have h1 : (-a) * √(P ^ 2 + h ^ 2) = √((-a) ^ 2 * (P ^ 2 + h ^ 2)) := by
        rw [sqrt_mul' _ (by positivity), sqrt_sq (by linarith)]
      have h2 : (-b) * √(Q ^ 2 + h ^ 2) = √((-b) ^ 2 * (Q ^ 2 + h ^ 2)) := by
        rw [sqrt_mul' _ (by positivity), sqrt_sq (by linarith)]
      nlinarith [sqrt_le_sqrt h3]
  · have ha : 0 < a := hb.trans_le hba
    have e3 : (b * Q) ^ 2 ≤ (a * P) ^ 2 := by
      nlinarith [mul_le_mul hbaPQ hbaPQ (by positivity) (by nlinarith)]
    have e4 : b ^ 2 ≤ a ^ 2 := by nlinarith
    have h3 : b ^ 2 * (Q ^ 2 + h ^ 2) ≤ a ^ 2 * (P ^ 2 + h ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right e4 hh]
    have h1 : b * √(Q ^ 2 + h ^ 2) = √(b ^ 2 * (Q ^ 2 + h ^ 2)) := by
      rw [sqrt_mul' _ (by positivity), sqrt_sq hb.le]
    have h2 : a * √(P ^ 2 + h ^ 2) = √(a ^ 2 * (P ^ 2 + h ^ 2)) := by
      rw [sqrt_mul' _ (by positivity), sqrt_sq ha.le]
    rw [h1, h2]
    exact sqrt_le_sqrt h3

/-- The derivative of the two-point functional is nonnegative: for `q ≤ p` and
`h = (Φ(p) − Φ(q))/2`,
`(h − p φ(p))/√(φ(p)² + h²) + (h + q φ(q))/√(φ(q)² + h²) ≥ 0`. -/
lemma two_point_deriv_nonneg {q p : ℝ} (hqp : q ≤ p) :
    0 ≤ ((Φ p - Φ q) / 2 - p * φ p) / √(φ p ^ 2 + ((Φ p - Φ q) / 2) ^ 2) +
      ((Φ p - Φ q) / 2 + q * φ q) / √(φ q ^ 2 + ((Φ p - Φ q) / 2) ^ 2) := by
  set h := (Φ p - Φ q) / 2 with h_def
  have hk := monotone_cdf_sub_mul_gaussianPDFReal hqp
  have hHM := gaussianPDFReal_harmonicMean_le_avg hqp
  have hmain := div_sqrt_le_div_sqrt (a := h + q * φ q) (b := p * φ p - h) (h := h)
    (gaussianPDFReal_zero_one_pos p) (gaussianPDFReal_zero_one_pos q) (by linarith)
    (by rw [← h_def] at hHM; nlinarith)
  have : (h - p * φ p) / √(φ p ^ 2 + h ^ 2) = -((p * φ p - h) / √(φ p ^ 2 + h ^ 2)) := by ring
  linarith

/-! ### The two-point inequality -/

/-- **Bobkov's two-point inequality**, centered form: for `0 ≤ h ≤ x` and `x + h ≤ 1`,
`2 I(x) ≤ √(I(x + h)² + h²) + √(I(x − h)² + h²)`. The right side is nondecreasing in `h`. -/
theorem two_mul_gaussianIsoperimetricProfile_le {x h : ℝ} (hh : 0 ≤ h) (hhx : h ≤ x)
    (hxh : x + h ≤ 1) :
    2 * 𝓘 x ≤ √(𝓘 (x + h) ^ 2 + h ^ 2) + √(𝓘 (x - h) ^ 2 + h ^ 2) := by
  set Q := stdGaussianQuantile
  set G : ℝ → ℝ := fun s => √(𝓘 (x + s) ^ 2 + s ^ 2) + √(𝓘 (x - s) ^ 2 + s ^ 2) with hG
  have hcont : Continuous G := by
    have := continuous_gaussianIsoperimetricProfile
    fun_prop
  set G' : ℝ → ℝ := fun s => (s - Q (x + s) * 𝓘 (x + s)) / √(𝓘 (x + s) ^ 2 + s ^ 2) +
    (s + Q (x - s) * 𝓘 (x - s)) / √(𝓘 (x - s) ^ 2 + s ^ 2) with hG'
  have hderiv : ∀ s ∈ Ioo 0 h, HasDerivAt G (G' s) s := by
    intro s hs
    have hp0 : 0 < x + s := by linarith [hs.1]
    have hp1 : x + s < 1 := by linarith [hs.2]
    have hq0 : 0 < x - s := by linarith [hs.2]
    have hq1 : x - s < 1 := by linarith [hs.1]
    have hpos : ∀ u : ℝ, u ^ 2 + s ^ 2 ≠ 0 := fun u => by
      have := hs.1; positivity
    have hA := ((((hasDerivAt_gaussianIsoperimetricProfile hp0 hp1).comp_const_add x s).pow 2).add
      ((hasDerivAt_id s).pow 2)).sqrt (hpos _)
    have hB := ((((hasDerivAt_gaussianIsoperimetricProfile hq0 hq1).comp_const_sub x s).pow 2).add
      ((hasDerivAt_id s).pow 2)).sqrt (hpos _)
    have hs0 : 0 < √(𝓘 (x + s) ^ 2 + s ^ 2) := sqrt_pos.2 (by have := hs.1; positivity)
    have hs0' : 0 < √(𝓘 (x - s) ^ 2 + s ^ 2) := sqrt_pos.2 (by have := hs.1; positivity)
    convert hA.add hB using 1
    · funext y; simp only [hG, Pi.add_apply, Pi.pow_apply, id]
    · simp only [hG', Pi.add_apply, Pi.pow_apply, id, Nat.cast_ofNat]
      field_simp
      ring
  have hmono : MonotoneOn G (Icc 0 h) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := G') (convex_Icc 0 h) hcont.continuousOn
      (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Icc] at hs
      exact (hderiv s hs).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hp0 : 0 < x + s := by linarith [hs.1]
      have hp1 : x + s < 1 := by linarith [hs.2]
      have hq0 : 0 < x - s := by linarith [hs.2]
      have hq1 : x - s < 1 := by linarith [hs.1]
      have hqp : Q (x - s) ≤ Q (x + s) :=
        strictMonoOn_stdGaussianQuantile.monotoneOn ⟨hq0, hq1⟩ ⟨hp0, hp1⟩ (by linarith [hs.1])
      have key := two_point_deriv_nonneg hqp
      rw [cdf_stdGaussianQuantile hp0 hp1, cdf_stdGaussianQuantile hq0 hq1,
        show (x + s - (x - s)) / 2 = s by ring] at key
      rw [hG']
      dsimp only
      rw [gaussianIsoperimetricProfile_of_mem hp0 hp1, gaussianIsoperimetricProfile_of_mem hq0 hq1]
      convert key using 2
  have h0 := hmono ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh
  simp only [hG, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sqrt_sq (gaussianIsoperimetricProfile_nonneg x)] at h0
  linarith

/-- **Bobkov's two-point inequality** (S. G. Bobkov, *An isoperimetric inequality on the discrete
cube, and an elementary proof of the isoperimetric inequality in Gauss space*, Ann. Probab. 25
(1997), 206–214): for `a, b ∈ [0, 1]`,
`I((a + b)/2) ≤ ½ √(I(a)² + ((a − b)/2)²) + ½ √(I(b)² + ((a − b)/2)²)`,
where `I = φ ∘ Φ⁻¹` is the Gaussian isoperimetric profile. It is Bobkov's inequality on the
two-point space `{0, 1}` with the uniform measure. -/
theorem gaussianIsoperimetricProfile_midpoint_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    𝓘 ((a + b) / 2) ≤
      (√(𝓘 a ^ 2 + ((a - b) / 2) ^ 2) + √(𝓘 b ^ 2 + ((a - b) / 2) ^ 2)) / 2 := by
  wlog hba : b ≤ a generalizing a b
  · have := this hb0 hb1 ha0 ha1 (not_le.1 hba).le
    rw [add_comm b a, show (b - a) / 2 = -((a - b) / 2) by ring, neg_sq] at this
    linarith
  have := two_mul_gaussianIsoperimetricProfile_le (x := (a + b) / 2) (h := (a - b) / 2)
    (by linarith) (by linarith) (by linarith)
  rw [show (a + b) / 2 + (a - b) / 2 = a by ring, show (a + b) / 2 - (a - b) / 2 = b by ring]
    at this
  linarith

/-! ### Tensorization: the discrete cube -/

/-- The triangle inequality in the Euclidean plane:
`√((a + A)² + (b + B)²) ≤ √(a² + b²) + √(A² + B²)`. -/
lemma sqrt_add_sq_add_sq_le (a b A B : ℝ) :
    √((a + A) ^ 2 + (b + B) ^ 2) ≤ √(a ^ 2 + b ^ 2) + √(A ^ 2 + B ^ 2) := by
  rw [sqrt_le_left (by positivity)]
  have hcs : a * A + b * B ≤ √(a ^ 2 + b ^ 2) * √(A ^ 2 + B ^ 2) := by
    rw [← sqrt_mul (by positivity)]
    refine le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (a * B - b * A)]
  have h1 := sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)
  have h2 := sq_sqrt (show 0 ≤ A ^ 2 + B ^ 2 by positivity)
  nlinarith

/-- Minkowski's inequality for sums of planar vectors:
`√((∑ aᵢ)² + (∑ bᵢ)²) ≤ ∑ √(aᵢ² + bᵢ²)`. -/
lemma sqrt_sum_sq_add_sum_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    √((∑ i ∈ s, a i) ^ 2 + (∑ i ∈ s, b i) ^ 2) ≤ ∑ i ∈ s, √(a i ^ 2 + b i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    exact (sqrt_add_sq_add_sq_le _ _ _ _).trans (add_le_add_right ih _)

/-- Splitting a sum over `{0, 1}^{n+1}` along the first coordinate. -/
lemma sum_fin_succ_bool {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, F x = ∑ y, F (Fin.cons true y) + ∑ y, F (Fin.cons false y) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

lemma update_cons_zero_not {n : ℕ} (b : Bool) (y : Fin n → Bool) :
    Function.update (Fin.cons b y : Fin (n + 1) → Bool) 0 (!(Fin.cons b y : Fin (n + 1) → Bool) 0)
      = Fin.cons (!b) y := by
  rw [Fin.cons_zero, Fin.update_cons_zero]

lemma update_cons_succ_not {n : ℕ} (b : Bool) (y : Fin n → Bool) (i : Fin n) :
    Function.update (Fin.cons b y : Fin (n + 1) → Bool) i.succ
        (!(Fin.cons b y : Fin (n + 1) → Bool) i.succ)
      = Fin.cons b (Function.update y i (!y i)) := by
  rw [Fin.cons_succ, Fin.cons_update]

/-- The squared length of the discrete gradient on `{0, 1}^n`,
`|∇f|²(x) = ∑ᵢ ((f(x) − f(x ⊕ eᵢ))/2)²`, where `x ⊕ eᵢ` flips the `i`-th coordinate. -/
noncomputable def cubeGradSq {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i, ((f x - f (Function.update x i (!x i))) / 2) ^ 2

lemma cubeGradSq_nonneg {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    0 ≤ cubeGradSq f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma cubeGradSq_cons {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) (b : Bool) (y : Fin n → Bool) :
    cubeGradSq f (Fin.cons b y) = ((f (Fin.cons b y) - f (Fin.cons (!b) y)) / 2) ^ 2 +
      cubeGradSq (fun z => f (Fin.cons b z)) y := by
  rw [cubeGradSq, Fin.sum_univ_succ, update_cons_zero_not]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [update_cons_succ_not]

/-- **Bobkov's inequality on the discrete cube** (S. G. Bobkov, *An isoperimetric inequality on the
discrete cube, and an elementary proof of the isoperimetric inequality in Gauss space*, Ann.
Probab. 25 (1997), 206–214): for every `f : {0, 1}ⁿ → [0, 1]`, with `E` the average under the
uniform measure, `I(E f) ≤ E √(I(f)² + |∇f|²)`, where `I = φ ∘ Φ⁻¹` and
`|∇f|²(x) = ∑ᵢ ((f(x) − f(x ⊕ eᵢ))/2)²` (`cubeGradSq`). For `f = 1_A` it is the isoperimetric
inequality `I(|A|/2ⁿ) ≤ 2⁻ⁿ ∑ₓ ½ √(h_A(x))`, where `h_A(x)` counts the neighbours of `x` on the
other side of `A`. The proof tensorizes the two-point inequality
(`gaussianIsoperimetricProfile_midpoint_le`) with Minkowski's inequality. -/
theorem gaussianIsoperimetricProfile_mean_le_cube :
    ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      𝓘 ((2 ^ n : ℝ)⁻¹ * ∑ x, f x) ≤
        (2 ^ n : ℝ)⁻¹ * ∑ x, √(𝓘 (f x) ^ 2 + cubeGradSq f x)
  | 0, f, _, _ => by
    simp [cubeGradSq, sqrt_sq (gaussianIsoperimetricProfile_nonneg _)]
  | n + 1, f, hf0, hf1 => by
    set c : ℝ := (2 ^ n : ℝ)⁻¹ with hc
    have hc0 : 0 ≤ c := by positivity
    set f₁ : (Fin n → Bool) → ℝ := fun y => f (Fin.cons true y) with hf₁
    set f₀ : (Fin n → Bool) → ℝ := fun y => f (Fin.cons false y) with hf₀
    set g₁ := c * ∑ y, f₁ y with hg₁
    set g₀ := c * ∑ y, f₀ y with hg₀
    set A₁ : (Fin n → Bool) → ℝ := fun y => √(𝓘 (f₁ y) ^ 2 + cubeGradSq f₁ y) with hA₁
    set A₀ : (Fin n → Bool) → ℝ := fun y => √(𝓘 (f₀ y) ^ 2 + cubeGradSq f₀ y) with hA₀
    set B : (Fin n → Bool) → ℝ := fun y => (f₁ y - f₀ y) / 2 with hB
    have IH₁ : 𝓘 g₁ ≤ c * ∑ y, A₁ y :=
      gaussianIsoperimetricProfile_mean_le_cube n f₁ (fun _ => hf0 _) (fun _ => hf1 _)
    have IH₀ : 𝓘 g₀ ≤ c * ∑ y, A₀ y :=
      gaussianIsoperimetricProfile_mean_le_cube n f₀ (fun _ => hf0 _) (fun _ => hf1 _)
    have hcard : c * ∑ _y : Fin n → Bool, (1 : ℝ) = 1 := by
      simp [hc]
    have hg_mem : ∀ g : (Fin n → Bool) → ℝ, (∀ y, 0 ≤ g y) → (∀ y, g y ≤ 1) →
        0 ≤ c * ∑ y, g y ∧ c * ∑ y, g y ≤ 1 := fun g h0 h1 =>
      ⟨mul_nonneg hc0 (Finset.sum_nonneg fun y _ => h0 y),
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h1 y) hc0).trans hcard.le⟩
    obtain ⟨hg₁0, hg₁1⟩ := hg_mem f₁ (fun _ => hf0 _) (fun _ => hf1 _)
    obtain ⟨hg₀0, hg₀1⟩ := hg_mem f₀ (fun _ => hf0 _) (fun _ => hf1 _)
    have hmean : (2 ^ (n + 1) : ℝ)⁻¹ * ∑ x, f x = (g₁ + g₀) / 2 := by
      rw [sum_fin_succ_bool, hg₁, hg₀, hc, pow_succ]
      ring
    have htwo := gaussianIsoperimetricProfile_midpoint_le hg₁0 hg₁1 hg₀0 hg₀1
    have hdiff : (g₁ - g₀) / 2 = c * ∑ y, B y := by
      rw [hg₁, hg₀, hB]
      simp only [← Finset.sum_div, Finset.sum_sub_distrib]
      ring
    have hstep : ∀ (g : ℝ) (A : (Fin n → Bool) → ℝ), 𝓘 g ≤ c * ∑ y, A y →
        √(𝓘 g ^ 2 + ((g₁ - g₀) / 2) ^ 2) ≤ c * ∑ y, √(A y ^ 2 + B y ^ 2) := by
      intro g A hA
      have hI := gaussianIsoperimetricProfile_nonneg g
      calc √(𝓘 g ^ 2 + ((g₁ - g₀) / 2) ^ 2)
          ≤ √((c * ∑ y, A y) ^ 2 + (c * ∑ y, B y) ^ 2) := by
            rw [hdiff]
            gcongr
        _ = c * √((∑ y, A y) ^ 2 + (∑ y, B y) ^ 2) := by
            rw [mul_pow, mul_pow, ← mul_add, sqrt_mul (sq_nonneg c), sqrt_sq hc0]
        _ ≤ c * ∑ y, √(A y ^ 2 + B y ^ 2) :=
            mul_le_mul_of_nonneg_left (sqrt_sum_sq_add_sum_sq_le _ _ _) hc0
    have hrhs : (2 ^ (n + 1) : ℝ)⁻¹ * ∑ x, √(𝓘 (f x) ^ 2 + cubeGradSq f x) =
        (c * ∑ y, √(A₁ y ^ 2 + B y ^ 2) + c * ∑ y, √(A₀ y ^ 2 + B y ^ 2)) / 2 := by
      have e : ∀ (b : Bool) (A : (Fin n → Bool) → ℝ),
          A = (fun y => √(𝓘 (f (Fin.cons b y)) ^ 2 +
            cubeGradSq (fun z => f (Fin.cons b z)) y)) →
          ∀ y, √(𝓘 (f (Fin.cons b y)) ^ 2 + cubeGradSq f (Fin.cons b y)) =
            √(A y ^ 2 + B y ^ 2) := by
        intro b A hA y
        rw [hA, sq_sqrt (add_nonneg (sq_nonneg _) (cubeGradSq_nonneg _ _)), cubeGradSq_cons]
        congr 1
        cases b
        · simp only [hB, hf₁, hf₀, Bool.not_false]
          ring
        · simp only [hB, hf₁, hf₀, Bool.not_true]
          ring
      rw [sum_fin_succ_bool, Finset.sum_congr rfl fun y _ => e true A₁ hA₁ y,
        Finset.sum_congr rfl fun y _ => e false A₀ hA₀ y, hc, pow_succ]
      ring
    rw [hmean, hrhs]
    calc 𝓘 ((g₁ + g₀) / 2)
        ≤ (√(𝓘 g₁ ^ 2 + ((g₁ - g₀) / 2) ^ 2) + √(𝓘 g₀ ^ 2 + ((g₁ - g₀) / 2) ^ 2)) / 2 := htwo
      _ ≤ (c * ∑ y, √(A₁ y ^ 2 + B y ^ 2) + c * ∑ y, √(A₀ y ^ 2 + B y ^ 2)) / 2 := by
        gcongr
        · exact hstep g₁ A₁ IH₁
        · exact hstep g₀ A₀ IH₀

/-! ### The uniform measure on the cube and the central limit theorem -/

private lemma boolSign_not_eq_neg (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> simp

lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> simp

/-- The integral under the uniform measure on the cube is the average over the cube. -/
lemma integral_rademacherMeasure {n : ℕ} (F : (Fin n → Bool) → ℝ) :
    ∫ x, F x ∂rademacherMeasure n = (2 ^ n : ℝ)⁻¹ * ∑ x, F x := by
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [rademacherMeasure, Measure.real, ENNReal.toReal_inv]

/-- The normalized Rademacher sum `n^{-1/2} ∑ᵢ εᵢ(x)` on the cube, `εᵢ(x) = ±1`. -/
noncomputable def rademacherSum (n : ℕ) (x : Fin n → Bool) : ℝ :=
  ∑ i, (√(n : ℝ))⁻¹ * boolSign (x i)

lemma rademacherSum_update_not {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    rademacherSum n (Function.update x i (!x i)) =
      rademacherSum n x - 2 * ((√(n : ℝ))⁻¹ * boolSign (x i)) := by
  rw [rademacherSum, rademacherSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, boolSign_not_eq_neg]
  rw [Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  ring

/-- **The central limit theorem for Rademacher sums**: under the uniform measure on the cube,
`n^{-1/2} ∑ᵢ εᵢ ⇝ N(0, 1)`. -/
theorem tendstoInDistribution_rademacherSum :
    TendstoInDistribution rademacherSum atTop id rademacherMeasure (gaussianReal 0 1) := by
  have h := tendstoInDistribution_sum_gaussianReal_of_lindeberg (κ := fun n => Fin n)
    (P := rademacherMeasure) (Y := fun n i x => (√(n : ℝ))⁻¹ * boolSign (x i)) (v := 1)
    (fun n => (iIndepFun_boolSign n).comp (fun _ y => (√(n : ℝ))⁻¹ * y)
      fun _ => measurable_const.mul measurable_id)
    (fun n i => MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable
      (√(n : ℝ))⁻¹ (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_boolSign, mul_one,
          abs_of_nonneg (by positivity)]))
    (fun n i => by rw [integral_const_mul, integral_boolSign, mul_zero])
    ?_ ?_
  · rw [Real.toNNReal_one] at h
    exact h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp_rw [mul_pow, boolSign_sq, mul_one, integral_const, inv_pow, sq_sqrt hn'.le]
    simp [hn'.ne']
  · intro ε hε
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (ε ^ 2)⁻¹
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (integral_zero _ _)
    refine indicator_of_notMem (fun hx => ?_) _
    simp only [mem_ofPred_eq, abs_mul, abs_boolSign, mul_one] at hx
    rw [abs_of_nonneg (by positivity)] at hx
    have hs : 0 < √(n : ℝ) := sqrt_pos.2 hn'
    have h2 : (ε ^ 2)⁻¹ < n := hN.trans_le (by exact_mod_cast hn)
    have h3 : 1 < ε ^ 2 * n := by
      have := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < ε ^ 2)
      rwa [mul_inv_cancel₀ (by positivity)] at this
    have h4 : ε * √(n : ℝ) < 1 := by
      have := mul_lt_mul_of_pos_right hx hs
      rwa [inv_mul_cancel₀ hs.ne'] at this
    have h5 : (ε * √(n : ℝ)) ^ 2 < 1 := by nlinarith [mul_pos hε hs]
    rw [mul_pow, sq_sqrt hn'.le] at h5
    linarith

/-! ### Bobkov's functional inequality on the Gaussian line -/

lemma gaussianPDFReal_zero_one_le_one (x : ℝ) : φ x ≤ 1 := by
  have h := gaussianPDF_zero_one_le_one x
  rwa [gaussianPDF, ENNReal.ofReal_le_one] at h

lemma gaussianIsoperimetricProfile_le_one (u : ℝ) : 𝓘 u ≤ 1 := by
  unfold gaussianIsoperimetricProfile
  split_ifs
  · exact gaussianPDFReal_zero_one_le_one _
  · exact zero_le_one

/-- The first-order Taylor bound: if `|g' y − g' a| ≤ ε` between `a` and `b`, then
`|g(b) − g(a) − g'(a)(b − a)| ≤ ε |b − a|`. -/
lemma abs_sub_sub_mul_le_of_hasDerivAt {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    {a b ε : ℝ} (hε : ∀ y ∈ uIcc a b, |g' y - g' a| ≤ ε) :
    |g b - g a - g' a * (b - a)| ≤ ε * |b - a| := by
  have hd : ∀ y, HasDerivAt (fun y => g y - g' a * y) (g' y - g' a) y := fun y => by
    have := (hg y).sub ((hasDerivAt_id y).const_mul (g' a))
    simp only [id, mul_one] at this
    exact this
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hd y).hasDerivWithinAt) (fun y hy => by rw [Real.norm_eq_abs]; exact hε y hy)
    (convex_uIcc a b) left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs] at h
  calc |g b - g a - g' a * (b - a)| = |g b - g' a * b - (g a - g' a * a)| := by ring_nf
    _ ≤ ε * |b - a| := h

/-- A function with values in `[0, 1]` and a uniformly continuous derivative has a bounded
derivative. -/
lemma exists_abs_deriv_le_of_uniformContinuous {g g' : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∀ x, g x ≤ 1) (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : UniformContinuous g') :
    ∃ C, ∀ x, |g' x| ≤ C := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1 hg' 1 one_pos
  refine ⟨2 / δ + 1, fun x => ?_⟩
  have h := abs_sub_sub_mul_le_of_hasDerivAt hg (a := x) (b := x + δ / 2) (ε := 1)
    fun y hy => by
      rw [uIcc_of_le (by linarith)] at hy
      have : dist y x < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
      have := hδ' this
      rw [Real.dist_eq] at this
      exact this.le
  rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)] at h
  have hgd : |g (x + δ / 2) - g x| ≤ 1 := abs_sub_le_iff.2
    ⟨by linarith [hg0 x, hg1 (x + δ / 2)], by linarith [hg1 x, hg0 (x + δ / 2)]⟩
  have h2 : |g' x * (δ / 2)| ≤ 1 + δ / 2 := by
    have := abs_sub_abs_le_abs_sub (g' x * (δ / 2)) (-(g (x + δ / 2) - g x - g' x * (δ / 2)))
    rw [abs_neg] at this
    have e : g' x * (δ / 2) - -(g (x + δ / 2) - g x - g' x * (δ / 2)) = g (x + δ / 2) - g x := by
      ring
    rw [e] at this
    linarith
  rw [abs_mul, abs_of_pos (half_pos hδ)] at h2
  have h3 := (le_div_iff₀ (half_pos hδ)).2 h2
  calc |g' x| ≤ (1 + δ / 2) / (δ / 2) := h3
    _ = 2 / δ + 1 := by field_simp

/-- The pointwise comparison of the discrete gradient of `x ↦ g(n^{-1/2} ∑ᵢ εᵢ(x))` with
`g'`: if `g'` oscillates by less than `ε` over distances `< δ` and `2 n^{-1/2} < δ`, then
`√(I(g(w))² + |∇(g ∘ W)|²(x)) ≤ √(I(g(w))² + g'(w)²) + ε` with `w = W(x)`. -/
lemma sqrt_cubeGradSq_comp_rademacherSum_le {n : ℕ} (hn : 1 ≤ n) {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) {ε δ : ℝ} (hε : 0 < ε)
    (hδ' : ∀ ⦃a b : ℝ⦄, dist a b < δ → dist (g' a) (g' b) < ε)
    (hnδ : 2 * (√(n : ℝ))⁻¹ < δ) (x : Fin n → Bool) :
    √(𝓘 (g (rademacherSum n x)) ^ 2 + cubeGradSq (fun y => g (rademacherSum n y)) x) ≤
      √(𝓘 (g (rademacherSum n x)) ^ 2 + g' (rademacherSum n x) ^ 2) + ε := by
  set w := rademacherSum n x with hw
  set c := (√(n : ℝ))⁻¹ with hc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : 0 < c := inv_pos.2 (sqrt_pos.2 hn')
  have hterm : ∀ i, ((g w - g (rademacherSum n (Function.update x i (!x i)))) / 2) ^ 2 ≤
      c ^ 2 * (|g' w| + ε) ^ 2 := by
    intro i
    rw [rademacherSum_update_not, ← hw, ← hc]
    set b := w - 2 * (c * boolSign (x i)) with hb
    have hbw : |b - w| = 2 * c := by
      rw [hb, show w - 2 * (c * boolSign (x i)) - w = -(2 * c * boolSign (x i)) by ring, abs_neg,
        abs_mul, abs_boolSign, mul_one, abs_of_pos (by positivity)]
    have htay := abs_sub_sub_mul_le_of_hasDerivAt hg (a := w) (b := b) (ε := ε) fun y hy => by
      have hyw : dist y w < δ := by
        rw [Real.dist_eq]
        refine lt_of_le_of_lt ?_ (hbw ▸ hnδ)
        rcases le_total w b with h | h
        · rw [uIcc_of_le h] at hy
          rw [abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg (by linarith)]
          linarith [hy.2]
        · rw [uIcc_of_ge h] at hy
          rw [abs_of_nonpos (by linarith [hy.2]), abs_of_nonpos (by linarith)]
          linarith [hy.1]
      have := hδ' hyw
      rw [Real.dist_eq] at this
      exact this.le
    rw [hbw] at htay
    have hbound : |(g w - g b) / 2| ≤ c * (|g' w| + ε) := by
      have e : (g w - g b) / 2 =
          c * boolSign (x i) * g' w - (g b - g w - g' w * (b - w)) / 2 := by
        rw [hb]; ring
      rw [e]
      calc |c * boolSign (x i) * g' w - (g b - g w - g' w * (b - w)) / 2|
          ≤ |c * boolSign (x i) * g' w| + |(g b - g w - g' w * (b - w)) / 2| := abs_sub _ _
        _ ≤ c * |g' w| + ε * (2 * c) / 2 := by
          gcongr
          · rw [abs_mul, abs_mul, abs_boolSign, mul_one, abs_of_pos hc0]
          · rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right htay zero_le_two
        _ = c * (|g' w| + ε) := by ring
    calc ((g w - g b) / 2) ^ 2 = |(g w - g b) / 2| ^ 2 := (sq_abs _).symm
      _ ≤ (c * (|g' w| + ε)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbound 2
      _ = c ^ 2 * (|g' w| + ε) ^ 2 := by ring
  have hsum : cubeGradSq (fun y => g (rademacherSum n y)) x ≤ (|g' w| + ε) ^ 2 := by
    calc cubeGradSq (fun y => g (rademacherSum n y)) x
        ≤ ∑ _i : Fin n, c ^ 2 * (|g' w| + ε) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = (|g' w| + ε) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc, inv_pow,
          sq_sqrt hn'.le]
        field_simp
  calc √(𝓘 (g w) ^ 2 + cubeGradSq (fun y => g (rademacherSum n y)) x)
      ≤ √((𝓘 (g w) + 0) ^ 2 + (|g' w| + ε) ^ 2) := by
        rw [add_zero]; gcongr
    _ ≤ √(𝓘 (g w) ^ 2 + |g' w| ^ 2) + √(0 ^ 2 + ε ^ 2) := sqrt_add_sq_add_sq_le _ _ _ _
    _ = √(𝓘 (g w) ^ 2 + g' w ^ 2) + ε := by
        rw [sq_abs, zero_pow two_ne_zero, zero_add, sqrt_sq hε.le]

/-- **Bobkov's functional form of the Gaussian isoperimetric inequality on the line**
(S. G. Bobkov, *An isoperimetric inequality on the discrete cube, and an elementary proof of the
isoperimetric inequality in Gauss space*, Ann. Probab. 25 (1997), 206–214, in dimension one):
for `g : ℝ → [0, 1]` differentiable with a uniformly continuous derivative `g'`
and `Z ~ N(0, 1)`,
`I(E g(Z)) ≤ E √(I(g(Z))² + g'(Z)²)`, where `I = φ ∘ Φ⁻¹` is the Gaussian isoperimetric
profile. Writing `g = Φ ∘ u`, the right side is the Gaussian length of the graph of `u`, i.e. the
Gaussian perimeter of the subgraph `{(x, s) : s < u(x)}` of the plane, and the left side is
`I` of its Gaussian measure: this is the infinitesimal (perimeter) form of the Gaussian
isoperimetric inequality for such subgraphs (`GaussianSubgraphIsoperimetricInequality ℝ`).

The proof is Bobkov's: the inequality on the discrete cube
(`gaussianIsoperimetricProfile_mean_le_cube`) is applied to `x ↦ g(n^{-1/2} ∑ᵢ εᵢ(x))`, whose
discrete gradient is `g'` up to the oscillation of `g'` over distances `2 n^{-1/2}`, and the
central limit theorem (`tendstoInDistribution_rademacherSum`) passes to the limit. -/
theorem gaussianIsoperimetricProfile_integral_le {g g' : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∀ x, g x ≤ 1) (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : UniformContinuous g') :
    𝓘 (∫ x, g x ∂gaussianReal 0 1) ≤ ∫ x, √(𝓘 (g x) ^ 2 + g' x ^ 2) ∂gaussianReal 0 1 := by
  obtain ⟨C, hC⟩ := exists_abs_deriv_le_of_uniformContinuous hg0 hg1 hg hg'
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  set G : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hgc 1 fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hg1 x
  have hHc : Continuous fun x => √(𝓘 (g x) ^ 2 + g' x ^ 2) := by
    have := continuous_gaussianIsoperimetricProfile
    have := hg'.continuous
    fun_prop
  set H : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => √(𝓘 (g x) ^ 2 + g' x ^ 2)) hHc (√(1 + C ^ 2)) fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
      refine sqrt_le_sqrt (add_le_add ?_ ?_)
      · exact pow_le_one₀ (gaussianIsoperimetricProfile_nonneg _)
          (gaussianIsoperimetricProfile_le_one _)
      · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have hconv := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (measurable_of_countable _).aemeasurable) aemeasurable_id).1
    tendstoInDistribution_rademacherSum
  have hG := hconv G
  have hH := hconv H
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1 hg' ε hε
  have hev : ∀ᶠ n : ℕ in atTop, 𝓘 (∫ x, G (rademacherSum n x) ∂rademacherMeasure n) ≤
      ∫ x, H (rademacherSum n x) ∂rademacherMeasure n + ε := by
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / δ ^ 2)
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hnN hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hnδ : 2 * (√(n : ℝ))⁻¹ < δ := by
      have hs : 0 < √(n : ℝ) := sqrt_pos.2 hn'
      have h1 : 4 / δ ^ 2 < n := hN.trans_le (by exact_mod_cast hnN)
      have h2 : 4 < δ ^ 2 * n := by
        have := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < δ ^ 2)
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      have h3 : 2 < δ * √(n : ℝ) := by
        nlinarith [sq_sqrt hn'.le, mul_pos hδ hs, sq_nonneg (δ * √(n : ℝ) - 2)]
      rw [← div_eq_mul_inv, div_lt_iff₀ hs]
      linarith
    have hcube := gaussianIsoperimetricProfile_mean_le_cube n (fun y => g (rademacherSum n y))
      (fun _ => hg0 _) fun _ => hg1 _
    have hle : ∀ x, √(𝓘 (g (rademacherSum n x)) ^ 2 +
        cubeGradSq (fun y => g (rademacherSum n y)) x) ≤ H (rademacherSum n x) + ε :=
      sqrt_cubeGradSq_comp_rademacherSum_le hn hg hε hδ' hnδ
    have hHε : ∫ x, H (rademacherSum n x) ∂rademacherMeasure n + ε =
        ∫ x, (H (rademacherSum n x) + ε) ∂rademacherMeasure n := by
      rw [integral_add Integrable.of_finite (integrable_const ε)]
      simp
    rw [hHε, integral_rademacherMeasure, integral_rademacherMeasure]
    refine hcube.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hle x)
      (by positivity))
  have hlim1 := ((continuous_gaussianIsoperimetricProfile.tendsto _).comp hG)
  have := le_of_tendsto_of_tendsto hlim1 (hH.add_const ε) hev
  simpa [G, H] using this

/-! ### Examples -/

private lemma sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]

/-- `φ` is `1`-Lipschitz: `|φ'(x)| = |x| φ(x) ≤ |x| e^{−x²/2} ≤ 1`. -/
lemma lipschitzWith_gaussianPDFReal_zero_one : LipschitzWith 1 φ := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x => (GaussianComparison.hasDerivAt_gaussianPDFReal_std x).differentiableAt) fun x => ?_
  rw [(GaussianComparison.hasDerivAt_gaussianPDFReal_std x).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.norm_eq_abs, NNReal.coe_one, abs_neg, abs_mul,
    abs_of_pos (gaussianPDFReal_zero_one_pos x)]
  have h1 : |x| ≤ rexp (x ^ 2 / 2) := by
    have := Real.add_one_le_exp (x ^ 2 / 2)
    nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  have h2 : φ x = (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := by simp [gaussianPDFReal_def]
  have h3 : (√(2 * π))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    rw [show (1 : ℝ) = √1 by simp]
    exact sqrt_le_sqrt (by nlinarith [pi_gt_three])
  have h4 : rexp (x ^ 2 / 2) * rexp (-x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [h2]
  calc |x| * ((√(2 * π))⁻¹ * rexp (-x ^ 2 / 2)) ≤ rexp (x ^ 2 / 2) * (1 * rexp (-x ^ 2 / 2)) := by
        gcongr
    _ = 1 := by rw [one_mul, h4]

/-- Non-vacuity of `gaussianIsoperimetricProfile_midpoint_le`: with `a = 1`, `b = 0` it gives
`φ(0) = I(1/2) ≤ 1/2`. -/
theorem gaussianIsoperimetricProfile_half_le_half : 𝓘 (1 / 2) ≤ 1 / 2 := by
  have h := gaussianIsoperimetricProfile_midpoint_le (a := 1) (b := 0) zero_le_one le_rfl le_rfl
    zero_le_one
  rw [gaussianIsoperimetricProfile_of_one_le le_rfl,
    gaussianIsoperimetricProfile_of_le_zero le_rfl] at h
  norm_num at h
  rw [sqrt_four] at h
  linarith

/-- Non-vacuity of `gaussianIsoperimetricProfile_mean_le_cube`: for `n = 1` and the indicator of
one point, `I(1/2) ≤ 1/2`. -/
theorem gaussianIsoperimetricProfile_half_le_half_of_cube : 𝓘 (1 / 2) ≤ 1 / 2 := by
  have h := gaussianIsoperimetricProfile_mean_le_cube 1 (fun x => if x 0 then 1 else 0)
    (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num)
  have hsum : ∑ x : Fin 1 → Bool, (if x 0 then (1 : ℝ) else 0) = 1 := by
    rw [sum_fin_succ_bool]
    simp
  rw [hsum] at h
  have hrhs : ∑ x : Fin 1 → Bool, √(𝓘 (if x 0 then (1 : ℝ) else 0) ^ 2 +
      cubeGradSq (fun x : Fin 1 → Bool => if x 0 then (1 : ℝ) else 0) x) = 1 := by
    rw [sum_fin_succ_bool]
    simp only [cubeGradSq, Fin.sum_univ_one, Fin.cons_zero, Fin.update_cons_zero,
      Bool.not_true, Bool.not_false, ↓reduceIte, gaussianIsoperimetricProfile_of_one_le le_rfl]
    norm_num
    rw [gaussianIsoperimetricProfile_of_le_zero (le_refl (0 : ℝ))]
    norm_num
    rw [sqrt_four]
    norm_num
  rw [hrhs] at h
  norm_num at h ⊢
  exact h

/-- Non-vacuity of `gaussianIsoperimetricProfile_integral_le`: its hypotheses hold for `g = Φ`,
`g' = φ` (the half-plane `{(x, s) : s < x}`, for which the inequality is an equality). -/
theorem gaussianIsoperimetricProfile_integral_cdf_le :
    𝓘 (∫ x, Φ x ∂gaussianReal 0 1) ≤ ∫ x, √(𝓘 (Φ x) ^ 2 + φ x ^ 2) ∂gaussianReal 0 1 :=
  gaussianIsoperimetricProfile_integral_le (fun x => cdf_nonneg _ x) (fun x => cdf_le_one _ x)
    hasDerivAt_cdf_stdGaussian lipschitzWith_gaussianPDFReal_zero_one.uniformContinuous

end GaussianIsoperimetry
end EmpiricalProcess
