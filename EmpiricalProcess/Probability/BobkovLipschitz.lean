/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.BobkovInequality

/-!
# Bobkov's functional inequality on the Gaussian line for Lipschitz functions

Toward van der Vaart and Wellner (2023), Appendix A.2, Corollary A.2.12 (p. 611), along the route
of S. G. Bobkov, *An isoperimetric inequality on the discrete cube, and an elementary proof of the
isoperimetric inequality in Gauss space*, Ann. Probab. 25 (1997), 206–214. Throughout `Φ` and `φ`
are the distribution function and the density of `N(0, 1)`, `γ = N(0, 1)` and
`I = φ ∘ Φ⁻¹` is the Gaussian isoperimetric profile (`gaussianIsoperimetricProfile`).

## Main results

* `steklovAverage h g x = h⁻¹ ∫_x^{x+h} g`, the Steklov average of `g`; for continuous `g` it is
  differentiable with derivative `(g(x + h) − g(x))/h`, and for `K`-Lipschitz `g` it is within
  `K h` of `g`.
* `gaussianIsoperimetricProfile_integral_le_of_lipschitzWith` (**Bobkov's inequality for Lipschitz
  functions**): for a Lipschitz `g : ℝ → [0, 1]`,
  `I(∫ g dγ) ≤ ∫ √(I(g)² + g'²) dγ`, where `g' = deriv g` is the derivative of `g`, which exists
  almost everywhere (Rademacher's theorem).
* `gaussianIsoperimetricProfile_integral_cdf_comp_le` (**the perimeter form for Lipschitz
  subgraphs**): for a Lipschitz `u : ℝ → ℝ`,
  `I(∫ Φ(u) dγ) ≤ ∫ φ(u) √(1 + u'²) dγ`. The left side is `I` of the Gaussian measure of the
  subgraph `{(x, s) : s < u(x)}` of the plane and the right side is the Gaussian length of the
  graph of `u`.

## Method

The inequality for functions with a uniformly continuous derivative
(`gaussianIsoperimetricProfile_integral_le`) is applied to the Steklov averages `g_h` of `g`. Their
derivatives `(g(x + h) − g(x))/h` are bounded by the Lipschitz constant `K` of `g`, are themselves
Lipschitz (hence uniformly continuous), and converge to `g'(x)` at every point of
differentiability of `g` as `h ↓ 0`; `g_h → g` uniformly. Dominated convergence along `h ↓ 0`
passes to the limit on both sides. Steklov averaging replaces the convolution with a mollifier,
which would need the Lebesgue differentiation theorem.

## Deviations from the source

Bobkov states the functional inequality for smooth `g` in every dimension. Here it is stated in
dimension one, for Lipschitz `g` with its almost-everywhere derivative.
-/

namespace EmpiricalProcess
namespace GaussianIsoperimetry

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal

/-- `Φ`, the distribution function of `N(0, 1)`. -/
local notation "Φ" => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)

/-- `φ`, the density of `N(0, 1)`. -/
local notation "φ" => ProbabilityTheory.gaussianPDFReal 0 1

/-- `I`, the Gaussian isoperimetric profile. -/
local notation "𝓘" => gaussianIsoperimetricProfile

/-! ### Steklov averages -/

/-- The **Steklov average** `h⁻¹ ∫_x^{x+h} g(s) ds` of `g : ℝ → ℝ`. -/
noncomputable def steklovAverage (h : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  h⁻¹ * ∫ s in x..x + h, g s

/-- The Steklov average of a continuous function is differentiable, with derivative
`(g(x + h) − g(x))/h`. -/
lemma hasDerivAt_steklovAverage {g : ℝ → ℝ} (hg : Continuous g) (h x : ℝ) :
    HasDerivAt (steklovAverage h g) (h⁻¹ * (g (x + h) - g x)) x := by
  have hG : ∀ y, HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, g s) (g y) y := fun y =>
    (hg.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hfun : steklovAverage h g =
      fun y => h⁻¹ * ((∫ s in (0 : ℝ)..y + h, g s) - ∫ s in (0 : ℝ)..y, g s) := by
    ext y
    rw [steklovAverage, intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
  rw [hfun]
  exact (((hG (x + h)).comp_add_const x h).sub (hG x)).const_mul h⁻¹

/-- The Steklov average of a `K`-Lipschitz function is within `K h` of it. -/
lemma abs_steklovAverage_sub_le {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g) {h : ℝ}
    (hh : 0 < h) (x : ℝ) : |steklovAverage h g x - g x| ≤ K * h := by
  have hc := hg.continuous
  have e : steklovAverage h g x - g x = h⁻¹ * ∫ s in x..x + h, (g s - g x) := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, steklovAverage, smul_eq_mul, add_sub_cancel_left]
    field_simp
  have hb : ‖∫ s in x..x + h, (g s - g x)‖ ≤ (K * h) * |x + h - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le (by linarith)] at hs
    rw [← dist_eq_norm]
    refine (hg.dist_le_mul s x).trans ?_
    rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]
    exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) K.2
  rw [add_sub_cancel_left, abs_of_pos hh, Real.norm_eq_abs] at hb
  rw [e, abs_mul, abs_inv, abs_of_pos hh]
  calc h⁻¹ * |∫ s in x..x + h, (g s - g x)| ≤ h⁻¹ * (K * h * h) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hh.le)
    _ = K * h := by field_simp

lemma steklovAverage_nonneg {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    0 ≤ steklovAverage h g x :=
  mul_nonneg (inv_nonneg.2 hh.le)
    (intervalIntegral.integral_nonneg (by linarith) fun s _ => hg0 s)

lemma steklovAverage_le_one {g : ℝ → ℝ} (hg : Continuous g) (hg1 : ∀ x, g x ≤ 1) {h : ℝ}
    (hh : 0 < h) (x : ℝ) : steklovAverage h g x ≤ 1 := by
  have hle : ∫ s in x..x + h, g s ≤ ∫ _ in x..x + h, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (hg.intervalIntegrable _ _)
      intervalIntegrable_const fun s _ => hg1 s
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel_left] at hle
  calc steklovAverage h g x ≤ h⁻¹ * h := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hh.le)
    _ = 1 := inv_mul_cancel₀ hh.ne'

/-- The difference quotient `(g(x + h) − g(x))/h` of a `K`-Lipschitz function is bounded by `K`. -/
lemma abs_inv_mul_sub_le {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g) {h : ℝ} (hh : 0 < h)
    (x : ℝ) : |h⁻¹ * (g (x + h) - g x)| ≤ K := by
  have := hg.dist_le_mul (x + h) x
  rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh] at this
  rw [abs_mul, abs_inv, abs_of_pos hh]
  calc h⁻¹ * |g (x + h) - g x| ≤ h⁻¹ * (K * h) := mul_le_mul_of_nonneg_left this
        (inv_nonneg.2 hh.le)
    _ = K := by field_simp

/-- The difference quotient of a `K`-Lipschitz function is `2K/h`-Lipschitz. -/
lemma uniformContinuous_inv_mul_sub {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g) {h : ℝ}
    (hh : 0 < h) : UniformContinuous fun x => h⁻¹ * (g (x + h) - g x) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (h⁻¹ * (2 * K))) fun x y => ?_)
    |>.uniformContinuous
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, ← mul_sub, abs_mul, abs_inv,
    abs_of_pos hh]
  have h1 := hg.dist_le_mul (x + h) (y + h)
  have h2 := hg.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub] at h1
  rw [Real.dist_eq, Real.dist_eq] at h2
  have h3 : |g (x + h) - g x - (g (y + h) - g y)| ≤ 2 * K * |x - y| := by
    calc |g (x + h) - g x - (g (y + h) - g y)|
        = |(g (x + h) - g (y + h)) - (g x - g y)| := by ring_nf
      _ ≤ |g (x + h) - g (y + h)| + |g x - g y| := abs_sub _ _
      _ ≤ K * |x - y| + K * |x - y| := add_le_add h1 h2
      _ = 2 * K * |x - y| := by ring
  calc h⁻¹ * |g (x + h) - g x - (g (y + h) - g y)| ≤ h⁻¹ * (2 * K * |x - y|) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hh.le)
    _ = h⁻¹ * (2 * K) * |x - y| := by ring

/-! ### Bobkov's inequality for Lipschitz functions -/

/-- **Bobkov's functional inequality on the Gaussian line for Lipschitz functions** (S. G. Bobkov,
*An isoperimetric inequality on the discrete cube, and an elementary proof of the isoperimetric
inequality in Gauss space*, Ann. Probab. 25 (1997), 206–214, in dimension one): for a Lipschitz
`g : ℝ → [0, 1]` and `Z ~ N(0, 1)`, `I(E g(Z)) ≤ E √(I(g(Z))² + g'(Z)²)`, where `I = φ ∘ Φ⁻¹` is
the Gaussian isoperimetric profile and `g' = deriv g` is the derivative of `g`, which exists
almost everywhere (Rademacher's theorem). Bobkov states the inequality for smooth `g` in every
dimension; this is the one-dimensional case for Lipschitz `g`, obtained from the case of a
uniformly continuous derivative (`gaussianIsoperimetricProfile_integral_le`) by Steklov
averaging. Its hypotheses hold, e.g., for `g = Φ` (see
`gaussianIsoperimetricProfile_integral_cdf_le_id`). -/
theorem gaussianIsoperimetricProfile_integral_le_of_lipschitzWith {K : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzWith K g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    𝓘 (∫ x, g x ∂gaussianReal 0 1) ≤
      ∫ x, √(𝓘 (g x) ^ 2 + deriv g x ^ 2) ∂gaussianReal 0 1 := by
  have hc := hg.continuous
  have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hbob : ∀ᶠ h in 𝓝[>] (0 : ℝ), 𝓘 (∫ x, steklovAverage h g x ∂gaussianReal 0 1) ≤
      ∫ x, √(𝓘 (steklovAverage h g x) ^ 2 + (h⁻¹ * (g (x + h) - g x)) ^ 2)
        ∂gaussianReal 0 1 := by
    filter_upwards [hpos] with h hh
    exact gaussianIsoperimetricProfile_integral_le (steklovAverage_nonneg hg0 hh)
      (steklovAverage_le_one hc hg1 hh) (hasDerivAt_steklovAverage hc h)
      (uniformContinuous_inv_mul_sub hg hh)
  have hlimK : Tendsto (fun h : ℝ => (K : ℝ) * h) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => (K : ℝ) * h) (𝓝 0) (𝓝 ((K : ℝ) * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hpt : ∀ x, Tendsto (fun h => steklovAverage h g x) (𝓝[>] 0) (𝓝 (g x)) := fun x => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      dist_nonneg) ?_ hlimK)
    filter_upwards [hpos] with h hh
    rw [Real.dist_eq]
    exact abs_steklovAverage_sub_le hg hh x
  have hmeas : ∀ h, Continuous (steklovAverage h g) := fun h =>
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_steklovAverage hc h x).continuousAt
  have hL : Tendsto (fun h => 𝓘 (∫ x, steklovAverage h g x ∂gaussianReal 0 1)) (𝓝[>] 0)
      (𝓝 (𝓘 (∫ x, g x ∂gaussianReal 0 1))) := by
    refine (continuous_gaussianIsoperimetricProfile.tendsto _).comp ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun h => (hmeas h).aestronglyMeasurable) ?_ (integrable_const 1)
      (ae_of_all _ hpt)
    filter_upwards [hpos] with h hh
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (steklovAverage_nonneg hg0 hh x)]
    exact steklovAverage_le_one hc hg1 hh x
  have hdiff : ∀ᵐ x ∂gaussianReal 0 1, DifferentiableAt ℝ g x :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le hg.ae_differentiableAt_real
  have hR : Tendsto (fun h => ∫ x, √(𝓘 (steklovAverage h g x) ^ 2 +
      (h⁻¹ * (g (x + h) - g x)) ^ 2) ∂gaussianReal 0 1) (𝓝[>] 0)
      (𝓝 (∫ x, √(𝓘 (g x) ^ 2 + deriv g x ^ 2) ∂gaussianReal 0 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => √(1 + (K : ℝ) ^ 2))
      (Eventually.of_forall fun h => ?_) ?_ (integrable_const _) ?_
    · have := continuous_gaussianIsoperimetricProfile
      have := hmeas h
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [hpos] with h hh
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
      refine sqrt_le_sqrt (add_le_add ?_ ?_)
      · exact pow_le_one₀ (gaussianIsoperimetricProfile_nonneg _)
          (gaussianIsoperimetricProfile_le_one _)
      · rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_inv_mul_sub_le hg hh x) 2
    · filter_upwards [hdiff] with x hx
      have hslope := hx.hasDerivAt.tendsto_slope_zero_right
      simp only [smul_eq_mul] at hslope
      have hI := (continuous_gaussianIsoperimetricProfile.tendsto _).comp (hpt x)
      exact ((hI.pow 2).add (hslope.pow 2)).sqrt
  exact le_of_tendsto_of_tendsto hL hR hbob

/-- **The perimeter form of Bobkov's inequality for Lipschitz subgraphs**: for a Lipschitz
`u : ℝ → ℝ` and `Z ~ N(0, 1)`, `I(E Φ(u(Z))) ≤ E φ(u(Z)) √(1 + u'(Z)²)`, with `u' = deriv u`
(which exists almost everywhere). `E Φ(u(Z))` is the Gaussian measure of the subgraph
`{(x, s) : s < u(x)}` of the plane and the right side is the Gaussian length of the graph of `u`.
This is `gaussianIsoperimetricProfile_integral_le_of_lipschitzWith` for `g = Φ ∘ u`, using
`I(Φ(y)) = φ(y)` and `(Φ ∘ u)' = φ(u) u'`. -/
theorem gaussianIsoperimetricProfile_integral_cdf_comp_le {K : ℝ≥0} {u : ℝ → ℝ}
    (hu : LipschitzWith K u) :
    𝓘 (∫ x, Φ (u x) ∂gaussianReal 0 1) ≤
      ∫ x, φ (u x) * √(1 + deriv u x ^ 2) ∂gaussianReal 0 1 := by
  have hg : LipschitzWith (1 * K) (fun x => Φ (u x)) := lipschitzWith_cdf_stdGaussian.comp hu
  refine (gaussianIsoperimetricProfile_integral_le_of_lipschitzWith hg (fun x => cdf_nonneg _ _)
    fun x => cdf_le_one _ _).trans_eq (integral_congr_ae ?_)
  filter_upwards [(gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
    hu.ae_differentiableAt_real] with x hx
  have hd : deriv (fun x => Φ (u x)) x = φ (u x) * deriv u x :=
    ((hasDerivAt_cdf_stdGaussian (u x)).comp x hx.hasDerivAt).deriv
  rw [hd, gaussianIsoperimetricProfile_cdf,
    show φ (u x) ^ 2 + (φ (u x) * deriv u x) ^ 2 = φ (u x) ^ 2 * (1 + deriv u x ^ 2) by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq (gaussianPDFReal_nonneg 0 1 _)]

/-- Non-vacuity of `gaussianIsoperimetricProfile_integral_cdf_comp_le`: its hypothesis holds for
`u = id` (the half-plane `{(x, s) : s < x}`, for which the inequality is an equality). -/
theorem gaussianIsoperimetricProfile_integral_cdf_le_id :
    𝓘 (∫ x, Φ x ∂gaussianReal 0 1) ≤
      ∫ x, φ x * √(1 + deriv (fun y : ℝ => y) x ^ 2) ∂gaussianReal 0 1 :=
  gaussianIsoperimetricProfile_integral_cdf_comp_le LipschitzWith.id

end GaussianIsoperimetry
end EmpiricalProcess
