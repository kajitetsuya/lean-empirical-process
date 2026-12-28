/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethodExamplesCov

/-!
# Problems and Complements of §3.10: 3.10.1, 3.10.2, 3.10.9 and 3.10.18

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10,
Problems and Complements, pp. 545–548.

## Main declarations

* **Problem 3.10.1** (p. 545, uniform Fréchet differentiability):
  `uniformFDeriv_of_uniformContinuousOn` — on a convex `D_φ`, Fréchet derivatives within `D_φ`
  that are uniformly norm-continuous in the base point make `φ` uniformly Fréchet differentiable
  on `D_φ`.
* **Problem 3.10.2** (p. 545): `integral_integral_measureReal_Iic_min_sub` — for probability
  measures `F`, `G` on `ℝ`,
  `∫∫ (G(s ∧ t) − G(s)G(t)) dF(s) dF(t) = var_G F(Y−) = ∫ F(y−)² dG(y) − (∫ F(y−) dG(y))²`,
  with left limits `F(y−) = F(−∞, y)`. **Book error**: the book's right side
  `∫ F² dG − (∫ F dG)²` uses `F` itself; it is correct when `F` is continuous
  (`integral_integral_measureReal_Iic_min_sub_of_noAtoms`), and false in general
  (`integral_integral_measureReal_Iic_min_sub_ne_cdf_example`: `F = δ₀`, `G = (δ₀ + δ₁)/2`,
  left side `1/4`, book's right side `0`). The same left-limit correction appears in the
  Wilcoxon variance of Example 3.10.19 (`wilcoxonVar`, `Statistics/DeltaMethodExamplesCov.lean`).
* **Problem 3.10.9** (p. 546, existence of zeros): `exists_zero_of_norm_sub_le` and
  `exists_pos_forall_exists_zero`, conditional on Brouwer's fixed-point theorem for closed balls
  (`BrouwerFixedPointProperty`), which the book uses in its hint and does not prove. The
  one-dimensional case of Brouwer's theorem is proved (`brouwerFixedPointProperty_real`), so the
  problem is proved unconditionally for `p = 1`.
* **Problem 3.10.18** (p. 548, extension of a linear map): `DualBallLInf E` is
  `Ē = ℓ^∞(E₁*)` (bounded functions on the closed unit ball of the dual), `dualBallEmbedding` the
  isometry `i : E → Ē`, `i(e)(e*) = e*(e)`, and `exists_extension_dualBallLInf` the continuous
  linear extension `T̄ : D → Ē` of `i ∘ T` with `‖T̄‖ = ‖T‖`.

## Deviations

* Problem 3.10.1: the derivatives are Fréchet derivatives *within* `D_φ` (the book: "Fréchet
  differentiable at every `θ ∈ D_φ`"; for a convex set this is the natural reading), and the
  conclusion is the explicit `ε`–`δ` form
  `‖φ(θ + h) − φ(θ) − φ'_θ(h)‖ ≤ ε ‖h‖` for `θ, θ + h ∈ D_φ`, `‖h‖ < δ`. The proof uses the mean
  value inequality instead of the argument of Lemma 3.10.7 suggested by the hint.
* Problem 3.10.2: `F` and `G` are encoded as probability measures `μ`, `ν` on `ℝ`, with
  `G(x) = ν(−∞, x]`, `F(y) = μ(−∞, y]` and `F(y−) = μ(−∞, y)`.
* Problem 3.10.9: more general than the book. `Ψ` need not be a homeomorphism: only a right
  inverse `Ψ⁻` of `Ψ` on a neighbourhood of `0`, continuous there, is used; `z` need only be
  continuous on the image of that neighbourhood under `Ψ⁻`; `ℝ^p` may be any real normed space
  with the Brouwer property for closed balls (every finite-dimensional one has it, as closed
  balls of any norm are compact, convex, with nonempty interior, hence homeomorphic to a
  Euclidean ball).
* Problem 3.10.18: `E` need not be complete (the book: a Banach space); `Ē` is complete in any
  case. The remark "It is often not possible to choose `Ē = E`" is
  `not_exists_extension_norm_le` in `Statistics/DeltaMethodRemarks.lean`.

## Not formalized

* Brouwer's fixed-point theorem in dimension `≥ 2` (not in Mathlib). (Problem 3.10.3, with the
  left-limit correction `𝔾_G(F(·−))`, is in `Statistics/DeltaMethodGaussianIntegral.lean`;
  Problems 3.10.13 (i), (iii) and 3.10.14 (corrected) in `Statistics/CopulaSklar.lean`; 3.10.15 in
  `Statistics/CopulaGaussian.lean`; 3.10.16 in `Statistics/CopulaClayton.lean`; Problem 3.10.4 in
  `Statistics/QuantileQuantileMap.lean`; Problem 3.10.13 (ii) in
  `Statistics/CopulaSklarConverse.lean`; Problem 3.10.17 in `Statistics/CopulaMapPi.lean`.)
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

/-! ### Problem 3.10.1: uniform Fréchet differentiability -/

section UniformFrechet

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **Problem 3.10.1** (van der Vaart and Wellner (2023), p. 545): if `D_φ` is convex, `φ` is
Fréchet differentiable within `D_φ` at every `θ ∈ D_φ`, and `θ ↦ φ'_θ` is uniformly
norm-continuous on `D_φ`, then `φ` is uniformly Fréchet differentiable on `D_φ`: for every
`ε > 0` there is `δ > 0` with `‖φ(x) − φ(θ) − φ'_θ(x − θ)‖ ≤ ε ‖x − θ‖` for all `θ, x ∈ D_φ` with
`‖x − θ‖ < δ`. -/
theorem uniformFDeriv_of_uniformContinuousOn {φ : D → E} {Dφ : Set D} {φ' : D → D →L[ℝ] E}
    (hconv : Convex ℝ Dφ) (hd : ∀ x ∈ Dφ, HasFDerivWithinAt φ (φ' x) Dφ x)
    (hu : UniformContinuousOn φ' Dφ) :
    ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ Dφ, ∀ x ∈ Dφ, ‖x - θ‖ < δ →
      ‖φ x - φ θ - φ' θ (x - θ)‖ ≤ ε * ‖x - θ‖ := by
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨δ, hδ, fun θ hθ x hx hxθ => ?_⟩
  set s : Set D := Dφ ∩ ball θ δ
  have hs : Convex ℝ s := hconv.inter (convex_ball θ δ)
  have hθs : θ ∈ s := ⟨hθ, mem_ball_self hδ⟩
  have hxs : x ∈ s := ⟨hx, by rw [mem_ball, dist_eq_norm]; exact hxθ⟩
  have hder : ∀ y ∈ s, HasFDerivWithinAt (fun y => φ y - φ' θ y) (φ' y - φ' θ) s y := fun y hy =>
    ((hd y hy.1).mono inter_subset_left).sub (φ' θ).hasFDerivWithinAt
  have hbd : ∀ y ∈ s, ‖φ' y - φ' θ‖ ≤ ε := fun y hy => by
    have := hδ' y hy.1 θ hθ (by rw [← mem_ball]; exact hy.2)
    rw [dist_eq_norm] at this
    exact this.le
  have := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd hθs hxs
  have e : φ x - φ θ - φ' θ (x - θ) = φ x - φ' θ x - (φ θ - φ' θ θ) := by
    rw [map_sub]; abel
  rwa [e]

/-- Non-vacuity of Problem 3.10.1: the square map on `ℝ` has derivatives `h ↦ 2θh`, uniformly
continuous on the bounded convex set `[0, 1]`. -/
example : ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, ‖x - θ‖ < δ →
    ‖x ^ 2 - θ ^ 2 - (2 * θ) • (x - θ)‖ ≤ ε * ‖x - θ‖ := by
  have hu : UniformContinuousOn (fun θ : ℝ => (2 * θ) • ContinuousLinearMap.id ℝ ℝ)
      (Icc 0 1) := by
    exact isCompact_Icc.uniformContinuousOn_of_continuous
      ((continuous_const.mul continuous_id).smul continuous_const).continuousOn
  have := uniformFDeriv_of_uniformContinuousOn (φ := fun x : ℝ => x ^ 2) (convex_Icc 0 1)
    (fun x _ => by
      have := (hasDerivAt_pow 2 x).hasFDerivAt.hasFDerivWithinAt (s := Icc (0 : ℝ) 1)
      convert this using 1
      ext
      simp) hu
  simpa using this

end UniformFrechet

/-! ### Problem 3.10.2 -/

section Problem2

/-- A bounded measurable function is integrable for a finite measure. -/
private theorem integrable_of_measurable_abs_le_one {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (m : Measure ℝ) [IsFiniteMeasure m] : Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

variable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem abs_measureReal_le_one (s : Set ℝ) : |ν.real s| ≤ 1 := by
  rw [abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- Fubini for the half-plane `{y ≤ s}`:
`∫∫ 1{y ≤ s} c(y) dν(y) dμ(s) = ∫ c(y) μ[y, ∞) dν(y)` for bounded measurable `c`. -/
theorem integral_integral_ite_le_eq {c : ℝ → ℝ} (hc : Measurable c) (hcb : ∀ y, |c y| ≤ 1) :
    ∫ s, ∫ y, (if y ≤ s then c y else 0) ∂ν ∂μ = ∫ y, c y * μ.real (Ici y) ∂ν := by
  have hm : Measurable fun p : ℝ × ℝ => if p.2 ≤ p.1 then c p.2 else 0 :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst) (hc.comp measurable_snd)
      measurable_const
  have hi : Integrable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then c p.2 else 0) (μ.prod ν) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    split_ifs
    · exact hcb _
    · simp
  rw [integral_integral_swap (f := fun s y => if y ≤ s then c y else 0) hi]
  congr 1
  funext y
  have : (fun s => if y ≤ s then c y else 0) = (Ici y).indicator (fun _ => c y) := by
    funext s
    simp [Set.indicator_apply]
  rw [this, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]

private theorem measurable_measureReal_Ici' : Measurable fun y => μ.real (Ici y) :=
  Antitone.measurable fun _ _ hab => measureReal_mono (Ici_subset_Ici.2 hab)

private theorem measurable_measureReal_Iic : Measurable fun y => μ.real (Iic y) :=
  Monotone.measurable fun _ _ hab => measureReal_mono (Iic_subset_Iic.2 hab)

/-- `∫∫ G(s ∧ t) dF(s) dF(t) = ∫ F[y, ∞)² dG(y)`. -/
theorem integral_integral_measureReal_Iic_min :
    ∫ s, ∫ t, ν.real (Iic (min s t)) ∂μ ∂μ = ∫ y, μ.real (Ici y) * μ.real (Ici y) ∂ν := by
  have h1 : ∀ s, ∫ t, ν.real (Iic (min s t)) ∂μ =
      ∫ y, (if y ≤ s then μ.real (Ici y) else 0) ∂ν := by
    intro s
    have hc : Measurable ((Iic s).indicator fun _ : ℝ => (1 : ℝ)) :=
      measurable_const.indicator measurableSet_Iic
    have hcb : ∀ y, |(Iic s).indicator (fun _ : ℝ => (1 : ℝ)) y| ≤ 1 := fun y => by
      by_cases hy : y ∈ Iic s <;> simp [hy]
    have e1 : ∀ t, ν.real (Iic (min s t)) =
        ∫ y, (if y ≤ t then (Iic s).indicator (fun _ : ℝ => (1 : ℝ)) y else 0) ∂ν := by
      intro t
      have : (fun y => if y ≤ t then (Iic s).indicator (fun _ : ℝ => (1 : ℝ)) y else 0) =
          (Iic (min s t)).indicator fun _ => (1 : ℝ) := by
        funext y
        by_cases hyt : y ≤ t <;> by_cases hys : y ≤ s <;>
          simp [hyt, hys]
      rw [this, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]
    simp_rw [e1]
    rw [integral_integral_ite_le_eq μ ν hc hcb]
    congr 1
    funext y
    by_cases hys : y ≤ s <;> simp [hys]
  simp_rw [h1]
  exact integral_integral_ite_le_eq μ ν (measurable_measureReal_Ici' μ)
    (fun y => abs_measureReal_le_one μ _)

/-- `∫ G dF = ∫ F[y, ∞) dG(y)`. -/
theorem integral_measureReal_Iic_eq_integral_Ici :
    ∫ s, ν.real (Iic s) ∂μ = ∫ y, μ.real (Ici y) ∂ν := by
  have e : ∀ s, ν.real (Iic s) = ∫ y, (if y ≤ s then (1 : ℝ) else 0) ∂ν := by
    intro s
    have : (fun y => if y ≤ s then (1 : ℝ) else 0) = (Iic s).indicator fun _ => (1 : ℝ) := by
      funext y
      simp [Set.indicator_apply]
    rw [this, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]
  simp_rw [e]
  rw [integral_integral_ite_le_eq μ ν measurable_const (fun _ => by simp)]
  simp

/-- **Problem 3.10.2, corrected** (van der Vaart and Wellner (2023), p. 545): for arbitrary
distribution functions `F` (law `μ`) and `G` (law `ν`) on `ℝ`,
`∫∫ (G(s ∧ t) − G(s)G(t)) dF(s) dF(t) = var_G F(Y−)`, the variance of `y ↦ F(y−) = μ(−∞, y)`
under `G`. The book's right side `∫ F² dG − (∫ F dG)² = var_G F(Y)` has `F` in place of
`F(·−)`; see `integral_integral_measureReal_Iic_min_sub_ne_cdf_example`. -/
theorem integral_integral_measureReal_Iic_min_sub :
    ∫ s, ∫ t, (ν.real (Iic (min s t)) - ν.real (Iic s) * ν.real (Iic t)) ∂μ ∂μ =
      Var[fun y => μ.real (Iio y); ν] := by
  have hmin : ∀ s, Measurable fun t => ν.real (Iic (min s t)) := fun s =>
    Monotone.measurable fun _ _ hab => measureReal_mono (Iic_subset_Iic.2 (min_le_min_left s hab))
  have hG := measurable_measureReal_Iic ν
  have hGi : Integrable (fun t => ν.real (Iic t)) μ :=
    integrable_of_measurable_abs_le_one hG (fun t => abs_measureReal_le_one ν _) μ
  have h1 : ∀ s, ∫ t, (ν.real (Iic (min s t)) - ν.real (Iic s) * ν.real (Iic t)) ∂μ =
      ∫ t, ν.real (Iic (min s t)) ∂μ - ν.real (Iic s) * ∫ t, ν.real (Iic t) ∂μ := by
    intro s
    rw [integral_sub (integrable_of_measurable_abs_le_one (hmin s)
      (fun t => abs_measureReal_le_one ν _) μ) (hGi.const_mul _), integral_const_mul]
  simp_rw [h1]
  have hmono : Monotone fun s => ∫ t, ν.real (Iic (min s t)) ∂μ := fun a b hab =>
    integral_mono (integrable_of_measurable_abs_le_one (hmin a)
      (fun t => abs_measureReal_le_one ν _) μ)
      (integrable_of_measurable_abs_le_one (hmin b) (fun t => abs_measureReal_le_one ν _) μ)
      fun t => measureReal_mono (Iic_subset_Iic.2 (min_le_min_right t hab))
  have hbd : ∀ s, |∫ t, ν.real (Iic (min s t)) ∂μ| ≤ 1 := fun s => by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ t, |ν.real (Iic (min s t))| ∂μ ≤ ∫ _t, (1 : ℝ) ∂μ :=
          integral_mono (integrable_of_measurable_abs_le_one
            (continuous_abs.measurable.comp (hmin s))
            (fun t => by simp only [Function.comp_apply, abs_abs]; exact abs_measureReal_le_one ν _)
            μ)
            (integrable_const 1) fun t => abs_measureReal_le_one ν _
      _ = 1 := by simp
  rw [integral_sub (integrable_of_measurable_abs_le_one hmono.measurable hbd μ)
    (hGi.mul_const _), integral_mul_const, integral_integral_measureReal_Iic_min,
    integral_measureReal_Iic_eq_integral_Ici]
  have hmem : MemLp (fun y => μ.real (Ici y)) 2 ν :=
    MemLp.of_bound (measurable_measureReal_Ici' μ).aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_measureReal_le_one μ _)
  rw [← variance_measureReal_Ici_eq ν μ, variance_eq_sub hmem]
  simp [sq]

/-- **Problem 3.10.2 in the book's form** (p. 545) for continuous `F`:
`∫∫ (G(s ∧ t) − G(s)G(t)) dF(s) dF(t) = ∫ F² dG − (∫ F dG)²`. -/
theorem integral_integral_measureReal_Iic_min_sub_of_noAtoms [NullSingletonClass μ] :
    ∫ s, ∫ t, (ν.real (Iic (min s t)) - ν.real (Iic s) * ν.real (Iic t)) ∂μ ∂μ =
      ∫ y, cdf μ y ^ 2 ∂ν - (∫ y, cdf μ y ∂ν) ^ 2 := by
  rw [integral_integral_measureReal_Iic_min_sub]
  have e : (fun y => μ.real (Iio y)) = cdf μ := by
    funext y
    rw [cdf_eq_real, measureReal_def, measureReal_def, measure_congr Iio_ae_eq_Iic]
  rw [e, variance_eq_sub (MemLp.of_bound (cdf μ).mono.measurable.aestronglyMeasurable 1
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg μ y)]; exact cdf_le_one μ y))]
  rfl

/-- **Book error in Problem 3.10.2** (p. 545): for `F = δ₀` and `G = (δ₀ + δ₁)/2`,
`∫∫ (G(s ∧ t) − G(s)G(t)) dF(s) dF(t) = 1/4`, while the book's right side
`∫ F² dG − (∫ F dG)² = 0`. -/
theorem integral_integral_measureReal_Iic_min_sub_ne_cdf_example :
    ∫ s, ∫ t, ((twoPointLaw (1 / 2) 0 1).real (Iic (min s t)) -
        (twoPointLaw (1 / 2) 0 1).real (Iic s) * (twoPointLaw (1 / 2) 0 1).real (Iic t))
          ∂Measure.dirac 0 ∂Measure.dirac 0 = 1 / 4 ∧
      ∫ y, cdf (Measure.dirac 0) y ^ 2 ∂twoPointLaw (1 / 2) 0 1 -
        (∫ y, cdf (Measure.dirac 0) y ∂twoPointLaw (1 / 2) 0 1) ^ 2 = 0 := by
  have hQ := isProbabilityMeasure_twoPointLaw (p := 1 / 2) (by norm_num) (by norm_num) 0 1
  constructor
  · rw [integral_integral_measureReal_Iic_min_sub,
      variance_twoPointLaw (by norm_num) (by norm_num) 0 1
        (Monotone.measurable fun a b hab => measureReal_mono (Iio_subset_Iio hab))]
    simp
    norm_num
  · rw [integral_twoPointLaw (by norm_num) (by norm_num),
      integral_twoPointLaw (by norm_num) (by norm_num)]
    simp [cdf_eq_real]

end Problem2

/-! ### Problem 3.10.9: existence of zeros -/

section Zeros

/-- **Brouwer's fixed-point property for closed balls centered at `0`**: every map of a closed
ball `B̄(0, r)`, `r ≥ 0`, into itself that is continuous on it has a fixed point. For every
finite-dimensional real normed space this is Brouwer's fixed-point theorem (L. E. J. Brouwer,
*Über Abbildung von Mannigfaltigkeiten*, Math. Ann. 71 (1912), 97–115; closed balls of any norm
on `ℝ^p` are homeomorphic to the Euclidean ball), which van der Vaart and Wellner (2023) use in
the hint to Problem 3.10.9 (p. 546) without proof. It is proved here for `ℝ`
(`brouwerFixedPointProperty_real`). -/
def BrouwerFixedPointProperty (V : Type*) [NormedAddCommGroup V] : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∀ f : V → V, ContinuousOn f (closedBall 0 r) →
    MapsTo f (closedBall 0 r) (closedBall 0 r) → ∃ x ∈ closedBall (0 : V) r, f x = x

/-- Brouwer's fixed-point theorem in dimension one, by the intermediate value theorem. -/
theorem brouwerFixedPointProperty_real : BrouwerFixedPointProperty ℝ := by
  intro r hr f hf hmaps
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hf hmaps ⊢
  have hg : ContinuousOn (fun x => f x - x) (Icc (-r) r) := hf.sub continuousOn_id
  have hlo : 0 ≤ f (-r) - -r := by
    have := (hmaps (x := -r) ⟨le_rfl, by linarith⟩).1
    linarith
  have hhi : f r - r ≤ 0 := by
    have := (hmaps (x := r) ⟨by linarith, le_rfl⟩).2
    linarith
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (by linarith) hg ⟨hhi, hlo⟩
  exact ⟨x, hx, by simp only at hx0; linarith⟩

variable {V Θ : Type*} [NormedAddCommGroup V] [TopologicalSpace Θ]

/-- **Problem 3.10.9** (van der Vaart and Wellner (2023), p. 546), quantitative form, conditional
on Brouwer's fixed-point theorem: let `Ψ⁻ : V → Θ` be a right inverse of `Ψ : Θ → V` on the closed
ball `B̄(0, r)`, continuous there. If `z : Θ → V` is continuous on `Ψ⁻(B̄(0, r))` and
`‖z − Ψ‖ ≤ r` there, then `z` has a zero in `Ψ⁻(B̄(0, r))`. (The book's hint, with the fixed
point of `x ↦ x − z(Ψ⁻(x))`; the book takes `Ψ` a homeomorphism of a neighbourhood of `θ₀` onto
a neighbourhood of `0` in `ℝ^p` and the supremum of `‖z − Ψ‖` over `Θ`.) -/
theorem exists_zero_of_norm_sub_le (hB : BrouwerFixedPointProperty V) {Ψ z : Θ → V}
    {Ψinv : V → Θ} {r : ℝ} (hr : 0 ≤ r) (hinv : ∀ x ∈ closedBall (0 : V) r, Ψ (Ψinv x) = x)
    (hcont : ContinuousOn Ψinv (closedBall 0 r)) (hz : ContinuousOn z (Ψinv '' closedBall 0 r))
    (hzΨ : ∀ x ∈ closedBall (0 : V) r, ‖z (Ψinv x) - Ψ (Ψinv x)‖ ≤ r) :
    ∃ x ∈ closedBall (0 : V) r, z (Ψinv x) = 0 := by
  have hc : ContinuousOn (fun x => x - z (Ψinv x)) (closedBall 0 r) :=
    continuousOn_id.sub (hz.comp hcont (mapsTo_image _ _))
  have hm : MapsTo (fun x => x - z (Ψinv x)) (closedBall 0 r) (closedBall 0 r) := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    have := hzΨ x hx
    rw [hinv x hx, norm_sub_rev] at this
    exact this
  obtain ⟨x, hx, hfx⟩ := hB r hr _ hc hm
  exact ⟨x, hx, by simpa using hfx⟩

/-- **Problem 3.10.9** (van der Vaart and Wellner (2023), p. 546), conditional on Brouwer's
fixed-point theorem: if `Ψ⁻` is a right inverse of `Ψ : Θ → V` on a neighbourhood `U` of `0`,
continuous on `U` (e.g. the inverse of a homeomorphism of a neighbourhood of `θ₀` onto a
neighbourhood of `0`), then every continuous `z : Θ → V` with `‖z − Ψ‖_∞` sufficiently small has
at least one zero. -/
theorem exists_pos_forall_exists_zero (hB : BrouwerFixedPointProperty V) {Ψ : Θ → V}
    {Ψinv : V → Θ} {U : Set V} (hU : U ∈ 𝓝 (0 : V)) (hinv : ∀ x ∈ U, Ψ (Ψinv x) = x)
    (hcont : ContinuousOn Ψinv U) :
    ∃ η > 0, ∀ z : Θ → V, Continuous z → (∀ θ, ‖z θ - Ψ θ‖ ≤ η) → ∃ θ, z θ = 0 := by
  obtain ⟨η, hη, hηU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  refine ⟨η, hη, fun z hz hzΨ => ?_⟩
  obtain ⟨x, -, hx⟩ := exists_zero_of_norm_sub_le hB hη.le (fun x hx => hinv x (hηU hx))
    (hcont.mono hηU) hz.continuousOn (fun x _ => hzΨ _)
  exact ⟨_, hx⟩

/-- **Problem 3.10.9 for `p = 1`** (p. 546), unconditionally. -/
theorem exists_pos_forall_exists_zero_real {Ψ : Θ → ℝ} {Ψinv : ℝ → Θ} {U : Set ℝ}
    (hU : U ∈ 𝓝 (0 : ℝ)) (hinv : ∀ x ∈ U, Ψ (Ψinv x) = x) (hcont : ContinuousOn Ψinv U) :
    ∃ η > 0, ∀ z : Θ → ℝ, Continuous z → (∀ θ, ‖z θ - Ψ θ‖ ≤ η) → ∃ θ, z θ = 0 :=
  exists_pos_forall_exists_zero brouwerFixedPointProperty_real hU hinv hcont

/-- Non-vacuity of Problem 3.10.9: with `Ψ = id` on `ℝ`, the perturbation `z(θ) = θ − 1/2` of
`Ψ` (sup distance `1/2 ≤ 1`) has a zero in `[−1, 1]`. -/
example : ∃ x ∈ closedBall (0 : ℝ) 1, (fun θ : ℝ => θ - 1 / 2) (id x) = 0 :=
  exists_zero_of_norm_sub_le brouwerFixedPointProperty_real (Ψ := id) zero_le_one
    (fun _ _ => rfl) continuousOn_id (by fun_prop) (fun x _ => by norm_num)

end Zeros

/-! ### Problem 3.10.18: extension of a linear map -/

section Extension

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- `Ē = ℓ^∞(E₁*)`: bounded real functions on the closed unit ball of the dual of `E` with the
supremum norm (Problem 3.10.18, p. 548). -/
abbrev DualBallLInf (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  lp (fun _ : closedBall (0 : StrongDual ℝ E) 1 => ℝ) ∞

theorem norm_le_of_mem_closedBall_dual (f : closedBall (0 : StrongDual ℝ E) 1) :
    ‖(f : StrongDual ℝ E)‖ ≤ 1 := by
  have := f.2
  rwa [mem_closedBall_zero_iff] at this

theorem memℓp_dualBall_apply (e : E) :
    Memℓp (fun f : closedBall (0 : StrongDual ℝ E) 1 => (f : StrongDual ℝ E) e) ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨‖e‖, ?_⟩
  rintro _ ⟨f, rfl⟩
  calc ‖(f : StrongDual ℝ E) e‖ ≤ ‖(f : StrongDual ℝ E)‖ * ‖e‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖e‖ := by gcongr; exact norm_le_of_mem_closedBall_dual f
    _ = ‖e‖ := one_mul _

/-- The isometry `i : E → Ē = ℓ^∞(E₁*)`, `i(e)(e*) = e*(e)` (Problem 3.10.18, p. 548: the
canonical embedding into the bidual followed by restriction to the unit ball of `E*`). -/
noncomputable def dualBallEmbedding : E →ₗᵢ[ℝ] DualBallLInf E where
  toFun e := ⟨fun f => (f : StrongDual ℝ E) e, memℓp_dualBall_apply e⟩
  map_add' x y := lp.ext <| funext fun f => by
    rw [FunLike.coe_add, Pi.add_apply]; exact map_add (f : StrongDual ℝ E) x y
  map_smul' c x := lp.ext <| funext fun f => by simp
  norm_map' e := by
    refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg e) fun f => ?_) ?_
    · calc ‖(f : StrongDual ℝ E) e‖ ≤ ‖(f : StrongDual ℝ E)‖ * ‖e‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖e‖ := by gcongr; exact norm_le_of_mem_closedBall_dual f
        _ = ‖e‖ := one_mul _
    · obtain ⟨g, hg1, hge⟩ := exists_dual_vector'' ℝ e
      have hgB : g ∈ closedBall (0 : StrongDual ℝ E) 1 := by simpa using hg1
      have := lp.norm_apply_le_norm ENNReal.top_ne_zero
        (⟨fun f => (f : StrongDual ℝ E) e, memℓp_dualBall_apply e⟩ : DualBallLInf E) ⟨g, hgB⟩
      simpa [hge] using this

theorem dualBallEmbedding_apply (e : E) (f : closedBall (0 : StrongDual ℝ E) 1) :
    dualBallEmbedding e f = (f : StrongDual ℝ E) e := rfl

variable (D₀ : Submodule ℝ D) (T : D₀ →L[ℝ] E)

/-- The Hahn–Banach extension of `e* ∘ T` from `D₀` to `D`, of the same norm. -/
noncomputable def dualExt (f : StrongDual ℝ E) : StrongDual ℝ D :=
  Classical.choose (exists_extension_norm_eq D₀ (f.comp T))

theorem dualExt_apply (f : StrongDual ℝ E) (y : D₀) : dualExt D₀ T f y = f (T y) :=
  (Classical.choose_spec (exists_extension_norm_eq D₀ (f.comp T))).1 y

theorem norm_dualExt (f : StrongDual ℝ E) : ‖dualExt D₀ T f‖ = ‖f.comp T‖ :=
  (Classical.choose_spec (exists_extension_norm_eq D₀ (f.comp T))).2

theorem norm_dualExt_apply_le (f : closedBall (0 : StrongDual ℝ E) 1) (y : D) :
    ‖dualExt D₀ T f y‖ ≤ ‖T‖ * ‖y‖ := by
  calc ‖dualExt D₀ T f y‖ ≤ ‖dualExt D₀ T f‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖(f : StrongDual ℝ E).comp T‖ * ‖y‖ := by rw [norm_dualExt]
    _ ≤ (‖(f : StrongDual ℝ E)‖ * ‖T‖) * ‖y‖ := by
        gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 * ‖T‖) * ‖y‖ := by gcongr; exact norm_le_of_mem_closedBall_dual f
    _ = ‖T‖ * ‖y‖ := by rw [one_mul]

theorem memℓp_dualExt_apply (y : D) :
    Memℓp (fun f : closedBall (0 : StrongDual ℝ E) 1 => dualExt D₀ T f y) ∞ := by
  rw [memℓp_infty_iff]
  exact ⟨‖T‖ * ‖y‖, by rintro _ ⟨f, rfl⟩; exact norm_dualExt_apply_le D₀ T f y⟩

/-- The extension `T̄ : D → Ē`, `T̄(y)(e*) = (Hahn–Banach extension of e* ∘ T)(y)`
(Problem 3.10.18, p. 548). -/
noncomputable def extendDualBallLInf : D →L[ℝ] DualBallLInf E :=
  LinearMap.mkContinuous
    { toFun := fun y => ⟨fun f => dualExt D₀ T f y, memℓp_dualExt_apply D₀ T y⟩
      map_add' := fun x y => lp.ext <| funext fun f => by
        rw [FunLike.coe_add, Pi.add_apply]; exact map_add (dualExt D₀ T f) x y
      map_smul' := fun c x => lp.ext <| funext fun f => by simp }
    ‖T‖ fun y => lp.norm_le_of_forall_le (by positivity) fun f => norm_dualExt_apply_le D₀ T f y

theorem extendDualBallLInf_apply (y : D) (f : closedBall (0 : StrongDual ℝ E) 1) :
    extendDualBallLInf D₀ T y f = dualExt D₀ T f y := rfl

/-- **Problem 3.10.18** (van der Vaart and Wellner (2023), p. 548): for a continuous linear map
`T : D₀ → E` on a subspace `D₀ ⊆ D`, there are a Banach space `Ē` (here `ℓ^∞(E₁*)`, complete by
construction), an isometry `i : E → Ē` (`dualBallEmbedding`) and a continuous linear
`T̄ : D → Ē` with `T̄ y = i(T y)` for `y ∈ D₀` and `‖T̄‖ = ‖T‖`. `E` need not be complete. -/
theorem exists_extension_dualBallLInf :
    ∃ T' : D →L[ℝ] DualBallLInf E,
      (∀ y : D₀, T' y = dualBallEmbedding (T y)) ∧ ‖T'‖ = ‖T‖ := by
  refine ⟨extendDualBallLInf D₀ T, fun y => lp.ext <| funext fun f => ?_, le_antisymm ?_ ?_⟩
  · exact dualExt_apply D₀ T f y
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    have h1 : extendDualBallLInf D₀ T y = dualBallEmbedding (T y) :=
      lp.ext <| funext fun f => dualExt_apply D₀ T f y
    calc ‖T y‖ = ‖dualBallEmbedding (T y)‖ := (dualBallEmbedding.norm_map _).symm
      _ = ‖extendDualBallLInf D₀ T y‖ := by rw [h1]
      _ ≤ ‖extendDualBallLInf D₀ T‖ * ‖(y : D)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖extendDualBallLInf D₀ T‖ * ‖y‖ := rfl

/-- `Ē = ℓ^∞(E₁*)` is a Banach space. -/
example : CompleteSpace (DualBallLInf E) := inferInstance

end Extension

end EmpiricalProcess
