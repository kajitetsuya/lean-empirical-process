/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxCurrentStatusSwitching

/-!
# Example 3.2.15 in final form in the general current status setting

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.15 (pp. 405–407). The final Chernoff form
of the limit of the current status estimator, `P*(n^{1/3}(F̂ₙ(t) − F₀) < x) → P(c ĝ < x)` with
`ĝ` the point of minimum of `ℤ(h) + h²`, in the general setting of the argmax limit
`CurrentStatus.weakConv_currentStatusArgmax_of_monotoneOn`: observations in a measurable space
`𝒳` with law `Q`, an observed event `A`, an observation time `T`, and a local quadratic
expansion of `s ↦ F₀G(s) − H(s)` at `t` with curvature `κ > 0`, where `G(s) = Q(T ≤ s)` and
`H(s) = Q(A ∩ {T ≤ s})`. The scale is `c = (4F₀(1 − F₀)κ/g²)^{1/3}`; in the book's product
setting `κ = f(t)g(t)` and `c = (4F(1 − F)f/g)^{1/3}`.

## Main declarations

* `CurrentStatus.tendsto_measure_gcmEstimator_lt_chernoff_general`: the final form.
* `CurrentStatus.tendsto_measure_gcmEstimator_lt_chernoff_general_uniform`: non-vacuity, for
  uniform onset and inspection times at `t = 1/2`.
-/

namespace EmpiricalProcess

namespace CurrentStatus

open MeasureTheory Set Filter Topology ProbabilityTheory MonotoneDensity WindowEstimator
open scoped ENNReal NNReal

section GeneralLimit

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Q : Measure 𝒳} {A : Set 𝒳} {T : 𝒳 → ℝ}

/-- `σ · κ/g = (4F₀(1 − F₀)κ/g²)^{1/3}` for `σ = (√(F₀(1 − F₀)g)/(κ/2))^{2/3}`. -/
private theorem rpow_two_thirds_mul_div_eq {F κ g : ℝ} (hF0 : 0 < F) (hF1 : F < 1) (hκ : 0 < κ)
    (hg : 0 < g) :
    (1 * √(F * (1 - F) * g) / (κ / 2)) ^ (2 / 3 : ℝ) * (κ / g) =
      (4 * F * (1 - F) * κ / g ^ 2) ^ (1 / 3 : ℝ) := by
  have hv : 0 < F * (1 - F) * g := mul_pos (mul_pos hF0 (sub_pos.2 hF1)) hg
  set q := 1 * √(F * (1 - F) * g) / (κ / 2) with hq
  have hq0 : 0 < q := by positivity
  have h1 : 0 ≤ q ^ (2 / 3 : ℝ) * (κ / g) := by positivity
  have h4 : 0 ≤ 4 * F * (1 - F) * κ / g ^ 2 := by have := sub_pos.2 hF1; positivity
  have h2 : 0 ≤ (4 * F * (1 - F) * κ / g ^ 2) ^ (1 / 3 : ℝ) := by positivity
  refine (pow_left_inj₀ h1 h2 (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
  rw [mul_pow, ← Real.rpow_natCast (q ^ (2 / 3 : ℝ)), ← Real.rpow_mul hq0.le,
    ← Real.rpow_natCast ((4 * F * (1 - F) * κ / g ^ 2) ^ (1 / 3 : ℝ)), ← Real.rpow_mul h4]
  norm_num
  rw [hq, div_pow, one_mul, Real.sq_sqrt hv.le]
  field_simp
  ring

/-- If the distribution function `G` of `T` has a positive derivative at `t`, then `G(t) > 0`. -/
private theorem timeCdf_pos_of_hasDerivAt [IsFiniteMeasure Q] {t g : ℝ}
    (hG : HasDerivAt (timeCdf Q T) g t) (hg : 0 < g) : 0 < timeCdf Q T t := by
  rcases (measureReal_nonneg (μ := Q) (s := T ⁻¹' Iic t)).lt_or_eq with h | h
  · exact h
  · have hmin : IsLocalMin (timeCdf Q T) t :=
      Eventually.of_forall fun s => by
        show timeCdf Q T t ≤ timeCdf Q T s
        simp only [timeCdf]
        rw [← h]; exact measureReal_nonneg
    exact absurd (hmin.hasDerivAt_eq_zero hG) hg.ne'

/-- **Example 3.2.15 in final form, general setting** (current status data; van der Vaart and
Wellner (2023), pp. 405–407). Let `Q` be a probability law on `𝒳`, `A ⊆ 𝒳` measurable and
`T : 𝒳 → ℝ` measurable, with `G(s) = Q(T ≤ s)` and `H(s) = Q(A ∩ {T ≤ s})`. Suppose `G` is
differentiable at `t` with derivative `g > 0`, that
`F₀(G(t + u) − G(t)) − (H(t + u) − H(t)) = −(κ/2)u² + o(u²)` with `κ > 0`, and that
`s ↦ H(s) − F₀G(s)` is nondecreasing on `[t, ∞)` and nonincreasing on `(−∞, t]`. Let `F̂ₙ` be the
current status estimator `gcmEstimator` (the left derivative at `Gₙ(t)` of the greatest convex
minorant of the cumulative-sum diagram). Then for every `x ∈ ℝ`,
`P*(n^{1/3}(F̂ₙ(t) − F₀) < x) → P((4F₀(1 − F₀)κ/g²)^{1/3} ĝ < x)`, where `ĝ` is a measurable
point of minimum of `h ↦ ℤ(h) + h²` for a standard two-sided Brownian motion `ℤ` on any
probability space.

The hypotheses imply `0 < F₀ < 1` and `G(t) > 0`. In the book's product setting (`X ~ F`
independent of `T ~ G`, `A = {X ≤ T}`) the hypotheses hold with `F₀ = F(t)` and `κ = f(t)g(t)`
(`expansion_prod`, `monotoneOn_eventCdf_sub_prod`, `antitoneOn_eventCdf_sub_prod`), and the scale
is the book's `(4F(1 − F)f/g)^{1/3}`. The measures are outer measures: no measurability of `F̂ₙ`
is claimed.

**Non-vacuity**: `tendsto_measure_gcmEstimator_lt_chernoff_general_uniform`. -/
theorem tendsto_measure_gcmEstimator_lt_chernoff_general [IsProbabilityMeasure Q]
    (hA : MeasurableSet A) (hT : Measurable T) {t g F0 κ : ℝ}
    (hG : HasDerivAt (timeCdf Q T) g t) (hg : 0 < g) (hκ : 0 < κ)
    (hexp : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ u, |u| < δ →
      |F0 * (timeCdf Q T (t + u) - timeCdf Q T t) - (eventCdf Q A T (t + u) - eventCdf Q A T t) +
        κ / 2 * u ^ 2| ≤ ε * u ^ 2)
    (hmono : MonotoneOn (fun s => eventCdf Q A T s - F0 * timeCdf Q T s) (Ici t))
    (hanti : AntitoneOn (fun s => eventCdf Q A T s - F0 * timeCdf Q T s) (Iic t)) (x : ℝ)
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} {Z : ℝ → Ω'' → ℝ}
    (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P'')
    (hZc : ∀ᵐ ω ∂P'', Continuous fun h => Z h ω) {gg : Ω'' → ℝ} (hgm : Measurable gg)
    (hmin' : ∀ᵐ ω ∂P'', ∀ h, Z (gg ω) ω + gg ω ^ 2 ≤ Z h ω + h ^ 2) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => Q)
        {y | (n : ℝ) ^ (1 / 3 : ℝ) * (gcmEstimator A T y t - F0) < x}) atTop
      (𝓝 (P'' {ω | (4 * F0 * (1 - F0) * κ / g ^ 2) ^ (1 / 3 : ℝ) * gg ω < x})) := by
  classical
  obtain ⟨hF0, hF1⟩ := pos_lt_one_of_expansion hA hT hκ hexp
  have hG0 := timeCdf_pos_of_hasDerivAt hG hg
  have hmaxs : ∀ (n : ℕ) (y : Fin n → 𝒳) s,
      (n : ℝ)⁻¹ * ∑ i, statusCrit A T (F0 + x / (n : ℝ) ^ (1 / 3 : ℝ)) s (y i) ≤
      (n : ℝ)⁻¹ * ∑ i, statusCrit A T (F0 + x / (n : ℝ) ^ (1 / 3 : ℝ))
        (statusArgminAt A T y (F0 + x / (n : ℝ) ^ (1 / 3 : ℝ)) t) (y i) := by
    intro n y s
    rw [sum_statusCrit_eq, sum_statusCrit_eq]
    have := statusArgminAt_le (A := A) (T := T) y (F0 + x / (n : ℝ) ^ (1 / 3 : ℝ)) t s
    linarith
  have hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => Q)
      {y | ∃ s ∈ (univ : Set ℝ), (n : ℝ)⁻¹ * ∑ i, statusCrit A T
          (F0 + x / (n : ℝ) ^ (1 / 3 : ℝ))
          (statusArgminAt A T y (F0 + x / (n : ℝ) ^ (1 / 3 : ℝ)) t) (y i) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, statusCrit A T (F0 + x / (n : ℝ) ^ (1 / 3 : ℝ)) s (y i)}) atTop
        (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr fun n => ?_
    symm
    refine measure_mono_null (fun y hy => ?_) measure_empty
    obtain ⟨s, -, hlt⟩ := hy
    have h1 := hmaxs n y s
    have h2 : 0 ≤ ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by positivity
    exact absurd hlt (not_lt.2 (by linarith))
  obtain ⟨Ω', m', P', W, hl, hP', hWc, hW, hlm, hmax, hw⟩ :=
    weakConv_currentStatusArgmax_of_monotoneOn hA hT hG hg hκ hexp hmono hanti x univ_mem
      (Eventually.of_forall fun n y => mem_univ _) hnear
  have hv : 0 < F0 * (1 - F0) * g := mul_pos (mul_pos hF0 (sub_pos.2 hF1)) hg
  -- no atom at `0`
  have h0 : P' {ω | hl ω = 0} = 0 := by
    refine BrownianArgmax.measure_argmax_eq_zero hv hW
      (q := fun h => x * g * h - κ / 2 * h ^ 2) (m := 0) (C := |x * g| + κ / 2) one_pos
      (fun h hh => ?_) (ae_of_all _ fun ω => (hWc ω).continuousAt) hmax
    have h2 : h ^ 2 ≤ h := by nlinarith [hh.1, hh.2]
    have h3 : -|x * g| * h ≤ x * g * h := mul_le_mul_of_nonneg_right (neg_abs_le _) hh.1.le
    have h4 : κ / 2 * h ^ 2 ≤ κ / 2 * h := mul_le_mul_of_nonneg_left h2 (by positivity)
    simp only [zero_add]
    linarith
  have hL : IsProbabilityMeasure (P'.map hl) :=
    (Measure.isProbabilityMeasure_map_iff hlm.aemeasurable).2 inferInstance
  have hsing : (P'.map hl) {0} = 0 := by
    rw [Measure.map_apply hlm (measurableSet_singleton 0)]
    exact h0
  have hlim := hw.tendsto_measure_ge_of_measure_singleton_eq_zero hsing
  -- the event that no observation time is `≤ t`
  set N : ∀ n : ℕ, Set (Fin n → 𝒳) := fun n => {y | ∀ i, t < T (y i)} with hNdef
  have hN : Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => Q) (N n)) atTop (𝓝 0) := by
    have hlt : Q (T ⁻¹' Ioi t) < 1 := by
      rw [← compl_Iic, preimage_compl, ← ofReal_measureReal,
        probReal_compl_eq_one_sub (hT measurableSet_Iic), ENNReal.ofReal_lt_one]
      simp only [timeCdf] at hG0
      linarith
    refine (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt).congr fun n => ?_
    have e : N n = univ.pi fun _ : Fin n => T ⁻¹' Ioi t := by
      ext y; simp [hNdef]
    rw [e, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- the switching relation, off `N`
  have hEH : ∀ (n : ℕ) (y : Fin n → 𝒳), y ∉ N n →
      ((n : ℝ) ^ (1 / 3 : ℝ) * (gcmEstimator A T y t - F0) < x ↔
      0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) •
        (statusArgminAt A T y (F0 + x / (n : ℝ) ^ (1 / 3 : ℝ)) t - t)) := by
    intro n y hy
    simp only [hNdef, mem_ofPred_eq, not_forall, not_lt] at hy
    obtain ⟨i, hi⟩ := hy
    have hr := rpow_one_third_pos i.pos
    have hGt : 0 < empTimeCdf T y t := by
      rw [← empTimeCdf_statusBase (T := T) y]
      exact empTimeCdf_lt y ((statusBase_lt y i).trans_le hi).le (statusBase_lt y i) hi
    have hsw := gcmEstimator_lt_iff_le_statusArgminAt (A := A) y
      (F0 + x / (n : ℝ) ^ (1 / 3 : ℝ)) hGt
    rw [smul_eq_mul]
    constructor
    · intro h
      have h1 : gcmEstimator A T y t - F0 < x / (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [lt_div_iff₀ hr]; linarith
      exact mul_nonneg hr.le (sub_nonneg.2 (hsw.1 (by linarith)))
    · intro h
      have h1 : t ≤ statusArgminAt A T y (F0 + x / (n : ℝ) ^ (1 / 3 : ℝ)) t := by
        by_contra hc
        push Not at hc
        have := mul_neg_of_pos_of_neg hr (sub_neg.2 hc)
        linarith
      have h2 : gcmEstimator A T y t - F0 < x / (n : ℝ) ^ (1 / 3 : ℝ) := by
        have := hsw.2 h1; linarith
      rw [lt_div_iff₀ hr] at h2
      linarith
  -- squeeze
  have hlim' : Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => Q)
      {y | (n : ℝ) ^ (1 / 3 : ℝ) * (gcmEstimator A T y t - F0) < x}) atTop
      (𝓝 ((P'.map hl) (Ioi 0))) := by
    have hlow := ENNReal.Tendsto.sub hlim hN (Or.inr ENNReal.zero_ne_top)
    have hup := hlim.add hN
    rw [tsub_zero] at hlow
    rw [add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun n => ?_) (fun n => ?_)
    · refine tsub_le_iff_right.2 ((measure_mono fun y hy => ?_).trans (measure_union_le _ _))
      by_cases hyN : y ∈ N n
      · exact Or.inr hyN
      · exact Or.inl ((hEH n y hyN).2 hy)
    · refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
      by_cases hyN : y ∈ N n
      · exact Or.inr hyN
      · exact Or.inl ((hEH n y hyN).1 hy)
  -- identify the limit through Problem 3.2.5 and the reflection `h ↦ −ℤ(−h)`
  have hZ' := isCenteredGaussianProcess_neg_comp_neg hZ
  have hZ'c : ∀ᵐ ω ∂P'', Continuous fun h => -Z (-h) ω := by
    filter_upwards [hZc] with ω hc
    exact (hc.comp continuous_neg).neg
  have hlaw := BrownianArgmax.map_argmax_eq_map_rescale (v := F0 * (1 - F0) * g) hv hW
    (ae_of_all _ hWc) hZ' hZ'c (a := 1) (b := κ / 2) (c := -(x * g)) one_pos (by positivity)
    hlm (by
      filter_upwards [hmax] with ω hω h
      have := hω h
      linarith) hgm.neg (by
      filter_upwards [hmin'] with ω hω h
      have := hω (-h)
      simp only [Pi.neg_apply, neg_neg]
      nlinarith)
  have hc := rpow_two_thirds_mul_div_eq hF0 hF1 hκ hg
  set σ := (1 * √(F0 * (1 - F0) * g) / (κ / 2)) ^ (2 / 3 : ℝ) with hσ
  have hr : 0 < κ / g := div_pos hκ hg
  have hφ : Measurable fun ω => σ * (-gg) ω - -(x * g) / (2 * (κ / 2)) :=
    (measurable_const.mul hgm.neg).sub_const _
  have hlimeq : (P'.map hl) (Ioi 0) =
      P'' {ω | (4 * F0 * (1 - F0) * κ / g ^ 2) ^ (1 / 3 : ℝ) * gg ω < x} := by
    rw [hlaw, Measure.map_apply hφ measurableSet_Ioi]
    congr 1
    ext ω
    simp only [mem_preimage, mem_Ioi, mem_ofPred_eq, Pi.neg_apply]
    rw [← hc]
    have e : -(x * g) / (2 * (κ / 2)) = -(x / (κ / g)) := by field_simp
    rw [e]
    constructor
    · intro h
      have h1 : σ * gg ω < x / (κ / g) := by linarith
      rw [lt_div_iff₀ hr] at h1
      linarith
    · intro h
      have h1 : σ * gg ω < x / (κ / g) := by rw [lt_div_iff₀ hr]; linarith
      linarith
  rw [← hlimeq]
  exact hlim'

/-- **Non-vacuity of `tendsto_measure_gcmEstimator_lt_chernoff_general`**: for `X` and `T`
independent and uniform on `[0, 1]`, `A = {X ≤ T}`, at `t = 1/2` (`F₀ = 1/2`, `g = 1`, `κ = 1`,
so the scale is `(4 · ½ · ½ · 1/1²)^{1/3} = 1`), every hypothesis of the general theorem is
discharged, and for every `x` there are a standard two-sided Brownian motion `ℤ` and a measurable
point of minimum `ĝ` of `ℤ(h) + h²` with `P(n^{1/3}(F̂ₙ(1/2) − 1/2) < x) → P(ĝ < x)`. -/
theorem tendsto_measure_gcmEstimator_lt_chernoff_general_uniform (x : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P'' : Measure Ω) (Z : ℝ → Ω → ℝ) (gg : Ω → ℝ),
      IsProbabilityMeasure P'' ∧ IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P'' ∧
      (∀ ω, Continuous fun h => Z h ω) ∧ Measurable gg ∧
      (∀ᵐ ω ∂P'', ∀ h, Z (gg ω) ω + gg ω ^ 2 ≤ Z h ω + h ^ 2) ∧
      Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n =>
          (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))
          {y | (n : ℝ) ^ (1 / 3 : ℝ) *
            (gcmEstimator {z : ℝ × ℝ | z.1 ≤ z.2} Prod.snd y (1 / 2) - 1 / 2) < x}) atTop
        (𝓝 (P'' {ω | gg ω < x})) := by
  have := isProbabilityMeasure_uniformIcc
  obtain ⟨Ω, m, P'', Z, gg, hP'', hZ, hZc, hgm, hmax⟩ := BrownianArgmax.exists_chernoff
  have hmin' : ∀ᵐ ω ∂P'', ∀ h, -Z (-(-gg ω)) ω + (-gg ω) ^ 2 ≤ -Z (-h) ω + h ^ 2 := by
    filter_upwards [hmax] with ω hω h
    have := hω (-h)
    rw [neg_neg]
    nlinarith
  refine ⟨Ω, m, P'', fun h ω => -Z (-h) ω, fun ω => -gg ω, hP'',
    isCenteredGaussianProcess_neg_comp_neg hZ, fun ω => ((hZc ω).comp continuous_neg).neg,
    hgm.neg, hmin', ?_⟩
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  have hd := hasDerivAt_uniformIcc_real_Iic (t := 1 / 2) (by norm_num) (by norm_num)
  have hF : μ.real (Iic (1 / 2)) = 1 / 2 := uniformIcc_real_Iic (by norm_num) (by norm_num)
  have hG : HasDerivAt (timeCdf (μ.prod μ) Prod.snd) 1 (1 / 2) := by
    have e : timeCdf (μ.prod μ) Prod.snd = fun s => μ.real (Iic s) :=
      funext (timeCdf_prod_snd μ μ)
    rw [e]; exact hd
  have h := tendsto_measure_gcmEstimator_lt_chernoff_general
    (measurableSet_le measurable_fst measurable_snd) measurable_snd hG one_pos
    (mul_pos one_pos one_pos) (expansion_prod hd hd) (monotoneOn_eventCdf_sub_prod μ μ _)
    (antitoneOn_eventCdf_sub_prod μ μ _) x (isCenteredGaussianProcess_neg_comp_neg hZ)
    (ae_of_all _ fun ω => ((hZc ω).comp continuous_neg).neg) (gg := fun ω => -gg ω)
    (hgm.neg : Measurable fun ω => -gg ω) hmin'
  have e : (4 * (1 / 2 : ℝ) * (1 - 1 / 2) * (1 * 1) / 1 ^ 2) ^ (1 / 3 : ℝ) = 1 := by
    norm_num
  rw [hF, e] at h
  simpa only [one_mul] using h

end GeneralLimit

end CurrentStatus

end EmpiricalProcess
