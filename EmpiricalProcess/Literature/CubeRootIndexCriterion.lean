/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiCrit

/-!
# Cattaneo, Jansson and Nagasawa (2020), Sections 4.1–4.3: Hessian and identification

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Sections 4.1–4.3 (pp. 2211–2213), and its
Supplemental Material, Sections A.2–A.4 (Conditions MS, PMS, CMS and Corollaries MS, PMS, CMS,
pp. 14–24; Corollary CMS is stated on p. 22 and proved on pp. 22–24).

The three maximum score criteria of Sections 4.1–4.3 are single-index indicator criteria

`m(z, θ) = w(z) 1(x₁ + ⟪x₂, θ⟫ ≥ 0)` (`indexCrit`),

with `w = 2y − 1` (maximum score, Section 4.1), `w = y = Y₂ − Y₁` (panel maximum score,
Section 4.2) and `w = y Kₙ(w)` (conditional maximum score at a fixed bandwidth, Section 4.3).
If `κ(v, t) = E[w | x₁ = t, x₂ = v] f_{x₁|x₂}(t | v)` is a "signed conditional density"
(`HasSignedIndexDensity`), the population criterion is

`M(θ) = E m(z, θ) = E ∫_{−⟪x₂, θ⟫}^∞ κ(x₂, t) dt` (`integral_indexCrit_eq`, `indexTail`),

and its derivatives and its maximizer are governed by `κ` near the index `t₀(v) = −⟪v, θ₀⟫`.

## Main declarations

* `indexTail`, `indexGrad`, `indexHess`, `indexCrit`, `HasSignedIndexDensity`.
* `hasDerivAt_integral_Ioi_neg`: `a ↦ ∫_{−a}^∞ g` has derivative `g(−a)` (FTC).
* `hasFDerivAt_integral_indexTail`, `hasFDerivAt_indexGrad`, `continuousAt_indexHess`: `M` is
  twice differentiable near `θ₀` with
  `DM(θ)h = E[κ(x₂, −⟪x₂, θ⟫)⟪x₂, h⟫]`, `D²M(θ)(h, k) = −E[∂ₜκ(x₂, −⟪x₂, θ⟫)⟪x₂, h⟫⟪x₂, k⟫]`
  (`indexHess_apply`), and `D²M` continuous at `θ₀`.
* `indexHess_apply`: **the Hessian formula** `H₀ = −D²M(θ₀) = E[ψ(x₂) x₂x₂′]`,
  `ψ(v) = ∂ₜκ(v, −⟪v, θ₀⟫)`: for the maximum score criterion this is the representation
  `H_MS = E[η_MS(x₂) x₂x₂′]` of Corollary MS (Supplemental Material, p. 15), and likewise `H_PMS`
  (p. 21) and the Hessian of `Mₙ` in Corollary CMS (stated on p. 22; the representation of
  `∂²Mₙ` is in its proof, p. 23).
* `hasDerivAt_twoMul_sub_one_mul`: if `κ = (2p − 1)f` with `p(t₀) = 1/2` then
  `∂ₜκ(t₀) = 2p′(t₀)f(t₀)`, the form `η_MS = 2 f_{u|x₁x₂}(0 | ·) f_{x₁|x₂}(−⟪x₂, θ₀⟫ | x₂)`.
* `indexHess_neg_of_pos`: `H₀` is positive definite if `ψ > 0` and the law of `x₂` is not
  concentrated on a hyperplane (Condition MS (ii), (iv)).
* `exists_strict_sign_of_hasDerivAt`, `ae_strict_sign_of_pos`: the strict sign condition from
  `ψ > 0` and the weak sign condition.
* `integral_indexTail_le`, `integral_indexTail_lt`: **identification**: if `κ(v, ·)` has the sign
  of `t − t₀(v)`, then `θ₀` maximizes `M`; if the sign is strict near `t₀(v)` and the law of `x₂`
  is not concentrated on the hyperplane `⟪v, θ − θ₀⟫ = 0`, then `M(θ) < M(θ₀)`.
* `half_le_measureReal_Ici_neg`, `measureReal_Ici_neg_le_half`, and their strict forms: the sign
  condition from `Median(u | x) = 0`: if `y = 1(x₁ + ⟪x₂, θ₀⟫ + u ≥ 0)` and the conditional law
  `ν` of `u` has median zero, then `P(y = 1 | x) = ν[−(x₁ + ⟪x₂, θ₀⟫), ∞)` is `≥ 1/2` exactly
  when the index is `≥ 0` (Manski (1985)); `signedDensity_sign_of_median` packages this for
  `κ = (2p − 1)f`.
* `integral_indexCrit_eq`, `msCritVec_eq_indexCrit`: the representation of `M` and the maximum
  score instance.

## Deviations and scope

* The paper's Conditions MS (iv), PMS (iv) and CMS (iv) *assume* the smoothness of the population
  criterion and the positive definiteness of `H`. Here smoothness is derived from a bounded signed
  conditional density that is differentiable in `t` on a band around `t₀(v)`, with a bounded
  derivative `κ'` that is continuous at `t₀(v)`, and `E‖x₂‖² < ∞` (`IndexRegular`). This is an
  alternative primitive replacement for Condition MS (iv), neither weaker nor stronger than the
  paper's conditions (Condition MS (i)–(ii) ask for `S_F ≥ 1` derivatives of the conditional
  distribution functions, which by themselves give neither the band condition nor the
  smoothness of `M_MS`). Positive definiteness can be assumed directly for `indexHess` or
  derived from `ψ > 0` and a support condition (`indexHess_neg_of_pos`).
* Identification (stated without proof for maximum score on p. 16, from Manski (1987) for panel
  maximum score, and from Honoré and Kyriazidou (2000, Lemmas 6–7) for conditional maximum
  score) is proved from the sign condition on `κ`; the sign condition itself is derived from
  `Median(u | x) = 0` for the binary response model of Section 4.1. For Sections 4.2–4.3 the
  sign condition is the content of the cited identification results (the conditional median of
  `y` given `x` and `y ≠ 0` has the sign of the index) and is not derived here.
* `cmsKernelHess` has a consistency theorem for triangular weights with a stable signed
  conditional density, and an independent localization example
  (`tendstoOuterProb_cmsKernelHess_cmsExample_of_rate`). `H̃ₙ^PMS` is `pmsKernelHess`
  (`EmpiricalProcess.Literature.CubeRootPanelMaxScoreKernelHessian`). Condition CRA
  and Theorem 1 for Section 4.2 are in `EmpiricalProcess.Literature.CubeRootPanelMaxScore`, and
  display (9) for Section 4.3 in `EmpiricalProcess.Literature.CubeRootCondMaxScore`. Lemma MS (i)
  (consistency of `H̃ₙ^MS`), under a bandwidth condition stronger than the paper's, is
  `tendstoOuterProb_msKernelHess` (`EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessian`).

## Non-vacuity

`indexRegular_msVecExample` and `weakConv_msVecExample_argmax_of_signedDensity`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiHessian`) verify every hypothesis of the
derivative, Hessian, positive-definiteness and identification results for a concrete law with
`d = 2`, where `κ(v, t) = (2t − 1) 1(0 ≤ t ≤ 1)` and `H₀ = I`. The hypotheses of the median
lemmas hold for the uniform law on `[−1/2, 1/2]`, the error law of that model.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### One-dimensional facts -/

section OneDim

/-- **FTC for upper tails**: if `g` is integrable and continuous at `−a`, then
`a ↦ ∫_{−a}^∞ g` has derivative `g(−a)` at `a`. -/
theorem hasDerivAt_integral_Ioi_neg {g : ℝ → ℝ} (hg : Integrable g) {a : ℝ}
    (hc : ContinuousAt g (-a)) :
    HasDerivAt (fun b => ∫ t in Ioi (-b), g t) (g (-a)) a := by
  have hrepr : (fun b => ∫ t in Ioi (-b), g t) =
      fun b => (∫ t in (-b)..(-a), g t) + ∫ t in Ioi (-a), g t := by
    funext b
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' hg.integrableOn hg.integrableOn]
    ring
  rw [hrepr]
  have h1 : HasDerivAt (fun u => ∫ t in u..(-a), g t) (-g (-a)) (-a) :=
    intervalIntegral.integral_hasDerivAt_left hg.intervalIntegrable
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hc
  have h2 : HasDerivAt (fun b => ∫ t in (-b)..(-a), g t) (g (-a)) a := by
    have := h1.comp a (hasDerivAt_neg a)
    simpa [Function.comp_def] using this
  exact h2.add_const _

/-- If `g ≤ 0` below `t₀` and `g ≥ 0` above `t₀`, then `∫_x^{t₀} g ≤ 0` for every `x`. -/
theorem intervalIntegral_le_zero_of_sign {g : ℝ → ℝ} {t0 : ℝ}
    (hneg : ∀ t, t < t0 → g t ≤ 0) (hpos : ∀ t, t0 < t → 0 ≤ g t) (x : ℝ) :
    ∫ t in x..t0, g t ≤ 0 := by
  rcases le_or_gt x t0 with hx | hx
  · rw [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonpos measurableSet_Ioo fun t ht => hneg t ht.2
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx.le,
      integral_Ioc_eq_integral_Ioo, neg_nonpos]
    exact setIntegral_nonneg measurableSet_Ioo fun t ht => hpos t ht.1

/-- If moreover `g < 0` on `(t₀ − ρ, t₀)` and `g > 0` on `(t₀, t₀ + ρ)`, then `∫_x^{t₀} g < 0`
for every `x ≠ t₀`. -/
theorem intervalIntegral_lt_zero_of_sign {g : ℝ → ℝ} (hg : Integrable g) {t0 ρ : ℝ}
    (hρ : 0 < ρ) (hneg : ∀ t, t < t0 → g t ≤ 0) (hpos : ∀ t, t0 < t → 0 ≤ g t)
    (hneg' : ∀ t ∈ Ioo (t0 - ρ) t0, g t < 0) (hpos' : ∀ t ∈ Ioo t0 (t0 + ρ), 0 < g t)
    {x : ℝ} (hx : x ≠ t0) : ∫ t in x..t0, g t < 0 := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · set c := max x (t0 - ρ) with hcdef
    have hct : c < t0 := max_lt hx (by linarith)
    have hxc : x ≤ c := le_max_left _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hg.intervalIntegrable
      hg.intervalIntegrable]
    have h1 : ∫ t in x..c, g t ≤ 0 := by
      rw [intervalIntegral.integral_of_le hxc, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonpos measurableSet_Ioo fun t ht => hneg t (ht.2.trans hct)
    have h2 : 0 < ∫ t in c..t0, -g t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on hg.neg.intervalIntegrable
        (fun t ht => ?_) hct
      have : t ∈ Ioo (t0 - ρ) t0 := ⟨lt_of_le_of_lt (le_max_right _ _) ht.1, ht.2⟩
      linarith [hneg' t this]
    rw [intervalIntegral.integral_neg] at h2
    linarith
  · set c := min x (t0 + ρ) with hcdef
    have hct : t0 < c := lt_min hx (by linarith)
    have hxc : c ≤ x := min_le_left _ _
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_add_adjacent_intervals
      (b := c) hg.intervalIntegrable hg.intervalIntegrable]
    have h1 : 0 ≤ ∫ t in c..x, g t := by
      rw [intervalIntegral.integral_of_le hxc, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo fun t ht => hpos t (hct.trans ht.1)
    have h2 : 0 < ∫ t in t0..c, g t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on hg.intervalIntegrable
        (fun t ht => hpos' t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩) hct
    linarith

/-- **The product rule at a median point**: if `p(t₀) = 1/2`, then the derivative of
`(2p − 1)f` at `t₀` is `2p′(t₀)f(t₀)`. With `p(t) = P(y = 1 | x₁ = t, x₂)` and `f` the conditional
density of `x₁`, this is the identity `η_MS(x₂) = 2 f_{u|x₁x₂}(0 | ·) f_{x₁|x₂}(−⟪x₂, θ₀⟫ | x₂)`
of Corollary MS (Supplemental Material, p. 15), with `p′(t₀) = f_{u|x₁x₂}(0 | ·)`. -/
theorem hasDerivAt_twoMul_sub_one_mul {p f : ℝ → ℝ} {p' f' t0 : ℝ} (hp : HasDerivAt p p' t0)
    (hf : HasDerivAt f f' t0) (hhalf : p t0 = 1 / 2) :
    HasDerivAt (fun t => (2 * p t - 1) * f t) (2 * p' * f t0) t0 := by
  have h := ((hp.const_mul 2).sub_const 1).mul hf
  convert h using 1
  rw [hhalf]
  ring

/-- **Strict sign from a positive derivative**: if `g ≤ 0` below `t₀`, `g ≥ 0` above `t₀`, and
`g` has a positive derivative at `t₀`, then `g < 0` on `(t₀ − ρ, t₀)` and `g > 0` on
`(t₀, t₀ + ρ)` for some `ρ > 0`. -/
theorem exists_strict_sign_of_hasDerivAt {g : ℝ → ℝ} {g' t0 : ℝ} (hd : HasDerivAt g g' t0)
    (hg' : 0 < g') (hneg : ∀ t, t < t0 → g t ≤ 0) (hpos : ∀ t, t0 < t → 0 ≤ g t) :
    ∃ ρ > 0, (∀ t ∈ Ioo (t0 - ρ) t0, g t < 0) ∧ (∀ t ∈ Ioo t0 (t0 + ρ), 0 < g t) := by
  have hc := hd.continuousAt
  have h0le : g t0 ≤ 0 :=
    le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t0)))
      (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Iio t0) => hneg t ht)
  have h0ge : 0 ≤ g t0 :=
    ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t0)))
      (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Ioi t0) => hpos t ht)
  have h0 : g t0 = 0 := le_antisymm h0le h0ge
  have hs := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hg')
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hs)
  refine ⟨ρ, hρ, fun t ht => ?_, fun t ht => ?_⟩
  · have hdist : dist t t0 < ρ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have h := hball hdist (ne_of_lt ht.2)
    rw [slope_def_field, h0, sub_zero] at h
    exact ((div_pos_iff.1 h).resolve_left fun h' => by linarith [h'.2, ht.2]).1
  · have hdist : dist t t0 < ρ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have h := hball hdist (ne_of_gt ht.1)
    rw [slope_def_field, h0, sub_zero] at h
    exact ((div_pos_iff.1 h).resolve_right fun h' => by linarith [h'.2, ht.1]).1

end OneDim

/-! ### The median condition -/

section Median

/-- **Median zero gives `P(u ≥ −a) ≥ 1/2` for `a ≥ 0`**: if `ν(u < 0) ≤ 1/2`, then
`ν[−a, ∞) ≥ 1/2` for every `a ≥ 0`. With `a = x₁ + ⟪x₂, θ₀⟫` and `ν` the conditional law of `u`
given `x`, `P(y = 1 | x) ≥ 1/2` when the index is nonnegative (Section 4.1, p. 2211). -/
theorem half_le_measureReal_Ici_neg (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmed : ν.real (Iio 0) ≤ 1 / 2) {a : ℝ} (ha : 0 ≤ a) : 1 / 2 ≤ ν.real (Ici (-a)) := by
  have h1 : ν.real (Ici 0) = 1 - ν.real (Iio 0) := by
    rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  have h2 : ν.real (Ici 0) ≤ ν.real (Ici (-a)) :=
    measureReal_mono (Ici_subset_Ici.2 (by linarith))
  linarith

/-- **Median zero gives `P(u ≥ −a) ≤ 1/2` for `a < 0`**: if `ν(u ≤ 0) ≥ 1/2`, then
`ν[−a, ∞) ≤ 1/2` for every `a < 0`. -/
theorem measureReal_Ici_neg_le_half (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmed : 1 / 2 ≤ ν.real (Iic 0)) {a : ℝ} (ha : a < 0) : ν.real (Ici (-a)) ≤ 1 / 2 := by
  have h1 : ν.real (Ioi 0) = 1 - ν.real (Iic 0) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  have h2 : ν.real (Ici (-a)) ≤ ν.real (Ioi 0) :=
    measureReal_mono (Ici_subset_Ioi.2 (by linarith))
  linarith

/-- The strict form of `half_le_measureReal_Ici_neg`: if moreover `ν(−a, 0) > 0` (`a > 0`), then
`ν[−a, ∞) > 1/2`. -/
theorem half_lt_measureReal_Ici_neg (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmed : ν.real (Iio 0) ≤ 1 / 2) {a : ℝ} (hpos : 0 < ν.real (Ioo (-a) 0)) :
    1 / 2 < ν.real (Ici (-a)) := by
  have h1 : ν.real (Ici 0) = 1 - ν.real (Iio 0) := by
    rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  have hdisj : Disjoint (Ioo (-a) 0) (Ici 0) :=
    Set.disjoint_left.2 fun t ht ht' => absurd ht.2 (not_lt.2 ht')
  have h2 : ν.real (Ioo (-a) 0 ∪ Ici 0) = ν.real (Ioo (-a) 0) + ν.real (Ici 0) :=
    measureReal_union hdisj measurableSet_Ici
  have h3 : ν.real (Ioo (-a) 0 ∪ Ici 0) ≤ ν.real (Ici (-a)) :=
    measureReal_mono (union_subset (fun t ht => le_of_lt ht.1) fun t ht => by
      rcases lt_or_ge (-a) 0 with h | h
      · exact h.le.trans ht
      · exact absurd hpos (by rw [Ioo_eq_empty (not_lt.2 h)]; simp))
  linarith

/-- The strict form of `measureReal_Ici_neg_le_half`: if moreover `ν(0, −a) > 0` (`a < 0`),
then `ν[−a, ∞) < 1/2`. -/
theorem measureReal_Ici_neg_lt_half (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmed : 1 / 2 ≤ ν.real (Iic 0)) {a : ℝ} (hpos : 0 < ν.real (Ioo 0 (-a))) :
    ν.real (Ici (-a)) < 1 / 2 := by
  have h1 : ν.real (Ioi 0) = 1 - ν.real (Iic 0) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  have hdisj : Disjoint (Ioo 0 (-a)) (Ici (-a)) :=
    Set.disjoint_left.2 fun t ht ht' => absurd ht.2 (not_lt.2 ht')
  have h2 : ν.real (Ioo 0 (-a) ∪ Ici (-a)) = ν.real (Ioo 0 (-a)) + ν.real (Ici (-a)) :=
    measureReal_union hdisj measurableSet_Ici
  have hlt : 0 < -a := by
    by_contra h
    exact absurd hpos (by rw [Ioo_eq_empty (by linarith)]; simp)
  have h3 : ν.real (Ioo 0 (-a) ∪ Ici (-a)) ≤ ν.real (Ioi 0) :=
    measureReal_mono (union_subset (fun t ht => ht.1) fun t ht => lt_of_lt_of_le hlt ht)
  linarith

/-- **The sign condition from `Median(u | x) = 0`**: in the binary response model
`y = 1(x₁ + ⟪x₂, θ₀⟫ + u ≥ 0)` (Section 4.1, p. 2211), let `ν(v, t)` be the conditional law of `u`
given `x₂ = v`, `x₁ = t`, with median zero, and `f(v, ·) ≥ 0` the conditional density of `x₁`.
Then `κ(v, t) = (2P(y = 1 | x) − 1) f(v, t) = (2ν(v, t)[−(t + ⟪v, θ₀⟫), ∞) − 1) f(v, t)` is
`≤ 0` below `t₀(v) = −⟪v, θ₀⟫` and `≥ 0` above it; and, where `f > 0` and `ν(v, t)` charges every
neighbourhood of `0` on each side, it is strictly so. -/
theorem signedDensity_sign_of_median {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : E → ℝ → Measure ℝ) [∀ v t, IsProbabilityMeasure (ν v t)] (f : E → ℝ → ℝ) (θ0 v : E)
    (hf0 : ∀ t, 0 ≤ f v t)
    (hmed : ∀ t, (ν v t).real (Iio 0) ≤ 1 / 2 ∧ 1 / 2 ≤ (ν v t).real (Iic 0)) :
    (∀ t, t < -⟪v, θ0⟫ →
      (2 * (ν v t).real (Ici (-(t + ⟪v, θ0⟫))) - 1) * f v t ≤ 0) ∧
    (∀ t, -⟪v, θ0⟫ < t →
      0 ≤ (2 * (ν v t).real (Ici (-(t + ⟪v, θ0⟫))) - 1) * f v t) ∧
    (∀ t, t < -⟪v, θ0⟫ → 0 < f v t → 0 < (ν v t).real (Ioo 0 (-(t + ⟪v, θ0⟫))) →
      (2 * (ν v t).real (Ici (-(t + ⟪v, θ0⟫))) - 1) * f v t < 0) ∧
    (∀ t, -⟪v, θ0⟫ < t → 0 < f v t → 0 < (ν v t).real (Ioo (-(t + ⟪v, θ0⟫)) 0) →
      0 < (2 * (ν v t).real (Ici (-(t + ⟪v, θ0⟫))) - 1) * f v t) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht hft hν => ?_, fun t ht hft hν => ?_⟩
  · have := measureReal_Ici_neg_le_half (ν v t) (hmed t).2 (a := t + ⟪v, θ0⟫) (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hf0 t)
  · have := half_le_measureReal_Ici_neg (ν v t) (hmed t).1 (a := t + ⟪v, θ0⟫) (by linarith)
    exact mul_nonneg (by linarith) (hf0 t)
  · have := measureReal_Ici_neg_lt_half (ν v t) (hmed t).2 hν
    exact mul_neg_of_neg_of_pos (by linarith) hft
  · have := half_lt_measureReal_Ici_neg (ν v t) (hmed t).1 hν
    exact mul_pos (by linarith) hft

end Median

/-! ### The population criterion and its derivatives -/

section Population

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The upper tail `∫_{−a}^∞ κ(v, t) dt`; `M(θ) = E indexTail κ x₂ ⟪x₂, θ⟫`. -/
noncomputable def indexTail (κ : E → ℝ → ℝ) (v : E) (a : ℝ) : ℝ := ∫ t in Ioi (-a), κ v t

/-- The gradient `DM(θ) = E[κ(x₂, −⟪x₂, θ⟫) ⟪x₂, ·⟫]`. -/
noncomputable def indexGrad [MeasurableSpace E] (Q : Measure E) (κ : E → ℝ → ℝ) (θ : E) :
    E →L[ℝ] ℝ :=
  ∫ v, κ v (-⟪v, θ⟫) • innerSL ℝ v ∂Q

/-- The rank-one form `h, k ↦ ⟪v, h⟫⟪v, k⟫`. -/
noncomputable def innerRankOne (v : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ v).smulRight (innerSL ℝ v)

/-- The Hessian `D²M(θ) = −E[∂ₜκ(x₂, −⟪x₂, θ⟫) ⟪x₂, ·⟫⟪x₂, ·⟫]`. -/
noncomputable def indexHess [MeasurableSpace E] (Q : Measure E) (κ' : E → ℝ → ℝ) (θ : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ∫ v, (-κ' v (-⟪v, θ⟫)) • innerRankOne v ∂Q

theorem innerRankOne_apply (v h k : E) : innerRankOne v h k = ⟪v, h⟫ * ⟪v, k⟫ := by
  simp [innerRankOne, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

theorem norm_innerRankOne (v : E) : ‖innerRankOne v‖ = ‖v‖ ^ 2 := by
  rw [innerRankOne, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, sq]

theorem continuous_innerRankOne : Continuous (innerRankOne (E := E)) := by
  have h : innerRankOne (E := E) = fun v =>
      ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) (innerSL ℝ v) (innerSL ℝ v) := by
    funext v; rfl
  rw [h]
  exact (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).continuous₂.comp
    ((innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ).continuous.prodMk
      (innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ).continuous)

/-- `|∫_{−a}^∞ g| ≤ ∫ |g|` for integrable `g`. -/
theorem abs_integral_Ioi_le {g : ℝ → ℝ} (hg : Integrable g) (x : ℝ) :
    |∫ t in Ioi x, g t| ≤ ∫ t, |g t| := by
  refine (abs_integral_le_integral_abs).trans ?_
  exact setIntegral_le_integral hg.abs (Eventually.of_forall fun t => abs_nonneg _)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_norm_of_integrable_norm_sq {Q : Measure E} [IsFiniteMeasure Q]
    (h2 : Integrable (fun v => ‖v‖ ^ 2) Q) : Integrable (fun v => ‖v‖) Q := by
  refine Integrable.mono' ((integrable_const 1).add h2)
    (by fun_prop) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_norm]
  show ‖v‖ ≤ 1 + ‖v‖ ^ 2
  nlinarith [norm_nonneg v]

omit [FiniteDimensional ℝ E] in
theorem measurable_indexTail_inner {κ : E → ℝ → ℝ} (hκm : Measurable (Function.uncurry κ))
    (θ : E) : Measurable fun v => indexTail κ v ⟪v, θ⟫ := by
  set G : E × ℝ → ℝ := fun p => if -⟪p.1, θ⟫ < p.2 then κ p.1 p.2 else 0 with hGdef
  have hGm : Measurable G := by
    refine Measurable.ite ?_ hκm measurable_const
    exact measurableSet_lt (by fun_prop) measurable_snd
  have h := (hGm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  convert h using 1
  funext v
  simp only [indexTail, hGdef]
  rw [← integral_indicator measurableSet_Ioi]
  rfl

omit [FiniteDimensional ℝ E] in
theorem measurable_inner_neg_comp {κ : E → ℝ → ℝ} (hκm : Measurable (Function.uncurry κ))
    (θ : E) : Measurable fun v => κ v (-⟪v, θ⟫) :=
  hκm.comp (measurable_id.prodMk (by fun_prop))

/-- **Regularity of the signed conditional density near `t₀(v) = −⟪v, θ₀⟫`**: `κ` and `κ'` are
jointly measurable, `κ(v, ·)` is integrable with `E ∫|κ(x₂, t)| dt < ∞`, and on the band
`|t + ⟪v, θ₀⟫| < η‖v‖` (the values of `−⟪v, θ⟫` for `θ ∈ ball θ₀ η`), `κ(v, ·)` has derivative
`κ'(v, t)`, `|κ| ≤ B` and `|κ'| ≤ B'`; and `E‖x₂‖² < ∞`. Satisfied by the law of
`indexRegular_msVecExample`. -/
structure IndexRegular (Q : Measure E) (κ κ' : E → ℝ → ℝ) (θ0 : E) (η B B' : ℝ) : Prop where
  measurable : Measurable (Function.uncurry κ)
  measurable' : Measurable (Function.uncurry κ')
  integrable : ∀ᵐ v ∂Q, Integrable (κ v)
  integrable_abs : Integrable (fun v => ∫ t, |κ v t|) Q
  hasDerivAt : ∀ᵐ v ∂Q, ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ → HasDerivAt (κ v) (κ' v t) t
  bound : ∀ᵐ v ∂Q, ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ → |κ v t| ≤ B
  bound' : ∀ᵐ v ∂Q, ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ → |κ' v t| ≤ B'
  moment : Integrable (fun v => ‖v‖ ^ 2) Q

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem abs_add_inner_lt {θ0 θ v : E} {η : ℝ} (hθ : θ ∈ ball θ0 η) (hv : v ≠ 0) :
    |-⟪v, θ⟫ + ⟪v, θ0⟫| < η * ‖v‖ := by
  have h1 : -⟪v, θ⟫ + ⟪v, θ0⟫ = ⟪v, θ0 - θ⟫ := by rw [inner_sub_right]; ring
  rw [h1]
  calc |⟪v, θ0 - θ⟫| ≤ ‖v‖ * ‖θ0 - θ‖ := abs_real_inner_le_norm v _
    _ < ‖v‖ * η := by
        refine mul_lt_mul_of_pos_left ?_ (norm_pos_iff.2 hv)
        rw [← dist_eq_norm, dist_comm]; exact hθ
    _ = η * ‖v‖ := mul_comm _ _

variable {Q : Measure E} [IsFiniteMeasure Q] {κ κ' : E → ℝ → ℝ} {θ0 : E} {η B B' : ℝ}

omit [IsFiniteMeasure Q] [FiniteDimensional ℝ E] in
theorem integrable_indexTail_inner (hreg : IndexRegular Q κ κ' θ0 η B B') (θ : E) :
    Integrable (fun v => indexTail κ v ⟪v, θ⟫) Q := by
  refine Integrable.mono' hreg.integrable_abs
    (measurable_indexTail_inner hreg.measurable θ).aestronglyMeasurable ?_
  filter_upwards [hreg.integrable] with v hv
  rw [Real.norm_eq_abs]
  exact abs_integral_Ioi_le hv _

/-- **The first derivative of the population criterion** (Condition CRA (ii) for the index
criteria): `θ ↦ E ∫_{−⟪x₂, θ⟫}^∞ κ(x₂, t) dt` has derivative `indexGrad Q κ θ` on `ball θ₀ η`.
Non-vacuity: `indexRegular_msVecExample`. -/
theorem hasFDerivAt_integral_indexTail (hreg : IndexRegular Q κ κ' θ0 η B B') {θ : E}
    (hθ : θ ∈ ball θ0 η) :
    HasFDerivAt (fun θ => ∫ v, indexTail κ v ⟪v, θ⟫ ∂Q) (indexGrad Q κ θ) θ := by
  have hn1 := integrable_norm_of_integrable_norm_sq hreg.moment
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun v => B * ‖v‖)
    (F' := fun θ v => κ v (-⟪v, θ⟫) • innerSL ℝ v) (isOpen_ball.mem_nhds hθ)
    (Eventually.of_forall fun θ' =>
      (measurable_indexTail_inner hreg.measurable θ').aestronglyMeasurable)
    (integrable_indexTail_inner hreg θ)
    ((measurable_inner_neg_comp hreg.measurable θ).aestronglyMeasurable.smul
      (innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ).continuous.aestronglyMeasurable) ?_ (hn1.const_mul B) ?_
  · filter_upwards [hreg.bound] with v hv θ' hθ'
    rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs]
    rcases eq_or_ne v 0 with h0 | h0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hv _ (abs_add_inner_lt hθ' h0)) (norm_nonneg _)
  · filter_upwards [hreg.integrable, hreg.hasDerivAt] with v hvi hvd θ' hθ'
    rcases eq_or_ne v 0 with h0 | h0
    · subst h0
      simp only [inner_zero_left, map_zero, smul_zero]
      exact hasFDerivAt_const _ _
    · have hc : ContinuousAt (κ v) (-⟪v, θ'⟫) :=
        (hvd _ (abs_add_inner_lt hθ' h0)).continuousAt
      have h1 := hasDerivAt_integral_Ioi_neg hvi hc
      have h2 := h1.comp_hasFDerivAt θ' (innerSL ℝ v).hasFDerivAt
      simpa [Function.comp_def, indexTail] using h2

/-- **The second derivative of the population criterion**: `indexGrad Q κ` has derivative
`indexHess Q κ' θ` on `ball θ₀ η`. -/
theorem hasFDerivAt_indexGrad (hreg : IndexRegular Q κ κ' θ0 η B B') {θ : E}
    (hθ : θ ∈ ball θ0 η) : HasFDerivAt (indexGrad Q κ) (indexHess Q κ' θ) θ := by
  have hn1 := integrable_norm_of_integrable_norm_sq hreg.moment
  have hmeasF : ∀ θ' : E, AEStronglyMeasurable (fun v => κ v (-⟪v, θ'⟫) • innerSL ℝ v) Q :=
    fun θ' => (measurable_inner_neg_comp hreg.measurable θ').aestronglyMeasurable.smul
      (innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ).continuous.aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun v => B' * ‖v‖ ^ 2)
    (F := fun θ v => κ v (-⟪v, θ⟫) • innerSL ℝ v)
    (F' := fun θ v => (-κ' v (-⟪v, θ⟫)) • innerRankOne v) (isOpen_ball.mem_nhds hθ)
    (Eventually.of_forall hmeasF) ?_
    ((measurable_inner_neg_comp hreg.measurable' θ).neg.aestronglyMeasurable.smul
      continuous_innerRankOne.aestronglyMeasurable) ?_ (hreg.moment.const_mul B') ?_
  · refine Integrable.mono' (hn1.const_mul B) (hmeasF θ) ?_
    filter_upwards [hreg.bound] with v hv
    rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs]
    rcases eq_or_ne v 0 with h0 | h0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hv _ (abs_add_inner_lt hθ h0)) (norm_nonneg _)
  · filter_upwards [hreg.bound'] with v hv θ' hθ'
    rw [norm_smul, norm_innerRankOne, Real.norm_eq_abs, abs_neg]
    rcases eq_or_ne v 0 with h0 | h0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hv _ (abs_add_inner_lt hθ' h0)) (by positivity)
  · filter_upwards [hreg.hasDerivAt] with v hvd θ' hθ'
    rcases eq_or_ne v 0 with h0 | h0
    · subst h0
      have : innerRankOne (0 : E) = 0 := by
        ext h k; simp [innerRankOne_apply]
      simp only [this, smul_zero, map_zero]
      exact hasFDerivAt_const _ _
    · have h1 := hvd _ (abs_add_inner_lt hθ' h0)
      have hneg : HasFDerivAt (fun θ => -⟪v, θ⟫) (-innerSL ℝ v) θ' :=
        ((innerSL ℝ v).hasFDerivAt).neg
      have h2 := (h1.comp_hasFDerivAt θ' hneg).smul_const (innerSL ℝ v)
      refine h2.congr_fderiv ?_
      ext h k
      simp [innerRankOne_apply, ContinuousLinearMap.smulRight_apply]
      ring

omit [IsFiniteMeasure Q] in
/-- **Continuity of the Hessian at `θ₀`** if `∂ₜκ(v, ·)` is continuous at `t₀(v)` for almost
every `v`. -/
theorem continuousAt_indexHess (hreg : IndexRegular Q κ κ' θ0 η B B') (hη : 0 < η)
    (hc : ∀ᵐ v ∂Q, ContinuousAt (κ' v) (-⟪v, θ0⟫)) : ContinuousAt (indexHess Q κ') θ0 := by
  refine continuousAt_of_dominated (bound := fun v => B' * ‖v‖ ^ 2)
    (Eventually.of_forall fun θ' =>
      (measurable_inner_neg_comp hreg.measurable' θ').neg.aestronglyMeasurable.smul
        continuous_innerRankOne.aestronglyMeasurable) ?_ (hreg.moment.const_mul B') ?_
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη)] with θ' hθ'
    filter_upwards [hreg.bound'] with v hv
    rw [norm_smul, norm_innerRankOne, Real.norm_eq_abs, abs_neg]
    rcases eq_or_ne v 0 with h0 | h0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hv _ (abs_add_inner_lt hθ' h0)) (by positivity)
  · filter_upwards [hc] with v hv
    have h1 : ContinuousAt (fun θ => κ' v (-⟪v, θ⟫)) θ0 :=
      ContinuousAt.comp (g := κ' v) (f := fun θ => -⟪v, θ⟫) hv (by fun_prop)
    exact h1.neg.smul continuousAt_const

omit [IsFiniteMeasure Q] in
/-- **The Hessian formula** (Corollary MS, Supplemental Material, p. 15:
`H_MS = E[η_MS(x₂) x₂x₂′]`; likewise `H_PMS`, p. 21, and Corollary CMS, p. 22, whose proof
gives the representation of `∂²Mₙ` on p. 23):
`−D²M(θ)(h, k) = E[∂ₜκ(x₂, −⟪x₂, θ⟫) ⟪x₂, h⟫⟪x₂, k⟫]` on `ball θ₀ η`. Non-vacuity:
`indexHess_msVecExample` (`H₀ = I` for a concrete law with `d = 2`). -/
theorem indexHess_apply (hreg : IndexRegular Q κ κ' θ0 η B B') {θ : E} (hθ : θ ∈ ball θ0 η)
    (h k : E) : indexHess Q κ' θ h k = -∫ v, κ' v (-⟪v, θ⟫) * ⟪v, h⟫ * ⟪v, k⟫ ∂Q := by
  have hint : Integrable (fun v => (-κ' v (-⟪v, θ⟫)) • innerRankOne v) Q := by
    refine Integrable.mono' (hreg.moment.const_mul B')
      ((measurable_inner_neg_comp hreg.measurable' θ).neg.aestronglyMeasurable.smul
        continuous_innerRankOne.aestronglyMeasurable) ?_
    filter_upwards [hreg.bound'] with v hv
    rw [norm_smul, norm_innerRankOne, Real.norm_eq_abs, abs_neg]
    rcases eq_or_ne v 0 with h0 | h0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hv _ (abs_add_inner_lt hθ h0)) (by positivity)
  have hint2 : Integrable (fun v => ((-κ' v (-⟪v, θ⟫)) • innerRankOne v) h) Q :=
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) h).integrable_comp hint
  rw [indexHess, ContinuousLinearMap.integral_apply hint,
    ContinuousLinearMap.integral_apply hint2, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp [innerRankOne_apply]
  ring

omit [IsFiniteMeasure Q] in
/-- **Positive definiteness of `H₀`** (Condition MS (iv), p. 14, derived): if
`ψ(v) = ∂ₜκ(v, −⟪v, θ₀⟫) > 0` for almost every `v ≠ 0` and the law of `x₂` is not concentrated on
any hyperplane `{⟪v, h⟫ = 0}`, `h ≠ 0` (the support condition of Condition MS (ii)), then
`D²M(θ₀)(h, h) < 0` for every `h ≠ 0`. Non-vacuity: used in
`weakConv_msVecExample_argmax_of_signedDensity`. -/
theorem indexHess_neg_of_pos (hreg : IndexRegular Q κ κ' θ0 η B B') (hη : 0 < η)
    (hψ : ∀ᵐ v ∂Q, v ≠ 0 → 0 < κ' v (-⟪v, θ0⟫))
    (hspan : ∀ h : E, h ≠ 0 → Q {v | ⟪v, h⟫ ≠ 0} ≠ 0) {h : E} (hh : h ≠ 0) :
    indexHess Q κ' θ0 h h < 0 := by
  rw [indexHess_apply hreg (mem_ball_self hη), neg_lt_zero]
  set g : E → ℝ := fun v => κ' v (-⟪v, θ0⟫) * ⟪v, h⟫ * ⟪v, h⟫ with hgdef
  have hg0 : 0 ≤ᵐ[Q] g := by
    filter_upwards [hψ] with v hv
    rcases eq_or_ne v 0 with h0 | h0
    · simp [hgdef, h0]
    · have := hv h0
      simp only [hgdef, Pi.zero_apply, mul_assoc]
      exact mul_nonneg this.le (mul_self_nonneg _)
  have hgi : Integrable g Q := by
    refine Integrable.mono' ((hreg.moment.const_mul B').mul_const (‖h‖ ^ 2))
      (by
        have := (measurable_inner_neg_comp hreg.measurable' θ0)
        exact (this.mul (by fun_prop)).mul (by fun_prop) |>.aestronglyMeasurable) ?_
    filter_upwards [hreg.bound'] with v hv
    rcases eq_or_ne v 0 with h0 | h0
    · simp [hgdef, h0]
    · have hb := hv _ (abs_add_inner_lt (θ := θ0) (mem_ball_self hη) h0)
      have hi := abs_real_inner_le_norm v h
      have hB' : 0 ≤ B' := (abs_nonneg _).trans hb
      rw [Real.norm_eq_abs, hgdef]
      simp only [abs_mul]
      calc |κ' v (-⟪v, θ0⟫)| * |⟪v, h⟫| * |⟪v, h⟫| ≤ B' * (‖v‖ * ‖h‖) * (‖v‖ * ‖h‖) := by
            gcongr
        _ = B' * ‖v‖ ^ 2 * ‖h‖ ^ 2 := by ring
  rw [integral_pos_iff_support_of_nonneg_ae hg0 hgi, pos_iff_ne_zero]
  intro hzero
  refine hspan h hh (measure_mono_null_ae ?_ hzero)
  filter_upwards [hψ] with v hv hvh
  have hv0 : v ≠ 0 := by
    rintro rfl; exact hvh (by simp)
  exact mul_ne_zero (mul_ne_zero (hv hv0).ne' hvh) hvh

omit [IsFiniteMeasure Q] [FiniteDimensional ℝ E] in
/-- **Identification, weak form**: if `κ(v, t) ≤ 0` for `t < t₀(v) = −⟪v, θ₀⟫` and `κ(v, t) ≥ 0`
for `t > t₀(v)` (almost every `v`), then `θ₀` maximizes `M(θ) = E ∫_{−⟪x₂, θ⟫}^∞ κ(x₂, t) dt`. -/
theorem integral_indexTail_le (hκm : Measurable (Function.uncurry κ))
    (hint : ∀ᵐ v ∂Q, Integrable (κ v)) (habs : Integrable (fun v => ∫ t, |κ v t|) Q)
    (hsign : ∀ᵐ v ∂Q, (∀ t, t < -⟪v, θ0⟫ → κ v t ≤ 0) ∧ (∀ t, -⟪v, θ0⟫ < t → 0 ≤ κ v t))
    (θ : E) : ∫ v, indexTail κ v ⟪v, θ⟫ ∂Q ≤ ∫ v, indexTail κ v ⟪v, θ0⟫ ∂Q := by
  have hi : ∀ θ : E, Integrable (fun v => indexTail κ v ⟪v, θ⟫) Q := fun θ =>
    Integrable.mono' habs (measurable_indexTail_inner hκm θ).aestronglyMeasurable
      (by filter_upwards [hint] with v hv; rw [Real.norm_eq_abs]; exact abs_integral_Ioi_le hv _)
  rw [← sub_nonpos, ← integral_sub (hi θ) (hi θ0)]
  refine integral_nonpos_of_ae ?_
  filter_upwards [hint, hsign] with v hv hs
  simp only [Pi.zero_apply, indexTail]
  rw [intervalIntegral.integral_Ioi_sub_Ioi' hv.integrableOn hv.integrableOn]
  exact intervalIntegral_le_zero_of_sign hs.1 hs.2 _

omit [IsFiniteMeasure Q] [FiniteDimensional ℝ E] in
/-- **Identification, strict form** (uniqueness of `θ₀`): if moreover, for almost every `v ≠ 0`,
`κ(v, ·) < 0` on `(t₀(v) − ρ, t₀(v))` and `κ(v, ·) > 0` on `(t₀(v), t₀(v) + ρ)` for some
`ρ = ρ(v) > 0`, then `M(θ) < M(θ₀)` for every `θ` with `P(⟪x₂, θ − θ₀⟫ ≠ 0) > 0`.
Non-vacuity: used in `weakConv_msVecExample_argmax_of_signedDensity`. -/
theorem integral_indexTail_lt (hκm : Measurable (Function.uncurry κ))
    (hint : ∀ᵐ v ∂Q, Integrable (κ v)) (habs : Integrable (fun v => ∫ t, |κ v t|) Q)
    (hsign : ∀ᵐ v ∂Q, (∀ t, t < -⟪v, θ0⟫ → κ v t ≤ 0) ∧ (∀ t, -⟪v, θ0⟫ < t → 0 ≤ κ v t))
    (hstrict : ∀ᵐ v ∂Q, v ≠ 0 → ∃ ρ > 0, (∀ t ∈ Ioo (-⟪v, θ0⟫ - ρ) (-⟪v, θ0⟫), κ v t < 0) ∧
      (∀ t ∈ Ioo (-⟪v, θ0⟫) (-⟪v, θ0⟫ + ρ), 0 < κ v t))
    {θ : E} (hθ : Q {v | ⟪v, θ - θ0⟫ ≠ 0} ≠ 0) :
    ∫ v, indexTail κ v ⟪v, θ⟫ ∂Q < ∫ v, indexTail κ v ⟪v, θ0⟫ ∂Q := by
  have hi : ∀ θ : E, Integrable (fun v => indexTail κ v ⟪v, θ⟫) Q := fun θ =>
    Integrable.mono' habs (measurable_indexTail_inner hκm θ).aestronglyMeasurable
      (by filter_upwards [hint] with v hv; rw [Real.norm_eq_abs]; exact abs_integral_Ioi_le hv _)
  set D : E → ℝ := fun v => indexTail κ v ⟪v, θ0⟫ - indexTail κ v ⟪v, θ⟫ with hDdef
  have hDeq : ∀ᵐ v ∂Q, D v = -∫ t in (-⟪v, θ⟫)..(-⟪v, θ0⟫), κ v t := by
    filter_upwards [hint] with v hv
    simp only [hDdef, indexTail]
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' hv.integrableOn hv.integrableOn]
    ring
  have hD0 : 0 ≤ᵐ[Q] D := by
    filter_upwards [hDeq, hint, hsign] with v hv hvi hs
    rw [Pi.zero_apply, hv, neg_nonneg]
    exact intervalIntegral_le_zero_of_sign hs.1 hs.2 _
  rw [← sub_pos, ← integral_sub (hi θ0) (hi θ), integral_pos_iff_support_of_nonneg_ae hD0
    ((hi θ0).sub (hi θ)), pos_iff_ne_zero]
  intro hzero
  refine hθ (measure_mono_null_ae ?_ hzero)
  filter_upwards [hDeq, hint, hsign, hstrict] with v hv hvi hs hst hvθ
  have hv0 : v ≠ 0 := by
    rintro rfl; exact hvθ (by simp)
  obtain ⟨ρ, hρ, hneg', hpos'⟩ := hst hv0
  have hne : -⟪v, θ⟫ ≠ -⟪v, θ0⟫ := by
    intro h
    apply hvθ
    rw [inner_sub_right]
    linarith
  have := intervalIntegral_lt_zero_of_sign hvi hρ hs.1 hs.2 hneg' hpos' hne
  change D v ≠ 0
  rw [hv]
  linarith

omit [IsFiniteMeasure Q] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **The strict sign condition from `ψ > 0`**: under the weak sign condition, `ψ(v) =
∂ₜκ(v, t₀(v)) > 0` for `v ≠ 0` gives the strict sign condition of `integral_indexTail_lt` (the
point `t₀(v)` lies in the band of `IndexRegular` when `v ≠ 0`). -/
theorem ae_strict_sign_of_pos (hreg : IndexRegular Q κ κ' θ0 η B B') (hη : 0 < η)
    (hψ : ∀ᵐ v ∂Q, v ≠ 0 → 0 < κ' v (-⟪v, θ0⟫))
    (hsign : ∀ᵐ v ∂Q, (∀ t, t < -⟪v, θ0⟫ → κ v t ≤ 0) ∧ (∀ t, -⟪v, θ0⟫ < t → 0 ≤ κ v t)) :
    ∀ᵐ v ∂Q, v ≠ 0 → ∃ ρ > 0, (∀ t ∈ Ioo (-⟪v, θ0⟫ - ρ) (-⟪v, θ0⟫), κ v t < 0) ∧
      (∀ t ∈ Ioo (-⟪v, θ0⟫) (-⟪v, θ0⟫ + ρ), 0 < κ v t) := by
  filter_upwards [hreg.hasDerivAt, hψ, hsign] with v hd hp hs hv
  have hband : |-⟪v, θ0⟫ + ⟪v, θ0⟫| < η * ‖v‖ := by
    rw [neg_add_cancel, abs_zero]; exact mul_pos hη (norm_pos_iff.2 hv)
  exact exists_strict_sign_of_hasDerivAt (hd _ hband) (hp hv) hs.1 hs.2

end Population

/-! ### The index criteria and the signed conditional density -/

section Criterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {Z : Type*} [MeasurableSpace Z]

/-- The single-index indicator criterion `m(z, θ) = w(z) 1(x₁(z) + ⟪x₂(z), θ⟫ ≥ 0)` of
Sections 4.1–4.3 (pp. 2211–2213). -/
noncomputable def indexCrit (w x1 : Z → ℝ) (x2 : Z → E) (θ : E) (z : Z) : ℝ :=
  w z * if 0 ≤ x1 z + ⟪x2 z, θ⟫ then 1 else 0

/-- **A signed conditional density** `κ(v, t) = E[w | x₁ = t, x₂ = v] f_{x₁|x₂}(t | v)`: for every
measurable `g` on `E × ℝ` with `|g| ≤ 1`, `E[w g(x₂, x₁)] = E ∫ g(x₂, t) κ(x₂, t) dt`. -/
def HasSignedIndexDensity (P : Measure Z) (w x1 : Z → ℝ) (x2 : Z → E) (κ : E → ℝ → ℝ) :
    Prop :=
  ∀ g : E × ℝ → ℝ, Measurable g → (∀ p, |g p| ≤ 1) →
    ∫ z, w z * g (x2 z, x1 z) ∂P = ∫ z, (∫ t : ℝ, g (x2 z, t) * κ (x2 z) t) ∂P

/-- **The representation of the population criterion**: `E m(z, θ) = E indexTail κ x₂ ⟪x₂, θ⟫`,
as an integral against the law `P ∘ x₂⁻¹` of `x₂`. -/
theorem integral_indexCrit_eq {P : Measure Z} {w x1 : Z → ℝ} {x2 : Z → E} {κ : E → ℝ → ℝ}
    (hd : HasSignedIndexDensity P w x1 x2 κ) (hx2 : Measurable x2)
    (hκm : Measurable (Function.uncurry κ)) (θ : E) :
    ∫ z, indexCrit w x1 x2 θ z ∂P = ∫ v, indexTail κ v ⟪v, θ⟫ ∂(P.map x2) := by
  set g : E × ℝ → ℝ := fun p => if 0 ≤ p.2 + ⟪p.1, θ⟫ then 1 else 0 with hgdef
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
      measurable_const
  have hg1 : ∀ p, |g p| ≤ 1 := fun p => by
    simp only [hgdef]; split_ifs <;> simp
  have h := hd g hgm hg1
  rw [integral_map hx2.aemeasurable
    (measurable_indexTail_inner hκm θ).aestronglyMeasurable]
  refine (h.trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [indexTail, hgdef]
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  congr 1
  funext t
  simp only [indicator, mem_Ici]
  by_cases ht : -⟪x2 z, θ⟫ ≤ t
  · have h' : 0 ≤ t + ⟪x2 z, θ⟫ := by linarith
    simp [h', ht]
  · have h' : ¬ 0 ≤ t + ⟪x2 z, θ⟫ := fun h => ht (by linarith)
    simp [h', ht]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The maximum score criterion of Section 4.1 is the index criterion with `w = 2y − 1`. -/
theorem msCritVec_eq_indexCrit [FiniteDimensional ℝ E] (θ : E) :
    msCritVec θ = indexCrit (fun z : Bool × ℝ × E => boolSign z.1) (fun z => z.2.1)
      (fun z => z.2.2) θ :=
  rfl

end Criterion

end CubeRoot

end EmpiricalProcess
