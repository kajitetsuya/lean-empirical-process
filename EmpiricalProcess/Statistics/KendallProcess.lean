/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalSurvival
import EmpiricalProcess.Weak.AlmostSureRepresentation

/-!
# Kendall's process

van der Vaart and Wellner (2023), §3.13.4.2, Corollary 3.13.20 (p. 581). For an i.i.d. sample
`X₁, X₂, …` with law `P` on a preordered space `𝒳` (the book: `ℝ^d` with the coordinatewise
order), `η₀(z) = P(X₁ ≤ z)` and the empirical distribution function `η̂ₙ(z) = ℙₙ 1{· ≤ z}`,
Kendall's process is `√n(𝕂ₙ − K₀)` with `𝕂ₙ(θ) = n⁻¹ ∑ᵢ 1{η̂ₙ(Xᵢ) ≤ θ}` and
`K₀(θ) = P(η₀(X₁) ≤ θ)`. Under (i) a density `k₀` of `η₀(X₁)` continuous on `[a, b]` and (ii) a
version `κ` of the conditional law of `X₁` given `η₀(X₁) = s` weakly continuous on `[a, b]`, it
converges in `ℓ^∞[a, b]` to `(𝔾_{η₀} f_θ)` with
`f_θ(x) = 1{η₀(x) ≤ θ} − k₀(θ) E[1{x ≤ X₁} | η₀(X₁) = θ]`.

## Method

The (3.13.2) step `√n(𝕂ₙ − K₀) = 𝔾ₙ 1{η₀ ≤ θ} + √n P(1{η̂ₙ ≤ θ} − 1{η₀ ≤ θ}) + o_P(1)` is
`tendsto_measure_sup_kendall_sub_drift` (Lemma 3.13.17). The drift is linearized by
Lemma 3.13.18 (`tendsto_sup_diffQuot_survival`) applied along the filter `atTop ×ˢ 𝓝 h₀` on
`ℕ × H`, which gives the linearization uniformly over a ball around each `h₀` of a compact set
(`exists_eventually_forall_ball_kendall_drift_le`); compactness and a Lebesgue number extend it
to an enlargement of the compact set (`exists_eventually_forall_thickening_kendall_drift_le`),
and asymptotic tightness of `ĥₙ = √n(η̂ₙ − η₀)` turns it into a statement in outer probability
(`tendsto_measure_sup_kendall_drift_add_deriv`); the book's proof leaves this passage from
deterministic to random directions implicit. For the empirical distribution function the derivative
`L(h)(θ) = −k₀(θ) ∫ h dκ(θ, ·)` at `ĥₙ` is `−k₀(θ) 𝔾ₙ (x ↦ κ(θ)[x, ∞))` by Fubini
(`integral_sqrt_mul_empDistrib_sub`), which yields `𝔾ₙ f_θ`; weak convergence follows from
Lemma 1.10.2 (i).

## Main results

* `tendsto_measure_sup_kendall_drift_add_deriv`: the drift linearization in outer probability
  along tight random directions.
* `tendsto_measure_sup_kendall_sub_empProc_add_deriv`: `√n(𝕂ₙ − K₀) = 𝔾ₙ 1{η₀ ≤ θ} + L(ĥₙ) +
  o_P(1)` uniformly on `[a, b]`, for local parameters in an abstract pseudometric space.
* `tendsto_measure_sup_kendall_sub_empProc_edf`: **Corollary 3.13.20, asymptotic linearity**,
  `√n(𝕂ₙ − K₀) = 𝔾ₙ f_θ + o_P(1)` uniformly on `[a, b]` for the empirical distribution function.
* `weakConv_kendall_edf`: **Corollary 3.13.20**, weak convergence of `kendallProcess` in
  `ℓ^∞[a, b]` to the limit of `(𝔾ₙ f_θ)`.
* Non-vacuity: `tendsto_measure_sup_kendall_sub_empProc_add_deriv_uniform` (uniform law, a random
  local shift with a nonzero random derivative term).

## Hypotheses taken from the literature

* The limit theory of `√n(η̂ₙ − η₀)` (the book: weak convergence to an `η₀`-Brownian sheet in
  `ℓ^∞(ℝ^d)`, by the multivariate Donsker theorem, with support in continuous functions): taken
  as asymptotic concentration on compacta of continuous functions (`htight`). `htight` holds
  when `η₀` is continuous (the sheet then has continuous paths). This is not implied by
  (i)–(ii) (e.g. `d = 2`, `X = (0, U)`, `U` uniform: `η₀` jumps across `x₁ = 0`); the book
  assumes it implicitly through the continuity of `h₀` in the discussion before the
  corollary.
* The Donsker property of `{f_θ : θ ∈ [a, b]}` (used without comment in the book): taken as the
  weak convergence `hGν` of `(𝔾ₙ f_θ)` to a law `ν`, which then is the law of `(𝔾_{η₀} f_θ)`.

No example of these hypotheses for the empirical distribution function is formalized, so
`tendsto_measure_sup_kendall_sub_empProc_edf` and `weakConv_kendall_edf` have no non-vacuity
example; the abstract expansion they rest on has one.

## Deviations from the book

* The sample space is any topological space with a preorder whose graph is measurable; the
  local parameters `ĥₙ` lie in an abstract pseudometric space acting through a `1`-Lipschitz map
  into bounded measurable functions (`H` the bounded measurable functions with the supremum
  distance is the book's case).
* `k₀` need only be continuous at the points of `[a, b]` (weaker than the book's continuity on
  a neighbourhood of `[a, b]`).
* `[a, b]` is arbitrary (the book requires `[a, b] ⊂ (0, 1)`).

## Remark

For `d = 1` and a continuous distribution function `F = η₀`, `η₀(X₁)` is uniform, `κ(θ)` is the
point mass at the quantile `F⁻¹(θ)`, and `f_θ(x) = 1{F(x) ≤ θ} − 1{x ≤ F⁻¹(θ)}` vanishes
`P`-almost surely: the limit is zero, in accordance with `𝕂ₙ(θ) = ⌊nθ⌋/n` when there are no
ties. The corollary has content only for `d ≥ 2`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

/-! ### The drift along neighbourhoods of a compact set -/

section Drift

variable {𝒳 : Type*} [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳]
  {P : Measure 𝒳} [IsProbabilityMeasure P] {η₀ : 𝒳 → ℝ} {k₀ : ℝ → ℝ} {a b : ℝ}
  {κ : Kernel ℝ 𝒳} [IsMarkovKernel κ] {H : Type*} [PseudoMetricSpace H] {ev : H → 𝒳 → ℝ}

/-- An indicator with values in `{0, 1}` has absolute value at most one. -/
theorem abs_indicator_one_le_one {α : Type*} (s : Set α) (u : α) :
    |s.indicator (1 : α → ℝ) u| ≤ 1 := by
  by_cases hu : u ∈ s
  · rw [indicator_of_mem hu]; simp
  · rw [indicator_of_notMem hu]; simp

omit [TopologicalSpace 𝒳] [OpensMeasurableSpace 𝒳] [IsProbabilityMeasure P] in
/-- An indicator `1_{(−∞, θ]} ∘ U` of a measurable `U` is integrable under a finite measure. -/
theorem integrable_indicator_Iic_comp [IsFiniteMeasure P] {U : 𝒳 → ℝ} (hU : Measurable U)
    (θ : ℝ) : Integrable (fun z => (Iic θ).indicator (1 : ℝ → ℝ) (U z)) P :=
  Integrable.of_bound ((measurable_const.indicator measurableSet_Iic).comp hU).aestronglyMeasurable
    1 (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_indicator_one_le_one _ _)

omit [TopologicalSpace 𝒳] [OpensMeasurableSpace 𝒳] [IsProbabilityMeasure P] in
/-- A bounded measurable function is integrable under a Markov kernel. -/
theorem integrable_kernel_of_abs_le {g : 𝒳 → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ z, |g z| ≤ M) (s : ℝ) : Integrable g (κ s) :=
  Integrable.of_bound hg.aestronglyMeasurable M (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact hM z)

/-- **The drift of Kendall's process at a point of a compact set** (the step of the proof of
Corollary 3.13.20 of van der Vaart and Wellner (2023), p. 581, that applies Lemma 3.13.18
under the book's identification `θ ↔ 1_{(−∞, θ]}`): if `h₀` acts through a continuous
function, then for every `ε > 0` there is `r > 0` such that eventually in `n`, for all `h`
within `r` of `h₀` and `θ ∈ [a, b]`,
`|√n P(1{η₀ + n^{-1/2} h ≤ θ} − 1{η₀ ≤ θ}) + k₀(θ) ∫ h dκ(θ, ·)| ≤ ε`. -/
theorem exists_eventually_forall_ball_kendall_drift_le (hη₀ : Measurable η₀)
    (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s) (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s)
    (hlaw : P.map (fun z ↦ (η₀ z, z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s) (hevm : ∀ h, Measurable (ev h))
    (hevL : ∀ h h' z, |ev h z - ev h' z| ≤ dist h h') (hevB : ∀ h, ∃ M, ∀ z, |ev h z| ≤ M)
    {h₀ : H} (hc : Continuous (ev h₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ᶠ n : ℕ in atTop, ∀ h ∈ ball h₀ r, ∀ θ ∈ Icc a b,
      |Real.sqrt n * ∫ z, ((Iic θ).indicator (1 : ℝ → ℝ) (η₀ z + (Real.sqrt n)⁻¹ * ev h z) -
        (Iic θ).indicator 1 (η₀ z)) ∂P + k₀ θ * ∫ x, ev h x ∂κ θ| ≤ ε := by
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (fun s hs ↦ (hk₀K s hs).continuousWithinAt)
  have hF' : ∀ θ ∈ Icc a b, k₀ θ ≤ |F| + 1 := fun θ hθ => by
    have := hF θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (hk₀0 θ)] at this
    linarith [le_abs_self F]
  have hFpos : 0 < |F| + 1 := by positivity
  obtain ⟨M, hM⟩ := hevB h₀
  have hmk : IsMarkovKernel (κ.map (ev h₀)) := Kernel.IsMarkovKernel.map κ (hevm h₀)
  have hL := tendsto_sup_diffQuot_survival (P := P) (X := η₀) (Y := ev h₀) (f := k₀)
    (κ := κ.map (ev h₀)) (l := atTop ×ˢ 𝓝 h₀) hη₀ (hevm h₀) hk₀m hk₀0
    (map_prod_eq_compProd_map hη₀ hlaw (hevm h₀)) hk₀K
    (fun s hs => (hκ s hs).map (hevm h₀) hc) (Eventually.of_forall hM)
    (Yt := fun p : ℕ × H => ev p.2) (fun p => hevm p.2)
    (fun ρ hρ => (tendsto_snd.eventually (ball_mem_nhds h₀ hρ)).mono fun p hp =>
      Eventually.of_forall fun z => (hevL p.2 h₀ z).trans (le_of_lt hp))
    (t := fun p : ℕ × H => (Real.sqrt p.1)⁻¹) (tendsto_inv_sqrt_nhdsGT_zero.comp tendsto_fst)
    (Θ := Icc a b) (fun θ => Measure.dirac (θ : ℝ)) (fun θ => by simp)
    (fun θ => by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl, indicator_of_notMem
        (show (θ : ℝ) ∉ (Icc a b)ᶜ from fun h => h θ.2)]) (ε / 2) (by positivity)
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 hL
  obtain ⟨r₀, hr₀, hr₀b⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  refine ⟨min r₀ (ε / 2 / (|F| + 1)), lt_min hr₀ (by positivity), ?_⟩
  filter_upwards [hpa] with n hn h hh θ hθ
  have h1 := hp hn (hr₀b h (ball_subset_ball (min_le_left _ _) hh)) ⟨θ, hθ⟩
  simp only at h1
  rw [inv_inv, integral_dirac, Kernel.map_apply _ (hevm h₀),
    integral_map (f := fun y : ℝ => y) (hevm h₀).aemeasurable
      measurable_id'.aestronglyMeasurable] at h1
  simp only [measureReal_dirac_Ici] at h1
  rw [← integral_sub (integrable_indicator_Iic_comp
    (U := fun z => η₀ z + (Real.sqrt n)⁻¹ * ev h z) (hη₀.add (measurable_const.mul (hevm h))) θ)
    (integrable_indicator_Iic_comp hη₀ θ)] at h1
  -- replace the derivative at `h₀` by that at `h`
  have hdh : dist h h₀ < ε / 2 / (|F| + 1) :=
    lt_of_lt_of_le (mem_ball.1 hh) (min_le_right _ _)
  obtain ⟨Mh, hMh⟩ := hevB h
  have hdiff : |∫ x, ev h x ∂κ θ - ∫ x, ev h₀ x ∂κ θ| ≤ dist h h₀ := by
    rw [← integral_sub (integrable_kernel_of_abs_le (hevm h) hMh θ)
      (integrable_kernel_of_abs_le (hevm h₀) hM θ)]
    calc |∫ x, (ev h x - ev h₀ x) ∂κ θ| ≤ dist h h₀ * (κ θ).real univ := by
          have := norm_integral_le_of_norm_le_const (μ := κ θ) (C := dist h h₀)
            (f := fun x => ev h x - ev h₀ x)
            (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hevL h h₀ x)
          simpa [Real.norm_eq_abs] using this
      _ = dist h h₀ := by simp
  have hk : |k₀ θ * ∫ x, ev h x ∂κ θ - (∫ x, ev h₀ x ∂κ θ) * k₀ θ| ≤ ε / 2 := by
    rw [show k₀ θ * ∫ x, ev h x ∂κ θ - (∫ x, ev h₀ x ∂κ θ) * k₀ θ =
      k₀ θ * (∫ x, ev h x ∂κ θ - ∫ x, ev h₀ x ∂κ θ) by ring, abs_mul, abs_of_nonneg (hk₀0 θ)]
    calc k₀ θ * |∫ x, ev h x ∂κ θ - ∫ x, ev h₀ x ∂κ θ| ≤ (|F| + 1) * (ε / 2 / (|F| + 1)) :=
          mul_le_mul (hF' θ hθ) (hdiff.trans hdh.le) (abs_nonneg _) hFpos.le
      _ = ε / 2 := by field_simp
  calc _ = |(Real.sqrt n * ∫ z, ((Iic θ).indicator (1 : ℝ → ℝ)
          (η₀ z + (Real.sqrt n)⁻¹ * ev h z) - (Iic θ).indicator 1 (η₀ z)) ∂P +
          (∫ x, ev h₀ x ∂κ θ) * k₀ θ) +
        (k₀ θ * ∫ x, ev h x ∂κ θ - (∫ x, ev h₀ x ∂κ θ) * k₀ θ)| := by congr 1; ring
    _ ≤ ε / 2 + ε / 2 := (abs_add_le _ _).trans (add_le_add h1 hk)
    _ = ε := by ring

/-- **The drift of Kendall's process on a neighbourhood of a compact set**: under the hypotheses
of `exists_eventually_forall_ball_kendall_drift_le`, for a compact `K` of local parameters acting
through continuous functions and `ε > 0` there is `δ > 0` such that, eventually in `n`, for all
`h` in the open `δ`-enlargement of `K` and `θ ∈ [a, b]`,
`|√n P(1{η₀ + n^{-1/2} h ≤ θ} − 1{η₀ ≤ θ}) + k₀(θ) ∫ h dκ(θ, ·)| ≤ ε`. This is the uniformity
in the direction behind the use of Lemma 3.13.18 (van der Vaart and Wellner (2023), p. 577) in
the proof of Corollary 3.13.20 (p. 581), by compactness and a Lebesgue number. -/
theorem exists_eventually_forall_thickening_kendall_drift_le (hη₀ : Measurable η₀)
    (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s) (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s)
    (hlaw : P.map (fun z ↦ (η₀ z, z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s) (hevm : ∀ h, Measurable (ev h))
    (hevL : ∀ h h' z, |ev h z - ev h' z| ≤ dist h h') (hevB : ∀ h, ∃ M, ∀ z, |ev h z| ≤ M)
    {K : Set H} (hK : IsCompact K) (hevc : ∀ h ∈ K, Continuous (ev h)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ h ∈ thickening δ K, ∀ θ ∈ Icc a b,
      |Real.sqrt n * ∫ z, ((Iic θ).indicator (1 : ℝ → ℝ) (η₀ z + (Real.sqrt n)⁻¹ * ev h z) -
        (Iic θ).indicator 1 (η₀ z)) ∂P + k₀ θ * ∫ x, ev h x ∂κ θ| ≤ ε := by
  have hA : ∀ x : K, ∃ r > 0, ∀ᶠ n : ℕ in atTop, ∀ h ∈ ball (x : H) r, ∀ θ ∈ Icc a b,
      |Real.sqrt n * ∫ z, ((Iic θ).indicator (1 : ℝ → ℝ) (η₀ z + (Real.sqrt n)⁻¹ * ev h z) -
        (Iic θ).indicator 1 (η₀ z)) ∂P + k₀ θ * ∫ x, ev h x ∂κ θ| ≤ ε := fun x =>
    exists_eventually_forall_ball_kendall_drift_le hη₀ hk₀m hk₀0 hk₀K hlaw hκ hevm hevL hevB
      (hevc x x.2) hε
  choose r hr hev using hA
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : H) (r x))
    (fun _ => isOpen_ball) (fun h hh => mem_iUnion.2 ⟨⟨h, hh⟩, mem_ball_self (hr _)⟩)
  obtain ⟨δ, hδ, hδK⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun x : t => ball ((x : K) : H) (r x)) (fun _ => isOpen_ball) (fun h hh => by
      obtain ⟨i, hi, hm⟩ := mem_iUnion₂.1 (ht hh)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hm⟩)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [(eventually_all_finset t).2 fun i _ => hev i] with n hn h hh θ hθ
  obtain ⟨k, hk, hdk⟩ := mem_thickening_iff.1 hh
  obtain ⟨i, hi⟩ := hδK k hk
  exact hn i i.2 h (hi (mem_ball.2 hdk)) θ hθ

omit [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳] [IsProbabilityMeasure P]
  [IsMarkovKernel κ] in
/-- A sequence in `[0, ∞]` whose `limsup` is at most every `η > 0` tends to zero. -/
private theorem tendsto_zero_of_forall_limsup_le {u : ℕ → ℝ≥0∞}
    (h : ∀ η : ℝ, 0 < η → limsup u atTop ≤ ENNReal.ofReal η) : Tendsto u atTop (𝓝 0) := by
  refine tendsto_of_le_liminf_of_limsup_le bot_le ?_
  by_contra hlt
  obtain ⟨r, -, h0r, hrl⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
  exact (h r (ENNReal.ofReal_pos.1 h0r)).not_gt hrl

/-- **Linearization of the drift of Kendall's process in outer probability** (the step of the
proof of Corollary 3.13.20 of van der Vaart and Wellner (2023), p. 581, that applies
Lemma 3.13.18 along the random directions `ĥₙ = √n(η̂ₙ − η₀)`): if the local parameters `ĥₙ`
are asymptotically concentrated on the compacta `𝒦` (`htight`, which follows from weak
convergence to a tight limit), whose members act through continuous functions, then
`sup_{θ ∈ [a, b]} |√n P(1{η̂ₙ ≤ θ} − 1{η₀ ≤ θ}) − L(ĥₙ)(θ)| → 0` in outer probability, with
`η̂ₙ = η₀ + n^{-1/2} ĥₙ` and the derivative `L(h)(θ) = −k₀(θ) E[h(X₁) | η₀(X₁) = θ]` of
Lemma 3.13.18, the conditional expectation taken under the weakly continuous version `κ`
(`hlaw`: the joint law of `(η₀(X₁), X₁)` is `k₀(s) ds ⊗ κ(s, dx)`).

Hypotheses beyond the book's: every local parameter acts through a bounded measurable function
(`hevB`, `hevm`; the book's directions are differences of distribution functions, which are
bounded). `k₀` need only be continuous at the points of `[a, b]` (weaker than the book's
continuity on a neighbourhood of `[a, b]`). -/
theorem tendsto_measure_sup_kendall_drift_add_deriv {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hη₀ : Measurable η₀)
    (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s) (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s)
    (hlaw : P.map (fun z ↦ (η₀ z, z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s) (hevm : ∀ h, Measurable (ev h))
    (hevL : ∀ h h' z, |ev h z - ev h' z| ≤ dist h h') (hevB : ∀ h, ∃ M, ∀ z, |ev h z| ≤ M)
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K) (hevc : ∀ h ∈ ⋃₀ 𝒦, Continuous (ev h))
    {hh : ℕ → Ω → H}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Icc a b, x < |Real.sqrt n * ∫ z,
      ((Iic θ).indicator (1 : ℝ → ℝ) (η₀ z + (Real.sqrt n)⁻¹ * ev (hh n ω) z) -
        (Iic θ).indicator 1 (η₀ z)) ∂P + k₀ θ * ∫ y, ev (hh n ω) y ∂κ θ|}) atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_limsup_le fun η hη => ?_
  obtain ⟨K, hK𝒦, hKt⟩ := htight η hη
  obtain ⟨δ, hδ, hev⟩ := exists_eventually_forall_thickening_kendall_drift_le hη₀ hk₀m hk₀0
    hk₀K hlaw hκ hevm hevL hevB (h𝒦 K hK𝒦) (fun h hh => hevc h ⟨K, hK𝒦, hh⟩) hx
  refine (limsup_le_limsup (hev.mono fun n hn => measure_mono fun ω hω => ?_)).trans
    (hKt δ hδ)
  intro hmem
  obtain ⟨θ, hθ, hlt⟩ := hω
  exact absurd (hn _ hmem θ hθ) (not_le.2 hlt)

end Drift

/-! ### The asymptotic linear expansion of Kendall's process -/

section Expansion

variable {𝒳 : Type*} [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

/-- **Corollary 3.13.20, asymptotic linearity** (van der Vaart and Wellner (2023), p. 581), for
local parameters in an abstract space: with `η̂ₙ = η₀ + n^{-1/2} ĥₙ`,
`𝕂ₙ(θ) = n⁻¹ ∑ᵢ 1{η̂ₙ(Xᵢ) ≤ θ}` and `K₀(θ) = P(η₀(X₁) ≤ θ)`,
`√n(𝕂ₙ(θ) − K₀(θ)) = 𝔾ₙ 1{η₀ ≤ θ} + L(ĥₙ)(θ) + o_P(1)` uniformly in `θ ∈ [a, b]`, where
`L(h)(θ) = −k₀(θ) E[h(X₁) | η₀(X₁) = θ]` is the derivative of Lemma 3.13.18. It combines the
(3.13.2) step `tendsto_measure_sup_kendall_sub_drift` (Lemma 3.13.17) with the drift
linearization `tendsto_measure_sup_kendall_drift_add_deriv` (Lemma 3.13.18), under the
hypotheses of the two; see `tendsto_measure_sup_kendall_sub_empProc_edf` for the book's
estimator, the empirical distribution function, where the right side becomes `𝔾ₙ f_θ`. -/
theorem tendsto_measure_sup_kendall_sub_empProc_add_deriv [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {η₀ : 𝒳 → ℝ} (hη₀ : Measurable η₀)
    {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s) {a b : ℝ}
    (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ 𝒳) [IsMarkovKernel κ]
    (hlaw : (μ.map (X 0)).map (fun z ↦ (η₀ z, z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s) {H : Type*} [PseudoMetricSpace H]
    {ev : H → 𝒳 → ℝ} (hevm : ∀ h, Measurable (ev h))
    (hevL : ∀ h h' z, |ev h z - ev h' z| ≤ dist h h') (hevB : ∀ h, ∃ M, ∀ z, |ev h z| ≤ M)
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K) (hevc : ∀ h ∈ ⋃₀ 𝒦, Continuous (ev h))
    {hh : ℕ → Ω → H}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Icc a b, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, (Iic θ).indicator (1 : ℝ → ℝ)
        (η₀ (X i ω) + (Real.sqrt n)⁻¹ * ev (hh n ω) (X i ω)) -
          ∫ z, (Iic θ).indicator (1 : ℝ → ℝ) (η₀ z) ∂(μ.map (X 0))) -
      empProc (μ.map (X 0)) ((Iic θ).indicator 1 ∘ η₀) (fun i : Fin n => X i ω) +
      k₀ θ * ∫ y, ev (hh n ω) y ∂κ θ|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map (X 0)) := inferInstance
  have hx2 : 0 < x / 2 := by positivity
  have hA := tendsto_measure_sup_kendall_sub_drift hX hind hid hη₀ hk₀m hk₀0 hk₀K κ hlaw hκ hevm
    hevL h𝒦 hevc (fun h _ => ⟨(hevB h).choose, Eventually.of_forall (hevB h).choose_spec⟩)
    htight hx2
  have hB := tendsto_measure_sup_kendall_drift_add_deriv (P := μ.map (X 0)) hη₀ hk₀m hk₀0 hk₀K
    hlaw hκ hevm hevL hevB h𝒦 hevc htight hx2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hA.add hB) (fun n => zero_le) (fun n => ?_)
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  obtain ⟨θ, hθ, hlt⟩ := hω
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hnot
  have h1 := hnot.1 θ hθ
  have h2 := hnot.2 θ hθ
  rw [abs_le] at h1 h2
  rw [lt_abs] at hlt
  rcases hlt with hlt | hlt <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Expansion

/-! ### The empirical distribution function -/

section EDF

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [Preorder 𝒳]

/-- The **empirical distribution function** `ℙₙ 1{· ≤ z} = n⁻¹ ∑ᵢ 1{yᵢ ≤ z}` of a sample `y`
in a preordered space (the coordinatewise order on `ℝ^d` in the book). -/
noncomputable def empDistrib {n : ℕ} (y : Fin n → 𝒳) (z : 𝒳) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (Iic z).indicator (1 : 𝒳 → ℝ) (y i)

/-- `z ↦ ν[z, ∞)` is measurable when the order relation is a measurable set. -/
theorem measurable_measureReal_Ici_of_le (hle : MeasurableSet {p : 𝒳 × 𝒳 | p.1 ≤ p.2})
    (ν : Measure 𝒳) [SFinite ν] : Measurable fun z => ν.real (Ici z) :=
  (measurable_measure_prodMk_left (ν := ν) hle).ennreal_toReal

/-- `z ↦ ν(−∞, z]` is measurable when the order relation is a measurable set. -/
theorem measurable_measureReal_Iic_of_le (hle : MeasurableSet {p : 𝒳 × 𝒳 | p.1 ≤ p.2})
    (ν : Measure 𝒳) [SFinite ν] : Measurable fun z => ν.real (Iic z) := by
  have hle' : MeasurableSet {p : 𝒳 × 𝒳 | p.2 ≤ p.1} := measurable_swap hle
  exact (measurable_measure_prodMk_left (ν := ν) hle').ennreal_toReal

/-- **Fubini for the order relation**: `∫ P(−∞, y] dν(y) = ∫ ν[z, ∞) dP(z)`, both being the
`P ⊗ ν`-mass of `{(z, y) : z ≤ y}`. -/
theorem integral_measureReal_Iic_eq (hle : MeasurableSet {p : 𝒳 × 𝒳 | p.1 ≤ p.2})
    (P ν : Measure 𝒳) [IsFiniteMeasure P] [IsFiniteMeasure ν] :
    ∫ y, P.real (Iic y) ∂ν = ∫ z, ν.real (Ici z) ∂P := by
  have h1 : ∫ y, P.real (Iic y) ∂ν = ((P.prod ν) {p | p.1 ≤ p.2}).toReal := by
    rw [Measure.prod_apply_symm hle, ← integral_toReal]
    · rfl
    · exact (measurable_measure_prodMk_left (ν := P) (measurable_swap hle)).aemeasurable
    · exact Eventually.of_forall fun _ => measure_lt_top _ _
  have h2 : ∫ z, ν.real (Ici z) ∂P = ((P.prod ν) {p | p.1 ≤ p.2}).toReal := by
    rw [Measure.prod_apply hle, ← integral_toReal]
    · rfl
    · exact (measurable_measure_prodMk_left (ν := ν) hle).aemeasurable
    · exact Eventually.of_forall fun _ => measure_lt_top _ _
  rw [h1, h2]

/-- **The derivative at the empirical distribution function is an empirical process**:
`∫ √n(ℙₙ 1{· ≤ y} − P(−∞, y]) dν(y) = 𝔾ₙ (z ↦ ν[z, ∞))`. This is the identity
`L(√n(η̂ₙ − η₀)) = 𝔾ₙ L(1_{x ≤ ·})` of the proof of Corollary 3.13.20 (van der Vaart and Wellner
(2023), p. 581), integrated against `ν = 𝓛(X₁ | η₀(X₁) = θ)`. -/
theorem integral_sqrt_mul_empDistrib_sub (hle : MeasurableSet {p : 𝒳 × 𝒳 | p.1 ≤ p.2})
    (P ν : Measure 𝒳) [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {n : ℕ}
    (y : Fin n → 𝒳) :
    ∫ z, Real.sqrt n * (empDistrib y z - P.real (Iic z)) ∂ν =
      empProc P (fun z => ν.real (Ici z)) y := by
  have hIci : ∀ z : 𝒳, MeasurableSet (Ici z) := fun z => measurable_prodMk_left hle
  have heq : ∀ i, (fun z => (Iic z).indicator (1 : 𝒳 → ℝ) (y i)) = (Ici (y i)).indicator 1 :=
    fun i => by funext z; rfl
  have hind : ∀ i, Integrable (fun z => (Iic z).indicator (1 : 𝒳 → ℝ) (y i)) ν := fun i => by
    rw [heq i]
    exact (integrable_const 1).indicator (hIci _)
  have hval : ∀ i, ∫ z, (Iic z).indicator (1 : 𝒳 → ℝ) (y i) ∂ν = ν.real (Ici (y i)) := by
    intro i
    rw [heq i, integral_indicator_one (hIci _)]
  have hP : Integrable (fun z => P.real (Iic z)) ν :=
    Integrable.of_bound (measurable_measureReal_Iic_of_le hle P).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ _)).trans (by simp))
  unfold empDistrib
  rw [integral_const_mul, integral_sub ((integrable_finsetSum _ fun i _ => hind i).const_mul _)
    hP, integral_const_mul, integral_finsetSum _ fun i _ => hind i,
    integral_measureReal_Iic_eq hle P ν, empProc_eq_sqrt_mul]
  simp only [hval]

end EDF

/-! ### Corollary 3.13.20 -/

section Corollary

variable {𝒳 : Type*} [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳]
  [Preorder 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

/-- **Corollary 3.13.20, asymptotic linearity** (van der Vaart and Wellner (2023), p. 581): for
the empirical distribution function `η̂ₙ = ℙₙ 1{· ≤ z}` of an i.i.d. sample with law `P` and
`η₀(z) = P(X₁ ≤ z)`, Kendall's process satisfies
`sup_{θ ∈ [a, b]} |√n(𝕂ₙ(θ) − K₀(θ)) − 𝔾ₙ f_θ| → 0` in outer probability, where
`𝕂ₙ(θ) = n⁻¹ ∑ᵢ 1{η̂ₙ(Xᵢ) ≤ θ}`, `K₀(θ) = P(η₀(X₁) ≤ θ)` and
`f_θ(x) = 1{η₀(x) ≤ θ} − k₀(θ) E[1{x ≤ X₁} | η₀(X₁) = θ]`, the conditional probability taken
under the weakly continuous version `κ`: `E[1{x ≤ X₁} | η₀(X₁) = θ] = κ(θ)[x, ∞)`. Hence the limit
of `√n(𝕂ₙ − K₀)` is that of `(𝔾ₙ f_θ : θ ∈ [a, b])`, the book's `(𝔾_{η₀} f_θ)`
(`weakConv_kendall_edf`).

Hypotheses, as in the book: (i) `η₀(X₁)` has a Lebesgue density `k₀`, continuous at the points
of `[a, b]` (weaker than the book's continuity on a neighbourhood of `[a, b]`; and `[a, b]` is
arbitrary, where the book requires `[a, b] ⊂ (0, 1)`); (ii) the conditional law `κ` of `X₁`
given `η₀(X₁) = s` is weakly continuous at every `s ∈ [a, b]` (`hlaw`). The sample space is any
topological space with a preorder whose graph is measurable (`hle`); the book's is `ℝ^d` with
the coordinatewise order.

**Taken as a hypothesis**: the limit theory of `√n(η̂ₙ − η₀)`, which the book takes from the
multivariate Donsker theorem (convergence to an `η₀`-Brownian sheet in `ℓ^∞(ℝ^d)`, p. 581).
The standardized empirical distribution functions are represented by local parameters `ĥₙ` in a
pseudometric space `H` acting on `𝒳` through a `1`-Lipschitz map `ev` into bounded measurable
functions (`hhat`; e.g. `H` the bounded measurable functions with the supremum distance), and are
asymptotically concentrated on compacta `𝒦` of continuous functions (`htight`). `htight` holds
when `η₀` is continuous (the sheet then has continuous paths). This is not implied by (i)–(ii)
(e.g. `d = 2`, `X = (0, U)`, `U` uniform: `η₀` jumps across `x₁ = 0`); the book assumes it
implicitly through the continuity of `h₀` in the discussion before the corollary.

No example of the hypotheses is formalized: `htight` for the empirical distribution function is
the Donsker theorem with a continuous limit, which is not derived here. -/
theorem tendsto_measure_sup_kendall_sub_empProc_edf [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hle : MeasurableSet {p : 𝒳 × 𝒳 | p.1 ≤ p.2})
    {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s) {a b : ℝ}
    (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ 𝒳) [IsMarkovKernel κ]
    (hlaw : (μ.map (X 0)).map (fun z ↦ ((μ.map (X 0)).real (Iic z), z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s) {H : Type*} [PseudoMetricSpace H]
    {ev : H → 𝒳 → ℝ} (hevm : ∀ h, Measurable (ev h))
    (hevL : ∀ h h' z, |ev h z - ev h' z| ≤ dist h h') (hevB : ∀ h, ∃ M, ∀ z, |ev h z| ≤ M)
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K) (hevc : ∀ h ∈ ⋃₀ 𝒦, Continuous (ev h))
    {hh : ℕ → Ω → H}
    (hhat : ∀ n ω z, ev (hh n ω) z = Real.sqrt n *
      (empDistrib (fun i : Fin n => X i ω) z - (μ.map (X 0)).real (Iic z)))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Icc a b, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, (Iic θ).indicator (1 : ℝ → ℝ)
        (empDistrib (fun j : Fin n => X j ω) (X i ω)) -
          ∫ z, (Iic θ).indicator (1 : ℝ → ℝ) ((μ.map (X 0)).real (Iic z)) ∂(μ.map (X 0))) -
      empProc (μ.map (X 0)) (fun z => (Iic θ).indicator (1 : ℝ → ℝ)
        ((μ.map (X 0)).real (Iic z)) - k₀ θ * (κ θ).real (Ici z))
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set P := μ.map (X 0) with hP
  have : IsProbabilityMeasure P := inferInstance
  have hη₀ : Measurable fun z => P.real (Iic z) := measurable_measureReal_Iic_of_le hle P
  have hmain := tendsto_measure_sup_kendall_sub_empProc_add_deriv hX hind hid hη₀ hk₀m hk₀0
    hk₀K κ hlaw hκ hevm hevL hevB h𝒦 hevc htight hx
  refine hmain.congr fun n => congrArg μ ?_
  ext ω
  simp only [mem_ofPred_eq]
  refine exists_congr fun θ => and_congr_right fun _ => ?_
  have hsum : ∀ i : Fin n, P.real (Iic (X i ω)) + (Real.sqrt n)⁻¹ * ev (hh n ω) (X i ω) =
      empDistrib (fun j : Fin n => X j ω) (X i ω) := fun i => by
    have hn : (Real.sqrt n) ≠ 0 :=
      (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (Fin.pos i).ne')).ne'
    rw [hhat, ← mul_assoc, inv_mul_cancel₀ hn, one_mul, add_sub_cancel]
  have hlin : ∫ y, ev (hh n ω) y ∂κ θ = empProc P (fun z => (κ θ).real (Ici z))
      (fun i : Fin n => X i ω) := by
    simp only [hhat]
    exact integral_sqrt_mul_empDistrib_sub hle P (κ θ) _
  have hgi : Integrable (fun z => k₀ θ * (κ θ).real (Ici z)) P :=
    (Integrable.of_bound (measurable_measureReal_Ici_of_le hle (κ θ)).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ _)).trans (by simp))).const_mul _
  have hfi : Integrable (fun z => (Iic θ).indicator (1 : ℝ → ℝ) (P.real (Iic z))) P :=
    integrable_indicator_Iic_comp hη₀ θ
  have hsplit : empProc P (fun z => (Iic θ).indicator (1 : ℝ → ℝ) (P.real (Iic z)) -
      k₀ θ * (κ θ).real (Ici z)) (fun i : Fin n => X i ω) =
      empProc P ((Iic θ).indicator 1 ∘ fun z => P.real (Iic z)) (fun i : Fin n => X i ω) -
        k₀ θ * empProc P (fun z => (κ θ).real (Ici z)) (fun i : Fin n => X i ω) := by
    rw [← empProc_const_mul]
    exact empProc_sub (g := fun z => (Iic θ).indicator (1 : ℝ → ℝ) (P.real (Iic z)))
      (h := fun z => k₀ θ * (κ θ).real (Ici z)) hfi hgi _
  simp only [hsum, hlin, hsplit]
  constructor <;> intro h <;> convert h using 2 <;> ring

end Corollary

/-! ### Weak convergence of Kendall's process -/

section WeakConvergence

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `|n⁻¹ ∑ᵢ 1_s(gᵢ)| ≤ 1`. -/
theorem abs_inv_mul_sum_indicator_le_one {α : Type*} {n : ℕ} (g : Fin n → α) (s : Set α) :
    |(n : ℝ)⁻¹ * ∑ i, s.indicator (1 : α → ℝ) (g i)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_mul, abs_of_pos (inv_pos.2 hn')]
  have hs : |∑ i, s.indicator (1 : α → ℝ) (g i)| ≤ n :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => abs_indicator_one_le_one s (g i)).trans (by simp))
  calc (n : ℝ)⁻¹ * |∑ i, s.indicator (1 : α → ℝ) (g i)| ≤ (n : ℝ)⁻¹ * n :=
        mul_le_mul_of_nonneg_left hs (inv_pos.2 hn').le
    _ = 1 := inv_mul_cancel₀ hn'.ne'

/-- `|∫ 1_s ∘ U dP| ≤ 1` for a probability measure `P`. -/
theorem abs_integral_indicator_comp_le_one (P : Measure 𝒳) [IsProbabilityMeasure P]
    (U : 𝒳 → ℝ) (s : Set ℝ) : |∫ z, s.indicator (1 : ℝ → ℝ) (U z) ∂P| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := P) (C := 1)
    (f := fun z => s.indicator (1 : ℝ → ℝ) (U z))
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_indicator_one_le_one s (U z))
  simpa [Real.norm_eq_abs] using this

/-- **Kendall's process** `θ ↦ √n(𝕂ₙ(θ) − K₀(θ))` on `T ⊆ ℝ` as an element of `ℓ^∞(T)`, for an
estimator `ηₙ` of `η₀` and a sample `y`: `𝕂ₙ(θ) = n⁻¹ ∑ᵢ 1{ηₙ(yᵢ) ≤ θ}` and
`K₀(θ) = P(η₀ ≤ θ)` (van der Vaart and Wellner (2023), §3.13.4.2, p. 580). -/
noncomputable def kendallProcess (P : Measure 𝒳) [IsProbabilityMeasure P] (η₀ ηₙ : 𝒳 → ℝ)
    (T : Set ℝ) {n : ℕ} (y : Fin n → 𝒳) : LInf T :=
  ⟨fun θ => Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (ηₙ (y i)) -
      ∫ z, (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (η₀ z) ∂P),
    memℓp_infty_iff.2 ⟨Real.sqrt n * 2, by
      rintro _ ⟨θ, rfl⟩
      simp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (Real.sqrt_nonneg _)
      linarith [abs_inv_mul_sum_indicator_le_one (fun i => ηₙ (y i)) (Iic (θ : ℝ)),
        abs_integral_indicator_comp_le_one P η₀ (Iic (θ : ℝ))]⟩⟩

@[simp]
theorem kendallProcess_apply (P : Measure 𝒳) [IsProbabilityMeasure P] (η₀ ηₙ : 𝒳 → ℝ)
    (T : Set ℝ) {n : ℕ} (y : Fin n → 𝒳) (θ : T) :
    kendallProcess P η₀ ηₙ T y θ = Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i, (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (ηₙ (y i)) -
        ∫ z, (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (η₀ z) ∂P) := rfl

variable [TopologicalSpace 𝒳] [OpensMeasurableSpace 𝒳] [Preorder 𝒳] {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

/-- **Corollary 3.13.20** (van der Vaart and Wellner (2023), p. 581): Kendall's process
`√n(𝕂ₙ − K₀)` of the empirical distribution function `η̂ₙ` converges in distribution in
`ℓ^∞[a, b]` to the limit of `(𝔾ₙ f_θ : θ ∈ [a, b])`, the book's `(𝔾_{η₀} f_θ : θ ∈ [a, b])` for
`𝔾_{η₀}` an `η₀`-Brownian bridge, where
`f_θ(x) = 1{η₀(x) ≤ θ} − k₀(θ) E[1{x ≤ X₁} | η₀(X₁) = θ]` and the conditional probability is
`κ(θ)[x, ∞)` under the weakly continuous version `κ`.

Hypotheses: those of `tendsto_measure_sup_kendall_sub_empProc_edf` (the book's (i)–(ii), with the
limit theory of `√n(η̂ₙ − η₀)` taken as the hypothesis `htight`), and, **taken as a hypothesis**,
the weak convergence `hGν` of the empirical process `G` indexed by `{f_θ : θ ∈ [a, b]}` to a
Borel law `ν` on `ℓ^∞[a, b]`, i.e. the Donsker property of this class, which the book uses
without comment (it holds since `{1{η₀ ≤ θ}}` is a VC class and `x ↦ κ(θ)[x, ∞)`, a mixture
of `1{x ≤ y}`, lies in the closed (pointwise sequential) convex hull of `{1{x ≤ y}}`
(Theorem 2.10.3), uniformly bounded by `sup_{[a, b]} k₀`; not derived here).
Under `hGν`, `ν` is by definition the law of the `η₀`-Brownian bridge on `{f_θ}`, which
identifies the limit of `√n(𝕂ₙ − K₀)` as the book's `(𝔾_{η₀} f_θ)`.

The proof is Lemma 1.10.2 (i) (`WeakConv.of_distTendstoOuterProb`) with the asymptotic linearity
`tendsto_measure_sup_kendall_sub_empProc_edf`. No example of the hypotheses is formalized (see
that theorem). -/
theorem weakConv_kendall_edf [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hle : MeasurableSet {p : 𝒳 × 𝒳 | p.1 ≤ p.2})
    {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s) {a b : ℝ}
    (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ 𝒳) [IsMarkovKernel κ]
    (hlaw : (μ.map (X 0)).map (fun z ↦ ((μ.map (X 0)).real (Iic z), z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s) {H : Type*} [PseudoMetricSpace H]
    {ev : H → 𝒳 → ℝ} (hevm : ∀ h, Measurable (ev h))
    (hevL : ∀ h h' z, |ev h z - ev h' z| ≤ dist h h') (hevB : ∀ h, ∃ M, ∀ z, |ev h z| ≤ M)
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K) (hevc : ∀ h ∈ ⋃₀ 𝒦, Continuous (ev h))
    {hh : ℕ → Ω → H}
    (hhat : ∀ n ω z, ev (hh n ω) z = Real.sqrt n *
      (empDistrib (fun i : Fin n => X i ω) z - (μ.map (X 0)).real (Iic z)))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    {ν : Measure (LInf (Icc a b))} [IsProbabilityMeasure ν] {G : ℕ → Ω → LInf (Icc a b)}
    (hG : ∀ n ω (θ : Icc a b), G n ω θ = empProc (μ.map (X 0))
      (fun z => (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) ((μ.map (X 0)).real (Iic z)) -
        k₀ θ * (κ θ).real (Ici z)) (fun i : Fin n => X i ω))
    (hGν : WeakConv (fun _ : ℕ => μ) G atTop ν) :
    WeakConv (fun _ : ℕ => μ) (fun n ω => kendallProcess (μ.map (X 0))
      (fun z => (μ.map (X 0)).real (Iic z)) (empDistrib (fun i : Fin n => X i ω)) (Icc a b)
      (fun i : Fin n => X i ω)) atTop ν := by
  refine hGν.of_distTendstoOuterProb fun ε hε => ?_
  have h4 := tendsto_measure_sup_kendall_sub_empProc_edf hX hind hid hle hk₀m hk₀0 hk₀K κ hlaw
    hκ hevm hevL hevB h𝒦 hevc hhat htight hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun n => zero_le)
    (fun n => measure_mono fun ω hω => ?_)
  by_contra hnot
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
  simp only [Set.mem_ofPred_eq] at hω
  refine absurd hω (not_lt.2 ?_)
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le hε.le fun θ => ?_
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm, hG, kendallProcess_apply]
  exact hnot θ θ.2

end WeakConvergence

/-! ### Non-vacuity -/

section Examples

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Non-vacuity of the asymptotic linearity of Kendall's process**
(`tendsto_measure_sup_kendall_sub_empProc_add_deriv`, and with it the drift linearization
`tendsto_measure_sup_kendall_drift_add_deriv`): for an i.i.d. sample from the uniform law on
`[0, 1]`, `η₀ = id` (conditional law of `X₁` given `X₁ = s`: `δ_s`, weakly continuous; density
`1` on `[0, 1]`) and the random local shift `ĥₙ(z) = Ĥₙ c(z)` with `Ĥₙ = c(X 0)`, a function of
the first observation `X 0`, and the clamp
`c(u) = max 0 (min 1 u)`, uniformly in `θ ∈ [1/4, 3/4]`,
`√n(𝕂ₙ(θ) − θ) = 𝔾ₙ 1{z ≤ θ} − Ĥₙ θ + o_P(1)`, where `𝕂ₙ(θ) = n⁻¹ ∑ᵢ 1{Xᵢ + n^{-1/2}ĥₙ(Xᵢ) ≤ θ}`;
the derivative term `Ĥₙ θ = E[ĥₙ(X₁) | X₁ = θ]` is random and nonzero. -/
theorem tendsto_measure_sup_kendall_sub_empProc_add_deriv_uniform [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hP : μ.map (X 0) = volume.restrict (Icc (0 : ℝ) 1)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Icc (1 / 4 : ℝ) (3 / 4), x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, (Iic θ).indicator (1 : ℝ → ℝ)
        (X i ω + (Real.sqrt n)⁻¹ * (max 0 (min 1 (X 0 ω)) * max 0 (min 1 (X i ω)))) -
          ∫ z, (Iic θ).indicator (1 : ℝ → ℝ) z ∂(μ.map (X 0))) -
      empProc (μ.map (X 0)) ((Iic θ).indicator 1) (fun i : Fin n => X i ω) +
      max 0 (min 1 (X 0 ω)) * θ|}) atTop (𝓝 0) := by
  have hdiag : (μ.map (X 0)).map (fun z ↦ (id z, z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator 1 s)) ⊗ₘ
        Kernel.deterministic id measurable_id := by
    rw [hP]; exact map_diag_uniform_eq_compProd
  have h := tendsto_measure_sup_kendall_sub_empProc_add_deriv hX hind hid measurable_id
    (k₀ := (Icc (0 : ℝ) 1).indicator 1) (measurable_const.indicator measurableSet_Icc)
    (fun s => indicator_nonneg (fun _ _ => zero_le_one) s) (a := 1 / 4) (b := 3 / 4)
    (fun s hs => continuousAt_indicator_Icc_zero_one ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    _ hdiag (fun s _ => isWeaklyContinuous_deterministic measurable_id continuous_id s)
    (H := ℝ) (ev := fun h z => h * max 0 (min 1 z))
    (fun h => (continuous_mul_clamp h).measurable)
    (fun h h' z => abs_mul_clamp_sub_le h h' z)
    (fun h => ⟨|h|, fun z => abs_mul_clamp_le h z⟩) (𝒦 := {Icc 0 1})
    (fun K hK => by rw [mem_singleton_iff.1 hK]; exact isCompact_Icc)
    (fun h _ => continuous_mul_clamp h)
    (hh := fun _ ω => max 0 (min 1 (X 0 ω)))
    (fun ε hε => ⟨Icc 0 1, rfl, fun δ hδ => by
      rw [limsup_measure_clamp_notMem_thickening hδ]; exact zero_le⟩) hx
  refine h.congr fun n => congrArg μ ?_
  ext ω
  simp only [mem_ofPred_eq]
  refine exists_congr fun θ => and_congr_right fun hθ => ?_
  have hθ1 : θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hc : max 0 (min 1 θ) = θ := by
    rw [min_eq_right hθ1.2, max_eq_right hθ1.1]
  rw [Kernel.deterministic_apply, integral_dirac, indicator_of_mem hθ1, Pi.one_apply, one_mul,
    id, hc]
  rfl

end Examples

end EmpiricalProcess
