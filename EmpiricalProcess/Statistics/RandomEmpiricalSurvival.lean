/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalConditional
import EmpiricalProcess.Statistics.RandomEmpiricalUniform
import EmpiricalProcess.VC.Examples
import EmpiricalProcess.VC.Hulls
import EmpiricalProcess.VC.Permanence

/-!
# Random empirical processes: survival functions and Kendall's process

van der Vaart and Wellner (2023), §3.13.3.2 (pp. 577–578) and §3.13.4.2 (pp. 580–581). For an
i.i.d. sample `X₁, X₂, …` with law `P`, a function `η₀ : 𝒳 → ℝ` whose law under `P` is absolutely
continuous, and survival functions `θ(u) = ν_θ[u, ∞)` of measures `ν_θ` of mass at most one,
this file proves conditions (i)–(ii) of Theorem 3.13.9 for the functions `θ ∘ η`, and hence
Lemma 3.13.17 (case `d = 1`) without those conditions as hypotheses, and the random empirical
process part of Corollary 3.13.20 (Kendall's process).

## Method

The book derives (i)–(ii) from Lemma 3.13.14 and the uniform entropy of the convex hull of the
half-line indicators (Corollary 2.6.12). Here the mixture representation
`θ(u) = ∫ 1{u ≤ s} dν_θ(s)` and Fubini give `𝔾ₙ(θ ∘ g) = ∫ 𝔾ₙ 1{g ≤ s} dν_θ(s)`
(`empProc_integral_eq`), so for any family `Θ` (uncountable, without measurability)
`sup_θ |𝔾ₙ(θ ∘ gₙ − θ ∘ η₀)| ≤ sup_s |𝔾ₙ(1{gₙ ≤ s} − 1{η₀ ≤ s})|`
(`exists_lt_abs_empProc_of_lt_abs_empProc_integral`). Right-continuity in `s` reduces the
supremum to rational `s` (`eventually_lt_abs_empProc_of_tendsto`), a countable VC class, so the
library's Lemma 3.13.14 applies; for condition (ii) the windows `[s − eₙ, s + eₙ]` are
approximated from outside by intervals with rational end points and Lemma 3.13.13 applies. The
`L₂(P)` conditions follow from the uniform smallness of the `P ∘ η₀⁻¹`-mass of short intervals
(`exists_pos_forall_measure_Icc_lt`).

## Main results

* `tendsto_measure_sup_empProc_survival_comp_sub` (condition (i)) and
  `tendsto_measure_sup_empProc_survival_window` (condition (ii)), for `|gₙ − η₀| ≤ cₙ → 0`.
* `tendsto_measure_sup_empProc_survival_of_iid`: **Lemma 3.13.17** (p. 577), case `d = 1`.
* `tendsto_measure_sup_empProc_kendall`: **Corollary 3.13.20, partial** (p. 581): the step
  (3.13.2) for Kendall's process uniformly over `θ ∈ [a, b]`, under the book's hypotheses (i)–(ii)
  on the
  density of `η₀(X₁)` and the conditional law of `X₁` given `η₀(X₁)`, with the limit theory of
  `√n(η̂ₙ − η₀)` (the book: an `η₀`-Brownian sheet) taken as a hypothesis (asymptotic tightness
  on compacta of continuous, bounded functions). `tendsto_measure_sup_kendall_sub_drift` gives the
  resulting uniform expansion `√n(𝕂ₙ − K₀) = 𝔾ₙ 1{η₀ ≤ θ} + drift + o_P(1)`.
* `map_prod_eq_compProd_map`: the conditional law of `g(X₁)` given `η₀(X₁)` from that of `X₁`.
* Non-vacuity (uniform law on `[0, 1]`, `η₀ = id`, a sample-dependent local shift):
  `tendsto_measure_sup_empProc_survival_uniform` (Lemma 3.13.17, over all survival functions of
  probability measures on `[1/4, 3/4]`) and `tendsto_measure_sup_empProc_kendall_uniform`
  (the (3.13.2) step of Corollary 3.13.20).

## Deviations from the book

* Conditions (i)–(ii) need only that `P ∘ η₀⁻¹` is absolutely continuous and that the shifts are
  essentially bounded; no entropy bound for convex hulls and no measurability of `Θ` is used.
* Corollary 3.13.20 assumes the density continuous at every point of `[a, b]` (the book: on a
  neighborhood of `[a, b]`).

## Not formalized

* The Brownian-sheet limit of the empirical distribution function and the Donsker theorem for
  `{f_θ}` are not here. The linearization of the drift in probability and Corollary 3.13.20 with
  these two as hypotheses are in `EmpiricalProcess.Statistics.KendallProcess`; both are derived
  for `ℝ^d` (the first under atomless coordinate marginals) in
  `EmpiricalProcess.Statistics.RandomEmpiricalSurvivalBivariate`.
* Lemma 3.13.17 for `d ≥ 2` here; its proof in the book covers only `d = 1`. A corrected form,
  with hypotheses on each coordinate of `η₀(X₁)`, is in
  `EmpiricalProcess.Statistics.RandomEmpiricalSurvivalMulti`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### Integration in a parameter and countable reduction -/

section Reduction

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-- `𝔾ₙ` commutes with integration in a parameter: for a bounded jointly measurable kernel
`k(z, s)` and a finite measure `ν`, `𝔾ₙ(∫ k(·, s) dν(s)) = ∫ 𝔾ₙ k(·, s) dν(s)` (Fubini). -/
theorem empProc_integral_eq [IsFiniteMeasure P] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {k : 𝒳 → ℝ → ℝ} (hk : Measurable (Function.uncurry k)) {C : ℝ}
    (hkC : ∀ z s, |k z s| ≤ C) {n : ℕ} (y : Fin n → 𝒳) :
    empProc P (fun z => ∫ s, k z s ∂ν) y = ∫ s, empProc P (fun z => k z s) y ∂ν := by
  have hint : Integrable (Function.uncurry k) (P.prod ν) :=
    Integrable.of_bound hk.aestronglyMeasurable C (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hkC p.1 p.2)
  have hks : ∀ z, Integrable (k z) ν := fun z =>
    Integrable.of_bound (hk.comp measurable_prodMk_left).aestronglyMeasurable C
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hkC z s)
  have hPs : Integrable (fun s => ∫ z, k z s ∂P) ν := hint.integral_prod_right
  simp only [empProc]
  rw [integral_const_mul, integral_finsetSum (μ := ν) Finset.univ
    (f := fun i a => k (y i) a - ∫ z, k z a ∂P) fun i _ => (hks (y i)).sub hPs]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub (hks _) hPs]
  congr 1
  exact integral_integral_swap hint

/-- **Reduction to a single parameter**: if `|𝔾ₙ(∫ k(·, s) dν(s))| > x` for a measure `ν` of
mass at most one, then `|𝔾ₙ k(·, s)| > x` for some `s`. -/
theorem exists_lt_abs_empProc_of_lt_abs_empProc_integral [IsFiniteMeasure P] {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hν1 : ν univ ≤ 1) {k : 𝒳 → ℝ → ℝ}
    (hk : Measurable (Function.uncurry k)) {C : ℝ} (hkC : ∀ z s, |k z s| ≤ C) {n : ℕ}
    (y : Fin n → 𝒳) {x : ℝ} (hx : 0 ≤ x)
    (h : x < |empProc P (fun z => ∫ s, k z s ∂ν) y|) :
    ∃ s, x < |empProc P (fun z => k z s) y| := by
  by_contra hcon
  push Not at hcon
  rw [empProc_integral_eq hk hkC y] at h
  have hν1' : ν.real univ ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hν1)
  have := norm_integral_le_of_norm_le_const (μ := ν) (C := x)
    (f := fun s => empProc P (fun z => k z s) y)
    (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hcon s)
  rw [Real.norm_eq_abs] at this
  nlinarith [measureReal_nonneg (μ := ν) (s := univ)]

/-- `𝔾ₙ` at a fixed sample is continuous under bounded pointwise convergence. -/
theorem tendsto_empProc_of_tendsto [IsFiniteMeasure P] {f : ℕ → 𝒳 → ℝ} {g : 𝒳 → ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) P) {C : ℝ} (hC : ∀ k z, |f k z| ≤ C)
    (hlim : ∀ z, Tendsto (fun k => f k z) atTop (𝓝 (g z))) {n : ℕ} (y : Fin n → 𝒳) :
    Tendsto (fun k => empProc P (f k) y) atTop (𝓝 (empProc P g y)) := by
  have hint : Tendsto (fun k => ∫ z, f k z ∂P) atTop (𝓝 (∫ z, g z ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C) hf (integrable_const C)
      (fun k => Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC k z)
      (Eventually.of_forall hlim)
  simp only [empProc]
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => (hlim (y i)).sub hint)

/-- If `|𝔾ₙ g| > x` and `fₖ → g` boundedly pointwise, then `|𝔾ₙ fₖ| > x` for all large `k`. -/
theorem eventually_lt_abs_empProc_of_tendsto [IsFiniteMeasure P] {f : ℕ → 𝒳 → ℝ}
    {g : 𝒳 → ℝ} (hf : ∀ k, AEStronglyMeasurable (f k) P) {C : ℝ} (hC : ∀ k z, |f k z| ≤ C)
    (hlim : ∀ z, Tendsto (fun k => f k z) atTop (𝓝 (g z))) {n : ℕ} (y : Fin n → 𝒳) {x : ℝ}
    (h : x < |empProc P g y|) : ∀ᶠ k in atTop, x < |empProc P (f k) y| :=
  ((continuous_abs.tendsto _).comp (tendsto_empProc_of_tendsto hf hC hlim y)).eventually
    (lt_mem_nhds h)

end Reduction

/-! ### Rational approximation of intervals -/

section Rational

/-- Rationals strictly above `t` converging to `t`. -/
theorem exists_seq_rat_gt_tendsto (t : ℝ) :
    ∃ q : ℕ → ℚ, (∀ k, t < q k) ∧ Tendsto (fun k => (q k : ℝ)) atTop (𝓝 t) := by
  choose q hq using fun k : ℕ => exists_rat_btwn (show t < t + 1 / ((k : ℝ) + 1) by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith)
  refine ⟨q, fun k => (hq k).1, ?_⟩
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun k => (hq k).1.le)
    fun k => (hq k).2.le

/-- Rationals strictly below `t` converging to `t`. -/
theorem exists_seq_rat_lt_tendsto (t : ℝ) :
    ∃ q : ℕ → ℚ, (∀ k, (q k : ℝ) < t) ∧ Tendsto (fun k => (q k : ℝ)) atTop (𝓝 t) := by
  obtain ⟨q, hq, hlim⟩ := exists_seq_rat_gt_tendsto (-t)
  refine ⟨fun k => -q k, fun k => by push_cast; linarith [hq k], ?_⟩
  have := hlim.neg
  rw [neg_neg] at this
  simpa using this

/-- Indicators of the half-lines `(−∞, rₖ]` with `rₖ ↓ t`, `rₖ > t`, converge pointwise to the
indicator of `(−∞, t]`. -/
theorem tendsto_indicator_Iic_of_gt {r : ℕ → ℝ} {t : ℝ} (hr : Tendsto r atTop (𝓝 t))
    (hrt : ∀ k, t < r k) (u : ℝ) :
    Tendsto (fun k => (Iic (r k)).indicator (1 : ℝ → ℝ) u) atTop
      (𝓝 ((Iic t).indicator 1 u)) := by
  by_cases hu : u ≤ t
  · refine tendsto_const_nhds.congr fun k => ?_
    rw [indicator_of_mem (show u ∈ Iic t from hu),
      indicator_of_mem (show u ∈ Iic (r k) from hu.trans (hrt k).le)]
  · push Not at hu
    rw [indicator_of_notMem (show u ∉ Iic t from not_le.2 hu)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr.eventually (gt_mem_nhds hu)] with k hk
    rw [indicator_of_notMem (show u ∉ Iic (r k) from fun h' => not_le.2 hk h')]

/-- Indicators of `[pₖ, rₖ]` with `pₖ ↑ l`, `pₖ < l`, and `rₖ ↓ t`, `rₖ > t`, converge pointwise
to the indicator of `[l, t]`. -/
theorem tendsto_indicator_Icc_of_lt_of_gt {p r : ℕ → ℝ} {l t : ℝ} (hp : Tendsto p atTop (𝓝 l))
    (hr : Tendsto r atTop (𝓝 t)) (hpl : ∀ k, p k < l) (hrt : ∀ k, t < r k) (u : ℝ) :
    Tendsto (fun k => (Icc (p k) (r k)).indicator (1 : ℝ → ℝ) u) atTop
      (𝓝 ((Icc l t).indicator 1 u)) := by
  by_cases hu : u ∈ Icc l t
  · refine tendsto_const_nhds.congr fun k => ?_
    rw [indicator_of_mem hu,
      indicator_of_mem (show u ∈ Icc (p k) (r k) from ⟨(hpl k).le.trans hu.1,
        hu.2.trans (hrt k).le⟩)]
  · rw [indicator_of_notMem hu]
    refine tendsto_const_nhds.congr' ?_
    rcases not_and_or.1 hu with h | h
    · push Not at h
      filter_upwards [hp.eventually (lt_mem_nhds h)] with k hk
      rw [indicator_of_notMem (show u ∉ Icc (p k) (r k) from fun h' => not_le.2 hk h'.1)]
    · push Not at h
      filter_upwards [hr.eventually (gt_mem_nhds h)] with k hk
      rw [indicator_of_notMem (show u ∉ Icc (p k) (r k) from fun h' => not_le.2 hk h'.2)]

end Rational

/-! ### Pointwise bounds, short intervals, VC classes -/

section Bounds

/-- An indicator with values in `{0, 1}` has absolute value at most one. -/
private theorem abs_indicator_one_le {α : Type*} (s : Set α) (u : α) :
    |s.indicator (1 : α → ℝ) u| ≤ 1 := by
  by_cases hu : u ∈ s
  · rw [indicator_of_mem hu]; simp
  · rw [indicator_of_notMem hu]; simp

/-- `|a − b| ≤ 2` for `|a|, |b| ≤ 1`. -/
theorem abs_sub_le_two_of_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a - b| ≤ 2 := by
  have := abs_sub a b
  linarith

/-- If `|a − b| ≤ c`, the indicators of `(−∞, q]` at `a` and `b` differ only when
`b ∈ [q − c, q + c]`. -/
theorem abs_indicator_Iic_sub_le {a b q c : ℝ} (h : |a - b| ≤ c) :
    |(Iic q).indicator (1 : ℝ → ℝ) a - (Iic q).indicator 1 b| ≤
      (Icc (q - c) (q + c)).indicator 1 b := by
  have hc : 0 ≤ c := (abs_nonneg _).trans h
  rw [abs_le] at h
  have h0 : (0 : ℝ) ≤ (Icc (q - c) (q + c)).indicator 1 b :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  rcases le_or_gt a q with ha | ha <;> rcases le_or_gt b q with hb | hb
  · rw [indicator_of_mem (show a ∈ Iic q from ha), indicator_of_mem (show b ∈ Iic q from hb)]
    simpa using h0
  · rw [indicator_of_mem (show a ∈ Iic q from ha),
      indicator_of_notMem (show b ∉ Iic q from not_le.2 hb),
      indicator_of_mem (show b ∈ Icc (q - c) (q + c) from ⟨by linarith, by linarith⟩)]
    simp
  · rw [indicator_of_notMem (show a ∉ Iic q from not_le.2 ha),
      indicator_of_mem (show b ∈ Iic q from hb),
      indicator_of_mem (show b ∈ Icc (q - c) (q + c) from ⟨by linarith, by linarith⟩)]
    simp
  · rw [indicator_of_notMem (show a ∉ Iic q from not_le.2 ha),
      indicator_of_notMem (show b ∉ Iic q from not_le.2 hb)]
    simpa using h0

/-- If `|a − b| ≤ c`, the indicator of `[p, r]` at `a` is at most that of `[p − c, r + c]` at
`b`. -/
theorem abs_indicator_Icc_le {a b p r c : ℝ} (h : |a - b| ≤ c) :
    |(Icc p r).indicator (1 : ℝ → ℝ) a| ≤ (Icc (p - c) (r + c)).indicator 1 b := by
  rw [abs_le] at h
  by_cases ha : a ∈ Icc p r
  · rw [indicator_of_mem ha, indicator_of_mem (show b ∈ Icc (p - c) (r + c) from
      ⟨by linarith [ha.1], by linarith [ha.2]⟩)]
    simp
  · rw [indicator_of_notMem ha]
    rw [abs_zero]; exact indicator_nonneg (fun _ _ => zero_le_one) _

/-- **Short intervals have uniformly small mass** under a finite measure on `ℝ` that is
absolutely continuous with respect to Lebesgue measure. -/
theorem exists_pos_forall_measure_Icc_lt {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ ≪ volume) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ > 0, ∀ p r : ℝ, r - p < δ → ρ (Icc p r) < ε := by
  have hwd := Measure.withDensity_rnDeriv_eq ρ volume hρ
  have hfin : ∫⁻ x, ρ.rnDeriv volume x ∂volume ≠ ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwd]
    exact measure_ne_top _ _
  obtain ⟨δ', hδ', h⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin hε
  have hm : min δ' 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hm0 : 0 < min δ' 1 := lt_min hδ' one_pos
  refine ⟨(min δ' 1).toReal, ENNReal.toReal_pos hm0.ne' hm, fun p r hpr => ?_⟩
  rw [← hwd, withDensity_apply _ measurableSet_Icc]
  refine h _ (lt_of_lt_of_le ?_ (min_le_left _ 1))
  rw [Real.volume_Icc]
  rcases le_or_gt 0 (r - p) with h0 | h0
  · exact (ENNReal.ofReal_lt_iff_lt_toReal h0 hm).2 hpr
  · rw [ENNReal.ofReal_of_nonpos h0.le]; exact hm0

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-- An `L₂(P)` bound from domination by an indicator: if `|f| ≤ 1_s` almost everywhere and
`P(s) < ε²`, then `‖f‖_{P,2} < ε`. -/
theorem eLpNorm_lt_of_abs_le_indicator {f : 𝒳 → ℝ} (hf : AEStronglyMeasurable f P)
    {s : Set 𝒳} (hs : MeasurableSet s) (hfs : ∀ᵐ z ∂P, |f z| ≤ s.indicator 1 z) {ε : ℝ}
    (hε : 0 < ε) (hPs : P s < ENNReal.ofReal (ε ^ 2)) :
    eLpNorm f 2 P < ENNReal.ofReal ε := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  calc eLpNorm f 2 P ≤ eLpNorm (s.indicator fun _ => (1 : ℝ)) 2 P :=
        eLpNorm_mono_ae_real hf (hfs.mono fun z hz => by rw [Real.norm_eq_abs]; exact hz)
    _ = P s ^ (1 / (2 : ℝ≥0∞).toReal) := by
        rw [eLpNorm_indicator_const hs.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top]
        simp
    _ < ENNReal.ofReal (ε ^ 2) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        ENNReal.rpow_lt_rpow hPs (by rw [h2]; norm_num)
    _ = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by rw [h2]; norm_num), h2,
          ← Real.sqrt_eq_rpow, Real.sqrt_sq hε.le]

end Bounds

section VC

/-- The indicators of the half-lines `(−∞, t]` form a VC-subgraph class. -/
theorem isVCSubgraph_range_indicator_Iic :
    IsVCSubgraph (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) :=
  (isVCSubgraph_indicatorClass isVCClass_Iic).mono (by
    rintro _ ⟨t, rfl⟩; exact ⟨Iic t, ⟨t, rfl⟩, rfl⟩)

/-- The half-lines `[t, ∞)` form a VC-class (the half-lines `(−∞, t]` of the order dual). -/
theorem isVCClass_range_Ici_real : IsVCClass (range (Ici : ℝ → Set ℝ)) :=
  isVCClass_Iic (α := ℝᵒᵈ)

/-- The indicators of the closed intervals `[p, r]` form a VC-subgraph class. -/
theorem isVCSubgraph_range_indicator_Icc :
    IsVCSubgraph (range fun pr : ℝ × ℝ => (Icc pr.1 pr.2).indicator (1 : ℝ → ℝ)) :=
  (isVCSubgraph_indicatorClass (isVCClass_range_Ici_real.inter isVCClass_Iic)).mono (by
    rintro _ ⟨⟨p, r⟩, rfl⟩
    exact ⟨Icc p r, ⟨Ici p, ⟨p, rfl⟩, Iic r, ⟨r, rfl⟩, Ici_inter_Iic⟩, rfl⟩)

end VC

/-! ### Survival functions as mixtures of indicators -/

section Mixture

/-- `∫ 1{u ≤ s} dν(s) = ν[u, ∞)`. -/
theorem integral_indicator_Iic_param (ν : Measure ℝ) [IsFiniteMeasure ν] (u : ℝ) :
    ∫ s, (Iic s).indicator (1 : ℝ → ℝ) u ∂ν = ν.real (Ici u) := by
  have : (fun s => (Iic s).indicator (1 : ℝ → ℝ) u) = (Ici u).indicator 1 := by
    funext s
    by_cases h : u ≤ s
    · rw [indicator_of_mem (show u ∈ Iic s from h), indicator_of_mem (show s ∈ Ici u from h)]; rfl
    · rw [indicator_of_notMem (show u ∉ Iic s from h),
        indicator_of_notMem (show s ∉ Ici u from h)]
  rw [this, integral_indicator_one measurableSet_Ici]

/-- `s ↦ 1{u ≤ s}` is integrable for a finite measure. -/
theorem integrable_indicator_Iic_param (ν : Measure ℝ) [IsFiniteMeasure ν] (u : ℝ) :
    Integrable (fun s => (Iic s).indicator (1 : ℝ → ℝ) u) ν := by
  have : (fun s => (Iic s).indicator (1 : ℝ → ℝ) u) = (Ici u).indicator 1 := by
    funext s
    by_cases h : u ≤ s
    · rw [indicator_of_mem (show u ∈ Iic s from h), indicator_of_mem (show s ∈ Ici u from h)]; rfl
    · rw [indicator_of_notMem (show u ∉ Iic s from h),
        indicator_of_notMem (show s ∉ Ici u from h)]
  rw [this]
  exact (integrable_const 1).indicator measurableSet_Ici

/-- `∫ 1{s − e ≤ u ≤ s + e} dν(s) = ν[u − e, u + e]`. -/
theorem integral_indicator_Icc_param (ν : Measure ℝ) [IsFiniteMeasure ν] (u e : ℝ) :
    ∫ s, (Icc (s - e) (s + e)).indicator (1 : ℝ → ℝ) u ∂ν = ν.real (Icc (u - e) (u + e)) := by
  have : (fun s => (Icc (s - e) (s + e)).indicator (1 : ℝ → ℝ) u) =
      (Icc (u - e) (u + e)).indicator 1 := by
    funext s
    by_cases h : s - e ≤ u ∧ u ≤ s + e
    · rw [indicator_of_mem (show u ∈ Icc (s - e) (s + e) from h),
        indicator_of_mem (show s ∈ Icc (u - e) (u + e) from
          ⟨by linarith [h.2], by linarith [h.1]⟩)]; rfl
    · rw [indicator_of_notMem (show u ∉ Icc (s - e) (s + e) from h),
        indicator_of_notMem (show s ∉ Icc (u - e) (u + e) from fun h' =>
          h ⟨by linarith [h'.2], by linarith [h'.1]⟩)]
  rw [this, integral_indicator_one measurableSet_Icc]

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `(z, s) ↦ 1{g(z) ≤ s}` is jointly measurable. -/
theorem measurable_indicator_Iic_param {g : 𝒳 → ℝ} (hg : Measurable g) :
    Measurable fun p : 𝒳 × ℝ => (Iic p.2).indicator (1 : ℝ → ℝ) (g p.1) := by
  have : (fun p : 𝒳 × ℝ => (Iic p.2).indicator (1 : ℝ → ℝ) (g p.1)) =
      fun p => if g p.1 ≤ p.2 then 1 else 0 := by
    funext p; simp [indicator_apply]
  rw [this]
  exact Measurable.ite (measurableSet_le (hg.comp measurable_fst) measurable_snd)
    measurable_const measurable_const

/-- `(z, s) ↦ 1{s − e ≤ g(z) ≤ s + e}` is jointly measurable. -/
theorem measurable_indicator_Icc_param {g : 𝒳 → ℝ} (hg : Measurable g) (e : ℝ) :
    Measurable fun p : 𝒳 × ℝ => (Icc (p.2 - e) (p.2 + e)).indicator (1 : ℝ → ℝ) (g p.1) := by
  have : (fun p : 𝒳 × ℝ => (Icc (p.2 - e) (p.2 + e)).indicator (1 : ℝ → ℝ) (g p.1)) =
      fun p => if p.2 - e ≤ g p.1 ∧ g p.1 ≤ p.2 + e then 1 else 0 := by
    funext p; simp [indicator_apply]
  rw [this]
  exact Measurable.ite ((measurableSet_le (measurable_snd.sub_const _)
    (hg.comp measurable_fst)).inter
    (measurableSet_le (hg.comp measurable_fst) (measurable_snd.add_const _)))
    measurable_const measurable_const

end Mixture

/-! ### Conditions (i)–(ii) of Theorem 3.13.9 for survival functions -/

section Conditions

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → 𝒳}

/-- **Condition (i) of Theorem 3.13.9 for survival functions** (van der Vaart and Wellner
(2023), proof of Lemma 3.13.17, p. 578), for an i.i.d. sample with law `P = μ ∘ X₀⁻¹`: let
`η₀ : 𝒳 → ℝ` have a law `P ∘ η₀⁻¹` absolutely continuous with respect to Lebesgue measure, and
let `gₙ : 𝒳 → ℝ` be measurable with `|gₙ − η₀| ≤ cₙ` `P`-almost everywhere, `cₙ → 0`. Then,
uniformly over all survival functions `θ(u) = ν_θ[u, ∞)` of measures `ν_θ` of mass at most one,
`sup_θ |𝔾ₙ(θ ∘ gₙ − θ ∘ η₀)| → 0` in outer probability.

The family `Θ` is arbitrary (no measurability or countability). The proof writes
`θ ∘ gₙ − θ ∘ η₀ = ∫ (1{gₙ ≤ s} − 1{η₀ ≤ s}) dν_θ(s)`, so that by Fubini the supremum over `θ`
is at most the supremum over the half-line indicators `1_{(−∞, s]}`; by right-continuity in `s`
this is the supremum over rational `s`, a countable VC class, to which Lemma 3.13.14
(`RandomEmpirical.tendsto_measure_sup_empProc_comp_of_uniformEntropy`) applies. The book
instead bounds the uniform entropy of the convex hull of the indicators (Corollary 2.6.12);
the mixture representation makes this unnecessary. With `gₙ = η₀ + n^{-1/2} h₀` and `h₀`
bounded this is condition (i) for each `h₀`. -/
theorem tendsto_measure_sup_empProc_survival_comp_sub [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {η₀ : 𝒳 → ℝ} (hη₀ : Measurable η₀)
    (hac : (μ.map (X 0)).map η₀ ≪ volume) {g : ℕ → 𝒳 → ℝ} (hg : ∀ n, Measurable (g n))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hgc : ∀ n, ∀ᵐ z ∂(μ.map (X 0)), |g n z - η₀ z| ≤ c n)
    {Θ : Type*} (ν : Θ → Measure ℝ) [∀ θ, IsFiniteMeasure (ν θ)] (hν1 : ∀ θ, ν θ univ ≤ 1)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ, x < |empProc (μ.map (X 0))
      ((fun z ↦ (ν θ).real (Ici (g n z))) - fun z ↦ (ν θ).real (Ici (η₀ z)))
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set P := μ.map (X 0) with hP
  have : IsProbabilityMeasure P := inferInstance
  have : IsFiniteMeasure (P.map η₀) := inferInstance
  set Φ : Set (ℝ → ℝ) := range fun q : ℚ => (Iic (q : ℝ)).indicator (1 : ℝ → ℝ) with hΦ
  have hΦm : ∀ φ ∈ Φ, Measurable φ := by
    rintro _ ⟨q, rfl⟩; exact measurable_const.indicator measurableSet_Iic
  have hΦb : ∀ φ ∈ Φ, ∀ u, |φ u| ≤ (fun _ : ℝ => (1 : ℝ)) u := by
    rintro _ ⟨q, rfl⟩ u; exact abs_indicator_one_le _ _
  have hΦvc : IsVCSubgraph Φ := isVCSubgraph_range_indicator_Iic.mono (by
    rintro _ ⟨q, rfl⟩; exact ⟨(q : ℝ), rfl⟩)
  have hone := RandomEmpirical.eLpNorm_one_two_eq_one P
  have hmain := RandomEmpirical.tendsto_measure_sup_empProc_comp_of_uniformEntropy hX hind hid
    (countable_range _) hΦm (env := fun _ => 1) measurable_const (fun _ => zero_le_one) hΦb
    (tendsto_uniformEntropyIntegral_of_isVCClass hΦvc hΦm measurable_const hΦb) hη₀ hg
    (show eLpNorm (fun _ : 𝒳 => (1 : ℝ)) 2 P ≠ ⊤ by rw [hone]; exact ENNReal.one_ne_top)
    (C := 1)
    (fun n => show eLpNorm (fun _ : 𝒳 => (1 : ℝ)) 2 P ≤ ENNReal.ofReal 1 by
      rw [hone, ENNReal.ofReal_one])
    (fun ε hε => RandomEmpirical.tendsto_lintegral_indicator_sq measurable_const (by simp) hε)
    ?_ hx
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmain
      (fun _ => zero_le) fun n => measure_mono ?_
    rintro ω ⟨θ, hθ⟩
    set y : Fin n → 𝒳 := fun i => X i ω
    set k : 𝒳 → ℝ → ℝ := fun z s =>
      (Iic s).indicator (1 : ℝ → ℝ) (g n z) - (Iic s).indicator 1 (η₀ z) with hk
    have hkm : Measurable (Function.uncurry k) :=
      (measurable_indicator_Iic_param (hg n)).sub (measurable_indicator_Iic_param hη₀)
    have hkb : ∀ z s, |k z s| ≤ 2 := fun z s =>
      abs_sub_le_two_of_abs_le_one (abs_indicator_one_le _ _) (abs_indicator_one_le _ _)
    have hfun : ((fun z ↦ (ν θ).real (Ici (g n z))) - fun z ↦ (ν θ).real (Ici (η₀ z))) =
        fun z => ∫ s, k z s ∂(ν θ) := by
      funext z
      rw [Pi.sub_apply, integral_sub (integrable_indicator_Iic_param _ _)
        (integrable_indicator_Iic_param _ _), integral_indicator_Iic_param,
        integral_indicator_Iic_param]
    rw [hfun] at hθ
    obtain ⟨s, hs⟩ := exists_lt_abs_empProc_of_lt_abs_empProc_integral (hν1 θ) hkm hkb y hx.le hθ
    obtain ⟨q, hq, hql⟩ := exists_seq_rat_gt_tendsto s
    obtain ⟨j, hj⟩ := (eventually_lt_abs_empProc_of_tendsto (P := P)
      (f := fun j => (Iic ((q j : ℚ) : ℝ)).indicator (1 : ℝ → ℝ) ∘ g n -
        (Iic ((q j : ℚ) : ℝ)).indicator (1 : ℝ → ℝ) ∘ η₀)
      (fun j => (((measurable_const.indicator measurableSet_Iic).comp (hg n)).sub
        ((measurable_const.indicator measurableSet_Iic).comp hη₀)).aestronglyMeasurable)
      (C := 2) (fun j z => abs_sub_le_two_of_abs_le_one (abs_indicator_one_le _ _)
        (abs_indicator_one_le _ _))
      (fun z => (tendsto_indicator_Iic_of_gt hql hq (g n z)).sub
        (tendsto_indicator_Iic_of_gt hql hq (η₀ z))) y hs).exists
    exact ⟨_, ⟨q j, rfl⟩, hj⟩
  · intro ε hε
    obtain ⟨δ, hδ, hI⟩ := exists_pos_forall_measure_Icc_lt hac
      (ε := ENNReal.ofReal (ε ^ 2)) (ENNReal.ofReal_pos.2 (by positivity)).ne'
    filter_upwards [hc.eventually (gt_mem_nhds (half_pos hδ))] with n hn
    rintro _ ⟨q, rfl⟩
    refine eLpNorm_lt_of_abs_le_indicator
      ((((measurable_const.indicator measurableSet_Iic).comp (hg n)).sub
        ((measurable_const.indicator measurableSet_Iic).comp hη₀)).aestronglyMeasurable)
      (s := η₀ ⁻¹' Icc ((q : ℝ) - c n) ((q : ℝ) + c n)) (hη₀ measurableSet_Icc)
      ((hgc n).mono fun z hz => ?_) hε ?_
    · exact abs_indicator_Iic_sub_le (q := (q : ℝ)) hz
    · rw [← Measure.map_apply hη₀ measurableSet_Icc]
      exact hI _ _ (by linarith)

/-- **Condition (ii) of Theorem 3.13.9 for survival functions** (van der Vaart and Wellner
(2023), proof of Lemma 3.13.17, p. 578), for an i.i.d. sample with law `P = μ ∘ X₀⁻¹`: let
`η₀ : 𝒳 → ℝ` have a law `P ∘ η₀⁻¹` absolutely continuous with respect to Lebesgue measure, let
`Uₙ : 𝒳 → ℝ` be measurable with `|Uₙ − η₀| ≤ cₙ` `P`-almost everywhere, and let `cₙ → 0`,
`eₙ → 0`. Then, uniformly over all measures `ν_θ` of mass at most one,
`sup_θ |𝔾ₙ ν_θ[Uₙ − eₙ, Uₙ + eₙ]| → 0` in outer probability.

With `Uₙ = η₀ + n^{-1/2} h₀` and `eₙ = δ n^{-1/2}` the functions `ν_θ[Uₙ − eₙ, Uₙ + eₙ]` are the
book's envelopes `F_{n,θ,h₀,δ}`, and this is condition (ii) for each `h₀` and `δ`. The proof
writes `ν_θ[Uₙ − eₙ, Uₙ + eₙ] = ∫ 1{s − eₙ ≤ Uₙ ≤ s + eₙ} dν_θ(s)`, reduces by Fubini to the
indicators of the intervals `[s − eₙ, s + eₙ]`, approximates these from outside by intervals
with rational end points, and applies Lemma 3.13.13
(`RandomEmpirical.tendsto_measure_sup_empProc_of_uniformEntropy_envelope`) to the countable
classes of indicators of `Uₙ ∈ [p, r]`, `p, r ∈ ℚ`, `r − p ≤ 2eₙ + 1/(n + 1)`: they lie in the
composition with `Uₙ` of the VC class of interval indicators, and their `L₂(P)` norms are at
most `P(η₀ ∈ [p − cₙ, r + cₙ])^{1/2} → 0` uniformly. -/
theorem tendsto_measure_sup_empProc_survival_window [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {η₀ : 𝒳 → ℝ} (hη₀ : Measurable η₀)
    (hac : (μ.map (X 0)).map η₀ ≪ volume) {U : ℕ → 𝒳 → ℝ} (hU : ∀ n, Measurable (U n))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hUc : ∀ n, ∀ᵐ z ∂(μ.map (X 0)), |U n z - η₀ z| ≤ c n) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0))
    {Θ : Type*} (ν : Θ → Measure ℝ) [∀ θ, IsFiniteMeasure (ν θ)] (hν1 : ∀ θ, ν θ univ ≤ 1)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ, x < |empProc (μ.map (X 0))
      (fun z ↦ (ν θ).real (Icc (U n z - e n) (U n z + e n))) (fun i : Fin n => X i ω)|})
      atTop (𝓝 0) := by
  set P := μ.map (X 0) with hP
  have : IsProbabilityMeasure P := inferInstance
  have : IsFiniteMeasure (P.map η₀) := inferInstance
  set w : ℕ → ℝ := fun n => 2 * e n + 1 / ((n : ℝ) + 1) with hw
  set D : ℕ → Set (𝒳 → ℝ) := fun n => {f | ∃ p r : ℚ, (r : ℝ) - p ≤ w n ∧
    f = (Icc (p : ℝ) r).indicator (1 : ℝ → ℝ) ∘ U n} with hD
  set Ψ : Set (ℝ → ℝ) := range fun pr : ℝ × ℝ => (Icc pr.1 pr.2).indicator (1 : ℝ → ℝ)
    with hΨ
  have hΨm : ∀ φ ∈ Ψ, Measurable φ := by
    rintro _ ⟨pr, rfl⟩; exact measurable_const.indicator measurableSet_Icc
  have hΨb : ∀ φ ∈ Ψ, ∀ u, |φ u| ≤ (fun _ : ℝ => (1 : ℝ)) u := by
    rintro _ ⟨pr, rfl⟩ u; exact abs_indicator_one_le _ _
  have hΨJ := tendsto_uniformEntropyIntegral_of_isVCClass isVCSubgraph_range_indicator_Icc hΨm
    measurable_const hΨb
  have hsub : ∀ n, D n ⊆ (fun φ => φ ∘ U n) '' Ψ := by
    rintro n _ ⟨p, r, -, rfl⟩
    exact ⟨_, ⟨((p : ℝ), (r : ℝ)), rfl⟩, rfl⟩
  have hDm : ∀ n, ∀ f ∈ D n, Measurable f := by
    rintro n _ ⟨p, r, -, rfl⟩
    exact (measurable_const.indicator measurableSet_Icc).comp (hU n)
  have hone := RandomEmpirical.eLpNorm_one_two_eq_one P
  have hmain := RandomEmpirical.tendsto_measure_sup_empProc_of_uniformEntropy_envelope hX hind
    hid (D := D) (F := fun _ _ => 1)
    (fun n => ((countable_range fun pr : ℚ × ℚ =>
      (Icc (pr.1 : ℝ) pr.2).indicator (1 : ℝ → ℝ) ∘ U n)).mono (by
        rintro _ ⟨p, r, -, rfl⟩; exact ⟨(p, r), rfl⟩))
    hDm (fun _ => measurable_const) (fun _ _ => zero_le_one)
    (by rintro n _ ⟨p, r, -, rfl⟩ z; exact abs_indicator_one_le _ _) (C := 1)
    (fun _ => by rw [hone, ENNReal.ofReal_one])
    (fun ε hε => RandomEmpirical.tendsto_lintegral_indicator_sq measurable_const (by simp) hε)
    (fun δs hpos hlim => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hΨJ.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hpos⟩))
      (fun _ => zero_le) fun n => (uniformEntropyIntegral_mono_set (hsub n) _ _).trans
        (RandomEmpirical.uniformEntropyIntegral_comp_le hΨm measurable_const (hU n) _))
    ?_ hx
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmain
      (fun _ => zero_le) fun n => measure_mono ?_
    rintro ω ⟨θ, hθ⟩
    set y : Fin n → 𝒳 := fun i => X i ω
    set k : 𝒳 → ℝ → ℝ := fun z s =>
      (Icc (s - e n) (s + e n)).indicator (1 : ℝ → ℝ) (U n z) with hk
    have hkm : Measurable (Function.uncurry k) := measurable_indicator_Icc_param (hU n) (e n)
    have hkb : ∀ z s, |k z s| ≤ 1 := fun z s => abs_indicator_one_le _ _
    have hfun : (fun z ↦ (ν θ).real (Icc (U n z - e n) (U n z + e n))) =
        fun z => ∫ s, k z s ∂(ν θ) := by
      funext z
      rw [integral_indicator_Icc_param]
    rw [hfun] at hθ
    obtain ⟨s, hs⟩ := exists_lt_abs_empProc_of_lt_abs_empProc_integral (hν1 θ) hkm hkb y hx.le hθ
    obtain ⟨p, hp, hpl⟩ := exists_seq_rat_lt_tendsto (s - e n)
    obtain ⟨r, hr, hrl⟩ := exists_seq_rat_gt_tendsto (s + e n)
    have hev := eventually_lt_abs_empProc_of_tendsto (P := P)
      (f := fun j => (Icc ((p j : ℚ) : ℝ) ((r j : ℚ) : ℝ)).indicator (1 : ℝ → ℝ) ∘ U n)
      (fun j => ((measurable_const.indicator measurableSet_Icc).comp (hU n)).aestronglyMeasurable)
      (C := 1) (fun j z => abs_indicator_one_le _ _)
      (fun z => tendsto_indicator_Icc_of_lt_of_gt hpl hrl hp hr (U n z)) y hs
    have hwid : ∀ᶠ j in atTop, ((r j : ℚ) : ℝ) - (p j : ℚ) ≤ w n := by
      have hlim := hrl.sub hpl
      have hlt : (s + e n) - (s - e n) < w n := by
        simp only [hw]; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with j hj using hj.le
    obtain ⟨j, hj, hjw⟩ := (hev.and hwid).exists
    exact ⟨_, ⟨p j, r j, hjw, rfl⟩, hj⟩
  · intro ε hε
    obtain ⟨δ, hδ, hI⟩ := exists_pos_forall_measure_Icc_lt hac
      (ε := ENNReal.ofReal (ε ^ 2)) (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hlim : Tendsto (fun n => w n + 2 * c n) atTop (𝓝 0) := by
      have := ((he.const_mul 2).add tendsto_one_div_add_atTop_nhds_zero_nat).add
        (hc.const_mul 2)
      simp only [mul_zero, add_zero] at this
      exact this
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
    rintro _ ⟨p, r, hpr, rfl⟩
    refine eLpNorm_lt_of_abs_le_indicator
      (((measurable_const.indicator measurableSet_Icc).comp (hU n)).aestronglyMeasurable)
      (s := η₀ ⁻¹' Icc ((p : ℝ) - c n) ((r : ℝ) + c n)) (hη₀ measurableSet_Icc)
      ((hUc n).mono fun z hz => ?_) hε ?_
    · exact abs_indicator_Icc_le hz
    · rw [← Measure.map_apply hη₀ measurableSet_Icc]
      exact hI _ _ (by linarith)

end Conditions

/-! ### Lemma 3.13.17 -/

section Lemma

open Metric

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → 𝒳}

/-- The law of `η₀` is absolutely continuous when the joint law of `(η₀, Y)` is
`f(s) ds ⊗ κ(s, dy)` for a Markov kernel `κ`. -/
theorem map_absolutelyContinuous_of_map_prod_eq_compProd {P : Measure 𝒳} {η₀ Y : 𝒳 → ℝ}
    (hη₀ : Measurable η₀) (hY : Measurable Y) {f : ℝ → ℝ} {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    [SFinite (volume.withDensity fun s ↦ ENNReal.ofReal (f s))]
    (hlaw : P.map (fun z ↦ (η₀ z, Y z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f s)) ⊗ₘ κ) :
    P.map η₀ ≪ volume := by
  rw [← Measure.fst_map_prodMk hη₀ hY, hlaw, Measure.fst_compProd]
  exact withDensity_absolutelyContinuous _ _

/-- **Lemma 3.13.17** (van der Vaart and Wellner (2023), p. 577), case `d = 1`, for an i.i.d.
sample `X₁, X₂, …` with law `P = μ ∘ X₀⁻¹`, with conditions (i)–(ii) of Theorem 3.13.9
discharged. Let `Θ` be any family of survival functions `θ(u) = ν_θ[u, ∞)` of subprobability
measures `ν_θ` concentrated on `[a, b]`, let `η₀(X₁)` have a Lebesgue density `f` continuous at
every point of `[a, b]`, and let the local parameters `ĥₙ` (the book's `√n(η̂ₙ − η₀)`)
be asymptotically
concentrated on the compacta `𝒦`, each `h₀ ∈ ⋃ 𝒦` (acting through `ev h₀`, essentially bounded)
having a conditional law `κ_{h₀}` of `h₀(X₁)` given `η₀(X₁) = s` that is weakly continuous at
every point of `[a, b]`. Then `sup_θ |𝔾ₙ(θ(η₀ + n^{-1/2}ĥₙ) − θ(η₀))| → 0` in outer probability.

This is `tendsto_measure_sup_empProc_survival` (the reduction to Theorem 3.13.9, with the
envelope inequality and condition (iii) through Lemma 3.13.19) with its hypotheses `hi`, `hii`
proved: condition (i) by `tendsto_measure_sup_empProc_survival_comp_sub` and condition (ii) by
`tendsto_measure_sup_empProc_survival_window`, each needing only that the law of `η₀(X₁)` is
absolutely continuous (implied by the density hypothesis) and that `ev h₀` is essentially
bounded.

Deviations from the book: as for `tendsto_measure_sup_empProc_survival` (asymptotic tightness on
`𝒦` in place of weak convergence to a tight limit on a `σ`-compact `H₀`; local parameters in a
pseudometric space acting through a `1`-Lipschitz `ev`; `ν_θ` concentrated on the closed interval
`[a, b]`; continuity of `f` and weak continuity of `κ_{h₀}` only on `[a, b]`; `Θ` is an arbitrary
family, with no measurability). The book's route to conditions (i)–(ii), the uniform entropy of
the convex hull of the half-line indicators (Corollary 2.6.12) and Lemma 3.13.14 for that hull,
is replaced by the mixture representation `θ = ∫ 1_{(−∞, s]} dν_θ(s)`, which reduces both
conditions to countable VC classes of indicators. Book gaps (density hypothesis stated only in
the text; the case `d ≥ 2`) are recorded at `tendsto_measure_sup_empProc_survival`; a corrected
form for `d ≥ 2` is in `EmpiricalProcess.Statistics.RandomEmpiricalSurvivalMulti`. -/
theorem tendsto_measure_sup_empProc_survival_of_iid [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {η₀ : 𝒳 → ℝ}
    (hη₀ : Measurable η₀) {f : ℝ → ℝ} (hfm : Measurable f) (hf0 : ∀ s, 0 ≤ f s) {a b : ℝ}
    (hfK : ∀ s ∈ Icc a b, ContinuousAt f s) {H : Type*} [PseudoMetricSpace H]
    {ev : H → 𝒳 → ℝ} (hevm : ∀ h, Measurable (ev h))
    (hevL : ∀ h h' z, |ev h z - ev h' z| ≤ dist h h')
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K)
    (hevb : ∀ h ∈ ⋃₀ 𝒦, ∃ M, ∀ᵐ z ∂(μ.map (X 0)), |ev h z| ≤ M)
    (κ : H → Kernel ℝ ℝ) [∀ h, IsMarkovKernel (κ h)]
    (hlaw : ∀ h ∈ ⋃₀ 𝒦, (μ.map (X 0)).map (fun z ↦ (η₀ z, ev h z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f s)) ⊗ₘ κ h)
    (hκ : ∀ h ∈ ⋃₀ 𝒦, ∀ s ∈ Icc a b, IsWeaklyContinuousAt (κ h) s)
    {Θ : Type*} (ν : Θ → Measure ℝ) [∀ θ, IsFiniteMeasure (ν θ)] (hν1 : ∀ θ, ν θ univ ≤ 1)
    (hνab : ∀ θ, ν θ (Icc a b)ᶜ = 0) {hh : ℕ → Ω → H}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ, x < |empProc (μ.map (X 0))
      ((fun z ↦ (ν θ).real (Ici (η₀ z + (Real.sqrt n)⁻¹ * ev (hh n ω) z))) -
        fun z ↦ (ν θ).real (Ici (η₀ z))) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map (X 0)) := inferInstance
  have hs0 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hshift : ∀ h₀ ∈ ⋃₀ 𝒦, ∃ M, ∀ n : ℕ, ∀ᵐ z ∂(μ.map (X 0)),
      |(η₀ z + (Real.sqrt n)⁻¹ * ev h₀ z) - η₀ z| ≤ (Real.sqrt n)⁻¹ * M := by
    intro h₀ hh₀
    obtain ⟨M, hM⟩ := hevb h₀ hh₀
    refine ⟨M, fun n => hM.mono fun z hz => ?_⟩
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left hz (inv_nonneg.2 (Real.sqrt_nonneg _))
  refine tendsto_measure_sup_empProc_survival hη₀ hfm hf0 hfK hevm hevL h𝒦 hevb κ hlaw hκ ν hν1
    hνab htight (fun h₀ hh₀ x hx => ?_) (fun h₀ hh₀ δ hδ x hx => ?_) hx
  · obtain ⟨M, hM⟩ := hshift h₀ hh₀
    have hc : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ * M) atTop (𝓝 0) := by
      simpa using hs0.mul_const M
    exact tendsto_measure_sup_empProc_survival_comp_sub hX hind hid hη₀
      (map_absolutelyContinuous_of_map_prod_eq_compProd hη₀ (hevm h₀) (hlaw h₀ hh₀))
      (g := fun n z => η₀ z + (Real.sqrt n)⁻¹ * ev h₀ z)
      (fun n => hη₀.add (measurable_const.mul (hevm h₀))) hc hM ν hν1 hx
  · obtain ⟨M, hM⟩ := hshift h₀ hh₀
    have hc : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ * M) atTop (𝓝 0) := by
      simpa using hs0.mul_const M
    have he : Tendsto (fun n : ℕ => δ * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      simpa using hs0.const_mul δ
    exact tendsto_measure_sup_empProc_survival_window hX hind hid hη₀
      (map_absolutelyContinuous_of_map_prod_eq_compProd hη₀ (hevm h₀) (hlaw h₀ hh₀))
      (U := fun n z => η₀ z + (Real.sqrt n)⁻¹ * ev h₀ z)
      (fun n => hη₀.add (measurable_const.mul (hevm h₀))) hc hM he ν hν1 hx

end Lemma

/-! ### Corollary 3.13.20: Kendall's process -/

section Kendall

variable {𝒳 : Type*} [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

omit [TopologicalSpace 𝒳] [OpensMeasurableSpace 𝒳] in
/-- **From the conditional law of `X₁` to that of `g(X₁)`**: if the joint law of `(η₀, id)`
under `P` is `ρ ⊗ κ`, then that of `(η₀, g)` is `ρ ⊗ (κ ∘ g⁻¹)` for measurable `g`. With
`IsWeaklyContinuousAt.map` this is the passage, before Corollary 3.13.20 of van der Vaart and
Wellner (2023), p. 581, from a weakly continuous conditional law of `X₁` given `η₀(X₁) = s` to
one of `h₀(X₁)` for continuous `h₀`. -/
theorem map_prod_eq_compProd_map {β : Type*} [MeasurableSpace β] {P : Measure 𝒳}
    {η₀ : 𝒳 → ℝ} (hη₀ : Measurable η₀) {ρ : Measure ℝ} [SFinite ρ] {κ : Kernel ℝ 𝒳}
    [IsSFiniteKernel κ] (hlaw : P.map (fun z ↦ (η₀ z, z)) = ρ ⊗ₘ κ) {g : 𝒳 → β}
    (hg : Measurable g) : P.map (fun z ↦ (η₀ z, g z)) = ρ ⊗ₘ κ.map g := by
  have hcomp : (fun z ↦ (η₀ z, g z)) = Prod.map id g ∘ fun z ↦ (η₀ z, z) := rfl
  have hpm : Measurable (Prod.map (id : ℝ → ℝ) g) := measurable_id.prodMap hg
  rw [hcomp, ← Measure.map_map hpm
    (show Measurable fun z => (η₀ z, z) from hη₀.prodMk measurable_id), hlaw]
  ext s hs
  rw [Measure.map_apply hpm hs, Measure.compProd_apply (hpm hs), Measure.compProd_apply hs]
  refine lintegral_congr fun a => ?_
  rw [Kernel.map_apply' _ hg _ (measurable_prodMk_left hs)]
  rfl

/-- The survival function of a Dirac measure: `δ_θ[u, ∞) = 1{u ≤ θ}`. -/
theorem measureReal_dirac_Ici (θ u : ℝ) :
    (Measure.dirac θ).real (Ici u) = (Iic θ).indicator (1 : ℝ → ℝ) u := by
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : u ≤ θ
  · rw [indicator_of_mem (show θ ∈ Ici u from h), indicator_of_mem (show u ∈ Iic θ from h)]
    simp
  · rw [indicator_of_notMem (show θ ∉ Ici u from h), indicator_of_notMem (show u ∉ Iic θ from h)]
    simp

/-- **Corollary 3.13.20, partial** (van der Vaart and Wellner (2023), p. 581): the step
(3.13.2) for Kendall's process, which holds uniformly over `θ ∈ [a, b]`,
`sup_{θ ∈ [a, b]} |𝔾ₙ(1{η̂ₙ ≤ θ} − 1{η₀ ≤ θ})| → 0` in outer probability, where
`η̂ₙ = η₀ + n^{-1/2} ĥₙ`.

Hypotheses, as in the book: (i) `η₀(X₁)` has a Lebesgue density `k₀` (continuous at every
point of `[a, b]`; the book: on a neighborhood of `[a, b]`);
(ii) the conditional law `κ` of `X₁` given
`η₀(X₁) = s` is weakly continuous at every `s ∈ [a, b]` (`hlaw` encodes the joint law of
`(η₀(X₁), X₁)` as `k₀(s) ds ⊗ κ(s, dx)`). The book's estimator is the empirical distribution
function of the sample, with `√n(η̂ₙ − η₀)` converging to an `η₀`-Brownian sheet in
`ℓ^∞(ℝ^d)`; that limit theory is **taken as a hypothesis**: the local parameters `ĥₙ` (a
pseudometric space `H` acting on `𝒳` through a `1`-Lipschitz `ev`) are asymptotically
concentrated on the compacta `𝒦` (`htight`), whose members are continuous and essentially
bounded (the support of the limit, as in the book's discussion before the corollary).
`htight` follows from the book's weak convergence to a tight limit (portmanteau). With `H` the
bounded Borel functions under the sup metric and `ev` the identity, the support consists of
continuous functions when the distribution function of the law of `η₀(X₁)` is continuous,
which (i) guarantees for `d = 1`; for `d ≥ 2` continuity of the support functions (`hevc`) is an
additional assumption, as in the book's discussion before the corollary. Note that `hevm`
requires every element of `H` to act through a measurable function. The functions are
`1_{(−∞, θ]} ∘ η = δ_θ[η, ∞)`, survival functions of Dirac measures, so this is
`tendsto_measure_sup_empProc_survival_of_iid` with `ν_θ = δ_θ` and conditional laws
`κ ∘ (ev h₀)⁻¹` (`map_prod_eq_compProd_map`, `IsWeaklyContinuousAt.map`).

The identification of the limit of `√n(𝕂ₙ − K₀)` as `𝔾₀ f_θ` (the drift linearization in
probability from Lemma 3.13.18, with the Brownian-sheet limit and a Donsker theorem for `{f_θ}`
as hypotheses) is in `EmpiricalProcess.Statistics.KendallProcess`; see
`tendsto_measure_sup_kendall_sub_drift` for the expansion it starts from. -/
theorem tendsto_measure_sup_empProc_kendall [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {η₀ : 𝒳 → ℝ} (hη₀ : Measurable η₀)
    {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s) {a b : ℝ}
    (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ 𝒳) [IsMarkovKernel κ]
    (hlaw : (μ.map (X 0)).map (fun z ↦ (η₀ z, z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s) {H : Type*} [PseudoMetricSpace H]
    {ev : H → 𝒳 → ℝ} (hevm : ∀ h, Measurable (ev h))
    (hevL : ∀ h h' z, |ev h z - ev h' z| ≤ dist h h')
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K) (hevc : ∀ h ∈ ⋃₀ 𝒦, Continuous (ev h))
    (hevb : ∀ h ∈ ⋃₀ 𝒦, ∃ M, ∀ᵐ z ∂(μ.map (X 0)), |ev h z| ≤ M) {hh : ℕ → Ω → H}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ Metric.thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Icc a b, x < |empProc (μ.map (X 0))
      ((Iic θ).indicator (1 : ℝ → ℝ) ∘ (fun z => η₀ z + (Real.sqrt n)⁻¹ * ev (hh n ω) z) -
        (Iic θ).indicator 1 ∘ η₀) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have hmk : ∀ h, IsMarkovKernel (κ.map (ev h)) := fun h => Kernel.IsMarkovKernel.map κ (hevm h)
  have hmain := tendsto_measure_sup_empProc_survival_of_iid hX hind hid hη₀ hk₀m hk₀0 hk₀K hevm
    hevL h𝒦 hevb (fun h => κ.map (ev h))
    (fun h _ => map_prod_eq_compProd_map hη₀ hlaw (hevm h))
    (fun h hh s hs => (hκ s hs).map (hevm h) (hevc h hh)) (Θ := Icc a b)
    (fun θ => Measure.dirac (θ : ℝ)) (fun θ => by simp)
    (fun θ => by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl, indicator_of_notMem
        (show (θ : ℝ) ∉ (Icc a b)ᶜ from fun h => h θ.2)])
    htight hx
  refine hmain.congr fun n => congrArg μ ?_
  ext ω
  have hfeq : ∀ (θ : ℝ) (U : 𝒳 → ℝ),
      ((fun z ↦ (Measure.dirac θ).real (Ici (U z))) -
        fun z ↦ (Measure.dirac θ).real (Ici (η₀ z))) =
      (Iic θ).indicator (1 : ℝ → ℝ) ∘ U - (Iic θ).indicator 1 ∘ η₀ := fun θ U => by
    funext z
    simp only [Pi.sub_apply, Function.comp_apply, measureReal_dirac_Ici]
  simp only [mem_ofPred_eq, hfeq]
  constructor
  · rintro ⟨θ, hθ⟩; exact ⟨θ, θ.2, hθ⟩
  · rintro ⟨θ, hθab, hθ⟩; exact ⟨⟨θ, hθab⟩, hθ⟩

/-- **Corollary 3.13.20, partial** (van der Vaart and Wellner (2023), p. 581): the step
(3.13.2), as the asymptotic expansion of Kendall's process: with `𝕂ₙ(θ) = n⁻¹ ∑ᵢ 1{η̂ₙ(Xᵢ) ≤ θ}`
and `K₀(θ) = P(η₀(X₁) ≤ θ)`, under
the hypotheses of `tendsto_measure_sup_empProc_kendall`,
`√n(𝕂ₙ(θ) − K₀(θ)) = 𝔾ₙ 1{η₀ ≤ θ} + √n P(1{η̂ₙ ≤ θ} − 1{η₀ ≤ θ}) + o_P(1)` uniformly in
`θ ∈ [a, b]`. This is the reduction of the book's proof to the drift term; the drift's
linearization (Lemma 3.13.18) and the identification of the limit are in
`EmpiricalProcess.Statistics.KendallProcess`. -/
theorem tendsto_measure_sup_kendall_sub_drift [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {η₀ : 𝒳 → ℝ} (hη₀ : Measurable η₀)
    {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s) {a b : ℝ}
    (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ 𝒳) [IsMarkovKernel κ]
    (hlaw : (μ.map (X 0)).map (fun z ↦ (η₀ z, z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s) {H : Type*} [PseudoMetricSpace H]
    {ev : H → 𝒳 → ℝ} (hevm : ∀ h, Measurable (ev h))
    (hevL : ∀ h h' z, |ev h z - ev h' z| ≤ dist h h')
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K) (hevc : ∀ h ∈ ⋃₀ 𝒦, Continuous (ev h))
    (hevb : ∀ h ∈ ⋃₀ 𝒦, ∃ M, ∀ᵐ z ∂(μ.map (X 0)), |ev h z| ≤ M) {hh : ℕ → Ω → H}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ Metric.thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Icc a b, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, (Iic θ).indicator (1 : ℝ → ℝ)
        (η₀ (X i ω) + (Real.sqrt n)⁻¹ * ev (hh n ω) (X i ω)) -
          ∫ z, (Iic θ).indicator (1 : ℝ → ℝ) (η₀ z) ∂(μ.map (X 0))) -
      empProc (μ.map (X 0)) ((Iic θ).indicator 1 ∘ η₀) (fun i : Fin n => X i ω) -
      Real.sqrt n * ∫ z, ((Iic θ).indicator (1 : ℝ → ℝ)
        (η₀ z + (Real.sqrt n)⁻¹ * ev (hh n ω) z) - (Iic θ).indicator 1 (η₀ z))
          ∂(μ.map (X 0))|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map (X 0)) := inferInstance
  refine (tendsto_measure_sup_empProc_kendall hX hind hid hη₀ hk₀m hk₀0 hk₀K κ hlaw hκ hevm
    hevL h𝒦 hevc hevb htight hx).congr fun n => congrArg μ ?_
  ext ω
  simp only [mem_ofPred_eq]
  refine exists_congr fun θ => and_congr_right fun _ => ?_
  have hint : ∀ U : 𝒳 → ℝ, Measurable U →
      Integrable ((Iic θ).indicator (1 : ℝ → ℝ) ∘ U) (μ.map (X 0)) := fun U hU =>
    Integrable.of_bound
      ((measurable_const.indicator measurableSet_Iic).comp hU).aestronglyMeasurable
      1 (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact abs_indicator_one_le _ _)
  have hdec := RandomEmpirical.sqrt_mul_sub_eq_empProc_add
    (hint (fun z => η₀ z + (Real.sqrt n)⁻¹ * ev (hh n ω) z)
      (hη₀.add (measurable_const.mul (hevm (hh n ω))))) (hint η₀ hη₀)
    (fun i : Fin n => X i ω)
  simp only [Function.comp_apply] at hdec
  rw [hdec, show ∀ A B C : ℝ, A + B + C - B - C = A from fun _ _ _ => by ring]

end Kendall

/-! ### Non-vacuity -/

section Examples

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The clamp `max 0 (min 1 u)` lies in `[0, 1]`. -/
theorem max_zero_min_one_mem_Icc (u : ℝ) : max 0 (min 1 u) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- For a clamped local parameter, the event of leaving the thickening of `[0, 1]` is empty. -/
theorem limsup_measure_clamp_notMem_thickening {X₀ : Ω → ℝ} {δ : ℝ} (hδ : 0 < δ) :
    limsup (fun _ : ℕ => μ {ω | max 0 (min 1 (X₀ ω)) ∉ Metric.thickening δ (Icc (0 : ℝ) 1)})
      atTop = 0 := by
  have hempty : {ω | max 0 (min 1 (X₀ ω)) ∉ Metric.thickening δ (Icc (0 : ℝ) 1)} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
    exact Metric.self_subset_thickening hδ _ (max_zero_min_one_mem_Icc _)
  simp [hempty]

/-- `|h c(z) − h' c(z)| ≤ |h − h'|` for the clamp `c(z) = max 0 (min 1 z)`. -/
theorem abs_mul_clamp_sub_le (h h' z : ℝ) :
    |h * max 0 (min 1 z) - h' * max 0 (min 1 z)| ≤ dist h h' := by
  have hc := max_zero_min_one_mem_Icc z
  rw [← sub_mul, abs_mul, abs_of_nonneg hc.1, Real.dist_eq]
  exact mul_le_of_le_one_right (abs_nonneg _) hc.2

/-- `|h c(z)| ≤ |h|` for the clamp `c(z) = max 0 (min 1 z)`. -/
theorem abs_mul_clamp_le (h z : ℝ) : |h * max 0 (min 1 z)| ≤ |h| := by
  have hc := max_zero_min_one_mem_Icc z
  rw [abs_mul, abs_of_nonneg hc.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hc.2

/-- `z ↦ h c(z)` is continuous for the clamp `c(z) = max 0 (min 1 z)`. -/
theorem continuous_mul_clamp (h : ℝ) : Continuous fun z : ℝ => h * max 0 (min 1 z) :=
  continuous_const.mul (continuous_const.max (continuous_const.min continuous_id))

/-- **Non-vacuity of Lemma 3.13.17** (`tendsto_measure_sup_empProc_survival_of_iid`): for an
i.i.d. sample from the uniform law on `[0, 1]`, `η₀ = id`, the random local shift
`ĥₙ(z) = Ĥₙ c(z)` with `Ĥₙ = c(X₀)` and the clamp `c(u) = max 0 (min 1 u)` (local parameters
`h ∈ ℝ` acting as `z ↦ h c(z)`), and the family of **all** survival functions
`θ(u) = ν[u, ∞)` of probability measures `ν` concentrated on `[1/4, 3/4]`,
`sup_θ |𝔾ₙ(θ(z + n^{-1/2} ĥₙ(z)) − θ(z))| → 0` in outer probability. The conditional law of
`h c(X₁)` given `X₁ = s` is `δ_{h c(s)}`, which varies with `s`. -/
theorem tendsto_measure_sup_empProc_survival_uniform [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hP : μ.map (X 0) = volume.restrict (Icc (0 : ℝ) 1)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ ν : {ν : ProbabilityMeasure ℝ //
        (ν : Measure ℝ) (Icc (1 / 4 : ℝ) (3 / 4))ᶜ = 0},
      x < |empProc (μ.map (X 0))
        ((fun z ↦ (ν.1 : Measure ℝ).real (Ici (z + (Real.sqrt n)⁻¹ *
          (max 0 (min 1 (X 0 ω)) * max 0 (min 1 z))))) -
          fun z ↦ (ν.1 : Measure ℝ).real (Ici z)) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have hdiag : (μ.map (X 0)).map (fun z : ℝ ↦ (z, z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator 1 s)) ⊗ₘ
        Kernel.deterministic id measurable_id := by
    rw [hP]; exact map_diag_uniform_eq_compProd
  have hmk : ∀ h : ℝ, IsMarkovKernel ((Kernel.deterministic (id : ℝ → ℝ) measurable_id).map
      (fun z : ℝ => h * max 0 (min 1 z))) := fun h =>
    Kernel.IsMarkovKernel.map _ (continuous_mul_clamp h).measurable
  have h := tendsto_measure_sup_empProc_survival_of_iid hX hind hid (η₀ := fun z : ℝ => z)
    measurable_id'
    (f := (Icc (0 : ℝ) 1).indicator 1) (measurable_const.indicator measurableSet_Icc)
    (fun s => indicator_nonneg (fun _ _ => zero_le_one) s) (a := 1 / 4) (b := 3 / 4)
    (fun s hs => continuousAt_indicator_Icc_zero_one ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (H := ℝ) (ev := fun h z => h * max 0 (min 1 z))
    (fun h => (continuous_mul_clamp h).measurable)
    (fun h h' z => abs_mul_clamp_sub_le h h' z) (𝒦 := {Icc 0 1})
    (fun K hK => by rw [mem_singleton_iff.1 hK]; exact isCompact_Icc)
    (fun h _ => ⟨|h|, Eventually.of_forall fun z => abs_mul_clamp_le h z⟩)
    (fun h => (Kernel.deterministic id measurable_id).map (fun z : ℝ => h * max 0 (min 1 z)))
    (fun h _ => map_prod_eq_compProd_map (η₀ := fun z : ℝ => z) measurable_id' hdiag
      (continuous_mul_clamp h).measurable)
    (fun h _ s _ => ((isWeaklyContinuous_deterministic measurable_id continuous_id) s).map
      (continuous_mul_clamp h).measurable (continuous_mul_clamp h))
    (Θ := {ν : ProbabilityMeasure ℝ // (ν : Measure ℝ) (Icc (1 / 4 : ℝ) (3 / 4))ᶜ = 0})
    (fun ν => (ν.1 : Measure ℝ)) (fun ν => prob_le_one) (fun ν => ν.2)
    (hh := fun _ ω => max 0 (min 1 (X 0 ω)))
    (fun ε hε => ⟨Icc 0 1, rfl, fun δ hδ => by
      rw [limsup_measure_clamp_notMem_thickening hδ]; exact zero_le⟩) hx
  exact h

/-- **Non-vacuity of the (3.13.2) step of Corollary 3.13.20**
(`tendsto_measure_sup_empProc_kendall`): for an i.i.d.
sample from the uniform law on `[0, 1]`, `η₀ = id` (conditional law of `X₁` given `X₁ = s`:
`δ_s`, weakly continuous) and the random local shift `ĥₙ(z) = Ĥₙ c(z)` with `Ĥₙ = c(X₀)` and
the clamp `c(u) = max 0 (min 1 u)` (a continuous, non-constant function of `z`),
`sup_{θ ∈ [1/4, 3/4]} |𝔾ₙ(1{z + n^{-1/2} ĥₙ(z) ≤ θ} − 1{z ≤ θ})| → 0` in outer probability. -/
theorem tendsto_measure_sup_empProc_kendall_uniform [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hP : μ.map (X 0) = volume.restrict (Icc (0 : ℝ) 1)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Icc (1 / 4 : ℝ) (3 / 4), x < |empProc (μ.map (X 0))
      ((Iic θ).indicator (1 : ℝ → ℝ) ∘ (fun z => z + (Real.sqrt n)⁻¹ *
        (max 0 (min 1 (X 0 ω)) * max 0 (min 1 z))) -
        (Iic θ).indicator 1 ∘ id) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have hdiag : (μ.map (X 0)).map (fun z ↦ (id z, z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator 1 s)) ⊗ₘ
        Kernel.deterministic id measurable_id := by
    rw [hP]; exact map_diag_uniform_eq_compProd
  exact tendsto_measure_sup_empProc_kendall hX hind hid measurable_id
    (k₀ := (Icc (0 : ℝ) 1).indicator 1) (measurable_const.indicator measurableSet_Icc)
    (fun s => indicator_nonneg (fun _ _ => zero_le_one) s) (a := 1 / 4) (b := 3 / 4)
    (fun s hs => continuousAt_indicator_Icc_zero_one ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    _ hdiag (fun s _ => isWeaklyContinuous_deterministic measurable_id continuous_id s)
    (H := ℝ) (ev := fun h z => h * max 0 (min 1 z))
    (fun h => (continuous_mul_clamp h).measurable)
    (fun h h' z => abs_mul_clamp_sub_le h h' z) (𝒦 := {Icc 0 1})
    (fun K hK => by rw [mem_singleton_iff.1 hK]; exact isCompact_Icc)
    (fun h _ => continuous_mul_clamp h)
    (fun h _ => ⟨|h|, Eventually.of_forall fun z => abs_mul_clamp_le h z⟩)
    (hh := fun _ ω => max 0 (min 1 (X 0 ω)))
    (fun ε hε => ⟨Icc 0 1, rfl, fun δ hδ => by
      rw [limsup_measure_clamp_notMem_thickening hδ]; exact zero_le⟩) hx

end Examples

end EmpiricalProcess
