/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.LipschitzTheorem
import EmpiricalProcess.Symmetrization.MultiplierCLT

/-!
# Theorem 2.10.8: the per-class hypotheses from the Donsker property

van der Vaart and Wellner (2023), §2.10.3, Theorem 2.10.8 (p. 284, proof pp. 287–289). The
library's `EmpiricalProcess.Donsker.LipschitzTheorem` proves the theorem for countable classes
`𝓖₁, …, 𝓖ₖ` under three per-class hypotheses, the inputs the book's proof takes from
Theorem 2.9.2, Lemma 2.10.16 and Lemma 2.10.17:
(A) `IsGaussMultEquicontinuous` (Gaussian multiplier process asymptotically equicontinuous in
mean), (B) `IsSqDevGCMean` (`sup_{f,g} |ℙₙ(f − g)² − P(f − g)²| → 0` in mean) and
(C) `HasSmallL2Entropy` (`δ √(log N(δ, 𝓖, L₂(P))) → 0`). This file derives all three from the
library's Donsker property `IsDonskerL2` for countable classes of measurable functions with a
square-integrable envelope, and so proves Theorem 2.10.8 for such classes with no further
hypotheses.

## Main results

* `isDonsker_compClass_of_isDonskerL2`: **Theorem 2.10.8** for countable `L₂`-Donsker classes
  with envelopes `Fₗ ∈ L₂(P)`, measurable `φ` with (2.10.7) for a constant `K`, and
  `φ∘f₀ ∈ L₂(P)` for one `f₀`: `φ∘(𝓖₁, …, 𝓖ₖ)` is `P`-Donsker.
  `isCompEquicontinuous_of_isDonskerL2` is the asymptotic equicontinuity form.
* (A) `isGaussMultEquicontinuous_of_radSupMean`: from asymptotic equicontinuity in mean of the
  Rademacher process (the library's hypothesis `hrad`) and an integrable envelope, by the
  multiplier inequality (Lemma 2.9.1, pp. 267–268, as `limsup_weightedMean_le`) for standard
  normal multipliers. Corollaries `IsDonskerL2.isGaussMultEquicontinuous` (envelope in
  `L₂(P)`; `hrad` by Lemma 2.3.11, (ii) ⇒ (iii), p. 178) and
  `IsDonskerL2.isGaussMultEquicontinuous_of_weakMoment` (integrable envelope and the weak
  second moment of Lemma 2.3.9, p. 177, assumed).
* (B) `tendsto_lintegral_of_tendsto_measure_of_le_mean`: convergence in probability plus
  domination by `ℙₙ H + c` with `P H < ∞` gives convergence in mean (uniform integrability);
  `isSqDevGCMean_of_tendsto_measure` applies it with `H = sup_{f,g} (f − g)²`;
  `IsDonskerL2.tendsto_measure_sqDev` is Lemma 2.10.16 (p. 286) for `𝓖 − 𝓖`, from the
  library's `tendsto_measure_abs_mean_sq_sub_of_isDonskerL2`, `IsDonskerL2.add` and
  `IsDonskerL2.image_neg`; `IsDonskerL2.isSqDevGCMean` combines them.
* (C) `hasSmallL2Entropy_of_gaussMult`: **Lemma 2.10.17, second assertion** (p. 286), for a
  countable totally bounded class from (A) and the squared deviations in probability;
  `ofReal_sudakov_le_lintegral_wSup` (Sudakov's minoration, Proposition A.2.6, p. 607, for the
  multiplier process at a fixed sample) and `mul_sqrt_log_card_le_of_gaussMult` (the bound on
  one cell); `IsDonskerL2.hasSmallL2Entropy` is the corollary.
* Non-vacuity with an infinite class: `isDonskerL2_ratHalfLineClass`,
  `ratHalfLineClass_hypotheses` ((A), (B), (C) for the rational half-line indicators under every
  law on `ℝ`) and `isDonsker_max_ratHalfLineClass` (Theorem 2.10.8 with `φ = max` for two
  copies of that class).

## Deviations from the book (the library's own)

* **Hypotheses.** The book assumes `𝓖ₗ` Donsker with `‖P‖_{𝓖ₗ} < ∞`, arbitrary index sets and
  outer probabilities, and `K = 1` in (2.10.7). Here the classes are countable with measurable
  members, the Donsker property is `IsDonskerL2`, and each class has an envelope in `L₂(P)`.
  The envelope is needed by this route: `IsSqDevGCMean` forces it (see the module docstring of
  `EmpiricalProcess.Donsker.LipschitzTheorem`), and it is also used for `hrad` (Lemma 2.3.11
  through the weak second moment) and for Lemma 2.10.16 in the library's form.
* **(A).** The book obtains the asymptotic equicontinuity of the multiplier process from
  Theorem 2.9.2 and Problem 2.1.2 (in probability). Here it is in mean, from the Rademacher
  means by Lemma 2.9.1 for the classes `𝓖_δ`; no weak convergence of the multiplier process is
  used.
* **(B).** For Lemma 2.10.16 "in mean" under `P* F² < ∞` the book refers to the submartingale
  argument of Theorem 2.4.3 (Lemma 2.4.6, not formalized); here it is derived from the
  in-probability statement by uniform integrability of `ℙₙ(4G²)` instead.
* **(C).** The book applies Sudakov's inequality to the Gaussian limit `𝔾 + ξ P`, whose
  intrinsic semimetric is the `L₂(P)` distance. Here it is applied to the conditional Gaussian
  multiplier process `∑ ξᵢ f(Xᵢ)` at a sample where `sup_{f,g} |ℙₙ(f − g)² − P(f − g)²|` is
  small, so that `L₂(P)`-separated points stay separated in `L₂(ℙₙ)`; the expected supremum over
  each cell of a fixed net is then controlled by (A). This avoids constructing the law of
  `𝔾 + ξ P` on `ℓ^∞(𝓖)` and Proposition A.2.3 (`∫ ‖z‖ dν < ∞`; for tight laws with centered
  Gaussian marginals it is `exists_lintegral_exp_mul_sq_norm_lt_top_of_isGaussian` in
  `EmpiricalProcess.Symmetrization.DonskerEnvelopeTail`). The
  covering argument (cells of a net, `#F ≤ m · maxⱼ #(F ∩ Aⱼ)`) is the book's; a maximal
  separated set provides the net inside `𝓖`. Total boundedness (finite nets inside `𝓖`) is a
  hypothesis of `hasSmallL2Entropy_of_gaussMult`; it is part of `IsDonskerL2`.
* **Constants.** The Sudakov constants are the library's (`sudakov_minoration`:
  `(1 − e⁻¹)/√2` with the shift `log (e √(2π))`); the cell bound reads
  `ε √(log #F) ≤ (4/(1 − e⁻¹)) W + √(log 16) ε`, with `W` the bound from (A). The book has
  `ε √(log N) ≤ 3 E*‖𝔾‖`. Only the limits matter.

## Not formalized

* Theorem 2.10.8 for Donsker classes without a square-integrable envelope (the book's
  `‖P‖_{𝓖ₗ} < ∞` only) is not reachable through `IsSqDevGCMean`; it is proved in
  `EmpiricalProcess.Donsker.LipschitzDonskerGeneral`, and Lemmas 2.10.16 (first assertion) and
  2.10.17 (second assertion) without square-integrable envelopes are in
  `EmpiricalProcess.Donsker.LipschitzEmpiricalNorm`.
* Uncountable classes are not treated in this file. Pointwise measurable classes (Example 2.3.4)
  and classes with a countable subclass dense for simultaneous pointwise and `L₂(P)` convergence
  are covered in `EmpiricalProcess.Donsker.LipschitzPointwise`
  (`isDonsker_compClass_of_isDonskerL2_of_pointwiseMeasurable`,
  `isDonsker_compClass_of_isDonsker_of_pointwiseMeasurable`,
  `isDonsker_compClass_of_isDonskerL2_of_dense`). Pointwise-separable classes with
  sample-dependent null sets (the separable versions of Theorem 2.3.15) are not formalized.
* The first assertion of Lemma 2.10.17 (`ρ_P` entropy of a pre-Gaussian class) is in
  `EmpiricalProcess.Donsker.LipschitzDonsker` for Gaussian laws; the second assertion is proved
  here only for countable classes under the hypotheses above, not for pre-Gaussian classes in
  general.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open LipschitzTheorem LipschitzGaussianization
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-! ### (A) The Gaussian multiplier process -/

section GaussMult

omit [IsProbabilityMeasure P] in
/-- The pair differences of a class with envelope `G` have envelope `2G`. -/
theorem enorm_closeDiffs_le {𝓖 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z)
    {δ : ℝ} {h : 𝒳 → ℝ} (hh : h ∈ closeDiffs P 𝓖 δ) (z : 𝒳) :
    ‖h z‖ₑ ≤ ENNReal.ofReal (2 * G z) := by
  obtain ⟨p, ⟨hp1, hp2, -⟩, rfl⟩ := hh
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := hG _ hp1 z
  have h2 := hG _ hp2 z
  calc |(p.1 - p.2) z| = |p.1 z - p.2 z| := rfl
    _ ≤ |p.1 z| + |p.2 z| := abs_sub _ _
    _ ≤ 2 * G z := by linarith

omit [IsProbabilityMeasure P] in
/-- Under an integrable envelope, `E‖Z₁‖_{𝓖_δ} = P sup_{h ∈ 𝓖_δ} |h| ≤ 2 P G < ∞`. -/
theorem envMean_closeDiffs_ne_top {𝓖 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) (δ : ℝ) : envMean P (closeDiffs P 𝓖 δ) ≠ ∞ := by
  refine ne_top_of_le_ne_top (hGi.const_mul 2).2.ne (lintegral_mono fun z => ?_)
  refine iSup₂_le fun h hh => (enorm_closeDiffs_le hG hh z).trans ?_
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

omit [IsProbabilityMeasure P] in
/-- Members of a class with an integrable envelope are integrable. -/
theorem integrable_of_envelope {𝓖 : Set (𝒳 → ℝ)} (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) {f : 𝒳 → ℝ} (hf : f ∈ 𝓖) :
    Integrable f P :=
  hGi.mono' (hm f hf).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hG f hf z)

/-- A countable class of measurable functions is pointwise measurable (Example 2.3.4,
vdV&W (2023), p. 174, with the class itself as the countable subclass). -/
theorem isPointwiseMeasurable_of_countable {𝓖 : Set (𝒳 → ℝ)} (hc : 𝓖.Countable)
    (hm : ∀ f ∈ 𝓖, Measurable f) : IsPointwiseMeasurable 𝓖 :=
  ⟨hm, 𝓖, subset_rfl, hc, fun f hf => ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩

/-- **(A) from the Rademacher means.** For a countable class `𝓖` of measurable functions with
an integrable envelope, asymptotic equicontinuity in mean of the Rademacher process
(`hrad`: for every `ε > 0` there is `δ > 0` with `E E_ε ‖k^{-1/2} ∑ εᵢ Zᵢ‖_{𝓖_δ} ≤ ε` for all
large `k`, the form used throughout the library's bootstrap and multiplier files) implies
`IsGaussMultEquicontinuous P 𝓖`. This is the multiplier inequality step of the proof of
Theorem 2.9.2 (vdV&W (2023), p. 269, Lemma 2.9.1, pp. 267–268, in the library's form
`limsup_weightedMean_le`) for standard normal multipliers (`‖ξ‖_{2,1} < ∞`,
`lorentzNorm_gaussianReal_ne_top`), applied to the countable classes `𝓖_δ`. -/
theorem isGaussMultEquicontinuous_of_radSupMean {𝓖 : Set (𝒳 → ℝ)} (hc : 𝓖.Countable)
    (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓖 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε) :
    IsGaussMultEquicontinuous P 𝓖 := by
  intro ε hε
  set L := lorentzNorm (gaussianReal 0 1) 2 with hLdef
  have hL : L ≠ ∞ := lorentzNorm_gaussianReal_ne_top
  set t := L.toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  set ε' : ℝ := ε / (2 * (t + 1)) with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, K₀, hK⟩ := hrad ε' hε'
  refine ⟨δ, hδ, ?_⟩
  set 𝓗 := closeDiffs P 𝓖 δ
  have hcH : 𝓗.Countable := closeDiffs_countable P hc δ
  have hmH : ∀ h ∈ 𝓗, Measurable h := by
    rintro _ ⟨p, ⟨hp1, hp2, -⟩, rfl⟩
    exact (hm _ hp1).sub (hm _ hp2)
  have hiH : ∀ h ∈ 𝓗, Integrable h P := by
    rintro _ ⟨p, ⟨hp1, hp2, -⟩, rfl⟩
    exact (integrable_of_envelope hm hGi hG hp1).sub (integrable_of_envelope hm hGi hG hp2)
  have hlim := limsup_weightedMean_le hcH hmH hiH (gaussianReal 0 1) integral_id_gaussianReal hL
    (envMean_closeDiffs_ne_top hGi hG δ)
  have hr : limsup (fun k : ℕ => (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 k) atTop ≤
      ENNReal.ofReal ε' := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have h := hK k hk
    rwa [pairDiff_eq_closeDiffs, lintegral_radSupMean_eq hcH hmH k] at h
  have hkey : 2 * t * ε' < ε := by
    have h1 : ε' * (2 * (t + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    have h2 : 2 * t * ε' = ε - 2 * ε' := by linear_combination h1
    linarith
  have hlt : 2 * L * ENNReal.ofReal ε' < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hL, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hkey
  have hev := eventually_lt_of_limsup_lt
    ((hlim.trans (mul_le_mul_right hr _)).trans_lt hlt)
  exact hev.mono fun n hn => hn.le

/-- **(A) for `L₂`-Donsker classes with a square-integrable envelope**: a countable class of
measurable functions with `IsDonskerL2 P 𝓖` and an envelope `G ∈ L₂(P)` satisfies
`IsGaussMultEquicontinuous P 𝓖`. The Rademacher hypothesis comes from Lemma 2.3.11
((ii) ⇒ (iii), p. 178) and desymmetrization (Lemma 2.3.6, p. 175), in the library's form
`IsDonskerL2.exists_lintegral_radSupMean_le_of_memLp`. -/
theorem IsDonskerL2.isGaussMultEquicontinuous {𝓖 : Set (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓖)
    (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) : IsGaussMultEquicontinuous P 𝓖 :=
  isGaussMultEquicontinuous_of_radSupMean hc hm (hG2.integrable one_le_two) hG
    (hD.exists_lintegral_radSupMean_le_of_memLp (isPointwiseMeasurable_of_countable hc hm)
      hG2 hG)

/-- **(A) for `L₂`-Donsker classes with an integrable envelope** and the weak second moment
`t² P(‖f(X₀) − Pf‖_𝓖 > t) → 0` (the conclusion of Lemma 2.3.9, p. 177, assumed as in the rest
of the library). -/
theorem IsDonskerL2.isGaussMultEquicontinuous_of_weakMoment {𝓖 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓖) (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z)
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * canonLaw P {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓖, ‖f (canonSample 0 ω) - ∫ y, f y ∂P‖ₑ}) atTop (𝓝 0)) :
    IsGaussMultEquicontinuous P 𝓖 :=
  isGaussMultEquicontinuous_of_radSupMean hc hm hGi hG
    (hD.exists_lintegral_radSupMean_le_of_weakMoment (isPointwiseMeasurable_of_countable hc hm)
      hGi hG hwm)

end GaussMult

/-! ### (B) The squared differences in mean -/

section SqDev

omit [IsProbabilityMeasure P] in
/-- The tail part `∫_{H > M} H dP` of an integrable `H` tends to `0` as `M → ∞`. -/
theorem tendsto_lintegral_indicator_lt {H : 𝒳 → ℝ≥0∞} (hHm : Measurable H)
    (hH : ∫⁻ z, H z ∂P ≠ ∞) :
    Tendsto (fun M : ℕ => ∫⁻ z, {z | (M : ℝ≥0∞) < H z}.indicator H z ∂P) atTop (𝓝 0) := by
  have hmeas : ∀ M : ℕ, MeasurableSet {z | (M : ℝ≥0∞) < H z} := fun M =>
    measurableSet_lt measurable_const hHm
  have h := tendsto_lintegral_of_dominated_convergence (μ := P) (f := fun _ => 0) H
    (fun M => hHm.indicator (hmeas M)) (fun M => Eventually.of_forall fun z =>
      indicator_le_self _ _ z) hH ?_
  · simpa using h
  filter_upwards [ae_lt_top hHm hH] with z hz
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hz.ne
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  have : ¬ ((M : ℝ≥0∞) < H z) := not_lt.2 (hN.le.trans (by exact_mod_cast hM))
  simp [indicator, this]

/-- **Convergence in probability and a dominating sample mean give convergence in mean** (the
uniform integrability step behind "in mean" in Lemma 2.10.16, vdV&W (2023), p. 286): if
`0 ≤ Yₙ ≤ ℙₙ H + c` with `P H < ∞`, `c < ∞`, and `Pⁿ(Yₙ > η) → 0` for every `η > 0`, then
`E Yₙ → 0`. Proof: `E Yₙ ≤ η + P(H 1{H > M}) + (M + c) Pⁿ(Yₙ > η)`. -/
theorem tendsto_lintegral_of_tendsto_measure_of_le_mean {Y : ∀ n : ℕ, (Fin n → 𝒳) → ℝ≥0∞}
    (hYm : ∀ n, Measurable (Y n)) {H : 𝒳 → ℝ≥0∞} (hHm : Measurable H)
    (hH : ∫⁻ z, H z ∂P ≠ ∞) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hle : ∀ n (y : Fin n → 𝒳), Y n y ≤ (n : ℝ≥0∞)⁻¹ * ∑ i, H (y i) + c)
    (hprob : ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => P) {y | η < Y n y}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ y, Y n y ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set e : ℝ≥0∞ := min ε 1 / 3 with hedef
  have he0 : 0 < e := ENNReal.div_pos (lt_min hε one_pos).ne' (by norm_num)
  have hetop : e ≠ ∞ := ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
    (min_le_right _ _)) (by norm_num)
  have he3 : e + e + e ≤ ε := by rw [hedef, ENNReal.add_thirds]; exact min_le_left _ _
  obtain ⟨M, hM⟩ := ((ENNReal.tendsto_nhds_zero.1 (tendsto_lintegral_indicator_lt hHm hH))
    e he0).exists
  set T := ∫⁻ z, {z | (M : ℝ≥0∞) < H z}.indicator H z ∂P
  have hMc : (M : ℝ≥0∞) + c ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top M, hc⟩
  have hB := ENNReal.Tendsto.const_mul (hprob e he0) (Or.inr hMc)
  rw [mul_zero] at hB
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hB) e he0] with n hn
  set μ := Measure.pi fun _ : Fin n => P
  set B := {y | e < Y n y}
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (hYm n)
  have hmeasH : ∀ i : Fin n, Measurable fun y : Fin n → 𝒳 => H (y i) :=
    fun i => hHm.comp (measurable_pi_apply i)
  -- each coordinate term
  have hcoord : ∀ i : Fin n, ∫⁻ y in B, H (y i) ∂μ ≤ T + M * μ B := by
    intro i
    have hpt : ∀ y : Fin n → 𝒳, H (y i) ≤
        {z | (M : ℝ≥0∞) < H z}.indicator H (y i) + M := by
      intro y
      by_cases h : (M : ℝ≥0∞) < H (y i)
      · rw [indicator_of_mem (show y i ∈ {z | (M : ℝ≥0∞) < H z} from h)]
        exact le_self_add
      · rw [indicator_of_notMem (show y i ∉ {z | (M : ℝ≥0∞) < H z} from h), zero_add]
        exact not_lt.1 h
    have hT : ∫⁻ y, {z | (M : ℝ≥0∞) < H z}.indicator H (y i) ∂μ = T :=
      (measurePreserving_eval (fun _ : Fin n => P) i).lintegral_comp
        (hHm.indicator (measurableSet_lt measurable_const hHm))
    calc ∫⁻ y in B, H (y i) ∂μ
        ≤ ∫⁻ y in B, ({z | (M : ℝ≥0∞) < H z}.indicator H (y i) + M) ∂μ :=
          lintegral_mono fun y => hpt y
      _ = ∫⁻ y in B, {z | (M : ℝ≥0∞) < H z}.indicator H (y i) ∂μ + M * μ B := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ T + M * μ B := by
          gcongr
          rw [← hT]
          exact setLIntegral_le_lintegral _ _
  have hpt : ∀ y, Y n y ≤ e + B.indicator (fun y => (n : ℝ≥0∞)⁻¹ * ∑ i, H (y i) + c) y := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact (hle n y).trans le_add_self
    · rw [indicator_of_notMem hy, add_zero]
      exact not_lt.1 hy
  calc ∫⁻ y, Y n y ∂μ
      ≤ ∫⁻ y, (e + B.indicator (fun y => (n : ℝ≥0∞)⁻¹ * ∑ i, H (y i) + c) y) ∂μ :=
        lintegral_mono hpt
    _ = e + ∫⁻ y in B, ((n : ℝ≥0∞)⁻¹ * ∑ i, H (y i) + c) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator hBm]
    _ = e + ((n : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ y in B, H (y i) ∂μ + c * μ B) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const,
          lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmeasH i),
          lintegral_finsetSum _ fun i _ => hmeasH i]
    _ ≤ e + ((n : ℝ≥0∞)⁻¹ * ∑ _i : Fin n, (T + M * μ B) + c * μ B) := by
        gcongr with i
        exact hcoord i
    _ ≤ e + ((T + M * μ B) + c * μ B) := by
        gcongr
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_of_le_one_left zero_le (EmpiricalProcess.inv_mul_self_le_one _)
    _ = e + T + (M + c) * μ B := by ring
    _ ≤ e + e + e := by gcongr
    _ ≤ ε := he3

/-- The squared-difference envelope `H(z) = sup_{f, g ∈ 𝓖} |f(z) − g(z)|²` of a class. -/
noncomputable def sqDiffEnv (𝓖 : Set (𝒳 → ℝ)) (z : 𝒳) : ℝ≥0∞ :=
  ⨆ f ∈ 𝓖, ⨆ g ∈ 𝓖, ‖f z - g z‖ₑ ^ 2

omit [MeasurableSpace 𝒳] in
/-- Each `(f − g)²`, `f, g ∈ 𝓖`, is dominated by `sqDiffEnv 𝓖`. -/
theorem le_sqDiffEnv {𝓖 : Set (𝒳 → ℝ)} {f g : 𝒳 → ℝ} (hf : f ∈ 𝓖) (hg : g ∈ 𝓖) (z : 𝒳) :
    ‖f z - g z‖ₑ ^ 2 ≤ sqDiffEnv 𝓖 z :=
  (le_iSup₂ (f := fun g (_ : g ∈ 𝓖) => ‖f z - g z‖ₑ ^ 2) g hg).trans
    (le_iSup₂ (f := fun f (_ : f ∈ 𝓖) => ⨆ g ∈ 𝓖, ‖f z - g z‖ₑ ^ 2) f hf)

/-- `sqDiffEnv 𝓖` is measurable for a countable class of measurable functions. -/
theorem measurable_sqDiffEnv {𝓖 : Set (𝒳 → ℝ)} (hc : 𝓖.Countable)
    (hm : ∀ f ∈ 𝓖, Measurable f) : Measurable (sqDiffEnv 𝓖) :=
  Measurable.biSup _ hc fun f hf => Measurable.biSup _ hc fun g hg =>
    ((hm f hf).sub (hm g hg)).eNorm.pow_const 2

omit [IsProbabilityMeasure P] in
/-- Under an envelope `G ∈ L₂(P)`, `P H ≤ 4 P G² < ∞`. -/
theorem lintegral_sqDiffEnv_ne_top {𝓖 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) : ∫⁻ z, sqDiffEnv 𝓖 z ∂P ≠ ∞ := by
  refine ne_top_of_le_ne_top (hG2.integrable_sq.const_mul 4).2.ne (lintegral_mono fun z => ?_)
  refine iSup₂_le fun f hf => iSup₂_le fun g hg => ?_
  have h1 := hG f hf z
  have h2 := hG g hg z
  have hab : |f z - g z| ≤ 2 * G z := by linarith [abs_sub (f z) (g z)]
  have hsq : (f z - g z) ^ 2 ≤ 4 * G z ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (f z - g z)]
  rw [← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _), Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hsq.trans (le_abs_self _))

omit [IsProbabilityMeasure P] in
/-- `sup_{f,g} |ℙₙ(f − g)² − P(f − g)²| ≤ ℙₙ H + P H`. -/
theorem sqDev_le_mean_sqDiffEnv {𝓖 : Set (𝒳 → ℝ)} {n : ℕ} (y : Fin n → 𝒳) :
    sqDev P 𝓖 y ≤ (n : ℝ≥0∞)⁻¹ * ∑ i, sqDiffEnv 𝓖 (y i) + ∫⁻ z, sqDiffEnv 𝓖 z ∂P := by
  refine iSup₂_le fun f hf => iSup₂_le fun g hg => eNorm_sub_le.trans (add_le_add ?_ ?_)
  · rw [eNorm_mul]
    gcongr
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [Real.eNorm_eq_ofReal_abs, abs_inv, Nat.abs_cast,
          ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
    · refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [eNorm_pow]
      exact le_sqDiffEnv hf hg _
  · refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z => ?_)
    rw [eNorm_pow]
    exact le_sqDiffEnv hf hg z

/-- **(B) from convergence in probability.** For a countable class of measurable functions
with an envelope `G ∈ L₂(P)`, if `sup_{f,g ∈ 𝓖} |ℙₙ(f − g)² − P(f − g)²| → 0` in probability,
then also in mean (`IsSqDevGCMean`): the sample mean of the integrable envelope `4G²` makes the
deviations uniformly integrable (`tendsto_lintegral_of_tendsto_measure_of_le_mean`). This is
the passage to "in mean" in Lemma 2.10.16 (vdV&W (2023), p. 286) under `P F² < ∞`. -/
theorem isSqDevGCMean_of_tendsto_measure {𝓖 : Set (𝒳 → ℝ)} (hc : 𝓖.Countable)
    (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z)
    (hprob : ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => P) {y | η < sqDev P 𝓖 y}) atTop (𝓝 0)) :
    IsSqDevGCMean P 𝓖 :=
  tendsto_lintegral_of_tendsto_measure_of_le_mean (Y := fun _ y => sqDev P 𝓖 y)
    (fun n => measurable_sqDev P hc hm n) (measurable_sqDiffEnv hc hm)
    (lintegral_sqDiffEnv_ne_top hG2 hG) (lintegral_sqDiffEnv_ne_top hG2 hG)
    (fun _ y => sqDev_le_mean_sqDiffEnv y) hprob

/-- `IsDonskerL2` passes to the negated class `{−g : g ∈ 𝓖}` (the pairs of differences are the
same up to order). -/
theorem IsDonskerL2.image_neg {𝓖 : Set (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓖) :
    IsDonskerL2 P ((fun g => -g) '' 𝓖) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact (hD.1 g hg).neg
  · intro ε hε
    obtain ⟨S, hS, hnet⟩ := hD.2.1 ε hε
    refine ⟨S.image fun g => -g, ?_, ?_⟩
    · intro h hh
      rw [Finset.coe_image] at hh
      obtain ⟨g, hg, rfl⟩ := hh
      exact ⟨g, hS hg, rfl⟩
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨g, hg, hfg⟩ := hnet f hf
      refine ⟨-g, Finset.mem_image_of_mem _ hg, ?_⟩
      dsimp only
      rwa [neg_sub_neg, eLpNorm_sub_comm]
  · intro x hx η hη
    obtain ⟨δ, hδ, hev⟩ := hD.2.2 x hx η hη
    refine ⟨δ, hδ, hev.mono fun n hn => (measure_mono ?_).trans hn⟩
    rintro ω ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, hfg, hlt⟩
    dsimp only at hfg hlt
    rw [neg_sub_neg] at hfg hlt
    exact ⟨g, hg, f, hf, hfg, hlt⟩

/-- **Lemma 2.10.16 for the differences** (vdV&W (2023), p. 286, first assertion, applied to
`𝓖 − 𝓖`): for a countable `L₂`-Donsker class of measurable functions with an envelope
`G ∈ L₂(P)`, `sup_{f,g ∈ 𝓖} |ℙₙ(f − g)² − P(f − g)²| → 0` in probability. The class
`𝓖 − 𝓖 = 𝓖 + (−𝓖)` is `L₂`-Donsker (`IsDonskerL2.add`, Example 2.10.9), and the library's
Lemma 2.10.16 (`tendsto_measure_abs_mean_sq_sub_of_isDonskerL2`) applies with envelope `2G`. -/
theorem IsDonskerL2.tendsto_measure_sqDev {𝓖 : Set (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓖)
    (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) :
    ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => P) {y | η < sqDev P 𝓖 y}) atTop (𝓝 0) := by
  intro η hη
  rcases 𝓖.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp [sqDev]
  rcases eq_or_ne η ⊤ with rfl | hηt
  · simp
  set r := η.toReal
  have hr : 0 < r := ENNReal.toReal_pos hη.ne' hηt
  set N := (fun g : 𝒳 → ℝ => -g) '' 𝓖 with hNdef
  set D := image2 (· + ·) 𝓖 N with hDdef
  have hNm : ∀ f ∈ 𝓖 ∪ N, Measurable f := by
    rintro f (hf | ⟨g, hg, rfl⟩)
    · exact hm f hf
    · exact (hm g hg).neg
  have hNG : ∀ f ∈ 𝓖 ∪ N, ∀ z, |f z| ≤ G z := by
    rintro f (hf | ⟨g, hg, rfl⟩) z
    · exact hG f hf z
    · simpa using hG g hg z
  have : Nonempty ↥(𝓖 ∪ N) := ⟨⟨f₀, Or.inl hf₀⟩⟩
  have hDD : IsDonskerL2 P D := hD.add hD.image_neg hNm (hG2.integrable one_le_two) hNG
  have : Nonempty D := ⟨⟨f₀ + -f₀, mem_image2_of_mem hf₀ (mem_image_of_mem _ hf₀)⟩⟩
  have hDc : D.Countable := hc.image2 (hc.image _) _
  have hDm : ∀ h ∈ D, Measurable h := by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact (hm f hf).add (hNm g (Or.inr hg))
  have hDG : ∀ h ∈ D, ∀ z, |h z| ≤ 2 * G z := by
    rintro _ ⟨f, hf, g, hg, rfl⟩ z
    have h1 := hNG f (Or.inl hf) z
    have h2 := hNG g (Or.inr hg) z
    calc |(f + g) z| = |f z + g z| := rfl
      _ ≤ |f z| + |g z| := abs_add_le _ _
      _ ≤ 2 * G z := by linarith
  have hlim := tendsto_measure_abs_mean_sq_sub_of_isDonskerL2 hDD
    (isPointwiseMeasurable_of_countable hDc hDm) (hG2.const_mul 2) hDG r hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
    fun n => ?_
  have hmeasS : MeasurableSet {y : Fin n → 𝒳 | η < sqDev P 𝓖 y} :=
    measurableSet_lt measurable_const (measurable_sqDev P hc hm n)
  rw [← map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample P) (map_canonSample P) n,
    Measure.map_apply (measurable_pi_iff.2 fun i => measurable_canonSample _) hmeasS]
  refine measure_mono fun ω hω => ?_
  simp only [mem_preimage, mem_ofPred_eq] at hω
  rw [← ENNReal.ofReal_toReal hηt] at hω
  obtain ⟨f, hf, hlt⟩ := lt_biSup_iff.1 hω
  obtain ⟨g, hg, hlt⟩ := lt_biSup_iff.1 hlt
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff'] at hlt
  have hmem : f + -g ∈ D := mem_image2_of_mem hf (mem_image_of_mem _ hg)
  have he : f + -g = fun x => f x - g x := by
    funext x
    simp [sub_eq_add_neg]
  refine ⟨⟨f + -g, hmem⟩, ?_⟩
  simp only [he]
  exact hlt.1

/-- **(B) for `L₂`-Donsker classes with a square-integrable envelope**: a countable class of
measurable functions with `IsDonskerL2 P 𝓖` and an envelope in `L₂(P)` satisfies
`IsSqDevGCMean P 𝓖` (Lemma 2.10.16, vdV&W (2023), p. 286, for `𝓖 − 𝓖`, in mean). -/
theorem IsDonskerL2.isSqDevGCMean {𝓖 : Set (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓖)
    (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) : IsSqDevGCMean P 𝓖 :=
  isSqDevGCMean_of_tendsto_measure hc hm hG2 hG (hD.tendsto_measure_sqDev hc hm hG2 hG)

end SqDev

/-! ### (C) Small `L₂(P)` entropy from Sudakov's minoration at a fixed sample -/

section Entropy

open GaussianApprox GaussianComparison LipschitzDonsker
open scoped Matrix

omit [IsProbabilityMeasure P] in
/-- `ε² < P h²` when `ε < ‖h‖_{P,2}`. -/
theorem sq_lt_integral_sq_of_lt_eLpNorm {h : 𝒳 → ℝ} (hh : MemLp h 2 P) {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : ENNReal.ofReal ε < eLpNorm h 2 P) : ε ^ 2 < ∫ x, h x ^ 2 ∂P := by
  rw [hh.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.ofReal_lt_ofReal_iff'] at hlt
  have heq : ∫ x, ‖h x‖ ^ (ENNReal.toReal 2) ∂P = ∫ x, h x ^ 2 ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [heq, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at hlt
  exact (Real.lt_sqrt hε).1 hlt.1

omit [MeasurableSpace 𝒳] in
/-- **Sudakov's minoration for the Gaussian multiplier process at a fixed sample**
(vdV&W (2023), Proposition A.2.6, p. 607, in the library's form `sudakov_minoration`): if
`c₀, …, c_m` have all increments `cⱼ − c₀` in `𝓗` and are separated in the sample,
`∑ᵢ (cⱼ − cₖ)(yᵢ)² ≥ n a²` for `j ≠ k`, and `m ≥ e √(2π)`, then
`((1 − e⁻¹)/√2) √n a √(log (m / (e √(2π)))) ≤ E_ξ ‖∑ᵢ ξᵢ δ_{yᵢ}‖_𝓗`. -/
theorem ofReal_sudakov_le_lintegral_wSup {𝓗 : Set (𝒳 → ℝ)} {n m : ℕ} (y : Fin n → 𝒳)
    (c : Fin (m + 1) → 𝒳 → ℝ) (hc𝓗 : ∀ j, c j - c 0 ∈ 𝓗) {a : ℝ} (ha : 0 ≤ a)
    (hsep : ∀ j k, j ≠ k → (n : ℝ) * a ^ 2 ≤ ∑ i, (c j (y i) - c k (y i)) ^ 2)
    (hm : Real.exp 1 * √(2 * Real.pi) ≤ m) :
    ENNReal.ofReal ((1 - Real.exp (-1)) / √2 * (√(n : ℝ) * a) *
        √(Real.log (m / (Real.exp 1 * √(2 * Real.pi))))) ≤
      ∫⁻ ξ, wSup 𝓗 ξ y ∂gaussPi (Fin n) := by
  set A : Matrix (Fin (m + 1)) (Fin n) ℝ := fun j i => c j (y i) - c 0 (y i) with hA
  have hsepA : ∀ j k, j ≠ k → (√(n : ℝ) * a) ^ 2 ≤ ∑ i, (A j i - A k i) ^ 2 := by
    intro j k hjk
    simp only [A, sub_sub_sub_cancel_right]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact hsep j k hjk
  have hsud := sudakov_minoration A (by positivity) hsepA hm
  have hv0 : ∀ ξ, 0 ≤ vmax (A *ᵥ ξ) := fun ξ => by
    have h1 := le_vmax (A *ᵥ ξ) 0
    have h0 : (A *ᵥ ξ) 0 = 0 := by simp [A, Matrix.mulVec, dotProduct]
    linarith
  have hle : ∀ ξ, ENNReal.ofReal (vmax (A *ᵥ ξ)) ≤ wSup 𝓗 ξ y := by
    intro ξ
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (m + 1)))
      (A *ᵥ ξ)
    change ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty (A *ᵥ ξ)) ≤ _
    rw [hj]
    refine le_trans ?_ (le_iSup₂ (f := fun h (_ : h ∈ 𝓗) => ‖∑ i, ξ i * h (y i)‖ₑ)
      (c j - c 0) (hc𝓗 j))
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_abs_self _))
    simp only [A, Matrix.mulVec, dotProduct, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc ENNReal.ofReal ((1 - Real.exp (-1)) / √2 * (√(n : ℝ) * a) *
        √(Real.log (m / (Real.exp 1 * √(2 * Real.pi)))))
      ≤ ENNReal.ofReal (∫ ξ, vmax (A *ᵥ ξ) ∂gaussPi (Fin n)) := ENNReal.ofReal_le_ofReal hsud
    _ = ∫⁻ ξ, ENNReal.ofReal (vmax (A *ᵥ ξ)) ∂gaussPi (Fin n) :=
        ofReal_integral_eq_lintegral_ofReal (integrable_vmax_mulVec A)
          (Eventually.of_forall hv0)
    _ ≤ _ := lintegral_mono hle

/-- **The Sudakov bound on a cell** (the step of the proof of Lemma 2.10.17, vdV&W (2023),
p. 286, that uses Sudakov's inequality, here for the multiplier processes at the sample rather
than for the limit): let `𝓖` be countable with measurable `L₂(P)` members, the deviations
`sup_{f,g} |ℙₙ(f − g)² − P(f − g)²|` tend to `0` in probability, and
`n^{-1/2} E‖∑ ξᵢ δ_{Xᵢ}‖_{𝓖_δ} ≤ W` for all large `n`. Then every finite `F ⊆ 𝓖` with all
distances `< δ` and `ε`-separated in `L₂(P)` has `ε √(log #F) ≤ C W + b ε`, with the library's
constants `C = 4/(1 − e⁻¹)`, `b = √(log 16)`. -/
theorem mul_sqrt_log_card_le_of_gaussMult {𝓖 : Set (𝒳 → ℝ)} (hc : 𝓖.Countable)
    (hm : ∀ f ∈ 𝓖, Measurable f) (h2 : ∀ f ∈ 𝓖, MemLp f 2 P)
    (hprob : ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => P) {y | η < sqDev P 𝓖 y}) atTop (𝓝 0))
    {δ W : ℝ} (hW : 0 ≤ W)
    (hev : ∀ᶠ n : ℕ in atTop, (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ ξ, weightedMean P (closeDiffs P 𝓖 δ) ξ ∂gaussPi (Fin n) ≤ ENNReal.ofReal W)
    {ε : ℝ} (hε : 0 < ε) (F : Finset (𝒳 → ℝ)) (hF : (F : Set (𝒳 → ℝ)) ⊆ 𝓖)
    (hclose : ∀ f ∈ F, ∀ g ∈ F, eLpNorm (f - g) 2 P < ENNReal.ofReal δ)
    (hsep : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → ENNReal.ofReal ε < eLpNorm (f - g) 2 P) :
    ε * √(Real.log F.card) ≤ 4 / (1 - Real.exp (-1)) * W + √(Real.log 16) * ε := by
  classical
  have he1 : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num); linarith
  have hl16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hCW : 0 ≤ 4 / (1 - Real.exp (-1)) * W := by positivity
  rcases Nat.eq_zero_or_pos F.card with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, Real.sqrt_zero, mul_zero]; positivity
  obtain ⟨m, hmF⟩ : ∃ m, F.card = m + 1 := ⟨F.card - 1, by omega⟩
  set cst := Real.exp 1 * √(2 * Real.pi) with hcst
  have hc7 : cst ≤ 7 := exp_one_mul_sqrt_two_pi_le_seven
  have hcpos : 0 < cst := by positivity
  by_cases hbig : cst ≤ m
  swap
  · have hle : √(Real.log F.card) ≤ √(Real.log 16) := by
      refine Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast hpos) ?_)
      rw [hmF]; push_cast; linarith [not_le.1 hbig]
    have := mul_le_mul_of_nonneg_left hle hε.le
    linarith
  -- enumerate `F`
  have hcardF : Fintype.card F = m + 1 := by rw [Fintype.card_coe, hmF]
  set e := Fintype.equivFinOfCardEq hcardF
  set c : Fin (m + 1) → 𝒳 → ℝ := fun i => (e.symm i : 𝒳 → ℝ) with hcdef
  have hcF : ∀ i, c i ∈ F := fun i => (e.symm i).2
  have hcinj : Function.Injective c := fun i j hij => e.symm.injective (Subtype.ext hij)
  have hc𝓗 : ∀ j, c j - c 0 ∈ closeDiffs P 𝓖 δ := fun j =>
    ⟨(c j, c 0), ⟨hF (hcF j), hF (hcF 0), hclose _ (hcF j) _ (hcF 0)⟩, rfl⟩
  -- the good event
  set a : ℝ := ε / √2 with hadef
  have ha : 0 ≤ a := by positivity
  have ha2 : a ^ 2 = ε ^ 2 / 2 := by
    rw [hadef, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  set η : ℝ≥0∞ := ENNReal.ofReal (ε ^ 2 / 2)
  have hη : 0 < η := ENNReal.ofReal_pos.2 (by positivity)
  have hBev := (ENNReal.tendsto_nhds_zero.1 (hprob η hη)) 2⁻¹ (by norm_num)
  obtain ⟨n, hn1, hnW, hnB⟩ := ((eventually_ge_atTop 1).and (hev.and hBev)).exists
  set μ := Measure.pi fun _ : Fin n => P
  set B := {y : Fin n → 𝒳 | η < sqDev P 𝓖 y}
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (measurable_sqDev P hc hm n)
  have hEhalf : 2⁻¹ ≤ μ Bᶜ := by
    have hsum := measure_add_measure_compl (μ := μ) hBm
    rw [measure_univ] at hsum
    have h1 : 1 ≤ 2⁻¹ + μ Bᶜ := hsum ▸ add_le_add hnB le_rfl
    rw [← ENNReal.one_sub_inv_two]
    exact tsub_le_iff_left.2 h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  -- separation in the sample on the good event
  have hsepy : ∀ y ∈ Bᶜ, ∀ j k, j ≠ k → (n : ℝ) * a ^ 2 ≤ ∑ i, (c j (y i) - c k (y i)) ^ 2 := by
    intro y hy j k hjk
    have hy' : sqDev P 𝓖 y ≤ η := not_lt.1 hy
    have hfg : ‖(n : ℝ)⁻¹ * ∑ i, (c j (y i) - c k (y i)) ^ 2 -
        ∫ z, (c j z - c k z) ^ 2 ∂P‖ₑ ≤ η :=
      le_trans (le_iSup₂_of_le (f := fun f (_ : f ∈ 𝓖) => ⨆ g ∈ 𝓖,
          ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2 - ∫ z, (f z - g z) ^ 2 ∂P‖ₑ)
        (c j) (hF (hcF j)) (le_iSup₂ (f := fun g (_ : g ∈ 𝓖) =>
          ‖(n : ℝ)⁻¹ * ∑ i, (c j (y i) - g (y i)) ^ 2 - ∫ z, (c j z - g z) ^ 2 ∂P‖ₑ)
          (c k) (hF (hcF k)))) hy'
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfg
    have hP : ε ^ 2 < ∫ z, (c j z - c k z) ^ 2 ∂P :=
      sq_lt_integral_sq_of_lt_eLpNorm ((h2 _ (hF (hcF j))).sub (h2 _ (hF (hcF k)))) hε.le
        (hsep _ (hcF j) _ (hcF k) (hcinj.ne hjk))
    have hmean : a ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, (c j (y i) - c k (y i)) ^ 2 := by
      rw [ha2]
      have := (abs_le.1 hfg).1
      linarith
    calc (n : ℝ) * a ^ 2 ≤ n * ((n : ℝ)⁻¹ * ∑ i, (c j (y i) - c k (y i)) ^ 2) :=
          mul_le_mul_of_nonneg_left hmean hn0.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
  -- integrate
  set X : ℝ := (1 - Real.exp (-1)) / √2 * (√(n : ℝ) * a) * √(Real.log (m / cst)) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hmeasW : Measurable (Function.uncurry fun (ξ : Fin n → ℝ) (y : Fin n → 𝒳) =>
      wSup (closeDiffs P 𝓖 δ) ξ y) :=
    measurable_wSup (closeDiffs_countable P hc δ) (by
        rintro _ ⟨p, ⟨hp1, hp2, -⟩, rfl⟩
        exact (hm _ hp1).sub (hm _ hp2))
      (c := fun ω : (Fin n → ℝ) × (Fin n → 𝒳) => ω.1)
      (y := fun ω : (Fin n → ℝ) × (Fin n → 𝒳) => ω.2)
      (fun i => (measurable_pi_apply i).comp measurable_fst)
      (fun i => (measurable_pi_apply i).comp measurable_snd)
  have hint : ENNReal.ofReal X * 2⁻¹ ≤
      ∫⁻ ξ, weightedMean P (closeDiffs P 𝓖 δ) ξ ∂gaussPi (Fin n) := by
    calc ENNReal.ofReal X * 2⁻¹ ≤ ENNReal.ofReal X * μ Bᶜ := mul_le_mul_right hEhalf _
      _ = ∫⁻ y, Bᶜ.indicator (fun _ => ENNReal.ofReal X) y ∂μ := by
          rw [lintegral_indicator_const hBm.compl]
      _ ≤ ∫⁻ y, ∫⁻ ξ, wSup (closeDiffs P 𝓖 δ) ξ y ∂gaussPi (Fin n) ∂μ := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Bᶜ
          · rw [indicator_of_mem hy]
            exact ofReal_sudakov_le_lintegral_wSup y c hc𝓗 ha (hsepy y hy) hbig
          · rw [indicator_of_notMem hy]
            exact zero_le
      _ = ∫⁻ ξ, weightedMean P (closeDiffs P 𝓖 δ) ξ ∂gaussPi (Fin n) := by
          exact (lintegral_lintegral_swap hmeasW.aemeasurable).symm
  have hsqrt : ENNReal.ofReal √(n : ℝ) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact Real.sqrt_pos.2 hn0
  have hfinal : ENNReal.ofReal (X / 2) ≤ ENNReal.ofReal (√(n : ℝ) * W) := by
    have h1 : ENNReal.ofReal X * 2⁻¹ ≤ ENNReal.ofReal √(n : ℝ) * ENNReal.ofReal W := by
      refine hint.trans ?_
      rw [← ENNReal.inv_mul_le_iff hsqrt ENNReal.ofReal_ne_top]
      exact hnW
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), div_eq_mul_inv,
      ENNReal.ofReal_mul hX0, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    simpa using h1
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfinal
  -- `ε √(log (m / cst)) ≤ C W`
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hmain : ε * √(Real.log (m / cst)) ≤ 4 / (1 - Real.exp (-1)) * W := by
    have hX : X = √(n : ℝ) * ((1 - Real.exp (-1)) / 2 * (ε * √(Real.log (m / cst)))) := by
      rw [hXdef, hadef]
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hX] at hfinal
    have h3 : (1 - Real.exp (-1)) / 2 * (ε * √(Real.log (m / cst))) ≤ 2 * W := by
      have h4 : √(n : ℝ) * ((1 - Real.exp (-1)) / 2 * (ε * √(Real.log (m / cst)))) ≤
          √(n : ℝ) * (2 * W) := by linarith
      exact le_of_mul_le_mul_left h4 hsn
    rw [div_mul_eq_mul_div, le_div_iff₀ he1]
    nlinarith
  -- split the logarithm
  have hlogsplit : √(Real.log F.card) ≤ √(Real.log (m / cst)) + √(Real.log 16) := by
    have hq : 1 ≤ (m : ℝ) / cst := (one_le_div hcpos).2 hbig
    have h16 : (F.card : ℝ) ≤ (m / cst) * 16 := by
      rw [hmF]; push_cast
      rw [div_mul_eq_mul_div, le_div_iff₀ hcpos]
      nlinarith
    have hl1 : 0 ≤ Real.log (m / cst) := Real.log_nonneg hq
    calc √(Real.log F.card) ≤ √(Real.log ((m / cst) * 16)) :=
          Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast hpos) h16)
      _ = √(Real.log (m / cst) + Real.log 16) := by
          rw [Real.log_mul (by positivity) (by norm_num)]
      _ ≤ √(Real.log (m / cst)) + √(Real.log 16) := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith [Real.sq_sqrt hl1, Real.sq_sqrt hl16,
            Real.sqrt_nonneg (Real.log (m / cst)), Real.sqrt_nonneg (Real.log 16),
            mul_nonneg (Real.sqrt_nonneg (Real.log (m / cst))) (Real.sqrt_nonneg (Real.log 16))]
  calc ε * √(Real.log F.card) ≤ ε * (√(Real.log (m / cst)) + √(Real.log 16)) :=
        mul_le_mul_of_nonneg_left hlogsplit hε.le
    _ = ε * √(Real.log (m / cst)) + √(Real.log 16) * ε := by ring
    _ ≤ _ := by linarith

omit [IsProbabilityMeasure P] in
/-- The triangle inequality through a centre: `‖f − g‖ ≤ ‖f − s‖ + ‖g − s‖`. -/
theorem eLpNorm_sub_le_of_centre (f g s : 𝒳 → ℝ) :
    eLpNorm (f - g) 2 P ≤ eLpNorm (f - s) 2 P + eLpNorm (g - s) 2 P := by
  have h := eLpNorm_add_le (μ := P) (p := 2) (f := f - s) (g := s - g) one_le_two
  rw [show f - s + (s - g) = f - g by abel, eLpNorm_sub_comm s g] at h
  exact h

/-- **Lemma 2.10.17, second assertion** (vdV&W (2023), p. 286), in the library's general form
for countable classes: let `𝓖` be countable with measurable `L₂(P)` members and finite
`L₂(P)`-nets inside `𝓖` at every radius (total boundedness), let the Gaussian multiplier
process be asymptotically equicontinuous in mean (`IsGaussMultEquicontinuous`), and let
`sup_{f,g ∈ 𝓖} |ℙₙ(f − g)² − P(f − g)²| → 0` in probability. Then `𝓖` has small `L₂(P)`
entropy: `δ √(log N(δ, 𝓖, L₂(P))) → 0` with nets inside `𝓖` (`HasSmallL2Entropy`).

Proof (deviation from the book): the book applies Sudakov's inequality to the Gaussian limit
`𝔾 + ξ P` (whose intrinsic semimetric is the `L₂(P)` distance). Here it is applied at a fixed
sample to the conditional Gaussian multiplier process `∑ ξᵢ f(Xᵢ)`
(`mul_sqrt_log_card_le_of_gaussMult`): on the event where the squared deviations are small, an
`ε`-separated set in `L₂(P)` is `ε/√2`-separated in `L₂(ℙₙ)`, and the multiplier hypothesis
bounds the expected supremum over each cell of a fixed net. The covering argument (cells of a
`δ/2`-net, `#F ≤ m · maxⱼ #(F ∩ Aⱼ)`) is the book's; a maximal separated set gives the net. -/
theorem hasSmallL2Entropy_of_gaussMult {𝓖 : Set (𝒳 → ℝ)} (hc : 𝓖.Countable)
    (hm : ∀ f ∈ 𝓖, Measurable f) (h2 : ∀ f ∈ 𝓖, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓖 ∧
      ∀ f ∈ 𝓖, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hA : IsGaussMultEquicontinuous P 𝓖)
    (hprob : ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => P) {y | η < sqDev P 𝓖 y}) atTop (𝓝 0)) :
    HasSmallL2Entropy P 𝓖 := by
  classical
  intro η hη
  have he1 : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num); linarith
  set C : ℝ := 4 / (1 - Real.exp (-1)) with hCdef
  have hC : 0 ≤ C := by positivity
  set b : ℝ := √(Real.log 16) with hbdef
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  set WA : ℝ := η / (4 * (C + 1)) with hWAdef
  have hWA : 0 < WA := by positivity
  obtain ⟨δA, hδA, hevA⟩ := hA WA hWA
  obtain ⟨S, hS, hSnet⟩ := hnet (δA / 2) (by positivity)
  set m₁ := S.card
  set ε₀ : ℝ := η / (4 * (√(Real.log m₁) + b + 1)) with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  -- every finite `ε`-separated subset is small
  have hK : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ F : Finset (𝒳 → ℝ), (F : Set (𝒳 → ℝ)) ⊆ 𝓖 →
      (∀ f ∈ F, ∀ g ∈ F, f ≠ g → ENNReal.ofReal ε < eLpNorm (f - g) 2 P) →
      ε * √(Real.log F.card) ≤ η / 2 := by
    intro ε hε hεε₀ F hF hsep
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simp only [Finset.card_empty, Nat.cast_zero, Real.log_zero, Real.sqrt_zero, mul_zero]
      positivity
    have hc' : ∀ f ∈ F, ∃ s ∈ S, eLpNorm (f - s) 2 P < ENNReal.ofReal (δA / 2) :=
      fun f hf => hSnet f (hF hf)
    choose! cof hcofS hcofd using hc'
    have hmaps : ∀ f ∈ F, cof f ∈ S := fun f hf => hcofS f hf
    have hSne : S.Nonempty := ⟨_, hmaps _ hFne.choose_spec⟩
    obtain ⟨s₀, hs₀, hmax⟩ := S.exists_max_image (fun s => (F.filter fun f => cof f = s).card)
      hSne
    set G := F.filter fun f => cof f = s₀
    have hcard : F.card ≤ m₁ * G.card := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      exact (Finset.sum_le_card_nsmul _ _ _ fun s hs => hmax s hs).trans_eq (smul_eq_mul _ _)
    have hG1 : 1 ≤ G.card := by
      by_contra h0
      push Not at h0
      have : m₁ * G.card = 0 := by rw [Nat.lt_one_iff.1 h0, mul_zero]
      have := Finset.card_pos.2 hFne
      omega
    have hm1 : 1 ≤ m₁ := Finset.card_pos.2 hSne
    have hGF : G ⊆ F := Finset.filter_subset _ _
    have hGclose : ∀ f ∈ G, ∀ g ∈ G, eLpNorm (f - g) 2 P < ENNReal.ofReal δA := by
      intro f hf g hg
      have hf' := Finset.mem_filter.1 hf
      have hg' := Finset.mem_filter.1 hg
      have hd1 := hcofd f hf'.1
      have hd2 := hcofd g hg'.1
      rw [hf'.2] at hd1
      rw [hg'.2] at hd2
      calc eLpNorm (f - g) 2 P ≤ eLpNorm (f - s₀) 2 P + eLpNorm (g - s₀) 2 P :=
            eLpNorm_sub_le_of_centre f g s₀
        _ < ENNReal.ofReal (δA / 2) + ENNReal.ofReal (δA / 2) := ENNReal.add_lt_add hd1 hd2
        _ = ENNReal.ofReal δA := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    have hGb := mul_sqrt_log_card_le_of_gaussMult hc hm h2 hprob hWA.le hevA hε G
      ((Finset.coe_subset.2 hGF).trans hF) hGclose
      fun f hf g hg hfg => hsep f (hGF hf) g (hGF hg) hfg
    have hlog : √(Real.log F.card) ≤ √(Real.log m₁) + √(Real.log G.card) := by
      refine le_trans (Real.sqrt_le_sqrt (Real.log_le_log ?_ ?_)) (sqrt_log_mul_le hm1 hG1)
      · exact_mod_cast Finset.card_pos.2 hFne
      · exact_mod_cast hcard
    have hCW : C * WA ≤ η / 4 := by
      rw [hWAdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hεb : ε * (√(Real.log m₁) + b) ≤ η / 4 := by
      have h1 : ε * (√(Real.log m₁) + b + 1) ≤ η / 4 := by
        have := hεε₀
        rw [hε₀def, le_div_iff₀ (by positivity)] at this
        nlinarith [Real.sqrt_nonneg (Real.log m₁)]
      nlinarith
    calc ε * √(Real.log F.card) ≤ ε * (√(Real.log m₁) + √(Real.log G.card)) :=
          mul_le_mul_of_nonneg_left hlog hε.le
      _ = ε * √(Real.log m₁) + ε * √(Real.log G.card) := by ring
      _ ≤ ε * √(Real.log m₁) + (C * WA + b * ε) := by
          gcongr
      _ ≤ η / 2 := by nlinarith
  -- nets from maximal separated sets
  refine ⟨2 * ε₀, by positivity, fun δ hδ hδlt => ?_⟩
  set ε : ℝ := δ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hεle : ε ≤ ε₀ := by rw [hεdef]; linarith
  set Sep : Finset (𝒳 → ℝ) → Prop := fun F => (F : Set (𝒳 → ℝ)) ⊆ 𝓖 ∧
    ∀ f ∈ F, ∀ g ∈ F, f ≠ g → ENNReal.ofReal ε < eLpNorm (f - g) 2 P with hSepdef
  set Kc : ℕ := ⌊Real.exp ((η / 2 / ε) ^ 2)⌋₊
  have hbound : ∀ F, Sep F → F.card ≤ Kc := fun F hF =>
    Nat.le_floor (natCast_le_exp_of_mul_sqrt_log_le hε (hK ε hε hεle F hF.1 hF.2))
  set p : ℕ → Prop := fun k => ∃ F, Sep F ∧ F.card = k with hpdef
  have hp0 : p 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  set k := Nat.findGreatest p Kc
  obtain ⟨N, hN, hNk⟩ : p k := Nat.findGreatest_spec (Nat.zero_le Kc) hp0
  refine ⟨N, hN.1, fun f hf => ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hfN : f ∉ N := fun hfN => by
      have := hcon f hfN
      rw [sub_self, eLpNorm_zero] at this
      exact absurd this (not_le.2 (ENNReal.ofReal_pos.2 hδ))
    have hins : Sep (insert f N) := by
      refine ⟨?_, ?_⟩
      · rw [Finset.coe_insert]
        exact insert_subset hf hN.1
      · intro u hu v hv huv
        rw [Finset.mem_insert] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact absurd rfl huv
        · exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff hδ |>.2 (by linarith))
            (hcon v hv)
        · rw [eLpNorm_sub_comm]
          exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff hδ |>.2 (by linarith))
            (hcon u hu)
        · exact hN.2 u hu v hv huv
    have hcardins : (insert f N).card = k + 1 := by rw [Finset.card_insert_of_notMem hfN, hNk]
    have hle := Nat.le_findGreatest (P := p) (hcardins ▸ hbound _ hins) ⟨_, hins, hcardins⟩
    omega
  · have := hK ε hε hεle N hN.1 hN.2
    rw [hεdef] at this
    nlinarith

/-- **(C) for `L₂`-Donsker classes with a square-integrable envelope**: a countable class of
measurable functions with `IsDonskerL2 P 𝓖` and an envelope in `L₂(P)` has small `L₂(P)`
entropy (Lemma 2.10.17, second assertion, vdV&W (2023), p. 286). -/
theorem IsDonskerL2.hasSmallL2Entropy {𝓖 : Set (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓖)
    (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) : HasSmallL2Entropy P 𝓖 :=
  hasSmallL2Entropy_of_gaussMult hc hm hD.1 hD.2.1 (hD.isGaussMultEquicontinuous hc hm hG2 hG)
    (hD.tendsto_measure_sqDev hc hm hG2 hG)

end Entropy

/-! ### Theorem 2.10.8 for countable Donsker classes with square-integrable envelopes -/

section Main

variable {ι : Type*} [Fintype ι]

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284), asymptotic equicontinuity form**, for countable
`L₂`-Donsker classes with square-integrable envelopes: if each `𝓖ₗ` is a countable class of
measurable functions with `IsDonskerL2 P 𝓖ₗ` and an envelope `Fₗ ∈ L₂(P)`, `φ` is measurable
with (2.10.7) for a constant `K`, and `φ∘f₀ ∈ L₂(P)` for one `f₀ ∈ 𝓖₁ × ⋯ × 𝓖ₖ`, then
`f ↦ 𝔾ₙ(φ∘f)` is asymptotically equicontinuous for the product `L₂(P)` metric. The three
per-class hypotheses of `isCompEquicontinuous_of_gaussian` are supplied by
`IsDonskerL2.isGaussMultEquicontinuous`, `IsDonskerL2.isSqDevGCMean` and
`IsDonskerL2.hasSmallL2Entropy`. -/
theorem isCompEquicontinuous_of_isDonskerL2 {K : ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓖 : ι → Set (𝒳 → ℝ)} (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ)
    (hD : ∀ l, IsDonskerL2 P (𝓖 l)) (h𝓖c : ∀ l, (𝓖 l).Countable)
    (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f) {F : ι → 𝒳 → ℝ} (hF2 : ∀ l, MemLp (F l) 2 P)
    (hF : ∀ l, ∀ f ∈ 𝓖 l, ∀ z, |f z| ≤ F l z)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsCompEquicontinuous P φ 𝓖 :=
  isCompEquicontinuous_of_gaussian hφ hφm h𝓖c hm (fun l => (hD l).1) hf₀ h0
    (fun l => (hD l).isGaussMultEquicontinuous (h𝓖c l) (hm l) (hF2 l) (hF l))
    (fun l => (hD l).isSqDevGCMean (h𝓖c l) (hm l) (hF2 l) (hF l))
    (fun l => (hD l).hasSmallL2Entropy (h𝓖c l) (hm l) (hF2 l) (hF l))

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284) for countable Donsker classes with
square-integrable envelopes**, with no further hypotheses: if each `𝓖ₗ` is a countable class
of measurable functions with `IsDonskerL2 P 𝓖ₗ` (the library's `L₂(P)` form of the Donsker
property) and an envelope `Fₗ ∈ L₂(P)`, `φ : ℝᵏ → ℝ` is measurable with (2.10.7)
`|φ∘f(x) − φ∘g(x)|² ≤ K ∑ₗ (fₗ(x) − gₗ(x))²`, and `φ∘f₀ ∈ L₂(P)` for one `f₀`, then
`φ∘(𝓖₁, …, 𝓖ₖ)` is `P`-Donsker.

Compared with the book: the book assumes `𝓖ₗ` Donsker with `‖P‖_{𝓖ₗ} < ∞` (no envelope
moment, arbitrary index sets, outer probabilities) and `K = 1`. Here the classes are countable
with measurable members, `IsDonskerL2` replaces the book's Donsker property (for classes with
`P Fₗ² < ∞` the two coincide up to measurability: `IsDonskerL2.isDonsker` and
`IsDonsker.isDonskerL2`), and the envelopes are square-integrable; the general `K` is the
library's. The square-integrable envelope is used in all three per-class steps (the Rademacher
mean bound via Lemma 2.3.11, the uniform integrability of the squared deviations, and
Lemma 2.10.16 for `𝓖ₗ − 𝓖ₗ`). No nonemptiness hypothesis is needed: `f₀` makes every `𝓖ₗ`
nonempty, and the per-class steps treat empty classes separately. -/
theorem isDonsker_compClass_of_isDonskerL2 {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓖 : ι → Set (𝒳 → ℝ)}
    (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ)
    (hD : ∀ l, IsDonskerL2 P (𝓖 l)) (h𝓖c : ∀ l, (𝓖 l).Countable)
    (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f) {F : ι → 𝒳 → ℝ} (hF2 : ∀ l, MemLp (F l) 2 P)
    (hF : ∀ l, ∀ f ∈ 𝓖 l, ∀ z, |f z| ≤ F l z)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓖) :=
  isDonsker_compClass_of_gaussian hφ hφm h𝓖c hm (fun l => (hD l).1)
    (fun l => (hF2 l).integrable one_le_two) hF hf₀ h0
    (fun l => (hD l).isGaussMultEquicontinuous (h𝓖c l) (hm l) (hF2 l) (hF l))
    (fun l => (hD l).isSqDevGCMean (h𝓖c l) (hm l) (hF2 l) (hF l))
    (fun l => (hD l).hasSmallL2Entropy (h𝓖c l) (hm l) (hF2 l) (hF l))

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284) in the book's Donsker predicate**, for countable
classes with square-integrable envelopes: if each `𝓖ₗ` is a countable `P`-Donsker class
(`IsDonsker`, the book's definition, p. 130) of measurable functions with an envelope
`Fₗ ∈ L₂(P)`, `φ` is measurable with (2.10.7) for a constant `K`, and `φ∘f₀ ∈ L₂(P)` for one
`f₀`, then `φ∘(𝓖₁, …, 𝓖ₖ)` is `P`-Donsker. The envelope gives `L₂(P)` members and bounded
means `|P f| ≤ P Fₗ` (the book's `‖P‖_{𝓖ₗ} < ∞`), so `IsDonsker.isDonskerL2` reduces to
`isDonsker_compClass_of_isDonskerL2`. -/
theorem isDonsker_compClass_of_isDonsker {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓖 : ι → Set (𝒳 → ℝ)}
    (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ)
    (hD : ∀ l, IsDonsker P (𝓖 l)) (h𝓖c : ∀ l, (𝓖 l).Countable)
    (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f) {F : ι → 𝒳 → ℝ} (hF2 : ∀ l, MemLp (F l) 2 P)
    (hF : ∀ l, ∀ f ∈ 𝓖 l, ∀ z, |f z| ≤ F l z)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓖) := by
  have h2 : ∀ l, ∀ f ∈ 𝓖 l, MemLp f 2 P := fun l f hf =>
    (hF2 l).of_le (hm l f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hF l f hf z).trans (le_abs_self _))
  exact isDonsker_compClass_of_isDonskerL2 hφ hφm
    (fun l => (hD l).isDonskerL2 (hm l) (h2 l)
      (fun f hf => abs_integral_le_integral_of_envelope ((hF2 l).integrable one_le_two)
        (hF l) hf))
    h𝓖c hm hF2 hF hf₀ h0

end Main

/-! ### Non-vacuity: an infinite class -/

section Example

/-- The rational half-line indicators `{1{x ≥ q} : q ∈ ℚ}` are `L₂`-Donsker under every law on
`ℝ` (Theorem 2.5.6, p. 194, through the bracketing bound for monotone functions). -/
theorem isDonskerL2_ratHalfLineClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonskerL2 P ratHalfLineClass := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hJ : l2BracketingIntegral P 1 ratHalfLineClass ≠ ⊤ :=
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)
  exact isDonskerL2_of_l2Bracketing hm hJ

/-- **Non-vacuity with a genuinely infinite class**: under every law `P` on `ℝ`, the per-class
hypotheses `IsGaussMultEquicontinuous`, `IsSqDevGCMean` and `HasSmallL2Entropy` hold for the
rational half-line indicators. -/
theorem ratHalfLineClass_hypotheses (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsGaussMultEquicontinuous P ratHalfLineClass ∧ IsSqDevGCMean P ratHalfLineClass ∧
      HasSmallL2Entropy P ratHalfLineClass := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hc : ratHalfLineClass.Countable := countable_range _
  have hD := isDonskerL2_ratHalfLineClass P
  exact ⟨hD.isGaussMultEquicontinuous hc hm (memLp_const 1) ratHalfLineClass_le_one,
    hD.isSqDevGCMean hc hm (memLp_const 1) ratHalfLineClass_le_one,
    hD.hasSmallL2Entropy hc hm (memLp_const 1) ratHalfLineClass_le_one⟩

/-- **Non-vacuity of Theorem 2.10.8** in the form `isDonsker_compClass_of_isDonskerL2`, with the
non-affine `φ = max` and two infinite classes: the pointwise maxima
`{max(1{x ≥ q}, 1{x ≥ r}) : q, r ∈ ℚ}` form a `P`-Donsker class under every law `P` on `ℝ`.
This class collapses: `max(1{x ≥ q}, 1{x ≥ r}) = 1{x ≥ min(q, r)}`, so it equals the original
class; `isDonsker_min_ratInterval` is a non-collapsing example. -/
theorem isDonsker_max_ratHalfLineClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonsker P (compClass (fun a : Fin 2 → ℝ => max (a 0) (a 1))
      ![ratHalfLineClass, ratHalfLineClass]) := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hc : ratHalfLineClass.Countable := countable_range _
  have hD := isDonskerL2_ratHalfLineClass P
  set f₁ : ℝ → ℝ := (Ici ((0 : ℚ) : ℝ)).indicator fun _ => 1 with hf₁
  have hf₁m : f₁ ∈ ratHalfLineClass := mem_range_self (0 : ℚ)
  refine isDonsker_compClass_of_isDonskerL2 (isLipschitzComp_max _)
    ((measurable_pi_apply 0).max (measurable_pi_apply 1)) (fun l => ?_) (fun l => ?_)
    (fun l => ?_) (F := fun _ _ => 1) (fun _ => memLp_const 1) (fun l => ?_)
    (f₀ := ![f₁, f₁]) (fun l _ => ?_) ?_
  · fin_cases l <;> exact hD
  · fin_cases l <;> exact hc
  · fin_cases l <;> exact hm
  · fin_cases l <;> exact ratHalfLineClass_le_one
  · fin_cases l <;> exact hf₁m
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_self]
    exact hD.1 f₁ hf₁m

/-- The indicators `1{x < q}` of the open lower half-lines at rational points. -/
noncomputable def ratLowerHalfLineClass : Set (ℝ → ℝ) := range fun q : ℚ => (Iio (q : ℝ)).indicator fun _ => 1

/-- Each `1{x < q}` is antitone with values in `[0, 1]`. -/
theorem ratLowerHalfLineClass_subset : ratLowerHalfLineClass ⊆ monotoneUnitClass := by
  rintro _ ⟨q, rfl⟩
  dsimp only
  refine ⟨Or.inr fun a b hab => ?_, fun x => ?_⟩
  · by_cases hb : b ∈ Iio (q : ℝ)
    · rw [indicator_of_mem hb,
        indicator_of_mem (mem_Iio.2 (lt_of_le_of_lt hab (mem_Iio.1 hb)))]
    · rw [indicator_of_notMem hb]
      exact indicator_nonneg (fun _ _ => zero_le_one) a
  · by_cases hx : x ∈ Iio (q : ℝ)
    · rw [indicator_of_mem hx]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [indicator_of_notMem hx]
      exact ⟨le_rfl, zero_le_one⟩

/-- The constant `1` is an envelope of the lower half-line indicators. -/
theorem ratLowerHalfLineClass_le_one :
    ∀ f ∈ ratLowerHalfLineClass, ∀ z, |f z| ≤ (fun _ => (1 : ℝ)) z := by
  rintro _ ⟨q, rfl⟩ z
  by_cases hz : z ∈ Iio (q : ℝ) <;> simp [hz]

/-- The lower half-line indicators are `L₂`-Donsker under every law on `ℝ` (Theorem 2.5.6,
p. 194, through the bracketing bound for monotone functions). -/
theorem isDonskerL2_ratLowerHalfLineClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonskerL2 P ratLowerHalfLineClass := by
  have hm : ∀ f ∈ ratLowerHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Iio
  have hJ : l2BracketingIntegral P 1 ratLowerHalfLineClass ≠ ⊤ :=
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratLowerHalfLineClass_subset)
  exact isDonskerL2_of_l2Bracketing hm hJ

/-- **Non-vacuity of Theorem 2.10.8 with a non-collapsing class**: with `φ = min` (non-affine)
applied to the upper and lower rational half-line indicators, the class
`{min(1{x ≥ q}, 1{x < r}) : q, r ∈ ℚ} = {1{q ≤ x < r}}` of indicators of rational intervals
(together with `0`) is `P`-Donsker under every law `P` on `ℝ`. It is neither of the two input
classes. -/
theorem isDonsker_min_ratInterval (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonsker P (compClass (fun a : Fin 2 → ℝ => min (a 0) (a 1))
      ![ratHalfLineClass, ratLowerHalfLineClass]) := by
  have hm₁ : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hm₂ : ∀ f ∈ ratLowerHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Iio
  have hc₁ : ratHalfLineClass.Countable := countable_range _
  have hc₂ : ratLowerHalfLineClass.Countable := countable_range _
  have hD₁ := isDonskerL2_ratHalfLineClass P
  have hD₂ := isDonskerL2_ratLowerHalfLineClass P
  set f₁ : ℝ → ℝ := (Ici ((0 : ℚ) : ℝ)).indicator fun _ => 1 with hf₁
  set g₁ : ℝ → ℝ := (Iio ((1 : ℚ) : ℝ)).indicator fun _ => 1 with hg₁
  have hf₁m : f₁ ∈ ratHalfLineClass := mem_range_self (0 : ℚ)
  have hg₁m : g₁ ∈ ratLowerHalfLineClass := mem_range_self (1 : ℚ)
  refine isDonsker_compClass_of_isDonskerL2 (isLipschitzComp_min _)
    ((measurable_pi_apply 0).min (measurable_pi_apply 1)) (fun l => ?_) (fun l => ?_)
    (fun l => ?_) (F := fun _ _ => 1) (fun _ => memLp_const 1) (fun l => ?_)
    (f₀ := ![f₁, g₁]) (fun l _ => ?_) ?_
  · fin_cases l
    · exact hD₁
    · exact hD₂
  · fin_cases l
    · exact hc₁
    · exact hc₂
  · fin_cases l
    · exact hm₁
    · exact hm₂
  · fin_cases l
    · exact ratHalfLineClass_le_one
    · exact ratLowerHalfLineClass_le_one
  · fin_cases l
    · exact hf₁m
    · exact hg₁m
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := (ratHalfLineClass_subset hf₁m).2
    have h2 := (ratLowerHalfLineClass_subset hg₁m).2
    refine (memLp_const (1 : ℝ)).of_le
      ((hm₁ f₁ hf₁m).min (hm₂ g₁ hg₁m)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_le]
    exact ⟨by linarith [le_min (h1 x).1 (h2 x).1], (min_le_left _ _).trans (h1 x).2⟩

end Example

end EmpiricalProcess
