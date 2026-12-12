/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaSeriesLaplace
import EmpiricalProcess.Literature.BednorzLatalaGaussianSeries

/-!
# `b(T)` and `g(T)` on a countably infinite coordinate set: the series definitions

For a countable coordinate set `I`, [BL14] defines the Bernoulli and Gaussian processes as the
almost surely convergent series `X_t = ∑_{i ∈ I} tᵢ εᵢ` and `G_t = ∑_{i ∈ I} tᵢ gᵢ`
(`t ∈ ℓ²(I)`, p. 1168), and `b(T) = sup_{F ⊆ T finite} E max_{t ∈ F} X_t`, likewise `g(T)`
(p. 1167), where

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203.

This file treats a countably infinite `I` with an arbitrary enumeration `e : ℕ ≃ I`. The signs
`(εᵢ)_{i ∈ I}` and the Gaussians `(gᵢ)_{i ∈ I}` are the coordinates of `{−1, 1}^I` and `ℝ^I`
under the infinite product laws (`signFamilyMeasure`, `gaussFamilyMeasure`), and the series are
summed along the enumeration: `X^e_t = ∑ₙ t_{e n} ε_{e n}` (`signSeriesAlong`) and
`G^e_t = ∑ₙ t_{e n} g_{e n}` (`gaussSeriesAlong`). The main results identify the
finite-coordinate quantities `bernoulliBIndex T` and `gaussianGIndex T` (used for the Bernoulli
conjecture on an arbitrary index set) with these series-based quantities, for every `T ⊆ ℓ²(I)`
and every enumeration; in particular the series-based `b(T)` and `g(T)` do not depend on the
enumeration.

## Main declarations

* `measurePreserving_comp_equiv_sign`, `measurePreserving_comp_equiv_gauss`: `ω ↦ ω ∘ e`
  carries the product laws on `I` to those on `ℕ`.
* `ae_tendsto_signSeriesAlong`, `ae_tendsto_gaussSeriesAlong`: for `t ∈ ℓ²(I)` the partial
  sums along `e` converge almost surely to `X^e_t` and `G^e_t`.
* `bernoulliBIndex_image_comp_equiv`, `gaussianGIndex_image_comp_equiv`: relabelling the
  coordinates by a bijection does not change `b` or `g`.
* `bernoulliBIndex_eq_iSup_seriesSupMeanAlong`, `gaussianGIndex_eq_iSup_gaussSupMeanAlong`:
  **identification** for `T ⊆ ℓ²(I)` and every enumeration `e`.
* `iSup_seriesSupMeanAlong_eq`, `iSup_gaussSupMeanAlong_eq`: independence of the enumeration.
* `bernoulliBIndex_eq_iSup_seriesSupMeanAlong_int`,
  `bernoulliBIndex_eq_iSup_seriesSupMeanAlong_int_harmonic`: non-vacuity for `I = ℤ`, the
  second with an element of `ℓ²(ℤ) \ ℓ¹(ℤ)`.

## Deviations from [BL14]

* The series are summed along a chosen enumeration of `I`; the identification holds for every
  enumeration, which is what makes the series-based `b(T)` and `g(T)` well defined.
  `ae_signSeriesAlong_eq` and `ae_gaussSeriesAlong_eq` give almost-sure agreement for each
  fixed pair of enumerations. A finite coordinate set needs no series
  (`bernoulliBIndex_eq_bernoulliB`, `gaussianGIndex_eq_gaussianG`); `I = ℕ` with its
  own order is `bernoulliBIndex_eq_iSup_seriesSupMean`, `gaussianGIndex_eq_iSup_gaussSeriesSupMean`.
-/

namespace EmpiricalProcess.BednorzLatala

open Finset Real MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {I : Type*}

/-! ### Relabelling the coordinates -/

section Relabel

variable {J : Type*}

private theorem image_restrictAlong_image_comp (e : J ≃ I) {n : ℕ} (ι : Fin n ↪ J)
    (T : Set (I → ℝ)) :
    restrictAlong ι '' ((fun t ↦ t ∘ e) '' T) = restrictAlong (ι.trans e.toEmbedding) '' T := by
  rw [Set.image_image]
  rfl

private theorem image_restrictAlong_eq_comp (e : J ≃ I) {n : ℕ} (ι : Fin n ↪ I)
    (T : Set (I → ℝ)) :
    restrictAlong ι '' T =
      restrictAlong (ι.trans e.symm.toEmbedding) '' ((fun t ↦ t ∘ e) '' T) := by
  rw [Set.image_image]
  refine Set.image_congr fun t _ ↦ ?_
  funext k
  simp [restrictAlong]

/-- Relabelling the coordinates by a bijection `e : J ≃ I` does not change `b`:
`b({t ∘ e : t ∈ T}) = b(T)`. -/
theorem bernoulliBIndex_image_comp_equiv (e : J ≃ I) (T : Set (I → ℝ)) :
    bernoulliBIndex ((fun t ↦ t ∘ e) '' T) = bernoulliBIndex T := by
  apply le_antisymm
  · refine iSup₂_le fun n ι ↦ ?_
    rw [image_restrictAlong_image_comp]
    exact le_iSup₂_of_le (f := fun n (ι : Fin n ↪ I) ↦ bernoulliB (restrictAlong ι '' T)) n
      (ι.trans e.toEmbedding) le_rfl
  · refine iSup₂_le fun n ι ↦ ?_
    rw [image_restrictAlong_eq_comp e]
    exact le_iSup₂_of_le (f := fun n (ι : Fin n ↪ J) ↦
      bernoulliB (restrictAlong ι '' ((fun t ↦ t ∘ e) '' T))) n (ι.trans e.symm.toEmbedding)
      le_rfl

/-- Relabelling the coordinates by a bijection `e : J ≃ I` does not change `g`. -/
theorem gaussianGIndex_image_comp_equiv (e : J ≃ I) (T : Set (I → ℝ)) :
    gaussianGIndex ((fun t ↦ t ∘ e) '' T) = gaussianGIndex T := by
  apply le_antisymm
  · refine iSup₂_le fun n ι ↦ ?_
    rw [image_restrictAlong_image_comp]
    exact le_iSup₂_of_le (f := fun n (ι : Fin n ↪ I) ↦ gaussianG (restrictAlong ι '' T)) n
      (ι.trans e.toEmbedding) le_rfl
  · refine iSup₂_le fun n ι ↦ ?_
    rw [image_restrictAlong_eq_comp e]
    exact le_iSup₂_of_le (f := fun n (ι : Fin n ↪ J) ↦
      gaussianG (restrictAlong ι '' ((fun t ↦ t ∘ e) '' T))) n (ι.trans e.symm.toEmbedding)
      le_rfl

end Relabel

/-! ### The product laws on `I` and the series along an enumeration -/

variable (I) in
/-- The law of i.i.d. symmetric signs `(εᵢ)_{i ∈ I}` (`εᵢ = boolSign ωᵢ`). -/
noncomputable def signFamilyMeasure : Measure (I → Bool) :=
  Measure.infinitePi fun _ : I ↦ boolUniform

variable (I) in
/-- The law of i.i.d. standard Gaussians `(gᵢ)_{i ∈ I}`. -/
noncomputable def gaussFamilyMeasure : Measure (I → ℝ) :=
  Measure.infinitePi fun _ : I ↦ gaussianReal 0 1

/-- The sign series `X^e_t = ∑ₙ t_{e n} ε_{e n}` summed along the enumeration `e`. -/
noncomputable def signSeriesAlong (e : ℕ ≃ I) (t : I → ℝ) (ω : I → Bool) : ℝ :=
  signSeries (t ∘ e) (ω ∘ e)

/-- The Gaussian series `G^e_t = ∑ₙ t_{e n} g_{e n}` summed along the enumeration `e`. -/
noncomputable def gaussSeriesAlong (e : ℕ ≃ I) (t : I → ℝ) (ω : I → ℝ) : ℝ :=
  gaussSeries (t ∘ e) (ω ∘ e)

/-- `E max_{t ∈ F} X^e_t` (`0` for `F = ∅`). -/
noncomputable def seriesSupMeanAlong (e : ℕ ≃ I) (F : Finset (I → ℝ)) : ℝ :=
  if h : F.Nonempty then
    ∫ ω, F.sup' h (fun t ↦ signSeriesAlong e t ω) ∂signFamilyMeasure I else 0

/-- `E max_{t ∈ F} G^e_t` (`0` for `F = ∅`). -/
noncomputable def gaussSupMeanAlong (e : ℕ ≃ I) (F : Finset (I → ℝ)) : ℝ :=
  if h : F.Nonempty then
    ∫ ω, F.sup' h (fun t ↦ gaussSeriesAlong e t ω) ∂gaussFamilyMeasure I else 0

private theorem piCongrLeft_symm_eq_comp {β : Type*} (e : ℕ ≃ I) (ω : I → β) :
    Equiv.piCongrLeft (fun _ : ℕ ↦ β) e.symm ω = ω ∘ e := by
  funext n
  simp [Equiv.piCongrLeft_apply_eq_cast]

private theorem measurePreserving_comp_equiv {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] (e : ℕ ≃ I) :
    MeasurePreserving (fun ω : I → β ↦ ω ∘ e) (Measure.infinitePi fun _ : I ↦ ν)
      (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ ↦ β) (fun _ ↦ ν) e.symm
  refine ⟨measurable_pi_iff.2 fun n ↦ measurable_pi_apply (e n), ?_⟩
  convert h using 2
  funext ω
  exact (piCongrLeft_symm_eq_comp e ω).symm

/-- `ω ↦ ω ∘ e` carries i.i.d. signs indexed by `I` to i.i.d. signs indexed by `ℕ`. -/
theorem measurePreserving_comp_equiv_sign (e : ℕ ≃ I) :
    MeasurePreserving (fun ω : I → Bool ↦ ω ∘ e) (signFamilyMeasure I) signSeqMeasure :=
  measurePreserving_comp_equiv boolUniform e

/-- `ω ↦ ω ∘ e` carries i.i.d. `N(0, 1)` variables indexed by `I` to `N(0, 1)^ℕ`. -/
theorem measurePreserving_comp_equiv_gauss (e : ℕ ≃ I) :
    MeasurePreserving (fun ω : I → ℝ ↦ ω ∘ e) (gaussFamilyMeasure I)
      GeometricBorell.gaussianSeq :=
  measurePreserving_comp_equiv (gaussianReal 0 1) e

/-- For `t ∈ ℓ²(I)` the partial sums `∑_{n < N} t_{e n} ε_{e n}` converge almost surely under
the product law of the signs to `X^e_t` (`ae_tendsto_partialSignSum` transported along `e`). -/
theorem ae_tendsto_signSeriesAlong (e : ℕ ≃ I) {t : I → ℝ} (ht : Summable fun i ↦ t i ^ 2) :
    ∀ᵐ ω ∂signFamilyMeasure I, Tendsto (fun N ↦ ∑ n ∈ range N, t (e n) * boolSign (ω (e n)))
      atTop (𝓝 (signSeriesAlong e t ω)) :=
  (measurePreserving_comp_equiv_sign e).quasiMeasurePreserving.ae
    (ae_tendsto_partialSignSum ((e.summable_iff (f := fun i ↦ t i ^ 2)).2 ht))

/-- For `t ∈ ℓ²(I)` the partial sums `∑_{n < N} t_{e n} g_{e n}` converge almost surely under
the product Gaussian law to `G^e_t` (`ae_tendsto_partialGaussSum` transported along `e`). -/
theorem ae_tendsto_gaussSeriesAlong (e : ℕ ≃ I) {t : I → ℝ} (ht : Summable fun i ↦ t i ^ 2) :
    ∀ᵐ ω ∂gaussFamilyMeasure I, Tendsto (fun N ↦ ∑ n ∈ range N, t (e n) * ω (e n))
      atTop (𝓝 (gaussSeriesAlong e t ω)) :=
  (measurePreserving_comp_equiv_gauss e).quasiMeasurePreserving.ae
    (ae_tendsto_partialGaussSum ((e.summable_iff (f := fun i ↦ t i ^ 2)).2 ht))

private theorem measurable_sup'_of {Ω : Type*} [MeasurableSpace Ω] {F : Finset (ℕ → ℝ)}
    (hF : F.Nonempty) {X : (ℕ → ℝ) → Ω → ℝ} (hX : ∀ t, Measurable (X t)) :
    Measurable fun ω ↦ F.sup' hF (fun t ↦ X t ω) := by
  have h := Finset.measurable_sup' hF (f := fun t ω ↦ X t ω) fun t _ ↦ hX t
  convert h using 1
  funext ω
  rw [Finset.sup'_apply]

open Classical in
theorem seriesSupMeanAlong_eq (e : ℕ ≃ I) (F : Finset (I → ℝ)) :
    seriesSupMeanAlong e F = seriesSupMean (F.image fun t ↦ t ∘ e) := by
  classical
  by_cases hF : F.Nonempty
  · simp only [seriesSupMeanAlong, seriesSupMean, hF, hF.image, ↓reduceDIte]
    have hmp := measurePreserving_comp_equiv_sign e
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (measurable_sup'_of (hF.image _) measurable_signSeries).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Finset.sup'_image]
    rfl
  · have hF' : ¬ (F.image fun t ↦ t ∘ e).Nonempty := by rwa [Finset.image_nonempty]
    simp only [seriesSupMeanAlong, seriesSupMean, hF, hF', ↓reduceDIte]

open Classical in
theorem gaussSupMeanAlong_eq (e : ℕ ≃ I) (F : Finset (I → ℝ)) :
    gaussSupMeanAlong e F = gaussSeriesSupMean (F.image fun t ↦ t ∘ e) := by
  classical
  by_cases hF : F.Nonempty
  · simp only [gaussSupMeanAlong, gaussSeriesSupMean, hF, hF.image, ↓reduceDIte]
    have hmp := measurePreserving_comp_equiv_gauss e
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (measurable_sup'_of (hF.image _) measurable_gaussSeries).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Finset.sup'_image]
    rfl
  · have hF' : ¬ (F.image fun t ↦ t ∘ e).Nonempty := by rwa [Finset.image_nonempty]
    simp only [gaussSupMeanAlong, gaussSeriesSupMean, hF, hF', ↓reduceDIte]

open Classical in
/-- Reindexing a supremum over finite subsets along `t ↦ t ∘ e`. -/
private theorem iSup_finset_image_comp (e : ℕ ≃ I) (T : Set (I → ℝ))
    (φ : Finset (ℕ → ℝ) → ℝ≥0∞) :
    ⨆ (G : Finset (ℕ → ℝ)) (_ : (G : Set (ℕ → ℝ)) ⊆ (fun t ↦ t ∘ e) '' T), φ G =
      ⨆ (F : Finset (I → ℝ)) (_ : (F : Set (I → ℝ)) ⊆ T), φ (F.image fun t ↦ t ∘ e) := by
  classical
  apply le_antisymm
  · refine iSup₂_le fun G hG ↦ ?_
    obtain ⟨F, hFT, rfl⟩ := Finset.subset_set_image_iff.1 hG
    exact le_iSup₂_of_le (f := fun (F : Finset (I → ℝ)) (_ : (F : Set (I → ℝ)) ⊆ T) ↦
      φ (F.image fun t ↦ t ∘ e)) F hFT le_rfl
  · refine iSup₂_le fun F hFT ↦ ?_
    refine le_iSup₂_of_le (f := fun (G : Finset (ℕ → ℝ))
      (_ : (G : Set (ℕ → ℝ)) ⊆ (fun t ↦ t ∘ e) '' T) ↦ φ G) (F.image fun t ↦ t ∘ e) ?_ le_rfl
    rw [Finset.coe_image]
    exact Set.image_mono hFT

private theorem summable_comp_of_mem {e : ℕ ≃ I} {T : Set (I → ℝ)}
    (hT : ∀ t ∈ T, Summable fun i ↦ t i ^ 2) :
    ∀ s ∈ (fun t ↦ t ∘ e) '' T, Summable fun n ↦ s n ^ 2 := by
  rintro _ ⟨t, ht, rfl⟩
  exact (e.summable_iff (f := fun i ↦ t i ^ 2)).2 (hT t ht)

/-- **Identification of `b(T)` on a countably infinite coordinate set** ([BL14], pp. 1167–1168):
for `T ⊆ ℓ²(I)` and every enumeration `e : ℕ ≃ I`, the finite-coordinate `b(T)` equals
`sup_{F ⊆ T finite} E max_{t ∈ F} X^e_t`, where `X^e_t = ∑ₙ t_{e n} ε_{e n}` is the series
under the product law of the signs `(εᵢ)_{i ∈ I}`, almost surely convergent by
`ae_tendsto_signSeriesAlong`. -/
theorem bernoulliBIndex_eq_iSup_seriesSupMeanAlong (e : ℕ ≃ I) {T : Set (I → ℝ)}
    (hT : ∀ t ∈ T, Summable fun i ↦ t i ^ 2) :
    bernoulliBIndex T =
      ⨆ (F : Finset (I → ℝ)) (_ : (F : Set (I → ℝ)) ⊆ T),
        ENNReal.ofReal (seriesSupMeanAlong e F) := by
  rw [← bernoulliBIndex_image_comp_equiv e T,
    bernoulliBIndex_eq_iSup_seriesSupMean (summable_comp_of_mem hT),
    iSup_finset_image_comp e T fun G ↦ ENNReal.ofReal (seriesSupMean G)]
  simp_rw [seriesSupMeanAlong_eq]

/-- **Identification of `g(T)` on a countably infinite coordinate set** ([BL14], pp. 1167–1169):
for `T ⊆ ℓ²(I)` and every enumeration `e : ℕ ≃ I`, the finite-coordinate `g(T)` equals
`sup_{F ⊆ T finite} E max_{t ∈ F} G^e_t`, where `G^e_t = ∑ₙ t_{e n} g_{e n}` is the series
under the product law of the Gaussians `(gᵢ)_{i ∈ I}`, almost surely convergent by
`ae_tendsto_gaussSeriesAlong`. -/
theorem gaussianGIndex_eq_iSup_gaussSupMeanAlong (e : ℕ ≃ I) {T : Set (I → ℝ)}
    (hT : ∀ t ∈ T, Summable fun i ↦ t i ^ 2) :
    gaussianGIndex T =
      ⨆ (F : Finset (I → ℝ)) (_ : (F : Set (I → ℝ)) ⊆ T),
        ENNReal.ofReal (gaussSupMeanAlong e F) := by
  rw [← gaussianGIndex_image_comp_equiv e T,
    gaussianGIndex_eq_iSup_gaussSeriesSupMean (summable_comp_of_mem hT),
    iSup_finset_image_comp e T fun G ↦ ENNReal.ofReal (gaussSeriesSupMean G)]
  simp_rw [gaussSupMeanAlong_eq]

/-- The series-based `b(T)` does not depend on the enumeration of `I` (`T ⊆ ℓ²(I)`). -/
theorem iSup_seriesSupMeanAlong_eq (e e' : ℕ ≃ I) {T : Set (I → ℝ)}
    (hT : ∀ t ∈ T, Summable fun i ↦ t i ^ 2) :
    ⨆ (F : Finset (I → ℝ)) (_ : (F : Set (I → ℝ)) ⊆ T), ENNReal.ofReal (seriesSupMeanAlong e F) =
      ⨆ (F : Finset (I → ℝ)) (_ : (F : Set (I → ℝ)) ⊆ T),
        ENNReal.ofReal (seriesSupMeanAlong e' F) := by
  rw [← bernoulliBIndex_eq_iSup_seriesSupMeanAlong e hT,
    ← bernoulliBIndex_eq_iSup_seriesSupMeanAlong e' hT]

/-- The series-based `g(T)` does not depend on the enumeration of `I` (`T ⊆ ℓ²(I)`). -/
theorem iSup_gaussSupMeanAlong_eq (e e' : ℕ ≃ I) {T : Set (I → ℝ)}
    (hT : ∀ t ∈ T, Summable fun i ↦ t i ^ 2) :
    ⨆ (F : Finset (I → ℝ)) (_ : (F : Set (I → ℝ)) ⊆ T), ENNReal.ofReal (gaussSupMeanAlong e F) =
      ⨆ (F : Finset (I → ℝ)) (_ : (F : Set (I → ℝ)) ⊆ T),
        ENNReal.ofReal (gaussSupMeanAlong e' F) := by
  rw [← gaussianGIndex_eq_iSup_gaussSupMeanAlong e hT,
    ← gaussianGIndex_eq_iSup_gaussSupMeanAlong e' hT]

/-! ### Non-vacuity -/

/-- Non-vacuity for the coordinate set `I = ℤ` with the enumeration `ℕ ≃ ℤ` of
`Equiv.intEquivNat`: for `T = {e₀, −e₀}` (`e₀ = 𝟙_{0}`), the hypothesis `T ⊆ ℓ²(ℤ)` holds and
both identifications apply. -/
theorem bernoulliBIndex_eq_iSup_seriesSupMeanAlong_int :
    (∀ t ∈ ({Pi.single 0 1, -Pi.single 0 1} : Set (ℤ → ℝ)), Summable fun i ↦ t i ^ 2) ∧
    bernoulliBIndex ({Pi.single 0 1, -Pi.single 0 1} : Set (ℤ → ℝ)) =
      ⨆ (F : Finset (ℤ → ℝ)) (_ : (F : Set (ℤ → ℝ)) ⊆ {Pi.single 0 1, -Pi.single 0 1}),
        ENNReal.ofReal (seriesSupMeanAlong Equiv.intEquivNat.symm F) ∧
    gaussianGIndex ({Pi.single 0 1, -Pi.single 0 1} : Set (ℤ → ℝ)) =
      ⨆ (F : Finset (ℤ → ℝ)) (_ : (F : Set (ℤ → ℝ)) ⊆ {Pi.single 0 1, -Pi.single 0 1}),
        ENNReal.ofReal (gaussSupMeanAlong Equiv.intEquivNat.symm F) := by
  have hT : ∀ t ∈ ({Pi.single 0 1, -Pi.single 0 1} : Set (ℤ → ℝ)),
      Summable fun i ↦ t i ^ 2 := by
    have hs : Summable fun i ↦ (Pi.single 0 1 : ℤ → ℝ) i ^ 2 := by
      refine summable_of_ne_finset_zero (s := {0}) fun i hi ↦ ?_
      simp [Finset.mem_singleton.not.1 hi]
    rintro t (rfl | rfl)
    · exact hs
    · simpa only [Pi.neg_apply, neg_sq] using hs
  exact ⟨hT, bernoulliBIndex_eq_iSup_seriesSupMeanAlong _ hT,
    gaussianGIndex_eq_iSup_gaussSupMeanAlong _ hT⟩

/-- Non-vacuity with a genuinely conditionally convergent series: on `I = ℤ` with the
enumeration `e = Equiv.intEquivNat.symm`, let `tᵢ = 1/(e⁻¹(i) + 1)` (so `t_{e n} = 1/(n + 1)`
and `tᵢ ≍ 1/(2|i| + 1)`). Then `t ∈ ℓ²(ℤ) \ ℓ¹(ℤ)`, the series `X^e_t` converges almost surely,
and both identifications hold for `T = {t, −t}`. -/
theorem bernoulliBIndex_eq_iSup_seriesSupMeanAlong_int_harmonic :
    let t : ℤ → ℝ := fun i ↦ harmonicSeq (Equiv.intEquivNat i)
    (∀ s ∈ ({t, -t} : Set (ℤ → ℝ)), Summable fun i ↦ s i ^ 2) ∧ ¬ Summable t ∧
    (∀ᵐ ω ∂signFamilyMeasure ℤ, Tendsto (fun N ↦ ∑ n ∈ range N,
      t (Equiv.intEquivNat.symm n) * boolSign (ω (Equiv.intEquivNat.symm n)))
        atTop (𝓝 (signSeriesAlong Equiv.intEquivNat.symm t ω))) ∧
    bernoulliBIndex ({t, -t} : Set (ℤ → ℝ)) =
      ⨆ (F : Finset (ℤ → ℝ)) (_ : (F : Set (ℤ → ℝ)) ⊆ {t, -t}),
        ENNReal.ofReal (seriesSupMeanAlong Equiv.intEquivNat.symm F) ∧
    gaussianGIndex ({t, -t} : Set (ℤ → ℝ)) =
      ⨆ (F : Finset (ℤ → ℝ)) (_ : (F : Set (ℤ → ℝ)) ⊆ {t, -t}),
        ENNReal.ofReal (gaussSupMeanAlong Equiv.intEquivNat.symm F) := by
  intro t
  have hcomp : t ∘ Equiv.intEquivNat.symm = harmonicSeq := by
    funext n; simp [t]
  have hs : Summable fun i ↦ t i ^ 2 := by
    refine (Equiv.intEquivNat.symm.summable_iff (f := fun i ↦ t i ^ 2)).1 ?_
    simpa [Function.comp_def, t] using summable_harmonicSeq_sq
  have hT : ∀ s ∈ ({t, -t} : Set (ℤ → ℝ)), Summable fun i ↦ s i ^ 2 := by
    rintro s (rfl | rfl)
    · exact hs
    · simpa only [Pi.neg_apply, neg_sq] using hs
  refine ⟨hT, fun h ↦ not_summable_harmonicSeq ?_, ae_tendsto_signSeriesAlong _ hs,
    bernoulliBIndex_eq_iSup_seriesSupMeanAlong _ hT,
    gaussianGIndex_eq_iSup_gaussSupMeanAlong _ hT⟩
  rw [← hcomp]
  exact (Equiv.intEquivNat.symm.summable_iff).2 h

end EmpiricalProcess.BednorzLatala
