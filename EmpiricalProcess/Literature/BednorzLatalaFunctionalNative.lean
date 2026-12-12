/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaSeriesNative
import Mathlib.Basic.Denumerable

/-!
# Native series and the finite-subset functionals

Bednorz and Latała (2014), *On the boundedness of Bernoulli processes*,
Ann. Math. 180, pp. 1167–1169, define the expected supremum by finite
coefficient subsets. The results here retain arbitrary coefficient sets,
possibly infinite functional values, and the empty-subset convention zero.
They concern finite maxima and do not assert a measurable uncountable random
supremum. A fixed injection covers finite, infinite and empty coordinate sets.
-/

namespace EmpiricalProcess.BednorzLatala

open Real Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {I : Type*}

/-- The expected finite Bernoulli maximum on the actual native law, with
empty maximum assigned zero, as in Bednorz–Latała (2014), pp. 1167–1168. -/
noncomputable def seriesSupMeanOn (e : I ↪ ℕ) (F : Finset (I → ℝ)) : ℝ :=
  if h : F.Nonempty then
    ∫ ω, F.sup' h (fun t ↦ signSeriesOn e t ω) ∂signFamilyMeasure I else 0

/-- The expected finite Gaussian maximum on the actual native law, with
the finite-subset convention of Bednorz–Latała (2014), p. 1167. -/
noncomputable def gaussSupMeanOn (e : I ↪ ℕ) (F : Finset (I → ℝ)) : ℝ :=
  if h : F.Nonempty then
    ∫ ω, F.sup' h (fun t ↦ gaussSeriesOn e t ω) ∂gaussFamilyMeasure I else 0

private theorem native_sup_measurable {Ω A : Type*} [MeasurableSpace Ω]
    {F : Finset A} (hF : F.Nonempty) (X : A → Ω → ℝ) (hX : ∀ t, Measurable (X t)) :
    Measurable (fun ω ↦ F.sup' hF (fun t ↦ X t ω)) := by
  have h := Finset.measurable_sup' hF (f := fun t ω ↦ X t ω) fun t _ ↦ hX t
  convert h using 1
  funext ω
  rw [Finset.sup'_apply]

open Classical in
private theorem iSup_finset_image_native {A B : Type*} (f : A → B) (T : Set A)
    (φ : Finset B → ℝ≥0∞) :
    (⨆ (G : Finset B) (_ : (G : Set B) ⊆ f '' T), φ G) =
      ⨆ (F : Finset A) (_ : (F : Set A) ⊆ T), φ (F.image f) := by
  classical
  apply le_antisymm
  · refine iSup₂_le fun G hG ↦ ?_
    obtain ⟨F, hFT, rfl⟩ := Finset.subset_set_image_iff.1 hG
    exact le_iSup₂_of_le (f := fun (F : Finset A) (_ : (F : Set A) ⊆ T) ↦
      φ (F.image f)) F hFT le_rfl
  · refine iSup₂_le fun F hFT ↦ ?_
    refine le_iSup₂_of_le (f := fun (G : Finset B) (_ : (G : Set B) ⊆ f '' T) ↦ φ G)
      (F.image f) ?_ le_rfl
    rw [Finset.coe_image]
    exact Set.image_mono hFT

private theorem seriesSupMeanOn_along (e : I ↪ ℕ) (d : ℕ ≃ I)
    (F : Finset (I → ℝ)) (h2 : ∀ t ∈ F, Summable fun i ↦ t i ^ 2) :
    seriesSupMeanOn e F = seriesSupMeanAlong d F := by
  classical
  by_cases hF : F.Nonempty
  · simp only [seriesSupMeanOn, seriesSupMeanAlong, hF, ↓reduceDIte]
    apply integral_congr_ae
    have heq : ∀ t : F, signSeriesOn e t =ᵐ[signFamilyMeasure I] signSeriesAlong d t :=
      fun t ↦ ae_signSeriesOn_eq_along e d (h2 t t.2)
    filter_upwards [ae_all_iff.mpr heq] with ω hω
    apply Finset.sup'_congr _ rfl
    intro t ht
    exact hω ⟨t, ht⟩
  · simp only [seriesSupMeanOn, seriesSupMeanAlong, hF, ↓reduceDIte]

private theorem gaussSupMeanOn_along (e : I ↪ ℕ) (d : ℕ ≃ I)
    (F : Finset (I → ℝ)) (h2 : ∀ t ∈ F, Summable fun i ↦ t i ^ 2) :
    gaussSupMeanOn e F = gaussSupMeanAlong d F := by
  classical
  by_cases hF : F.Nonempty
  · simp only [gaussSupMeanOn, gaussSupMeanAlong, hF, ↓reduceDIte]
    apply integral_congr_ae
    have heq : ∀ t : F, gaussSeriesOn e t =ᵐ[gaussFamilyMeasure I] gaussSeriesAlong d t :=
      fun t ↦ ae_gaussSeriesOn_eq_along e d (h2 t t.2)
    filter_upwards [ae_all_iff.mpr heq] with ω hω
    apply Finset.sup'_congr _ rfl
    intro t ht
    exact hω ⟨t, ht⟩
  · simp only [gaussSupMeanOn, gaussSupMeanAlong, hF, ↓reduceDIte]

private theorem native_product_finite {B : Type*} [MeasurableSpace B] (ν : Measure B)
    [IsProbabilityMeasure ν] {n : ℕ} (d : Fin n ≃ I) :
    MeasurePreserving (fun ω : I → B ↦ ω ∘ d) (Measure.infinitePi fun _ : I ↦ ν)
      (Measure.pi fun _ : Fin n ↦ ν) := by
  refine ⟨measurable_pi_iff.2 (fun i ↦ measurable_pi_apply (d i)), ?_⟩
  simpa only [Measure.infinitePi_eq_pi, Function.comp_def] using
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : I ↦ ν) d.injective)

open Classical in
private theorem seriesSupMeanOn_finite [Fintype I] (e : I ↪ ℕ) {n : ℕ}
    (d : Fin n ≃ I) (F : Finset (I → ℝ)) :
    seriesSupMeanOn e F =
      finSupMean (rademacherMeasure n) bernoulliProc (F.image fun t ↦ t ∘ d) := by
  classical
  by_cases hF : F.Nonempty
  · simp only [seriesSupMeanOn, finSupMean, hF, hF.image, ↓reduceDIte]
    simp_rw [Finset.sup'_image]
    have hp : MeasurePreserving (fun ω : I → Bool ↦ ω ∘ d) (signFamilyMeasure I)
        (rademacherMeasure n) := by
      rw [rademacherMeasure_eq_pi]
      exact native_product_finite boolUniform d
    have hm := native_sup_measurable hF (fun t ω ↦ bernoulliProc (t ∘ d) ω)
      (fun t ↦ by unfold bernoulliProc; fun_prop)
    have hmap := integral_map (μ := signFamilyMeasure I)
      hp.measurable.aemeasurable hm.aestronglyMeasurable
    rw [hp.map_eq] at hmap
    refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans hmap.symm
    apply Finset.sup'_congr _ rfl
    intro t _
    rw [signSeriesOn_eq_sum]
    exact (d.sum_comp (fun i ↦ t i * boolSign (ω i))).symm
  · have hFi : ¬ (F.image fun t ↦ t ∘ d).Nonempty := by rwa [Finset.image_nonempty]
    simp only [seriesSupMeanOn, finSupMean, hF, hFi, ↓reduceDIte]

open Classical in
private theorem gaussSupMeanOn_finite [Fintype I] (e : I ↪ ℕ) {n : ℕ}
    (d : Fin n ≃ I) (F : Finset (I → ℝ)) :
    gaussSupMeanOn e F =
      finSupMean (stdGaussianPi n) gaussProc (F.image fun t ↦ t ∘ d) := by
  classical
  by_cases hF : F.Nonempty
  · simp only [gaussSupMeanOn, finSupMean, hF, hF.image, ↓reduceDIte]
    simp_rw [Finset.sup'_image]
    have hp : MeasurePreserving (fun ω : I → ℝ ↦ ω ∘ d) (gaussFamilyMeasure I)
        (stdGaussianPi n) := native_product_finite (gaussianReal 0 1) d
    have hm := native_sup_measurable hF (fun t ω ↦ gaussProc (t ∘ d) ω)
      (fun t ↦ by unfold gaussProc; fun_prop)
    have hmap := integral_map (μ := gaussFamilyMeasure I)
      hp.measurable.aemeasurable hm.aestronglyMeasurable
    rw [hp.map_eq] at hmap
    refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans hmap.symm
    apply Finset.sup'_congr _ rfl
    intro t _
    rw [gaussSeriesOn_eq_sum]
    exact (d.sum_comp (fun i ↦ t i * ω i)).symm
  · have hFi : ¬ (F.image fun t ↦ t ∘ d).Nonempty := by rwa [Finset.image_nonempty]
    simp only [gaussSupMeanOn, finSupMean, hF, hFi, ↓reduceDIte]

/-- Identification of `b(T)` with native-series finite maxima for any
finite or infinite countable coordinate set, following Bednorz–Latała (2014),
pp. 1167–1168. `T` is arbitrary within ℓ² and the functional may be infinite;
no countability of `T` or measurable uncountable random supremum is required. -/
theorem bernoulliBIndex_eq_iSup_seriesSupMeanOn (e : I ↪ ℕ) {T : Set (I → ℝ)}
    (hT : ∀ t ∈ T, Summable fun i ↦ t i ^ 2) :
    bernoulliBIndex T = ⨆ (F : Finset (I → ℝ)) (_ : (F : Set (I → ℝ)) ⊆ T),
      ENNReal.ofReal (seriesSupMeanOn e F) := by
  classical
  let : Countable I := e.injective.countable
  rcases finite_or_infinite I with hI | hI
  · let : Finite I := hI
    let : Fintype I := Fintype.ofFinite I
    let d : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    rw [← bernoulliBIndex_image_comp_equiv d T, bernoulliBIndex_eq_bernoulliB]
    unfold bernoulliB expSup
    rw [iSup_finset_image_native]
    simp_rw [seriesSupMeanOn_finite e d]
    apply iSup_congr
    intro F
    apply iSup_congr
    intro hF
    apply congrArg ENNReal.ofReal
    apply congrArg (finSupMean (rademacherMeasure (Fintype.card I)) bernoulliProc)
    ext t
    simp only [Finset.mem_image]
  · let : Infinite I := hI
    let d : ℕ ≃ I := Classical.choice (inferInstance : Nonempty (ℕ ≃ I))
    rw [bernoulliBIndex_eq_iSup_seriesSupMeanAlong d hT]
    apply iSup_congr
    intro F
    apply iSup_congr
    intro hF
    rw [seriesSupMeanOn_along e d F (fun t ht ↦ hT t (hF ht))]

/-- Identification of `g(T)` with native Gaussian finite maxima, following
Bednorz–Latała (2014), pp. 1167–1169, on finite, infinite or empty coordinate
sets. The arbitrary coefficient set and extended-valued width are retained. -/
theorem gaussianGIndex_eq_iSup_gaussSupMeanOn (e : I ↪ ℕ) {T : Set (I → ℝ)}
    (hT : ∀ t ∈ T, Summable fun i ↦ t i ^ 2) :
    gaussianGIndex T = ⨆ (F : Finset (I → ℝ)) (_ : (F : Set (I → ℝ)) ⊆ T),
      ENNReal.ofReal (gaussSupMeanOn e F) := by
  classical
  let : Countable I := e.injective.countable
  rcases finite_or_infinite I with hI | hI
  · let : Finite I := hI
    let : Fintype I := Fintype.ofFinite I
    let d : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    rw [← gaussianGIndex_image_comp_equiv d T, gaussianGIndex_eq_gaussianG]
    unfold gaussianG expSup
    rw [iSup_finset_image_native]
    simp_rw [gaussSupMeanOn_finite e d]
    apply iSup_congr
    intro F
    apply iSup_congr
    intro hF
    apply congrArg ENNReal.ofReal
    apply congrArg (finSupMean (stdGaussianPi (Fintype.card I)) gaussProc)
    ext t
    simp only [Finset.mem_image]
  · let : Infinite I := hI
    let d : ℕ ≃ I := Classical.choice (inferInstance : Nonempty (ℕ ≃ I))
    rw [gaussianGIndex_eq_iSup_gaussSupMeanAlong d hT]
    apply iSup_congr
    intro F
    apply iSup_congr
    intro hF
    rw [gaussSupMeanOn_along e d F (fun t ht ↦ hT t (hF ht))]

open Classical in
private theorem seriesSupMeanOn_pad (e : I ↪ ℕ) (F : Finset (I → ℝ)) :
    seriesSupMeanOn e F = seriesSupMean (F.image (seriesZeroPad e)) := by
  classical
  by_cases hF : F.Nonempty
  · simp only [seriesSupMeanOn, seriesSupMean, hF, hF.image, ↓reduceDIte]
    have hp := measurePreserving_restrict_sign e
    have hm := native_sup_measurable hF (signSeriesOn e) (measurable_signSeriesOn e)
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [] with ω
    rw [Finset.sup'_image]
    apply Finset.sup'_congr _ rfl
    intro t _
    exact signSeriesOn_restrict e t ω
  · have hFi : ¬ (F.image (seriesZeroPad e)).Nonempty := by rwa [Finset.image_nonempty]
    simp only [seriesSupMeanOn, seriesSupMean, hF, hFi, ↓reduceDIte]

open Classical in
private theorem gaussSupMeanOn_pad (e : I ↪ ℕ) (F : Finset (I → ℝ)) :
    gaussSupMeanOn e F = gaussSeriesSupMean (F.image (seriesZeroPad e)) := by
  classical
  by_cases hF : F.Nonempty
  · simp only [gaussSupMeanOn, gaussSeriesSupMean, hF, hF.image, ↓reduceDIte]
    have hp := measurePreserving_restrict_gauss e
    have hm := native_sup_measurable hF (gaussSeriesOn e) (measurable_gaussSeriesOn e)
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [] with ω
    rw [Finset.sup'_image]
    apply Finset.sup'_congr _ rfl
    intro t _
    exact gaussSeriesOn_restrict e t ω
  · have hFi : ¬ (F.image (seriesZeroPad e)).Nonempty := by rwa [Finset.image_nonempty]
    simp only [gaussSupMeanOn, gaussSeriesSupMean, hF, hFi, ↓reduceDIte]

/-- Zero extension along an arbitrary fixed injection preserves `b(T)` for
arbitrary subsets of ℓ², including infinite widths. The proof uses actual
product laws and finite-max series identification, following Bednorz–Latała
(2014), pp. 1167–1168; it is not a bijective relabeling assertion. -/
theorem bernoulliBIndex_image_seriesZeroPad (e : I ↪ ℕ) {T : Set (I → ℝ)}
    (hT : ∀ t ∈ T, Summable fun i ↦ t i ^ 2) :
    bernoulliBIndex (seriesZeroPad e '' T) = bernoulliBIndex T := by
  have hp : ∀ s ∈ seriesZeroPad e '' T, Summable fun n ↦ s n ^ 2 := by
    rintro _ ⟨t, ht, rfl⟩
    exact (summable_seriesZeroPad_sq e t).2 (hT t ht)
  rw [bernoulliBIndex_eq_iSup_seriesSupMean hp, iSup_finset_image_native]
  simp_rw [← seriesSupMeanOn_pad]
  exact (bernoulliBIndex_eq_iSup_seriesSupMeanOn e hT).symm

/-- Zero extension preserves the finite-subset Gaussian functional on
arbitrary subsets of ℓ². Bednorz–Latała (2014), pp. 1167–1169; no finite-width
or countable-coefficient-family assumption is added. -/
theorem gaussianGIndex_image_seriesZeroPad (e : I ↪ ℕ) {T : Set (I → ℝ)}
    (hT : ∀ t ∈ T, Summable fun i ↦ t i ^ 2) :
    gaussianGIndex (seriesZeroPad e '' T) = gaussianGIndex T := by
  have hp : ∀ s ∈ seriesZeroPad e '' T, Summable fun n ↦ s n ^ 2 := by
    rintro _ ⟨t, ht, rfl⟩
    exact (summable_seriesZeroPad_sq e t).2 (hT t ht)
  rw [gaussianGIndex_eq_iSup_gaussSeriesSupMean hp, iSup_finset_image_native]
  simp_rw [← gaussSupMeanOn_pad]
  exact (gaussianGIndex_eq_iSup_gaussSupMeanOn e hT).symm

end EmpiricalProcess.BednorzLatala
