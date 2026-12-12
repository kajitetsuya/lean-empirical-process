/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Measure.Comap

/-!
# Tight functionals on bounded continuous functions are integrals

A positive, normalized, linear functional `L` on the bounded continuous functions on a metric
space `D` which is tight (for every `ε > 0` there is a compact `K` with `L f ≥ 1 - ε` whenever
`0 ≤ f` and `f ≥ 1` on `K`) is integration against a tight Borel probability measure.

This replaces the Daniell–Stone step in the proof of Prohorov's theorem in van der Vaart and
Wellner (2023), Theorem 1.3.9 (p. 20; proof, p. 21).

## Proof

The functional `Λ g := L (g ∘ ι)` on `C(βD, ℝ)`, with `ι : D → βD` the Stone–Čech embedding, is
positive and linear, so the Riesz–Markov–Kakutani theorem gives a Borel measure `ν̂` on the
compact Hausdorff space `βD` with `∫ g dν̂ = Λ g`. Outer regularity and Urysohn's lemma give
`ν̂ (ι '' K) ≥ 1 - ε` for the compacts of the tightness hypothesis, so `ν̂` is concentrated on the
σ-compact set `⋃ₙ ι '' Kₙ`. On each compact `Kₙ` the map `ι` is a closed embedding, so images
of Borel sets of `D` are `ν̂`-null-measurable, and `ν := Measure.comap ι ν̂` satisfies
`Measure.map ι ν = ν̂`. Every `f : D →ᵇ ℝ` extends continuously to `βD`, which gives
`∫ f dν = L f`.

## Main declarations

* `exists_probabilityMeasure_of_tight_functional`
-/

open MeasureTheory Set Function Filter Topology
open scoped BoundedContinuousFunction CompactlySupported

namespace EmpiricalProcess

/-- **Representation of tight functionals.** A positive, normalized, linear functional on
`D →ᵇ ℝ` over a metric space, which is tight in the sense that for every `ε > 0` some compact
`K` has `1 - ε ≤ L f` for all `f ≥ 0` with `f ≥ 1` on `K`, is integration against a tight Borel
probability measure. This replaces the Daniell–Stone step in the proof of van der Vaart and
Wellner (2023), Theorem 1.3.9 (Prohorov; p. 20, proof p. 21). -/
theorem exists_probabilityMeasure_of_tight_functional {D : Type*} [MetricSpace D]
    [MeasurableSpace D] [BorelSpace D] (L : (D →ᵇ ℝ) → ℝ)
    (hadd : ∀ f g, L (f + g) = L f + L g) (hsmul : ∀ (c : ℝ) f, L (c • f) = c * L f)
    (hpos : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ L f) (hone : L 1 = 1)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧
      ∀ f : D →ᵇ ℝ, (∀ x, 0 ≤ f x) → (∀ x ∈ K, 1 ≤ f x) → 1 - ε ≤ L f) :
    ∃ ν : Measure D, IsProbabilityMeasure ν ∧ (∀ f : D →ᵇ ℝ, ∫ x, f x ∂ν = L f) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K := by
  let _ : MeasurableSpace (StoneCech D) := borel _
  have : BorelSpace (StoneCech D) := ⟨rfl⟩
  set ι : D → StoneCech D := stoneCechUnit
  have hιc : Continuous ι := continuous_stoneCechUnit
  have hιi : Injective ι := isEmbedding_stoneCechUnit.injective
  have hιm : Measurable ι := hιc.measurable
  let ιc : C(D, StoneCech D) := ⟨ι, hιc⟩
  -- pull back a continuous function on `βD`
  let T : C(StoneCech D, ℝ) → D →ᵇ ℝ := fun g =>
    (BoundedContinuousFunction.mkOfCompact g).compContinuous ιc
  have hT : ∀ g x, T g x = g (ι x) := fun _ _ => rfl
  let e := CompactlySupportedContinuousMap.continuousMapEquiv (α := StoneCech D) (β := ℝ)
  let Λl : C_c(StoneCech D, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => L (T (e.symm g))
      map_add' := fun g h => by
        rw [← hadd]; congr 1
      map_smul' := fun c g => by
        rw [RingHom.id_apply, smul_eq_mul, ← hsmul]; congr 1 }
  let Λ : C_c(StoneCech D, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ Λl fun g hg => hpos _ fun x => hg (ι x)
  have hΛ : ∀ g, Λ (e g) = L (T g) := fun _ => rfl
  set μ := RealRMK.rieszMeasure Λ with hμdef
  have : μ.OuterRegular := by rw [hμdef, RealRMK.rieszMeasure]; infer_instance
  have hint : ∀ g : C(StoneCech D, ℝ), ∫ y, g y ∂μ = L (T g) := fun g => by
    rw [← hΛ, ← RealRMK.integral_rieszMeasure]; rfl
  -- `μ` is a probability measure
  have huniv : μ univ = 1 := by
    have h1 : T 1 = 1 := by ext x; rfl
    apply le_antisymm
    · have := RealRMK.rieszMeasure_le_of_eq_one Λ (f := e 1) (fun _ => zero_le_one)
        isCompact_univ (fun _ _ => rfl)
      rwa [hΛ, h1, hone, ENNReal.ofReal_one] at this
    · have := RealRMK.le_rieszMeasure_tsupport_subset Λ (f := e 1)
        (fun _ => ⟨zero_le_one, le_rfl⟩) (subset_univ _)
      rwa [hΛ, h1, hone, ENNReal.ofReal_one] at this
  have : IsProbabilityMeasure μ := ⟨huniv⟩
  -- tight compacts have large `μ`-measure in `βD`
  have key : ∀ (δ : ℝ) (K : Set D), IsCompact K →
      (∀ f : D →ᵇ ℝ, (∀ x, 0 ≤ f x) → (∀ x ∈ K, 1 ≤ f x) → 1 - δ ≤ L f) →
      ENNReal.ofReal (1 - δ) ≤ μ (ι '' K) := by
    intro δ K hK hKt
    by_contra hlt
    push Not at hlt
    have hC : IsCompact (ι '' K) := hK.image hιc
    obtain ⟨U, hCU, hU, hUlt⟩ := (ι '' K).exists_isOpen_lt_of_lt _ hlt
    obtain ⟨g, hgU, hg1, hg01⟩ :=
      exists_tsupport_one_of_isOpen_isClosed hU isClosed_closure.isCompact hC.isClosed hCU
    have h1 := RealRMK.le_rieszMeasure_tsupport_subset Λ (f := e g) (fun x => hg01 x) hgU
    have h2 : 1 - δ ≤ L (T g) := hKt _ (fun x => (hg01 _).1)
      (fun x hx => (hg1 (mem_image_of_mem ι hx)).ge)
    rw [hΛ] at h1
    exact absurd ((ENNReal.ofReal_le_ofReal h2).trans h1) (not_le.mpr hUlt)
  -- `μ` is concentrated on `⋃ₙ ι '' Kₙ`
  choose K hKc hKt using fun n : ℕ => htight (1 / (n + 1)) Nat.one_div_pos_of_nat
  set N : Set (StoneCech D) := (⋃ n, ι '' K n)ᶜ with hNdef
  have hKm : ∀ n, MeasurableSet (ι '' K n) := fun n =>
    ((hKc n).image hιc).isClosed.measurableSet
  have hN : μ N = 0 := by
    have hle : ∀ n : ℕ, μ N ≤ ENNReal.ofReal (1 / (n + 1)) := by
      intro n
      have h1 : (1 : ℝ) / (n + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      calc μ N ≤ μ (ι '' K n)ᶜ :=
            measure_mono (compl_subset_compl.mpr (subset_iUnion (fun n => ι '' K n) n))
        _ = 1 - μ (ι '' K n) := prob_compl_eq_one_sub (hKm n)
        _ ≤ 1 - ENNReal.ofReal (1 - 1 / (n + 1)) := tsub_le_tsub_left (key _ _ (hKc n) (hKt n)) _
        _ = ENNReal.ofReal (1 / (n + 1)) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr h1)]
          congr 1; ring
    have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_antisymm (ge_of_tendsto' ht hle) bot_le
  -- images of Borel sets are null-measurable
  have himg : ∀ s, MeasurableSet s → NullMeasurableSet (ι '' s) μ := by
    intro s hs
    have hM : ∀ n, MeasurableSet (ι '' (K n ∩ s)) := by
      intro n
      have := isCompact_iff_compactSpace.mp (hKc n)
      have hemb : MeasurableEmbedding (ι ∘ ((↑) : K n → D)) :=
        (Continuous.isClosedEmbedding (hιc.comp continuous_subtype_val)
          (hιi.comp Subtype.val_injective)).measurableEmbedding
      have := hemb.measurableSet_image' (measurable_subtype_coe hs)
      rwa [image_comp, Subtype.image_preimage_coe] at this
    have heq : ι '' s = (⋃ n, ι '' (K n ∩ s)) ∪ (ι '' s ∩ N) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hy : ι x ∈ N
        · exact Or.inr ⟨⟨x, hx, rfl⟩, hy⟩
        · left
          simp only [hNdef, mem_compl_iff, not_not, mem_iUnion] at hy
          obtain ⟨n, z, hz, hzx⟩ := hy
          exact mem_iUnion.mpr ⟨n, x, ⟨hιi hzx ▸ hz, hx⟩, rfl⟩
      · rintro (h | h)
        · obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.mp h
          exact ⟨x, hx.2, rfl⟩
        · exact h.1
    rw [heq]
    exact (MeasurableSet.iUnion hM).nullMeasurableSet.union
      (NullMeasurableSet.of_null (measure_mono_null inter_subset_right hN))
  have hmap : Measure.map ι (Measure.comap ι μ) = μ := by
    ext B hB
    rw [Measure.map_apply hιm hB, Measure.comap_apply₀ _ _ hιi himg
      (hιm hB).nullMeasurableSet, image_preimage_eq_inter_range]
    refine measure_inter_conull (measure_mono_null (fun y hy => ?_) hN)
    simp only [hNdef, mem_compl_iff, mem_iUnion, not_exists]
    rintro n ⟨x, -, rfl⟩
    exact hy ⟨x, rfl⟩
  refine ⟨Measure.comap ι μ, ⟨?_⟩, fun f => ?_, fun ε hε => ?_⟩
  · rw [show (univ : Set D) = ι ⁻¹' univ from rfl, ← Measure.map_apply hιm MeasurableSet.univ,
      hmap, huniv]
  · let g : D → Icc (-‖f‖) ‖f‖ := fun x =>
      ⟨f x, abs_le.mp (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)⟩
    have hg : Continuous g := f.continuous.subtype_mk _
    let F : C(StoneCech D, ℝ) :=
      ⟨fun y => (stoneCechExtend hg y).1,
        continuous_subtype_val.comp (continuous_stoneCechExtend hg)⟩
    have hF : ∀ x, F (ι x) = f x := fun x => by
      simp only [F, ι, ContinuousMap.coe_mk, stoneCechExtend_stoneCechUnit, g]
    have hTF : T F = f := by ext x; exact hF x
    calc ∫ x, f x ∂(Measure.comap ι μ) = ∫ x, F (ι x) ∂(Measure.comap ι μ) := by simp_rw [hF]
      _ = ∫ y, F y ∂(Measure.map ι (Measure.comap ι μ)) :=
        (integral_map hιm.aemeasurable F.continuous.aestronglyMeasurable).symm
      _ = L f := by rw [hmap, hint, hTF]
  · obtain ⟨K, hK, hKt'⟩ := htight ε hε
    refine ⟨K, hK, ?_⟩
    rw [Measure.comap_apply₀ _ _ hιi himg hK.isClosed.measurableSet.nullMeasurableSet]
    exact key ε K hK hKt'

end EmpiricalProcess
