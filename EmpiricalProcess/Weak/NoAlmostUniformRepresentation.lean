/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ConvergenceModesNets
import EmpiricalProcess.Weak.TrivialFilter

/-!
# Problem 1.10.7: no almost uniform representation along trivial directed sets

van der Vaart and Wellner (2023), Problem 1.10.7 (p. 64): every trivial directed set (every net
`δα → 0` along it is eventually zero; Problem 1.10.5) indexes a weakly convergent net
`Xα ⇝ X∞` of real-valued maps without an almost uniform representation, that is, without maps
`X̃α`, `X̃∞` on one probability space with `X̃α →au X̃∞` and `E* f(X̃α) = E* f(Xα)`,
`E* f(X̃∞) = E* f(X∞)` for every bounded `f`. Thus Theorem 1.10.4 (ii) and Addendum 1.10.5
(perfect representations) fail for trivial directed sets.

## Main declarations

* `subtypeTrace μ B`: the trace of a measure `μ` on an arbitrary (possibly non-measurable) set
  `B`, a measure on the subtype `B` with `subtypeTrace μ B (val⁻¹ t) = μ*(t ∩ B)` for
  measurable `t` (`subtypeTrace_preimage`).
* `outerExp_congr_of_eq_off_null`: outer expectations of bounded maps that agree off a null set
  are equal.
* `exists_weakConv_and_not_exists_almostUniform_representation`: **Problem 1.10.7**.

## Deviations

* The book's construction takes two different extensions `L₁ ≠ L₂` of a Borel law to a larger
  σ-field `D` and the identity maps on `(ℝ, D, L₁)`, `(ℝ, D, L₂)`. Here, with `B ⊆ [0, 1]`
  non-measurable (`λ*(B) = 1`, `λ*([0, 1] − B) > 0`), the net is the inclusion of `B` with the
  trace measure (law: Lebesgue measure on `[0, 1]`) and the limit is the identity of `ℝ` under
  Lebesgue measure on `[0, 1]`: the two laws agree on Borel sets, but
  `P*(Xα ∉ B) = 0 < λ*([0, 1] − B) = P*(X∞ ∉ B)`.
* The limit `X∞` enters only through its law, the limit measure of `WeakConv`; the
  representation condition for `X∞` is `E* f(X̃∞) = ∫ f dL` with the outer expectation under
  `L`, Lebesgue measure on `[0, 1]`.
* The representing maps `X̃α`, `X̃∞` are arbitrary maps (the book's would be measurable), and of
  the condition `E* f(X̃α) = E* f(Xα)` for all bounded `f` only `f = 1_{ℝ − B}` is used.
* The directed set is replaced by an arbitrary filter `l ≠ ⊥` that is trivial
  (`TrivialFilter`); for a directed set this is `atTop`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

section Trace

variable {α : Type*} [MeasurableSpace α]

/-- The trace of a measure `μ` on an arbitrary set `B`: the measure on the subtype `B` (with the
trace σ-field) given by `S ↦ μ*(val '' S)`. Every measurable subset of `B` is Carathéodory for
this outer measure, so no measurability of `B` is needed. -/
noncomputable def subtypeTrace (μ : Measure α) (B : Set α) : Measure B :=
  (OuterMeasure.comap Subtype.val μ.toOuterMeasure).toMeasure (by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    intro T
    simp only [OuterMeasure.comap_apply, Measure.coe_toOuterMeasure]
    rw [image_inter_preimage, image_sdiff_preimage]
    exact (measure_inter_add_sdiff _ ht).symm)

/-- `subtypeTrace μ B (val⁻¹ t) = μ*(t ∩ B)` for measurable `t`. -/
theorem subtypeTrace_preimage (μ : Measure α) (B : Set α) {t : Set α} (ht : MeasurableSet t) :
    subtypeTrace μ B (Subtype.val ⁻¹' t) = μ (t ∩ B) := by
  rw [subtypeTrace, toMeasure_apply _ _ (measurable_subtype_coe ht),
    OuterMeasure.comap_apply, Measure.coe_toOuterMeasure, Subtype.image_preimage_coe,
    inter_comm]

/-- The law of the inclusion `B → α` under the trace measure: `μ*(t ∩ B)` for measurable `t`. -/
theorem map_subtypeTrace_apply (μ : Measure α) (B : Set α) {t : Set α} (ht : MeasurableSet t) :
    (subtypeTrace μ B).map Subtype.val t = μ (t ∩ B) := by
  rw [Measure.map_apply measurable_subtype_coe ht, subtypeTrace_preimage μ B ht]

end Trace

section OuterExp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Outer expectations of bounded maps that agree off a null set are equal. -/
theorem outerExp_congr_of_eq_off_null {S T : Ω → ℝ} (hS : IsBoundedMap S) (hT : IsBoundedMap T)
    {N : Set Ω} (hN : μ N = 0) (h : ∀ ω, ω ∉ N → S ω = T ω) : outerExp μ S = outerExp μ T := by
  have key : ∀ {S T : Ω → ℝ}, IsBoundedMap S → IsBoundedMap T → (∀ ω, ω ∉ N → S ω = T ω) →
      outerExp μ S ≤ outerExp μ T := by
    classical
    intro S T hS hT h
    obtain ⟨M, hM⟩ := hS.le
    refine le_outerExp hT fun U hU hUi hTU => ?_
    set N' := toMeasurable μ N
    have hN' : μ N' = 0 := by rw [measure_toMeasurable, hN]
    have hae : N'.piecewise (fun _ => M) U =ᵐ[μ] U := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN'] with ω hω
      exact piecewise_eq_of_notMem _ _ _ hω
    refine (outerExp_le_integral hS (Measurable.piecewise (measurableSet_toMeasurable _ _)
      measurable_const hU) (hUi.congr hae.symm) fun ω => ?_).trans_eq (integral_congr_ae hae)
    by_cases hω : ω ∈ N'
    · rw [piecewise_eq_of_mem _ _ _ hω]; exact hM ω
    · rw [piecewise_eq_of_notMem _ _ _ hω, h ω fun h' => hω (subset_toMeasurable _ _ h')]
      exact hTU ω
  exact le_antisymm (key hS hT h) (key hT hS fun ω hω => (h ω hω).symm)

end OuterExp

/-- **Problem 1.10.7** (p. 64): along every trivial filter `l ≠ ⊥` (for instance a trivial
directed set) there is a weakly convergent net of real-valued maps without an almost uniform
representation. With `B ⊆ [0, 1]` non-measurable (`λ*(B) = 1`, `λ*([0, 1] − B) > 0`), the maps
`Xα` are the inclusion of `B` under the trace `ν` of Lebesgue measure, `Xα ⇝ L` with `L` Lebesgue
measure on `[0, 1]`, and there are no maps `X̃α`, `X̃∞` on a probability space with
`X̃α →au X̃∞`, `E* f(X̃α) = E* f(Xα)` for all `α` and `E* f(X̃∞) = E*_L f` for all bounded `f`.
Indeed, by Problem 1.10.6 (ii) `X̃α = X̃∞` off a null set for some `α`, whereas
`E* 1_{ℝ − B}(Xα) = 0 < λ*([0, 1] − B) = E*_L 1_{ℝ − B}`. -/
theorem exists_weakConv_and_not_exists_almostUniform_representation.{u} {ι : Type*}
    {l : Filter ι} [l.NeBot] (hl : TrivialFilter l) :
    ∃ (B : Set ℝ) (ν : Measure B), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ι => ν) (fun _ => (Subtype.val : B → ℝ)) l
        (volume.restrict (Icc (0 : ℝ) 1)) ∧
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
        (Y : ι → Ω' → ℝ) (Y₀ : Ω' → ℝ),
        (∀ i (f : ℝ → ℝ), IsBoundedMap f →
          outerExp ν (fun ω => f ω.1) = outerExp P (fun ω => f (Y i ω))) →
        (∀ f : ℝ → ℝ, IsBoundedMap f →
          outerExp (volume.restrict (Icc (0 : ℝ) 1)) f = outerExp P (fun ω => f (Y₀ ω))) →
        ¬ TendstoAlmostUniformly P Y l Y₀ := by
  obtain ⟨B, hBI, hB1, hBpos⟩ := exists_subset_unitInterval_volume_eq_one_and_volume_diff_pos
  set L := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure L := isProbabilityMeasure_lebesgue_restrict_Icc_zero_one
  set ν := subtypeTrace volume B
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [← preimage_univ, subtypeTrace_preimage _ _ MeasurableSet.univ, univ_inter, hB1]⟩
  have hmap : ν.map Subtype.val = L := by
    ext t ht
    rw [map_subtypeTrace_apply _ _ ht, Measure.restrict_apply ht,
      volume_inter_eq_of_volume_eq_one hBI hB1 ht]
  refine ⟨B, ν, hν, fun f => ?_, ?_⟩
  · have heq : outerExp ν (fun ω : B => f ω.1) = ∫ x, f x ∂L := by
      rw [outerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp
        measurable_subtype_coe), ← hmap, integral_map measurable_subtype_coe.aemeasurable
        f.continuous.aestronglyMeasurable]
    exact tendsto_const_nhds.congr fun _ => heq.symm
  · intro Ω' _ P _ Y Y₀ h1 h2 hau
    obtain ⟨i, hi⟩ := (hl.eventually_measure_dist_pos_eq_zero hau).exists
    set f : ℝ → ℝ := Bᶜ.indicator fun _ => 1
    have hf : IsBoundedMap f := ⟨1, fun x => by by_cases h : x ∈ B <;> simp [f, h]⟩
    have hzero : outerExp ν (fun ω : B => f ω.1) = 0 := by
      have : (fun ω : B => f ω.1) = fun _ => (0 : ℝ) := by
        funext ω
        exact indicator_of_notMem (fun h : (ω : ℝ) ∈ Bᶜ => h ω.2) _
      rw [this, outerExp_const]
    have hpos : 0 < outerExp L f := by
      rw [outerExp_indicator, Measure.restrict_apply' measurableSet_Icc]
      refine ENNReal.toReal_pos ?_ ((measure_mono inter_subset_right).trans_lt
        measure_Icc_lt_top).ne
      exact (lt_of_lt_of_le hBpos (measure_mono (show Icc (0 : ℝ) 1 \ B ⊆ Bᶜ ∩ Icc 0 1 from
        fun x hx => ⟨hx.2, hx.1⟩))).ne'
    have hcongr : outerExp P (fun ω => f (Y i ω)) = outerExp P (fun ω => f (Y₀ ω)) := by
      refine outerExp_congr_of_eq_off_null ⟨1, fun ω => ?_⟩ ⟨1, fun ω => ?_⟩ hi fun ω hω => ?_
      · by_cases h : Y i ω ∈ B <;> simp [f, h]
      · by_cases h : Y₀ ω ∈ B <;> simp [f, h]
      · simp only [mem_ofPred_eq, not_lt] at hω
        rw [dist_le_zero.1 hω]
    have := (h1 i f hf).trans (hcongr.trans (h2 f hf).symm)
    rw [hzero] at this
    linarith

/-- The hypotheses of `exists_weakConv_and_not_exists_almostUniform_representation` can hold:
the one-point filter `pure ()` is trivial. -/
example : ∃ (B : Set ℝ) (ν : Measure B), IsProbabilityMeasure ν ∧
    WeakConv (fun _ : Unit => ν) (fun _ => (Subtype.val : B → ℝ)) (pure ())
      (volume.restrict (Icc (0 : ℝ) 1)) ∧
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
      (Y : Unit → Ω' → ℝ) (Y₀ : Ω' → ℝ),
      (∀ i (f : ℝ → ℝ), IsBoundedMap f →
        outerExp ν (fun ω => f ω.1) = outerExp P (fun ω => f (Y i ω))) →
      (∀ f : ℝ → ℝ, IsBoundedMap f →
        outerExp (volume.restrict (Icc (0 : ℝ) 1)) f = outerExp P (fun ω => f (Y₀ ω))) →
      ¬ TendstoAlmostUniformly P Y (pure ()) Y₀ :=
  exists_weakConv_and_not_exists_almostUniform_representation (trivialFilter_pure ())

end EmpiricalProcess
