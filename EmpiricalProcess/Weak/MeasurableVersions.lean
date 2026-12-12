/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.TrivialFilter

/-!
# Proposition 1.10.12 for trivial and arbitrary directed sets

van der Vaart and Wellner (2023), Proposition 1.10.12 (pp. 62–63): if `Xα ⇝ L` with `L`
separable, then there are Borel measurable maps `Yα : Ωα → D` with `d(Yα, Xα) →P* 0`.

The case of a nontrivial index filter is `exists_measurable_distTendstoOuterProb`
(`Weak.AlmostSureRepresentation`). This file supplies the case of a trivial filter, which the
book derives from Problem 1.10.6 and Problem 1.2.10, and combines the two cases for directed
sets.

## Main declarations

* `exists_measurable_ae_eq_of_nullMeasurable`: a map that is Borel measurable for the completion
  and takes values in a separable set almost surely agrees almost surely with a Borel
  measurable map (the step of Problem 1.2.10 used in the proof).
* `TrivialFilter.exists_measurable_distTendstoOuterProb`: **Proposition 1.10.12** along a trivial
  filter; here even `Pα*(Yα ≠ Xα) = 0` eventually.
* `exists_measurable_distTendstoOuterProb_atTop`: **Proposition 1.10.12** for every nonempty
  directed set (the book's statement), from the dichotomy of Problem 1.10.5
  (`trivialFilter_or_exists_pos_tendsto_zero`).

## Deviations

* The probability spaces need not be complete: by Problem 1.10.6 (i)
  (`TrivialFilter.eventually_nullMeasurable_map`) the maps are eventually measurable for the
  completions, and the measurable versions are taken with values in the closure of the
  separable set carrying `L`, whose Borel σ-field is countably generated.
* Separability of `L` is `L(Sᶜ) = 0` for a separable `S`, as in
  `exists_measurable_distTendstoOuterProb`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]

/-- A map that is measurable for the completion (`NullMeasurable`) and takes values almost surely
in a separable set agrees almost surely with a Borel measurable map (compare Problem 1.2.10,
p. 14). -/
theorem exists_measurable_ae_eq_of_nullMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Z : Ω → D} (hZ : NullMeasurable Z ν) {S : Set D}
    (hS : TopologicalSpace.IsSeparable S) (hZS : ν (Z ⁻¹' (closure S)ᶜ) = 0) :
    ∃ Y : Ω → D, Measurable Y ∧ Y =ᵐ[ν] Z := by
  have hsep : TopologicalSpace.SeparableSpace (closure S) := hS.closure.separableSpace
  have hae : ∀ᵐ ω ∂ν, Z ω ∈ closure S := measure_mono_null (fun ω hω => hω) hZS
  have hZm : AEMeasurable Z ν := hZ.aemeasurable_of_aerange hae
  exact ⟨hZm.mk Z, hZm.measurable_mk, hZm.ae_eq_mk.symm⟩

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {X : ∀ i, Ω i → D} {L : Measure D}

/-- **Proposition 1.10.12 along a trivial filter** (p. 63, the last paragraph of the proof): if
`l` is trivial (every real net converging to zero along `l` is eventually zero), `Xα ⇝ L` and
`L` is a separable Borel probability measure, then there are Borel measurable maps `Yα` with
`Pα*(Yα ≠ Xα) = 0` eventually, in particular `d(Yα, Xα) →P* 0`. Trivial filters exist: the
principal filter `pure α` at an index is trivial (`trivialFilter_pure`), and along `pure α` the
hypothesis `Xα ⇝ L` holds for any Borel measurable `Xα` with law `L`. -/
theorem TrivialFilter.exists_measurable_distTendstoOuterProb [IsProbabilityMeasure L]
    (hl : TrivialFilter l) (h : WeakConv μ X l L)
    (hsep : ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ L Sᶜ = 0) :
    ∃ Y : ∀ i, Ω i → D, (∀ i, Measurable (Y i)) ∧
      (∀ᶠ i in l, μ i {ω | Y i ω ≠ X i ω} = 0) ∧ DistTendstoOuterProb μ Y X l := by
  classical
  obtain ⟨S, hS, hLS⟩ := hsep
  have hgood : ∀ i, (NullMeasurable (X i) (μ i) ∧
      ∀ B, MeasurableSet B → μ i (X i ⁻¹' B) = L B) →
      ∃ Y : Ω i → D, Measurable Y ∧ Y =ᵐ[μ i] X i := by
    rintro i ⟨hm, hlaw⟩
    refine exists_measurable_ae_eq_of_nullMeasurable hm hS ?_
    rw [hlaw _ isClosed_closure.measurableSet.compl]
    exact measure_mono_null (compl_subset_compl.2 subset_closure) hLS
  have hval : ∀ i, Nonempty D := fun i => by
    have := nonempty_of_isProbabilityMeasure (μ i)
    exact ⟨X i (Classical.arbitrary _)⟩
  have hY : ∀ i, ∃ Y : Ω i → D, Measurable Y ∧
      ((NullMeasurable (X i) (μ i) ∧ ∀ B, MeasurableSet B → μ i (X i ⁻¹' B) = L B) →
        Y =ᵐ[μ i] X i) := by
    intro i
    by_cases hi : NullMeasurable (X i) (μ i) ∧ ∀ B, MeasurableSet B → μ i (X i ⁻¹' B) = L B
    · obtain ⟨Y, hYm, hYX⟩ := hgood i hi
      exact ⟨Y, hYm, fun _ => hYX⟩
    · have := hval i
      exact ⟨fun _ => Classical.arbitrary D, measurable_const, fun h' => (hi h').elim⟩
  choose Y hYm hYX using hY
  have hev : ∀ᶠ i in l, μ i {ω | Y i ω ≠ X i ω} = 0 := by
    filter_upwards [hl.eventually_nullMeasurable_map h ⟨S, hS, hLS⟩] with i hi
    exact ae_iff.1 (hYX i hi)
  refine ⟨Y, hYm, hev, fun ε hε => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hev] with i hi
  refine (measure_mono_null (fun ω hω => ?_) hi).symm
  intro heq
  simp only [mem_ofPred_eq, heq, dist_self] at hω
  exact absurd hε (not_lt.2 hω.le)

/-- **Proposition 1.10.12** (p. 62) for every nonempty directed set: if `Xα ⇝ L` with `L` a
separable Borel probability measure, there are Borel measurable maps `Yα : Ωα → D` with
`d(Yα, Xα) →P* 0`. The directed set is either trivial
(`TrivialFilter.exists_measurable_distTendstoOuterProb`) or carries a net of positive numbers
converging to zero (`exists_measurable_distTendstoOuterProb`), by Problem 1.10.5
(`trivialFilter_or_exists_pos_tendsto_zero`). -/
theorem exists_measurable_distTendstoOuterProb_atTop [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    [IsProbabilityMeasure L] (h : WeakConv μ X atTop L)
    (hsep : ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ L Sᶜ = 0) :
    ∃ Y : ∀ i, Ω i → D, (∀ i, Measurable (Y i)) ∧ DistTendstoOuterProb μ Y X atTop := by
  rcases trivialFilter_or_exists_pos_tendsto_zero (ι := ι) with ht | hnt
  · obtain ⟨Y, hYm, -, hY⟩ := ht.exists_measurable_distTendstoOuterProb h hsep
    exact ⟨Y, hYm, hY⟩
  · exact exists_measurable_distTendstoOuterProb h hsep hnt

end EmpiricalProcess
