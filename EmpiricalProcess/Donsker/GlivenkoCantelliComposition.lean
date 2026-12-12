/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliNecessity
import EmpiricalProcess.Donsker.GlivenkoCantelliPermanence

/-!
# Permanence of the Glivenko–Cantelli property (Theorem 2.10.5)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10.2,
Theorem 2.10.5 (p. 282): if `𝓕₁, …, 𝓕ₖ` are `P`-Glivenko–Cantelli classes with integrable
envelopes and `φ : ℝᵏ → ℝ` is continuous, then `φ ∘ (𝓕₁, …, 𝓕ₖ)` is `P`-Glivenko–Cantelli
provided it has an integrable envelope.

The book's proof (pp. 282–283) applies the necessity part of Theorem 2.4.3 to each `𝓕ⱼ`, bounds
the entropy of the truncated composed class through Lemma 2.10.6, and applies the sufficiency
part of Theorem 2.4.3. Here the necessity part is
`IsGlivenkoCantelli.hasRandomL1Entropy_truncClass` and the remaining steps are
`isGlivenkoCantelli_compClass_of_hasRandomL1Entropy`.

## Main results

* `isGlivenkoCantelli_compClass`: **Theorem 2.10.5**, for pointwise measurable classes.
* A non-vacuity example with finite classes.

## Deviations from the book

* **Measurability.** The book first treats "appropriately measurable" classes and extends the
  theorem to general Glivenko–Cantelli classes through separable modifications
  (Theorem 2.3.16). Here each `𝓕ⱼ` is pointwise measurable: a countable class `𝓖ⱼ ⊆ 𝓕ⱼ` of
  measurable functions approximates every member pointwise. The theorem for general
  Glivenko–Cantelli classes is `isGlivenkoCantelli_compClass_of_hasConsistentLifting` and
  `isGlivenkoCantelli_compClass_general` in
  `EmpiricalProcess.Donsker.GlivenkoCantelliCompositionGeneral`, under the existence of a
  consistent lifting (Proposition 2.3.17, the hypothesis `ConsistentLiftingExistence`); it uses
  Problem 2.4.11 (`IsGlivenkoCantelli.exists_finset_l1Net`) and Theorem 2.3.18
  (`IsConsistentLifting.exists_countable_forall_tendsto`). The book's proof (p. 283) cites
  Theorem 2.3.16 for the existence of the separable modifications; the existence result is
  Theorem 2.3.18.
* **Envelopes.** The envelopes `Fⱼ` of the `𝓕ⱼ` and `H` of `φ ∘ 𝓕` are measurable (the book:
  integrable, which for outer integrals allows non-measurable envelopes).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]

/-- **Theorem 2.10.5** (permanence of the Glivenko–Cantelli property, p. 282). Let `ι` be
finite, `φ : ℝ^ι → ℝ` continuous, and for each `j` let `𝓕ⱼ` be `P`-Glivenko–Cantelli with a
measurable envelope `Fⱼ`, `P Fⱼ < ∞`, and contain a countable class `𝓖ⱼ` of measurable functions
approximating every member of `𝓕ⱼ` pointwise. If `φ ∘ (𝓕ⱼ)ⱼ` has a measurable envelope `H` with
`P H < ∞`, it is `P`-Glivenko–Cantelli. The measurability assumptions are the deviations from
the book; see the module docstring. -/
theorem isGlivenkoCantelli_compClass (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 𝓖 : ι → Set (𝒳 → ℝ)} (h𝓖 : ∀ j, 𝓖 j ⊆ 𝓕 j) (h𝓖c : ∀ j, (𝓖 j).Countable)
    (h𝓖m : ∀ j, ∀ g ∈ 𝓖 j, Measurable g)
    (happrox : ∀ j, ∀ f ∈ 𝓕 j, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖 j) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : ι → 𝒳 → ℝ} (hFm : ∀ j, Measurable (F j)) (hFi : ∀ j, Integrable (F j) P)
    (hF : ∀ j, ∀ f ∈ 𝓕 j, ∀ z, |f z| ≤ F j z) (hGC : ∀ j, IsGlivenkoCantelli P (𝓕 j))
    {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ) {H : 𝒳 → ℝ} (hHm : Measurable H)
    (hHi : Integrable H P) (hH : ∀ h ∈ compClass φ 𝓕, ∀ z, |h z| ≤ H z) :
    IsGlivenkoCantelli P (compClass φ 𝓕) :=
  isGlivenkoCantelli_compClass_of_hasRandomL1Entropy P h𝓖 h𝓖c h𝓖m happrox hFm hF
    (fun j M _ => (hGC j).hasRandomL1Entropy_truncClass P (h𝓖 j) (h𝓖c j) (h𝓖m j) (happrox j)
      (hFm j) (hFi j) (hF j) M) hφ hHm hHi hH

/-- **Non-vacuity of Theorem 2.10.5**: finite classes `𝓕ⱼ` of measurable functions with
measurable integrable envelopes are `P`-Glivenko–Cantelli (`isGlivenkoCantelli_of_finite`) and
satisfy the hypotheses of `isGlivenkoCantelli_compClass` with `𝓖ⱼ = 𝓕ⱼ`. -/
example (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : ι → Set (𝒳 → ℝ)} (h𝓕 : ∀ j, (𝓕 j).Finite) (h𝓕m : ∀ j, ∀ f ∈ 𝓕 j, Measurable f)
    {F : ι → 𝒳 → ℝ} (hFm : ∀ j, Measurable (F j)) (hFi : ∀ j, Integrable (F j) P)
    (hF : ∀ j, ∀ f ∈ 𝓕 j, ∀ z, |f z| ≤ F j z) {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ)
    {H : 𝒳 → ℝ} (hHm : Measurable H) (hHi : Integrable H P)
    (hH : ∀ h ∈ compClass φ 𝓕, ∀ z, |h z| ≤ H z) :
    IsGlivenkoCantelli P (compClass φ 𝓕) :=
  isGlivenkoCantelli_compClass P (fun _ => subset_rfl) (fun j => (h𝓕 j).countable) h𝓕m
    (fun _ f hf => ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩) hFm hFi hF
    (fun j => isGlivenkoCantelli_of_finite P (h𝓕 j) (h𝓕m j) (hFm j) (hFi j) (hF j))
    hφ hHm hHi hH

end EmpiricalProcess
