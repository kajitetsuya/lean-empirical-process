/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.SeparableVersions
import EmpiricalProcess.Donsker.CharacterizationSufficiency

/-!
# Theorem 2.3.15 for the book's Donsker predicate

van der Vaart and Wellner (2023), §2.3.3, Theorem 2.3.15 (p. 180): if `𝓕̃` is a pointwise
separable version of `𝓕`, then `𝓕` is `P`-Donsker if and only if `𝓕̃` is `P`-Donsker and
`sup_{f ∈ 𝓕} √n ℙₙ|f − f̃| → 0` in outer probability. The library's
`isDonskerL2_iff_of_isPointwiseSeparable` proves this for the `L₂(P)` form `IsDonskerL2`. This
file transfers it to the book's predicate `IsDonsker` (weak convergence in `ℓ^∞(𝓕)` to a tight
limit, p. 130) through Problem 2.1.2
(`isDonsker_iff_isDonskerL2_and_pointwiseCenteredBounded`).

## Main declaration

* `isDonsker_iff_of_isPointwiseSeparable`: Theorem 2.3.15 for `IsDonsker`.

## Hypotheses compared with the book

* The members of `𝓕` and of `𝓕̃` are measurable and in `L₂(P)`, as in the book.
* `sup_f |Pf| < ∞` is an extra hypothesis, absent from the book: it comes from the route through
  Problem 2.1.2, whose "Donsker implies `IsDonskerL2`" half needs it (the constants `{c : c ∈ ℝ}`
  are Donsker but not totally bounded in `L₂(P)`). The book argues in `ℓ^∞` via Lemma 2.3.14.
* Both classes are assumed pointwise centered bounded (`sup_f |f(x) − Pf| < ∞` for every `x`),
  which is part of the book's definition of a Donsker class. It transfers in neither direction
  between a class and a version: for `P{x₀} = 0`, `{c 1_{x₀} : c ∈ ℝ}` has the version `{0}`,
  which is Donsker, while the class is not (`not_isDonsker_atomlessSpikes`); conversely
  `{(k + 1)⁻¹ 1_{x₀} : k ∈ ℕ}` is Donsker and has the unbounded version
  `{(k + 1) 1_{x₀} : k ∈ ℕ}`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Theorem 2.3.15** (van der Vaart and Wellner (2023), p. 180) for the book's Donsker
predicate: let `𝓕̃ = φ '' 𝓕` be a pointwise separable version of `𝓕` (`φ f = f` `P`-almost
surely). For classes of measurable functions in `L₂(P)`, both pointwise centered bounded, and
`sup_f |Pf| ≤ M` (not a hypothesis of the book; see the module docstring), `𝓕` is
`P`-Donsker if and only if `𝓕̃` is and `sup_{f ∈ 𝓕} √n ℙₙ|f − f̃| → 0` in outer
probability. -/
theorem isDonsker_iff_of_isPointwiseSeparable {𝓕 : Set (𝒳 → ℝ)} {φ : (𝒳 → ℝ) → (𝒳 → ℝ)}
    (hφ : ∀ f ∈ 𝓕, φ f =ᵐ[P] f) {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable P (φ '' 𝓕) 𝓖) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hφm : ∀ f ∈ 𝓕, Measurable (φ f)) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ}
    (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) (hB : IsPointwiseCenteredBounded P 𝓕)
    (hB' : IsPointwiseCenteredBounded P (φ '' 𝓕)) :
    IsDonsker P 𝓕 ↔ IsDonsker P (φ '' 𝓕) ∧ ∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw P
      {ω | ∃ f ∈ 𝓕, x < versionGap φ n ω f}) atTop (𝓝 0) := by
  have hFm' : ∀ g ∈ φ '' 𝓕, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩; exact hφm f hf
  have hf2' : ∀ g ∈ φ '' 𝓕, MemLp g 2 P := by
    rintro _ ⟨f, hf, rfl⟩; exact (hf2 f hf).ae_eq (hφ f hf).symm
  have hM' : ∀ g ∈ φ '' 𝓕, |∫ x, g x ∂P| ≤ M := by
    rintro _ ⟨f, hf, rfl⟩; rw [integral_congr_ae (hφ f hf)]; exact hM f hf
  rw [isDonsker_iff_isDonskerL2_and_pointwiseCenteredBounded hFm hf2 hM,
    isDonsker_iff_isDonskerL2_and_pointwiseCenteredBounded hFm' hf2' hM',
    isDonskerL2_iff_of_isPointwiseSeparable hφ hsep]
  exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨⟨h1, hB'⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨⟨h1, h2⟩, hB⟩⟩

end EmpiricalProcess
