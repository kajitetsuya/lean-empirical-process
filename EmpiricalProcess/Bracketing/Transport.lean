/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.L2Defs

/-!
# Transport of bracket covers

A general comparison for van der Vaart and Wellner (2023), Definition 2.1.6, p. 132.
The source and target may have different domains and preordered ranges. A single source
member can control several target functions. This includes transformations of likelihoods
and clipped discriminator brackets.
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal

/-- Compare bracketing numbers by transporting admissible brackets pointwise.
The target need only be covered via a relation to the source class. General form of the
bracket comparison for van der Vaart and Wellner (2023), Definition 2.1.6, p. 132. -/
theorem bracketingNumber_le_of_map {𝒳₁ 𝒳₂ β₁ β₂ : Type*} [Preorder β₁] [Preorder β₂]
    {adm₁ : (𝒳₁ → β₁) → (𝒳₁ → β₁) → Prop} {size₁ : (𝒳₁ → β₁) → (𝒳₁ → β₁) → ℝ≥0∞}
    {adm₂ : (𝒳₂ → β₂) → (𝒳₂ → β₂) → Prop} {size₂ : (𝒳₂ → β₂) → (𝒳₂ → β₂) → ℝ≥0∞}
    {ε₁ ε₂ : ℝ≥0∞} {F₁ : Set (𝒳₁ → β₁)} {F₂ : Set (𝒳₂ → β₂)}
    (φ : (𝒳₂ → β₂) → (𝒳₂ → β₂) → (𝒳₁ → β₁) × (𝒳₁ → β₁))
    (hφ : ∀ ℓ u, adm₂ ℓ u → ℓ ≤ u → size₂ ℓ u < ε₂ →
      adm₁ (φ ℓ u).1 (φ ℓ u).2 ∧ (φ ℓ u).1 ≤ (φ ℓ u).2 ∧ size₁ (φ ℓ u).1 (φ ℓ u).2 < ε₁)
    (hcov : ∀ f ∈ F₁, ∃ g ∈ F₂, ∀ ℓ u, adm₂ ℓ u → ℓ ≤ g → g ≤ u →
      (φ ℓ u).1 ≤ f ∧ f ≤ (φ ℓ u).2) :
    bracketingNumber adm₁ size₁ ε₁ F₁ ≤ bracketingNumber adm₂ size₂ ε₂ F₂ := by
  refine le_iInf₂ fun k hk => ?_
  obtain ⟨b, hb, hcv⟩ := hk
  refine iInf₂_le k ⟨fun i => φ (b i).1 (b i).2,
    ⟨fun i => hφ _ _ (hb i).1 (hb i).2.1 (hb i).2.2, fun f hf => ?_⟩⟩
  obtain ⟨g, hg, hgb⟩ := hcov f hf
  obtain ⟨i, hi₁, hi₂⟩ := hcv g hg
  exact ⟨i, hgb _ _ (hb i).1 hi₁ hi₂⟩

/-- Allowing more admissible endpoints decreases the bracketing number
(van der Vaart and Wellner (2023), Definition 2.1.6, p. 132). -/
theorem bracketingNumber_mono_adm {X β : Type*} [Preorder β]
    {adm adm' : (X → β) → (X → β) → Prop} (hadm : ∀ l u, adm' l u → adm l u)
    (size : (X → β) → (X → β) → ℝ≥0∞) (ε : ℝ≥0∞) (F : Set (X → β)) :
    bracketingNumber adm size ε F ≤ bracketingNumber adm' size ε F :=
  bracketingNumber_le_of_map (fun l u => (l, u))
    (fun l u h hlu hw => ⟨hadm l u h, hlu, hw⟩)
    (fun f hf => ⟨f, hf, fun _ _ _ h₁ h₂ => ⟨h₁, h₂⟩⟩)

section Generic

variable {𝒳 𝒴 : Type*} {β γ : Type*} [Preorder β] [Preorder γ] {adm : (𝒳 → β) → (𝒳 → β) → Prop}
  {size : (𝒳 → β) → (𝒳 → β) → ℝ≥0∞}

/-- Fixed-class rescaling: `J̃(ct, F) ≤ c J̃(t, F)` for `c ≥ 1` (VW 2023, p. 338). -/
theorem bracketingIntegral_mul_le (F : Set (𝒳 → β)) {c : ℝ} (hc : 1 ≤ c) (t : ℝ) :
    bracketingIntegral adm size (c * t) F ≤
      ENNReal.ofReal c * bracketingIntegral adm size t F :=
  setLIntegral_Ioc_mul_le (antitone_entropyIntegrand_bracketingNumber F) hc t

/-- Comparison across domains and ranges (VW 2023, p. 338).
If an `ε`-cover of `F₂` yields a `κε`-cover of
`F₁`, then `J̃₁(κt, F₁) ≤ κ J̃₂(t, F₂)`. -/
theorem bracketingIntegral_le_of_bracketingNumber_le
    {adm₂ : (𝒴 → γ) → (𝒴 → γ) → Prop} {size₂ : (𝒴 → γ) → (𝒴 → γ) → ℝ≥0∞}
    {F₁ : Set (𝒳 → β)} {F₂ : Set (𝒴 → γ)} {κ : ℝ} (hκ : 0 < κ)
    (hN : ∀ ε : ℝ, 0 < ε → bracketingNumber adm size (ENNReal.ofReal (κ * ε)) F₁ ≤
      bracketingNumber adm₂ size₂ (ENNReal.ofReal ε) F₂) (t : ℝ) :
    bracketingIntegral adm size (κ * t) F₁ ≤
      ENNReal.ofReal κ * bracketingIntegral adm₂ size₂ t F₂ := by
  unfold bracketingIntegral
  rw [setLIntegral_Ioc_mul _ hκ t]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact setLIntegral_mono' measurableSet_Ioc fun s hs ↦ entropyIntegrand_mono (hN s hs.1)

end Generic

end EmpiricalProcess
