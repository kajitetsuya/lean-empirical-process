/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ClassificationVC
import EmpiricalProcess.Donsker.GlivenkoCantelliUniformEntropy

/-!
# Theorem 3.4.23 with the uniform entropy integral of the classifiers

van der Vaart and Wellner (2023), §3.4.11, Theorem 3.4.23 (p. 459): "suppose that the collection
of classifiers `Θ` possesses finite uniform entropy integral `J(δ, Θ, L₂)`". The library's
`classification_rate_uniformEntropy_bayes` takes the uniform entropy integral of the localized
loss differences `{m_θ₀ − m_θ}`; this file supplies the comparison with the classifiers and
restates the theorem with the book's hypothesis on `Θ`.

## Main declarations

* `uniformEntropyIntegral_lossDiff_le_classifiers`: for any subclass `𝓓` of the loss
  differences `{m_θ₀ − m_θ : θ ∈ S}` and every `t`,
  `J(t, 𝓓 | 1) ≤ J(t, {1{θ = 1} : θ ∈ S} | 1)` (envelopes `1`). The map
  `m_θ₀ − m_θ ↦ 1{θ = 1}` preserves `L₂` distances under the first marginal
  (`lpPackingNumber_lossDiff_le_setPackingNumber`), and the first marginal of an empirical
  measure on `X × {0, 1}` is the empirical measure of the first coordinates.
* `classification_rate_uniformEntropy_bayes_classifiers`: **Theorem 3.4.23, uniform-entropy
  version, with the book's hypothesis on the classifiers**, for `P = μ ⊗ κ`, the Bayes classifier
  and the book's margin condition.

## Conventions

Classifiers are `X → Bool`, identified with the indicators `1{θ = 1}` (the book's `θ` with
values in `{0, 1}`). As in `classification_rate_uniformEntropy_bayes`, the model `S` is
countable (the book's "suitable measurability"), and the rate enters through a function `ψₙ`
dominating `ρ(δ) + K J(2ρ(δ))`, `ρ(δ) ≍ δ^{ϰ/(ϰ+1)}`, with the growth condition
`β < 1 + ϰ/(ϰ + 1)` of the library's rate theorem.
-/

namespace EmpiricalProcess.RateApplications

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open MEstimators (BoundedOuterProb)
open SupportVectorMachines (condProb)

variable {X : Type*} [MeasurableSpace X]

/-- **The uniform entropy integral of the loss differences is at most that of the classifiers**
(the comparison implicit in Theorem 3.4.23, p. 459): for `𝓓 ⊆ {m_θ₀ − m_θ : θ ∈ S}` and every `t`,
`J(t, 𝓓 | 1) ≤ J(t, {1{θ = 1} : θ ∈ S} | 1)`, both with envelope `1`. -/
theorem uniformEntropyIntegral_lossDiff_le_classifiers (S : Set (X → Bool))
    (hSm : ∀ θ ∈ S, Measurable θ) (θ0 : X → Bool) {𝓓 : Set (X × Bool → ℝ)}
    (h𝓓 : 𝓓 ⊆ (fun θ z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) '' S) (t : ℝ) :
    uniformEntropyIntegral 𝓓 (fun _ => 1) t ≤
      uniformEntropyIntegral ((fun θ : X → Bool => {x | θ x = true}.indicator (1 : X → ℝ)) '' S)
        (fun _ => 1) t := by
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp [empiricalMeasure_zero]) hy
    · exact h
  have hmap : empiricalMeasure (Prod.fst ∘ y) = (empiricalMeasure y).map Prod.fst :=
    empiricalMeasure_comp_eq_map measurable_fst y
  have := isProbabilityMeasure_empiricalMeasure y hn
  have := isProbabilityMeasure_empiricalMeasure (Prod.fst ∘ y) hn
  have hnorm : eLpNorm (fun _ : X × Bool => (1 : ℝ)) 2 (empiricalMeasure y) = 1 := by
    rw [eLpNorm_const (1 : ℝ) (by norm_num) (IsProbabilityMeasure.ne_zero _)]; simp
  have hnorm' : eLpNorm (fun _ : X => (1 : ℝ)) 2 (empiricalMeasure (Prod.fst ∘ y)) = 1 := by
    rw [eLpNorm_const (1 : ℝ) (by norm_num) (IsProbabilityMeasure.ne_zero _)]; simp
  have hne : eLpNorm (fun _ : X => (1 : ℝ)) 2 (empiricalMeasure (Prod.fst ∘ y)) ≠ 0 := by
    rw [hnorm']; exact one_ne_zero
  refine le_trans ?_ (le_iSup_of_le n (le_iSup_of_le (Prod.fst ∘ y) (le_iSup_of_le hne le_rfl)))
  unfold sampleEntropyIntegral
  rw [hnorm, hnorm']
  refine lintegral_mono fun u => youngInv_mono _ (ENat.toENNReal_le.2 ?_)
  refine (lpPackingNumber_mono h𝓓).trans ?_
  refine (lpPackingNumber_lossDiff_le_setPackingNumber _ S hSm θ0 _).trans (le_of_eq ?_)
  rw [setPackingNumber, ← hmap, ← image_comp]
  rfl

/-- **Theorem 3.4.23, uniform-entropy version, with the book's hypothesis on the classifiers**
(vdV&W (2023), p. 459): as `classification_rate_uniformEntropy_bayes`, with the uniform entropy
integral of the localized loss differences replaced by that of the classifiers
`{1{θ = 1} : θ ∈ S}` (envelope `1`). -/
theorem classification_rate_uniformEntropy_bayes_classifiers {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Bool) [IsMarkovKernel κ] {Z : ℕ → Ω → X × Bool} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) (S : Set (X → Bool))
    (hSc : S.Countable) (hSm : ∀ θ ∈ S, Measurable θ) (hθ0 : bayesClassifier κ ∈ S)
    (θh : ℕ → Ω → X → Bool) (hθh : ∀ n ω, θh n ω ∈ S) {C kap : ℝ} (hC : 0 < C) (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    (δ : ℕ → ℝ) (ψ : ℕ → ℝ → ℝ) (hψ0 : ∀ n δ', 0 ≤ ψ n δ') {β C₀ : ℝ} (hβ : β < 2)
    (hβγ : β < 1 + kap / (kap + 1)) (hC₀ : 0 ≤ C₀)
    (hue : ∀ᶠ n in atTop, ∀ δ', δ n < δ' →
      ENNReal.ofReal
          (Real.sqrt (2 * (2 * (2 * (C / 2 ^ kap)) ^ (1 / kap) * δ' ^ 2) ^ (kap / (kap + 1)))) +
        rademacherConst * uniformEntropyIntegral
          ((fun θ : X → Bool => {x | θ x = true}.indicator (1 : X → ℝ)) '' S) (fun _ => 1)
          (2 * Real.sqrt
            (2 * (2 * (2 * (C / 2 ^ kap)) ^ (1 / kap) * δ' ^ 2) ^ (kap / (kap + 1)))) ≤
        ENNReal.ofReal (ψ n δ'))
    (hψ : ∀ᶠ n in atTop, ∀ t, 1 < t → ψ n (t * δ n) ≤ t ^ β * ψ n (δ n))
    (hrate : ∀ᶠ n in atTop, ψ n (δ n) ≤ C₀ * Real.sqrt n * δ n ^ 2)
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδ1 : ∀ᶠ n in atTop, δ n ≤ 1)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) / δ n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) / δ n := by
  refine classification_rate_uniformEntropy_bayes μ κ hZ hind hlaw S hSc hSm hθ0 θh hθh hC hkap
    hT δ ψ hψ0 hβ hβγ hC₀ ?_ hψ hrate hδ hδ1 hnear
  filter_upwards [hue] with n hn δ' hδ'
  refine le_trans ?_ (hn δ' hδ')
  gcongr
  exact uniformEntropyIntegral_lossDiff_le_classifiers S hSm _
    (image_mono (by exact fun θ hθ => hθ.1)) _

end EmpiricalProcess.RateApplications
