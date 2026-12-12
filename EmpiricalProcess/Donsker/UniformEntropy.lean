/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Empirical
import EmpiricalProcess.Donsker.EntropyBound
import EmpiricalProcess.Entropy.VCFunctions

/-!
# Uniform entropy of VC classes at a fixed sample

For the proof of Theorem 2.5.2 (van der Vaart and Wellner 2023, p. 193) applied to a VC-subgraph
class (Theorems 2.6.7–2.6.8): at a fixed sample `x`, the sample vectors `(f(xᵢ)/√n)ᵢ` of the
class have Euclidean packing numbers `D(u ‖F‖ₙ) ≤ K u^{-2(V+1)}`, `‖F‖ₙ = (ℙₙ F²)^{1/2}`, with `K`
depending only on `V`; hence the explicit covering-integral bound.
-/

namespace EmpiricalProcess

open MeasureTheory Set Metric
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The empirical `L₂` norm of the envelope, `‖F‖ₙ = (ℙₙ F²)^{1/2}`. -/
noncomputable def empEnvNorm {n : ℕ} (x : Fin n → 𝒳) (F : 𝒳 → ℝ) : ℝ :=
  (∫ z, F z ^ (2 : ℝ) ∂(empiricalMeasure x)) ^ (1 / 2 : ℝ)

/-- Packing numbers of the sample vectors of a VC-subgraph class (Theorem 2.6.7 with the
exponent of Problem 2.6.4, applied to the empirical measure). The exponent `2(V + 1)` is weaker
than the `2V` of Theorem 2.6.7 but suffices for the uniform entropy condition (2.5.1). -/
theorem exists_packingNumber_evalVec_le (V : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (x : Fin n → 𝒳) (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ),
      0 < n → Measurable F → (∀ z, 0 ≤ F z) → (∀ f ∈ 𝓕, Measurable f) →
      (∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) →
      (∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V) →
      0 < ∫ z, F z ^ (2 : ℝ) ∂(empiricalMeasure x) →
      ∀ u : ℝ, 0 < u → u < 1 →
        (packingNumber (u * empEnvNorm x F).toNNReal (evalVec x '' 𝓕) : ℝ≥0∞) ≤
          ENNReal.ofReal (K * (1 / u) ^ ((2 : ℝ) * (V + 1))) := by
  obtain ⟨K, hK0, hK⟩ := exists_lpPackingNumber_le_of_vcSubgraph V one_pos
    (r := 2) one_le_two
  refine ⟨K, hK0, fun {n} x 𝓕 F hn hFm hF0 h𝓕m h𝓕F hV hpos u hu0 hu1 => ?_⟩
  have := isProbabilityMeasure_empiricalMeasure x hn
  have hint : Integrable (fun z => F z ^ (2 : ℝ)) (empiricalMeasure x) :=
    integrable_empiricalMeasure x (hFm.pow_const _)
  have hbound := hK (empiricalMeasure x) 𝓕 F hFm hF0 h𝓕m h𝓕F hV hint hpos u hu0 hu1
  have hbridge := packingNumber_image_evalVec_le x h𝓕m (u * empEnvNorm x F).toNNReal
  refine (by exact_mod_cast hbridge : (packingNumber (u * empEnvNorm x F).toNNReal
    (evalVec x '' 𝓕) : ℝ≥0∞) ≤ (lpPackingNumber 2 (empiricalMeasure x)
      ((u * empEnvNorm x F).toNNReal : ℝ≥0∞) 𝓕 : ℝ≥0∞)).trans ?_
  convert hbound using 3
  · simp
  · rw [ENNReal.ofReal, empEnvNorm]

end EmpiricalProcess
