/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Entropy.VCSets
import EmpiricalProcess.Entropy.SubgraphReduction

/-!
# Uniform entropy of VC-subgraph classes of functions

van der Vaart and Wellner (2023), Theorem 2.6.7 (p. 206), with the exponent of Problem 2.6.4:
for a VC-subgraph class `𝓕` of dimension at most `V` with measurable envelope `F`, every `δ > 0`
and `r ≥ 1`, there is a constant `K` (depending on `V`, `δ` and `r`) such that for every
probability measure `Q` with `0 < ‖F‖_{Q,r} < ∞` and `0 < ε < 1`,
`D(ε ‖F‖_{Q,r}, 𝓕, L_r(Q)) ≤ K (1/ε)^{r(V + δ)}`.

The book states the exponent `rV` with a universal constant, via Theorem 2.6.4. Here the
exponent is `r(V + δ)`, from Problem 2.6.4, which is enough for the uniform entropy condition of
§2.5. The constant depends on `r`; the proof on p. 206 also produces a factor `2^{rV}` from the
step `N(2ε‖F‖_{Q,r}, 𝓕, L_r(Q)) ≤ N(ε^r RF, 𝓕, L_1(R))`.
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal NNReal symmDiff

/-- **Theorem 2.6.7** (p. 206), with the exponent `r(V + δ)` of Problem 2.6.4 and a constant
depending on `V`, `δ` and `r`, for packing numbers (which bound covering numbers). Besides the
book's `‖F‖_{Q,r} > 0`, it assumes `‖F‖_{Q,r} < ∞` (the case `‖F‖_{Q,r} = ∞` is degenerate),
`F ≥ 0`, and measurability of `F` and of the functions in `𝓕`. -/
theorem exists_lpPackingNumber_le_of_vcSubgraph (V : ℕ) {δ : ℝ} (hδ : 0 < δ) {r : ℝ}
    (hr : 1 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ {α : Type*} [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q]
      (𝓕 : Set (α → ℝ)) (F : α → ℝ), Measurable F → (∀ x, 0 ≤ F x) →
      (∀ f ∈ 𝓕, Measurable f) → (∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) →
      (∀ s : Finset (α × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V) →
      Integrable (fun x => F x ^ r) Q → 0 < ∫ x, F x ^ r ∂Q →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      (lpPackingNumber (ENNReal.ofReal r) Q (ENNReal.ofReal (ε * (∫ x, F x ^ r ∂Q) ^ (1 / r)))
          𝓕 : ℝ≥0∞) ≤ ENNReal.ofReal (K * (1 / ε) ^ (r * (V + δ))) := by
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_setPackingNumber_le V hδ
  refine ⟨K₀ * (2 : ℝ) ^ ((1 + r) * (V + δ)), by positivity,
    fun {α} _ Q _ 𝓕 F hF hF0 h𝓕m h𝓕F hV hFr hpos ε hε0 hε1 => ?_⟩
  have hr0 : 0 < r := by linarith
  set R := envelopeDensityMeasure Q F r with hR
  have : IsProbabilityMeasure R :=
    isProbabilityMeasure_envelopeDensityMeasure Q hF hF0 hr hFr hpos
  have hRF : ∫ x, F x ∂R = (∫ x, F x ^ r ∂Q) / ∫ x, F x ^ (r - 1) ∂Q :=
    integral_envelopeDensityMeasure Q hF hF0 hr
  have hRFpos : 0 < ∫ x, F x ∂R := by
    rw [hRF]
    exact div_pos hpos (integral_rpow_sub_one_pos hF hF0 hr hFr hpos)
  have hFint : Integrable F R := Integrable.of_integral_ne_zero hRFpos.ne'
  have : IsProbabilityMeasure (subgraphMeasure R F) :=
    isProbabilityMeasure_subgraphMeasure R hF hF0 hFint hRFpos
  set η : ℝ := (ε / 2) ^ r with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos (by linarith) r
  have hη1 : η / 2 < 1 := by
    have : η ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hr0.le
    linarith
  -- the three steps
  have h1 := lpPackingNumber_le_lpPackingNumber_one_envelopeDensityMeasure Q hF hF0 hr hFr hpos
    h𝓕m h𝓕F (ε := ε / 2) (by linarith)
  have h2 := lpPackingNumber_one_le_setPackingNumber_subgraph R hRFpos h𝓕m h𝓕F hη0
  have h3 := hK₀ (subgraphMeasure R F) (subgraph '' 𝓕)
    (by rintro _ ⟨f, hf, rfl⟩; exact measurableSet_subgraph (h𝓕m f hf)) hV 1 le_rfl (η / 2)
    (by positivity) hη1
  rw [ENNReal.ofReal_one] at h3
  have he : 2 * (ε / 2) * (∫ x, F x ^ r ∂Q) ^ (1 / r) = ε * (∫ x, F x ^ r ∂Q) ^ (1 / r) := by
    ring
  rw [he] at h1
  have hconst : K₀ * (1 / (η / 2)) ^ ((1 : ℝ) * (V + δ)) =
      K₀ * (2 : ℝ) ^ ((1 + r) * (V + δ)) * (1 / ε) ^ (r * (V + δ)) := by
    have hb : 1 / (η / 2) = (2 : ℝ) ^ (1 + r) * (1 / ε) ^ r := by
      rw [hη, Real.div_rpow hε0.le (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
        Real.div_rpow (by norm_num) hε0.le, Real.one_rpow]
      have : 0 < ε ^ r := Real.rpow_pos_of_pos hε0 r
      have : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
      field_simp
    rw [hb, one_mul, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by positivity)]
    ring
  calc (lpPackingNumber (ENNReal.ofReal r) Q
        (ENNReal.ofReal (ε * (∫ x, F x ^ r ∂Q) ^ (1 / r))) 𝓕 : ℝ≥0∞)
      ≤ (setPackingNumber 1 (subgraphMeasure R F) (ENNReal.ofReal (η / 2)) (subgraph '' 𝓕) :
          ℝ≥0∞) := by exact_mod_cast h1.trans h2
    _ ≤ ENNReal.ofReal (K₀ * (1 / (η / 2)) ^ ((1 : ℝ) * (V + δ))) := h3
    _ = ENNReal.ofReal (K₀ * (2 : ℝ) ^ ((1 + r) * (V + δ)) * (1 / ε) ^ (r * (V + δ))) := by
        rw [hconst]

end EmpiricalProcess
