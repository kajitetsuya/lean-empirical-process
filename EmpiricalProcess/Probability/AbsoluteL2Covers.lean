/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.L2BracketingSmallVariance
import EmpiricalProcess.Outer.Transform

/-!
# Shrinking envelopes with polynomial covers at absolute radii

A consequence of van der Vaart and Wellner (2023), Theorem 2.14.16, p. 337, and
the parameter-net argument of Theorem 2.7.17, p. 246. Absolute radii accommodate
a fixed Lipschitz constant when the size of the envelope tends to zero.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal

/-- A shrinking envelope and polynomial L² brackets at absolute radii suffice
for convergence of the expected supremum. This version of the consequence of
VW (2023), Theorem 2.14.16, p. 337, permits different laws and sample sizes
in each row. No growth condition on the positive sample sizes is needed. -/
theorem tendsto_outerLIntegral_empProcSup_of_absolute_l2_covers
    {ι Z : Type*} [MeasurableSpace Z] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    (P : ι → Measure Z) [∀ i, IsProbabilityMeasure (P i)]
    {m : ι → ℕ} {X : ∀ i, Ω i → Fin (m i) → Z}
    (hX : ∀ i, MeasurePreserving (X i) (μ i) (Measure.pi fun _ => P i))
    (hm : ∀ᶠ i in l, 0 < m i) (F : ι → Set (Z → ℝ)) (G : ι → Z → ℝ)
    (hG : ∀ᶠ i in l, Measurable (G i))
    (hF : ∀ᶠ i in l, ∀ f ∈ F i, Measurable f ∧ ∀ z, |f z| ≤ G i z)
    {δ B : ι → ℝ} (hd : ∀ᶠ i in l, 0 < δ i) (hd0 : Tendsto δ l (𝓝 0))
    (hG2 : ∀ᶠ i in l, eLpNorm (G i) 2 (P i) ≤ ENNReal.ofReal (δ i))
    (hB : ∀ᶠ i in l, 0 ≤ B i) (hB0 : Tendsto (fun i => δ i * B i) l (𝓝 0))
    (v : ℕ) (hc : ∀ᶠ i in l, ∀ s ∈ Ioc (0 : ℝ) (δ i), ∃ N : ℕ,
      l2BracketingNumber (P i) (ENNReal.ofReal s) (F i) ≤ N ∧
      (N : ℝ) ≤ (B i / s + 2) ^ v) :
    Tendsto (fun i => outerLIntegral (μ i) (empProcSup (P i) (F i) ∘ X i)) l (𝓝 0) := by
  let C := Real.sqrt (1 + 2 * (v : ℝ))
  have ht : Tendsto (fun i => δ i * C + 2 * Real.sqrt (δ i * B i * v)) l (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] using
      (hd0.mul_const C).add (((hB0.mul_const (v : ℝ)).sqrt).const_mul 2)
  have hu := (ENNReal.continuous_ofReal.tendsto 0).comp ht
  have hu' : Tendsto (fun i => (195 : ℝ≥0∞) *
      ENNReal.ofReal (δ i * C + 2 * Real.sqrt (δ i * B i * v))) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero, mul_zero] using
      (ENNReal.Tendsto.const_mul hu (Or.inr (by norm_num : (195 : ℝ≥0∞) ≠ ⊤)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu'
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hm, hG, hF, hd, hG2, hB, hc] with i hi hg hf hδ h2 hb hk
  refine (outerLIntegral_comp_le (hX i).measurable (empProcSup (P i) (F i))).trans ?_
  rw [(hX i).map_eq]
  refine (outerLIntegral_empProcSup_le_l2Bracketing_envelope_one (P i) (F i) hg hi hδ h2 hf).trans
    (mul_le_mul_of_nonneg_left ?_ zero_le)
  have hj := l2BracketingIntegral_le_of_scaled_polynomial_covers (P i) (F i) hδ
    (div_nonneg hb hδ.le) v (fun t ht' => by
      rw [← div_mul_eq_div_div]
      exact hk _ ⟨mul_pos hδ ht'.1, mul_le_of_le_one_right hδ.le ht'.2⟩)
  refine hj.trans_eq ?_
  have he : δ i * Real.sqrt (v * (B i / δ i)) = Real.sqrt (δ i * B i * v) := by
    conv_lhs =>
      lhs
      rw [← Real.sqrt_sq hδ.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
  dsimp only [C]
  rw [mul_add, mul_left_comm (δ i) 2, he]

end EmpiricalProcess
