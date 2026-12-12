/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.PopulationCenteringEntropy
import EmpiricalProcess.Donsker.UniformEntropyDonsker

/-!
# Shrinking entropy after rowwise population centering

The entropy step in corrected Theorem 2.8.9 (van der Vaart and Wellner
(2023), p. 265) is derived from the original outside-sup packing integral.
The interval of normalized constants is a VC1 class, so its entropy shrinks
without a population-mean bound or a supplied centered-entropy assumption.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

private theorem unitConstants_entropy_zero :
    Tendsto (uniformEntropyIntegral
      ((fun c : ℝ => fun _ : X => c) '' Icc (-1) 1) (fun _ => 1)) (𝓝[>] 0) (𝓝 0) := by
  let A : Set (X → ℝ) := (fun c : ℝ => fun _ : X => c) '' Icc (-1) 1
  have hAr : A ⊆ range (fun c : ℝ => fun _ : X => c) := by
    rintro _ ⟨c, _hc, rfl⟩
    exact mem_range_self c
  have hmono : Monotone (fun c : ℝ => fun _ : X => c) := fun _ _ h _ => h
  have hVC : IsVCClass (subgraph '' A) := ⟨1, fun s hs =>
    card_le_one_of_shatters_subgraph_monotone hmono s (hs.mono_left (image_mono hAr))⟩
  apply tendsto_uniformEntropyIntegral_of_isVCClass hVC
  · rintro _ ⟨c, _hc, rfl⟩
    exact measurable_const
  · exact measurable_const
  · rintro _ ⟨c, hc, rfl⟩ x
    exact abs_le.2 hc

/-- Shrinking outside-sup uniform entropy passes to ACTUAL row-centered
classes for corrected Theorem 2.8.9 (van der Vaart and Wellner (2023),
p. 265; transformation argument p. 290). Original entropy is an input;
centered entropy and the normalized constant-class entropy are proved.
Every row has a proper L2 envelope, but no uniform envelope-moment or mean
bound is needed for this entropy conclusion. The separate CLT scale and
actual centered measurability hypotheses are not inferred here. -/
theorem tendsto_uniformEntropyIntegral_centeredClass
    {P : ℕ → Measure X} [∀ n, IsProbabilityMeasure (P n)]
    {A : Set (X → ℝ)} (hAm : ∀ f ∈ A, Measurable f)
    {F : X → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hAF : ∀ f ∈ A, ∀ x, |f x| ≤ F x) (hF2 : ∀ n, MemLp F 2 (P n))
    (hJ : Tendsto (uniformEntropyIntegral A F) (𝓝[>] 0) (𝓝 0))
    (δ : ℕ → ℝ≥0) (hδp : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => uniformEntropyIntegral
      ((fun f : X → ℝ => fun x => f x - ∫ y, f y ∂P n) '' A)
      (fun x => F x + ∫ y, F y ∂P n) (δ n)) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun n => (δ n : ℝ) / 4
  have hu0 : Tendsto u atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero, zero_div] using
      (NNReal.tendsto_coe.2 hδ0).div_const (4 : ℝ)
  have hup : ∀ n, 0 < u n := fun n => div_pos (by exact_mod_cast hδp n) (by norm_num)
  have hu : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨hu0, Eventually.of_forall hup⟩
  have hA := hJ.comp hu
  have hC := (unitConstants_entropy_zero (X := X)).comp hu
  have hB := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hu0)
    (b := youngInv (psiExp 2) 1) (Or.inr youngInv_psiExp_two_one_ne_top)
  simp only [ENNReal.ofReal_zero, zero_mul] at hB
  have hSum := ENNReal.Tendsto.const_mul ((hA.add hC).add hB)
    (a := (4 : ℝ≥0∞)) (Or.inr (by norm_num))
  simp only [zero_add, mul_zero] at hSum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
  · intro n
    exact zero_le
  · intro n
    have h := uniformEntropyIntegral_centeredClass_le (P n) hAm hFm hF0 hAF (hF2 n) (u n)
    have he : 4 * u n = (δ n : ℝ) := by dsimp [u]; ring
    simpa only [he, Function.comp_apply] using h

end EmpiricalProcess
