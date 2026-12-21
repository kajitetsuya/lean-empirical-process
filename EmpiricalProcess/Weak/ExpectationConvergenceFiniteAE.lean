/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ExpectationConvergenceFinite
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Finite-measure normalization for almost-everywhere continuous weights

For van der Vaart and Wellner (2023), Example 1.10.11, p. 62, finite input and limit
measures need not be probabilities. The weight is the same measurable nonnegative function
through normalization; only its continuity under the limit law is required almost everywhere.
Early zero base masses use probability normalization's Dirac fallback. Early infinite weighted
masses remain allowed, while finite limiting weighted mass derives eventual properness.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

private theorem finiteAE_nonempty_of_limit_ne_zero {D : Type*} [MeasurableSpace D]
    {L : Measure D} (hL : L ≠ 0) : Nonempty D := by
  rcases isEmpty_or_nonempty D with hD | hD
  · let := hD
    exact (hL (Measure.eq_zero_of_isEmpty L)).elim
  · exact hD

section Normalization

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]

private theorem finiteAE_normalization_of_tests [Nonempty D]
    {ν : ℕ → FiniteMeasure D} {L : FiniteMeasure D}
    (hν : ∀ h : D →ᵇ ℝ, Tendsto (fun n => ∫ x, h x ∂(ν n : Measure D)) atTop
      (𝓝 (∫ x, h x ∂(L : Measure D)))) (hL : L ≠ 0) :
    Tendsto (fun n => (ν n).normalize) atTop (𝓝 L.normalize) ∧
      ∀ᶠ n in atTop, 0 < (ν n).mass := by
  have ht : Tendsto ν atTop (𝓝 L) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr hν
  refine ⟨FiniteMeasure.tendsto_normalize_of_tendsto ht hL, ?_⟩
  have hm : {(0 : ℝ≥0)}ᶜ ∈ 𝓝 L.mass :=
    isOpen_compl_singleton.mem_nhds (L.mass_ne_zero_iff.mpr hL)
  filter_upwards [ht.mass.eventually hm] with n hn
  exact pos_iff_ne_zero.mpr hn

private theorem finiteAE_tendsto_normalized_lintegral [Nonempty D]
    {ν : ℕ → FiniteMeasure D} {L : FiniteMeasure D}
    (hν : ∀ h : D →ᵇ ℝ, Tendsto (fun n => ∫ x, h x ∂(ν n : Measure D)) atTop
      (𝓝 (∫ x, h x ∂(L : Measure D)))) (hL : L ≠ 0) {g : D → ℝ}
    (hmean : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g x) ∂(ν n : Measure D)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂(L : Measure D))))
    (hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂(L : Measure D) ≠ ⊤) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g x) ∂((ν n).normalize : Measure D)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂(L.normalize : Measure D))) := by
  have ht : Tendsto ν atTop (𝓝 L) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr hν
  have hm : {(0 : ℝ≥0)}ᶜ ∈ 𝓝 L.mass :=
    isOpen_compl_singleton.mem_nhds (L.mass_ne_zero_iff.mpr hL)
  have hinv : Tendsto (fun n => (ν n).mass⁻¹) atTop (𝓝 L.mass⁻¹) :=
    (continuousOn_inv₀.continuousAt hm).tendsto.comp ht.mass
  have hcoe : Tendsto (fun n => (((ν n).mass⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop
      (𝓝 ((L.mass⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
    simpa only [Function.comp_def] using
      ENNReal.continuous_coe.continuousAt.tendsto.comp hinv
  have hprod := ENNReal.Tendsto.mul hcoe (Or.inr hfin) hmean
    (Or.inr ENNReal.coe_ne_top)
  have heq (ρ : FiniteMeasure D) (hρ : ρ ≠ 0) :
      (∫⁻ x, ENNReal.ofReal (g x) ∂(ρ.normalize : Measure D)) =
        ((ρ.mass⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (g x) ∂(ρ : Measure D) := by
    rw [ρ.toMeasure_normalize_eq_of_ne_zero hρ]
    simpa only [ENNReal.smul_def, smul_eq_mul] using
      (lintegral_smul_measure (μ := (ρ : Measure D)) (ρ.mass⁻¹)
        (fun x => ENNReal.ofReal (g x)))
  rw [heq L hL]
  refine hprod.congr' ?_
  filter_upwards [(finiteAE_normalization_of_tests hν hL).2] with n hn
  exact (heq (ν n) ((ν n).mass_ne_zero_iff.mp hn.ne')).symm

omit [BorelSpace D] in
private theorem finiteAE_continuousAt_normalize [Nonempty D] {L : FiniteMeasure D}
    (hL : L ≠ 0) {g : D → ℝ}
    (hgc : ∀ᵐ x ∂(L : Measure D), ContinuousAt g x) :
    ∀ᵐ x ∂(L.normalize : Measure D), ContinuousAt g x := by
  rw [L.toMeasure_normalize_eq_of_ne_zero hL]
  exact Measure.ae_smul_measure hgc _

omit [BorelSpace D] in
private theorem finiteAE_weighted_tests_zero {ν : ℕ → Measure D}
    [∀ n, IsFiniteMeasure (ν n)] {g : D → ℝ} (hgm : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x)
    (hmean : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g x) ∂ν n) atTop (𝓝 0))
    (h : D →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, h x ∂(ν n).withDensity (fun x => ENNReal.ofReal (g x)))
      atTop (𝓝 0) := by
  have hp := finite_weighted_properness_of_tendsto_lintegral
    (ν := ν) (L := (0 : Measure D)) hgm hg0 (by simpa using hmean) (by simp)
  have ha : Tendsto (fun n => (∫⁻ x, ENNReal.ofReal (g x) ∂ν n).toReal) atTop
      (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hmean
  have hb : Tendsto (fun n => ‖h‖ * (∫⁻ x, ENNReal.ofReal (g x) ∂ν n).toReal)
      atTop (𝓝 0) := by simpa only [mul_zero] using ha.const_mul ‖h‖
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hb.eventually (gt_mem_nhds hε), hp.2.2] with n hn hpn
  let := hpn.2
  have hbound := norm_integral_le_of_norm_le_const
    (μ := (ν n).withDensity (fun x => ENNReal.ofReal (g x)))
    (ae_of_all _ fun x => h.norm_coe_le_norm x)
  have hmass : ((ν n).withDensity (fun x => ENNReal.ofReal (g x))).real univ =
      (∫⁻ x, ENNReal.ofReal (g x) ∂ν n).toReal := by
    rw [measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [hmass, Real.norm_eq_abs] at hbound
  simpa only [Real.dist_eq, sub_zero] using hbound.trans_lt hn

omit [BorelSpace D] in
private theorem finiteAE_integral_weighted_eq_mass_normalize [Nonempty D]
    (ρ : FiniteMeasure D) (g : D → ℝ) (h : D →ᵇ ℝ) :
    (∫ x, h x ∂(ρ : Measure D).withDensity (fun x => ENNReal.ofReal (g x))) =
      (ρ.mass : ℝ) *
        ∫ x, h x ∂(ρ.normalize : Measure D).withDensity (fun x => ENNReal.ofReal (g x)) := by
  have hρ : (ρ : Measure D) = ρ.mass • (ρ.normalize : Measure D) := by
    exact congrArg FiniteMeasure.toMeasure ρ.self_eq_mass_smul_normalize
  rw [hρ, ENNReal.smul_def, withDensity_smul_measure, integral_smul_measure]
  simp only [ENNReal.coe_toReal, smul_eq_mul]

/-- Example 1.10.11 (p. 62), including its limit-almost-everywhere continuity remark,
for finite input and limit measures. The same raw measurable nonnegative weight is used
at every input. Its limiting mass is finite, while early infinite weighted masses and
early zero base masses are allowed. No positive limiting mass or nonempty domain is assumed. -/
theorem tendsto_integral_withDensity_of_finite_weak_ae_continuousAt
    {ν : ℕ → Measure D} [∀ n, IsFiniteMeasure (ν n)] {L : Measure D} [IsFiniteMeasure L]
    (hν : ∀ h : D →ᵇ ℝ, Tendsto (fun n => ∫ x, h x ∂ν n) atTop (𝓝 (∫ x, h x ∂L)))
    {g : D → ℝ} (hgm : Measurable g) (hgc : ∀ᵐ x ∂L, ContinuousAt g x)
    (hg0 : ∀ x, 0 ≤ g x)
    (hmean : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g x) ∂ν n) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂L)))
    (hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂L ≠ ⊤) (h : D →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, h x ∂(ν n).withDensity (fun x => ENNReal.ofReal (g x))) atTop
      (𝓝 (∫ x, h x ∂L.withDensity (fun x => ENNReal.ofReal (g x)))) := by
  by_cases hL : L = 0
  · subst L
    simpa only [withDensity_zero_left, integral_zero_measure] using
      finiteAE_weighted_tests_zero hgm hg0
        (by simpa only [lintegral_zero_measure] using hmean) h
  let := finiteAE_nonempty_of_limit_ne_zero hL
  let νF : ℕ → FiniteMeasure D := fun n => ⟨ν n, inferInstance⟩
  let LF : FiniteMeasure D := ⟨L, inferInstance⟩
  have hLF : LF ≠ 0 := by
    intro hz
    exact hL (congrArg FiniteMeasure.toMeasure hz)
  have ht : Tendsto νF atTop (𝓝 LF) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr hν
  have hnorm := (finiteAE_normalization_of_tests (ν := νF) (L := LF) hν hLF).1
  have hnormmean := finiteAE_tendsto_normalized_lintegral
    (ν := νF) (L := LF) hν hLF hmean hfin
  have hnormfin : ∫⁻ x, ENNReal.ofReal (g x) ∂(LF.normalize : Measure D) ≠ ⊤ := by
    rw [LF.toMeasure_normalize_eq_of_ne_zero hLF, lintegral_smul_measure,
      ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  have hnormalized := tendsto_integral_withDensity
    (ν := fun n => ((νF n).normalize : Measure D)) (L := (LF.normalize : Measure D))
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hnorm) hgm
    (finiteAE_continuousAt_normalize hLF hgc) hg0 hnormmean hnormfin h
  have hmass : Tendsto (fun n => ((νF n).mass : ℝ)) atTop (𝓝 (LF.mass : ℝ)) :=
    NNReal.tendsto_coe.mpr ht.mass
  change Tendsto (fun n => ∫ x, h x ∂(νF n : Measure D).withDensity
    (fun x => ENNReal.ofReal (g x))) atTop
    (𝓝 (∫ x, h x ∂(LF : Measure D).withDensity (fun x => ENNReal.ofReal (g x))))
  simpa only [finiteAE_integral_weighted_eq_mass_normalize] using hmass.mul hnormalized

end Normalization

end EmpiricalProcess
