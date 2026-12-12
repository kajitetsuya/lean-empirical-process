/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ExpectationConvergence

/-!
# Weighted weak convergence for finite measures

van der Vaart and Wellner (2023), Example 1.10.11, p. 62, with the finite-measure weak
convergence convention of pp. 15–17. Input measures and their limit need not be probabilities
or have equal or positive masses. The direct truncation proof derives eventual properness
from convergence of the nonnegative weighted masses. Infinite early weighted masses are allowed.
The output is measure-level bounded-continuous test convergence, not an assumption that every
early weighted measure is finite. No normalization or nonempty-domain premise is used.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-- Finite limiting nonnegative weighted mass derives properness at the limit and eventually
along the original measures. It also derives finiteness of the actual weighted measures.
No all-index finiteness of the weighted masses is required. -/
theorem finite_weighted_properness_of_tendsto_lintegral {D : Type*} [MeasurableSpace D]
    {ν : ℕ → Measure D} {L : Measure D} {g : D → ℝ} (hgm : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x)
    (hg : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g x) ∂ν n) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂L)))
    (hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂L ≠ ⊤) :
    Integrable g L ∧ IsFiniteMeasure (L.withDensity (fun x => ENNReal.ofReal (g x))) ∧
      ∀ᶠ n in atTop, Integrable g (ν n) ∧
        IsFiniteMeasure ((ν n).withDensity (fun x => ENNReal.ofReal (g x))) := by
  have hi (ρ : Measure D) (hρ : ∫⁻ x, ENNReal.ofReal (g x) ∂ρ ≠ ⊤) : Integrable g ρ := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)]
    exact hρ.lt_top
  have hev : ∀ᶠ n in atTop, ∫⁻ x, ENNReal.ofReal (g x) ∂ν n ≠ ⊤ :=
    (hg.eventually (gt_mem_nhds hfin.lt_top)).mono fun _ hn => hn.ne
  refine ⟨hi L hfin, isFiniteMeasure_withDensity hfin, ?_⟩
  exact hev.mono fun n hn => ⟨hi (ν n) hn, isFiniteMeasure_withDensity hn⟩

private theorem finite_bounded_test_limit {D : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] {ν : ℕ → Measure D} {L : Measure D}
    (hν : ∀ h : D →ᵇ ℝ, Tendsto (fun n => ∫ x, h x ∂ν n) atTop (𝓝 (∫ x, h x ∂L)))
    {h : D → ℝ} (hc : Continuous h) {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    Tendsto (fun n => ∫ x, h x ∂ν n) atTop (𝓝 (∫ x, h x ∂L)) := by
  let hB : D →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup h hc C
    (fun x => by simpa only [Real.norm_eq_abs] using hb x)
  exact hν hB

section FiniteWeak

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]
  {ν : ℕ → Measure D} [∀ n, IsFiniteMeasure (ν n)] {L : Measure D} [IsFiniteMeasure L]

/-- Dominated integral convergence under finite-measure weak convergence, as used in
Example 1.10.11 (p. 62). Nonnegative dominating masses converge to a finite limit mass;
properness is derived eventually, so early infinite dominating masses are allowed. -/
theorem tendsto_integral_of_finite_weak_abs_le
    (hν : ∀ h : D →ᵇ ℝ, Tendsto (fun n => ∫ x, h x ∂ν n) atTop (𝓝 (∫ x, h x ∂L)))
    {f g : D → ℝ} (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, |f x| ≤ g x)
    (hmean : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g x) ∂ν n) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂L)))
    (hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂L ≠ ⊤) :
    Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂L)) := by
  have hg0 : ∀ x, 0 ≤ g x := fun x => (abs_nonneg _).trans (hfg x)
  obtain ⟨hgLi, -, he⟩ := finite_weighted_properness_of_tendsto_lintegral
    hg.measurable hg0 hmean hfin
  have hgi : ∀ᶠ n in atTop, Integrable g (ν n) := he.mono fun _ hn => hn.1
  have hev : ∀ᶠ n in atTop, ∫⁻ x, ENNReal.ofReal (g x) ∂ν n ≠ ⊤ :=
    (hmean.eventually (gt_mem_nhds hfin.lt_top)).mono fun _ hn => hn.ne
  have hgR : Tendsto (fun n => ∫ x, g x ∂ν n) atTop (𝓝 (∫ x, g x ∂L)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hg.measurable.aestronglyMeasurable]
    refine ((ENNReal.tendsto_toReal hfin).comp hmean).congr' ?_
    filter_upwards [hev] with n hn
    rw [Function.comp_apply, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0)
      hg.measurable.aestronglyMeasurable]
  let gM : ℕ → D → ℝ := fun M x => min (g x) M
  let fM : ℕ → D → ℝ := fun M x => max (min (f x) M) (-(M : ℝ))
  have hgMm : ∀ M, Measurable (gM M) := fun _ => hg.measurable.min measurable_const
  have hfMm : ∀ M, Measurable (fM M) := fun _ =>
    (hf.measurable.min measurable_const).max measurable_const
  have hgMb : ∀ M x, |gM M x| ≤ M := fun M x => by
    rw [abs_of_nonneg (le_min (hg0 x) (Nat.cast_nonneg M))]
    exact min_le_right _ _
  have hfMb : ∀ M x, |fM M x| ≤ M := fun M x => by
    rw [abs_le]
    exact ⟨le_max_right _ _, max_le (min_le_right _ _)
      (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])⟩
  have hdiff : ∀ M x, |f x - fM M x| ≤ g x - gM M x := fun M x =>
    abs_sub_clamp_le_sub_min (hfg x) (Nat.cast_nonneg M)
  have htail : Tendsto (fun M : ℕ => ∫ x, (g x - gM M x) ∂L) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := L)
      (F := fun M x => g x - gM M x) (f := fun _ => (0 : ℝ)) g
      (fun M => (hg.measurable.sub (hgMm M)).aestronglyMeasurable) hgLi
      (fun M => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
        linarith [le_min (hg0 x) (Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
      (ae_of_all _ fun x => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈g x⌉₊] with M hM
        show 0 = g x - min (g x) M
        rw [min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hM)), sub_self])
    simpa only [integral_zero] using h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := (htail.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
  have hfi : Integrable f L := hgLi.mono' hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hfg x)
  have hfMi (ρ : Measure D) [IsFiniteMeasure ρ] : Integrable (fM M) ρ :=
    Integrable.of_bound (hfMm M).aestronglyMeasurable M
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hfMb M x)
  have hgMi (ρ : Measure D) [IsFiniteMeasure ρ] : Integrable (gM M) ρ :=
    Integrable.of_bound (hgMm M).aestronglyMeasurable M
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hgMb M x)
  have h1 := finite_bounded_test_limit hν
    ((hf.min continuous_const).max continuous_const) (hfMb M)
  have h2 := finite_bounded_test_limit hν (hg.min continuous_const) (hgMb M)
  have h3 := hgR.sub h2
  filter_upwards [hgi, Metric.tendsto_nhds.mp h1 (ε / 4) (by positivity),
    Metric.tendsto_nhds.mp h3 (ε / 4) (by positivity)] with n hgn hn1 hn3
  have hfn : Integrable f (ν n) := hgn.mono' hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hfg x)
  have e1 : |∫ x, f x ∂ν n - ∫ x, fM M x ∂ν n| ≤
      ∫ x, g x ∂ν n - ∫ x, gM M x ∂ν n := by
    rw [← integral_sub hfn (hfMi (ν n)), ← integral_sub hgn (hgMi (ν n))]
    exact abs_integral_le_integral_abs.trans (integral_mono (hfn.sub (hfMi (ν n))).abs
      (hgn.sub (hgMi (ν n))) (fun x => hdiff M x))
  have e3 : |∫ x, fM M x ∂L - ∫ x, f x ∂L| ≤ ∫ x, (g x - gM M x) ∂L := by
    rw [← integral_sub (hfMi L) hfi]
    refine abs_integral_le_integral_abs.trans (integral_mono ((hfMi L).sub hfi).abs
      (hgLi.sub (hgMi L)) fun x => ?_)
    rw [abs_sub_comm]
    exact hdiff M x
  have e2 : ∫ x, (g x - gM M x) ∂L = ∫ x, g x ∂L - ∫ x, gM M x ∂L :=
    integral_sub hgLi (hgMi L)
  rw [Real.dist_eq] at hn1 hn3 ⊢
  rw [e2] at hM e3
  have hn3' := (abs_lt.mp hn3).2
  calc |∫ x, f x ∂ν n - ∫ x, f x ∂L|
      ≤ |∫ x, f x ∂ν n - ∫ x, fM M x ∂ν n| +
        |∫ x, fM M x ∂ν n - ∫ x, fM M x ∂L| + |∫ x, fM M x ∂L - ∫ x, f x ∂L| := by
          have h := abs_add_three (∫ x, f x ∂ν n - ∫ x, fM M x ∂ν n)
            (∫ x, fM M x ∂ν n - ∫ x, fM M x ∂L) (∫ x, fM M x ∂L - ∫ x, f x ∂L)
          ring_nf at h ⊢
          linarith
    _ < ε := by linarith

/-- Example 1.10.11 (p. 62) for finite, possibly nonprobability input AND limit measures.
The actual weighted measures converge on every bounded continuous test. Nonnegative g
is allowed; neither a positive mass nor an inhabited domain nor early finite g-masses is
assumed. Properness of the weighted measures is supplied by the properness theorem above. -/
theorem tendsto_integral_withDensity_of_finite_weak
    (hν : ∀ h : D →ᵇ ℝ, Tendsto (fun n => ∫ x, h x ∂ν n) atTop (𝓝 (∫ x, h x ∂L)))
    {g : D → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hmean : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g x) ∂ν n) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂L)))
    (hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂L ≠ ⊤) (h : D →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, h x ∂(ν n).withDensity (fun x => ENNReal.ofReal (g x))) atTop
      (𝓝 (∫ x, h x ∂L.withDensity (fun x => ENNReal.ofReal (g x)))) := by
  have hwd (ρ : Measure D) :
      (∫ x, h x ∂ρ.withDensity (fun x => ENNReal.ofReal (g x))) = ∫ x, g x * h x ∂ρ := by
    rw [integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hg0 _)]
  simp only [hwd]
  let C : ℝ := ‖h‖ + 1
  have hC : 0 ≤ C := by positivity
  apply tendsto_integral_of_finite_weak_abs_le hν (hg.mul h.continuous)
    (continuous_const.mul hg) (g := fun x => C * g x)
  · intro x
    simp only [Pi.mul_apply]
    rw [abs_mul, abs_of_nonneg (hg0 x), mul_comm]
    exact mul_le_mul_of_nonneg_right ((by
      rw [← Real.norm_eq_abs]
      exact h.norm_coe_le_norm x : |h x| ≤ ‖h‖).trans (by dsimp [C]; linarith)) (hg0 x)
  · simp only [ENNReal.ofReal_mul hC]
    simp_rw [lintegral_const_mul _ hg.measurable.ennreal_ofReal]
    exact ENNReal.Tendsto.const_mul hmean (Or.inr ENNReal.ofReal_ne_top)
  · simp only [ENNReal.ofReal_mul hC]
    rw [lintegral_const_mul _ hg.measurable.ennreal_ofReal]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin

end FiniteWeak

end EmpiricalProcess
