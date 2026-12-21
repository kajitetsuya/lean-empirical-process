/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ConditionalWeakConvergence
import EmpiricalProcess.Weak.Metrization

/-!
# Mapping random laws in outer probability

A conditional extension of van der Vaart and Wellner (2023), Theorem 1.3.6,
p. 19, using the bounded Lipschitz distance of §§1.12–1.13, pp. 72, 76.
The tolerance is deterministic. Neither the random measures nor their distances
need be measurable functions of the outer sample.
-/

namespace EmpiricalProcess
open MeasureTheory Filter Topology Set

variable {D E : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
  [PseudoMetricSpace E] [MeasurableSpace E] {L : Measure D} [IsProbabilityMeasure L]

omit [IsProbabilityMeasure L] in
/-- Deterministic transfer criterion for conditional convergence (VW 2023,
§1.13, p. 76). Sequential continuity at the limit suffices even for nets.
The conclusion concerns the BL supremum. To interpret the outputs as laws,
use a transform preserving probability. -/
theorem CondWeakConvOuterProb.transform {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Filter ι} {κ : ι → Ω → Measure D} [∀ i ω, IsProbabilityMeasure (κ i ω)]
    (h : CondWeakConvOuterProb μ κ l L) (T : Measure D → Measure E)
    (hc : ∀ ν : ℕ → Measure D, (∀ n, IsProbabilityMeasure (ν n)) →
      Tendsto (fun n => dBL (ν n) L) atTop (𝓝 0) →
        Tendsto (fun n => dBL (T (ν n)) (T L)) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ (fun i ω => T (κ i ω)) l (T L) := by
  rw [condWeakConvOuterProb_iff] at h ⊢
  intro ε hε
  have ht : ∃ δ : ℝ, 0 < δ ∧ ∀ ν : Measure D, IsProbabilityMeasure ν →
      dBL ν L ≤ δ → dBL (T ν) (T L) ≤ ε := by
    by_contra! hn
    choose ν hp hs hb using fun n : ℕ => hn (1 / ((n : ℝ) + 1)) (by positivity)
    have hh := hc ν hp (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dBL_nonneg _ _) hs)
    obtain ⟨n,hn'⟩ := (hh.eventually (gt_mem_nhds hε)).exists
    exact (hb n).not_ge (le_of_lt hn')
  obtain ⟨δ,hd,hδ⟩ := ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hd)
    (fun _ => bot_le) fun i => measure_mono fun ω hw => ?_
  exact lt_of_not_ge fun he => (not_lt_of_ge (hδ _ (by infer_instance) he)) hw

variable [OpensMeasurableSpace D] [OpensMeasurableSpace E]

/-- VW (2023), Theorems 1.3.6, p. 19 and 1.12.4, p. 72 for image laws.
Only the image limit needs a separable support. -/
theorem tendsto_dBL_map_of_ae_continuousAt {ι : Type*} {l : Filter ι}
    {ν : ι → Measure D} [∀ i, IsProbabilityMeasure (ν i)]
    (h : Tendsto (fun i => dBL (ν i) L) l (𝓝 0)) {g : D → E}
    (hm : Measurable g) (hg : ∀ᵐ x ∂L, ContinuousAt g x)
    {S : Set E} (hs : TopologicalSpace.IsSeparable S) (hS : L.map g Sᶜ = 0) :
    Tendsto (fun i => dBL ((ν i).map g) (L.map g)) l (𝓝 0) := by
  have hw : WeakConv (Ω := fun _ => D) ν (fun _ => id) l L := by
    apply weakConv_of_tendsto_supBL1
    exact h.congr fun i => (supBL1_id_eq_dBL ν L i).symm
  have : IsProbabilityMeasure (L.map g) := ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  refine ((hw.map_of_ae_continuousAt hg hm.aemeasurable).tendsto_supBL1 hs hS).congr ?_
  intro i
  unfold supBL1 dBL
  congr 1
  funext f
  have hf : Measurable (f : E → ℝ) := (BL1.toBCF f.2).continuous.measurable
  rw [integral_map (μ := ν i) hm.aemeasurable hf.aestronglyMeasurable]
  exact congrArg (fun y => |y - ∫ x, (f : E → ℝ) x ∂L.map g|)
    (outerExp_eq_integral (μ := ν i) (T := fun x => (f : E → ℝ) (g x))
      ⟨1, fun x => f.2.1 (g x)⟩ (hf.comp hm))

/-- Continuous mapping for random laws in outer probability (VW 2023,
Theorem 1.3.6, p. 19 and §1.13, p. 76). Continuity is required only
almost everywhere under the limit. -/
theorem CondWeakConvOuterProb.map_of_ae_continuousAt {Ω ι : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter ι} {κ : ι → Ω → Measure D}
    [∀ i ω, IsProbabilityMeasure (κ i ω)] (h : CondWeakConvOuterProb μ κ l L)
    {g : D → E} (hm : Measurable g) (hg : ∀ᵐ x ∂L, ContinuousAt g x)
    {S : Set E} (hs : TopologicalSpace.IsSeparable S) (hS : L.map g Sᶜ = 0) :
    CondWeakConvOuterProb μ (fun i ω => (κ i ω).map g) l (L.map g) :=
  h.transform (fun ν => ν.map g) fun ν _hp ht =>
    tendsto_dBL_map_of_ae_continuousAt (ν := ν) ht hm hg hs hS

end EmpiricalProcess
