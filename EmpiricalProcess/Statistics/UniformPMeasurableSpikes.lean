/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniformPMeasurableDonsker
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableModels
import EmpiricalProcess.Weak.UlamTight

/-!
# A genuinely non-pointwise measurable uniform Donsker class

The nonzero common-component singleton class instantiates the genuine
P-measurable Theorem 2.8.3 (van der Vaart and Wellner (2023), p. 262).
Finite sampled labels and an absent-label option certify the ACTUAL
localized differences and squared pairs. The literal finite-sample spikes
are retained, and the Gaussian limit has positive variance.
-/

namespace EmpiricalProcess.UniformPMeasurableSpikes

open MeasureTheory ProbabilityTheory Set Filter Topology
open SingletonSpikes PositiveSpikes
open scoped ENNReal NNReal

private noncomputable def optionSpike {n : ℕ} (j : Option (Fin n))
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  j.elim 0 (fun j => if x i = x j then 1 else 0)

private theorem measurable_optionSpike {n : ℕ} (j : Option (Fin n)) (i : Fin n) :
    Measurable fun x : Fin n → ℝ => optionSpike j x i := by
  cases j with
  | none => exact measurable_const
  | some j =>
    change Measurable fun x : Fin n → ℝ => if x i = x j then (1 : ℝ) else 0
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i)
      (measurable_pi_apply j)) measurable_const measurable_const

private theorem spike_option_exists {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    ∃ j : Option (Fin n), ∀ i, spike a (x i) = optionSpike j x i := by
  classical
  by_cases ha : ∃ j, x j = a
  · obtain ⟨j, hj⟩ := ha
    refine ⟨some j, fun i => ?_⟩
    by_cases h : x i = x j
    · simp [optionSpike, spike, ← hj, h]
    · simp [optionSpike, spike, ← hj, h]
  · refine ⟨none, fun i => ?_⟩
    have hi : x i ≠ a := fun h => ha ⟨i, h⟩
    simp [optionSpike, spike, hi]

private theorem option_spike_exists {n : ℕ} (x : Fin n → ℝ) (j : Option (Fin n)) :
    ∃ a : ℝ, ∀ i, optionSpike j x i = spike a (x i) := by
  classical
  cases j with
  | some j =>
    refine ⟨x j, fun i => ?_⟩
    by_cases h : x i = x j
    · simp [optionSpike, spike, h]
    · simp [optionSpike, spike, h]
  | none =>
    have hex : ∃ a : ℝ, a ∉ range x := by
      by_contra! h
      have he : range x = univ := eq_univ_of_forall h
      have hf := finite_range x
      rw [he] at hf
      exact infinite_univ hf
    obtain ⟨a, ha⟩ := hex
    refine ⟨a, fun i => ?_⟩
    have hi : x i ≠ a := fun h => ha ⟨i, h⟩
    simp [optionSpike, spike, hi]

private noncomputable def twoSpikeClass (q : ℝ × ℝ → ℝ) : Set (ℝ → ℝ) :=
  range fun p : ℝ × ℝ => fun x => q (spike p.1 x, spike p.2 x)

private theorem coefficient_sup_twoSpike (q : ℝ × ℝ → ℝ) (n : ℕ)
    (e : Fin n → ℝ) (x : Fin n → ℝ) :
    (⨆ f ∈ twoSpikeClass q, ‖∑ i, e i * f (x i)‖ₑ) =
      ⨆ j : Option (Fin n), ⨆ k : Option (Fin n),
        ‖∑ i, e i * q (optionSpike j x i, optionSpike k x i)‖ₑ := by
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup_le fun j => iSup_le fun k => ?_)
  · obtain ⟨p, rfl⟩ := hf
    obtain ⟨j, hj⟩ := spike_option_exists x p.1
    obtain ⟨k, hk⟩ := spike_option_exists x p.2
    simp_rw [hj, hk]
    exact le_iSup_of_le j (le_iSup_of_le k le_rfl)
  · obtain ⟨a, ha⟩ := option_spike_exists x j
    obtain ⟨b, hb⟩ := option_spike_exists x k
    simp_rw [ha, hb]
    exact le_iSup₂_of_le (fun x => q (spike a x, spike b x)) ⟨(a, b), rfl⟩ le_rfl

private theorem isPMeasurableClass_twoSpike (P : Measure ℝ) {q : ℝ × ℝ → ℝ}
    (hq : Measurable q) : IsPMeasurableClass P (twoSpikeClass q) := by
  refine ⟨?_, fun n e => ?_⟩
  · rintro f ⟨p, rfl⟩
    exact hq.comp (((isPMeasurableClass_spikes P).1 _ ⟨p.1, rfl⟩).prodMk
      ((isPMeasurableClass_spikes P).1 _ ⟨p.2, rfl⟩))
  have hm : ∀ j k : Option (Fin n), Measurable fun x : Fin n → ℝ =>
      ‖∑ i, e i * q (optionSpike j x i, optionSpike k x i)‖ₑ := by
    intro j k
    exact (Finset.measurable_sum _ fun i _ => (hq.comp
      ((measurable_optionSpike j i).prodMk (measurable_optionSpike k i))).const_mul _).eNorm
  simp_rw [coefficient_sup_twoSpike]
  exact (Measurable.iSup fun j => Measurable.iSup fun k => hm j k).aemeasurable

private theorem positive_difference (a b : ℝ) :
    positiveSpike a - positiveSpike b = fun x => (spike a x - spike b x) / 2 := by
  funext x
  simp only [Pi.sub_apply, positiveSpike]
  ring

private theorem norm_spike_difference_zero (a b : ℝ) :
    eLpNorm (fun x => (spike a x - spike b x) / 2) 2 uniformLaw = 0 := by
  have he : (fun x => (spike a x - spike b x) / 2) =ᵐ[uniformLaw] (0 : ℝ → ℝ) := by
    filter_upwards [uniformLaw.ae_ne a, uniformLaw.ae_ne b] with x ha hb
    simp [spike, ha, hb]
  rw [eLpNorm_congr_ae he, eLpNorm_zero]

private theorem closeDiffs_positiveSpikes_eq {δ : ℝ} (hδ : 0 < δ) :
    closeDiffs uniformLaw positiveSpikes δ = twoSpikeClass (fun p => (p.1 - p.2) / 2) := by
  ext h
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨a, ha⟩ := hp.1
    obtain ⟨b, hb⟩ := hp.2.1
    exact ⟨(a, b), by simpa only [ha, hb] using (positive_difference a b).symm⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨(positiveSpike a, positiveSpike b), ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ?_⟩,
      positive_difference a b⟩
    rw [positive_difference, norm_spike_difference_zero]
    exact ENNReal.ofReal_pos.2 hδ

/-- The ACTUAL raw-L2-localized difference P-measurability hypothesis in
Theorem 2.8.3 (van der Vaart and Wellner (2023), p. 262), discharged for
the positive common-component singleton class by finite options, including
an absent sampled label. No generic subset or translation closure is used. -/
theorem isPMeasurableClass_closeDiffs_positiveSpikes {δ : ℝ} (hδ : 0 < δ) :
    IsPMeasurableClass uniformLaw (closeDiffs uniformLaw positiveSpikes δ) := by
  rw [closeDiffs_positiveSpikes_eq hδ]
  exact isPMeasurableClass_twoSpike _ ((measurable_fst.sub measurable_snd).div_const 2)

private theorem pairSquares_positiveSpikes_eq :
    image2 (fun f g x => (f x - g x) ^ 2) positiveSpikes positiveSpikes =
      twoSpikeClass (fun p => ((p.1 - p.2) / 2) ^ 2) := by
  ext h
  constructor
  · rintro ⟨f, ⟨a, rfl⟩, g, ⟨b, rfl⟩, rfl⟩
    refine ⟨(a, b), ?_⟩
    funext x
    change ((spike a x - spike b x) / 2) ^ 2 = (positiveSpike a x - positiveSpike b x) ^ 2
    exact congrArg (fun v : ℝ => v ^ 2) (congrFun (positive_difference a b) x).symm
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨positiveSpike a, ⟨a, rfl⟩, positiveSpike b, ⟨b, rfl⟩, ?_⟩
    funext x
    change (positiveSpike a x - positiveSpike b x) ^ 2 = ((spike a x - spike b x) / 2) ^ 2
    exact congrArg (fun v : ℝ => v ^ 2) (congrFun (positive_difference a b) x)

/-- The separate GLOBAL squared-PAIR P-measurability hypothesis of
Theorem 2.8.3 (van der Vaart and Wellner (2023), p. 262), verified directly
for the non-pointwise measurable positive common-component singleton class. -/
theorem isPMeasurableClass_pairSquares_positiveSpikes (P : Measure ℝ) :
    IsPMeasurableClass P
      (image2 (fun f g x => (f x - g x) ^ 2) positiveSpikes positiveSpikes) := by
  rw [pairSquares_positiveSpikes_eq]
  exact isPMeasurableClass_twoSpike _
    (((measurable_fst.sub measurable_snd).div_const 2).pow_const 2)

end EmpiricalProcess.UniformPMeasurableSpikes
