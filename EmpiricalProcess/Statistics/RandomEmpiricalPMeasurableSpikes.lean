/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableLocal
import EmpiricalProcess.VC.Examples
import EmpiricalProcess.VC.Hulls

/-!
# Singleton spikes: P-measurable without countable pointwise approximants

At a finite sample, a singleton absent from the sample contributes zero; all other spike
values occur at one of the finitely many sampled locations. This proves P-measurability for
every real law, even with ties. The class is not pointwise measurable. Under the atomless
uniform law every population L₂ norm is zero, while the literal empirical supremum retains
the sample spikes. No essential-supremum replacement is used.
This is a nonvacuity example for Lemma 3.13.13 (van der Vaart and Wellner (2023), p. 574),
separating Definition 2.3.3 (p. 173) from the sufficient pointwise condition of Example 2.3.4
(p. 174).
-/

namespace EmpiricalProcess.SingletonSpikes

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- A single-point function in the nonvacuity model for Lemma 3.13.13 (p. 574). -/
noncomputable def spike (a : ℝ) : ℝ → ℝ := ({a} : Set ℝ).indicator 1

/-- The non-pointwise class used for Lemma 3.13.13 (p. 574) nonvacuity. -/
noncomputable def spikes : Set (ℝ → ℝ) := range spike

private theorem measurable_spike (a : ℝ) : Measurable (spike a) :=
  measurable_const.indicator (measurableSet_singleton a)

private theorem abs_spike_le_one (a x : ℝ) : |spike a x| ≤ 1 := by
  by_cases hx : x = a <;> simp [spike, hx]

/-- The Definition 2.3.3 (p. 173) coefficient supremum in this model is a finite supremum
over sampled locations, including when
sample points coincide. The empty sample gives zero on both sides. -/
theorem coefficient_sup_eq (n : ℕ) (e : Fin n → ℝ) (x : Fin n → ℝ) :
    (⨆ f ∈ spikes, ‖∑ i, e i * f (x i)‖ₑ) =
      ⨆ j : Fin n, ‖∑ i, if x i = x j then e i else 0‖ₑ := by
  classical
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup_le fun j => ?_)
  · obtain ⟨a, rfl⟩ := hf
    by_cases ha : ∃ j, x j = a
    · obtain ⟨j, hj⟩ := ha
      simpa only [spike, indicator_apply, mem_singleton_iff, Pi.one_apply, mul_ite,
        mul_one, mul_zero, hj] using
        (le_iSup (fun j : Fin n => ‖∑ i, if x i = x j then e i else 0‖ₑ) j)
    · have he : ∀ i, x i ≠ a := fun i hi => ha ⟨i, hi⟩
      simp only [spike, indicator_apply, mem_singleton_iff, he, ite_false, mul_zero,
        Finset.sum_const_zero, enorm_zero]
      exact zero_le
  · have h := le_iSup₂ (f := fun f (_ : f ∈ spikes) => ‖∑ i, e i * f (x i)‖ₑ)
      (spike (x j)) ⟨x j, rfl⟩
    simpa only [spike, indicator_apply, mem_singleton_iff, Pi.one_apply, mul_ite,
      mul_one, mul_zero] using h

/-- Nonvacuity of Definition 2.3.3 (p. 173) beyond pointwise approximants: singleton spikes
are P-measurable for every real law. -/
theorem isPMeasurableClass_spikes (P : Measure ℝ) : IsPMeasurableClass P spikes := by
  refine ⟨?_, fun n e => ?_⟩
  · rintro f ⟨a, rfl⟩
    exact measurable_spike a
  have hm : Measurable fun x : Fin n → ℝ =>
      ⨆ j : Fin n, ‖∑ i, if x i = x j then e i else 0‖ₑ := by
    refine Measurable.iSup fun j => (Finset.measurable_sum _ fun i _ => ?_).eNorm
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i)
      (measurable_pi_apply j)) measurable_const measurable_const
  simpa only [coefficient_sup_eq] using hm.aemeasurable

private theorem spike_injective : Function.Injective spike := by
  intro a b h
  by_contra hab
  have he := congrFun h a
  norm_num [spike, hab] at he

/-- This model does not satisfy Example 2.3.4's sufficient condition (p. 174): no countable
subclass can approximate every spike pointwise. In fact, pointwise
approximation of the spike at `a` forces that very spike to belong to the subclass. -/
theorem not_isPointwiseMeasurable_spikes : ¬ IsPointwiseMeasurable spikes := by
  rintro ⟨_, G, hG, hGc, happ⟩
  have hall : ∀ a : ℝ, spike a ∈ G := by
    intro a
    obtain ⟨g, hg, hlim⟩ := happ (spike a) ⟨a, rfl⟩
    have h : Tendsto (fun m => g m a) atTop (𝓝 1) := by
      simpa only [spike, indicator_of_mem (mem_singleton a), Pi.one_apply] using hlim a
    obtain ⟨m, hm⟩ := (h.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
    obtain ⟨b, hb⟩ := hG (hg m)
    rw [← hb] at hm
    by_cases hab : a = b
    · have he : spike a = g m := by simpa only [hab] using hb
      rw [he]
      exact hg m
    · norm_num [spike, hab] at hm
  have hc : (spike ⁻¹' G).Countable := hGc.preimage spike_injective
  have he : spike ⁻¹' G = univ := eq_univ_of_forall hall
  exact not_countable_univ (he ▸ hc)

/-- The squared-class auxiliary condition used for Lemma 3.13.13 (p. 574) is discharged:
squaring leaves the model class unchanged. -/
theorem sqImage_spikes : (fun f x => f x ^ 2) '' spikes = spikes := by
  have he (a : ℝ) : (fun x => spike a x ^ 2) = spike a := by
    funext x
    by_cases hx : x = a <;> simp [spike, hx]
  ext f
  constructor
  · rintro ⟨g, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (he a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨spike a, ⟨a, rfl⟩, he a⟩

private theorem isVCClass_singletonSets : IsVCClass (range fun a : ℝ => ({a} : Set ℝ)) := by
  have hi : IsVCClass (range (Iic : ℝ → Set ℝ)) := isVCClass_Iic
  have hn := hi.preimage (fun x : ℝ => -x)
  refine (hi.inter hn).mono ?_
  rintro S ⟨a, rfl⟩
  refine ⟨Iic a, ⟨a, rfl⟩, (fun x : ℝ => -x) ⁻¹' Iic (-a),
    ⟨Iic (-a), ⟨-a, rfl⟩, rfl⟩, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_Iic, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 (by linarith)
  · intro h
    subst x
    exact ⟨le_rfl, le_rfl⟩

/-- The elementary VC-subgraph property supplies the entropy condition in this nonvacuity
model for Lemma 3.13.13 (p. 574). -/
theorem isVCSubgraph_spikes : IsVCSubgraph spikes := by
  have h := isVCSubgraph_indicatorClass isVCClass_singletonSets
  have he : indicatorClass (range fun a : ℝ => ({a} : Set ℝ)) = spikes := by
    ext f
    simp only [indicatorClass, mem_image, mem_range, spikes]
    constructor
    · rintro ⟨S, ⟨a, rfl⟩, h⟩
      exact ⟨a, h⟩
    · rintro ⟨a, h⟩
      exact ⟨{a}, ⟨a, rfl⟩, h⟩
  rwa [he] at h

/-- The population-radius assumption of Lemma 3.13.13 (p. 574) holds identically for this
model under any atomless law. -/
theorem eLpNorm_spike_eq_zero (P : Measure ℝ) [NullSingletonClass P] (a : ℝ) :
    eLpNorm (spike a) 2 P = 0 := by
  have he : spike a =ᵐ[P] (0 : ℝ → ℝ) := by
    filter_upwards [P.ae_ne a] with x hx
    simp [spike, hx]
  rw [eLpNorm_congr_ae he]
  simp

/-- The Lemma 3.13.13 (p. 574) uniform-entropy hypothesis is discharged for this model,
using the library packing/`ψ₂⁻¹` integral. -/
theorem tendsto_uniformEntropyIntegral_spikes {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => uniformEntropyIntegral spikes (fun _ => (1 : ℝ)) (δ n)) atTop (𝓝 0) :=
  (tendsto_uniformEntropyIntegral_of_isVCClass isVCSubgraph_spikes
    (fun f hf => (isPMeasurableClass_spikes (0 : Measure ℝ)).1 f hf) measurable_const
    (by rintro f ⟨a, rfl⟩ x; exact abs_spike_le_one a x)).comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hδ⟩)

/-- The atomless uniform law in the Lemma 3.13.13 (p. 574) nonvacuity model. -/
noncomputable def uniformLaw : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- Probability structure of the uniform-law Lemma 3.13.13 (p. 574) example. -/
instance isProbabilityMeasure_uniformLaw : IsProbabilityMeasure uniformLaw := by
  refine ⟨?_⟩
  norm_num [uniformLaw, Measure.restrict_apply, Real.volume_Icc]

/-- Atomlessness of the uniform-law Lemma 3.13.13 (p. 574) example. -/
instance nullSingletonClass_uniformLaw : NullSingletonClass uniformLaw :=
  inferInstanceAs (NullSingletonClass (volume.restrict (Icc (0 : ℝ) 1)))

private theorem integral_spike_eq_zero (a : ℝ) : ∫ x, spike a x ∂uniformLaw = 0 := by
  have he : spike a =ᵐ[uniformLaw] (0 : ℝ → ℝ) := by
    filter_upwards [uniformLaw.ae_ne a] with x hx
    simp [spike, hx]
  rw [integral_congr_ae he]
  simp only [Pi.zero_apply, integral_zero]

/-- In this Lemma 3.13.13 (p. 574) model the literal empirical supremum is positive at
every nonempty sample, although every
fixed spike vanishes almost surely under the population law. -/
theorem empiricalSup_lower {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    ENNReal.ofReal ((Real.sqrt n)⁻¹) ≤ empProcSup uniformLaw spikes y := by
  let j : Fin n := ⟨0, hn⟩
  let a := y j
  have h0 : ∀ i : Fin n, 0 ≤ spike a (y i) := fun i => indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 : (1 : ℝ) ≤ ∑ i, spike a (y i) := by
    have h := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => h0 i)
      (Finset.mem_univ j)
    simpa only [a, spike, indicator_of_mem (mem_singleton (y j)), Pi.one_apply] using h
  have he : empProc uniformLaw (spike a) y = (Real.sqrt n)⁻¹ * ∑ i, spike a (y i) := by
    simp only [empProc, integral_spike_eq_zero, sub_zero]
  have hs0 : 0 ≤ (Real.sqrt n)⁻¹ * ∑ i, spike a (y i) :=
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Finset.sum_nonneg fun i _ => h0 i)
  have hs : (Real.sqrt n)⁻¹ ≤ |empProc uniformLaw (spike a) y| := by
    rw [he, abs_of_nonneg hs0]
    have h := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Real.sqrt_nonneg (n : ℝ)))
    simpa only [mul_one] using h
  exact (ENNReal.ofReal_le_ofReal hs).trans
    (le_iSup₂ (f := fun f (_ : f ∈ spikes) => ENNReal.ofReal |empProc uniformLaw f y|)
      (spike a) ⟨a, rfl⟩)

/-- Lemma 3.13.13 (van der Vaart and Wellner (2023), p. 574), instantiated on the spike
class without countable pointwise approximants, with every population, entropy and Lindeberg
condition discharged. -/
theorem tendsto_measure_sup_empProc_spikes {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => canonLaw uniformLaw {ω | ∃ f ∈ spikes,
      x < |empProc uniformLaw f (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0) := by
  have hsq : IsPMeasurableClass uniformLaw ((fun f z => f z ^ 2) '' spikes) := by
    rw [sqImage_spikes]
    exact isPMeasurableClass_spikes uniformLaw
  have hr : (⨆ f ∈ spikes, eLpNorm f 2 uniformLaw) = 0 := by
    refine le_antisymm (iSup₂_le fun f hf => ?_) bot_le
    obtain ⟨a, rfl⟩ := hf
    rw [eLpNorm_spike_eq_zero]
  refine tendsto_measure_sup_empProc_of_pMeasurable_uniformEntropy uniformLaw
    (canonLaw uniformLaw) measurable_canonSample (iIndepFun_canonSample uniformLaw)
    (map_canonSample uniformLaw) (D := fun _ => spikes) (G := fun _ => spikes)
    (F := fun _ _ => 1) (fun _ => subset_rfl)
    (fun _ => isPMeasurableClass_spikes uniformLaw)
    (fun _ => (isPMeasurableClass_spikes uniformLaw).1) (fun _ => hsq)
    (fun _ => measurable_const) (fun _ _ => zero_le_one)
    (by rintro n f ⟨a, rfl⟩ z; exact abs_spike_le_one a z) (C := 1) ?_ ?_ ?_ ?_ hx
  · intro n
    rw [RandomEmpirical.eLpNorm_one_two_eq_one]
    norm_num
  · intro ε hε
    exact RandomEmpirical.tendsto_lindeberg_of_le (G := fun _ => (1 : ℝ))
      measurable_const (by simp) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hε
  · intro δ hδ hlim
    exact tendsto_uniformEntropyIntegral_spikes hδ hlim
  · simpa only [hr] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

/-- A fully discharged non-pointwise-measurable instance of Lemma 3.13.13 (van der Vaart
and Wellner (2023), p. 574), P-measurable
case. Both required classes are P-measurable, each fixed L₂ norm is zero, the actual
supremum converges in outer probability, and its finite-sample spikes are retained. -/
theorem nonpointwise_spikes_example :
    ¬ IsPointwiseMeasurable spikes ∧ IsPMeasurableClass uniformLaw spikes ∧
      IsPMeasurableClass uniformLaw ((fun f z => f z ^ 2) '' spikes) ∧
      (∀ a : ℝ, eLpNorm (spike a) 2 uniformLaw = 0) ∧
      (∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw uniformLaw {ω | ∃ f ∈ spikes,
        x < |empProc uniformLaw f (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0)) ∧
      ∀ (n : ℕ) (_hn : 0 < n) (y : Fin n → ℝ),
        ENNReal.ofReal ((Real.sqrt n)⁻¹) ≤ empProcSup uniformLaw spikes y := by
  refine ⟨not_isPointwiseMeasurable_spikes, isPMeasurableClass_spikes uniformLaw, ?_,
    eLpNorm_spike_eq_zero uniformLaw, fun _ hx => tendsto_measure_sup_empProc_spikes hx,
    fun _ hn y => empiricalSup_lower hn y⟩
  rw [sqImage_spikes]
  exact isPMeasurableClass_spikes uniformLaw

end EmpiricalProcess.SingletonSpikes
