/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.MultiplierJointStar
import EmpiricalProcess.Bootstrap.MultiplierJointStarLimsup
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableSpikes
import EmpiricalProcess.Bootstrap.InProbability
import EmpiricalProcess.Bootstrap.Mixture
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Raw singleton-spike clients for joint-star multiplier bounds

Van der Vaart and Wellner (2023), Lemma 2.9.8 and Corollary 2.9.9,
pp. 274–275, with the canonical data and arbitrary multiplier space of p. 267.
The original uncountable spike class is retained. The measurable majorant is
in data and multipliers jointly BEFORE integrating multipliers. No essential
supremum of the individual class members replaces the raw sample supremum.
-/

namespace EmpiricalProcess.JointStarModel

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal NNReal
open SingletonSpikes

/-- The atomless probability law uniform on [-1/2,1/2]. -/
noncomputable def dataLaw : Measure ℝ := volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))

/-- Probability structure of the actual centered uniform data law. -/
instance isProbabilityMeasure_dataLaw : IsProbabilityMeasure dataLaw := by
  refine ⟨?_⟩
  norm_num [dataLaw, Measure.restrict_apply, Real.volume_Icc]

/-- The actual data law has no atoms. -/
instance nullSingletonClass_dataLaw : NullSingletonClass dataLaw :=
  inferInstanceAs (NullSingletonClass (volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))))

/-- A bounded continuous common component, equal to x under the data law. -/
noncomputable def common (x : ℝ) : ℝ := max (-1 / 2) (min (1 / 2) x)

private theorem continuous_common : Continuous common :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem common_bounds (x : ℝ) : -1 / 2 ≤ common x ∧ common x ≤ 1 / 2 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private theorem abs_common_le (x : ℝ) : |common x| ≤ 1 / 2 := by
  obtain ⟨hl, hu⟩ := common_bounds x
  rw [abs_le]
  constructor <;> linarith

private theorem common_eq_self_ae : common =ᵐ[dataLaw] (fun x : ℝ ↦ x) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  unfold common
  rw [min_eq_right hx.2, max_eq_right hx.1]

private theorem integrable_common : Integrable common dataLaw :=
  Integrable.of_bound continuous_common.measurable.aestronglyMeasurable (1 / 2)
    (ae_of_all _ abs_common_le)

private theorem integral_common : ∫ x, common x ∂dataLaw = 0 := by
  rw [integral_congr_ae common_eq_self_ae]
  change (∫ x in Icc (-1 / 2 : ℝ) (1 / 2), x) = 0
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num), integral_id]
  norm_num

/-- The primitive asymmetric Fin5 multiplier: -2 once and +1/2 four times. -/
noncomputable def weight (k : Fin 5) : ℝ := if k = 0 then -2 else 1 / 2

/-- The actual variance-one multiplier law, not a reweighted Rademacher law. -/
noncomputable def weightLaw : Measure ℝ := unifLaw weight

/-- Probability structure of the actual asymmetric multiplier law. -/
instance isProbabilityMeasure_weightLaw : IsProbabilityMeasure weightLaw :=
  isProbabilityMeasure_unifLaw weight

/-- The primitive finite index law used to build the arbitrary last-coordinate space. -/
noncomputable def indexLaw : Measure (Fin 5) := unifLaw (id : Fin 5 → Fin 5)

/-- Probability structure of the primitive finite index law. -/
instance isProbabilityMeasure_indexLaw : IsProbabilityMeasure indexLaw :=
  isProbabilityMeasure_unifLaw id

private theorem weight_bound (k : Fin 5) : |weight k| ≤ 2 := by
  unfold weight
  split_ifs <;> norm_num

private theorem ae_weight_bound : ∀ᵐ t ∂weightLaw, |t| ≤ 2 := by
  rw [ae_iff]
  let A : Set ℝ := {t | ¬ |t| ≤ 2}
  have hAm : MeasurableSet A :=
    (measurableSet_le continuous_abs.measurable measurable_const).compl
  have hz : ∀ k : Fin 5, Measure.dirac (weight k) A = 0 := by
    intro k
    rw [Measure.dirac_apply' _ hAm]
    exact ite_eq_right (by exact not_not.mpr (weight_bound k))
  change weightLaw A = 0
  simp only [weightLaw, unifLaw, Measure.smul_apply, Measure.coe_finsetSum,
    Finset.sum_apply, hz, Finset.sum_const_zero, smul_eq_mul, mul_zero]

private theorem integrable_weight_id : Integrable (fun t : ℝ ↦ t) weightLaw :=
  Integrable.of_bound measurable_id.aestronglyMeasurable 2 ae_weight_bound

private theorem integrable_weight_sq : Integrable (fun t : ℝ ↦ t ^ 2) weightLaw := by
  refine Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable 4 ?_
  filter_upwards [ae_weight_bound] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    _ = 4 := by norm_num

/-- Proper moments of the asymmetric variance-one law: mean0, second moment1,
first absolute moment4/5 and the actual bound2. Properness is proved first. -/
theorem weightLaw_moments :
    Integrable (fun t : ℝ ↦ t) weightLaw ∧
      Integrable (fun t : ℝ ↦ t ^ 2) weightLaw ∧
      (∫ t, t ∂weightLaw) = 0 ∧ (∫ t, t ^ 2 ∂weightLaw) = 1 ∧
      (∫ t, |t| ∂weightLaw) = 4 / 5 ∧ (∀ᵐ t ∂weightLaw, |t| ≤ 2) := by
  refine ⟨integrable_weight_id, integrable_weight_sq, ?_, ?_, ?_, ae_weight_bound⟩
  · rw [weightLaw, integral_unifLaw]
    norm_num [weight, Fin.sum_univ_succ, smul_eq_mul]
  · rw [weightLaw, integral_unifLaw]
    norm_num [weight, Fin.sum_univ_succ, smul_eq_mul]
  · rw [weightLaw, integral_unifLaw]
    norm_num [weight, Fin.sum_univ_succ, smul_eq_mul]

private theorem lintegral_weight_enorm : ∫⁻ t : ℝ, ‖t‖ₑ ∂weightLaw = ENNReal.ofReal (4 / 5) := by
  obtain ⟨_, _, _, _, hm, _⟩ := weightLaw_moments
  simp only [Real.eNorm_eq_ofReal_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_weight_id.abs
    (ae_of_all _ abs_nonneg), hm]

/-- The sample-dependent nondegenerate class: a centered clipped component
plus the original singleton spike, with every real label retained. -/
noncomputable def commonSpike (a x : ℝ) : ℝ := common x + spike a x

/-- The uncountable original common-plus-spike class. -/
noncomputable def commonSpikes : Set (ℝ → ℝ) := range commonSpike

private theorem common_sum {n : ℕ} (e : Fin n → ℝ) (x : Fin n → ℝ) (a : ℝ) :
    (∑ i, e i * commonSpike a (x i)) =
      (∑ i, e i * common (x i)) + ∑ i, if x i = a then e i else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i = a <;> simp [commonSpike, spike, hi]
  ring

/-- The ACTUAL finite observed-cluster raw norm, including ties and the
absent-label baseline. It holds for every sample, including the empty row. -/
theorem coefficient_sup_commonSpikes (n : ℕ) (e : Fin n → ℝ) (x : Fin n → ℝ) :
    (⨆ f ∈ commonSpikes, ‖∑ i, e i * f (x i)‖ₑ) =
      ‖∑ i, e i * common (x i)‖ₑ ⊔
        ⨆ j : Fin n, ‖(∑ i, e i * common (x i)) +
          ∑ i, if x i = x j then e i else 0‖ₑ := by
  classical
  refine le_antisymm (iSup₂_le fun f hf ↦ ?_) (sup_le ?_ (iSup_le fun j ↦ ?_))
  · obtain ⟨a, rfl⟩ := hf
    rw [common_sum]
    by_cases ha : ∃ j, x j = a
    · obtain ⟨j, hj⟩ := ha
      rw [← hj]
      exact (le_iSup (fun j : Fin n ↦ ‖(∑ i, e i * common (x i)) +
        ∑ i, if x i = x j then e i else 0‖ₑ) j).trans le_sup_right
    · have hx : ∀ i, x i ≠ a := fun i hi ↦ ha ⟨i, hi⟩
      simpa only [hx, ite_false, Finset.sum_const_zero, add_zero] using
        (le_sup_left : ‖∑ i, e i * common (x i)‖ₑ ≤ _)
  · have hex : ∃ a : ℝ, a ∉ range x := by
      by_contra! h
      have he : range x = univ := eq_univ_of_forall h
      have hf := finite_range x
      rw [he] at hf
      exact infinite_univ hf
    obtain ⟨a, ha⟩ := hex
    have hx : ∀ i, x i ≠ a := fun i hi ↦ ha ⟨i, hi⟩
    have h := le_iSup₂ (f := fun f (_ : f ∈ commonSpikes) ↦
      ‖∑ i, e i * f (x i)‖ₑ) (commonSpike a) ⟨a, rfl⟩
    simpa only [common_sum, hx, ite_false, Finset.sum_const_zero, add_zero] using h
  · have h := le_iSup₂ (f := fun f (_ : f ∈ commonSpikes) ↦
      ‖∑ i, e i * f (x i)‖ₑ) (commonSpike (x j)) ⟨x j, rfl⟩
    simpa only [common_sum] using h

private theorem measurable_common_raw (n : ℕ) : Measurable
    (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ⨆ f ∈ commonSpikes, ‖∑ i, q.2 i * f (q.1 i)‖ₑ) := by
  simp_rw [coefficient_sup_commonSpikes]
  have hm : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∑ i, q.2 i * common (q.1 i)) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i |>.comp measurable_snd).mul
      (continuous_common.measurable.comp (measurable_pi_apply i |>.comp measurable_fst))
  apply hm.eNorm.sup
  apply Measurable.iSup
  intro j
  apply Measurable.eNorm
  refine hm.add (Finset.measurable_sum _ fun i _ ↦ ?_)
  exact Measurable.ite
    (measurableSet_eq_fun (measurable_pi_apply i |>.comp measurable_fst)
      (measurable_pi_apply j |>.comp measurable_fst))
    (measurable_pi_apply i |>.comp measurable_snd) measurable_const

private theorem pure_raw_one (x e : Fin 1 → ℝ) :
    (⨆ f ∈ spikes, ‖∑ i, e i * f (x i)‖ₑ) = ‖e 0‖ₑ := by
  rw [coefficient_sup_eq]
  simp only [Fin.sum_univ_one, iSup_unique,
    show (default : Fin 1) = 0 from Subsingleton.elim _ _, ite_true]

private theorem common_raw_one (x e : Fin 1 → ℝ) :
    (⨆ f ∈ commonSpikes, ‖∑ i, e i * f (x i)‖ₑ) =
      ENNReal.ofReal (common (x 0) + 1) * ‖e 0‖ₑ := by
  rw [coefficient_sup_commonSpikes]
  simp only [Fin.sum_univ_one, iSup_unique,
    show (default : Fin 1) = 0 from Subsingleton.elim _ _, ite_true]
  have h := common_bounds (x 0)
  have hdom : |common (x 0)| ≤ common (x 0) + 1 := by
    rw [abs_le]
    constructor <;> linarith
  have he : e 0 * common (x 0) + e 0 = e 0 * (common (x 0) + 1) := by ring
  rw [he, eNorm_mul, eNorm_mul,
    Real.eNorm_eq_ofReal (by linarith : 0 ≤ common (x 0) + 1)]
  have hnorm : ‖common (x 0)‖ₑ ≤ ENNReal.ofReal (common (x 0) + 1) := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hdom
  rw [sup_eq_right.mpr (mul_le_mul_of_nonneg_left hnorm zero_le), mul_comm]

private theorem jointStarAverage_ae_raw_of_measurable
    {D W : Type*} [MeasurableSpace D] [MeasurableSpace W]
    (P : Measure D) [IsProbabilityMeasure P] (Q : Measure W) [IsProbabilityMeasure Q]
    (T : D × W → ℝ≥0∞) (hT : Measurable T) :
    jointStarAverage P Q T =ᵐ[P] (fun x ↦ ∫⁻ w, T (x, w) ∂Q) := by
  have he := measurableCover_ae_eq_of_measurable (μ := P.prod Q) hT
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  exact lintegral_congr_ae hx

/-- The NEW joint-star S1 is 4/5 for pure spikes. Every fixed spike is zero
AE, but the raw observed-location supremum is not replaced by its essential
supremum. This is the star-order diagnostic for Lemma 2.9.8, p. 274. -/
theorem pure_joint_star_one :
    ∀ᵐ x : Fin 1 → ℝ ∂Measure.pi (fun _ ↦ dataLaw),
      multiplierJointStarAvg dataLaw weightLaw spikes x = ENNReal.ofReal (4 / 5) := by
  let T : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ≥0∞ := fun q ↦
    ⨆ f ∈ spikes, ‖∑ i, q.2 i * f (q.1 i)‖ₑ
  have hm : Measurable T := by
    simp only [T, pure_raw_one]
    exact (measurable_pi_apply 0 |>.comp measurable_snd).eNorm
  filter_upwards [jointStarAverage_ae_raw_of_measurable
    (Measure.pi fun _ : Fin 1 ↦ dataLaw) (Measure.pi fun _ : Fin 1 ↦ weightLaw) T hm] with x hx
  change jointStarAverage _ _ T x = _
  rw [hx]
  simp only [T, pure_raw_one]
  rw [(measurePreserving_eval (fun _ : Fin 1 ↦ weightLaw) 0).lintegral_comp measurable_eNorm,
    lintegral_weight_enorm]

/-- The sample-dependent common-plus-spike class has NEW joint-star average
S1=(4/5)(g(x)+1), including the absent-label baseline in its raw norm. -/
theorem common_joint_star_one :
    ∀ᵐ x : Fin 1 → ℝ ∂Measure.pi (fun _ ↦ dataLaw),
      multiplierJointStarAvg dataLaw weightLaw commonSpikes x =
        ENNReal.ofReal ((4 / 5 : ℝ) * (common (x 0) + 1)) := by
  let T : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ≥0∞ := fun q ↦
    ⨆ f ∈ commonSpikes, ‖∑ i, q.2 i * f (q.1 i)‖ₑ
  filter_upwards [jointStarAverage_ae_raw_of_measurable
    (Measure.pi fun _ : Fin 1 ↦ dataLaw) (Measure.pi fun _ : Fin 1 ↦ weightLaw)
    T (measurable_common_raw 1)] with x hx
  change jointStarAverage _ _ T x = _
  rw [hx]
  simp only [T, common_raw_one]
  rw [lintegral_const_mul _ (measurable_pi_apply 0).eNorm,
    (measurePreserving_eval (fun _ : Fin 1 ↦ weightLaw) 0).lintegral_comp measurable_eNorm,
    lintegral_weight_enorm, ← ENNReal.ofReal_mul]
  · congr 1
    ring
  · linarith [(common_bounds (x 0)).1]

/-- The actual one-observation common model has S1=(4/5)(x+1) under its OWN
centered uniform law; this is a nonconstant data-dependent source object. -/
theorem common_joint_star_one_data :
    ∀ᵐ x ∂dataLaw,
      multiplierJointStarAvg dataLaw weightLaw commonSpikes (fun _ : Fin 1 ↦ x) =
        ENNReal.ofReal ((4 / 5 : ℝ) * (x + 1)) := by
  have h := (measurePreserving_funUnique dataLaw (Fin 1)).symm.quasiMeasurePreserving.ae
    common_joint_star_one
  filter_upwards [h, common_eq_self_ae] with x hx hcx
  have he : (uniqueElim x : Fin 1 → ℝ) = (fun _ : Fin 1 ↦ x) := by
    funext i
    exact uniqueElim_const x i
  simpa only [MeasurableEquiv.funUnique_symm_apply, he, hcx] using hx

/-- Every fixed spike vanishes under the atomless data law. This does not
annihilate the raw sample supremum or the NEW joint-star average. -/
theorem fixed_spike_ae_zero (a : ℝ) : spike a =ᵐ[dataLaw] (0 : ℝ → ℝ) := by
  filter_upwards [dataLaw.ae_ne a] with x hx
  simp [spike, hx]

private theorem envSup_pure (x : ℝ) : envSup spikes x = 1 := by
  have h := pure_raw_one (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ (1 : ℝ))
  simpa only [envSup, Fin.sum_univ_one, one_mul, eNorm_one] using h

private theorem envSup_common (x : ℝ) :
    envSup commonSpikes x = ENNReal.ofReal (common x + 1) := by
  have h := common_raw_one (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ (1 : ℝ))
  simpa only [envSup, Fin.sum_univ_one, one_mul, eNorm_one, mul_one] using h

/-- The source OUTER second envelope moment is finite for both actual raw
classes. No fourth moment or original-class Pm/countability premise is used. -/
theorem outer_envelope_two_finite :
    outerLIntegral dataLaw (fun x ↦ envSup spikes x ^ 2) < ⊤ ∧
      outerLIntegral dataLaw (fun x ↦ envSup commonSpikes x ^ 2) < ⊤ := by
  constructor
  · simp only [envSup_pure, one_pow]
    rw [outerLIntegral_of_measurable measurable_const, lintegral_const, measure_univ, mul_one]
    exact ENNReal.one_lt_top
  · have hbd : ∀ x, envSup commonSpikes x ^ 2 ≤ ENNReal.ofReal ((3 / 2 : ℝ) ^ 2) := by
      intro x
      rw [envSup_common]
      rw [← ENNReal.ofReal_pow (by linarith [(common_bounds x).1] : 0 ≤ common x + 1)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [(common_bounds x).1, (common_bounds x).2]
    refine (outerLIntegral_le_lintegral measurable_const hbd).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top

/-- An ACTUAL primitive infinite Fin5 weight space for the source's arbitrary
last-coordinate Z, independent of canonical data by product construction. -/
noncomputable def weightSpaceLaw : Measure (ℕ → Fin 5) := canonLaw indexLaw

/-- Probability structure of the primitive infinite weight space. -/
instance isProbabilityMeasure_weightSpaceLaw : IsProbabilityMeasure weightSpaceLaw :=
  inferInstanceAs (IsProbabilityMeasure (canonLaw indexLaw))

/-- The finite coefficient vector from the primitive last coordinate alone. -/
noncomputable def sampleWeights (N : ℕ) (z : ℕ → Fin 5) (i : Fin N) : ℝ := weight (z i)

private theorem measurable_weight : Measurable weight := measurable_of_countable weight

private theorem map_indexLaw_weight : indexLaw.map weight = weightLaw := by
  simpa only [indexLaw, weightLaw, Function.comp_def, id_eq] using
    (map_unifLaw (id : Fin 5 → Fin 5) measurable_weight)

/-- The genuine finite-vector multiplier law, derived from primitive Fin5
coordinates. No desired vector law or same-law perfection assertion is assumed. -/
theorem sampleWeights_law (N : ℕ) :
    weightSpaceLaw.map (sampleWeights N) = Measure.pi (fun _ : Fin N ↦ weightLaw) := by
  have hp : Measurable (fun z : ℕ → Fin 5 ↦ fun i : Fin N ↦ z i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)
  have hw : Measurable (fun z : Fin N → Fin 5 ↦ fun i ↦ weight (z i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_weight.comp (measurable_pi_apply i)
  have hprefix : MeasurePreserving (fun z : ℕ → Fin 5 ↦ fun i : Fin N ↦ z i)
      weightSpaceLaw (Measure.pi fun _ : Fin N ↦ indexLaw) :=
    measurePreserving_fst.comp (measurePreserving_seqInitTail indexLaw N)
  calc
    _ = (weightSpaceLaw.map (fun z : ℕ → Fin 5 ↦ fun i : Fin N ↦ z i)).map
        (fun z : Fin N → Fin 5 ↦ fun i ↦ weight (z i)) := by
      rw [Measure.map_map hw hp]
      rfl
    _ = (Measure.pi (fun _ : Fin N ↦ indexLaw)).map
        (fun z : Fin N → Fin 5 ↦ fun i ↦ weight (z i)) := by
      rw [hprefix.map_eq]
    _ = Measure.pi (fun _ : Fin N ↦ indexLaw.map weight) :=
      Measure.pi_map_pi (fun _ ↦ measurable_weight.aemeasurable)
    _ = _ := by simp only [map_indexLaw_weight]

/-- The new arbitrary-Z finite-data source transfer, actively instantiated
with primitive asymmetric Fin5 infinite weights and the original raw class. -/
theorem common_finite_source_transfer (N : ℕ) :
    jointStarAverage (Measure.pi fun _ : Fin N ↦ dataLaw) weightSpaceLaw
      (fun q : (Fin N → ℝ) × (ℕ → Fin 5) ↦
        ⨆ h ∈ commonSpikes, ‖∑ i, sampleWeights N q.2 i * h (q.1 i)‖ₑ) =ᵐ[
          Measure.pi fun _ : Fin N ↦ dataLaw]
      multiplierJointStarAvg dataLaw weightLaw commonSpikes := by
  exact multiplierJointStarAvg_comp_weights_ae dataLaw weightLaw commonSpikes
    outer_envelope_two_finite.2 N weightSpaceLaw (sampleWeights N)
    (measurable_pi_iff.mpr fun i ↦ measurable_weight.comp (measurable_pi_apply (i : ℕ)))
    (sampleWeights_law N)

/-- The ACTUAL source-shaped infinite-data times primitive-last-coordinate
joint star is the new finite S_N on the canonical data prefix, AE under its OWN law. -/
theorem common_infinite_source_transfer (N : ℕ) :
    jointStarAverage (canonLaw dataLaw) weightSpaceLaw
      (fun q : (ℕ → ℝ) × (ℕ → Fin 5) ↦
        ⨆ h ∈ commonSpikes, ‖∑ i, sampleWeights N q.2 i * h (q.1 i)‖ₑ) =ᵐ[canonLaw dataLaw]
      (fun z ↦ multiplierJointStarAvg dataLaw weightLaw commonSpikes (fun i : Fin N ↦ z i)) := by
  exact multiplierJointStarAvg_canonSource_ae dataLaw weightLaw commonSpikes
    outer_envelope_two_finite.2 N weightSpaceLaw (sampleWeights N)
    (measurable_pi_iff.mpr fun i ↦ measurable_weight.comp (measurable_pi_apply (i : ℕ)))
    (sampleWeights_law N)

/-- The NEW common-model S1 takes separated ranges on two events of mass
at least1/4. Nondegeneracy concerns the actual source joint-star object. -/
theorem common_joint_star_separated_events :
    ENNReal.ofReal (1 / 4 : ℝ) ≤ dataLaw {x : ℝ |
      multiplierJointStarAvg dataLaw weightLaw commonSpikes (fun _ : Fin 1 ↦ x) ≤
        ENNReal.ofReal (3 / 5 : ℝ)} ∧
    ENNReal.ofReal (1 / 4 : ℝ) ≤ dataLaw {x : ℝ |
      (1 : ℝ≥0∞) ≤ multiplierJointStarAvg dataLaw weightLaw commonSpikes (fun _ : Fin 1 ↦ x)} := by
  have hlow : dataLaw (Icc (-1 / 2 : ℝ) (-1 / 4)) = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [dataLaw, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc le_rfl (by norm_num)), Real.volume_Icc]
    norm_num
  have hhigh : dataLaw (Icc (1 / 4 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [dataLaw, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc (by norm_num) le_rfl), Real.volume_Icc]
    norm_num
  constructor
  · rw [← hlow]
    apply measure_mono_ae
    filter_upwards [common_joint_star_one_data] with x hx hmem
    change multiplierJointStarAvg dataLaw weightLaw commonSpikes (fun _ : Fin 1 ↦ x) ≤ _
    rw [hx]
    apply ENNReal.ofReal_le_ofReal
    have hu := hmem.2
    nlinarith
  · rw [← hhigh]
    apply measure_mono_ae
    filter_upwards [common_joint_star_one_data] with x hx hmem
    change (1 : ℝ≥0∞) ≤ multiplierJointStarAvg dataLaw weightLaw commonSpikes (fun _ : Fin 1 ↦ x)
    rw [hx, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hl := hmem.1
    nlinarith

private theorem ae_data_injective (n : ℕ) :
    ∀ᵐ x : Fin n → ℝ ∂Measure.pi (fun _ ↦ dataLaw), Function.Injective x := by
  let ρ := Measure.pi fun _ : Fin n ↦ dataLaw
  have hI : iIndepFun (fun i : Fin n ↦ fun x : Fin n → ℝ ↦ x i) ρ :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hpair : ∀ i j : Fin n, i ≠ j → ∀ᵐ x ∂ρ, x i ≠ x j := by
    intro i j hij
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).mp
      (hI.indepFun hij)
    rw [(measurePreserving_eval (fun _ : Fin n ↦ dataLaw) i).map_eq,
      (measurePreserving_eval (fun _ : Fin n ↦ dataLaw) j).map_eq] at hmap
    let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
    have hDm : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
    have hD0 : (dataLaw.prod dataLaw) D = 0 := by
      rw [Measure.prod_apply hDm]
      change (∫⁻ a, dataLaw {b : ℝ | (a, b) ∈ D} ∂dataLaw) = 0
      have he : ∀ a : ℝ, {b : ℝ | (a, b) ∈ D} = {a} := by
        intro a
        ext b
        simp only [D, mem_ofPred_eq, mem_singleton_iff]
        exact eq_comm
      simp only [he, measure_singleton, lintegral_zero]
    have hm : Measurable (fun x : Fin n → ℝ ↦ (x i, x j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hz := Measure.map_apply (μ := ρ) hm hDm
    rw [hmap, hD0] at hz
    have hzero : ρ {x | x i = x j} = 0 := by
      simpa only [D, mem_ofPred_eq, preimage_ofPred_eq] using hz.symm
    simpa only [ae_iff, not_not] using hzero
  have hall : ∀ᵐ x ∂ρ, ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2},
      x p.1.1 ≠ x p.1.2 := ae_all_iff.mpr fun p ↦ hpair p.1.1 p.1.2 p.2
  filter_upwards [hall] with x hx i j heq
  by_contra hij
  exact (hx ⟨(i, j), hij⟩) heq

private theorem weight_memLp_two : MemLp (id : ℝ → ℝ) 2 weightLaw :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr integrable_weight_sq

private theorem variance_weight_id : variance (id : ℝ → ℝ) weightLaw = 1 := by
  obtain ⟨_, _, hm, hs, _, _⟩ := weightLaw_moments
  rw [variance_of_integral_eq_zero measurable_id.aemeasurable hm]
  exact hs

private theorem lintegral_normalized_common_le {n : ℕ} (x : Fin n → ℝ) :
    (∫⁻ ξ : Fin n → ℝ, ENNReal.ofReal |(Real.sqrt n)⁻¹ *
      ∑ i, ξ i * common (x i)| ∂Measure.pi (fun _ ↦ weightLaw)) ≤ ENNReal.ofReal (5 / 4 : ℝ) := by
  let ρ := Measure.pi fun _ : Fin n ↦ weightLaw
  let T : (Fin n → ℝ) → ℝ := fun ξ ↦ (Real.sqrt n)⁻¹ * ∑ i, ξ i * common (x i)
  have hcoord : ∀ i : Fin n, MemLp (fun ξ : Fin n → ℝ ↦ ξ i * common (x i)) 2 ρ := fun i ↦
    (weight_memLp_two.mul_const (common (x i))).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ weightLaw) i)
  have hT2 : MemLp T 2 ρ := (memLp_finsetSum Finset.univ fun i _ ↦ hcoord i).const_mul _
  have hmean : (∫ ξ, T ξ ∂ρ) = 0 := by
    dsimp only [T]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hcoord i).integrable one_le_two]
    rw [Finset.sum_eq_zero (fun i _ ↦ ?_), mul_zero]
    rw [integral_comp_eval (μ := fun _ : Fin n ↦ weightLaw) (i := i)
      (f := fun t : ℝ ↦ t * common (x i)) (by fun_prop), integral_mul_const]
    obtain ⟨_, _, hm, _, _, _⟩ := weightLaw_moments
    rw [hm, zero_mul]
  have hsum : variance (fun ξ : Fin n → ℝ ↦ ∑ i, ξ i * common (x i)) ρ =
      ∑ i : Fin n, common (x i) ^ 2 := by
    have h := variance_sum_pi (μ := fun _ : Fin n ↦ weightLaw)
      (X := fun (i : Fin n) (t : ℝ) ↦ t * common (x i)) (fun i ↦ weight_memLp_two.mul_const _)
    have he : (∑ i : Fin n, fun ξ : Fin n → ℝ ↦ ξ i * common (x i)) =
        (fun ξ : Fin n → ℝ ↦ ∑ i, ξ i * common (x i)) := by
      funext ξ
      simp only [Finset.sum_apply]
    rw [he] at h
    rw [h]
    have hv : variance (fun t : ℝ ↦ t) weightLaw = 1 := variance_weight_id
    simp only [variance_mul_const, hv, one_mul]
  have hvar : variance T ρ ≤ (1 / 4 : ℝ) := by
    rw [show T = (fun ξ : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i, ξ i * common (x i)) from rfl,
      variance_const_mul, hsum, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [inv_mul_eq_div]
      apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
      calc
        (∑ i : Fin n, common (x i) ^ 2) ≤ ∑ _ : Fin n, (1 / 4 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have hp := pow_le_pow_left₀ (abs_nonneg (common (x i))) (abs_common_le (x i)) 2
          nlinarith [sq_abs (common (x i))]
        _ = _ := by simp; ring
  have hpt : ∀ ξ, ENNReal.ofReal |T ξ| ≤ 1 + ‖T ξ - ∫ ξ, T ξ ∂ρ‖ₑ ^ 2 := by
    intro ξ
    rw [hmean, sub_zero, Real.eNorm_eq_ofReal_abs]
    rcases le_total |T ξ| 1 with h | h
    · exact (ENNReal.ofReal_le_one.mpr h).trans le_self_add
    · refine le_add_left ?_
      rw [← ENNReal.ofReal_pow (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  calc
    (∫⁻ ξ, ENNReal.ofReal |T ξ| ∂ρ) ≤
        ∫⁻ ξ, (1 + ‖T ξ - ∫ ξ, T ξ ∂ρ‖ₑ ^ 2) ∂ρ := lintegral_mono hpt
    _ = 1 + evariance T ρ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
      rfl
    _ ≤ 1 + ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [← hT2.ofReal_variance_eq]
      exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hvar)
    _ = ENNReal.ofReal (5 / 4 : ℝ) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by norm_num)]
      norm_num

private theorem raw_common_le_distinct {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (ξ : Fin n → ℝ) (hξ : ∀ i, |ξ i| ≤ 2) :
    (⨆ h ∈ commonSpikes, ‖∑ i, ξ i * h (x i)‖ₑ) ≤
      ENNReal.ofReal (|(∑ i, ξ i * common (x i))| + 2) := by
  rw [coefficient_sup_commonSpikes]
  have hc : ∀ j : Fin n, (∑ i, if x i = x j then ξ i else 0) = ξ j := by
    intro j
    simp only [hx.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine sup_le ?_ (iSup_le fun j ↦ ?_)
  · rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg (∑ i, ξ i * common (x i))])
  · rw [hc, Real.eNorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    exact (abs_add_le _ _).trans (add_le_add le_rfl (hξ j))

private theorem normalized_raw_le {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (hx : Function.Injective x) (ξ : Fin n → ℝ)
    (hξ : ∀ i, |ξ i| ≤ 2) :
    (⨆ h ∈ commonSpikes, ‖∑ i, ξ i * h (x i)‖ₑ) /
      ENNReal.ofReal (Real.sqrt n) ≤
        ENNReal.ofReal |(Real.sqrt n)⁻¹ * ∑ i, ξ i * common (x i)| + 2 := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hs1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  refine (ENNReal.div_le_div_right (raw_common_le_distinct x hx ξ hξ) _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos hs]
  have ht : |(Real.sqrt n)⁻¹ * ∑ i, ξ i * common (x i)| =
      |∑ i, ξ i * common (x i)| / Real.sqrt n := by
    rw [abs_mul, abs_inv, abs_of_pos hs, inv_mul_eq_div]
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  rw [htwo, ← ENNReal.ofReal_add (abs_nonneg _) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [ht, add_div]
  have h2 : (2 : ℝ) / Real.sqrt n ≤ 2 := (div_le_iff₀ hs).mpr (by nlinarith)
  linarith

private theorem lintegral_normalized_raw_le_four {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (hx : Function.Injective x) :
    (∫⁻ ξ : Fin n → ℝ, (⨆ h ∈ commonSpikes, ‖∑ i, ξ i * h (x i)‖ₑ)
      ∂Measure.pi (fun _ ↦ weightLaw)) / ENNReal.ofReal (Real.sqrt n) ≤ 4 := by
  let ρ := Measure.pi fun _ : Fin n ↦ weightLaw
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hden : ENNReal.ofReal (Real.sqrt n) ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hweight : ∀ᵐ ξ ∂ρ, ∀ i : Fin n, |ξ i| ≤ 2 :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ weightLaw) i).quasiMeasurePreserving.ae
        ae_weight_bound
  have hb : ∀ᵐ ξ ∂ρ,
      (⨆ h ∈ commonSpikes, ‖∑ i, ξ i * h (x i)‖ₑ) /
        ENNReal.ofReal (Real.sqrt n) ≤
          ENNReal.ofReal |(Real.sqrt n)⁻¹ * ∑ i, ξ i * common (x i)| + 2 := by
    filter_upwards [hweight] with ξ hξ
    exact normalized_raw_le hn x hx ξ hξ
  rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hden)]
  change (∫⁻ ξ, (⨆ h ∈ commonSpikes, ‖∑ i, ξ i * h (x i)‖ₑ) /
    ENNReal.ofReal (Real.sqrt n) ∂ρ) ≤ 4
  calc
    _ ≤ ∫⁻ ξ, ENNReal.ofReal |(Real.sqrt n)⁻¹ * ∑ i, ξ i * common (x i)| + 2 ∂ρ :=
      lintegral_mono_ae hb
    _ = (∫⁻ ξ, ENNReal.ofReal |(Real.sqrt n)⁻¹ * ∑ i, ξ i * common (x i)| ∂ρ) + 2 := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (5 / 4 : ℝ) + 2 :=
      add_le_add (lintegral_normalized_common_le x) le_rfl
    _ ≤ 4 := by
      have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
      have hfour : (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) := by norm_num
      rw [htwo, hfour, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 5 / 4) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- A finite nonvacuity certificate for the canonical Corollary2.9.9 RHS.
The actual raw-cluster model satisfies sup_N E S_N/sqrtN ≤4, with N0 handled
separately. Proper weighted variance, not an assumed maximal bound, supplies it. -/
theorem normalized_mean_common_le_four (n : ℕ) :
    (∫⁻ x : Fin n → ℝ, multiplierJointStarAvg dataLaw weightLaw commonSpikes x
      ∂Measure.pi (fun _ ↦ dataLaw)) / ENNReal.ofReal (Real.sqrt n) ≤ 4 := by
  by_cases hn : n = 0
  · subst hn
    simp only [multiplierJointStarAvg_zero, lintegral_zero, ENNReal.zero_div, zero_le]
  · have hnp := Nat.pos_of_ne_zero hn
    let μ := Measure.pi fun _ : Fin n ↦ dataLaw
    let ν := Measure.pi fun _ : Fin n ↦ weightLaw
    let T : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun q ↦
      ⨆ h ∈ commonSpikes, ‖∑ i, q.2 i * h (q.1 i)‖ₑ
    have hAvg := jointStarAverage_ae_raw_of_measurable μ ν T (measurable_common_raw n)
    have hnorm : ∀ᵐ x ∂μ,
        multiplierJointStarAvg dataLaw weightLaw commonSpikes x /
          ENNReal.ofReal (Real.sqrt n) ≤ 4 := by
      filter_upwards [hAvg, ae_data_injective n] with x hx hi
      change jointStarAverage μ ν T x / _ ≤ _
      rw [hx]
      exact lintegral_normalized_raw_le_four hnp x hi
    have hm : Measurable (multiplierJointStarAvg (I := Fin n) dataLaw weightLaw commonSpikes) :=
      measurable_jointStarAverage _ _ _
    rw [div_eq_mul_inv, ← lintegral_mul_const _ hm]
    change (∫⁻ x, multiplierJointStarAvg dataLaw weightLaw commonSpikes x /
      ENNReal.ofReal (Real.sqrt n) ∂μ) ≤ 4
    exact (lintegral_mono_ae hnorm).trans_eq (by simp)

/-- The expectation supremum in BOTH canonical Cor conclusions is genuinely
finite for the nonconstant common-spike model. -/
theorem iSup_normalized_mean_common_le_four :
    (⨆ n : ℕ, (∫⁻ x : Fin n → ℝ, multiplierJointStarAvg dataLaw weightLaw commonSpikes x
      ∂Measure.pi (fun _ ↦ dataLaw)) / ENNReal.ofReal (Real.sqrt n)) ≤ 4 :=
  iSup_le normalized_mean_common_le_four

/-- The primitive iid multiplier process depends only on the source's last
coordinate, an actual infinite Fin5 product space. -/
noncomputable def weightProcess (i : ℕ) (z : ℕ → Fin 5) : ℝ := weight (z i)

private theorem measurable_weightProcess (i : ℕ) : Measurable (weightProcess i) :=
  measurable_weight.comp (measurable_pi_apply i)

private theorem iIndepFun_weightProcess : iIndepFun weightProcess weightSpaceLaw := by
  change iIndepFun (fun (i : ℕ) (z : ℕ → Fin 5) ↦ weight (z i)) (canonLaw indexLaw)
  simpa only [canonSample, Function.comp_def] using
    (iIndepFun_canonSample indexLaw).comp (fun _ ↦ weight) (fun _ ↦ measurable_weight)

private theorem map_weightProcess (i : ℕ) : weightSpaceLaw.map (weightProcess i) = weightLaw := by
  rw [show weightProcess i = weight ∘ canonSample i from rfl,
    ← Measure.map_map measurable_weight (measurable_pi_apply i),
    show weightSpaceLaw.map (canonSample i) = indexLaw from map_canonSample indexLaw i,
    map_indexLaw_weight]

private theorem source_norm_expectation_model (N : ℕ) :
    (∫⁻ z, multiplierJointStarSourceNorm dataLaw weightSpaceLaw commonSpikes weightProcess N z
      ∂canonLaw dataLaw) =
      (∫⁻ x : Fin N → ℝ, multiplierJointStarAvg dataLaw weightLaw commonSpikes x
        ∂Measure.pi (fun _ ↦ dataLaw)) / ENNReal.ofReal (Real.sqrt N) := by
  rw [lintegral_congr_ae (multiplierJointStarSourceNorm_ae_eq dataLaw weightLaw weightSpaceLaw
    commonSpikes weightProcess measurable_weightProcess iIndepFun_weightProcess
    map_weightProcess outer_envelope_two_finite.2 N)]
  have hm : Measurable (multiplierJointStarAvg (I := Fin N) dataLaw weightLaw commonSpikes) :=
    measurable_jointStarAverage _ _ _
  have hmp : MeasurePreserving (fun z : ℕ → ℝ ↦ fun i : Fin N ↦ z i)
      (canonLaw dataLaw) (Measure.pi fun _ : Fin N ↦ dataLaw) :=
    measurePreserving_fst.comp (measurePreserving_seqInitTail dataLaw N)
  rw [div_eq_mul_inv, ← lintegral_mul_const _ hm]
  simpa only [div_eq_mul_inv] using hmp.lintegral_comp (hm.mul_const _)

/-- The SAME literal source-normalized joint-star object has uniformly bounded
means on the ACTUAL infinite-data times primitive-weight space. Hence the
model's Corollary2.9.9 right-hand side is finite rather than vacuous. -/
theorem iSup_source_norm_mean_le_four :
    (⨆ N : ℕ, ∫⁻ z,
      multiplierJointStarSourceNorm dataLaw weightSpaceLaw commonSpikes weightProcess N z
        ∂canonLaw dataLaw) ≤ 4 := by
  apply iSup_le
  intro N
  rw [source_norm_expectation_model]
  exact normalized_mean_common_le_four N

/-- Lemma2.9.8 on the ACTUAL source-shaped primitive model: canonical infinite
data, original uncountable raw class, and Fin5 iid weights on a separate Z.
All moment/law/envelope conditions are discharged, not desired-inequality Props. -/
theorem common_source_lemma {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (canonLaw dataLaw) {ω |
      6 * (∫⁻ z, multiplierJointStarSourceAvg dataLaw weightSpaceLaw commonSpikes
        weightProcess (2 ^ n) z ∂canonLaw dataLaw) + ENNReal.ofReal (t * Real.sqrt (2 ^ n)) <
          multiplierJointStarSourceAvg dataLaw weightSpaceLaw commonSpikes
            weightProcess (2 ^ n) ω}) ≤
      2 ^ 37 * ENNReal.ofReal (4 / 5 : ℝ) ^ 2 *
        outerLIntegral dataLaw (fun x ↦ envSup commonSpikes x ^ 2) / ENNReal.ofReal (t ^ 2) := by
  obtain ⟨hi, _, hz, _, _, _⟩ := weightLaw_moments
  have h := tsum_measure_multiplierJointStarSourceAvg_gt_le dataLaw weightLaw weightSpaceLaw
    commonSpikes weightProcess measurable_weightProcess iIndepFun_weightProcess map_weightProcess
    hi hz ht
  simpa only [lintegral_weight_enorm] using h

/-- BOTH Corollary2.9.9 conclusions actively applied to the nonconstant actual
source model. The first bound has finite4 on its RHS; the mean supremum is
finite by the new Cor inequality and the derived uniformly bounded SAME-object
means. No original-class countability/Pm, supplied control, or CLT is assumed. -/
theorem common_source_corollaries :
    (∀ᵐ ω ∂canonLaw dataLaw,
      limsup (fun N ↦ multiplierJointStarSourceNorm dataLaw weightSpaceLaw commonSpikes
        weightProcess N ω) atTop ≤ ENNReal.ofReal (6 * Real.sqrt 2) * 4) ∧
      (∫⁻ ω, ⨆ N, multiplierJointStarSourceNorm dataLaw weightSpaceLaw commonSpikes
        weightProcess N ω ∂canonLaw dataLaw) < ⊤ ∧
      (⨆ N : ℕ, ∫⁻ z, multiplierJointStarSourceNorm dataLaw weightSpaceLaw commonSpikes
        weightProcess N z ∂canonLaw dataLaw) ≤ 4 := by
  obtain ⟨hi, _, hz, _, _, _⟩ := weightLaw_moments
  have hA := ae_limsup_multiplierJointStarSourceNorm_le dataLaw weightLaw weightSpaceLaw
    commonSpikes weightProcess measurable_weightProcess iIndepFun_weightProcess map_weightProcess
    hi hz outer_envelope_two_finite.2
  have hM := lintegral_iSup_multiplierJointStarSourceNorm_le dataLaw weightLaw weightSpaceLaw
    commonSpikes weightProcess measurable_weightProcess iIndepFun_weightProcess
    map_weightProcess hi hz
  have hb := iSup_source_norm_mean_le_four
  refine ⟨?_, ?_, hb⟩
  · filter_upwards [hA] with ω hω
    refine hω.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    apply limsup_le_of_le (h := Eventually.of_forall fun N ↦ ?_)
    exact (le_iSup (fun N : ℕ ↦ ∫⁻ z, multiplierJointStarSourceNorm dataLaw weightSpaceLaw
      commonSpikes weightProcess N z ∂canonLaw dataLaw) N).trans hb
  · refine hM.trans_lt ?_
    have hs : (⨆ N : ℕ, ∫⁻ z, multiplierJointStarSourceNorm dataLaw weightSpaceLaw commonSpikes
        weightProcess N z ∂canonLaw dataLaw) ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hb
    have hZ := outer_envelope_two_finite.2.ne
    have hR : (∫⁻ t : ℝ, ‖t‖ₑ ∂weightLaw) ≠ ⊤ := by
      rw [lintegral_weight_enorm]
      exact ENNReal.ofReal_ne_top
    exact lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by norm_num) hs,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hR)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hZ)⟩)

end EmpiricalProcess.JointStarModel
