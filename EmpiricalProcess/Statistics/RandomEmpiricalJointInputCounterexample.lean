/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalJointDensityCounterexample
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableSpikes
import EmpiricalProcess.Statistics.RandomEmpiricalConditional
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Weak.LInfty
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Finite masks in an affine measurable-perturbation space

This construction concerns a named affine difference-space interpretation of
van der Vaart and Wellner (2023), Lemma 3.13.17, p. 577 and its context on pp. 569, 572-575.
The raw baseline is unbounded; parameter zero realizes that baseline, and only its
normalized perturbations are uniformly bounded profiles. An ordinary or essentially
bounded RAW-baseline interpretation excludes this example. No unqualified book-error
claim or multivariate version of the scalar Lemma 3.13.18 is asserted.
-/

namespace EmpiricalProcess.JointInputCounterexample

open MeasureTheory ProbabilityTheory Set Filter Topology
open JointDensityCounterexample
open scoped ENNReal NNReal

abbrev Data := (ℝ × ℝ) × ℝ
abbrev Sample := ℕ → Data

noncomputable def dataLaw : Measure Data := jointLaw.prod SingletonSpikes.uniformLaw

instance isProbabilityMeasure_dataLaw : IsProbabilityMeasure dataLaw :=
  inferInstanceAs (IsProbabilityMeasure (jointLaw.prod SingletonSpikes.uniformLaw))

noncomputable def sampleLaw : Measure Sample := canonLaw dataLaw

instance isProbabilityMeasure_sampleLaw : IsProbabilityMeasure sampleLaw :=
  inferInstanceAs (IsProbabilityMeasure (canonLaw dataLaw))

def rawBaseline (x : Data) : ℝ × ℝ := x.1

theorem measurable_rawBaseline : Measurable rawBaseline := measurable_fst

noncomputable def theta (z : ℝ × ℝ) : ℝ :=
  if z.1 ≤ 0 ∧ z.2 ≤ 0 then 1 else 0

theorem measurable_theta : Measurable theta :=
  Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd measurable_const)) measurable_const measurable_const

theorem theta_survival (z : ℝ × ℝ) :
    theta z = (Measure.dirac (0 : ℝ × ℝ)).real (Ici z) := by
  have hs : MeasurableSet (Ici z) := by
    change MeasurableSet {y : ℝ × ℝ | z.1 ≤ y.1 ∧ z.2 ≤ y.2}
    exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  rw [Measure.real, Measure.dirac_apply' _ hs]
  by_cases h : z.1 ≤ 0 ∧ z.2 ≤ 0 <;> simp [theta, h, mem_Ici, Prod.le_def]

theorem survival_measure_open_box :
    (Measure.dirac (0 : ℝ × ℝ)) ((Ioo (-1 : ℝ) 1) ×ˢ Ioo (-1 : ℝ) 1)ᶜ = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_Ioo.prod measurableSet_Ioo).compl]
  simp

def binCount (n : ℕ) : ℕ := (n + 1) ^ 4

theorem binCount_pos (n : ℕ) : 0 < binCount n := by
  unfold binCount
  positivity

noncomputable def binLabel (n : ℕ) (z : ℝ) : Fin (binCount n) :=
  ⟨min ⌊(binCount n : ℝ) * z⌋₊ (binCount n - 1),
    (min_le_right _ _).trans_lt (Nat.sub_lt (binCount_pos n) Nat.one_pos)⟩

theorem measurable_binLabel (n : ℕ) : Measurable (binLabel n) := by
  apply measurable_to_countable'
  intro j
  have hm : Measurable (fun z : ℝ ↦ min ⌊(binCount n : ℝ) * z⌋₊ (binCount n - 1)) :=
    (measurable_const.mul measurable_id).nat_floor.min measurable_const
  have he : binLabel n ⁻¹' {j} =
      {z | min ⌊(binCount n : ℝ) * z⌋₊ (binCount n - 1) = j.1} := by
    ext z
    simp [binLabel, Fin.ext_iff]
  rw [he]
  exact measurableSet_eq_fun hm measurable_const

def scoreBin (n : ℕ) (j : Fin (binCount n)) : Set Data :=
  {x | binLabel n x.2 = j}

theorem measurableSet_scoreBin (n : ℕ) (j : Fin (binCount n)) :
    MeasurableSet (scoreBin n j) :=
  measurableSet_eq_fun ((measurable_binLabel n).comp measurable_snd) measurable_const

theorem scoreBins_cover (n : ℕ) : (⋃ j : Fin (binCount n), scoreBin n j) = univ := by
  ext x
  simp [scoreBin]

theorem binLabel_first_exterior (n : ℕ) {z : ℝ} (hz : z < 1 / (binCount n : ℝ)) :
    (binLabel n z).1 = 0 := by
  have hM : 0 < (binCount n : ℝ) := by exact_mod_cast binCount_pos n
  have hmul : (binCount n : ℝ) * z < 1 := by
    have h := (lt_div_iff₀ hM).1 hz
    nlinarith
  have hf : ⌊(binCount n : ℝ) * z⌋₊ = 0 := Nat.floor_eq_zero.2 hmul
  simp [binLabel, hf]

theorem binLabel_last_exterior (n : ℕ) {z : ℝ}
    (hz : ((binCount n - 1 : ℕ) : ℝ) / binCount n ≤ z) :
    (binLabel n z).1 = binCount n - 1 := by
  have hM : 0 < (binCount n : ℝ) := by exact_mod_cast binCount_pos n
  have hmul : ((binCount n - 1 : ℕ) : ℝ) ≤ (binCount n : ℝ) * z := by
    have h := (div_le_iff₀ hM).1 hz
    nlinarith
  have hnonneg : 0 ≤ (binCount n : ℝ) * z := (Nat.cast_nonneg _).trans hmul
  have hf : binCount n - 1 ≤ ⌊(binCount n : ℝ) * z⌋₊ :=
    (Nat.le_floor_iff hnonneg).2 hmul
  simp [binLabel, min_eq_right hf]

private theorem binLabel_iff_on_unit (n : ℕ) (j : Fin (binCount n)) {z : ℝ}
    (hz : z ∈ Ico (0 : ℝ) 1) :
    binLabel n z = j ↔ z ∈ Ico ((j.1 : ℝ) / binCount n) ((j.1 + 1 : ℝ) / binCount n) := by
  have hM : 0 < (binCount n : ℝ) := by exact_mod_cast binCount_pos n
  have hz0 : 0 ≤ (binCount n : ℝ) * z := mul_nonneg hM.le hz.1
  have hlt : ⌊(binCount n : ℝ) * z⌋₊ < binCount n :=
    (Nat.floor_lt hz0).2 (by nlinarith [hz.2])
  have hcap : ⌊(binCount n : ℝ) * z⌋₊ ≤ binCount n - 1 := by omega
  have he : binLabel n z = j ↔ ⌊(binCount n : ℝ) * z⌋₊ = j.1 := by
    simp [binLabel, Fin.ext_iff, min_eq_left hcap]
  rw [he, Nat.floor_eq_iff hz0]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨(div_le_iff₀ hM).2 ?_, (lt_div_iff₀ hM).2 ?_⟩ <;> nlinarith
  · rintro ⟨hlo, hhi⟩
    have hlo' := (div_le_iff₀ hM).1 hlo
    have hhi' := (lt_div_iff₀ hM).1 hhi
    constructor <;> nlinarith

/-- Each actual clamped-floor bin has the required uniform score probability, including
the single-bin case. Exterior score values are still assigned by the same total label. -/
theorem uniformLaw_real_bin (n : ℕ) (j : Fin (binCount n)) :
    SingletonSpikes.uniformLaw.real {z : ℝ | binLabel n z = j} = 1 / (binCount n : ℝ) := by
  let a : ℝ := (j.1 : ℝ) / binCount n
  let b : ℝ := (j.1 + 1 : ℝ) / binCount n
  have hM : 0 < (binCount n : ℝ) := by exact_mod_cast binCount_pos n
  have hja : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hM.le
  have hjb : b ≤ 1 := by
    apply (div_le_iff₀ hM).2
    have hj : j.1 + 1 ≤ binCount n := Nat.succ_le_of_lt j.2
    simpa using (show (j.1 : ℝ) + 1 ≤ (binCount n : ℝ) by exact_mod_cast hj)
  have hab : a ≤ b := by dsimp [a, b]; gcongr; linarith
  have hsub : Ico a b ⊆ Ico (0 : ℝ) 1 := fun z hz ↦
    ⟨hja.trans hz.1, hz.2.trans_le hjb⟩
  have hsubcc : Ico a b ⊆ Icc (0 : ℝ) 1 := fun z hz ↦
    ⟨(hsub hz).1, (hsub hz).2.le⟩
  have hsupport : ∀ᵐ z ∂SingletonSpikes.uniformLaw, z ∈ Icc (0 : ℝ) 1 := by
    simpa only [SingletonSpikes.uniformLaw] using
      (ae_restrict_mem measurableSet_Icc : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) 1),
        z ∈ Icc (0 : ℝ) 1)
  have hne : ∀ᵐ z ∂SingletonSpikes.uniformLaw, z ≠ (1 : ℝ) := by
    simpa using measure_eq_zero_iff_ae_notMem.1
      (measure_singleton (μ := SingletonSpikes.uniformLaw) (1 : ℝ))
  have he : {z : ℝ | binLabel n z = j} =ᵐ[SingletonSpikes.uniformLaw] Ico a b := by
    filter_upwards [hsupport, hne] with z hz hz1
    have hu : z ∈ Ico (0 : ℝ) 1 := ⟨hz.1, lt_of_le_of_ne hz.2 hz1⟩
    exact propext (binLabel_iff_on_unit n j hu)
  change (SingletonSpikes.uniformLaw {z : ℝ | binLabel n z = j}).toReal = _
  rw [measure_congr he, SingletonSpikes.uniformLaw,
    Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_left.2 hsubcc,
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  dsimp [a, b]
  rw [← sub_div]
  congr 1
  ring

theorem dataLaw_real_scoreBin (n : ℕ) (j : Fin (binCount n)) :
    dataLaw.real (scoreBin n j) = 1 / (binCount n : ℝ) := by
  have he : scoreBin n j = (univ : Set (ℝ × ℝ)) ×ˢ {z : ℝ | binLabel n z = j} := by
    ext x
    simp [scoreBin]
  rw [Measure.real, dataLaw, he, Measure.prod_prod, measure_univ, one_mul]
  exact uniformLaw_real_bin n j

def eligible (n : ℕ) : Set Data :=
  if n = 0 then ∅ else
    {x | 0 < x.1.1 ∧ x.1.1 ≤ 2 / (n : ℝ) ^ 2 ∧ x.1.2 ≤ 0}

theorem measurableSet_eligible (n : ℕ) : MeasurableSet (eligible n) := by
  unfold eligible
  split_ifs
  · exact MeasurableSet.empty
  · exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
      ((measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
        (measurableSet_le (measurable_snd.comp measurable_fst) measurable_const))

theorem eligible_zero : eligible 0 = ∅ := by simp [eligible]

noncomputable def binProfile (n : ℕ) (j : Fin (binCount n)) : LInf Data := by
  classical
  refine ⟨(eligible n ∩ scoreBin n j).indicator (1 : Data → ℝ), ?_⟩
  refine memℓp_infty_iff.2 ⟨1, ?_⟩
  rintro y ⟨x, rfl⟩
  by_cases h : x ∈ eligible n ∩ scoreBin n j <;> simp [h]

theorem binProfile_apply (n : ℕ) (j : Fin (binCount n)) (x : Data) :
    binProfile n j x = (eligible n ∩ scoreBin n j).indicator (1 : Data → ℝ) x := rfl

theorem measurable_binProfile (n : ℕ) (j : Fin (binCount n)) :
    Measurable (fun x ↦ binProfile n j x) :=
  measurable_const.indicator ((measurableSet_eligible n).inter (measurableSet_scoreBin n j))

private noncomputable def measurableLInf : Submodule ℝ (LInf Data) where
  carrier := {b | Measurable (fun x ↦ b x)}
  zero_mem' := measurable_const
  add_mem' := by
    intro z w hz hw
    exact hz.add hw
  smul_mem' := by
    intro c z hz
    exact hz.const_smul c

private theorem isClosed_measurableLInf : IsClosed (measurableLInf : Set (LInf Data)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro f b hf hb
  exact measurable_of_tendsto_metrizable hf
    (tendsto_pi_nhds.2 fun x ↦ tendsto_apply_of_tendsto_linf hb x)

noncomputable def perturbations : Submodule ℝ (LInf Data) :=
  (Submodule.span ℝ
    (range fun p : Σ n : ℕ, Fin (binCount n) ↦ binProfile p.1 p.2)).topologicalClosure

theorem isClosed_perturbations : IsClosed (perturbations : Set (LInf Data)) :=
  Submodule.isClosed_topologicalClosure _

instance instCompleteSpacePerturbations : CompleteSpace perturbations :=
  isClosed_perturbations.completeSpace_coe

private theorem perturbations_le_measurableLInf : perturbations ≤ measurableLInf := by
  unfold perturbations
  apply Submodule.topologicalClosure_minimal _ _ isClosed_measurableLInf
  apply Submodule.span_le.2
  rintro f ⟨p, rfl⟩
  exact measurable_binProfile p.1 p.2

theorem measurable_admissible (b : perturbations) : Measurable (fun x ↦ b.1 x) :=
  perturbations_le_measurableLInf b.2

private theorem binProfile_mem (n : ℕ) (j : Fin (binCount n)) :
    binProfile n j ∈ perturbations := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨⟨n, j⟩, rfl⟩

noncomputable def basisProfile (n : ℕ) (j : Fin (binCount n)) : perturbations :=
  ⟨binProfile n j, binProfile_mem n j⟩

def realize (b : perturbations) (x : Data) : ℝ × ℝ :=
  (x.1.1 + b.1 x, x.1.2)

theorem realize_zero (x : Data) : realize 0 x = rawBaseline x := by
  simp [realize, rawBaseline]

theorem measurable_realize (b : perturbations) : Measurable (realize b) :=
  ((measurable_fst.comp measurable_fst).add (measurable_admissible b)).prodMk
    (measurable_snd.comp measurable_fst)

theorem measurable_all_admissible_criteria (b : perturbations) :
    Measurable (fun x ↦ theta (realize b x)) :=
  measurable_theta.comp (measurable_realize b)

def hitSet (n : ℕ) (j : Fin (binCount n)) : Set Sample :=
  {ω | ∃ i : Fin n, ω i ∈ eligible n ∧ binLabel n (ω i).2 = j}

theorem measurableSet_hitSet (n : ℕ) (j : Fin (binCount n)) :
    MeasurableSet (hitSet n j) := by
  have he : hitSet n j = ⋃ i : Fin n,
      {ω : Sample | ω i ∈ eligible n ∧ binLabel n (ω i).2 = j} := by
    ext ω
    simp [hitSet]
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  exact ((measurableSet_eligible n).preimage (measurable_pi_apply (i : ℕ))).inter
    (measurableSet_eq_fun ((measurable_binLabel n).comp
      (measurable_snd.comp (measurable_pi_apply (i : ℕ)))) measurable_const)

noncomputable def mask (n : ℕ) (ω : Sample) : Finset (Fin (binCount n)) := by
  classical
  exact Finset.univ.filter fun j ↦ ω ∈ hitSet n j

theorem mem_mask_iff (n : ℕ) (ω : Sample) (j : Fin (binCount n)) :
    j ∈ mask n ω ↔ ω ∈ hitSet n j := by
  classical
  simp [mask]

theorem card_mask_le (n : ℕ) (ω : Sample) : (mask n ω).card ≤ n := by
  classical
  have hs : mask n ω ⊆ (Finset.univ : Finset (Fin n)).image
      (fun i : Fin n ↦ binLabel n (ω (i : ℕ)).2) := by
    intro j hj
    obtain ⟨i, hi, hij⟩ := (mem_mask_iff n ω j).1 hj
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, hij⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))

theorem mask_zero (ω : Sample) : mask 0 ω = ∅ := by
  classical
  ext j
  simp [mem_mask_iff, hitSet]

theorem measurable_mask (n : ℕ) : Measurable (mask n) := by
  classical
  apply measurable_to_countable'
  intro s
  have he : mask n ⁻¹' {s} = ⋂ j : Fin (binCount n),
      if j ∈ s then hitSet n j else (hitSet n j)ᶜ := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_iInter]
    constructor
    · intro h j
      by_cases hj : j ∈ s <;> simp [hj, ← mem_mask_iff, h]
    · intro h
      ext j
      by_cases hj : j ∈ s <;> simpa [hj, mem_mask_iff] using h j
  rw [he]
  apply MeasurableSet.iInter
  intro j
  split_ifs
  · exact measurableSet_hitSet n j
  · exact (measurableSet_hitSet n j).compl

def activeSet (n : ℕ) (ω : Sample) : Set Data :=
  eligible n ∩ ⋃ j ∈ mask n ω, scoreBin n j

theorem mem_activeSet_iff (n : ℕ) (ω : Sample) (x : Data) :
    x ∈ activeSet n ω ↔ x ∈ eligible n ∧ binLabel n x.2 ∈ mask n ω := by
  classical
  simp [activeSet, scoreBin, eq_comm]

theorem measurableSet_activeSet (n : ℕ) (ω : Sample) : MeasurableSet (activeSet n ω) :=
  (measurableSet_eligible n).inter (MeasurableSet.iUnion fun j ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_scoreBin n j)

theorem measurable_population_mask_mass (n : ℕ) :
    Measurable (fun ω ↦ dataLaw.real (activeSet n ω)) := by
  classical
  let f : Finset (Fin (binCount n)) → ℝ :=
    fun s ↦ dataLaw.real (eligible n ∩ ⋃ j ∈ s, scoreBin n j)
  exact (measurable_of_finite f).comp (measurable_mask n)

private theorem dataLaw_scoreBin (n : ℕ) (j : Fin (binCount n)) :
    dataLaw (scoreBin n j) = ENNReal.ofReal (1 / (binCount n : ℝ)) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top dataLaw (scoreBin n j))]
  exact congrArg ENNReal.ofReal (dataLaw_real_scoreBin n j)

theorem population_mask_mass_le (n : ℕ) (ω : Sample) :
    dataLaw.real (activeSet n ω) ≤ (n : ℝ) / binCount n := by
  classical
  have hd : Set.PairwiseDisjoint (mask n ω : Set (Fin (binCount n))) (scoreBin n) := by
    intro i hi j hj hij
    apply Set.disjoint_left.2
    intro x hxi hxj
    exact hij (hxi.symm.trans hxj)
  have hmu : dataLaw (activeSet n ω) ≤
      ∑ j ∈ mask n ω, dataLaw (scoreBin n j) := by
    calc
      dataLaw (activeSet n ω) ≤ dataLaw (⋃ j ∈ mask n ω, scoreBin n j) :=
        measure_mono inter_subset_right
      _ = _ := measure_biUnion_finset hd fun j _ ↦ measurableSet_scoreBin n j
  have hs : (∑ j ∈ mask n ω, dataLaw (scoreBin n j)) =
      ENNReal.ofReal ((mask n ω).card / (binCount n : ℝ)) := by
    simp_rw [dataLaw_scoreBin]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    simp [nsmul_eq_mul, div_eq_mul_inv]
  rw [hs] at hmu
  have hc : ((mask n ω).card : ℝ) ≤ n := by exact_mod_cast card_mask_le n ω
  have hM : 0 < (binCount n : ℝ) := by exact_mod_cast binCount_pos n
  have htotal : dataLaw (activeSet n ω) ≤ ENNReal.ofReal ((n : ℝ) / binCount n) :=
    hmu.trans (ENNReal.ofReal_le_ofReal ((div_le_div_iff_of_pos_right hM).2 hc))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal
  have hnonneg : 0 ≤ (n : ℝ) / (binCount n : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simpa only [Measure.real, ENNReal.toReal_ofReal hnonneg] using hr

theorem original_observation_mem_active_iff (n : ℕ) (ω : Sample) (i : Fin n) :
    ω i ∈ activeSet n ω ↔ ω i ∈ eligible n := by
  rw [mem_activeSet_iff]
  constructor
  · exact And.left
  · intro hi
    refine ⟨hi, (mem_mask_iff _ _ _).2 ?_⟩
    exact ⟨i, hi, rfl⟩

private theorem sum_binProfile_apply (n : ℕ) (ω : Sample) (x : Data) :
    (∑ j ∈ mask n ω, binProfile n j x) =
      (activeSet n ω).indicator (1 : Data → ℝ) x := by
  classical
  by_cases hx : x ∈ eligible n
  · by_cases hj : binLabel n x.2 ∈ mask n ω
    · rw [indicator_of_mem ((mem_activeSet_iff _ _ _).2 ⟨hx, hj⟩)]
      rw [Finset.sum_eq_single (binLabel n x.2)]
      · simp [binProfile_apply, hx, scoreBin]
      · intro k hk hkj
        simp [binProfile_apply, hx, scoreBin, Ne.symm hkj]
      · exact fun h ↦ (h hj).elim
    · rw [indicator_of_notMem (by simp [mem_activeSet_iff, hj])]
      apply Finset.sum_eq_zero
      intro k hk
      have hkj : binLabel n x.2 ≠ k := fun h ↦ hj (h ▸ hk)
      simp [binProfile_apply, hx, scoreBin, hkj]
  · rw [indicator_of_notMem (by simp [mem_activeSet_iff, hx])]
    apply Finset.sum_eq_zero
    intro k hk
    simp [binProfile_apply, hx]

noncomputable def perturbation (n : ℕ) (ω : Sample) : perturbations :=
  (-4 / (n : ℝ) ^ 2) • ∑ j ∈ mask n ω, basisProfile n j

private theorem perturbation_eq_univ_sum (n : ℕ) (ω : Sample) :
    perturbation n ω = (-4 / (n : ℝ) ^ 2) •
      ∑ j : Fin (binCount n), @ite perturbations (ω ∈ hitSet n j)
        (Classical.propDecidable _) (basisProfile n j) 0 := by
  classical
  simp [perturbation, mask, Finset.sum_filter]

theorem measurable_perturbation (n : ℕ) : Measurable (perturbation n) := by
  classical
  let f : Finset (Fin (binCount n)) → perturbations :=
    fun s ↦ (-4 / (n : ℝ) ^ 2) • ∑ j ∈ s, basisProfile n j
  have he : perturbation n = f ∘ mask n := by
    funext ω
    rfl
  rw [he]
  exact (measurable_of_finite f).comp (measurable_mask n)

theorem finite_range_perturbation (n : ℕ) : (range (perturbation n)).Finite := by
  classical
  let g : Finset (Fin (binCount n)) → perturbations :=
    fun s ↦ (-4 / (n : ℝ) ^ 2) • ∑ j ∈ s, basisProfile n j
  apply (finite_range g).subset
  rintro b ⟨ω, rfl⟩
  exact ⟨mask n ω, rfl⟩

theorem perturbation_zero (ω : Sample) : perturbation 0 ω = 0 := by
  simp [perturbation]

theorem perturbation_apply (n : ℕ) (ω : Sample) (x : Data) :
    (perturbation n ω).1 x =
      (-4 / (n : ℝ) ^ 2) * (activeSet n ω).indicator (1 : Data → ℝ) x := by
  classical
  unfold perturbation
  rw [Submodule.coe_smul, Submodule.coe_sum]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_sum, Finset.sum_apply,
    basisProfile]
  rw [sum_binProfile_apply]

theorem norm_perturbation_le (n : ℕ) (ω : Sample) :
    ‖perturbation n ω‖ ≤ 4 / (n : ℝ) ^ 2 := by
  change ‖(perturbation n ω).1‖ ≤ _
  apply lp.norm_le_of_forall_le (by positivity)
  intro x
  rw [Real.norm_eq_abs, perturbation_apply]
  have hc : (0 : ℝ) ≤ 4 / (n : ℝ) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  have ha : |(-4 : ℝ) / (n : ℝ) ^ 2| = 4 / (n : ℝ) ^ 2 := by
    rw [neg_div, abs_neg, abs_of_nonneg hc]
  by_cases hx : x ∈ activeSet n ω
  · simpa only [indicator_of_mem hx, Pi.one_apply, mul_one] using ha.le
  · simpa only [indicator_of_notMem hx, mul_zero, abs_zero] using hc

noncomputable def etaHat (n : ℕ) (ω : Sample) : Data → ℝ × ℝ :=
  realize (perturbation n ω)

theorem etaHat_zero (ω : Sample) : etaHat 0 ω = rawBaseline := by
  funext x
  simp [etaHat, perturbation_zero, realize_zero]

theorem theta_crossing (n : ℕ) (ω : Sample) (x : Data) :
    theta (etaHat n ω x) - theta (rawBaseline x) =
      (activeSet n ω).indicator (1 : Data → ℝ) x := by
  classical
  by_cases hx : x ∈ activeSet n ω
  · have he := (mem_activeSet_iff _ _ _).1 hx
    have hn : n ≠ 0 := by
      intro h
      simpa [h, eligible_zero] using he.1
    have hg : 0 < x.1.1 ∧ x.1.1 ≤ 2 / (n : ℝ) ^ 2 ∧ x.1.2 ≤ 0 := by
      simpa [eligible, hn] using he.1
    have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have ht : 0 < (2 : ℝ) / (n : ℝ) ^ 2 := by positivity
    have hc : x.1.1 + (-4 / (n : ℝ) ^ 2) < 0 := by
      have hh : (-4 : ℝ) / (n : ℝ) ^ 2 = -2 * (2 / (n : ℝ) ^ 2) := by ring
      rw [hh]
      linarith [hg.2.1]
    simp [etaHat, realize, perturbation_apply, hx, theta, rawBaseline,
      not_le_of_gt hg.1, hc.le, hg.2.2]
  · have he : etaHat n ω x = rawBaseline x := by
      simp [etaHat, realize, perturbation_apply, hx, rawBaseline]
    simpa only [he, indicator_of_notMem hx] using! (sub_self (theta (rawBaseline x)))

private theorem measurableSet_joint_activeSet (n : ℕ) :
    MeasurableSet {p : Sample × Data | p.2 ∈ activeSet n p.1} := by
  have he : {p : Sample × Data | p.2 ∈ activeSet n p.1} =
      {p | p.2 ∈ eligible n} ∩ ⋃ j : Fin (binCount n),
        {p | p.1 ∈ hitSet n j} ∩ {p | p.2 ∈ scoreBin n j} := by
    ext p
    simp [mem_activeSet_iff, mem_mask_iff, scoreBin, eq_comm]
  rw [he]
  apply ((measurableSet_eligible n).preimage measurable_snd).inter
  apply MeasurableSet.iUnion
  intro j
  exact ((measurableSet_hitSet n j).preimage measurable_fst).inter
    ((measurableSet_scoreBin n j).preimage measurable_snd)

theorem measurable_actual_joint_criterion (n : ℕ) :
    Measurable (fun p : Sample × Data ↦ theta (etaHat n p.1 p.2)) := by
  have hm : Measurable (fun p : Sample × Data ↦
      ({q : Sample × Data | q.2 ∈ activeSet n q.1}).indicator (1 : Sample × Data → ℝ) p) :=
    measurable_const.indicator (measurableSet_joint_activeSet n)
  have he : (fun p : Sample × Data ↦ etaHat n p.1 p.2) =
      fun p ↦ (p.2.1.1 + (-4 / (n : ℝ) ^ 2) *
        ({q : Sample × Data | q.2 ∈ activeSet n q.1}).indicator 1 p, p.2.1.2) := by
    funext p
    by_cases hp : p.2 ∈ activeSet n p.1 <;>
      simp [etaHat, realize, perturbation_apply, hp]
  apply measurable_theta.comp
  rw [he]
  exact ((measurable_fst.comp (measurable_fst.comp measurable_snd)).add
    (hm.const_mul _)).prodMk (measurable_snd.comp (measurable_fst.comp measurable_snd))

theorem integrable_actual_difference (n : ℕ) (ω : Sample) :
    Integrable (fun x ↦ theta (etaHat n ω x) - theta (rawBaseline x)) dataLaw := by
  simp_rw [theta_crossing]
  exact (integrable_const (1 : ℝ)).indicator (measurableSet_activeSet n ω)

theorem integral_actual_difference (n : ℕ) (ω : Sample) :
    (∫ x, theta (etaHat n ω x) - theta (rawBaseline x) ∂dataLaw) =
      dataLaw.real (activeSet n ω) := by
  simp_rw [theta_crossing]
  exact integral_indicator_one (measurableSet_activeSet n ω)

private theorem sqrt_inv_mul_nat (n : ℕ) :
    (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) = Real.sqrt (n : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  · have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
    calc
      (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) =
          (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      _ = Real.sqrt (n : ℝ) := by
        rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

noncomputable def countStatistic (n : ℕ) (ω : Sample) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ i : Fin n, (eligible n).indicator (1 : Data → ℝ) (ω i)

noncomputable def originalStatistic (n : ℕ) (ω : Sample) : ℝ :=
  empProc dataLaw (fun x ↦ theta (etaHat n ω x) - theta (rawBaseline x)) (fun i : Fin n ↦ ω i)

theorem originalStatistic_centered (n : ℕ) (ω : Sample) :
    originalStatistic n ω = countStatistic n ω - Real.sqrt n * dataLaw.real (activeSet n ω) := by
  classical
  have hi (i : Fin n) : (activeSet n ω).indicator (1 : Data → ℝ) (ω i) =
      (eligible n).indicator (1 : Data → ℝ) (ω i) := by
    by_cases h : ω i ∈ eligible n
    · simp [h, (original_observation_mem_active_iff n ω i).2 h]
    · have hn : ω (i : ℕ) ∉ activeSet n ω :=
        fun h' ↦ h ((original_observation_mem_active_iff n ω i).1 h')
      simp only [indicator_of_notMem hn, indicator_of_notMem h]
  unfold originalStatistic empProc
  simp_rw [theta_crossing, integral_indicator_one (measurableSet_activeSet n ω), hi]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sub, ← mul_assoc, sqrt_inv_mul_nat]
  rfl

theorem originalStatistic_zero (ω : Sample) : originalStatistic 0 ω = 0 := by
  simp [originalStatistic, empProc]

theorem measurable_countStatistic (n : ℕ) : Measurable (countStatistic n) := by
  classical
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i hi
  exact (measurable_const.indicator (measurableSet_eligible n)).comp
    (measurable_pi_apply (i : ℕ))

theorem measurable_originalStatistic (n : ℕ) : Measurable (originalStatistic n) := by
  have he : originalStatistic n = fun ω : Sample ↦
      countStatistic n ω - Real.sqrt n * dataLaw.real (activeSet n ω) :=
    funext (originalStatistic_centered n)
  rw [he]
  exact (measurable_countStatistic n).sub
    ((measurable_population_mask_mass n).const_mul _)

theorem centered_gap_nonneg (n : ℕ) (ω : Sample) :
    0 ≤ countStatistic n ω - originalStatistic n ω := by
  rw [originalStatistic_centered]
  have hp : 0 ≤ dataLaw.real (activeSet n ω) := measureReal_nonneg
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

theorem centered_gap_le (n : ℕ) (ω : Sample) :
    countStatistic n ω - originalStatistic n ω ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [originalStatistic_centered]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hs := Real.sq_sqrt hn
  have hsn := Real.sqrt_nonneg (n : ℝ)
  have hnum : Real.sqrt n * (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) - Real.sqrt n)]
  have hbound := mul_le_mul_of_nonneg_left (population_mask_mass_le n ω) hsn
  have hM : (binCount n : ℝ) = ((n : ℝ) + 1) ^ 4 := by simp [binCount]
  rw [hM] at hbound
  have hd : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  have hquot : Real.sqrt n * ((n : ℝ) / ((n : ℝ) + 1) ^ 4) ≤
      1 / ((n : ℝ) + 1) ^ 2 := by
    apply (le_div_iff₀ hd).2
    have he : Real.sqrt n * ((n : ℝ) / ((n : ℝ) + 1) ^ 4) *
        ((n : ℝ) + 1) ^ 2 = (Real.sqrt n * n) / ((n : ℝ) + 1) ^ 2 := by
      field_simp
    rw [he]
    exact (div_le_one hd).2 hnum
  nlinarith

theorem centered_gap_le_quarter (n : ℕ) (hn : 0 < n) (ω : Sample) :
    countStatistic n ω - originalStatistic n ω ≤ 1 / 4 := by
  apply (centered_gap_le n ω).trans
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  apply (div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 4)).2
  nlinarith

noncomputable def normalizedPerturbation (n : ℕ) (ω : Sample) : perturbations :=
  Real.sqrt n • perturbation n ω

theorem measurable_normalizedPerturbation (n : ℕ) : Measurable (normalizedPerturbation n) := by
  classical
  let f : Finset (Fin (binCount n)) → perturbations :=
    fun s ↦ Real.sqrt n • ((-4 / (n : ℝ) ^ 2) • ∑ j ∈ s, basisProfile n j)
  have he : normalizedPerturbation n = f ∘ mask n := by
    funext ω
    rfl
  rw [he]
  exact (measurable_of_finite f).comp (measurable_mask n)

theorem norm_normalizedPerturbation_le (n : ℕ) (hn : 0 < n) (ω : Sample) :
    ‖normalizedPerturbation n ω‖ ≤ 4 / ((n : ℝ) * Real.sqrt n) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have he : Real.sqrt n * (4 / (n : ℝ) ^ 2) = 4 / ((n : ℝ) * Real.sqrt n) := by
    field_simp
    nlinarith [Real.sq_sqrt hnR.le]
  unfold normalizedPerturbation
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.le]
  exact (mul_le_mul_of_nonneg_left (norm_perturbation_le n ω) hs.le).trans_eq he

private theorem norm_normalizedPerturbation_le_inv (n : ℕ) (hn : 0 < n) (ω : Sample) :
    ‖normalizedPerturbation n ω‖ ≤ 4 / (n : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : Real.sqrt (n : ℝ) ≤ n := Real.sqrt_le_self_iff.2 (Or.inr hnR)
  have he : (n : ℝ) * (4 / (n : ℝ) ^ 2) = 4 / (n : ℝ) := by field_simp
  unfold normalizedPerturbation
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    Real.sqrt n * ‖perturbation n ω‖ ≤ Real.sqrt n * (4 / (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_perturbation_le n ω) (Real.sqrt_nonneg _)
    _ ≤ (n : ℝ) * (4 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := he

theorem weakConv_normalizedPerturbation :
    WeakConv (fun _ : ℕ ↦ sampleLaw) normalizedPerturbation atTop (Measure.dirac 0) := by
  apply (weakConv_dirac_iff (0 : perturbations)).2
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
  have hb : ∀ᶠ n in atTop, ∀ ω : Sample, ‖normalizedPerturbation n ω‖ < ε := by
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn ω
    have hn1 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn1
    have hlarge : 4 / ε < (n : ℝ) := hN.trans_le (by exact_mod_cast hnN)
    have hquot : (4 : ℝ) / n < ε := (div_lt_iff₀ hnR).2 (by
      have h := (div_lt_iff₀ hε).1 hlarge
      nlinarith)
    exact (norm_normalizedPerturbation_le_inv n hn1 ω).trans_lt hquot
  apply tendsto_const_nhds.congr'
  filter_upwards [hb] with n hn
  have he : {ω : Sample | ε < dist (normalizedPerturbation n ω) 0} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, dist_zero_right]
    exact (hn ω).le
  change (0 : ℝ≥0∞) = sampleLaw {ω | ε < dist (normalizedPerturbation n ω) 0}
  rw [he, measure_empty]

theorem tight_dirac_limit : IsTightMeasureSet {Measure.dirac (0 : perturbations)} := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2
  intro ε hε
  refine ⟨{0}, isCompact_singleton, ?_⟩
  intro μ hμ
  have hm : μ = Measure.dirac (0 : perturbations) := mem_singleton_iff.1 hμ
  subst μ
  have hn : (0 : perturbations) ∉ ({0} : Set perturbations)ᶜ := by simp
  rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl, indicator_of_notMem hn]
  exact zero_le

def limitCarrier : Set perturbations := {0}

theorem isCompact_limitCarrier : IsCompact limitCarrier := isCompact_singleton

theorem isSigmaCompact_limitCarrier : IsSigmaCompact limitCarrier :=
  isCompact_limitCarrier.isSigmaCompact

theorem dirac_limitCarrier : Measure.dirac (0 : perturbations) limitCarrier = 1 := by
  change Measure.dirac (0 : perturbations) {0} = 1
  rw [Measure.dirac_apply' _ (measurableSet_singleton (0 : perturbations)),
    indicator_of_mem (mem_singleton (0 : perturbations))]
  rfl

def directionEval (b : perturbations) (x : Data) : ℝ × ℝ := (b.1 x, 0)

theorem directionEval_zero (x : Data) : directionEval 0 x = 0 := rfl

noncomputable def normalizedRawProfiles (n : ℕ) (ω : Sample) : LInf Data × LInf Data :=
  ((normalizedPerturbation n ω).1, 0)

theorem measurable_normalizedRawProfiles (n : ℕ) :
    @Measurable Sample (LInf Data × LInf Data) inferInstance (borel _)
      (normalizedRawProfiles n) := by
  let : MeasurableSpace (LInf Data × LInf Data) := borel _
  let : BorelSpace (LInf Data × LInf Data) := ⟨rfl⟩
  have hm : Measurable (fun ω : Sample ↦ (normalizedPerturbation n ω).1) :=
    measurable_subtype_coe.comp (measurable_normalizedPerturbation n)
  exact (continuous_id.prodMk continuous_const).measurable.comp hm

theorem normalizedRawProfiles_eval (n : ℕ) (ω : Sample) (x : Data) :
    ((normalizedRawProfiles n ω).1 x, (normalizedRawProfiles n ω).2 x) =
      Real.sqrt n • (etaHat n ω x - rawBaseline x) := by
  simp [normalizedRawProfiles, normalizedPerturbation, etaHat, realize, rawBaseline,
    lp.coeFn_smul, smul_eq_mul, Prod.smul_mk, Prod.sub_def]

theorem norm_normalizedRawProfiles (n : ℕ) (ω : Sample) :
    ‖normalizedRawProfiles n ω‖ = ‖normalizedPerturbation n ω‖ := by
  simp [normalizedRawProfiles, Prod.norm_def]

private noncomputable def firstCoordinateProfile (g : LInf Data) :
    lp (fun _ : Data ↦ ℝ × ℝ) ∞ := by
  refine ⟨fun x ↦ (g x, 0), memℓp_infty_iff.2 ⟨‖g‖, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  simpa [Prod.norm_def, max_eq_left (norm_nonneg _)] using
    lp.norm_apply_le_norm ENNReal.top_ne_zero g x

private theorem norm_firstCoordinateProfile (g : LInf Data) :
    ‖firstCoordinateProfile g‖ = ‖g‖ := by
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro x
    simpa [firstCoordinateProfile, Prod.norm_def, max_eq_left (norm_nonneg _)] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero g x
  · apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro x
    simpa [firstCoordinateProfile, Prod.norm_def, max_eq_left (norm_nonneg _)] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero (firstCoordinateProfile g) x

private noncomputable def firstCoordinateLinear :
    LInf Data →ₗ[ℝ] lp (fun _ : Data ↦ ℝ × ℝ) ∞ where
  toFun := firstCoordinateProfile
  map_add' := by
    intro f g
    apply lp.ext
    funext x
    have h := PreLp.add_apply
      (x := (fun y : Data ↦ (f y, 0) : PreLp (fun _ : Data ↦ ℝ × ℝ)))
      (y := (fun y : Data ↦ (g y, 0) : PreLp (fun _ : Data ↦ ℝ × ℝ))) (i := x)
    simpa [firstCoordinateProfile] using! h.symm
  map_smul' := by
    intro c f
    ext x <;> simp [firstCoordinateProfile, lp.coeFn_smul, Pi.smul_apply]

private noncomputable def firstCoordinateCLM :
    LInf Data →L[ℝ] lp (fun _ : Data ↦ ℝ × ℝ) ∞ :=
  firstCoordinateLinear.mkContinuous 1 fun g ↦ by
    simpa only [one_mul, firstCoordinateLinear] using! (norm_firstCoordinateProfile g).le

noncomputable def normalizedRawVectorProfile (n : ℕ) (ω : Sample) :
    lp (fun _ : Data ↦ ℝ × ℝ) ∞ :=
  firstCoordinateProfile (normalizedRawProfiles n ω).1

theorem normalizedRawVectorProfile_eval (n : ℕ) (ω : Sample) (x : Data) :
    normalizedRawVectorProfile n ω x = Real.sqrt n • (etaHat n ω x - rawBaseline x) := by
  exact normalizedRawProfiles_eval n ω x

theorem measurable_normalizedRawVectorProfile (n : ℕ) :
    @Measurable Sample (lp (fun _ : Data ↦ ℝ × ℝ) ∞) inferInstance (borel _)
      (normalizedRawVectorProfile n) := by
  let : MeasurableSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := borel _
  let : BorelSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := ⟨rfl⟩
  exact firstCoordinateCLM.continuous.measurable.comp
    (measurable_subtype_coe.comp (measurable_normalizedPerturbation n))

theorem actual_uniform_product_vector_norm (n : ℕ) (ω : Sample) :
    ‖normalizedRawVectorProfile n ω‖ = ‖normalizedPerturbation n ω‖ := by
  unfold normalizedRawVectorProfile
  rw [norm_firstCoordinateProfile]
  rfl

theorem weakConv_normalizedRawVectorProfile :
    let : MeasurableSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := borel _
    let : BorelSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := ⟨rfl⟩
    WeakConv (fun _ : ℕ ↦ sampleLaw) normalizedRawVectorProfile atTop (Measure.dirac 0) := by
  let : MeasurableSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := borel _
  let : BorelSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := ⟨rfl⟩
  apply (weakConv_dirac_iff (0 : lp (fun _ : Data ↦ ℝ × ℝ) ∞)).2
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
  have hb : ∀ᶠ n in atTop, ∀ ω : Sample, ‖normalizedRawVectorProfile n ω‖ < ε := by
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn ω
    have hn1 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn1
    have hlarge : 4 / ε < (n : ℝ) := hN.trans_le (by exact_mod_cast hnN)
    have hquot : (4 : ℝ) / n < ε := (div_lt_iff₀ hnR).2 (by
      have h := (div_lt_iff₀ hε).1 hlarge
      nlinarith)
    rw [actual_uniform_product_vector_norm]
    exact (norm_normalizedPerturbation_le_inv n hn1 ω).trans_lt hquot
  apply tendsto_const_nhds.congr'
  filter_upwards [hb] with n hn
  have he : {ω : Sample | ε < dist (normalizedRawVectorProfile n ω) 0} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, dist_zero_right]
    exact (hn ω).le
  change (0 : ℝ≥0∞) = sampleLaw {ω | ε < dist (normalizedRawVectorProfile n ω) 0}
  rw [he, measure_empty]

def rawLimitCarrier : Set (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := {0}

theorem isSigmaCompact_rawLimitCarrier : IsSigmaCompact rawLimitCarrier :=
  isCompact_singleton.isSigmaCompact

theorem raw_dirac_limitCarrier :
    let : MeasurableSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := borel _
    Measure.dirac (0 : lp (fun _ : Data ↦ ℝ × ℝ) ∞) rawLimitCarrier = 1 := by
  let : MeasurableSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := borel _
  let : BorelSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := ⟨rfl⟩
  simp [rawLimitCarrier]

theorem tight_raw_dirac_limit :
    let : MeasurableSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := borel _
    IsTightMeasureSet {Measure.dirac (0 : lp (fun _ : Data ↦ ℝ × ℝ) ∞)} := by
  let : MeasurableSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := borel _
  let : BorelSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := ⟨rfl⟩
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2
  intro ε hε
  refine ⟨{0}, isCompact_singleton, ?_⟩
  intro μ hμ
  have hm : μ = Measure.dirac (0 : lp (fun _ : Data ↦ ℝ × ℝ) ∞) :=
    mem_singleton_iff.1 hμ
  subst μ
  have hn : (0 : lp (fun _ : Data ↦ ℝ × ℝ) ∞) ∉
      ({0} : Set (lp (fun _ : Data ↦ ℝ × ℝ) ∞))ᶜ := by simp
  rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl, indicator_of_notMem hn]
  exact zero_le

noncomputable def limitKernel : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  Kernel.const _ (Measure.dirac 0)

instance isMarkovKernel_limitKernel : IsMarkovKernel limitKernel :=
  inferInstanceAs (IsMarkovKernel (Kernel.const (ℝ × ℝ) (Measure.dirac (0 : ℝ × ℝ))))

theorem weaklyContinuous_limitKernel : IsWeaklyContinuous limitKernel :=
  isWeaklyContinuous_const _

theorem map_dataLaw_rawBaseline : dataLaw.map rawBaseline = jointLaw := by
  change (jointLaw.prod SingletonSpikes.uniformLaw).map Prod.fst = jointLaw
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem joint_limit_direction_disintegration :
    dataLaw.map (fun x ↦ (rawBaseline x, directionEval 0 x)) =
      jointLaw ⊗ₘ limitKernel := by
  rw [limitKernel, Measure.compProd_const, Measure.prod_dirac]
  rw [← map_dataLaw_rawBaseline, Measure.map_map (by fun_prop) measurable_rawBaseline]
  rfl

theorem conditional_direction_on_carrier (b : perturbations) (hb : b ∈ limitCarrier) :
    dataLaw.map (fun x ↦ (rawBaseline x, directionEval b x)) = jointLaw ⊗ₘ limitKernel := by
  have hb0 : b = 0 := by simpa [limitCarrier] using hb
  subst b
  exact joint_limit_direction_disintegration

theorem conditional_raw_direction_on_carrier (b : lp (fun _ : Data ↦ ℝ × ℝ) ∞)
    (hb : b ∈ rawLimitCarrier) :
    dataLaw.map (fun x ↦ (rawBaseline x, b x)) = jointLaw ⊗ₘ limitKernel := by
  have hb0 : b = 0 := by simpa [rawLimitCarrier] using hb
  subst b
  exact joint_limit_direction_disintegration

theorem rawBaseline_second_unbounded (R : ℝ) :
    0 < dataLaw {x | (rawBaseline x).2 < -R} := by
  have hs : MeasurableSet {z : ℝ × ℝ | z.2 < -R} :=
    measurableSet_lt measurable_snd measurable_const
  change 0 < dataLaw (rawBaseline ⁻¹' {z : ℝ × ℝ | z.2 < -R})
  rw [← Measure.map_apply measurable_rawBaseline hs, map_dataLaw_rawBaseline]
  exact jointLaw_second_unbounded_below R

theorem not_ae_bounded_rawBaseline : ¬ ∃ R : ℝ, ∀ᵐ x ∂dataLaw, ‖rawBaseline x‖ ≤ R := by
  rintro ⟨R, hR⟩
  have hz : dataLaw {x | (rawBaseline x).2 < -R} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hR] with x hx
    intro hn
    have hs : ‖(rawBaseline x).2‖ ≤ ‖rawBaseline x‖ := by
      rw [Prod.norm_def]
      exact le_max_right _ _
    have hb : |(rawBaseline x).2| ≤ R := hs.trans hx
    exact (not_lt_of_ge (abs_le.1 hb).1) hn
  exact (ne_of_gt (rawBaseline_second_unbounded R)) hz

theorem measurable_observation (i : ℕ) : Measurable (fun ω : Sample ↦ ω i) :=
  measurable_pi_apply i

theorem iid_observations : iIndepFun (fun i (ω : Sample) ↦ ω i) sampleLaw :=
  iIndepFun_canonSample dataLaw

theorem law_observation (i : ℕ) : sampleLaw.map (fun ω : Sample ↦ ω i) = dataLaw :=
  map_canonSample dataLaw i

private noncomputable def observationIndicator (n i : ℕ) (ω : Sample) : ℝ :=
  (eligible n).indicator (1 : Data → ℝ) (ω i)

private theorem measurable_observationIndicator (n i : ℕ) :
    Measurable (observationIndicator n i) :=
  (measurable_const.indicator (measurableSet_eligible n)).comp (measurable_observation i)

private theorem abs_observationIndicator_le (n i : ℕ) (ω : Sample) :
    |observationIndicator n i ω| ≤ 1 := by
  classical
  by_cases h : ω i ∈ eligible n <;> simp [observationIndicator, h]

private theorem memLp_observationIndicator (n i : ℕ) :
    MemLp (observationIndicator n i) 2 sampleLaw :=
  MemLp.of_bound (measurable_observationIndicator n i).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs] using abs_observationIndicator_le n i ω)

private theorem integrable_observationIndicator (n i : ℕ) :
    Integrable (observationIndicator n i) sampleLaw :=
  Integrable.of_bound (measurable_observationIndicator n i).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs] using abs_observationIndicator_le n i ω)

private theorem integral_observationIndicator (n i : ℕ) :
    (∫ ω, observationIndicator n i ω ∂sampleLaw) = dataLaw.real (eligible n) := by
  have h := integral_map (μ := sampleLaw) (measurable_observation i).aemeasurable
    (f := (eligible n).indicator (1 : Data → ℝ)) (by
      rw [law_observation]
      exact (measurable_const.indicator (measurableSet_eligible n)).aestronglyMeasurable)
  rw [law_observation, integral_indicator_one (measurableSet_eligible n)] at h
  exact h.symm

private theorem variance_observationIndicator (n i : ℕ) :
    Var[observationIndicator n i; sampleLaw] =
      dataLaw.real (eligible n) * (1 - dataLaw.real (eligible n)) := by
  classical
  have he : (observationIndicator n i) ^ 2 = observationIndicator n i := by
    funext ω
    by_cases h : ω i ∈ eligible n <;> simp [observationIndicator, h]
  rw [variance_eq_sub (memLp_observationIndicator n i), he, integral_observationIndicator]
  ring

theorem memLp_countStatistic (n : ℕ) : MemLp (countStatistic n) 2 sampleLaw := by
  have hs : MemLp (fun ω ↦ ∑ i : Fin n, observationIndicator n i ω) 2 sampleLaw :=
    memLp_finsetSum Finset.univ fun i _ ↦ memLp_observationIndicator n i
  exact hs.const_mul (Real.sqrt n)⁻¹

theorem integral_countStatistic (n : ℕ) :
    (∫ ω, countStatistic n ω ∂sampleLaw) = Real.sqrt n * dataLaw.real (eligible n) := by
  have hs : (∫ ω, ∑ i : Fin n, observationIndicator n i ω ∂sampleLaw) =
      ∑ i : Fin n, ∫ ω, observationIndicator n i ω ∂sampleLaw :=
    integral_finsetSum Finset.univ fun i _ ↦ integrable_observationIndicator n i
  change (∫ ω, (Real.sqrt n)⁻¹ * ∑ i : Fin n, observationIndicator n i ω ∂sampleLaw) = _
  rw [integral_const_mul, hs]
  simp_rw [integral_observationIndicator]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, sqrt_inv_mul_nat]

theorem variance_countStatistic (n : ℕ) (hn : 0 < n) :
    Var[countStatistic n; sampleLaw] =
      dataLaw.real (eligible n) * (1 - dataLaw.real (eligible n)) := by
  have hi := iid_observations.precomp (g := (Fin.val : Fin n → ℕ)) Fin.val_injective
  have hind : iIndepFun (fun i : Fin n ↦ observationIndicator n i) sampleLaw :=
    hi.comp (fun _ ↦ (eligible n).indicator (1 : Data → ℝ))
      (fun _ ↦ measurable_const.indicator (measurableSet_eligible n))
  have hsum : (∑ i : Fin n, observationIndicator n i) =
      (fun ω : Sample ↦ ∑ i : Fin n, observationIndicator n i ω) := by
    funext ω
    exact Finset.sum_apply ω Finset.univ (fun i : Fin n ↦ observationIndicator n i)
  have hv : Var[(fun ω ↦ ∑ i : Fin n, observationIndicator n i ω); sampleLaw] =
      ∑ i : Fin n, Var[observationIndicator n i; sampleLaw] := by
    have h := IndepFun.variance_sum (s := (Finset.univ : Finset (Fin n)))
      (X := fun i : Fin n ↦ observationIndicator n i)
      (fun i _ ↦ memLp_observationIndicator n i)
      (fun i _ j _ hij ↦ hind.indepFun hij)
    rw [hsum] at h
    exact h
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hc : (Real.sqrt (n : ℝ))⁻¹ ^ 2 * (n : ℝ) = 1 := by
    calc
      (Real.sqrt (n : ℝ))⁻¹ ^ 2 * (n : ℝ) =
          (Real.sqrt (n : ℝ))⁻¹ ^ 2 * Real.sqrt (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hnR.le]
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs.ne', one_pow]
  change Var[(fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, observationIndicator n i ω);
    sampleLaw] = _
  rw [variance_const_mul, hv]
  simp_rw [variance_observationIndicator]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, hc, one_mul]

theorem variance_countStatistic_le (n : ℕ) (hn : 0 < n) :
    Var[countStatistic n; sampleLaw] ≤ 1 / 4 := by
  rw [variance_countStatistic n hn]
  nlinarith [sq_nonneg (dataLaw.real (eligible n) - 1 / 2)]

private theorem dataLaw_real_eligible (n : ℕ) (hn : n ≠ 0) :
    dataLaw.real (eligible n) = jointLaw.real
      {z : ℝ × ℝ | 0 < z.1 ∧ z.1 ≤ 2 / (n : ℝ) ^ 2 ∧ z.2 ≤ 0} := by
  have he : eligible n =
      {z : ℝ × ℝ | 0 < z.1 ∧ z.1 ≤ 2 / (n : ℝ) ^ 2 ∧ z.2 ≤ 0} ×ˢ (univ : Set ℝ) := by
    ext x
    simp [eligible, hn]
  rw [Measure.real, dataLaw, he, Measure.prod_prod, measure_univ, mul_one]
  rfl

private theorem subsequenceSize_pos (j : ℕ) : 0 < subsequenceSize j := by
  unfold subsequenceSize
  positivity

theorem integral_countStatistic_subsequence (j : ℕ) :
    (∫ ω, countStatistic (subsequenceSize j) ω ∂sampleLaw) = 2 := by
  rw [integral_countStatistic, dataLaw_real_eligible _ (subsequenceSize_pos j).ne']
  exact scaled_jointLaw_tail j

private theorem chebyshev_countStatistic_subsequence (j : ℕ) :
    sampleLaw {ω | countStatistic (subsequenceSize j) ω ≤ 5 / 4} ≤
      ENNReal.ofReal (4 / 9) := by
  have hc := meas_ge_le_variance_div_sq (memLp_countStatistic (subsequenceSize j))
    (by norm_num : (0 : ℝ) < 3 / 4)
  rw [integral_countStatistic_subsequence] at hc
  have he : {ω | countStatistic (subsequenceSize j) ω ≤ 5 / 4} ⊆
      {ω | 3 / 4 ≤ |countStatistic (subsequenceSize j) ω - 2|} := by
    intro ω hω
    change countStatistic (subsequenceSize j) ω ≤ (5 / 4 : ℝ) at hω
    change (3 / 4 : ℝ) ≤ |countStatistic (subsequenceSize j) ω - 2|
    have hn : countStatistic (subsequenceSize j) ω - 2 ≤ 0 := by linarith
    rw [abs_of_nonpos hn]
    linarith
  have hv := variance_countStatistic_le (subsequenceSize j) (subsequenceSize_pos j)
  have hr : Var[countStatistic (subsequenceSize j); sampleLaw] / (3 / 4) ^ 2 ≤ 4 / 9 := by
    calc
      Var[countStatistic (subsequenceSize j); sampleLaw] / (3 / 4) ^ 2 ≤
          (1 / 4) / (3 / 4) ^ 2 :=
        div_le_div_of_nonneg_right hv (sq_nonneg _)
      _ = 4 / 9 := by norm_num
  exact (measure_mono he).trans (hc.trans (ENNReal.ofReal_le_ofReal hr))

theorem originalStatistic_subsequence_lower (j : ℕ) :
    ENNReal.ofReal (5 / 9) ≤ sampleLaw {ω | 1 < originalStatistic (subsequenceSize j) ω} := by
  let a : Set Sample := {ω | countStatistic (subsequenceSize j) ω ≤ 5 / 4}
  have ha : MeasurableSet a :=
    measurableSet_le (measurable_countStatistic _) measurable_const
  have hc : sampleLaw aᶜ = 1 - sampleLaw a := by
    rw [measure_compl ha (measure_ne_top sampleLaw a), measure_univ]
  have h59 : ENNReal.ofReal (5 / 9) = 1 - ENNReal.ofReal (4 / 9) := by
    calc
      ENNReal.ofReal (5 / 9) = ENNReal.ofReal ((1 : ℝ) - 4 / 9) :=
        congrArg ENNReal.ofReal (by norm_num : (5 / 9 : ℝ) = 1 - 4 / 9)
      _ = 1 - ENNReal.ofReal (4 / 9) := by
        simpa only [ENNReal.ofReal_one] using
          (ENNReal.ofReal_sub (1 : ℝ) (q := 4 / 9) (by norm_num))
  have hl : ENNReal.ofReal (5 / 9) ≤ sampleLaw aᶜ := by
    calc
      ENNReal.ofReal (5 / 9) = 1 - ENNReal.ofReal (4 / 9) := h59
      _ ≤ 1 - sampleLaw a := tsub_le_tsub_left (chebyshev_countStatistic_subsequence j) 1
      _ = _ := hc.symm
  apply hl.trans
  apply measure_mono
  intro ω hω
  change ¬ (countStatistic (subsequenceSize j) ω ≤ (5 / 4 : ℝ)) at hω
  have hs : (5 / 4 : ℝ) < countStatistic (subsequenceSize j) ω := lt_of_not_ge hω
  have he := centered_gap_le_quarter (subsequenceSize j) (subsequenceSize_pos j) ω
  change (1 : ℝ) < originalStatistic (subsequenceSize j) ω
  linarith

noncomputable def originalAbsoluteSup (n : ℕ) (ω : Sample) : ℝ :=
  ⨆ _ : Unit, |originalStatistic n ω|

theorem originalAbsoluteSup_eq (n : ℕ) (ω : Sample) :
    originalAbsoluteSup n ω = |originalStatistic n ω| := by
  simp [originalAbsoluteSup]

theorem measurable_originalAbsoluteSup (n : ℕ) : Measurable (originalAbsoluteSup n) := by
  have hf : originalAbsoluteSup n = (fun ω : Sample ↦ |originalStatistic n ω|) := by
    funext ω
    exact originalAbsoluteSup_eq n ω
  rw [hf]
  simpa only [Real.norm_eq_abs] using (measurable_originalStatistic n).norm

theorem not_tendsto_originalAbsoluteSup :
    ¬ Tendsto (fun n : ℕ ↦ sampleLaw {ω | 1 < originalAbsoluteSup n ω}) atTop (𝓝 0) := by
  intro h
  have hc : Tendsto
      (fun j : ℕ ↦ sampleLaw {ω | 1 < originalAbsoluteSup (subsequenceSize j) ω})
      atTop (𝓝 (0 : ℝ≥0∞)) := h.comp tendsto_subsequenceSize
  have hl : ∀ j : ℕ, ENNReal.ofReal (5 / 9) ≤
      sampleLaw {ω | 1 < originalAbsoluteSup (subsequenceSize j) ω} := by
    intro j
    apply (originalStatistic_subsequence_lower j).trans
    apply measure_mono
    intro ω hω
    change (1 : ℝ) < originalStatistic (subsequenceSize j) ω at hω
    change (1 : ℝ) < originalAbsoluteSup (subsequenceSize j) ω
    rw [originalAbsoluteSup_eq]
    exact hω.trans_le (le_abs_self _)
  have hzero : ENNReal.ofReal (5 / 9) ≤ (0 : ℝ≥0∞) := ge_of_tendsto' hc hl
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (5 / 9) :=
    ENNReal.ofReal_pos.2 (by norm_num)
  exact (not_le_of_gt hpos) hzero

/-- The explicitly named affine difference-space premises for the joint-input reading
of Lemma 3.13.17 (p. 577). All objects here are the constructed actual objects. The raw
baseline is not an element of ordinary unweighted bounded functions. This predicate
contains no empirical conclusion or supplied probability-tail/weak-limit oracle. -/
structure AffineJointDifferencePremises : Prop where
  density_continuous : Continuous density
  density_nonnegative : ∀ z, 0 ≤ density z
  density_proper : Integrable density jointLebesgue
  density_integral : (∫ z, density z ∂jointLebesgue) = 1
  original_raw_law : dataLaw.map rawBaseline = jointLaw
  raw_measurable : Measurable rawBaseline
  raw_not_essentially_bounded : ¬ ∃ R : ℝ, ∀ᵐ x ∂dataLaw, ‖rawBaseline x‖ ≤ R
  perturbation_space_closed : IsClosed (perturbations : Set (LInf Data))
  all_admissible_criteria : ∀ b : perturbations, Measurable (fun x ↦ theta (realize b x))
  original_iid : iIndepFun (fun i (ω : Sample) ↦ ω i) sampleLaw
  original_marginals : ∀ i : ℕ, sampleLaw.map (fun ω : Sample ↦ ω i) = dataLaw
  profile_measurable : ∀ n : ℕ, Measurable (perturbation n)
  profile_finite_range : ∀ n : ℕ, (range (perturbation n)).Finite
  actual_joint_criterion : ∀ n : ℕ,
    Measurable (fun p : Sample × Data ↦ theta (etaHat n p.1 p.2))
  normalized_weak :
    WeakConv (fun _ : ℕ ↦ sampleLaw) normalizedPerturbation atTop (Measure.dirac 0)
  normalized_bound : ∀ (n : ℕ), 0 < n → ∀ ω : Sample,
    ‖normalizedPerturbation n ω‖ ≤ 4 / ((n : ℝ) * Real.sqrt n)
  raw_vector_identity : ∀ (n : ℕ) (ω : Sample) (x : Data),
    normalizedRawVectorProfile n ω x = Real.sqrt n • (etaHat n ω x - rawBaseline x)
  raw_uniform_norm_identity : ∀ (n : ℕ) (ω : Sample),
    ‖normalizedRawVectorProfile n ω‖ = ‖normalizedPerturbation n ω‖
  raw_norm_Borel_measurable : ∀ n : ℕ,
    @Measurable Sample (lp (fun _ : Data ↦ ℝ × ℝ) ∞) inferInstance (borel _)
      (normalizedRawVectorProfile n)
  raw_normalized_weak :
    let : MeasurableSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := borel _
    let : BorelSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := ⟨rfl⟩
    WeakConv (fun _ : ℕ ↦ sampleLaw) normalizedRawVectorProfile atTop (Measure.dirac 0)
  raw_carrier_sigma_compact : IsSigmaCompact rawLimitCarrier
  raw_carrier_mass_one :
    let : MeasurableSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := borel _
    Measure.dirac (0 : lp (fun _ : Data ↦ ℝ × ℝ) ∞) rawLimitCarrier = 1
  raw_tight_limit :
    let : MeasurableSpace (lp (fun _ : Data ↦ ℝ × ℝ) ∞) := borel _
    IsTightMeasureSet {Measure.dirac (0 : lp (fun _ : Data ↦ ℝ × ℝ) ∞)}
  tight_limit : IsTightMeasureSet {Measure.dirac (0 : perturbations)}
  carrier_sigma_compact : IsSigmaCompact limitCarrier
  carrier_mass_one : Measure.dirac (0 : perturbations) limitCarrier = 1
  conditional_joint_law : ∀ b ∈ limitCarrier,
    dataLaw.map (fun x ↦ (rawBaseline x, directionEval b x)) = jointLaw ⊗ₘ limitKernel
  conditional_raw_joint_law : ∀ b ∈ rawLimitCarrier,
    dataLaw.map (fun x ↦ (rawBaseline x, b x)) = jointLaw ⊗ₘ limitKernel
  conditional_proper_Markov : IsMarkovKernel limitKernel
  conditional_weak_continuity : IsWeaklyContinuous limitKernel
  survival_representation : ∀ z : ℝ × ℝ,
    theta z = (Measure.dirac (0 : ℝ × ℝ)).real (Ici z)
  survival_open_support :
    (Measure.dirac (0 : ℝ × ℝ)) ((Ioo (-1 : ℝ) 1) ×ˢ Ioo (-1 : ℝ) 1)ᶜ = 0
  finite_prefix_zero : ∀ ω : Sample, originalStatistic 0 ω = 0

/-- Every field of the named affine contract is derived from the actual density, bins,
canonical sample and finite masks. No field is a hypothesis of this theorem. -/
theorem affineJointDifferencePremises_hold : AffineJointDifferencePremises where
  density_continuous := continuous_density
  density_nonnegative := density_nonneg
  density_proper := integrable_density
  density_integral := integral_density
  original_raw_law := map_dataLaw_rawBaseline
  raw_measurable := measurable_rawBaseline
  raw_not_essentially_bounded := not_ae_bounded_rawBaseline
  perturbation_space_closed := isClosed_perturbations
  all_admissible_criteria := measurable_all_admissible_criteria
  original_iid := iid_observations
  original_marginals := law_observation
  profile_measurable := measurable_perturbation
  profile_finite_range := finite_range_perturbation
  actual_joint_criterion := measurable_actual_joint_criterion
  normalized_weak := weakConv_normalizedPerturbation
  normalized_bound := norm_normalizedPerturbation_le
  raw_vector_identity := normalizedRawVectorProfile_eval
  raw_uniform_norm_identity := actual_uniform_product_vector_norm
  raw_norm_Borel_measurable := measurable_normalizedRawVectorProfile
  raw_normalized_weak := weakConv_normalizedRawVectorProfile
  raw_carrier_sigma_compact := isSigmaCompact_rawLimitCarrier
  raw_carrier_mass_one := raw_dirac_limitCarrier
  raw_tight_limit := tight_raw_dirac_limit
  tight_limit := tight_dirac_limit
  carrier_sigma_compact := isSigmaCompact_limitCarrier
  carrier_mass_one := dirac_limitCarrier
  conditional_joint_law := conditional_direction_on_carrier
  conditional_raw_joint_law := conditional_raw_direction_on_carrier
  conditional_proper_Markov := isMarkovKernel_limitKernel
  conditional_weak_continuity := weaklyContinuous_limitKernel
  survival_representation := theta_survival
  survival_open_support := survival_measure_open_box
  finite_prefix_zero := originalStatistic_zero

/-- A complete actual counterexample to the NAMED affine difference-space contract:
all its premises hold, but the ORIGINAL singleton-survival absolute empirical supremum
does not converge to zero in outer probability. An ordinary/essentially bounded RAW
baseline convention excludes these objects. This is not an unqualified source verdict. -/
theorem affineJointDifferenceCounterexample :
    AffineJointDifferencePremises ∧
      ¬ Tendsto (fun n : ℕ ↦ sampleLaw {ω | 1 < originalAbsoluteSup n ω}) atTop (𝓝 0) :=
  ⟨affineJointDifferencePremises_hold, not_tendsto_originalAbsoluteSup⟩

end EmpiricalProcess.JointInputCounterexample
