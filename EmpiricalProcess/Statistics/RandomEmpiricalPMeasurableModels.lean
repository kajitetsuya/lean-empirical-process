/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableRate
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableSpikes
import EmpiricalProcess.VC.PermanenceClosure
import EmpiricalProcess.Donsker.UniformEntropyDiscrete

/-!
# Non-pointwise measurable classes with positive population radius

The examples distinguish the P-measurability assumptions of Theorem 2.14.2
(van der Vaart and Wellner (2023), pp. 331–332) from the sufficient pointwise
approximation criterion of Example 2.3.4 (p. 174). A common half-line component
retains positive population variance while singleton perturbations prevent a
countable pointwise approximating subclass.
-/

namespace EmpiricalProcess.PositiveSpikes

open MeasureTheory ProbabilityTheory Set Filter Topology
open SingletonSpikes
open scoped ENNReal NNReal

private noncomputable def offsetSpike (b c : ℝ → ℝ) (a : ℝ) (x : ℝ) : ℝ :=
  b x + c x * spike a x

private theorem offset_sum (b c : ℝ → ℝ) {n : ℕ} (e : Fin n → ℝ)
    (x : Fin n → ℝ) (a : ℝ) :
    (∑ i, e i * offsetSpike b c a (x i)) =
      (∑ i, e i * b (x i)) + ∑ i, if x i = a then e i * c (x i) else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : x i = a <;> simp [offsetSpike, spike, hi]
  ring

private theorem coefficient_sup_offset (b c : ℝ → ℝ) (n : ℕ)
    (e : Fin n → ℝ) (x : Fin n → ℝ) :
    (⨆ f ∈ range (offsetSpike b c), ‖∑ i, e i * f (x i)‖ₑ) =
      ‖∑ i, e i * b (x i)‖ₑ ⊔
        ⨆ j : Fin n, ‖(∑ i, e i * b (x i)) +
          ∑ i, if x i = x j then e i * c (x i) else 0‖ₑ := by
  classical
  refine le_antisymm (iSup₂_le fun f hf => ?_) (sup_le ?_ (iSup_le fun j => ?_))
  · obtain ⟨a, rfl⟩ := hf
    rw [offset_sum]
    by_cases ha : ∃ j, x j = a
    · obtain ⟨j, hj⟩ := ha
      rw [← hj]
      exact (le_iSup (fun j : Fin n => ‖(∑ i, e i * b (x i)) +
        ∑ i, if x i = x j then e i * c (x i) else 0‖ₑ) j).trans le_sup_right
    · have hx : ∀ i, x i ≠ a := fun i hi => ha ⟨i, hi⟩
      simpa only [hx, ite_false, Finset.sum_const_zero, add_zero] using
        (le_sup_left : ‖∑ i, e i * b (x i)‖ₑ ≤ _)
  · have hex : ∃ a : ℝ, a ∉ range x := by
      by_contra! h
      have he : range x = univ := eq_univ_of_forall h
      have hf := finite_range x
      rw [he] at hf
      exact infinite_univ hf
    obtain ⟨a, ha⟩ := hex
    have hx : ∀ i, x i ≠ a := fun i hi => ha ⟨i, hi⟩
    have h := le_iSup₂ (f := fun f (_ : f ∈ range (offsetSpike b c)) =>
      ‖∑ i, e i * f (x i)‖ₑ) (offsetSpike b c a) ⟨a, rfl⟩
    simpa only [offset_sum, hx, ite_false, Finset.sum_const_zero, add_zero] using h
  · have h := le_iSup₂ (f := fun f (_ : f ∈ range (offsetSpike b c)) =>
      ‖∑ i, e i * f (x i)‖ₑ) (offsetSpike b c (x j)) ⟨x j, rfl⟩
    simpa only [offset_sum] using h

private theorem isPMeasurableClass_offset (P : Measure ℝ) {b c : ℝ → ℝ}
    (hb : Measurable b) (hc : Measurable c) :
    IsPMeasurableClass P (range (offsetSpike b c)) := by
  refine ⟨?_, fun n e => ?_⟩
  · rintro f ⟨a, rfl⟩
    exact hb.add (hc.mul (measurable_const.indicator (measurableSet_singleton a)))
  have hB : Measurable fun x : Fin n → ℝ => ∑ i, e i * b (x i) :=
    Finset.measurable_sum _ fun i _ => (hb.comp (measurable_pi_apply i)).const_mul _
  have hC : ∀ j : Fin n, Measurable fun x : Fin n → ℝ =>
      ∑ i, if x i = x j then e i * c (x i) else 0 := by
    intro j
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i)
      (measurable_pi_apply j)) ((hc.comp (measurable_pi_apply i)).const_mul _)
      measurable_const
  have h := hB.eNorm.sup (Measurable.iSup fun j => (hB.add (hC j)).eNorm)
  simp_rw [coefficient_sup_offset]
  convert h.aemeasurable using 1

private theorem sqImage_offset (b c : ℝ → ℝ) :
    (fun f x => f x ^ 2) '' range (offsetSpike b c) =
      range (offsetSpike (fun x => b x ^ 2) (fun x => 2 * b x * c x + c x ^ 2)) := by
  have he : ∀ a, (fun x => offsetSpike b c a x ^ 2) =
      offsetSpike (fun x => b x ^ 2) (fun x => 2 * b x * c x + c x ^ 2) a := by
    intro a
    ext x
    by_cases hx : x = a <;> simp [offsetSpike, spike, hx]
    ring
  ext f
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (he a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨offsetSpike b c a, ⟨a, rfl⟩, he a⟩

private noncomputable def common (x : ℝ) : ℝ :=
  (Iic (1 / 2 : ℝ)).indicator (fun _ => 1) x

private theorem measurable_common : Measurable common :=
  measurable_const.indicator measurableSet_Iic

/-- Positive-radius nonvacuity model for Theorem 2.14.2 (pp. 331–332): a half-line
component plus a singleton perturbation, each with coefficient one half. -/
noncomputable def positiveSpike (a : ℝ) (x : ℝ) : ℝ := (common x + spike a x) / 2

/-- The uncountable positive-radius class in the Theorem 2.14.2 (pp. 331–332) model. -/
noncomputable def positiveSpikes : Set (ℝ → ℝ) := range positiveSpike

private theorem positiveSpikes_eq_offset : positiveSpikes =
    range (offsetSpike (fun x => common x / 2) (fun _ => 1 / 2)) := by
  have he : positiveSpike = offsetSpike (fun x => common x / 2) (fun _ => 1 / 2) := by
    funext a x
    simp only [positiveSpike, offsetSpike]
    ring
  exact congrArg range he

/-- Definition 2.3.3 (p. 173) holds in the positive-radius Theorem 2.14.2 model
for every real input law; the finite coefficient formula includes the absent-label baseline. -/
theorem isPMeasurableClass_positiveSpikes (P : Measure ℝ) :
    IsPMeasurableClass P positiveSpikes := by
  rw [positiveSpikes_eq_offset]
  exact isPMeasurableClass_offset P (measurable_common.div_const 2) measurable_const

/-- The separate squared-class auxiliary hypothesis of Theorem 2.14.2 (p. 331)
is discharged by a finite coefficient formula, rather than inferred from class P-measurability. -/
theorem isPMeasurableClass_sq_positiveSpikes (P : Measure ℝ) :
    IsPMeasurableClass P ((fun f x => f x ^ 2) '' positiveSpikes) := by
  rw [positiveSpikes_eq_offset, sqImage_offset]
  exact isPMeasurableClass_offset P ((measurable_common.div_const 2).pow_const 2)
    (((measurable_common.div_const 2).const_mul 2).mul_const (1 / 2) |>.add
      measurable_const)

private theorem abs_positiveSpike_le_one (a x : ℝ) : |positiveSpike a x| ≤ 1 := by
  have hg : 0 ≤ common x ∧ common x ≤ 1 := by
    by_cases hx : x ≤ 1 / 2 <;> simp only [common, indicator_apply, mem_Iic, hx, ite_true,
      ite_false] <;> norm_num
  have hs : 0 ≤ spike a x ∧ spike a x ≤ 1 := by
    by_cases hx : x = a <;> simp [spike, hx]
  rw [positiveSpike, abs_of_nonneg (div_nonneg (add_nonneg hg.1 hs.1) (by norm_num))]
  linarith [hg.2, hs.2]

/-- This positive-radius Definition 2.3.3 model (p. 173) fails the countable
pointwise approximation condition of Example 2.3.4 (p. 174). -/
theorem not_isPointwiseMeasurable_positiveSpikes : ¬ IsPointwiseMeasurable positiveSpikes := by
  intro hp
  apply not_isPointwiseMeasurable_spikes
  obtain ⟨hm, G, hG, hGc, happ⟩ := hp
  let inv : (ℝ → ℝ) → ℝ → ℝ := fun f x => 2 * f x - common x
  have hinv : ∀ a, inv (positiveSpike a) = spike a := by
    intro a
    funext x
    dsimp [inv, positiveSpike]
    ring
  refine ⟨(isPMeasurableClass_spikes (0 : Measure ℝ)).1, inv '' G, ?_, hGc.image _, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨a, rfl⟩ := hG hf
    exact ⟨a, (hinv a).symm⟩
  · rintro f ⟨a, rfl⟩
    obtain ⟨g, hg, hlim⟩ := happ (positiveSpike a) ⟨a, rfl⟩
    refine ⟨fun n => inv (g n), fun n => ⟨g n, hg n, rfl⟩, fun x => ?_⟩
    have h := ((hlim x).const_mul 2).sub_const (common x)
    change Tendsto (fun n => inv (g n) x) atTop (𝓝 (spike a x))
    simpa only [← congrFun (hinv a) x] using h

/-- VC entropy of the positive-radius Theorem 2.14.2 model (pp. 331–332), from
the fixed-function and scalar permanence operations of Lemma 2.6.20 (p. 212). -/
theorem isVCSubgraph_positiveSpikes : IsVCSubgraph positiveSpikes := by
  have h := (isVCSubgraph_spikes.add_fun common).mul_fun (fun _ => (1 / 2 : ℝ))
  refine h.mono ?_
  rintro f ⟨a, rfl⟩
  refine ⟨spike a + common, ⟨spike a, ⟨a, rfl⟩, rfl⟩, ?_⟩
  funext x
  simp only [positiveSpike, Pi.mul_apply, Pi.add_apply]
  ring

/-- The positive-radius model satisfies a finite uniform-entropy hypothesis
in the packing convention used for Theorem 2.14.2 (pp. 331–332). -/
theorem uniformEntropyIntegral_positiveSpikes_ne_top (δ : ℝ) :
    uniformEntropyIntegral positiveSpikes (fun _ => 1) δ ≠ ⊤ := by
  apply uniformEntropyIntegral_ne_top_of_tendsto
    (tendsto_uniformEntropyIntegral_of_isVCClass isVCSubgraph_positiveSpikes
      (isPMeasurableClass_positiveSpikes (0 : Measure ℝ)).1 measurable_const
      (by rintro f ⟨a, rfl⟩ x; exact abs_positiveSpike_le_one a x))

/-- Every member of the positive-radius Theorem 2.14.2 model (pp. 331–332) has
population squared L2 norm one eighth under the atomless uniform input law. -/
theorem eLpNorm_positiveSpike_sq (a : ℝ) :
    eLpNorm (positiveSpike a) 2 uniformLaw ^ 2 = 1 / 8 := by
  have he : positiveSpike a =ᵐ[uniformLaw] (fun x => common x / 2) := by
    filter_upwards [uniformLaw.ae_ne a] with x hx
    simp [positiveSpike, spike, hx]
  rw [eLpNorm_congr_ae he, eLpNorm_two_sq_eq_lintegral
    (measurable_common.div_const 2).aestronglyMeasurable]
  have hfun : (fun x => ENNReal.ofReal ((common x / 2) ^ 2)) =
      (Iic (1 / 2 : ℝ)).indicator (fun _ => (1 / 4 : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ≤ 1 / 2 <;>
      simp only [common, indicator_apply, mem_Iic, hx, ite_true, ite_false] <;>
        norm_num [ENNReal.ofReal_div_of_pos]
  have hI : Iic (1 / 2 : ℝ) ∩ Icc 0 1 = Icc (0 : ℝ) (1 / 2) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · intro h
      exact ⟨h.2.1, h.1⟩
    · intro h
      exact ⟨h.2, h.1, by linarith [h.2]⟩
  rw [hfun, lintegral_indicator measurableSet_Iic, lintegral_const,
    Measure.restrict_apply_univ]
  norm_num [uniformLaw, Measure.restrict_apply measurableSet_Iic, hI, Real.volume_Icc,
    ENNReal.ofReal_div_of_pos]
  rw [← ENNReal.mul_inv (Or.inl (by norm_num : (4 : ℝ≥0∞) ≠ 0))
    (Or.inl ENNReal.ofNat_ne_top), show (4 : ℝ≥0∞) * 2 = 8 by norm_num]

/-- A fully discharged, non-pointwise measurable, positive-radius instance of
Theorem 2.14.2 (pp. 331–332). Its entropy term is finite at every radius. -/
theorem positiveSpikes_variance_bound {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => uniformLaw)
        (fun y => empProcSup uniformLaw positiveSpikes y) ≤
      4 * (1 + rademacherConst * uniformEntropyIntegral positiveSpikes (fun _ => 1) 2) *
        (1 + 8 * (1 + rademacherConst *
          uniformEntropyIntegral positiveSpikes (fun _ => 1) 2) /
          ENNReal.ofReal (Real.sqrt n)) := by
  have hvar : ∀ f ∈ positiveSpikes, eLpNorm f 2 uniformLaw ≤ 1 := by
    rintro f ⟨a, rfl⟩
    calc eLpNorm (positiveSpike a) 2 uniformLaw ≤ eLpNorm (1 : ℝ → ℝ) 2 uniformLaw :=
        eLpNorm_mono_real
          ((isPMeasurableClass_positiveSpikes uniformLaw).1 _ ⟨a, rfl⟩).aestronglyMeasurable
          (fun x => by rw [Real.norm_eq_abs]; exact abs_positiveSpike_le_one a x)
      _ = 1 := RandomEmpirical.eLpNorm_one_two_eq_one uniformLaw
  have h := outerLIntegral_empProcSup_le_of_pMeasurable_uniformEntropy_variance uniformLaw
    (isPMeasurableClass_positiveSpikes uniformLaw)
    (isPMeasurableClass_sq_positiveSpikes uniformLaw)
    (isPMeasurableClass_positiveSpikes uniformLaw).1 measurable_const
    (by rintro f ⟨a, rfl⟩ z; exact abs_positiveSpike_le_one a z) (by intro z; simp)
    (by simp [RandomEmpirical.eLpNorm_one_two_eq_one]) (by norm_num : (0 : ℝ) < 1)
    (by simpa only [ENNReal.ofReal_one, RandomEmpirical.eLpNorm_one_two_eq_one,
      mul_one] using hvar) hn
  simpa only [ENNReal.ofReal_one, RandomEmpirical.eLpNorm_one_two_eq_one, one_pow,
    one_mul, mul_one] using h

private noncomputable def scaledClass (c : ℝ) : Set (ℝ → ℝ) :=
  range (fun a x => c * positiveSpike a x)

private theorem scaledClass_eq_offset (c : ℝ) : scaledClass c =
    range (offsetSpike (fun x => c * common x / 2) (fun _ => c / 2)) := by
  have he : (fun a x => c * positiveSpike a x) =
      offsetSpike (fun x => c * common x / 2) (fun _ => c / 2) := by
    funext a x
    dsimp [positiveSpike, offsetSpike]
    ring
  exact congrArg range he

private theorem scaledClass_pMeasurable (P : Measure ℝ) (c : ℝ) :
    IsPMeasurableClass P (scaledClass c) ∧
      IsPMeasurableClass P ((fun f x => f x ^ 2) '' scaledClass c) := by
  rw [scaledClass_eq_offset]
  constructor
  · exact isPMeasurableClass_offset P
      ((measurable_common.const_mul c).div_const 2) measurable_const
  · rw [sqImage_offset]
    exact isPMeasurableClass_offset P
      (((measurable_common.const_mul c).div_const 2).pow_const 2)
      ((((measurable_common.const_mul c).div_const 2).const_mul 2).mul_const (c / 2)
        |>.add measurable_const)

private theorem pMeasurable_union (P : Measure ℝ) {A B : Set (ℝ → ℝ)}
    (hA : IsPMeasurableClass P A) (hB : IsPMeasurableClass P B) :
    IsPMeasurableClass P (A ∪ B) := by
  refine ⟨fun f hf => hf.elim (hA.1 f) (hB.1 f), fun n e => ?_⟩
  simp_rw [iSup_union]
  exact (hA.2 n e).sup (hB.2 n e)

private theorem pMeasurable_empty (P : Measure ℝ) :
    IsPMeasurableClass P (∅ : Set (ℝ → ℝ)) := by
  refine ⟨fun f hf => False.elim hf, fun n e => ?_⟩
  simp

private theorem norm_scaledClass_constant (c a : ℝ) :
    eLpNorm (fun x => c * positiveSpike a x) 2 uniformLaw =
      eLpNorm (fun x => c * common x / 2) 2 uniformLaw := by
  apply eLpNorm_congr_ae
  filter_upwards [uniformLaw.ae_ne a] with x hx
  simp [positiveSpike, spike, hx]
  ring

private theorem local_scaledClass_pMeasurable (c δ : ℝ) :
    IsPMeasurableClass uniformLaw
        {f | f ∈ scaledClass c ∧ eLpNorm f 2 uniformLaw ≤ ENNReal.ofReal δ} ∧
      IsPMeasurableClass uniformLaw ((fun f x => f x ^ 2) ''
        {f | f ∈ scaledClass c ∧ eLpNorm f 2 uniformLaw ≤ ENNReal.ofReal δ}) := by
  classical
  by_cases h : eLpNorm (fun x => c * common x / 2) 2 uniformLaw ≤ ENNReal.ofReal δ
  · have he : {f | f ∈ scaledClass c ∧ eLpNorm f 2 uniformLaw ≤ ENNReal.ofReal δ} =
        scaledClass c := by
      ext f
      constructor
      · exact fun hf => hf.1
      · intro hf
        refine ⟨hf, ?_⟩
        obtain ⟨a, rfl⟩ := hf
        rwa [norm_scaledClass_constant]
    rw [he]
    exact scaledClass_pMeasurable uniformLaw c
  · have he : {f | f ∈ scaledClass c ∧ eLpNorm f 2 uniformLaw ≤ ENNReal.ofReal δ} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro f ⟨hf, hn⟩
      obtain ⟨a, rfl⟩ := hf
      rw [norm_scaledClass_constant] at hn
      exact h hn
    rw [he, image_empty]
    exact ⟨pMeasurable_empty _, pMeasurable_empty _⟩

private theorem uniformEntropyIntegral_scalar_radius_le {G : Set (ℝ → ℝ)}
    {c : ℝ} (hc : 0 < c) (δ : ℝ) :
    uniformEntropyIntegral ((fun f x => c * f x) '' G) (fun _ => 1) (c * δ) ≤
      ENNReal.ofReal c * uniformEntropyIntegral G (fun _ => 1) δ := by
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  have hn : 0 < n := pos_of_eLpNorm_empiricalMeasure_ne_zero hy
  have : IsProbabilityMeasure (empiricalMeasure y) := isProbabilityMeasure_empiricalMeasure y hn
  have hone := RandomEmpirical.eLpNorm_one_two_eq_one (empiricalMeasure y)
  unfold sampleEntropyIntegral
  rw [hone, ENNReal.toReal_one]
  simp only [mul_one]
  rw [setLIntegral_Ioc_mul_left hc]
  have hp : ∀ u : ℝ, lpPackingNumber 2 (empiricalMeasure y)
      ((c * u).toNNReal : ℝ≥0∞) ((fun f x => c * f x) '' G) ≤
      lpPackingNumber 2 (empiricalMeasure y) (u.toNNReal : ℝ≥0∞) G := by
    intro u
    refine lpPackingNumber_le_of_mapsTo (fun f x => c⁻¹ * f x) ?_ ?_
    · rintro _ ⟨f, hf, rfl⟩
      convert hf using 1
      funext x
      field_simp
    · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hlt
      have hfg : (fun x => c * f x) - (fun x => c * g x) = c • (f - g) := by
        ext x
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hφ : (fun x => c⁻¹ * (c * f x)) -
          (fun x => c⁻¹ * (c * g x)) = f - g := by
        ext x
        simp only [Pi.sub_apply]
        field_simp
      simp only at hlt ⊢
      rw [hfg, eLpNorm_const_smul, Real.eNorm_eq_ofReal hc.le] at hlt
      rw [hφ]
      have he : ((c * u).toNNReal : ℝ≥0∞) =
          ENNReal.ofReal c * (u.toNNReal : ℝ≥0∞) := ENNReal.ofReal_mul hc.le
      rw [he] at hlt
      by_contra hle
      exact (not_le_of_gt hlt) (mul_le_mul_right (not_lt.1 hle) _)
  refine (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc
    (fun u _ => youngInv_mono _ (ENat.toENNReal_le.2 (hp u)))) _).trans ?_
  apply mul_le_mul_right
  simpa only [sampleEntropyIntegral, hone, ENNReal.toReal_one, mul_one] using
    sampleEntropyIntegral_le_uniform G (fun _ => 1) y (by rw [hone]; exact one_ne_zero) δ

private noncomputable def rateBase : Set (ℝ → ℝ) := scaledClass (1 / 2) ∪ scaledClass 1

private theorem vc_union_classes {α : Type*} {A B : Set (Set α)}
    (hA : IsVCClass A) (hB : IsVCClass B) : IsVCClass (A ∪ B) := by
  classical
  obtain ⟨a, ha⟩ := hA.exists_card_trace_le
  obtain ⟨b, hb⟩ := hB.exists_card_trace_le
  apply isVCClass_of_card_trace_le (k := a + b + 1)
  intro s
  by_cases hs : s = ∅
  · subst s
    have h := Finset.card_le_card (Finset.filter_subset
      (fun t : Finset α => ∃ c ∈ A ∪ B, ((∅ : Finset α) : Set α) ∩ c = (t : Set α))
      (∅ : Finset α).powerset)
    simpa only [trace, Finset.powerset_empty, Finset.card_singleton,
      Finset.card_empty, zero_add, one_pow] using h
  have he : trace (A ∪ B) s = trace A s ∪ trace B s := by
    ext t
    simp only [mem_trace, Finset.mem_union, mem_union]
    aesop
  have hpa : 0 < (s.card + 1) ^ a := by positivity
  have hpb : 0 < (s.card + 1) ^ b := by positivity
  have h1 : (trace A s).card ≤ (s.card + 1) ^ (a + b) := by
    rw [pow_add]
    nlinarith [ha s]
  have h2 : (trace B s).card ≤ (s.card + 1) ^ (a + b) := by
    rw [pow_add]
    nlinarith [hb s]
  rw [he]
  calc (trace A s ∪ trace B s).card ≤ (trace A s).card + (trace B s).card :=
      Finset.card_union_le _ _
    _ ≤ 2 * (s.card + 1) ^ (a + b) := by omega
    _ ≤ (s.card + 1) * (s.card + 1) ^ (a + b) := by
      apply Nat.mul_le_mul_right
      have : 0 < s.card := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hs)
      omega
    _ = (s.card + 1) ^ (a + b + 1) := by rw [pow_succ]; ring

private theorem rateBase_vc : IsVCSubgraph rateBase := by
  have hc : ∀ c : ℝ, IsVCSubgraph (scaledClass c) := by
    intro c
    refine (isVCSubgraph_positiveSpikes.mul_fun (fun _ => c)).mono ?_
    rintro f ⟨a, rfl⟩
    exact ⟨positiveSpike a, ⟨a, rfl⟩, by funext x; simp only [Pi.mul_apply]; ring⟩
  change IsVCClass (subgraph '' (scaledClass (1 / 2) ∪ scaledClass 1))
  rw [image_union]
  exact vc_union_classes (hc (1 / 2)) (hc 1)

private theorem rateBase_bound : ∀ f ∈ rateBase, ∀ x, |f x| ≤ (1 : ℝ) := by
  intro f hf x
  rcases hf with hf | hf <;> obtain ⟨a, rfl⟩ := hf
  · rw [abs_mul]
    have h := abs_positiveSpike_le_one a x
    norm_num
    linarith
  · simpa only [one_mul] using abs_positiveSpike_le_one a x

private theorem rateBase_pMeasurable : IsPMeasurableClass uniformLaw rateBase :=
  pMeasurable_union uniformLaw (scaledClass_pMeasurable uniformLaw (1 / 2)).1
    (scaledClass_pMeasurable uniformLaw 1).1

private theorem rateBase_entropy : uniformEntropyIntegral rateBase (fun _ => 1) 1 ≠ ⊤ :=
  uniformEntropyIntegral_ne_top_of_tendsto
    (tendsto_uniformEntropyIntegral_of_isVCClass rateBase_vc rateBase_pMeasurable.1
      measurable_const rateBase_bound) 1

/-- The radius rate used in the data-dependent non-pointwise measurable
Theorem 3.13.8 (p. 572) example is one over sqrt(n+1). -/
noncomputable def spikeNuisanceRate (n : ℕ) : ℝ := (Real.sqrt (n + 1))⁻¹

/-- A genuinely sample-dependent nuisance in the Theorem 3.13.8 (p. 572)
positive-radius example: the first observation selects either half or all of
the deterministic radius. -/
noncomputable def spikeNuisance (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  if canonSample 0 ω ≤ 1 / 2 then spikeNuisanceRate n / 2 else spikeNuisanceRate n

private theorem nuisanceRate_pos (n : ℕ) : 0 < spikeNuisanceRate n := by
  apply inv_pos.2
  exact Real.sqrt_pos.2 (by positivity)

private theorem nuisanceRate_le_one (n : ℕ) : spikeNuisanceRate n ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact Real.one_le_sqrt.2 (by have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)

private theorem nuisanceRate_tendsto : Tendsto spikeNuisanceRate atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact (Real.tendsto_sqrt_atTop.comp hn).inv_tendsto_atTop

/-- Measurability of the data-dependent nuisance in the Theorem 3.13.8
(p. 572) positive-radius example. -/
theorem measurable_spikeNuisance (n : ℕ) : Measurable (spikeNuisance n) := by
  exact Measurable.ite (measurableSet_le (measurable_canonSample 0) measurable_const)
    measurable_const measurable_const

/-- Both branches of the nuisance in the Theorem 3.13.8 (p. 572) example
have positive probability: the half-radius branch has probability one half. -/
theorem measure_spikeNuisance_half (n : ℕ) :
    canonLaw uniformLaw {ω | spikeNuisance n ω = spikeNuisanceRate n / 2} = 1 / 2 := by
  have he : {ω | spikeNuisance n ω = spikeNuisanceRate n / 2} =
      canonSample 0 ⁻¹' Iic (1 / 2 : ℝ) := by
    ext ω
    change (if canonSample 0 ω ≤ 1 / 2 then spikeNuisanceRate n / 2
      else spikeNuisanceRate n) = spikeNuisanceRate n / 2 ↔ canonSample 0 ω ≤ 1 / 2
    split_ifs with h
    · exact iff_of_true rfl h
    · have hn : spikeNuisanceRate n ≠ spikeNuisanceRate n / 2 := by
        linarith [nuisanceRate_pos n]
      exact iff_of_false hn h
  rw [he, ← Measure.map_apply (measurable_canonSample 0) measurableSet_Iic,
    map_canonSample uniformLaw 0]
  have hI : Iic (1 / 2 : ℝ) ∩ Icc 0 1 = Icc (0 : ℝ) (1 / 2) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · intro h
      exact ⟨h.2.1, h.1⟩
    · intro h
      exact ⟨h.2, h.1, by linarith [h.2]⟩
  norm_num [uniformLaw, Measure.restrict_apply measurableSet_Iic, hI, Real.volume_Icc,
    ENNReal.ofReal_div_of_pos]

private noncomputable def rateClass (n : ℕ) : Set (ℝ → ℝ) :=
  scaledClass (spikeNuisanceRate n / 2) ∪ scaledClass (spikeNuisanceRate n)

private theorem rateClass_scaled (n : ℕ) : rateClass n =
    ((fun f x => spikeNuisanceRate n * f x) '' rateBase) := by
  have h : ∀ c, ((fun f x => spikeNuisanceRate n * f x) '' scaledClass c) =
      scaledClass (spikeNuisanceRate n * c) := by
    intro c
    change (fun f x => spikeNuisanceRate n * f x) ''
      range (fun a x => c * positiveSpike a x) = _
    rw [← range_comp']
    congr 1
    funext a x
    ring
  rw [rateBase, image_union, h, h]
  simp only [rateClass, mul_one, div_eq_mul_inv, one_mul]

private theorem rateClass_local (n : ℕ) (δ : ℝ) :
    IsPMeasurableClass uniformLaw
        {f | f ∈ rateClass n ∧ eLpNorm f 2 uniformLaw ≤ ENNReal.ofReal δ} ∧
      IsPMeasurableClass uniformLaw ((fun f x => f x ^ 2) ''
        {f | f ∈ rateClass n ∧ eLpNorm f 2 uniformLaw ≤ ENNReal.ofReal δ}) := by
  have he : {f | f ∈ rateClass n ∧ eLpNorm f 2 uniformLaw ≤ ENNReal.ofReal δ} =
      {f | f ∈ scaledClass (spikeNuisanceRate n / 2) ∧
        eLpNorm f 2 uniformLaw ≤ ENNReal.ofReal δ} ∪
      {f | f ∈ scaledClass (spikeNuisanceRate n) ∧
        eLpNorm f 2 uniformLaw ≤ ENNReal.ofReal δ} := by
    ext f
    simp only [rateClass, mem_ofPred_eq, mem_union]
    tauto
  rw [he, image_union]
  exact ⟨pMeasurable_union _ (local_scaledClass_pMeasurable _ _).1
    (local_scaledClass_pMeasurable _ _).1,
    pMeasurable_union _ (local_scaledClass_pMeasurable _ _).2
      (local_scaledClass_pMeasurable _ _).2⟩

private theorem rateClass_bound (n : ℕ) : ∀ f ∈ rateClass n, Measurable f ∧
    ∀ x, |f x| ≤ 1 := by
  intro f hf
  have hp := pMeasurable_union uniformLaw
    (scaledClass_pMeasurable uniformLaw (spikeNuisanceRate n / 2)).1
    (scaledClass_pMeasurable uniformLaw (spikeNuisanceRate n)).1
  refine ⟨hp.1 f hf, ?_⟩
  rw [rateClass_scaled] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  intro x
  rw [abs_mul, abs_of_pos (nuisanceRate_pos n)]
  exact (mul_le_mul_of_nonneg_left (rateBase_bound g hg x) (nuisanceRate_pos n).le).trans
    (by simpa only [mul_one] using nuisanceRate_le_one n)

private theorem rateClass_entropy_le (n : ℕ) :
    ENNReal.ofReal (spikeNuisanceRate n) +
        uniformEntropyIntegral (rateClass n) (fun _ => 1) (spikeNuisanceRate n) ≤
      ENNReal.ofReal (spikeNuisanceRate n) *
        (1 + uniformEntropyIntegral rateBase (fun _ => 1) 1) := by
  rw [rateClass_scaled, mul_add, mul_one]
  apply add_le_add le_rfl
  simpa only [mul_one] using uniformEntropyIntegral_scalar_radius_le
    (G := rateBase) (nuisanceRate_pos n) 1

private theorem rateClass_entropy_tendsto : Tendsto (fun n =>
    ENNReal.ofReal (spikeNuisanceRate n) +
      uniformEntropyIntegral (rateClass n) (fun _ => 1) (spikeNuisanceRate n))
        atTop (𝓝 0) := by
  have hk : 1 + uniformEntropyIntegral rateBase (fun _ => 1) 1 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, rateBase_entropy⟩
  have hlim := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal nuisanceRate_tendsto)
    (b := 1 + uniformEntropyIntegral rateBase (fun _ => 1) 1) (Or.inr hk)
  simp only [ENNReal.ofReal_zero, zero_mul] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) rateClass_entropy_le

private theorem rateClass_entropy_balance : ∃ C : ℝ, ∀ᶠ n in atTop,
    ENNReal.ofReal (spikeNuisanceRate n) +
      uniformEntropyIntegral (rateClass n) (fun _ => 1) (spikeNuisanceRate n) ≤
        ENNReal.ofReal (C * Real.sqrt n * spikeNuisanceRate n ^ 2) := by
  let k := (1 + uniformEntropyIntegral rateBase (fun _ => 1) 1).toReal
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  have hkt : 1 + uniformEntropyIntegral rateBase (fun _ => 1) 1 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, rateBase_entropy⟩
  have hk : 1 + uniformEntropyIntegral rateBase (fun _ => 1) 1 = ENNReal.ofReal k :=
    (ENNReal.ofReal_toReal hkt).symm
  refine ⟨2 * k, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs0 : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.2 (by positivity)
  have hs : Real.sqrt (n + 1) ≤ 2 * Real.sqrt n := by
    have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1)
    have h2 := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have h3 := Real.sqrt_nonneg (n + 1 : ℝ)
    have h4 := Real.sqrt_nonneg (n : ℝ)
    have h5 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [h1, h2, h3, h4, h5]
  have hb : (1 / 2 : ℝ) ≤ Real.sqrt n * spikeNuisanceRate n := by
    change (1 / 2 : ℝ) ≤ Real.sqrt n * (Real.sqrt (n + 1))⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ hs0]
    linarith
  refine (rateClass_entropy_le n).trans ?_
  rw [hk, ← ENNReal.ofReal_mul (nuisanceRate_pos n).le]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_right hb
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (nuisanceRate_pos n).le) hk0)
  convert h using 1 <;> ring

private theorem paramDiffSet_rateClass (n : ℕ) :
    RandomEmpirical.paramDiffSet (fun a η x => η * positiveSpike a x)
        ({spikeNuisanceRate n / 2, spikeNuisanceRate n} : Set ℝ) 0 = rateClass n := by
  ext f
  constructor
  · rintro ⟨a, η, hη, rfl⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hη
    rcases hη with rfl | rfl
    · exact Or.inl ⟨a, by funext x; simp only [Pi.sub_apply, zero_mul, sub_zero]⟩
    · exact Or.inr ⟨a, by funext x; simp only [Pi.sub_apply, zero_mul, sub_zero]⟩
  · intro hf
    rcases hf with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨a, spikeNuisanceRate n / 2, by simp,
        by funext x; simp only [Pi.sub_apply, zero_mul, sub_zero]⟩
    · exact ⟨a, spikeNuisanceRate n, by simp,
        by funext x; simp only [Pi.sub_apply, zero_mul, sub_zero]⟩

private theorem nuisance_norm_le (n : ℕ) (ω : ℕ → ℝ) (a : ℝ) :
    eLpNorm (fun x => spikeNuisance n ω * positiveSpike a x) 2 uniformLaw ≤
      ENNReal.ofReal (spikeNuisanceRate n) := by
  have hη : 0 ≤ spikeNuisance n ω ∧ spikeNuisance n ω ≤ spikeNuisanceRate n := by
    dsimp [spikeNuisance]
    split_ifs <;> constructor <;> linarith [nuisanceRate_pos n]
  have hm : Measurable (positiveSpike a) :=
    (isPMeasurableClass_positiveSpikes uniformLaw).1 (positiveSpike a) ⟨a, rfl⟩
  have hscaled : Measurable (fun x => spikeNuisance n ω * positiveSpike a x) :=
    hm.const_mul _
  calc eLpNorm (fun x => spikeNuisance n ω * positiveSpike a x) 2 uniformLaw
      ≤ eLpNorm (fun _ : ℝ => spikeNuisanceRate n) 2 uniformLaw :=
        eLpNorm_mono_real hscaled.aestronglyMeasurable fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hη.1]
            exact (mul_le_mul_of_nonneg_left (abs_positiveSpike_le_one a x) hη.1).trans
              (by simpa only [mul_one] using hη.2)
    _ = ENNReal.ofReal (spikeNuisanceRate n) := by
      rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero uniformLaw)]
      simp [Real.eNorm_eq_ofReal (nuisanceRate_pos n).le]

private theorem zero_positiveSpike (a : ℝ) :
    (fun z => (0 : ℝ) * positiveSpike a z) = (0 : ℝ → ℝ) := by
  ext z
  simp

/-- A fully discharged data-dependent instance of the radius-normalized
uniform-entropy branch of Theorem 3.13.8 (van der Vaart and Wellner (2023),
p. 572). The first sample observation selects a nuisance of size r_n or r_n/2,
where r_n=1/sqrt(n+1), multiplying the non-pointwise measurable positive-radius
class. Closed localized class and square measurability, entropy balance, and
the population L2 rate are derived for these actual differences. -/
theorem tendsto_measure_sup_empProc_positiveSpikes_nuisance {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => canonLaw uniformLaw {ω | ∃ a : ℝ,
      x < |empProc uniformLaw (fun z => spikeNuisance n ω * positiveSpike a z)
        (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0) := by
  obtain ⟨C, hSC⟩ := rateClass_entropy_balance
  have hmap := map_canonSample uniformLaw 0
  have h := tendsto_measure_sup_empProc_sub_of_pMeasurable_uniformEntropy_rate
    (canonLaw uniformLaw) measurable_canonSample (iIndepFun_canonSample uniformLaw)
    (identDistrib_canonSample uniformLaw) (f := fun a η z => η * positiveSpike a z)
    (Hn := fun n => {spikeNuisanceRate n / 2, spikeNuisanceRate n}) (η₀ := 0)
    (by intro n δ hδ; simpa only [hmap, paramDiffSet_rateClass] using (rateClass_local n δ).1)
    (by intro n δ hδ; simpa only [hmap, paramDiffSet_rateClass] using (rateClass_local n δ).2)
    (by intro n; simpa only [paramDiffSet_rateClass] using rateClass_bound n)
    nuisanceRate_pos
    (by simpa only [paramDiffSet_rateClass] using rateClass_entropy_tendsto)
    (by simpa only [paramDiffSet_rateClass] using hSC) (ηh := spikeNuisance) ?_ ?_ hx
  · simpa only [hmap, zero_positiveSpike, sub_zero] using h
  · have he : ∀ n, {ω : ℕ → ℝ | spikeNuisance n ω ∉
        ({spikeNuisanceRate n / 2, spikeNuisanceRate n} : Set ℝ)} = ∅ := by
      intro n
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      dsimp [spikeNuisance]
      split_ifs <;> simp
    simpa only [he, measure_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  · intro η hη
    refine ⟨2, by norm_num, Eventually.of_forall fun n => ?_⟩
    have he : {ω : ℕ → ℝ | ∃ a : ℝ, ENNReal.ofReal (2 * spikeNuisanceRate n) ≤
        eLpNorm ((fun z => spikeNuisance n ω * positiveSpike a z) -
          (fun z => 0 * positiveSpike a z)) 2 ((canonLaw uniformLaw).map (canonSample 0))} =
        ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ω ⟨a, ha⟩
      rw [hmap, zero_positiveSpike, sub_zero] at ha
      have hh := ha.trans (nuisance_norm_le n ω a)
      rw [ENNReal.ofReal_le_ofReal_iff (nuisanceRate_pos n).le] at hh
      linarith [nuisanceRate_pos n]
    rw [he, measure_empty]
    exact bot_le

end EmpiricalProcess.PositiveSpikes
