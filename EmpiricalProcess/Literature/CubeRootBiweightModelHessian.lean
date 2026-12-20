/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootBiweightEmpiricalCDF
import EmpiricalProcess.Literature.CubeRootBiweightPopulation

/-!
# Unconditional category laws for the finite-feature kernel Hessian

For the local IndexRegular maximum-score model, the four feature/response
categories are encoded by their actual index value inside the category and
the sentinel 2 outside it. Each actual pushforward is a probability law:
its continuous category component has mass 1/4 and its sentinel atom has
mass 3/4. These are unconditional laws, not normalized subpopulations.
The construction supports the biweight specialization of Cattaneo, Jansson
and Nagasawa (2020), p. 2212 and supplemental Lemma MS, pp. 15–18.
-/

namespace EmpiricalProcess.CubeRoot

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Z2" => Bool × ℝ × E2

private theorem biweight_basis_eq_iff (j k : Fin 2) :
    msVecBasis j = msVecBasis k ↔ j = k := by
  constructor
  · intro h
    by_contra hn
    have he := congrArg (fun v : E2 => ⟪msVecBasis j, v⟫) h
    change ⟪msVecBasis j, msVecBasis j⟫ = ⟪msVecBasis j, msVecBasis k⟫ at he
    rw [msVec_inner_basis_basis j j, msVec_inner_basis_basis j k,
      ite_eq_left rfl, ite_eq_right hn] at he
    norm_num at he
  · intro h
    rw [h]

private noncomputable def biweightCategory (j : Fin 2) (b : Bool) (z : Z2) : ℝ :=
  if z.2.2 = msVecBasis j ∧ z.1 = b then z.2.1 else 2

private theorem measurable_biweightCategory (j : Fin 2) (b : Bool) :
    Measurable (biweightCategory j b) := by
  have hs : MeasurableSet {z : Z2 | z.2.2 = msVecBasis j ∧ z.1 = b} :=
    ((measurableSet_singleton _).preimage (measurable_snd.comp measurable_snd)).inter
      ((measurableSet_singleton _).preimage measurable_fst)
  exact (measurable_fst.comp measurable_snd).ite hs measurable_const

private noncomputable def biweightCategoryLaw (j : Fin 2) (b : Bool) : Measure ℝ :=
  msVecExample.map (biweightCategory j b)

private instance isProbabilityMeasure_biweightCategoryLaw (j : Fin 2) (b : Bool) :
    IsProbabilityMeasure (biweightCategoryLaw j b) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_biweightCategory j b).aemeasurable).2
    inferInstance

private def biweightCategoryWeight (b : Bool) (x : ℝ) : ℝ := if b then x else 1 - x

private theorem unitWithDensity_biweightCategoryWeight_univ (b : Bool) :
    unitWithDensity (biweightCategoryWeight b) univ = (1 / 2 : ℝ≥0∞) := by
  cases b
  · change unitWithDensity (fun x : ℝ => 1 - x) univ = (1 / 2 : ℝ≥0∞)
    rw [unitWithDensity_univ (g := fun x : ℝ => 1 - x) (continuous_const.sub continuous_id)
      (fun x _ hx1 => sub_nonneg.2 hx1), integral_one_sub_id_zero_to]
    norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  · change unitWithDensity (fun x : ℝ => x) univ = (1 / 2 : ℝ≥0∞)
    rw [unitWithDensity_univ (g := fun x : ℝ => x) continuous_id (fun x hx0 _ => hx0),
      integral_id_zero_to]
    norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem biweightCategoryLaw_eq (j : Fin 2) (b : Bool) :
    biweightCategoryLaw j b =
      (1 / 2 : ℝ≥0∞) • unitWithDensity (biweightCategoryWeight b) +
        (3 / 4 : ℝ≥0∞) • Measure.dirac 2 := by
  classical
  ext S hS
  have hm := measurable_biweightCategory j b
  rw [biweightCategoryLaw, Measure.map_apply hm hS, msVecExample,
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply (measurable_msVecEmbed _) (hS.preimage hm),
    Measure.map_apply (measurable_msVecEmbed _) (hS.preimage hm),
    ermExample_apply ((hS.preimage hm).preimage (measurable_msVecEmbed _)),
    ermExample_apply ((hS.preimage hm).preimage (measurable_msVecEmbed _)),
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hS]
  have hplus : unitWithDensity (fun x : ℝ => x) univ = (1 / 2 : ℝ≥0∞) :=
    unitWithDensity_biweightCategoryWeight_univ true
  have hminus : unitWithDensity (fun x : ℝ => 1 - x) univ = (1 / 2 : ℝ≥0∞) :=
    unitWithDensity_biweightCategoryWeight_univ false
  have hp : ∀ (k : Fin 2) (r : Bool),
      Prod.mk r ⁻¹' (msVecEmbed (msVecBasis k) ⁻¹' (biweightCategory j b ⁻¹' S)) =
        if k = j ∧ r = b then S else if (2 : ℝ) ∈ S then univ else ∅ := by
    intro k r
    ext x
    simp only [mem_preimage, biweightCategory, msVecEmbed, biweight_basis_eq_iff]
    by_cases hk : k = j ∧ r = b <;> by_cases h2 : (2 : ℝ) ∈ S <;> simp [hk, h2]
  rw [hp, hp, hp, hp]
  have hw : ∀ b : Bool, biweightCategoryWeight b =
      if b then (fun x : ℝ => x) else fun x => 1 - x := by
    intro b
    cases b <;> rfl
  rw [hw]
  have hc3 : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ + (2⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹) = 3 / 4 := by
    have hn : (2 : ℝ≥0)⁻¹ * 2⁻¹ + (2⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹) = 3 / 4 := by norm_num
    have he := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hn
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_inv_two,
      ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using he
  fin_cases j <;> cases b <;> by_cases h2 : (2 : ℝ) ∈ S <;>
    simp_all
  all_goals
    rw [← hc3]
    simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv_two]
    ac_rfl

private theorem biweightCategoryLaw_sentinel (j : Fin 2) (b : Bool) :
    biweightCategoryLaw j b {2} = (3 / 4 : ℝ≥0∞) := by
  rw [biweightCategoryLaw_eq, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply, unitWithDensity_singleton]
  simp

private theorem biweightCategoryLaw_outside_sentinel (j : Fin 2) (b : Bool) :
    biweightCategoryLaw j b ({2}ᶜ) = (1 / 4 : ℝ≥0∞) := by
  rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
    measure_univ, biweightCategoryLaw_sentinel]
  have he := (ENNReal.ofReal_sub 1 (by norm_num : 0 ≤ (3 / 4 : ℝ))).symm
  norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)] at he
  simpa only [one_div] using he

private theorem biweightCategory_on_embed (j k : Fin 2) (b : Bool) (w : Bool × ℝ) :
    biweightCategory j b (msVecEmbed (msVecBasis k) w) =
      if k = j ∧ w.1 = b then w.2 else 2 := by
  simp only [biweightCategory, msVecEmbed, biweight_basis_eq_iff]

private theorem abs_biweightDeriv_le_thirty (u : ℝ) : |biweightDeriv u| ≤ 30 := by
  rw [biweightDeriv_eq_indicator]
  by_cases hu : u ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem hu, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4)]
    have ha : |u| ≤ 1 := abs_le.2 hu
    have hc : |u ^ 3| ≤ 1 := by
      rw [abs_pow]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg u) ha 3
    have hs := (abs_sub (u ^ 3) u).trans (add_le_add hc ha)
    nlinarith
  · rw [indicator_of_notMem hu]
    norm_num

private theorem integrable_biweightKernel_affine (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h a : ℝ) : Integrable (fun x => biweightDeriv ((x + a) / h) / h ^ 2) μ := by
  have hm : Measurable (fun x : ℝ => biweightDeriv ((x + a) / h)) :=
    continuous_biweightDeriv.measurable.comp ((measurable_id.add_const a).div_const h)
  exact (Integrable.of_bound hm.aestronglyMeasurable 30
    (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using abs_biweightDeriv_le_thirty ((x + a) / h))).div_const _

private theorem continuous_biweightCategoryWeight (b : Bool) :
    Continuous (biweightCategoryWeight b) := by
  cases b
  · change Continuous (fun x : ℝ => 1 - x)
    fun_prop
  · change Continuous (fun x : ℝ => x)
    exact continuous_id

private instance isFiniteMeasure_unitCategoryWeight (b : Bool) :
    IsFiniteMeasure (unitWithDensity (biweightCategoryWeight b)) := by
  constructor
  rw [unitWithDensity_biweightCategoryWeight_univ]
  finiteness

private theorem integral_biweightCategoryLaw (j : Fin 2) (b : Bool) (h a : ℝ) :
    (∫ x, biweightDeriv ((x + a) / h) / h ^ 2 ∂biweightCategoryLaw j b) =
      (1 / 2 : ℝ) * ∫ x, biweightDeriv ((x + a) / h) / h ^ 2
        ∂unitWithDensity (biweightCategoryWeight b) +
      (3 / 4 : ℝ) * (biweightDeriv ((2 + a) / h) / h ^ 2) := by
  have hi := integrable_biweightKernel_affine (unitWithDensity (biweightCategoryWeight b)) h a
  have hd : Integrable (fun x : ℝ => biweightDeriv ((x + a) / h) / h ^ 2)
      (Measure.dirac 2) := integrable_dirac eNorm_lt_top
  rw [biweightCategoryLaw_eq, integral_add_measure
    (hi.smul_measure (by finiteness : (1 / 2 : ℝ≥0∞) ≠ ⊤))
    (hd.smul_measure (by finiteness : (3 / 4 : ℝ≥0∞) ≠ ⊤)),
    integral_smul_measure, integral_smul_measure, integral_dirac]
  norm_num

private theorem integral_unitCategoryWeight (b : Bool) (h a : ℝ) :
    (∫ x, biweightDeriv ((x + a) / h) / h ^ 2
      ∂unitWithDensity (biweightCategoryWeight b)) =
      ∫ x in Icc (0 : ℝ) 1,
        biweightCategoryWeight b x * (biweightDeriv ((x + a) / h) / h ^ 2) := by
  have hm := (continuous_biweightCategoryWeight b).measurable
  have he : (∫ x, biweightDeriv ((x + a) / h) / h ^ 2
      ∂unitWithDensity (biweightCategoryWeight b)) =
      ∫ x in Icc (0 : ℝ) 1, (biweightCategoryWeight b x).toNNReal •
        (biweightDeriv ((x + a) / h) / h ^ 2) :=
    integral_withDensity_eq_integral_smul (μ := volume.restrict (Icc (0 : ℝ) 1))
      (f := fun x => (biweightCategoryWeight b x).toNNReal)
      (measurable_real_toNNReal.comp hm) _
  rw [he]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have h0 : 0 ≤ biweightCategoryWeight b x := by
    cases b
    · exact sub_nonneg.2 hx.2
    · exact hx.1
  simp only [NNReal.smul_def, Real.coe_toNNReal _ h0, smul_eq_mul]

private theorem integral_unitCategoryWeight_sub {h a : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1 / 8) (ha : |a + 1 / 2| ≤ 1 / 8) :
    (∫ x, biweightDeriv ((x + a) / h) / h ^ 2
      ∂unitWithDensity (biweightCategoryWeight true)) -
    (∫ x, biweightDeriv ((x + a) / h) / h ^ 2
      ∂unitWithDensity (biweightCategoryWeight false)) = -2 := by
  have hc : Continuous (fun x : ℝ => biweightDeriv ((x + a) / h) / h ^ 2) :=
    (continuous_biweightDeriv.comp ((continuous_id.add_const a).div_const h)).div_const _
  have hiT : IntegrableOn (fun x : ℝ => x * (biweightDeriv ((x + a) / h) / h ^ 2))
      (Icc (0 : ℝ) 1) := (continuous_id.mul hc).integrableOn_Icc
  have hiF : IntegrableOn (fun x : ℝ => (1 - x) *
      (biweightDeriv ((x + a) / h) / h ^ 2)) (Icc (0 : ℝ) 1) :=
    ((continuous_const.sub continuous_id).mul hc).integrableOn_Icc
  have his : (∫ x in Icc (0 : ℝ) 1,
      x * (biweightDeriv ((x + a) / h) / h ^ 2) -
        (1 - x) * (biweightDeriv ((x + a) / h) / h ^ 2)) =
      (∫ x in Icc (0 : ℝ) 1, x * (biweightDeriv ((x + a) / h) / h ^ 2)) -
      (∫ x in Icc (0 : ℝ) 1, (1 - x) * (biweightDeriv ((x + a) / h) / h ^ 2)) := by
    simpa only [Pi.sub_apply] using integral_sub hiT hiF
  rw [integral_unitCategoryWeight, integral_unitCategoryWeight]
  simp only [biweightCategoryWeight, ↓reduceIte, Bool.false_eq_true]
  rw [← his]
  have he : (fun x : ℝ => biweightDeriv ((x + a) / h) / h ^ 2 *
      msVecSignedDensity (0 : E2) x) =
      (Icc (0 : ℝ) 1).indicator (fun x =>
        x * (biweightDeriv ((x + a) / h) / h ^ 2) -
        (1 - x) * (biweightDeriv ((x + a) / h) / h ^ 2)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [msVecSignedDensity, indicator_of_mem hx, indicator_of_mem hx]
      ring
    · rw [msVecSignedDensity, indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  have hpop := (integral_biweightDeriv_msVecSignedDensity (0 : E2) hh hh1 ha).2
  rw [he, integral_indicator measurableSet_Icc] at hpop
  exact hpop

private theorem biweightCategory_population_sub (j : Fin 2) {h a : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1 / 8) (ha : |a + 1 / 2| ≤ 1 / 8) :
    (∫ x, biweightDeriv ((x + a) / h) / h ^ 2 ∂biweightCategoryLaw j true) -
      ∫ x, biweightDeriv ((x + a) / h) / h ^ 2 ∂biweightCategoryLaw j false = -1 := by
  rw [integral_biweightCategoryLaw, integral_biweightCategoryLaw]
  have he := integral_unitCategoryWeight_sub hh hh1 ha
  linarith

private theorem biweightCategory_rowLaw (j : Fin 2) (b : Bool) (n : ℕ) :
    (canonLaw msVecExample).map (fun ω (i : Fin n) => biweightCategory j b (ω i)) =
      Measure.pi (fun _ : Fin n => biweightCategoryLaw j b) := by
  let X : ℕ → (ℕ → Z2) → ℝ := fun i ω => biweightCategory j b (ω i)
  have hX : ∀ i, Measurable (X i) := fun i =>
    (measurable_biweightCategory j b).comp (measurable_pi_apply i)
  have hind : iIndepFun X (canonLaw msVecExample) := by
    simpa only [X, Function.comp_def, canonSample] using
      (iIndepFun_canonSample msVecExample).comp (fun _ => biweightCategory j b)
        (fun _ => measurable_biweightCategory j b)
  have hlaw : ∀ i, (canonLaw msVecExample).map (X i) = biweightCategoryLaw j b := by
    intro i
    change (canonLaw msVecExample).map (biweightCategory j b ∘ canonSample i) = _
    rw [← Measure.map_map (measurable_biweightCategory j b) (measurable_canonSample i),
      map_canonSample]
    rfl
  exact map_sample_eq_pi hX hind hlaw n

private noncomputable def biweightCategoryNorm (j : Fin 2) (b : Bool)
    (n : ℕ) (ω : ℕ → Z2) : ℝ :=
  strictCDFEmpiricalNorm (biweightCategoryLaw j b) n
    (fun i : Fin n => biweightCategory j b (ω i))

private theorem boundedOuterProb_biweightCategoryNorm (j : Fin 2) (b : Bool) :
    MEstimators.BoundedOuterProb (fun _ : ℕ => canonLaw msVecExample)
      (biweightCategoryNorm j b) := by
  intro ε hε
  obtain ⟨K, hK⟩ := boundedOuterProb_strictCDFEmpiricalNorm (biweightCategoryLaw j b) ε hε
  refine ⟨K, hK.mono fun n hn => ?_⟩
  have hm : Measurable (fun ω : ℕ → Z2 =>
      fun i : Fin n => biweightCategory j b (ω i)) :=
    measurable_pi_iff.2 fun i =>
      (measurable_biweightCategory j b).comp (measurable_pi_apply (i : ℕ))
  calc
    _ ≤ ((canonLaw msVecExample).map (fun ω (i : Fin n) => biweightCategory j b (ω i)))
        {y | K < |strictCDFEmpiricalNorm (biweightCategoryLaw j b) n y|} :=
      Measure.le_map_apply hm.aemeasurable _
    _ = (Measure.pi fun _ : Fin n => biweightCategoryLaw j b)
        {y | K < |strictCDFEmpiricalNorm (biweightCategoryLaw j b) n y|} := by
      rw [biweightCategory_rowLaw]
    _ ≤ _ := hn

private theorem ae_biweight_feature_basis :
    ∀ᵐ ω ∂canonLaw msVecExample, ∀ i : ℕ,
      (ω i).2.2 = msVecBasis 0 ∨ (ω i).2.2 = msVecBasis 1 := by
  have hm : Measurable (fun z : Z2 => z.2.2) := measurable_snd.comp measurable_snd
  have hz : ∀ᵐ z ∂msVecExample, z.2.2 = msVecBasis 0 ∨ z.2.2 = msVecBasis 1 :=
    ae_of_ae_map hm.aemeasurable ae_map_x2_msVecExample
  refine ae_all_iff.2 fun i => ?_
  have hi : ∀ᵐ z ∂(canonLaw msVecExample).map (canonSample i),
      z.2.2 = msVecBasis 0 ∨ z.2.2 = msVecBasis 1 := by
    rw [map_canonSample]
    exact hz
  exact ae_of_ae_map (measurable_canonSample i).aemeasurable hi

private theorem biweight_coordinate_band {θ : E2}
    (hθ : ‖θ - msVecTheta0‖ ≤ 1 / 8) (j : Fin 2) :
    |⟪msVecBasis j, θ⟫ + 1 / 2| ≤ 1 / 8 := by
  have hi := abs_real_inner_le_norm (msVecBasis j) (θ - msVecTheta0)
  rw [msVecBasis.orthonormal.1 j, one_mul, inner_sub_right,
    inner_basis_msVecTheta0] at hi
  simpa only [sub_neg_eq_add, one_div] using hi.trans hθ

private theorem biweight_sentinel_zero {h a : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1 / 8) (ha : |a + 1 / 2| ≤ 1 / 8) :
    biweightDeriv ((2 + a) / h) = 0 := by
  refine biweightDeriv_eq_zero ?_
  intro hu
  have hi := (div_le_iff₀ hh).1 hu.2
  have hab := abs_le.1 ha
  linarith [hab.1, hab.2]

private theorem biweight_observation_entry (l j k : Fin 2) (b : Bool) (x : ℝ)
    {θ : E2} {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 8)
    (hθ : ‖θ - msVecTheta0‖ ≤ 1 / 8) :
    msKernelWeight biweightDeriv h θ (msVecEmbed (msVecBasis l) (b, x)) *
      (⟪msVecBasis l, msVecBasis j⟫ * ⟪msVecBasis l, msVecBasis k⟫) =
      if j = k then
        biweightDeriv ((biweightCategory j true (msVecEmbed (msVecBasis l) (b, x)) +
          ⟪msVecBasis j, θ⟫) / h) / h ^ 2 -
        biweightDeriv ((biweightCategory j false (msVecEmbed (msVecBasis l) (b, x)) +
          ⟪msVecBasis j, θ⟫) / h) / h ^ 2 else 0 := by
  have hs := biweight_sentinel_zero hh hh1 (biweight_coordinate_band hθ j)
  have hb : msVecBasis j = EuclideanSpace.single j (1 : ℝ) :=
    EuclideanSpace.basisFun_apply (𝕜 := ℝ) (ι := Fin 2) j
  rw [hb] at hs
  rw [biweightCategory_on_embed, biweightCategory_on_embed,
    msVec_inner_basis_basis l j, msVec_inner_basis_basis l k]
  by_cases hlj : l = j
  · subst l
    by_cases hjk : j = k
    · subst k
      cases b <;> simp [msKernelWeight, msVecEmbed, boolSign, hs]
    · simp [hjk]
  · by_cases hjk : j = k
    · subst k
      simp [hlj]
    · simp [hlj, hjk]

private theorem integrable_biweightCategory_comp (j : Fin 2) (b : Bool) (h a : ℝ) :
    Integrable (fun z : Z2 => biweightDeriv ((biweightCategory j b z + a) / h) / h ^ 2)
      msVecExample := by
  have hm : Measurable (fun x : ℝ => biweightDeriv ((x + a) / h) / h ^ 2) :=
    (continuous_biweightDeriv.measurable.comp ((measurable_id.add_const a).div_const h)).div_const _
  exact (integrable_map_measure hm.aestronglyMeasurable
    (measurable_biweightCategory j b).aemeasurable).1
      (integrable_biweightKernel_affine (biweightCategoryLaw j b) h a)

private theorem integral_biweightCategory_comp_eq (j : Fin 2) (b : Bool) (h a : ℝ) :
    (∫ z : Z2, biweightDeriv ((biweightCategory j b z + a) / h) / h ^ 2 ∂msVecExample) =
      ∫ x, biweightDeriv ((x + a) / h) / h ^ 2 ∂biweightCategoryLaw j b := by
  have hm : Measurable (fun x : ℝ => biweightDeriv ((x + a) / h) / h ^ 2) :=
    (continuous_biweightDeriv.measurable.comp ((measurable_id.add_const a).div_const h)).div_const _
  exact (integral_map (measurable_biweightCategory j b).aemeasurable
    hm.aestronglyMeasurable).symm

private theorem biweightWeight_bound (θ : E2) (h : ℝ) (z : Z2) :
    |msKernelWeight biweightDeriv h θ z| ≤ 30 / h ^ 2 := by
  have hb : |boolSign z.1| = 1 := by cases z.1 <;> simp [boolSign]
  rw [msKernelWeight, abs_mul, hb, one_mul, abs_div,
    abs_of_nonneg (sq_nonneg h)]
  exact div_le_div_of_nonneg_right (abs_biweightDeriv_le_thirty _) (sq_nonneg h)

private theorem ae_biweight_observation_basis :
    ∀ᵐ z ∂msVecExample, z.2.2 = msVecBasis 0 ∨ z.2.2 = msVecBasis 1 :=
  ae_of_ae_map (measurable_snd.comp measurable_snd).aemeasurable ae_map_x2_msVecExample

private theorem biweight_observation_entry_of_support (j k : Fin 2) (z : Z2)
    {θ : E2} {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 8)
    (hθ : ‖θ - msVecTheta0‖ ≤ 1 / 8)
    (hz : z.2.2 = msVecBasis 0 ∨ z.2.2 = msVecBasis 1) :
    msKernelWeight biweightDeriv h θ z * (⟪z.2.2, msVecBasis j⟫ * ⟪z.2.2, msVecBasis k⟫) =
      if j = k then
        biweightDeriv ((biweightCategory j true z + ⟪msVecBasis j, θ⟫) / h) / h ^ 2 -
        biweightDeriv ((biweightCategory j false z + ⟪msVecBasis j, θ⟫) / h) / h ^ 2 else 0 := by
  obtain ⟨l, hl⟩ : ∃ l : Fin 2, z.2.2 = msVecBasis l := by
    rcases hz with hz | hz
    · exact ⟨0, hz⟩
    · exact ⟨1, hz⟩
  have he : z = msVecEmbed (msVecBasis l) (z.1, z.2.1) :=
    Prod.ext rfl (Prod.ext rfl hl)
  rw [he]
  exact biweight_observation_entry l j k z.1 z.2.1 hh hh1 hθ

/-- Exact proper population entries of the ACTUAL signed biweight
Hessian weight in the finite-feature IndexRegular model, specializing
Cattaneo, Jansson and Nagasawa (2020), p. 2212, supplement pp. 17–18.
Uniformly on the stated neighborhood and small-band range, every raw
diagonal mean is -1 and every off-diagonal mean is zero. The leading minus
of msKernelHess therefore gives +I. The calculation uses actual
unconditional category laws and is not inferred from the population
criterion's quadratic form. -/
theorem integral_msKernelWeight_biweight_basis_entries {θ : E2} {h : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1 / 8) (hθ : ‖θ - msVecTheta0‖ ≤ 1 / 8)
    (j k : Fin 2) :
    Integrable (fun z : Z2 => msKernelWeight biweightDeriv h θ z *
      (⟪z.2.2, msVecBasis j⟫ * ⟪z.2.2, msVecBasis k⟫)) msVecExample ∧
      (∫ z : Z2, msKernelWeight biweightDeriv h θ z *
        (⟪z.2.2, msVecBasis j⟫ * ⟪z.2.2, msVecBasis k⟫) ∂msVecExample) =
          -(if j = k then (1 : ℝ) else 0) := by
  have hmW : Measurable (fun z : Z2 => msKernelWeight biweightDeriv h θ z) :=
    by
      have hw := (measurable_msKernelWeight_uncurry continuous_biweightDeriv.measurable h).comp
        (show Measurable (fun z : Z2 => (θ, z)) from measurable_prodMk_left)
      exact hw
  have hmI (l : Fin 2) : Measurable (fun z : Z2 => ⟪z.2.2, msVecBasis l⟫) :=
    (show Continuous (fun v : E2 => ⟪v, msVecBasis l⟫) by fun_prop).measurable.comp
      (measurable_snd.comp measurable_snd)
  have hC : 0 ≤ (30 : ℝ) / h ^ 2 := div_nonneg (by norm_num) (sq_nonneg h)
  have hi : Integrable (fun z : Z2 => msKernelWeight biweightDeriv h θ z *
      (⟪z.2.2, msVecBasis j⟫ * ⟪z.2.2, msVecBasis k⟫)) msVecExample := by
    refine Integrable.of_bound (hmW.mul ((hmI j).mul (hmI k))).aestronglyMeasurable
      (30 / h ^ 2) ?_
    filter_upwards [ae_biweight_observation_basis] with z hz
    have hv : ‖z.2.2‖ = 1 := by
      rcases hz with hv | hv <;> rw [hv, msVecBasis.orthonormal.1]
    have hj : |⟪z.2.2, msVecBasis j⟫| ≤ 1 := by
      simpa only [hv, msVecBasis.orthonormal.1 j, one_mul] using
        abs_real_inner_le_norm z.2.2 (msVecBasis j)
    have hk : |⟪z.2.2, msVecBasis k⟫| ≤ 1 := by
      simpa only [hv, msVecBasis.orthonormal.1 k, one_mul] using
        abs_real_inner_le_norm z.2.2 (msVecBasis k)
    have hp : |⟪z.2.2, msVecBasis j⟫| * |⟪z.2.2, msVecBasis k⟫| ≤ 1 := by
      simpa only [one_mul] using mul_le_mul hj hk (abs_nonneg _) zero_le_one
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact (mul_le_mul (biweightWeight_bound θ h z) hp
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC).trans (by simp)
  refine ⟨hi, ?_⟩
  have he : (fun z : Z2 => msKernelWeight biweightDeriv h θ z *
      (⟪z.2.2, msVecBasis j⟫ * ⟪z.2.2, msVecBasis k⟫)) =ᵐ[msVecExample]
      fun z => if j = k then
        biweightDeriv ((biweightCategory j true z + ⟪msVecBasis j, θ⟫) / h) / h ^ 2 -
        biweightDeriv ((biweightCategory j false z + ⟪msVecBasis j, θ⟫) / h) / h ^ 2 else 0 :=
    ae_biweight_observation_basis.mono fun z hz =>
      biweight_observation_entry_of_support j k z hh hh1 hθ hz
  rw [integral_congr_ae he]
  by_cases hjk : j = k
  · subst k
    simp only [↓reduceIte]
    rw [integral_sub (integrable_biweightCategory_comp j true h _)
      (integrable_biweightCategory_comp j false h _),
      integral_biweightCategory_comp_eq, integral_biweightCategory_comp_eq]
    exact biweightCategory_population_sub j hh hh1 (biweight_coordinate_band hθ j)
  · simp [hjk]

private theorem biweight_hessian_entries {n : ℕ} (y : Fin n → Z2)
    (hy : ∀ i, (y i).2.2 = msVecBasis 0 ∨ (y i).2.2 = msVecBasis 1)
    {θ : E2} {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 8)
    (hθ : ‖θ - msVecTheta0‖ ≤ 1 / 8) (j k : Fin 2) :
    msKernelHess biweightDeriv h θ y (msVecBasis j) (msVecBasis k) =
      if j = k then -((n : ℝ)⁻¹ * ∑ i,
        biweightDeriv ((biweightCategory j true (y i) + ⟪msVecBasis j, θ⟫) / h) / h ^ 2 -
        (n : ℝ)⁻¹ * ∑ i,
        biweightDeriv ((biweightCategory j false (y i) + ⟪msVecBasis j, θ⟫) / h) / h ^ 2)
      else 0 := by
  rw [msKernelHess_apply]
  have he : (∑ i, msKernelWeight biweightDeriv h θ (y i) *
      (⟪(y i).2.2, msVecBasis j⟫ * ⟪(y i).2.2, msVecBasis k⟫)) =
      ∑ i, if j = k then
        biweightDeriv ((biweightCategory j true (y i) + ⟪msVecBasis j, θ⟫) / h) / h ^ 2 -
        biweightDeriv ((biweightCategory j false (y i) + ⟪msVecBasis j, θ⟫) / h) / h ^ 2
        else 0 := Finset.sum_congr rfl fun i _ =>
    biweight_observation_entry_of_support j k (y i) hh hh1 hθ (hy i)
  rw [he]
  by_cases hjk : j = k
  · simp only [hjk, ↓reduceIte]
    rw [Finset.sum_sub_distrib, mul_sub]
  · simp [hjk]

private theorem biweight_diagonal_deviation_le {n : ℕ} (hn : 0 < n) (y : Fin n → Z2)
    (hy : ∀ i, (y i).2.2 = msVecBasis 0 ∨ (y i).2.2 = msVecBasis 1)
    {θ : E2} {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 8)
    (hθ : ‖θ - msVecTheta0‖ ≤ 1 / 8) (j : Fin 2) :
    |msKernelHess biweightDeriv h θ y (msVecBasis j) (msVecBasis j) - 1| ≤
      30 * (strictCDFEmpiricalNorm (biweightCategoryLaw j true) n
        (fun i => biweightCategory j true (y i)) +
        strictCDFEmpiricalNorm (biweightCategoryLaw j false) n
          (fun i => biweightCategory j false (y i))) / (Real.sqrt n * h ^ 2) := by
  let a := ⟪msVecBasis j, θ⟫
  let K : ℝ → ℝ := fun x => biweightDeriv ((x + a) / h) / h ^ 2
  let yT : Fin n → ℝ := fun i => biweightCategory j true (y i)
  let yF : Fin n → ℝ := fun i => biweightCategory j false (y i)
  have hm : Measurable K :=
    (continuous_biweightDeriv.measurable.comp ((measurable_id.add_const a).div_const h)).div_const _
  have hs := biweight_hessian_entries y hy hh hh1 hθ j j
  simp only [ite_true] at hs
  change msKernelHess biweightDeriv h θ y (msVecBasis j) (msVecBasis j) =
    -((n : ℝ)⁻¹ * ∑ i, K (yT i) - (n : ℝ)⁻¹ * ∑ i, K (yF i)) at hs
  rw [← integral_empiricalMeasure yT hm, ← integral_empiricalMeasure yF hm] at hs
  have hp : (∫ x, K x ∂biweightCategoryLaw j true) -
      (∫ x, K x ∂biweightCategoryLaw j false) = -1 :=
    biweightCategory_population_sub j hh hh1 (biweight_coordinate_band hθ j)
  have he : msKernelHess biweightDeriv h θ y (msVecBasis j) (msVecBasis j) - 1 =
      -(((∫ x, K x ∂empiricalMeasure yT) - (∫ x, K x ∂biweightCategoryLaw j true)) -
        ((∫ x, K x ∂empiricalMeasure yF) - (∫ x, K x ∂biweightCategoryLaw j false))) := by
    rw [hs]
    linarith
  rw [he, abs_neg]
  calc
    _ ≤ |(∫ x, K x ∂empiricalMeasure yT) - (∫ x, K x ∂biweightCategoryLaw j true)| +
        |(∫ x, K x ∂empiricalMeasure yF) - (∫ x, K x ∂biweightCategoryLaw j false)| :=
      abs_sub _ _
    _ ≤ 30 * strictCDFEmpiricalNorm (biweightCategoryLaw j true) n yT /
        (Real.sqrt n * h ^ 2) +
        30 * strictCDFEmpiricalNorm (biweightCategoryLaw j false) n yF /
          (Real.sqrt n * h ^ 2) := add_le_add
      (abs_empirical_integral_biweightDeriv_sub_le _ hn yT hh a)
      (abs_empirical_integral_biweightDeriv_sub_le _ hn yF hh a)
    _ = _ := by ring

private theorem biweight_target_entry (j k : Fin 2) :
    (-indexHess (msVecExample.map fun z : Z2 => z.2.2) (fun _ _ => 2) msVecTheta0)
      (msVecBasis j) (msVecBasis k) = if j = k then (1 : ℝ) else 0 := by
  change -(indexHess (msVecExample.map fun z : Z2 => z.2.2) (fun _ _ => 2) msVecTheta0
    (msVecBasis j) (msVecBasis k)) = _
  rw [indexHess_apply indexRegular_msVecExample (mem_ball_self (by norm_num)),
    integral_map_x2_msVecExample (by fun_prop)]
  simp only [msVec_inner_basis_basis]
  fin_cases j <;> fin_cases k <;> norm_num

private theorem tendsto_measure_tail_of_boundedOuterProb
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) X)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => μ {ω | a n < |X n ω|}) atTop (𝓝 0) := by
  refine MEstimators.tendsto_of_forall_eventually_le fun ε hε => ?_
  obtain ⟨K, hK⟩ := hX ε hε
  filter_upwards [hK, ha.eventually_ge_atTop K] with n hn haK
  exact (measure_mono fun ω hω => haK.trans_lt hω).trans hn

private theorem tendsto_sqrt_mul_sq_of_nh4 {h : ℕ → ℝ}
    (hg : Tendsto (fun n : ℕ => (n : ℝ) * h n ^ 4) atTop atTop) :
    Tendsto (fun n : ℕ => Real.sqrt n * h n ^ 2) atTop atTop := by
  have he : ∀ n : ℕ, Real.sqrt ((n : ℝ) * h n ^ 4) = Real.sqrt n * h n ^ 2 := by
    intro n
    rw [Real.sqrt_mul (Nat.cast_nonneg n),
      show h n ^ 4 = (h n ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg (h n))]
  exact (Real.tendsto_sqrt_atTop.comp hg).congr' (Eventually.of_forall he)

/-- Consistency of the ACTUAL biweight empirical Hessian at any consistent
estimator in the finite-feature IndexRegular model of Cattaneo, Jansson and
Nagasawa (2020), p. 2212, specializing supplemental Lemma MS, pp. 15–18.
The new sufficient condition is n*h^4→infinity and an eventual fixed small
bandwidth bound. Convergence h→0 and a cube-root estimator rate are not
needed for this model's exact local population identity. No generic
Condition K (iii), source n*h^3, global Condition MS or AMSE optimality is
asserted. The operator target has every basis entry delta(j,k), hence +I. -/
theorem tendstoOuterProb_msKernelHess_msVecExample_of_nh4
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hsmall : ∀ᶠ n in atTop, h n ≤ 1 / 8)
    (hnh4 : Tendsto (fun n : ℕ => (n : ℝ) * h n ^ 4) atTop atTop)
    {θhat : ℕ → (ℕ → Z2) → E2}
    (hθ : TendstoOuterProb (canonLaw msVecExample) θhat atTop fun _ => msVecTheta0) :
    TendstoOuterProb (canonLaw msVecExample)
      (fun n ω => msKernelHess biweightDeriv (h n) (θhat n ω) (fun i : Fin n => ω i))
      atTop fun _ => -indexHess (msVecExample.map fun z : Z2 => z.2.2)
        (fun _ _ => 2) msVecTheta0 := by
  apply tendstoOuterProb_bilin_of_entries msVecBasis
  intro j k ε hε
  let μ := canonLaw msVecExample
  let T : ℕ → ℝ := fun n => ε * Real.sqrt n * h n ^ 2 / 60
  have ht : Tendsto T atTop atTop := by
    have hg := (tendsto_sqrt_mul_sq_of_nh4 hnh4).const_mul_atTop
      (show 0 < ε / 60 by positivity)
    convert hg using 1
    funext n
    dsimp only [T]
    ring
  have hT := tendsto_measure_tail_of_boundedOuterProb
    (boundedOuterProb_biweightCategoryNorm j true) ht
  have hF := tendsto_measure_tail_of_boundedOuterProb
    (boundedOuterProb_biweightCategoryNorm j false) ht
  have hθb : Tendsto (fun n => μ {ω | (1 / 8 : ℝ) < ‖θhat n ω - msVecTheta0‖})
      atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using hθ (1 / 8) (by norm_num)
  let B : Set (ℕ → Z2) := {ω | ¬∀ i : ℕ,
    (ω i).2.2 = msVecBasis 0 ∨ (ω i).2.2 = msVecBasis 1}
  have hB : μ B = 0 := ae_iff.1 ae_biweight_feature_basis
  have hl : Tendsto (fun n => μ {ω | (1 / 8 : ℝ) < ‖θhat n ω - msVecTheta0‖} +
      μ {ω | T n < |biweightCategoryNorm j true n ω|} +
      μ {ω | T n < |biweightCategoryNorm j false n ω|}) atTop (𝓝 0) := by
    simpa only [zero_add, add_zero] using (hθb.add hT).add hF
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hhn hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hden : 0 < Real.sqrt n * h n ^ 2 := mul_pos hs (sq_pos_of_pos (hh n))
  have hsub : {ω | ε < |msKernelHess biweightDeriv (h n) (θhat n ω)
      (fun i : Fin n => ω i) (msVecBasis j) (msVecBasis k) -
      (-indexHess (msVecExample.map fun z : Z2 => z.2.2) (fun _ _ => 2) msVecTheta0)
        (msVecBasis j) (msVecBasis k)|} ⊆
      {ω | (1 / 8 : ℝ) < ‖θhat n ω - msVecTheta0‖} ∪
      {ω | T n < |biweightCategoryNorm j true n ω|} ∪
      {ω | T n < |biweightCategoryNorm j false n ω|} ∪ B := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, B, not_not] at hc
    obtain ⟨⟨⟨hθg, hTg⟩, hFg⟩, hfeat⟩ := hc
    rw [biweight_target_entry] at hω
    by_cases hjk : j = k
    · subst k
      simp only [ite_true] at hω
      have hd := biweight_diagonal_deviation_le hn (fun i : Fin n => ω i)
        (fun i => hfeat i) (hh n) hhn hθg j
      have hTg' : biweightCategoryNorm j true n ω ≤ T n :=
        (le_abs_self _).trans hTg
      have hFg' : biweightCategoryNorm j false n ω ≤ T n :=
        (le_abs_self _).trans hFg
      have hb : 30 * (biweightCategoryNorm j true n ω + biweightCategoryNorm j false n ω) /
          (Real.sqrt n * h n ^ 2) ≤ ε := by
        apply (div_le_iff₀ hden).2
        dsimp only [T] at hTg' hFg'
        nlinarith
      exact (not_le_of_gt hω) (hd.trans hb)
    · have he := biweight_hessian_entries (fun i : Fin n => ω i)
        (fun i => hfeat i) (hh n) hhn hθg j k
      simp only [hjk, ↓reduceIte] at he hω
      rw [he, sub_zero, abs_zero] at hω
      linarith
  calc
    _ ≤ μ ({ω | (1 / 8 : ℝ) < ‖θhat n ω - msVecTheta0‖} ∪
        {ω | T n < |biweightCategoryNorm j true n ω|} ∪
        {ω | T n < |biweightCategoryNorm j false n ω|} ∪ B) := measure_mono hsub
    _ ≤ μ {ω | (1 / 8 : ℝ) < ‖θhat n ω - msVecTheta0‖} +
        μ {ω | T n < |biweightCategoryNorm j true n ω|} +
        μ {ω | T n < |biweightCategoryNorm j false n ω|} + μ B := by
      refine (measure_union_le _ _).trans ?_
      gcongr
      refine (measure_union_le _ _).trans ?_
      gcongr
      exact measure_union_le _ _
    _ = _ := by rw [hB, add_zero]

end EmpiricalProcess.CubeRoot
