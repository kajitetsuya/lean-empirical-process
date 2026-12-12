/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.CdfDensity
import EmpiricalProcess.Literature.CubeRootMaxScorePrimitiveLaw
import EmpiricalProcess.Bootstrap.Mixture
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Law-free index-CDF primitives for maximum score

Cattaneo, Jansson and Nagasawa (2020), Section4.1, pp.2211–2212 and
supplement Condition MS(ii), pp.14–18. Actual conditional index CDF C1
regularity derives the canonical density LAW, rather than assuming it.
The existing actual-CDF quotient constructor then supplies the SAME jointly
measurable density version, preserving ALL index values on a full feature
set. Source-given CDFs need only per-rational feature-AE agreement; no supplied
normalization, monotonicity or joint source-CDF measurability is required.
Canonical strict positivity remains a separate selected-version premise.
SF1 gives a continuous density, not a derivative of it. This does not close
generic MS/GP, nearby MS(iv) C2, CMS, Honoré–Kyriazidou or optimality.
-/

namespace EmpiricalProcess.CubeRoot.IndexCDF

open MeasureTheory ProbabilityTheory Set Filter Topology MSPrimitive
open scoped ENNReal NNReal

variable {E : Type*} [MeasurableSpace E]

/-- Actual C1 conditional index CDFs derive the density-law field before
calling the PUBLIC actual-CDF version constructor. Only canonical derivative
positivity and boundedness are retained as source premises. There is no
topological feature structure, feature moment or index moment assumption.
CJN (2020), Condition MS(ii), supplement p.14. -/
theorem exists_measurable_indexDensity_of_cdf (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] {B : ℝ} (hB : 0 ≤ B)
    (hreg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t ∧ deriv (cdf (eta v)) t ≤ B) :
    ∃ (A : Set E) (f : E → ℝ → ℝ), MeasurableSet A ∧ Q Aᶜ = 0 ∧
      Measurable (Function.uncurry f) ∧
      (∀ v ∈ A, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
      (∀ v ∉ A, ∀ t, f v t = 0) ∧ (∀ v t, 0 ≤ f v t ∧ f v t ≤ B) ∧
      (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      (∀ᵐ v ∂Q, ∀ t, 0 < f v t) ∧ (∀ᵐ v ∂Q, Continuous (f v)) ∧
      ∀ᵐ v ∂Q, Integrable (f v) ∧ (∫ t, f v t) = 1 ∧
        (∫⁻ t, ENNReal.ofReal (f v t)) = 1 := by
  have hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (deriv (cdf (eta v)) t)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t ∧ deriv (cdf (eta v)) t ≤ B :=
    hreg.mono fun v hv ↦ ⟨hv.1, measure_eq_withDensity_deriv_cdf hv.1, hv.2⟩
  obtain ⟨A, f, hA, hAQ, hfm, hcanon, hzero, hfB, hden, hfpos, hfcont⟩ :=
    MSPrimitive.exists_measurable_indexDensity Q eta hB hIndex
  have hAAE : ∀ᵐ v ∂Q, v ∈ A := by rw [ae_iff]; exact hAQ
  refine ⟨A, f, hA, hAQ, hfm, hcanon, hzero, hfB, hden, hfpos, hfcont, ?_⟩
  filter_upwards [hreg, hAAE] with v hv hAv
  have he : f v = deriv (cdf (eta v)) := funext fun t ↦ hcanon v hAv t
  rw [he]
  exact ⟨integrable_deriv_cdf hv.1, integral_deriv_cdf hv.1, lintegral_ofReal_deriv_cdf hv.1⟩

private theorem indexCDF_eq_of_rat {F : ℝ → ℝ} (mu : Measure ℝ)
    (hF : Continuous F) (hrat : ∀ q : ℚ, F q = cdf mu q) (t : ℝ) : F t = cdf mu t := by
  obtain ⟨q, _, hqgt, hqt⟩ := Real.exists_seq_rat_strictAnti_tendsto t
  have ht : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝[Ici t] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqt, Eventually.of_forall fun n ↦ (hqgt n).le⟩
  have ha := (hF.tendsto t).comp hqt
  have hb := ((cdf mu).right_continuous t).tendsto.comp ht
  have he : (fun n ↦ F (q n)) = (fun n ↦ cdf mu (q n)) := funext fun n ↦ hrat (q n)
  simp only [Function.comp_def] at ha hb
  rw [he] at ha
  exact tendsto_nhds_unique ha hb

/-- A source-given index CDF needs only per-rational Q-AE agreement to the
ACTUAL Markov kernel. C1 continuity and right-rational limits give ALL-t
agreement on one full FEATURE event. The derived canonical density law
actively invokes the public version constructor; H normalization,
monotonicity and the SAME f's properness are conclusions, not premises.
CJN (2020), Condition MS(ii), supplement p.14. -/
theorem exists_measurable_indexDensity_of_givenCDF (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (H : E → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hreg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (H v) ∧ ∀ t, 0 < deriv (H v) t ∧ deriv (H v) t ≤ B)
    (hagree : ∀ q : ℚ, ∀ᵐ v ∂Q, H v q = cdf (eta v) q) :
    ∃ (A : Set E) (f : E → ℝ → ℝ), MeasurableSet A ∧ Q Aᶜ = 0 ∧
      Measurable (Function.uncurry f) ∧
      (∀ v ∈ A, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
      (∀ v ∉ A, ∀ t, f v t = 0) ∧ (∀ v t, 0 ≤ f v t ∧ f v t ≤ B) ∧
      (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      (∀ᵐ v ∂Q, ∀ t, 0 < f v t) ∧ (∀ᵐ v ∂Q, Continuous (f v)) ∧
      (∀ᵐ v ∂Q, Integrable (f v) ∧ (∫ t, f v t) = 1 ∧
        (∫⁻ t, ENNReal.ofReal (f v t)) = 1) ∧
      ∀ᵐ v ∂Q, v ∈ A ∧ (∀ t, H v t = cdf (eta v) t) ∧ Monotone (H v) ∧
        Tendsto (H v) atBot (𝓝 0) ∧ Tendsto (H v) atTop (𝓝 1) ∧
        ∀ t, f v t = deriv (H v) t := by
  have hrat : ∀ᵐ v ∂Q, ∀ q : ℚ, H v q = cdf (eta v) q := ae_all_iff.mpr hagree
  have heq : ∀ᵐ v ∂Q, H v = (cdf (eta v) : ℝ → ℝ) := by
    filter_upwards [hreg, hrat] with v hv hq
    exact funext fun t ↦ indexCDF_eq_of_rat (eta v) hv.1.continuous hq t
  have hActual : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      ∀ t, 0 < deriv (cdf (eta v)) t ∧ deriv (cdf (eta v)) t ≤ B := by
    filter_upwards [hreg, heq] with v hv he
    rwa [he] at hv
  obtain ⟨A, f, hA, hAQ, hfm, hcanon, hzero, hfB, hden, hfpos, hfcont, hnorm⟩ :=
    exists_measurable_indexDensity_of_cdf Q eta hB hActual
  have hAAE : ∀ᵐ v ∂Q, v ∈ A := by rw [ae_iff]; exact hAQ
  refine ⟨A, f, hA, hAQ, hfm, hcanon, hzero, hfB, hden, hfpos, hfcont, hnorm, ?_⟩
  filter_upwards [heq, hAAE] with v he hv
  refine ⟨hv, fun t ↦ congrFun he t, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact monotone_cdf (eta v)
  · rw [he]
    exact tendsto_cdf_atBot (eta v)
  · rw [he]
    exact tendsto_cdf_atTop (eta v)
  · intro t
    rw [he]
    exact hcanon v hv t

private theorem cdf_index_standardCauchy (t : ℝ) :
    cdf (cauchyMeasure 0 1) t = 1 / 2 + Real.arctan t / Real.pi := by
  rw [cdf_eq_real, cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hfm : AEMeasurable (cauchyPDF 0 1) (volume.restrict (Iic t)) :=
    (measurable_cauchyPDF 0 1).aemeasurable
  have hft : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Iic t → cauchyPDF 0 1 x < ⊤ :=
    ae_of_all _ fun x _ ↦ ENNReal.ofReal_lt_top
  rw [withDensity_real_apply_eq_integral (μ := volume) (f := cauchyPDF 0 1) (s := Iic t)
    hfm hft measurableSet_Iic.nullMeasurableSet]
  have he : ∀ x : ℝ, (cauchyPDF 0 1 x).toReal = Real.pi⁻¹ * (1 + x ^ 2)⁻¹ := by
    intro x
    rw [cauchyPDF, ENNReal.toReal_ofReal (cauchyPDF_pos 0 (by norm_num) x).le]
    simp only [cauchyPDFReal, NNReal.coe_one, sub_zero, one_pow, mul_one, add_comm]
  simp_rw [he]
  rw [integral_const_mul, integral_Iic_inv_one_add_sq]
  field_simp [Real.pi_ne_zero]
  ring

private theorem hasDerivAt_arctan_indexCDF (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 / 2 + Real.arctan t / Real.pi)
      (Real.pi⁻¹ * (1 + t ^ 2)⁻¹) t := by
  simpa only [div_eq_mul_inv, mul_comm] using
    ((Real.hasDerivAt_arctan' t).div_const Real.pi).const_add (1 / 2 : ℝ)

private theorem indexCauchy_density_pos_bound (t : ℝ) :
    0 < Real.pi⁻¹ * (1 + t ^ 2)⁻¹ ∧ Real.pi⁻¹ * (1 + t ^ 2)⁻¹ ≤ Real.pi⁻¹ := by
  constructor
  · positivity
  · rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)).mpr
    exact le_mul_of_one_le_right (inv_nonneg.mpr Real.pi_pos.le) (by nlinarith [sq_nonneg t])

private theorem forall_bool_of_uniform_ae {p : Bool → Prop}
    (h : ∀ᵐ v ∂unifLaw (id : Bool → Bool), p v) : ∀ v : Bool, p v := by
  rw [unifLaw, Measure.ae_ennreal_smul_measure_iff (by simp)] at h
  rw [ae_finsetSum_measure_iff] at h
  intro v
  have hv := h v (Finset.mem_univ v)
  simpa only [ae_dirac_eq, Filter.Eventually, Filter.mem_pure, Set.mem_ofPred_eq, id_eq] using! hv

/-- An actual standard-Cauchy conditional index law under a genuine
two-atom feature law discharges the NEW source-CDF frontend. Its actual
CDF is computed from the measure before C1/positive bounded canonical
derivative properties. The desired canonical density-law identity and
normalization are NOT inputs to this call. The SAME returned f preserves
ALL t at BOTH positive-probability features, is proper and normalized,
and its original kernel assigns mass1/4 to(0,1]. No index moment is used.
CJN (2020), selected index-CDF clause MS(ii), supplement p.14. -/
theorem exists_standardCauchy_indexCDF_frontend :
    let Q := unifLaw (id : Bool → Bool)
    let eta : Kernel Bool ℝ := Kernel.const Bool (cauchyMeasure 0 1)
    ∃ (A : Set Bool) (f : Bool → ℝ → ℝ), MeasurableSet A ∧ Q Aᶜ = 0 ∧
      Measurable (Function.uncurry f) ∧ (∀ v, v ∈ A) ∧
      (∀ v t, f v t = Real.pi⁻¹ * (1 + t ^ 2)⁻¹) ∧
      (∀ v, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      (∀ v, Integrable (f v) ∧ (∫ t, f v t) = 1 ∧
        (∫⁻ t, ENNReal.ofReal (f v t)) = 1) ∧
      ∀ v, eta v (Ioc (0 : ℝ) 1) = 1 / 4 := by
  let Q := unifLaw (id : Bool → Bool)
  let eta : Kernel Bool ℝ := Kernel.const Bool (cauchyMeasure 0 1)
  let : IsProbabilityMeasure Q := isProbabilityMeasure_unifLaw _
  let : IsMarkovKernel eta := inferInstanceAs
    (IsMarkovKernel (Kernel.const Bool (cauchyMeasure 0 1)))
  let H : Bool → ℝ → ℝ := fun _ t ↦ 1 / 2 + Real.arctan t / Real.pi
  have hreg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (H v) ∧
      ∀ t, 0 < deriv (H v) t ∧ deriv (H v) t ≤ Real.pi⁻¹ := by
    apply ae_of_all
    intro v
    refine ⟨contDiff_const.add (Real.contDiff_arctan.div_const Real.pi), fun t ↦ ?_⟩
    rw [(hasDerivAt_arctan_indexCDF t).deriv]
    exact indexCauchy_density_pos_bound t
  have hagree : ∀ q : ℚ, ∀ᵐ v ∂Q, H v q = cdf (eta v) q := fun q ↦
    ae_of_all _ fun _ ↦ (cdf_index_standardCauchy q).symm
  obtain ⟨A, f, hA, hAQ, hfm, hcanon, _, _, hden, _, _, hnorm, hH⟩ :=
    exists_measurable_indexDensity_of_givenCDF Q eta H (inv_nonneg.mpr Real.pi_pos.le)
      hreg hagree
  have hAAE : ∀ᵐ v ∂Q, v ∈ A := by rw [ae_iff]; exact hAQ
  have hAll : ∀ v : Bool, v ∈ A := forall_bool_of_uniform_ae hAAE
  refine ⟨A, f, hA, hAQ, hfm, hAll, ?_, forall_bool_of_uniform_ae hden,
    forall_bool_of_uniform_ae hnorm, ?_⟩
  · intro v t
    rw [hcanon v (hAll v) t]
    have he : (cdf (eta v) : ℝ → ℝ) = fun t ↦ 1 / 2 + Real.arctan t / Real.pi :=
      funext cdf_index_standardCauchy
    rw [he]
    exact (hasDerivAt_arctan_indexCDF t).deriv
  · intro v
    have hm := congrArg (fun mu : Measure ℝ ↦ mu (Ioc (0 : ℝ) 1))
      (measure_cdf (eta v))
    rw [StieltjesFunction.measure_Ioc] at hm
    rw [← hm]
    change ENNReal.ofReal (cdf (cauchyMeasure 0 1) 1 - cdf (cauchyMeasure 0 1) 0) = _
    rw [cdf_index_standardCauchy, cdf_index_standardCauchy, Real.arctan_one, Real.arctan_zero]
    have hp : Real.pi / 4 / Real.pi = (1 / 4 : ℝ) := by field_simp [Real.pi_ne_zero]
    simp only [zero_div, add_zero, add_sub_cancel_left, hp]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num

end EmpiricalProcess.CubeRoot.IndexCDF
