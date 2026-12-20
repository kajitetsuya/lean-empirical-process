/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootVaryingKernelHessian
import EmpiricalProcess.Literature.CubeRootCondMaxScoreFeasibleBootstrap

/-!
# Conditional maximum score with a localization-dependent response

The panel response is retained with probability `(1+w²)/2` for a localization
coordinate `w` uniform on `[-1,1]`, and otherwise both binary responses are set
to false. Regressors and localization retain their original marginal law, while
the response depends on localization. The actual CMS signed density varies with
its bandwidth, giving a nondegenerate example of varying kernel-curvature bias.
The closing theorem constructs sample and bootstrap measurable near maximizers,
uses the empirical curvature at the selected sample estimator, and gives an
explicit conditional Gaussian argmax limit. The limit matrix is `I/8`.

The criterion and empirical Hessian have the normalization of Cattaneo, Jansson
and Nagasawa (2020), Section 4.3, p. 2213. No latent dynamic-panel identification
result is asserted for this constructed criterion-level model.
-/

namespace EmpiricalProcess.CubeRoot

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ZCMS" => (Bool × Bool × ℝ × E2) × ℝ
local notation "Bilin" => E2 →L[ℝ] E2 →L[ℝ] ℝ

/-- The response-retention probability, equal to `(1+w²)/2` on `[-1,1]`. -/
noncomputable def cmsResponseKeepProb (w : ℝ) : ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun w => (1 + w ^ 2) / 2) w

private theorem measurable_cmsResponseKeepProb : Measurable cmsResponseKeepProb :=
  (show Measurable (fun w : ℝ => (1 + w ^ 2) / 2) by fun_prop).indicator measurableSet_Icc

private theorem cmsResponseKeepProb_nonneg (w : ℝ) : 0 ≤ cmsResponseKeepProb w := by
  exact indicator_nonneg (fun _ _ => by positivity) w

private theorem cmsResponseKeepProb_le_one (w : ℝ) : cmsResponseKeepProb w ≤ 1 := by
  by_cases hw : w ∈ Icc (-1 : ℝ) 1
  · rw [cmsResponseKeepProb, indicator_of_mem hw]
    have hp : 0 ≤ (1 - w) * (w + 1) := mul_nonneg (by linarith [hw.2]) (by linarith [hw.1])
    nlinarith
  · rw [cmsResponseKeepProb, indicator_of_notMem hw]
    norm_num

private def cmsResponseZero (z : ZCMS) : ZCMS :=
  ((false, false, cmsX1 z, cmsX2 z), z.2)

private theorem measurable_cmsResponseZero : Measurable cmsResponseZero := by
  unfold cmsResponseZero
  exact (measurable_const.prodMk (measurable_const.prodMk
    (measurable_cmsX1.prodMk measurable_cmsX2))).prodMk measurable_snd

private noncomputable def cmsKeepLaw : Measure ZCMS :=
  cmsExample.withDensity (fun z => ENNReal.ofReal (cmsResponseKeepProb z.2))

private noncomputable def cmsDropLaw : Measure ZCMS :=
  cmsExample.withDensity (fun z => ENNReal.ofReal (1 - cmsResponseKeepProb z.2))

private theorem measurable_keepDensity :
    Measurable (fun z : ZCMS => ENNReal.ofReal (cmsResponseKeepProb z.2)) :=
  ENNReal.measurable_ofReal.comp (measurable_cmsResponseKeepProb.comp measurable_snd)

private theorem measurable_dropDensity :
    Measurable (fun z : ZCMS => ENNReal.ofReal (1 - cmsResponseKeepProb z.2)) :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.sub (measurable_cmsResponseKeepProb.comp measurable_snd))

private instance : IsFiniteMeasure cmsKeepLaw := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  calc ∫⁻ z, ENNReal.ofReal (cmsResponseKeepProb z.2) ∂cmsExample ≤ ∫⁻ _z, 1 ∂cmsExample :=
      lintegral_mono fun z => by
        simpa using ENNReal.ofReal_le_ofReal (cmsResponseKeepProb_le_one z.2)
    _ < ∞ := by simp

private instance : IsFiniteMeasure cmsDropLaw := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  calc ∫⁻ z, ENNReal.ofReal (1 - cmsResponseKeepProb z.2) ∂cmsExample ≤ ∫⁻ _z, 1 ∂cmsExample :=
      lintegral_mono fun z => by
        simpa using ENNReal.ofReal_le_ofReal (by linarith [cmsResponseKeepProb_nonneg z.2] :
          1 - cmsResponseKeepProb z.2 ≤ 1)
    _ < ∞ := by simp

private theorem cmsKeepLaw_add_cmsDropLaw : cmsKeepLaw + cmsDropLaw = cmsExample := by
  rw [cmsKeepLaw, cmsDropLaw, ← withDensity_add_left measurable_keepDensity]
  have he : (fun z : ZCMS => ENNReal.ofReal (cmsResponseKeepProb z.2) +
      ENNReal.ofReal (1 - cmsResponseKeepProb z.2)) = 1 := by
    funext z
    rw [← ENNReal.ofReal_add (cmsResponseKeepProb_nonneg z.2)
      (sub_nonneg.mpr (cmsResponseKeepProb_le_one z.2))]
    simp
  change cmsExample.withDensity (fun z : ZCMS => ENNReal.ofReal (cmsResponseKeepProb z.2) +
    ENNReal.ofReal (1 - cmsResponseKeepProb z.2)) = cmsExample
  rw [he, withDensity_one]

/-- The actual CMS data law obtained by suppressing the panel response with a
localization-dependent probability. The two components preserve `(x₁,x₂,w)`. -/
noncomputable def cmsDependentExample : Measure ZCMS :=
  cmsKeepLaw + cmsDropLaw.map cmsResponseZero

/-- The two response-gating branches have total mass one. This certifies the
constructed model for the CMS criterion in CJN (2020), Section 4.3, p. 2213;
the response gate is part of this construction, not an assumption from the paper. -/
instance instIsProbabilityMeasureCmsDependentExample :
    IsProbabilityMeasure cmsDependentExample := by
  constructor
  rw [cmsDependentExample, Measure.add_apply,
    Measure.map_apply measurable_cmsResponseZero MeasurableSet.univ, preimage_univ,
    ← Measure.add_apply, cmsKeepLaw_add_cmsDropLaw, measure_univ]

private theorem lintegral_cmsDependentExample {g : ZCMS → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂cmsDependentExample =
      (∫⁻ z, ENNReal.ofReal (cmsResponseKeepProb z.2) * g z ∂cmsExample) +
      ∫⁻ z, ENNReal.ofReal (1 - cmsResponseKeepProb z.2) * g (cmsResponseZero z) ∂cmsExample := by
  rw [cmsDependentExample, lintegral_add_measure, lintegral_map hg measurable_cmsResponseZero,
    cmsKeepLaw, cmsDropLaw]
  congr 1
  · exact lintegral_withDensity_eq_lintegral_mul cmsExample measurable_keepDensity hg
  · exact lintegral_withDensity_eq_lintegral_mul cmsExample measurable_dropDensity
      (show Measurable (fun z : ZCMS => g (cmsResponseZero z)) from
        hg.comp measurable_cmsResponseZero)

private theorem integral_cmsDependentExample {g : ZCMS → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ z, |g z| ≤ C) :
    ∫ z, g z ∂cmsDependentExample =
      (∫ z, cmsResponseKeepProb z.2 * g z ∂cmsExample) +
      ∫ z, (1 - cmsResponseKeepProb z.2) * g (cmsResponseZero z) ∂cmsExample := by
  have hi : ∀ (ν : Measure ZCMS) [IsFiniteMeasure ν], Integrable g ν := fun _ _ =>
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hC z)
  rw [cmsDependentExample, integral_add_measure (hi _) (hi _),
    integral_map measurable_cmsResponseZero.aemeasurable hg.aestronglyMeasurable,
    cmsKeepLaw, cmsDropLaw,
    integral_withDensity_eq_integral_toReal_smul (μ := cmsExample) measurable_keepDensity
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (μ := cmsExample) measurable_dropDensity
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1 <;> apply integral_congr_ae
  · exact ae_of_all _ fun z => by
      change (ENNReal.ofReal (cmsResponseKeepProb z.2)).toReal • g z =
        cmsResponseKeepProb z.2 * g z
      rw [ENNReal.toReal_ofReal (cmsResponseKeepProb_nonneg z.2), smul_eq_mul]
  · exact ae_of_all _ fun z => by
      change (ENNReal.ofReal (1 - cmsResponseKeepProb z.2)).toReal • g (cmsResponseZero z) =
        (1 - cmsResponseKeepProb z.2) * g (cmsResponseZero z)
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (cmsResponseKeepProb_le_one z.2)), smul_eq_mul]

private theorem map_cmsDependentExample {T : Type*} [MeasurableSpace T]
    {f : ZCMS → T} (hf : Measurable f) (hz : ∀ z, f (cmsResponseZero z) = f z) :
    cmsDependentExample.map f = cmsExample.map f := by
  have he : f ∘ cmsResponseZero = f := funext hz
  rw [cmsDependentExample, Measure.map_add _ _ hf,
    Measure.map_map hf measurable_cmsResponseZero, he,
    ← Measure.map_add _ _ hf, cmsKeepLaw_add_cmsDropLaw]

private theorem cmsDependentExample_x2_law :
    cmsDependentExample.map (cmsX2 (E := E2) (F := ℝ)) = cmsExample.map cmsX2 :=
  map_cmsDependentExample measurable_cmsX2 (fun _ => rfl)

private theorem cmsDependentExample_index_law :
    cmsDependentExample.map (indexPt (cmsX1 (E := E2) (F := ℝ)) cmsX2) =
      cmsExample.map (indexPt cmsX1 cmsX2) :=
  map_cmsDependentExample (measurable_indexPt measurable_cmsX1 measurable_cmsX2) (fun _ => rfl)

private theorem cmsExample_feature_law :
    cmsExample.map (cmsX2 (E := E2) (F := ℝ)) = pmsExample.map pmsX2 := by
  have he : (cmsX2 : ZCMS → E2) = pmsX2 ∘ Prod.fst := rfl
  rw [he, ← Measure.map_map measurable_pmsX2 measurable_fst,
    cmsExample, Measure.map_fst_prod, measure_univ, one_smul]

private theorem integral_feature_cmsDependentExample {g : E2 → ℝ} (hg : Measurable g) :
    ∫ z, g (cmsX2 z) ∂cmsDependentExample = ∫ z, g (pmsX2 z) ∂pmsExample := by
  have h1 := integral_map (μ := cmsDependentExample) measurable_cmsX2.aemeasurable
    hg.aestronglyMeasurable
  have h2 := integral_map (μ := pmsExample) measurable_pmsX2.aemeasurable hg.aestronglyMeasurable
  rw [cmsDependentExample_x2_law, cmsExample_feature_law] at h1
  exact h1.symm.trans h2

private theorem lintegral_feature_cmsDependentExample {g : E2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g (cmsX2 z) ∂cmsDependentExample = ∫⁻ z, g (pmsX2 z) ∂pmsExample := by
  have h1 := lintegral_map hg (measurable_cmsX2 : Measurable (cmsX2 : ZCMS → E2))
    (μ := cmsDependentExample)
  have h2 := lintegral_map hg measurable_pmsX2 (μ := pmsExample)
  rw [cmsDependentExample_x2_law, cmsExample_feature_law] at h1
  exact h1.symm.trans h2

private theorem integral_keep_kernel_cmsWLaw {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (c : ℝ) :
    (∫ w, cmsResponseKeepProb w * (c * (Icc (-b) b).indicator 1 w / b) ∂cmsWLaw) =
      c * (1 + b ^ 2 / 3) / 2 := by
  have hsub : Icc (-b) b ⊆ Icc (-1 : ℝ) 1 := fun w hw => ⟨by linarith [hw.1],
    by linarith [hw.2]⟩
  have he : (fun w => cmsResponseKeepProb w * (c * (Icc (-b) b).indicator 1 w / b)) =
      (Icc (-b) b).indicator (fun w => (c / (2 * b)) * (1 + w ^ 2)) := by
    funext w
    by_cases hw : w ∈ Icc (-b) b
    · rw [indicator_of_mem hw, cmsResponseKeepProb, indicator_of_mem (hsub hw),
        indicator_of_mem hw]
      simp only [Pi.one_apply]
      ring
    · rw [indicator_of_notMem hw, indicator_of_notMem hw]
      simp
  rw [he, cmsWLaw, integral_smul_nnreal_measure, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsub,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((continuous_pow 2).intervalIntegrable _ _), intervalIntegral.integral_const, integral_pow]
  simp only [NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat, smul_eq_mul]
  field_simp [hb.ne']
  ring

private theorem integrable_keep_kernel {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable (fun w => cmsResponseKeepProb w * (c * (Icc (-b) b).indicator 1 w / b)) cmsWLaw := by
  have hgm : Measurable fun w : ℝ =>
      cmsResponseKeepProb w * (c * (Icc (-b) b).indicator 1 w / b) :=
    measurable_cmsResponseKeepProb.mul
      ((measurable_const.mul (measurable_one.indicator measurableSet_Icc)).div_const _)
  apply Integrable.of_bound hgm.aestronglyMeasurable (|c| / b)
  exact ae_of_all _ fun w => by
    by_cases hw : w ∈ Icc (-b) b
    · rw [indicator_of_mem hw]
      simp only [Pi.one_apply, mul_one, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos hb, abs_of_nonneg (cmsResponseKeepProb_nonneg w)]
      exact mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hb.le)
        (cmsResponseKeepProb_le_one w)
    · rw [indicator_of_notMem hw]
      simp only [mul_zero, zero_div, Real.norm_eq_abs, abs_zero]
      positivity

private theorem lintegral_keep_kernel_cmsWLaw {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ w, ENNReal.ofReal
      (cmsResponseKeepProb w * (c * (Icc (-b) b).indicator 1 w / b)) ∂cmsWLaw) =
      ENNReal.ofReal (c * (1 + b ^ 2 / 3) / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_keep_kernel_cmsWLaw hb hb1 c]
  · exact integrable_keep_kernel hb c
  · exact ae_of_all _ fun w => mul_nonneg (cmsResponseKeepProb_nonneg w)
      (div_nonneg (mul_nonneg hc (indicator_nonneg (fun _ _ => by norm_num) w)) hb.le)

/-- The signed conditional density of the constructed CMS law. Its scalar factor
depends on the localization bandwidth, unlike the independent model. This
definition uses the actual CMS normalization of CJN (2020), Section 4.3, p. 2213. -/
noncomputable def cmsDependentSignedDensity (n : ℕ) (v : E2) (t : ℝ) : ℝ :=
  ((1 + cmsBandwidth n ^ 2 / 3) / 4) * pmsExampleSignedDensity v t

private theorem measurable_cmsDependentSignedDensity (n : ℕ) :
    Measurable (Function.uncurry (cmsDependentSignedDensity n)) :=
  measurable_const.mul measurable_pmsExampleSignedDensity

private theorem measurable_uniformCMSKernel : Measurable cmsExampleKernel :=
  measurable_const.mul (measurable_one.indicator measurableSet_Icc)

private theorem abs_uniformCMSKernel_le (u : ℝ) : |cmsExampleKernel u| ≤ (2⁻¹ : ℝ) := by
  by_cases hu : u ∈ Icc (-1 : ℝ) 1
  · rw [cmsExampleKernel, indicator_of_mem hu]
    norm_num
  · rw [cmsExampleKernel, indicator_of_notMem hu]
    norm_num

private theorem abs_cmsDependentWeight_le (n : ℕ) (z : ZCMS) :
    |cmsWeight cmsExampleKernel (cmsBandwidth n) z| ≤ 2⁻¹ / cmsBandwidth n := by
  have h := mul_abs_cmsWeight_le abs_uniformCMSKernel_le (cmsBandwidth_pos n) z
  rw [Module.finrank_self, pow_one] at h
  rw [le_div_iff₀ (cmsBandwidth_pos n), mul_comm]
  exact h

private theorem cmsWeight_responseZero (b : ℝ) (z : ZCMS) :
    cmsWeight cmsExampleKernel b (cmsResponseZero z) = 0 := by
  simp [cmsWeight, cmsResponseZero, pmsY]

private theorem integral_dep_of_zero_response {g : ZCMS → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ z, |g z| ≤ B) (hz : ∀ z, g (cmsResponseZero z) = 0) :
    ∫ z, g z ∂cmsDependentExample = ∫ z, cmsResponseKeepProb z.2 * g z ∂cmsExample := by
  rw [integral_cmsDependentExample hg hB]
  simp_rw [hz, mul_zero]
  simp

private theorem lintegral_dep_of_zero_response {g : ZCMS → ℝ≥0∞} (hg : Measurable g)
    (hz : ∀ z, g (cmsResponseZero z) = 0) :
    ∫⁻ z, g z ∂cmsDependentExample =
      ∫⁻ z, ENNReal.ofReal (cmsResponseKeepProb z.2) * g z ∂cmsExample := by
  rw [lintegral_cmsDependentExample hg]
  simp_rw [hz, mul_zero]
  simp

/-- Exact signed density for the localization-dependent response model, using
the actual CMS weight `y κ(w/bₙ)/bₙ`. Its factor `(1+bₙ²/3)/4` varies with `n`.
This verifies the signed-density primitive for the CMS Hessian of CJN (2020),
Section 4.3, p. 2213, by polynomial integration for the constructed law; no
general Condition CMS identification result from supplement p. 22 is assumed. -/
theorem hasSignedIndexDensity_cmsDependentExample (n : ℕ) :
    HasSignedIndexDensity cmsDependentExample
      (cmsWeight cmsExampleKernel (cmsBandwidth n)) cmsX1 cmsX2 (cmsDependentSignedDensity n) := by
  intro g hg hg1
  let b := cmsBandwidth n
  let c := (1 + b ^ 2 / 3) / 4
  have hb : 0 < b := cmsBandwidth_pos n
  have hb1 : b ≤ 1 := cmsBandwidth_le_one n
  have hgm : Measurable fun z : ZCMS =>
      cmsWeight cmsExampleKernel b z * g (cmsX2 z, cmsX1 z) :=
    (measurable_cmsWeight measurable_uniformCMSKernel b).mul
      (hg.comp (measurable_cmsX2.prodMk measurable_cmsX1))
  have hgb : ∀ z : ZCMS,
      |cmsWeight cmsExampleKernel b z * g (cmsX2 z, cmsX1 z)| ≤ 2⁻¹ / b := fun z => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hg1 _) (abs_nonneg _)).trans
      (by simpa using abs_cmsDependentWeight_le n z)
  have hzero : ∀ z : ZCMS,
      cmsWeight cmsExampleKernel b (cmsResponseZero z) *
        g (cmsX2 (cmsResponseZero z), cmsX1 (cmsResponseZero z)) = 0 := fun z => by
    rw [cmsWeight_responseZero, zero_mul]
  have hleft : (∫ z, cmsWeight cmsExampleKernel b z * g (cmsX2 z, cmsX1 z)
      ∂cmsDependentExample) = c * ∫ z, pmsY z * g (pmsX2 z, pmsX1 z) ∂pmsExample := by
    rw [integral_dep_of_zero_response hgm hgb hzero]
    have he : (fun z : ZCMS => cmsResponseKeepProb z.2 *
        (cmsWeight cmsExampleKernel b z * g (cmsX2 z, cmsX1 z))) =
        fun z => (pmsY z.1 * g (pmsX2 z.1, pmsX1 z.1)) *
          (cmsResponseKeepProb z.2 * (2⁻¹ * (Icc (-b) b).indicator 1 z.2 / b)) := by
      funext z
      rw [cmsWeight, cmsKernel_eq hb]
      simp only [cmsX1, cmsX2]
      ring
    rw [he, cmsExample,
      integral_prod_mul (f := fun z : Bool × Bool × ℝ × E2 =>
        pmsY z * g (pmsX2 z, pmsX1 z))
        (g := fun w : ℝ => cmsResponseKeepProb w *
          (2⁻¹ * (Icc (-b) b).indicator 1 w / b)),
      integral_keep_kernel_cmsWLaw hb hb1 (2⁻¹ : ℝ)]
    dsimp [c]
    ring
  have hΦ : Measurable fun v : E2 => ∫ t, g (v, t) * pmsExampleSignedDensity v t :=
    (hg.mul measurable_pmsExampleSignedDensity).stronglyMeasurable.integral_prod_right.measurable
  have hpoint : ∀ v : E2, (∫ t, g (v, t) * cmsDependentSignedDensity n v t) =
      c * ∫ t, g (v, t) * pmsExampleSignedDensity v t := by
    intro v
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by dsimp [cmsDependentSignedDensity, c, b]; ring
  rw [hleft]
  simp_rw [hpoint]
  rw [integral_const_mul, integral_feature_cmsDependentExample hΦ,
    hasSignedIndexDensity_pmsExample g hg hg1]

private theorem hasWeightDensity_cmsDependentExample {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {v : ZCMS → ℝ} (hvm : Measurable v) (hz : ∀ z, v (cmsResponseZero z) = 0)
    (hv : ∀ z, v z ^ 2 = pmsY z.1 ^ 2 *
      (c * (Icc (-cmsBandwidth n) (cmsBandwidth n)).indicator 1 z.2 / cmsBandwidth n)) :
    HasIndexWeightDensity cmsDependentExample v cmsX1 cmsX2
      (fun u t => (c * (1 + cmsBandwidth n ^ 2 / 3) / 2) * pmsExampleWeightDensity u t) := by
  intro g hg
  let b := cmsBandwidth n
  let A := c * (1 + b ^ 2 / 3) / 2
  have hb : 0 < b := cmsBandwidth_pos n
  have hb1 : b ≤ 1 := cmsBandwidth_le_one n
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpw := hasIndexWeightDensity_pmsExample g hg
  have hΦ : Measurable fun u : E2 =>
      ∫⁻ t, g (u, t) * ENNReal.ofReal (pmsExampleWeightDensity u t) :=
    Measurable.lintegral_prod_right' (f := fun p : E2 × ℝ =>
      g p * ENNReal.ofReal (pmsExampleWeightDensity p.1 p.2))
      (hg.mul (ENNReal.measurable_ofReal.comp measurable_pmsExampleWeightDensity))
  have htest : Measurable fun z : ZCMS =>
      ENNReal.ofReal (v z ^ 2) * g (cmsX2 z, cmsX1 z) :=
    (ENNReal.measurable_ofReal.comp (hvm.pow_const 2)).mul
      (hg.comp (measurable_cmsX2.prodMk measurable_cmsX1))
  have hzero : ∀ z : ZCMS, ENNReal.ofReal (v (cmsResponseZero z) ^ 2) *
      g (cmsX2 (cmsResponseZero z), cmsX1 (cmsResponseZero z)) = 0 := fun z => by
    simp [hz z]
  have e1 : (fun z : ZCMS => ENNReal.ofReal (cmsResponseKeepProb z.2) *
      (ENNReal.ofReal (v z ^ 2) * g (cmsX2 z, cmsX1 z))) =
      fun z => (ENNReal.ofReal (pmsY z.1 ^ 2) * g (pmsX2 z.1, pmsX1 z.1)) *
        ENNReal.ofReal (cmsResponseKeepProb z.2 * (c * (Icc (-b) b).indicator 1 z.2 / b)) := by
    funext z
    rw [hv, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_mul (cmsResponseKeepProb_nonneg z.2)]
    simp only [cmsX1, cmsX2]
    ring
  have e2 : (fun z : ZCMS => ∫⁻ t, g (cmsX2 z, t) *
      ENNReal.ofReal (A * pmsExampleWeightDensity (cmsX2 z) t)) =
      fun z => ENNReal.ofReal A *
        ∫⁻ t, g (cmsX2 z, t) * ENNReal.ofReal (pmsExampleWeightDensity (cmsX2 z) t) := by
    funext z
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro t
    rw [ENNReal.ofReal_mul hA]
    ring
  have hleft : (∫⁻ z, ENNReal.ofReal (v z ^ 2) * g (cmsX2 z, cmsX1 z)
      ∂cmsDependentExample) =
      (∫⁻ z, ENNReal.ofReal (pmsY z ^ 2) * g (pmsX2 z, pmsX1 z) ∂pmsExample) *
        ENNReal.ofReal A := by
    have hgate : Measurable fun w : ℝ => ENNReal.ofReal
        (cmsResponseKeepProb w * (c * (Icc (-b) b).indicator 1 w / b)) :=
      ENNReal.measurable_ofReal.comp (measurable_cmsResponseKeepProb.mul
        ((measurable_const.mul (measurable_one.indicator measurableSet_Icc)).div_const _))
    rw [lintegral_dep_of_zero_response htest hzero, e1, cmsExample,
      lintegral_prod_mul
        (f := fun z => ENNReal.ofReal (pmsY z ^ 2) * g (pmsX2 z, pmsX1 z))
        (g := fun w => ENNReal.ofReal
          (cmsResponseKeepProb w * (c * (Icc (-b) b).indicator 1 w / b)))
        ((ENNReal.measurable_ofReal.comp (measurable_pmsY.pow_const 2)).mul
          (hg.comp (measurable_pmsX2.prodMk measurable_pmsX1))).aemeasurable
        hgate.aemeasurable,
      lintegral_keep_kernel_cmsWLaw hb hb1 hc]
  change _ = ∫⁻ z, (∫⁻ t, g (cmsX2 z, t) *
    ENNReal.ofReal (A * pmsExampleWeightDensity (cmsX2 z) t)) ∂cmsDependentExample
  rw [hleft, e2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_feature_cmsDependentExample hΦ, hpw]
  exact mul_comm _ _

private theorem cmsDependent_squaredWeightDensity (n : ℕ) :
    HasIndexWeightDensity cmsDependentExample
      (fun z => Real.sqrt (cmsBandwidth n) * cmsWeight cmsExampleKernel (cmsBandwidth n) z)
      cmsX1 cmsX2
      (fun v t => ((1 + cmsBandwidth n ^ 2 / 3) / 8) * pmsExampleWeightDensity v t) := by
  have hb := cmsBandwidth_pos n
  have h := hasWeightDensity_cmsDependentExample (n := n) (c := 4⁻¹) (by norm_num)
    (v := fun z => Real.sqrt (cmsBandwidth n) * cmsWeight cmsExampleKernel (cmsBandwidth n) z)
    (measurable_const.mul (measurable_cmsWeight measurable_uniformCMSKernel _))
    (fun z => by rw [cmsWeight_responseZero, mul_zero])
  have hsq : ∀ w : ℝ, ((Icc (-cmsBandwidth n) (cmsBandwidth n)).indicator (1 : ℝ → ℝ) w) ^ 2 =
      (Icc (-cmsBandwidth n) (cmsBandwidth n)).indicator 1 w := by
    intro w
    by_cases hw : w ∈ Icc (-cmsBandwidth n) (cmsBandwidth n)
    · rw [indicator_of_mem hw]; norm_num
    · rw [indicator_of_notMem hw]; norm_num
  have hv : ∀ z : ZCMS,
      (Real.sqrt (cmsBandwidth n) * cmsWeight cmsExampleKernel (cmsBandwidth n) z) ^ 2 =
      pmsY z.1 ^ 2 * (4⁻¹ * (Icc (-cmsBandwidth n) (cmsBandwidth n)).indicator 1 z.2 /
        cmsBandwidth n) := by
    intro z
    rw [mul_pow, Real.sq_sqrt hb.le, cmsWeight, cmsKernel_eq hb,
      mul_pow, div_pow, mul_pow, hsq]
    field_simp [hb.ne']
    ring
  convert h hv using 1
  funext v t
  ring

private theorem cmsDependent_absWeightDensity (n : ℕ) :
    HasIndexWeightDensity cmsDependentExample
      (fun z => Real.sqrt |cmsWeight cmsExampleKernel (cmsBandwidth n) z|) cmsX1 cmsX2
      (fun v t => ((1 + cmsBandwidth n ^ 2 / 3) / 4) * pmsExampleWeightDensity v t) := by
  have hb := cmsBandwidth_pos n
  have hm : Measurable fun z : ZCMS => |cmsWeight cmsExampleKernel (cmsBandwidth n) z| :=
    continuous_abs.measurable.comp (measurable_cmsWeight measurable_uniformCMSKernel _)
  have h := hasWeightDensity_cmsDependentExample (n := n) (c := 2⁻¹) (by norm_num)
    (v := fun z => Real.sqrt |cmsWeight cmsExampleKernel (cmsBandwidth n) z|)
    (Real.continuous_sqrt.measurable.comp hm)
    (fun z => by rw [cmsWeight_responseZero, abs_zero, Real.sqrt_zero])
  have hv : ∀ z : ZCMS, (Real.sqrt |cmsWeight cmsExampleKernel (cmsBandwidth n) z|) ^ 2 =
      pmsY z.1 ^ 2 * (2⁻¹ * (Icc (-cmsBandwidth n) (cmsBandwidth n)).indicator 1 z.2 /
        cmsBandwidth n) := by
    intro z
    have hK : 0 ≤ 2⁻¹ *
        (Icc (-cmsBandwidth n) (cmsBandwidth n)).indicator (1 : ℝ → ℝ) z.2 / cmsBandwidth n :=
      div_nonneg (mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ => by norm_num) _)) hb.le
    rw [Real.sq_sqrt (abs_nonneg _), cmsWeight, cmsKernel_eq hb, abs_mul,
      abs_of_nonneg hK, ← pmsY_sq_eq_abs]
  convert h hv using 1
  funext v t
  ring

private theorem dependentFactor_nonneg (n : ℕ) :
    0 ≤ (1 + cmsBandwidth n ^ 2 / 3) / 4 := by positivity

private theorem dependentFactor_le_one (n : ℕ) :
    (1 + cmsBandwidth n ^ 2 / 3) / 4 ≤ 1 := by
  have h0 := (cmsBandwidth_pos n).le
  have h1 := cmsBandwidth_le_one n
  have hp := mul_nonneg h0 (sub_nonneg.mpr h1)
  nlinarith

private theorem tendsto_dependentFactor :
    Tendsto (fun n => (1 + cmsBandwidth n ^ 2 / 3) / 4) atTop (𝓝 (4⁻¹ : ℝ)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono' atTop (Eventually.of_forall fun n => by linarith)
      tendsto_natCast_atTop_atTop
  have hb : Tendsto cmsBandwidth atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => 1 / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0)
    simpa only [cmsBandwidth, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn)
  have h := ((hb.pow 2).div_const 3).const_add 1 |>.div_const 4
  simpa using h

/-- The actual CMS signed density is not stable across sample sizes in this
constructed response-dependent law. The two bandwidths give distinct density
values at a nonzero basis direction and an interior index point. This is a
non-vacuity check for the varying-density counterpart of the CMS Hessian in
CJN (2020), Section 4.3, p. 2213, not a general source identification claim. -/
theorem cmsDependentSignedDensity_ne :
    cmsDependentSignedDensity 0 (msVecBasis 0) (3 / 4 : ℝ) ≠
      cmsDependentSignedDensity 3 (msVecBasis 0) (3 / 4 : ℝ) := by
  norm_num [cmsDependentSignedDensity, cmsBandwidth, pmsExampleSignedDensity,
    msVecSignedDensity]

private theorem integral_dep_of_integrable {g : ZCMS → ℝ} (hg : Measurable g)
    (hi : Integrable g cmsDependentExample) :
    ∫ z, g z ∂cmsDependentExample =
      (∫ z, cmsResponseKeepProb z.2 * g z ∂cmsExample) +
      ∫ z, (1 - cmsResponseKeepProb z.2) * g (cmsResponseZero z) ∂cmsExample := by
  have hs : Integrable g cmsKeepLaw ∧ Integrable g (cmsDropLaw.map cmsResponseZero) :=
    integrable_add_measure.mp hi
  rw [cmsDependentExample, integral_add_measure hs.1 hs.2,
    integral_map measurable_cmsResponseZero.aemeasurable hg.aestronglyMeasurable,
    cmsKeepLaw, cmsDropLaw,
    integral_withDensity_eq_integral_toReal_smul (μ := cmsExample) measurable_keepDensity
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (μ := cmsExample) measurable_dropDensity
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1 <;> apply integral_congr_ae
  · exact ae_of_all _ fun z => by
      change (ENNReal.ofReal (cmsResponseKeepProb z.2)).toReal • g z =
        cmsResponseKeepProb z.2 * g z
      rw [ENNReal.toReal_ofReal (cmsResponseKeepProb_nonneg z.2), smul_eq_mul]
  · exact ae_of_all _ fun z => by
      change (ENNReal.ofReal (1 - cmsResponseKeepProb z.2)).toReal • g (cmsResponseZero z) =
        (1 - cmsResponseKeepProb z.2) * g (cmsResponseZero z)
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (cmsResponseKeepProb_le_one z.2)), smul_eq_mul]

private theorem integrable_norm_four_cmsDependentExample :
    Integrable (fun z : ZCMS => ‖cmsX2 z‖ ^ 4) cmsDependentExample := by
  have h : Integrable (fun v : E2 => ‖v‖ ^ 4) (pmsExample.map pmsX2) :=
    (integrable_map_measure (by fun_prop) measurable_pmsX2.aemeasurable).mpr
      integrable_norm_pmsX2_pow_four_pmsExample
  rw [← cmsExample_feature_law, ← cmsDependentExample_x2_law] at h
  exact (integrable_map_measure (by fun_prop) measurable_cmsX2.aemeasurable).mp h

private theorem cmsDependent_weighted_fourth (n : ℕ) :
    Integrable (fun z : ZCMS => |cmsWeight cmsExampleKernel (cmsBandwidth n) z| * ‖cmsX2 z‖ ^ 4)
      cmsDependentExample ∧
    (∫ z : ZCMS, |cmsWeight cmsExampleKernel (cmsBandwidth n) z| * ‖cmsX2 z‖ ^ 4
      ∂cmsDependentExample) ≤ ∫ z, ‖pmsX2 z‖ ^ 4 ∂pmsExample := by
  let b := cmsBandwidth n
  have hb : 0 < b := cmsBandwidth_pos n
  have hb1 : b ≤ 1 := cmsBandwidth_le_one n
  have hm : Measurable fun z : ZCMS => |cmsWeight cmsExampleKernel b z| * ‖cmsX2 z‖ ^ 4 :=
    (continuous_abs.measurable.comp (measurable_cmsWeight measurable_uniformCMSKernel b)).mul
      (measurable_cmsX2.norm.pow_const 4)
  have hi : Integrable (fun z : ZCMS => |cmsWeight cmsExampleKernel b z| * ‖cmsX2 z‖ ^ 4)
      cmsDependentExample := by
    apply (integrable_norm_four_cmsDependentExample.const_mul (2⁻¹ / b)).mono'
      hm.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (abs_cmsDependentWeight_le n z) (by positivity)
  refine ⟨hi, ?_⟩
  rw [integral_dep_of_integrable hm hi]
  have hzero : ∀ z : ZCMS, (1 - cmsResponseKeepProb z.2) *
      (|cmsWeight cmsExampleKernel b (cmsResponseZero z)| * ‖cmsX2 (cmsResponseZero z)‖ ^ 4) =
      0 := fun z => by rw [cmsWeight_responseZero]; simp
  simp_rw [hzero]
  rw [integral_zero, add_zero]
  have he : (fun z : ZCMS => cmsResponseKeepProb z.2 *
      (|cmsWeight cmsExampleKernel b z| * ‖cmsX2 z‖ ^ 4)) =
      fun z => (|pmsY z.1| * ‖pmsX2 z.1‖ ^ 4) *
        (cmsResponseKeepProb z.2 * (2⁻¹ * (Icc (-b) b).indicator 1 z.2 / b)) := by
    funext z
    have hK : 0 ≤ 2⁻¹ * (Icc (-b) b).indicator (1 : ℝ → ℝ) z.2 / b :=
      div_nonneg (mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ => by norm_num) _)) hb.le
    rw [cmsWeight, cmsKernel_eq hb, abs_mul, abs_of_nonneg hK]
    simp only [cmsX2]
    ring
  rw [he, cmsExample,
    integral_prod_mul (f := fun z : Bool × Bool × ℝ × E2 => |pmsY z| * ‖pmsX2 z‖ ^ 4)
      (g := fun w : ℝ => cmsResponseKeepProb w *
        (2⁻¹ * (Icc (-b) b).indicator 1 w / b)),
    integral_keep_kernel_cmsWLaw hb hb1 (2⁻¹ : ℝ)]
  have hI : Integrable (fun z => |pmsY z| * ‖pmsX2 z‖ ^ 4) pmsExample := by
    apply integrable_norm_pmsX2_pow_four_pmsExample.mono'
      (measurable_pmsY.norm.mul (measurable_pmsX2.norm.pow_const 4)).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      have hnonneg : 0 ≤ |pmsY z| * ‖pmsX2 z‖ ^ 4 :=
        mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) 4)
      change ‖|pmsY z| * ‖pmsX2 z‖ ^ 4‖ ≤ ‖pmsX2 z‖ ^ 4
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact mul_le_of_le_one_left (by positivity) (abs_pmsY_le_one z)
  have hle : (∫ z, |pmsY z| * ‖pmsX2 z‖ ^ 4 ∂pmsExample) ≤
      ∫ z, ‖pmsX2 z‖ ^ 4 ∂pmsExample :=
    integral_mono hI integrable_norm_pmsX2_pow_four_pmsExample fun z =>
      mul_le_of_le_one_left (by positivity) (abs_pmsY_le_one z)
  have hc : 2⁻¹ * (1 + b ^ 2 / 3) / 2 ≤ (1 : ℝ) := by
    convert dependentFactor_le_one n using 1
    dsimp [b]
    ring
  exact (mul_le_of_le_one_right (integral_nonneg fun _ => by positivity) hc).trans hle

/-- Actual empirical CMS kernel-Hessian consistency for a rate-consistent
estimator in the response-dependent model. All signed-density variation, density
bounds, moments, kernel and joint-bandwidth conditions are discharged. The
estimator can use the same observations as the empirical matrix.

This is a nondegenerate constructed counterpart for the Hessian in CJN (2020),
Section 4.3, p. 2213; supplement p. 22 states its relation to Lemma MS but omits
precise joint conditions. The dominated triangular bias proof on supplement
pp. 17-18 is used with the sufficient bandwidths `bₙ=(n+1)^{-1/2}` and
`hₙ=n^{-1/16}`. No general HK identification or weaker bandwidth claim is made. -/
theorem tendstoOuterProb_cmsKernelHess_cmsDependentExample_of_rate
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ZCMS} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => cmsDependentExample)
    {θhat : ℕ → Ω → E2}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω =>
      ((n : ℝ) * cmsBandwidth n) ^ (1 / 3 : ℝ) * ‖θhat n ω - msVecTheta0‖) :
    TendstoOuterProb μ
      (fun n ω => cmsKernelHess cmsExampleKernel (cmsBandwidth n) biweightDeriv
        (msExampleBandwidth n) (θhat n ω) (fun i : Fin n => X i ω)) atTop
      (fun _ => -indexHess (cmsDependentExample.map (cmsX2 (E := E2) (F := ℝ)))
        (fun _ _ => (4⁻¹ : ℝ)) msVecTheta0) := by
  let ψ : ℕ → E2 → ℝ → ℝ := fun n v t =>
    ((1 + cmsBandwidth n ^ 2 / 3) / 8) * pmsExampleWeightDensity v t
  let φ : ℕ → E2 → ℝ → ℝ := fun n v t =>
    ((1 + cmsBandwidth n ^ 2 / 3) / 4) * pmsExampleWeightDensity v t
  have hψB : ∀ n v t, ψ n v t ≤ 1 := by
    intro n v t
    have hcn := dependentFactor_le_one n
    have hbase0 : 0 ≤ pmsExampleWeightDensity v t :=
      mul_nonneg (by norm_num) (msVecDensity_nonneg v t)
    have hbase1 : pmsExampleWeightDensity v t ≤ 1 := by
      have h := msVecDensity_le_one v t
      dsimp [pmsExampleWeightDensity]
      linarith
    have hcf : (1 + cmsBandwidth n ^ 2 / 3) / 8 ≤ 1 := by linarith
    exact (mul_le_mul_of_nonneg_right hcf hbase0).trans (by simpa using hbase1)
  have hφB : ∀ n v t, φ n v t ≤ 1 := by
    intro n v t
    have hbase0 : 0 ≤ pmsExampleWeightDensity v t :=
      mul_nonneg (by norm_num) (msVecDensity_nonneg v t)
    have hbase1 : pmsExampleWeightDensity v t ≤ 1 := by
      have h := msVecDensity_le_one v t
      dsimp [pmsExampleWeightDensity]
      linarith
    exact (mul_le_mul_of_nonneg_right (dependentFactor_le_one n) hbase0).trans
      (by simpa using hbase1)
  have hκB : ∀ n v t, |cmsDependentSignedDensity n v t| ≤ 1 := by
    intro n v t
    have hbase : |pmsExampleSignedDensity v t| ≤ 1 := by
      have h := abs_msVecSignedDensity_le v t
      norm_num [pmsExampleSignedDensity, abs_mul] at h ⊢
      linarith
    rw [cmsDependentSignedDensity, abs_mul, abs_of_nonneg (dependentFactor_nonneg n)]
    exact (mul_le_mul_of_nonneg_left hbase (dependentFactor_nonneg n)).trans
      (by simpa using dependentFactor_le_one n)
  have hderiv : ∀ᵐ v ∂(cmsDependentExample.map (cmsX2 (E := E2) (F := ℝ))),
      ∀ n t, |t + ⟪v, msVecTheta0⟫| < 2⁻¹ * ‖v‖ →
        HasDerivAt (cmsDependentSignedDensity n v) ((1 + cmsBandwidth n ^ 2 / 3) / 4) t := by
    rw [cmsDependentExample_x2_law, cmsExample_feature_law]
    filter_upwards [pmsExample_band.1] with v hv n t ht
    change HasDerivAt (fun t => ((1 + cmsBandwidth n ^ 2 / 3) / 4) *
      pmsExampleSignedDensity v t) ((1 + cmsBandwidth n ^ 2 / 3) / 4) t
    simpa only [mul_one] using
      (hv t ht).const_mul ((1 + cmsBandwidth n ^ 2 / 3) / 4)
  have hbound : ∀ᵐ v ∂(cmsDependentExample.map (cmsX2 (E := E2) (F := ℝ))),
      ∀ n t, |t + ⟪v, msVecTheta0⟫| < 2⁻¹ * ‖v‖ →
        |(1 + cmsBandwidth n ^ 2 / 3) / 4| ≤ (1 : ℝ) := by
    exact ae_of_all _ fun _ n _ _ => by
      rw [abs_of_nonneg (dependentFactor_nonneg n)]
      exact dependentFactor_le_one n
  have hu : ∀ᵐ v ∂(cmsDependentExample.map (cmsX2 (E := E2) (F := ℝ))), v ≠ 0 →
      ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t, |t - -⟪v, msVecTheta0⟫| < ρ →
        |(1 + cmsBandwidth n ^ 2 / 3) / 4 - (4⁻¹ : ℝ)| ≤ ε := by
    exact ae_of_all _ fun _ _ ε hε => ⟨1, one_pos,
      (Metric.tendsto_nhds.mp tendsto_dependentFactor ε hε).mono fun n hn _ _ => by
        simpa only [Real.dist_eq] using hn.le⟩
  have h := tendstoOuterProb_indexKernelHess_seq_of_derivative cmsDependentExample
    (fun n => measurable_cmsWeight measurable_uniformCMSKernel _) measurable_cmsX1 measurable_cmsX2
    cmsBandwidth_pos (fun n => cmsDependent_squaredWeightDensity n) (by norm_num) hψB
    integrable_norm_four_cmsDependentExample (fun n => hasSignedIndexDensity_cmsDependentExample n)
    measurable_cmsDependentSignedDensity measurable_const hκB (by norm_num : (0 : ℝ) < 2⁻¹)
    hderiv hbound hu integrable_biweightDeriv integrable_mul_biweightDeriv
    integrable_biweightDeriv_sq integral_biweightDeriv integral_mul_biweightDeriv
    msExampleBandwidth_pos tendsto_msExampleBandwidth
    (fun n => cmsDependent_absWeightDensity n) (by norm_num) hφB
    (fun n => (cmsDependent_weighted_fourth n).1) (fun n => (cmsDependent_weighted_fourth n).2)
    abs_biweightDeriv_sub_le continuous_biweightLip.measurable integrable_biweightLip_sq
    cmsExample_kernelHessian_joint_bandwidths.1 cmsExample_kernelHessian_joint_bandwidths.2
    hX hlawn (θhat := θhat) hrate
  simpa only [cmsKernelHess] using h

/-- Fully discharged varying-density curvature non-vacuity on canonical samples
for the actual CMS normalization of CJN (2020), Section 4.3, p. 2213. The model's
response depends on localization and its signed density is nonconstant in `n`;
the empirical Hessian at the true parameter converges to its positive limit. The
sufficient joint-bandwidth scope is that of the preceding theorem. -/
theorem tendstoOuterProb_cmsKernelHess_cmsDependentExample :
    TendstoOuterProb (Measure.infinitePi fun _ : ℕ => cmsDependentExample)
      (fun n ω => cmsKernelHess cmsExampleKernel (cmsBandwidth n) biweightDeriv
        (msExampleBandwidth n) msVecTheta0 (fun i : Fin n => ω i)) atTop
      (fun _ => -indexHess (cmsDependentExample.map (cmsX2 (E := E2) (F := ℝ)))
        (fun _ _ => (4⁻¹ : ℝ)) msVecTheta0) :=
  tendstoOuterProb_cmsKernelHess_cmsDependentExample_of_rate (fun i => measurable_pi_apply i)
    (fun n => Measure.map_infinitePi_fin_eq_pi cmsDependentExample n)
    (θhat := fun _ _ => msVecTheta0) (fun ε hε => ⟨0, Eventually.of_forall fun n => by simp⟩)

/-- The actual CMS population objective in the gated-response model is an
explicit varying quadratic on the parameter ball. Its unique maximizer remains
`msVecTheta0`, while its Hessian varies with bandwidth. This constructed model
verifies the population side of the CMS criterion in CJN (2020), Section 4.3,
p. 2213; it does not invoke the HK identification cited in supplement p. 23. -/
theorem integral_cmsCrit_cmsDependentExample (n : ℕ) {θ : E2}
    (hθ : θ ∈ closedBall msVecTheta0 2⁻¹) :
    (∫ z, cmsCrit cmsExampleKernel (cmsBandwidth n) θ z ∂cmsDependentExample) =
      ((1 + cmsBandwidth n ^ 2 / 3) / 4) * (8⁻¹ - 4⁻¹ * ‖θ - msVecTheta0‖ ^ 2) := by
  let b := cmsBandwidth n
  have hb : 0 < b := cmsBandwidth_pos n
  have hb1 : b ≤ 1 := cmsBandwidth_le_one n
  have hm : Measurable (cmsCrit cmsExampleKernel b θ : ZCMS → ℝ) :=
    measurable_indexCrit (measurable_cmsWeight measurable_uniformCMSKernel b)
      measurable_cmsX1 measurable_cmsX2 θ
  have hbound : ∀ z : ZCMS, |cmsCrit cmsExampleKernel b θ z| ≤ 2⁻¹ / b := fun z =>
    (abs_indexCrit_le _ _ _ θ z).trans (abs_cmsDependentWeight_le n z)
  have hzero : ∀ z : ZCMS, cmsCrit cmsExampleKernel b θ (cmsResponseZero z) = 0 := by
    intro z
    rw [cmsCrit, indexCrit_eq_mul_msCritVec, cmsWeight_responseZero, zero_mul]
  rw [integral_dep_of_zero_response hm hbound hzero]
  have hcrit : ∀ z : ZCMS, cmsCrit cmsExampleKernel b θ z =
      pmsCrit θ z.1 * (2⁻¹ * (Icc (-b) b).indicator 1 z.2 / b) := fun z => by
    have e : indexPt (cmsX1 (E := E2) (F := ℝ)) cmsX2 z =
        indexPt pmsX1 pmsX2 z.1 := rfl
    rw [cmsCrit, pmsCrit, indexCrit_eq_mul_msCritVec, indexCrit_eq_mul_msCritVec,
      e, cmsWeight, cmsKernel_eq hb]
    ring
  have he : (fun z : ZCMS => cmsResponseKeepProb z.2 * cmsCrit cmsExampleKernel b θ z) =
      fun z => pmsCrit θ z.1 *
        (cmsResponseKeepProb z.2 * (2⁻¹ * (Icc (-b) b).indicator 1 z.2 / b)) := by
    funext z
    rw [hcrit]
    ring
  rw [he, cmsExample, integral_prod_mul (f := fun z => pmsCrit θ z)
    (g := fun w => cmsResponseKeepProb w * (2⁻¹ * (Icc (-b) b).indicator 1 w / b)),
    integral_keep_kernel_cmsWLaw hb hb1 (2⁻¹ : ℝ), integral_pmsCrit_pmsExample hθ]
  dsimp [b]
  ring

/-- No choice of density versions can make the actual CMS signed densities
stable in this model: a common density would give equal population criteria at
bandwidth indices zero and three, contradicting the explicit integrals. This
strengthens the pointwise non-vacuity witness for the varying-density CMS
Hessian of CJN (2020), Section 4.3, p. 2213, and supplement pp. 17-18 and 22.
It is a statement about the constructed law, not a source counterexample. -/
theorem not_exists_signedDensity_cmsDependentExample :
    ¬∃ κ : E2 → ℝ → ℝ, ∀ n, HasSignedIndexDensity cmsDependentExample
      (cmsWeight cmsExampleKernel (cmsBandwidth n)) cmsX1 cmsX2 κ := by
  rintro ⟨κ, hκ⟩
  let g : E2 × ℝ → ℝ := fun p => if 0 ≤ p.2 + ⟪p.1, msVecTheta0⟫ then 1 else 0
  have hg : Measurable g := by
    apply Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      measurable_const measurable_const
  have hB : ∀ p, |g p| ≤ 1 := by
    intro p
    dsimp [g]
    split_ifs <;> norm_num
  have he := (hκ 0 g hg hB).trans (hκ 3 g hg hB).symm
  change (∫ z, cmsCrit cmsExampleKernel (cmsBandwidth 0) msVecTheta0 z
    ∂cmsDependentExample) =
      ∫ z, cmsCrit cmsExampleKernel (cmsBandwidth 3) msVecTheta0 z ∂cmsDependentExample at he
  have hθ : msVecTheta0 ∈ closedBall msVecTheta0 (2⁻¹ : ℝ) := by simp
  rw [integral_cmsCrit_cmsDependentExample 0 hθ, integral_cmsCrit_cmsDependentExample 3 hθ] at he
  norm_num [cmsBandwidth] at he

/-- The limiting population curvature is nondegenerate: the negative Hessian
has quadratic form `‖s‖²/8`. This identifies the normalization of the actual CMS
matrix in the constructed response-dependent model for CJN (2020), Section 4.3,
p. 2213, under the sufficient conditions stated above. -/
theorem indexHess_cmsDependentExample (s : E2) :
    indexHess (cmsDependentExample.map (cmsX2 (E := E2) (F := ℝ)))
      (fun _ _ => (4⁻¹ : ℝ)) msVecTheta0 s s = -(8⁻¹ * ‖s‖ ^ 2) := by
  have h := indexHess_pmsExample s
  rw [cmsDependentExample_x2_law, cmsExample_feature_law]
  have he : (fun (_ : E2) (_ : ℝ) => (4⁻¹ : ℝ)) =
      fun v t => 4⁻¹ * (fun (_ : E2) (_ : ℝ) => (1 : ℝ)) v t := by
    funext v t
    norm_num
  rw [he]
  unfold indexHess at h ⊢
  simp only [neg_mul_eq_mul_neg, ← smul_smul] at h ⊢
  rw [integral_smul, smul_apply, smul_apply, h, smul_eq_mul]
  ring

private theorem cmsDependent_curvature_identity :
    -indexHess (cmsDependentExample.map (cmsX2 (E := E2) (F := ℝ)))
      (fun _ _ => (4⁻¹ : ℝ)) msVecTheta0 = (8⁻¹ : ℝ) • innerSL ℝ := by
  let Q := cmsDependentExample.map (cmsX2 (E := E2) (F := ℝ))
  let B := indexHess Q (fun _ _ => (4⁻¹ : ℝ)) msVecTheta0
  have h2 : Integrable (fun z : ZCMS => ‖cmsX2 z‖ ^ 2) cmsDependentExample := by
    apply (integrable_norm_four_cmsDependentExample.add (integrable_const 1)).mono'
      (measurable_cmsX2.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖cmsX2 z‖ ^ 2 ≤ ‖cmsX2 z‖ ^ 4 + 1
    nlinarith [sq_nonneg (‖cmsX2 z‖ ^ 2 - 1)]
  have hQ2 : Integrable (fun v : E2 => ‖v‖ ^ 2) Q :=
    (integrable_map_measure (by fun_prop) measurable_cmsX2.aemeasurable).mpr h2
  have heval : ∀ s t : E2, B s t = -∫ v, (4⁻¹ : ℝ) * (⟪v, s⟫ * ⟪v, t⟫) ∂Q := fun s t =>
    indexHess_apply_of_bound (η := 1) (B' := 4⁻¹) one_pos measurable_const hQ2
      (ae_of_all _ fun _ _ _ => by norm_num) s t
  have hsym : ∀ s t : E2, B s t = B t s := by
    intro s t
    rw [heval, heval]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun v => by ring
  have hdiag : ∀ s : E2, B s s = -(8⁻¹ * ‖s‖ ^ 2) := indexHess_cmsDependentExample
  have hpol : ∀ s t : E2, B s t = -(8⁻¹ * ⟪s, t⟫) := by
    intro s t
    have h := hdiag (s + t)
    simp only [map_add, add_apply] at h
    rw [hdiag s, hdiag t, hsym t s, norm_add_sq_real] at h
    nlinarith
  apply ContinuousLinearMap.ext
  intro s
  apply ContinuousLinearMap.ext
  intro t
  change -B s t = (8⁻¹ : ℝ) * ⟪s, t⟫
  rw [hpol]
  ring

private theorem continuous_quadDrift_left (v : E2) :
    Continuous (fun q : E2 × Bilin => quadDrift q.1 q.2 v) := by
  simp only [quadDrift]
  fun_prop

private theorem continuous_quadDrift_right (u : E2) (H : Bilin) :
    Continuous (quadDrift u H) := by
  unfold quadDrift
  fun_prop

private theorem measurable_empirical_cmsHess {Ω : Type*} [MeasurableSpace Ω]
    {θ : Ω → E2} (hθ : Measurable θ) {n : ℕ} {X : Fin n → Ω → ZCMS}
    (hX : ∀ i, Measurable (X i)) :
    Measurable (fun ω => cmsKernelHess cmsExampleKernel (cmsBandwidth n) biweightDeriv
      (msExampleBandwidth n) (θ ω) (fun i => X i ω)) := by
  have hκm : Measurable cmsExampleKernel :=
    measurable_const.mul (measurable_one.indicator measurableSet_Icc)
  have hw : ∀ i, Measurable fun ω => cmsWeight cmsExampleKernel (cmsBandwidth n) (X i ω) :=
    fun i => (measurable_cmsWeight hκm _).comp (hX i)
  have hx2 : ∀ i, Measurable fun ω => cmsX2 (X i ω) :=
    fun i => measurable_cmsX2.comp (hX i)
  have hind : ∀ i, Measurable fun ω =>
      (cmsX1 (X i ω) + ⟪cmsX2 (X i ω), θ ω⟫) / msExampleBandwidth n := fun i =>
    ((measurable_cmsX1.comp (hX i)).add
      ((continuous_inner : Continuous fun p : E2 × E2 => ⟪p.1, p.2⟫).measurable.comp
        ((hx2 i).prodMk hθ))).div_const _
  have hs : ∀ i, Measurable fun ω => indexKernelWeight
      (cmsWeight cmsExampleKernel (cmsBandwidth n)) cmsX1 cmsX2 biweightDeriv
      (msExampleBandwidth n) (θ ω) (X i ω) := by
    intro i
    exact (hw i).mul ((continuous_biweightDeriv.measurable.comp (hind i)).div_const _)
  have hrank : ∀ i, Measurable fun ω => innerRankOne (cmsX2 (X i ω)) :=
    fun i => continuous_innerRankOne.measurable.comp (hx2 i)
  change Measurable (fun ω => -((n : ℝ)⁻¹ • ∑ i : Fin n,
    indexKernelWeight (cmsWeight cmsExampleKernel (cmsBandwidth n)) cmsX1 cmsX2
      biweightDeriv (msExampleBandwidth n) (θ ω) (X i ω) • innerRankOne (cmsX2 (X i ω))))
  exact ((measurable_const : Measurable fun _ : Ω => (n : ℝ)⁻¹).smul
    (Finset.measurable_sum _ fun i _ => (hs i).smul (hrank i))).neg


private theorem exists_measurable_cms_reshaped_near_max (n : ℕ)
    {m : E2 → ZCMS → ℝ} (hm : ∀ θ, Measurable (m θ))
    {W : ℝ} (hW0 : 0 ≤ W) (hmb : ∀ θ z, |m θ z| ≤ W)
    {Θ : Set E2} {d : ℕ → E2} (hdΘ : ∀ k, d k ∈ Θ)
    (hdapprox : ∀ θ ∈ Θ, ∃ u : ℕ → ℕ,
      Tendsto (fun j => d (u j)) atTop (𝓝 θ) ∧
        ∀ z, ∀ᶠ j in atTop, m (d (u j)) z = m θ z)
    {θh : (ℕ → ZCMS) → E2} (hθm : Measurable θh) (hθΘ : ∀ ω, θh ω ∈ Θ)
    {H : (ℕ → ZCMS) → Bilin} (hHm : Measurable H)
    (hdist : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ‖θ - θ'‖ ≤ 1) :
    ∃ g : (ℕ → ZCMS) × (Fin n → Fin n) → E2, Measurable g ∧ (∀ p, g p ∈ Θ) ∧
      ∀ p, ∀ θ ∈ Θ,
        reshape (sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => m θ z) (fun i : Fin n => p.1 i)) (θh p.1) (H p.1) θ ≤
        reshape (sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => m θ z) (fun i : Fin n => p.1 i)) (θh p.1) (H p.1)
          (g p) + ermBootTol n := by
  have hboot : ∀ j : Fin n,
      Measurable fun p : (ℕ → ZCMS) × (Fin n → Fin n) => p.1 (p.2 j) :=
    fun j => measurable_from_prod_countable_left fun w =>
      measurable_pi_apply ((w j : Fin n) : ℕ)
  refine exists_measurable_near_maxOn_of_approx (c := fun k _ => d k)
    (f := fun (p : (ℕ → ZCMS) × (Fin n → Fin n)) θ =>
      reshape (sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)))
        (sampleMean (fun z θ => m θ z) (fun i : Fin n => p.1 i)) (θh p.1) (H p.1) θ)
    (fun k => measurable_const) (fun k _ => hdΘ k) (fun k => ?_) (fun p θ hθ τ hτ => ?_)
    (fun p => ⟨2 * W + ‖H p.1‖ / 2, ?_⟩) (ermBootTol_pos n)
  · simp only [reshape, sampleMean]
    refine ((measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      (hm (d k)).comp (hboot j))).sub
      (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (hm (d k)).comp ((measurable_pi_apply _).comp measurable_fst)))).add ?_
    exact (continuous_quadDrift_left (d k)).measurable.comp
      ((hθm.comp measurable_fst).prodMk (hHm.comp measurable_fst))
  · obtain ⟨u, hut, hu⟩ := hdapprox θ hθ
    have hev : ∀ᶠ j in atTop, (∀ i : Fin n, m (d (u j)) (p.1 (p.2 i)) =
        m θ (p.1 (p.2 i))) ∧ ∀ i : Fin n, m (d (u j)) (p.1 i) = m θ (p.1 i) :=
      (eventually_all.2 fun i => hu _).and (eventually_all.2 fun i => hu _)
    have hql := ((continuous_quadDrift_right (θh p.1) (H p.1)).tendsto θ).comp hut
    have hlt := hql.eventually (lt_mem_nhds (show quadDrift (θh p.1) (H p.1) θ - τ <
      quadDrift (θh p.1) (H p.1) θ by linarith))
    obtain ⟨j, hj1, hj2⟩ := (hev.and hlt).exists
    refine ⟨u j, ?_⟩
    simp only [reshape, sampleMean, hj1.1, hj1.2]
    simp only [Function.comp_apply] at hj2
    linarith
  · rintro _ ⟨k, rfl⟩
    simp only [reshape, sampleMean]
    have h1 := (le_abs_self _).trans (abs_inv_mul_sum_le_of_abs_le (hW0) (hmb (d k))
      fun j : Fin n => p.1 (p.2 j))
    have h2 := neg_abs_le ((n : ℝ)⁻¹ * ∑ i : Fin n, m (d k) (p.1 i))
    have h3 := abs_inv_mul_sum_le_of_abs_le (hW0) (hmb (d k)) fun i : Fin n => p.1 i
    have h4 := (le_abs_self _).trans (abs_quadDrift_le (θh p.1) (d k)
      (H p.1) (hdist _ (hdΘ k) _ (hθΘ p.1)))
    linarith


private theorem integral_snd_cmsDependentExample {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ z : ZCMS, g z.2 ∂cmsDependentExample = ∫ w, g w ∂cmsWLaw := by
  have hmap := map_cmsDependentExample (f := fun z : ZCMS => z.2) measurable_snd (fun _ => rfl)
  rw [cmsExample, Measure.map_snd_prod, measure_univ, one_smul] at hmap
  have hi := integral_map (μ := cmsDependentExample) measurable_snd.aemeasurable
    hg.aestronglyMeasurable
  rw [hmap] at hi
  exact hi.symm

private theorem cmsDependent_total_sq_bound (n : ℕ) :
    cmsBandwidth n * (∫ z : ZCMS, cmsWeight cmsExampleKernel (cmsBandwidth n) z ^ 2
      ∂cmsDependentExample) ≤ 1 := by
  let b := cmsBandwidth n
  let W := 2⁻¹ / b
  have hb : 0 < b := cmsBandwidth_pos n
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hwm : Measurable (cmsWeight cmsExampleKernel b : ZCMS → ℝ) :=
    measurable_cmsWeight measurable_uniformCMSKernel b
  have hs : ∀ z : ZCMS, cmsWeight cmsExampleKernel b z ^ 2 ≤ W ^ 2 := by
    intro z
    have h := pow_le_pow_left₀ (abs_nonneg (cmsWeight cmsExampleKernel b z))
      (abs_cmsDependentWeight_le n z) 2
    simpa only [sq_abs] using h
  have hwi : Integrable (fun z : ZCMS => cmsWeight cmsExampleKernel b z ^ 2)
      cmsDependentExample :=
    Integrable.of_bound (hwm.pow_const 2).aestronglyMeasurable (W ^ 2)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hs z)
  let f : ℝ → ℝ := fun w => 4⁻¹ * (Icc (-b) b).indicator 1 w / b
  have hfm : Measurable f :=
    (measurable_const.mul (measurable_one.indicator measurableSet_Icc)).div_const _
  have hfB : ∀ w, |f w| ≤ 4⁻¹ / b := by
    intro w
    by_cases hw : w ∈ Icc (-b) b
    · simp only [f, indicator_of_mem hw, Pi.one_apply, mul_one]
      rw [abs_of_pos (by positivity)]
    · simp only [f, indicator_of_notMem hw, mul_zero, zero_div, abs_zero]
      positivity
  have hfi : Integrable (fun z : ZCMS => f z.2) cmsDependentExample :=
    Integrable.of_bound (hfm.comp measurable_snd).aestronglyMeasurable (4⁻¹ / b)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hfB z.2)
  have hK : ∀ w, b * cmsKernel cmsExampleKernel b w ^ 2 = f w := by
    intro w
    rw [cmsKernel_eq hb]
    by_cases hw : w ∈ Icc (-b) b
    · simp only [f, indicator_of_mem hw, Pi.one_apply, mul_one]
      field_simp [hb.ne']
      norm_num
    · simp [f, indicator_of_notMem hw]
  have hle : ∀ z : ZCMS, b * cmsWeight cmsExampleKernel b z ^ 2 ≤ f z.2 := by
    intro z
    rw [← hK, cmsWeight, mul_pow]
    have hy : pmsY z.1 ^ 2 ≤ 1 := by rw [pmsY_sq_eq_abs]; exact abs_pmsY_le_one _
    calc b * (pmsY z.1 ^ 2 * cmsKernel cmsExampleKernel b z.2 ^ 2) ≤
        b * (1 * cmsKernel cmsExampleKernel b z.2 ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (sq_nonneg _)) hb.le
      _ = _ := by ring
  rw [← integral_const_mul]
  calc (∫ z : ZCMS, b * cmsWeight cmsExampleKernel b z ^ 2 ∂cmsDependentExample) ≤
        ∫ z : ZCMS, f z.2 ∂cmsDependentExample := integral_mono (hwi.const_mul b) hfi hle
    _ = ∫ w, f w ∂cmsWLaw := integral_snd_cmsDependentExample hfm
    _ = 4⁻¹ := integral_indicator_div_cmsWLaw hb (cmsBandwidth_le_one n) 4⁻¹
    _ ≤ 1 := by norm_num

private theorem cmsDependent_index_density :
    HasMsCondDensity (cmsDependentExample.map (indexPt cmsX1 cmsX2)) msVecDensity := by
  rw [cmsDependentExample_index_law]
  have he : indexPt (cmsX1 (E := E2) (F := ℝ)) cmsX2 =
      indexPt pmsX1 pmsX2 ∘ Prod.fst := rfl
  rw [he, ← Measure.map_map (measurable_indexPt measurable_pmsX1 measurable_pmsX2) measurable_fst,
    cmsExample, Measure.map_fst_prod, measure_univ, one_smul]
  exact hasMsCondDensity_pmsExample

private theorem integrable_norm_cmsDependentExample :
    Integrable (fun z : ZCMS => ‖cmsX2 z‖) cmsDependentExample := by
  have h : Integrable (fun v : E2 => ‖v‖) (pmsExample.map pmsX2) :=
    (integrable_map_measure (by fun_prop) measurable_pmsX2.aemeasurable).mpr
      integrable_norm_pmsX2_pmsExample
  rw [← cmsExample_feature_law, ← cmsDependentExample_x2_law] at h
  exact (integrable_map_measure (by fun_prop) measurable_cmsX2.aemeasurable).mp h

private theorem cmsDependent_weightDensity_contAt :
    ∀ᵐ z ∂cmsDependentExample, ContinuousAt (pmsExampleWeightDensity (cmsX2 z))
      (-⟪cmsX2 z, msVecTheta0⟫) := by
  obtain ⟨_, _, _, _, hψ⟩ := pmsExample_conditions
  let f : ℝ → ℝ := pmsExampleWeightDensity 0
  have hm : MeasurableSet {v : E2 | ContinuousAt f (-⟪v, msVecTheta0⟫)} :=
    (measurableSet_of_continuousAt f).preimage (by fun_prop)
  change ∀ᵐ z ∂pmsExample, ContinuousAt f (-⟪pmsX2 z, msVecTheta0⟫) at hψ
  have hQ := (ae_map_iff measurable_pmsX2.aemeasurable hm).2 hψ
  rw [← cmsExample_feature_law, ← cmsDependentExample_x2_law] at hQ
  exact ae_of_ae_map measurable_cmsX2.aemeasurable hQ

private theorem joint_mul_coeff_cont {a : ℕ → ℝ} {a0 : ℝ} {f : ℝ → ℝ} {t0 : ℝ}
    (ha : Tendsto a atTop (𝓝 a0)) (haB : ∀ n, |a n| ≤ 1) (hf : ContinuousAt f t0) :
    ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ t, |t - t0| < ρ →
      |a n * f t - a0 * f t0| ≤ ε := by
  intro ε hε
  let δ := ε / (|f t0| + 2)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨ρ, hρ, hfg⟩ := Metric.continuousAt_iff.1 hf δ hδ
  refine ⟨ρ, hρ, (Metric.tendsto_nhds.mp ha δ hδ).mono fun n hn t ht => ?_⟩
  have hft : |f t - f t0| ≤ δ := by
    have h := hfg (by simpa only [Real.dist_eq] using ht)
    simpa only [Real.dist_eq] using h.le
  have han : |a n - a0| ≤ δ := by simpa only [Real.dist_eq] using hn.le
  have he : a n * f t - a0 * f t0 = a n * (f t - f t0) + (a n - a0) * f t0 := by ring
  have h1 : |a n * (f t - f t0)| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_mul (haB n) hft (abs_nonneg _) zero_le_one).trans_eq (one_mul δ)
  have h2 : |(a n - a0) * f t0| ≤ δ * |f t0| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right han (abs_nonneg _)
  have heq : δ * (|f t0| + 2) = ε := by dsimp [δ]; field_simp
  rw [he]
  have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
  nlinarith

private theorem cmsDependent_indexCov :
    indexCov cmsDependentExample cmsX2 (fun v t => 8⁻¹ * pmsExampleWeightDensity v t)
      msVecTheta0 = fun s t =>
        ∑ j : Fin 2, twoSidedBrownianCov 32⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫ := by
  funext s t
  have hm : Measurable fun v : E2 => pmsExampleWeightDensity v (-⟪v, msVecTheta0⟫) *
      twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫ := by
    apply (measurable_pmsExampleWeightDensity.comp
      (measurable_id.prodMk (by fun_prop))).mul
    unfold twoSidedBrownianCov
    fun_prop
  have he : indexCov cmsDependentExample cmsX2
      (fun v t => 8⁻¹ * pmsExampleWeightDensity v t) msVecTheta0 s t =
      8⁻¹ * ∫ z, pmsExampleWeightDensity (pmsX2 z) (-⟪pmsX2 z, msVecTheta0⟫) *
        twoSidedBrownianCov 1 ⟪pmsX2 z, s⟫ ⟪pmsX2 z, t⟫ ∂pmsExample := by
    rw [indexCov]
    simp only [mul_assoc]
    rw [integral_const_mul, integral_feature_cmsDependentExample hm]
  rw [he]
  have h := indexCov_pmsExample s t
  rw [indexCov] at h
  rw [h]
  simp only [twoSidedBrownianCov, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem hasFDerivAt_dependent_quadratic (c : ℝ) (θ : E2) :
    HasFDerivAt (fun θ : E2 => c * (8⁻¹ - 4⁻¹ * ‖θ - msVecTheta0‖ ^ 2))
      (-(c / 2) • innerSL ℝ (θ - msVecTheta0)) θ := by
  have h1 := (hasStrictFDerivAt_norm_sq (θ - msVecTheta0)).hasFDerivAt.comp θ
    ((hasFDerivAt_id θ).sub_const msVecTheta0)
  have h2 := ((h1.const_mul (4⁻¹ : ℝ)).const_sub (8⁻¹ : ℝ)).const_mul c
  refine h2.congr_fderiv ?_
  ext u
  simp
  ring

/-- Fully feasible conditional bootstrap inference for the response-dependent
CMS model, with no hypotheses. Both measurable near maximizers use the empirical
criteria, and both bootstrap criterion displays use the actual derivative-kernel
Hessian at the selected sample estimator. Its localized cube-root rate and matrix
convergence to `I/8` are proved, with `bₙ=(n+1)^{-1/2}`, `hₙ=n^{-1/16}`. The explicit
Gaussian argmax has coordinate covariance parameter `1/32` and drift `-‖s‖²/16`.

This constructed model verifies Theorem 1, display (10), of Cattaneo, Jansson and
Nagasawa (2020), p. 2210, for the CMS criterion/Hessian of Section 4.3, p. 2213.
Its signed and squared-weight densities genuinely vary with localization bandwidth.
The domination and joint-bandwidth restrictions are sufficient conditions from
the triangular bias/stochastic proof, not all primitive Condition CMS cases of
supplement pp. 22-23. General HK identification and weaker entropy bandwidths
remain outside the theorem; no literature proposition is assumed. -/
theorem condWeakConvOuterProb_cmsDependentExample_bootstrap_argmax_kernelHess :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → E2 → ℝ) (sl : Ω' → E2)
      (θhat : ℕ → (ℕ → (Bool × Bool × ℝ × E2) × ℝ) → E2)
      (θt : ∀ n, (ℕ → (Bool × Bool × ℝ × E2) × ℝ) → (Fin n → Fin n) → E2),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s)
        (fun s t => ∑ j : Fin 2, twoSidedBrownianCov 32⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫)
        P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - 16⁻¹ * ‖s‖ ^ 2 < G0 ω (sl ω) - 16⁻¹ * ‖sl ω‖ ^ 2) ∧
      (∀ n, Measurable (θhat n)) ∧ (∀ n, Measurable (Function.uncurry (θt n))) ∧
      (∀ n ω, θhat n ω ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ n ω v, θt n ω v ∈ closedBall msVecTheta0 2⁻¹) ∧
      TendstoOuterProb (Measure.infinitePi fun _ : ℕ => cmsDependentExample) θhat atTop
        (fun _ => msVecTheta0) ∧
      MEstimators.BoundedOuterProb
        (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => cmsDependentExample)
        (fun n ω => ((n : ℝ) * cmsBandwidth n) ^ (1 / 3 : ℝ) * ‖θhat n ω - msVecTheta0‖) ∧
      (∀ n, Measurable (fun ω =>
        cmsKernelHess cmsExampleKernel (cmsBandwidth n) biweightDeriv
          (msExampleBandwidth n) (θhat n ω) (fun i : Fin n => ω i))) ∧
      TendstoOuterProb (Measure.infinitePi fun _ : ℕ => cmsDependentExample)
        (fun n ω => cmsKernelHess cmsExampleKernel (cmsBandwidth n) biweightDeriv
          (msExampleBandwidth n) (θhat n ω) (fun i : Fin n => ω i)) atTop
        (fun _ => (8⁻¹ : ℝ) • innerSL ℝ) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => cmsDependentExample)
        {ω | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          (n : ℝ)⁻¹ * ∑ i : Fin n, cmsCrit cmsExampleKernel (cmsBandwidth n) (θhat n ω) (ω i) +
            ε / (((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          (n : ℝ)⁻¹ * ∑ i : Fin n, cmsCrit cmsExampleKernel (cmsBandwidth n) θ (ω i)})
        atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
        ((Measure.infinitePi fun _ : ℕ => cmsDependentExample).prod (efronMeasure n))
        {p | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          reshape (sampleMean (fun z θ => cmsCrit cmsExampleKernel (cmsBandwidth n) θ z)
              (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => cmsCrit cmsExampleKernel (cmsBandwidth n) θ z)
              (fun i : Fin n => p.1 i)) (θhat n p.1)
            (cmsKernelHess cmsExampleKernel (cmsBandwidth n) biweightDeriv
              (msExampleBandwidth n) (θhat n p.1) (fun i : Fin n => p.1 i)) (θt n p.1 p.2) +
            ε / (((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          reshape (sampleMean (fun z θ => cmsCrit cmsExampleKernel (cmsBandwidth n) θ z)
              (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => cmsCrit cmsExampleKernel (cmsBandwidth n) θ z)
              (fun i : Fin n => p.1 i)) (θhat n p.1)
            (cmsKernelHess cmsExampleKernel (cmsBandwidth n) biweightDeriv
              (msExampleBandwidth n) (θhat n p.1) (fun i : Fin n => p.1 i)) θ}) atTop (𝓝 0)) ∧
      CondWeakConvOuterProb (Measure.infinitePi fun _ : ℕ => cmsDependentExample)
        (fun n ω => (efronMeasure n).map fun v =>
          ((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ) •
            (θt n ω v - θhat n ω)) atTop (P'.map sl) := by
  obtain ⟨Ω', _, P', G0, sl, hP', hG0m, hG0c, hG0, hslm, hsl⟩ :=
    exists_basisLimit 32⁻¹ 16⁻¹ (by norm_num) (by norm_num)
  set θ0 := msVecTheta0
  set Θ : Set E2 := closedBall θ0 2⁻¹
  set b := cmsBandwidth
  set κ := cmsExampleKernel
  set Z := (Bool × Bool × ℝ × E2) × ℝ
  set μ : Measure (ℕ → Z) := Measure.infinitePi fun _ : ℕ => cmsDependentExample with hμdef
  set r : ℕ → ℝ := fun n => ((n : ℝ) * b n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ) with hrdef
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
  have hΘc : Convex ℝ Θ := convex_closedBall θ0 2⁻¹
  have hball : ball θ0 2⁻¹ ⊆ Θ := ball_subset_closedBall
  have hb := cmsBandwidth_pos
  have hb1 := cmsBandwidth_le_one
  have hκm : Measurable κ := measurable_uniformCMSKernel
  have hκ : ∀ u, |κ u| ≤ 2⁻¹ := abs_uniformCMSKernel_le
  let c : ℕ → ℝ := fun n => (1 + b n ^ 2 / 3) / 4
  have hM : ∀ n, ∀ θ ∈ Θ, ∫ z, cmsCrit κ (b n) θ z ∂cmsDependentExample =
      c n * (8⁻¹ - 4⁻¹ * ‖θ - θ0‖ ^ 2) := fun n θ hθ =>
    integral_cmsCrit_cmsDependentExample n hθ
  set M0 : E2 → ℝ := fun θ => 4⁻¹ * (8⁻¹ - 4⁻¹ * ‖θ - θ0‖ ^ 2) with hM0
  set DM : ℕ → E2 → E2 →L[ℝ] ℝ := fun n θ => -(c n / 2) • innerSL ℝ (θ - θ0) with hDMdef
  set D2 : ℕ → Bilin := fun n => -(c n / 2) • innerSL ℝ with hD2def
  set D20 : Bilin := -(8⁻¹ : ℝ) • innerSL ℝ with hD20def
  have hDM : ∀ n, ∀ θ ∈ ball θ0 2⁻¹,
      HasFDerivAt (fun θ => ∫ z, cmsCrit κ (b n) θ z ∂cmsDependentExample) (DM n θ) θ := by
    intro n θ hθ
    refine (hasFDerivAt_dependent_quadratic (c n) θ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hθ] with θ' hθ'
    exact hM n θ' (ball_subset_closedBall hθ')
  have hD2M : ∀ n, ∀ θ ∈ ball θ0 2⁻¹, HasFDerivAt (DM n) (D2 n) θ := by
    intro n θ _
    have heq : DM n = fun θ => -(c n / 2) •
        ((innerSL ℝ : Bilin) θ - innerSL ℝ θ0) := by
      funext θ
      simp only [hDMdef, map_sub]
    rw [heq]
    exact ((innerSL ℝ : Bilin).hasFDerivAt.sub_const _).const_smul (-(c n / 2) : ℝ)
  have hD2t : Tendsto D2 atTop (𝓝 D20) := by
    change Tendsto (fun n => -(c n / 2) • (innerSL ℝ : Bilin)) atTop
      (𝓝 (-(8⁻¹ : ℝ) • (innerSL ℝ : Bilin)))
    have ht := (tendsto_dependentFactor.div_const 2).neg.smul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (innerSL ℝ : Bilin)) atTop (𝓝 (innerSL ℝ)))
    simpa only [c, b, show -((4⁻¹ : ℝ) / 2) = -(8⁻¹ : ℝ) by norm_num] using ht
  have hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 2⁻¹,
      ‖D2 n - D20‖ ≤ ε := fun ε hε =>
    (Metric.tendsto_nhds.mp hD2t ε hε).mono fun n hn _ _ => by
      simpa only [dist_eq_norm] using hn.le
  have hi : ∀ v : E2, D20 v v = -(8⁻¹ * ‖v‖ ^ 2) := fun v => by
    show -(8⁻¹ : ℝ) * ⟪v, v⟫ = _
    rw [real_inner_self_eq_norm_sq]
    ring
  have hpd : ∀ h : E2, h ≠ 0 → D20 h h < 0 := by
    intro h hh
    rw [hi]
    have := pow_pos (norm_pos_iff.2 hh) 2
    linarith
  have hM0c : Continuous M0 := by rw [hM0]; fun_prop
  have huniq : ∀ θ ∈ Θ, θ ≠ θ0 → M0 θ < M0 θ0 := by
    intro θ _ hne
    simp only [hM0, sub_self, norm_zero]
    have : 0 < ‖θ - θ0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  have hFbound : ∀ θ ∈ Θ, |8⁻¹ - 4⁻¹ * ‖θ - θ0‖ ^ 2| ≤ 1 := by
    intro θ hθ
    have hn : ‖θ - θ0‖ ≤ (2⁻¹ : ℝ) := by
      simpa only [Θ, mem_closedBall, dist_eq_norm] using hθ
    have hs := mul_self_le_mul_self (norm_nonneg (θ - θ0)) hn
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖θ - θ0‖]
  have hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      |∫ z, cmsCrit κ (b n) θ z ∂cmsDependentExample - M0 θ| ≤ ε := by
    intro ε hε
    refine (Metric.tendsto_nhds.mp tendsto_dependentFactor ε hε).mono fun n hn θ hθ => ?_
    rw [hM n θ hθ]
    change |c n * (8⁻¹ - 4⁻¹ * ‖θ - θ0‖ ^ 2) -
      4⁻¹ * (8⁻¹ - 4⁻¹ * ‖θ - θ0‖ ^ 2)| ≤ ε
    rw [← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hFbound θ hθ)).trans
      (by simpa only [Real.dist_eq] using hn.le)
  have hd := cmsDependent_index_density
  have hx2i := integrable_norm_cmsDependentExample
  set ψn : ℕ → E2 → ℝ → ℝ := fun n v t =>
    ((1 + b n ^ 2 / 3) / 8) * pmsExampleWeightDensity v t with hψndef
  set φn : ℕ → E2 → ℝ → ℝ := fun n v t =>
    ((1 + b n ^ 2 / 3) / 4) * pmsExampleWeightDensity v t with hφndef
  have hψ : ∀ n, HasIndexWeightDensity cmsDependentExample
      (fun z => Real.sqrt (b n ^ Module.finrank ℝ ℝ) * cmsWeight κ (b n) z) cmsX1 cmsX2
      (ψn n) := fun n => by
    simpa only [Module.finrank_self, pow_one] using cmsDependent_squaredWeightDensity n
  have hφ : ∀ n, HasIndexWeightDensity cmsDependentExample
      (fun z => Real.sqrt |cmsWeight κ (b n) z|) cmsX1 cmsX2 (φn n) :=
    fun n => cmsDependent_absWeightDensity n
  have hψ0 : ∀ n v t, 0 ≤ ψn n v t := fun n v t =>
    mul_nonneg (by positivity) (mul_nonneg (by norm_num) (msVecDensity_nonneg v t))
  have hφ0 : ∀ n v t, 0 ≤ φn n v t := fun n v t =>
    mul_nonneg (dependentFactor_nonneg n)
      (mul_nonneg (by norm_num) (msVecDensity_nonneg v t))
  have hψB : ∀ n v t, ψn n v t ≤ 1 := by
    intro n v t
    have hcn := dependentFactor_le_one n
    have hbase0 : 0 ≤ pmsExampleWeightDensity v t :=
      mul_nonneg (by norm_num) (msVecDensity_nonneg v t)
    have hbase1 : pmsExampleWeightDensity v t ≤ 1 := by
      have h := msVecDensity_le_one v t
      dsimp [pmsExampleWeightDensity]
      linarith
    have hcf : (1 + cmsBandwidth n ^ 2 / 3) / 8 ≤ 1 := by linarith
    exact (mul_le_mul_of_nonneg_right hcf hbase0).trans (by simpa using hbase1)
  have hφB : ∀ n v t, φn n v t ≤ 1 := by
    intro n v t
    have hbase0 : 0 ≤ pmsExampleWeightDensity v t :=
      mul_nonneg (by norm_num) (msVecDensity_nonneg v t)
    have hbase1 : pmsExampleWeightDensity v t ≤ 1 := by
      have h := msVecDensity_le_one v t
      dsimp [pmsExampleWeightDensity]
      linarith
    exact (mul_le_mul_of_nonneg_right (dependentFactor_le_one n) hbase0).trans
      (by simpa using hbase1)
  have hψm : ∀ n, Measurable (Function.uncurry (ψn n)) := fun n =>
    measurable_const.mul measurable_pmsExampleWeightDensity
  have hmom0 : ∀ᶠ n in atTop,
      b n ^ Module.finrank ℝ ℝ * ∫ z, cmsWeight κ (b n) z ^ 2 ∂cmsDependentExample ≤ 1 :=
    Eventually.of_forall fun n => by
      simpa only [Module.finrank_self, pow_one] using cmsDependent_total_sq_bound n
  set ψ : E2 → ℝ → ℝ := fun v t => 8⁻¹ * pmsExampleWeightDensity v t with hψdef
  have ha : Tendsto (fun n : ℕ => (1 + cmsBandwidth n ^ 2 / 3) / 8)
      atTop (𝓝 (8⁻¹ : ℝ)) := by
    have he : ∀ n : ℕ, (1 + cmsBandwidth n ^ 2 / 3) / 8 =
        ((1 + cmsBandwidth n ^ 2 / 3) / 4) / 2 := fun _ => by ring
    simpa only [show (4⁻¹ : ℝ) / 2 = (8⁻¹ : ℝ) by norm_num] using
      (tendsto_dependentFactor.div_const 2).congr (fun n => (he n).symm)
  have haB : ∀ n : ℕ, |(1 + cmsBandwidth n ^ 2 / 3) / 8| ≤ 1 := by
    intro n
    rw [abs_of_nonneg (by positivity)]
    have h := dependentFactor_le_one n
    linarith
  have hψc' : ∀ᵐ z ∂cmsDependentExample, ∀ ε : ℝ, 0 < ε → ∃ ρ > 0,
      ∀ᶠ n in atTop, ∀ x, |x - -⟪cmsX2 z, θ0⟫| < ρ →
        |ψn n (cmsX2 z) x - ψ (cmsX2 z) (-⟪cmsX2 z, θ0⟫)| ≤ ε := by
    filter_upwards [cmsDependent_weightDensity_contAt] with z hz
    exact joint_mul_coeff_cont ha haB hz
  have hcov : indexCov cmsDependentExample cmsX2 ψ θ0 = fun s t =>
      ∑ j : Fin 2, twoSidedBrownianCov 32⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫ :=
    cmsDependent_indexCov
  have hsl' : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D20 s s / 2 < G0 ω (sl ω) + D20 (sl ω) (sl ω) / 2 := by
    filter_upwards [hsl] with ω h s hs
    rw [hi, hi]
    have := h s hs
    linarith
  have hDM0 : ∀ n, DM n θ0 = 0 := fun n => by simp [hDMdef]
  have hD1 : Tendsto (fun n : ℕ => ((n : ℝ) * b n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ) *
      ‖DM n θ0‖) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => by simp only [hDM0, norm_zero, mul_zero]
  have hG0' : IsCenteredGaussianProcess (fun s ω => G0 ω s)
      (indexCov cmsDependentExample cmsX2 ψ θ0)
      P' := by
    rw [hcov]; exact hG0
  -- the data, the weights and the tilted criteria
  have hnull : ∀ θ : E2, cmsDependentExample {z | cmsX1 z + ⟪cmsX2 z, θ⟫ = 0} = 0 :=
    measure_index_eq_zero measurable_cmsX1 measurable_cmsX2 hd msVecDensity_le_one
  have hX : ∀ i, Measurable fun ω : ℕ → Z => ω i := fun i => measurable_pi_apply i
  have hlawn : ∀ n, μ.map (fun (ω : ℕ → Z) (i : Fin n) => ω i) =
      Measure.pi fun _ => cmsDependentExample :=
    fun n => Measure.map_infinitePi_fin_eq_pi cmsDependentExample n
  set W : ℕ → ℝ := fun n => 2⁻¹ / b n with hWdef
  have hW : ∀ n (z : Z), |cmsWeight κ (b n) z| ≤ W n := fun n z => by
    have := mul_abs_cmsWeight_le hκ (hb n) z
    rw [Module.finrank_self, pow_one] at this
    show _ ≤ 2⁻¹ / b n
    rw [le_div_iff₀ (hb n), mul_comm]
    exact this
  have hW0 : ∀ n, 0 ≤ W n := fun n => by
    show (0 : ℝ) ≤ 2⁻¹ / b n
    exact div_nonneg (by norm_num) (hb n).le
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_mul_cmsBandwidth
  have hrW : ∀ᶠ n in atTop, r n ^ 3 * W n ≤ 2⁻¹ * n := Eventually.of_forall fun n => by
    have hbn : 0 < b n := hb n
    have hr3 : r n ^ 3 = n * b n := by
      simp only [hrdef, Module.finrank_self, pow_one]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hr3]
    show (n : ℝ) * b n * (2⁻¹ / b n) ≤ 2⁻¹ * n
    exact le_of_eq (by field_simp)
  set m : ℕ → E2 → Z → ℝ := fun n => indexTiltCrit (cmsWeight κ (b n)) cmsX1 cmsX2 θ0
    with hmdef
  have hm : ∀ n θ, Measurable (m n θ) := fun n =>
    measurable_indexTiltCrit (measurable_cmsWeight hκm (b n)) measurable_cmsX1
      measurable_cmsX2 θ0
  have hmb : ∀ n θ z, |m n θ z| ≤ W n := fun n θ z =>
    (abs_indexTiltCrit_le _ _ _ θ0 θ z).trans (hW n z)
  have hcand := fun n => exists_indexTilt_candidates (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 hΘc hη
    hball
  choose d hdΘ hdapprox using hcand
  -- the tilted sample criterion and a measurable near maximizer
  have hsel1 : ∀ n : ℕ, ∃ g : (ℕ → Z) → E2, Measurable g ∧ (∀ ω, g ω ∈ Θ) ∧
      ∀ ω, ∀ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i : Fin n, m n θ (ω i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, m n (g ω) (ω i) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ => d n k)
      (f := fun (ω : ℕ → Z) θ => (n : ℝ)⁻¹ * ∑ i : Fin n, m n θ (ω i))
      (fun k => measurable_const) (fun k _ => hdΘ n k) (fun k => ?_) (fun ω θ hθ τ hτ => ?_)
      (fun ω => ⟨W n, ?_⟩) (ermBootTol_pos n)
    · exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
        (hm n (d n k)).comp (measurable_pi_apply (i : ℕ)))
    · obtain ⟨u, -, hu⟩ := hdapprox n θ hθ
      obtain ⟨j, hj⟩ := (eventually_all.2 fun i : Fin n => hu (ω i)).exists
      refine ⟨u j, ?_⟩
      simp only [hmdef, hj]
      linarith
    · rintro _ ⟨k, rfl⟩
      exact (le_abs_self _).trans (abs_inv_mul_sum_le_of_abs_le (hW0 n) (hmb n (d n k))
        fun i : Fin n => ω i)
  choose θhat hθhatm hθhatΘ hθhatmax using hsel1
  set Ht : ℕ → (ℕ → Z) → Bilin := fun n ω =>
    cmsKernelHess cmsExampleKernel (cmsBandwidth n) biweightDeriv
      (msExampleBandwidth n) (θhat n ω) (fun i : Fin n => ω i) with hHt
  have hHtm : ∀ n, Measurable (Ht n) := fun n =>
    measurable_empirical_cmsHess (hθhatm n) (fun i => measurable_pi_apply (i : ℕ))
  have hdist : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ‖θ - θ'‖ ≤ 1 := by
    intro θ hθ θ' hθ'
    have h := dist_triangle_right θ θ' θ0
    rw [mem_closedBall] at hθ hθ'
    rw [← dist_eq_norm]
    linarith
  -- the tilted reshaped bootstrap criterion and a measurable near maximizer
  have hsel2 : ∀ n : ℕ, ∃ g : (ℕ → Z) × (Fin n → Fin n) → E2, Measurable g ∧ (∀ p, g p ∈ Θ) ∧
      ∀ p, ∀ θ ∈ Θ,
        reshape (sampleMean (fun z θ => m n θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => m n θ z) (fun i : Fin n => p.1 i)) (θhat n p.1) (Ht n p.1) θ ≤
        reshape (sampleMean (fun z θ => m n θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => m n θ z) (fun i : Fin n => p.1 i)) (θhat n p.1) (Ht n p.1)
          (g p) + ermBootTol n := fun n =>
    exists_measurable_cms_reshaped_near_max n (hm n) (hW0 n) (hmb n) (hdΘ n)
      (hdapprox n) (hθhatm n) (hθhatΘ n) (hHtm n) hdist
  choose g hgm hgΘ hgmax using hsel2
  set θt : ∀ n, (ℕ → Z) → (Fin n → Fin n) → E2 := fun n ω v => g n (ω, v) with hθtdef
  -- near maximization of the tilted criteria, then of the paper's criteria
  have hnearT : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 (θhat n ω)
        (ω i) + ε / r n ^ 2 <
          (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 θ (ω i)})
      atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le_cmsRate hε] with n hn
    symm
    refine measure_mono_null (fun ω ⟨θ, hθ, hlt⟩ => ?_) measure_empty
    have := hθhatmax n ω θ hθ
    simp only [hmdef] at this
    simp only [hrdef] at hlt
    linarith
  have hnearbT : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => indexTiltCrit (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 θ z)
          (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => indexTiltCrit (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 θ z)
            (fun i : Fin n => p.1 i)) (θhat n p.1) (Ht n p.1) (θt n p.1 p.2) + ε / r n ^ 2 <
        reshape (sampleMean (fun z θ => indexTiltCrit (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 θ z)
          (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => indexTiltCrit (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 θ z)
            (fun i : Fin n => p.1 i)) (θhat n p.1) (Ht n p.1) θ}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le_cmsRate hε] with n hn
    symm
    refine measure_mono_null (fun p ⟨θ, hθ, hlt⟩ => ?_) measure_empty
    have := hgmax n p θ hθ
    simp only [hθtdef] at hlt
    simp only [hmdef] at this
    simp only [hrdef] at hlt
    linarith
  have hnear := (tendsto_near_indexTilt_iff_indexCrit_seq_iid (μ := μ) (P := cmsDependentExample)
    measurable_cmsX1 measurable_cmsX2 hW hr hrW hnull θ0 (Θ := Θ)
    (X := fun i (ω : ℕ → Z) => ω i) hX hlawn (θhat := θhat)).2 hnearT
  have hnearb := (tendsto_near_reshape_indexTilt_iff_indexCrit_seq
    (μ := μ) (P := cmsDependentExample)
    measurable_cmsX1 measurable_cmsX2 hW hr hrW
    (fun c hc => tendsto_efronMeasure_exists_le_bootCount_of_log hr tendsto_log_div_cmsRate hc)
    hnull θ0 (Θ := Θ) (X := fun i (ω : ℕ → Z) => ω i) hX hlawn (θhat := θhat)
    (Ht := Ht) (θt := θt)).2 hnearbT
  -- The actual empirical near maximizer has the required localized cube-root rate.
  have hMeq : ∀ n θ, (∫ z, m n θ z ∂cmsDependentExample) =
      ∫ z, cmsCrit κ (b n) θ z ∂cmsDependentExample :=
    fun n θ => integral_indexTiltCrit_eq measurable_cmsX1 measurable_cmsX2 hd
      msVecDensity_le_one θ0 θ
  have hDMm : ∀ n, ∀ θ ∈ ball θ0 2⁻¹,
      HasFDerivAt (fun θ => ∫ z, m n θ z ∂cmsDependentExample) (DM n θ) θ := by
    intro n θ hθ
    have h := hDM n θ hθ
    simp only [← hMeq] at h
    exact h
  have hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * b n ^ Module.finrank ℝ ℝ = r n ^ 3 :=
    Eventually.of_forall fun n => by
      simp only [hrdef, Module.finrank_self, pow_one]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (Nat.cast_nonneg n) (hb n).le)]
      norm_num [b]
  have hq : ∀ n, 0 < b n ^ Module.finrank ℝ ℝ := fun n => pow_pos (hb n) _
  have hpt : ∀ n δ z, b n ^ Module.finrank ℝ ℝ *
      indexEnv (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 δ z ^ 2 =
      (Real.sqrt (b n ^ Module.finrank ℝ ℝ) * cmsWeight κ (b n) z) ^ 2 *
        msEnv θ0 δ (indexPt cmsX1 cmsX2 z) := fun n δ z => by
    rw [indexEnv, mul_pow, sq_abs, msEnv_sq, mul_pow, Real.sq_sqrt (hq n).le]
    ring
  have hmom : ∀ᶠ n : ℕ in atTop, ∀ δ, 0 < δ → δ < 2⁻¹ →
      b n ^ Module.finrank ℝ ℝ *
        ∫ z, indexEnv (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 δ z ^ 2 ∂cmsDependentExample ≤
          (2 * 1 * ∫ z, ‖cmsX2 z‖ ∂cmsDependentExample) * δ :=
    Eventually.of_forall fun n δ hδ _ => by
      rw [← integral_const_mul]
      simp_rw [hpt]
      have h := integral_sq_mul_band_le_of_weightDensity
        (v := fun z => Real.sqrt (b n ^ Module.finrank ℝ ℝ) * cmsWeight κ (b n) z)
        (measurable_const.mul (measurable_cmsWeight hκm _)) measurable_cmsX1 measurable_cmsX2
        (hψ n) (hψ0 n) (hψB n) hx2i θ0 hδ.le
      linarith
  obtain ⟨Cp, -, hCp⟩ := exists_pollard_indexTilt (Z := Z) (E := E2)
    measurable_cmsX1 measurable_cmsX2 θ0
  have hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => cmsDependentExample)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal
        |(n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂cmsDependentExample|) ≤
      ENNReal.ofReal (Cp * Real.sqrt ((∫ z, cmsWeight κ (b n) z ^ 2 ∂cmsDependentExample) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn =>
      (hCp cmsDependentExample _ (measurable_cmsWeight hκm _) (hW n) (by omega)).1 Θ hΘc _ hη hball⟩
  have hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < 2⁻¹ →
      outerLIntegral (Measure.pi fun _ : Fin n => cmsDependentExample) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂cmsDependentExample)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
      ENNReal.ofReal (Cp * Real.sqrt
        ((∫ z, indexEnv (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 δ z ^ 2 ∂cmsDependentExample) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ hδ _ =>
      (hCp cmsDependentExample _ (measurable_cmsWeight hκm _) (hW n) (by omega)).2 δ hδ⟩
  have hcoer : ∀ s : E2, 2 * (16⁻¹ : ℝ) * ‖s‖ ^ 2 ≤ (-D20) s s := by
    intro s
    simp only [neg_apply, hi]
    norm_num
  obtain ⟨hcons, hrate⟩ := tendstoOuterProb_and_boundedOuterProb_of_CRA_iid
    cmsDependentExample hX hlawn
    hη hball hr hrq (Eventually.of_forall hq) (m := m) (M0 := M0)
    (fun ε hε => (hdet ε hε).mono fun n hn θ hθ => by rw [hMeq]; exact hn θ hθ)
    (fun δ hδ => exists_gap_of_isCompact (isCompact_closedBall θ0 2⁻¹) hM0c.continuousOn
      huniq hδ)
    (DM := DM) (D2M := fun n _ => D2 n) (D2M0 := fun _ => D20) hDMm
    (fun n θ hθ => hD2M n θ hθ)
    hD2unif
    continuousAt_const hD1 (by norm_num : (0 : ℝ) < 16⁻¹) hcoer hmax0 hmom0 hmax hmom
    hθhatΘ hnearT
  have hrate' : MEstimators.BoundedOuterProb (fun _ : ℕ => μ)
      (fun n ω => ((n : ℝ) * cmsBandwidth n) ^ (1 / 3 : ℝ) * ‖θhat n ω - msVecTheta0‖) := by
    simpa only [hrdef, Module.finrank_self, pow_one] using hrate
  have hH : TendstoOuterProb μ Ht atTop (fun _ => -D20) := by
    have h := tendstoOuterProb_cmsKernelHess_cmsDependentExample_of_rate hX hlawn hrate'
    rw [cmsDependent_curvature_identity] at h
    simpa only [hD20def, neg_smul, neg_neg] using h
  have hH' : TendstoOuterProb μ Ht atTop (fun _ => (8⁻¹ : ℝ) • innerSL ℝ) := by
    simpa only [hD20def, neg_smul, neg_neg] using hH
  refine ⟨Ω', inferInstance, P', G0, sl, θhat, θt, hP', hG0c, hG0, hslm, hsl, hθhatm,
    fun n => hgm n, hθhatΘ, fun n ω v => hgΘ n (ω, v), hcons, hrate', hHtm, hH',
    hnear, hnearb, ?_⟩
  exact condWeakConvOuterProb_cmsBootstrap_argmax (E := E2) (F := ℝ) cmsDependentExample hκm hκ hb
    tendsto_log_div_cmsRate hmom0 hd
    msVecDensity_le_one hx2i hψ hψm hψ0 hψB hφ hφ0 hφB (isCompact_closedBall θ0 2⁻¹)
    hΘc hη hball hψc' (M0 := M0)
    hdet
    (fun δ hδ => exists_gap_of_isCompact (isCompact_closedBall θ0 2⁻¹) hM0c.continuousOn
      huniq hδ)
    (DM := DM) (D2M := fun n _ => D2 n) (D2M0 := fun _ => D20) hDM
    (fun n θ hθ => hD2M n θ hθ)
    hD2unif continuousAt_const
    hD1 hpd hG0m hG0c hG0' hslm hsl' hX hlawn hθhatm hθhatΘ hnear hH
    (θt := θt) (fun n => hgm n) (fun n ω v => hgΘ n (ω, v)) hnearb

end

end EmpiricalProcess.CubeRoot
