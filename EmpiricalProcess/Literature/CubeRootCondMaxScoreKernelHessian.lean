/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootTriangularKernelHessian
import EmpiricalProcess.Literature.CubeRootPanelMaxScoreKernelHessianExample

/-!
# Kernel Hessian estimation for an independent conditional maximum score model

Cattaneo, Jansson and Nagasawa (2020), Section 4.3, p. 2213, proposes a kernel
Hessian for conditional maximum score. Supplemental Material, Corollary CMS, p. 22,
states its counterpart of Lemma MS without specifying joint-bandwidth conditions.
Here the localization coordinate is independent of the panel variables. Its signed
weighted density is stable as its bandwidth shrinks, while the weights grow.

The sufficient conditions used here retain the pathwise remainder restriction
`rₙ hₙ^{5/2} → ∞` alongside `n qₙ hₙ³ → ∞`. These conditions are derived for the
specified model and do not assert bandwidth optimality.
-/

namespace EmpiricalProcess.CubeRoot

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-- The conditional maximum score kernel Hessian, using the localization kernel
`κ`, bandwidth `b`, and derivative kernel `Kd` with bandwidth `h`. -/
def cmsKernelHess {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (κ : F → ℝ) (b : ℝ) (Kd : ℝ → ℝ)
    (h : ℝ) (θ : E) {n : ℕ} (x : Fin n → (Bool × Bool × ℝ × E) × F) :
    E →L[ℝ] E →L[ℝ] ℝ := indexKernelHess (cmsWeight κ b) cmsX1 cmsX2 Kd h θ x

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "PanelData" => Bool × Bool × ℝ × E2
local notation "CMSData" => PanelData × ℝ

private theorem cmsExample_kernel_measurable : Measurable cmsExampleKernel :=
  measurable_const.mul (measurable_one.indicator measurableSet_Icc)

private theorem cmsExample_kernel_abs : ∀ u, |cmsExampleKernel u| ≤ (2⁻¹ : ℝ) := by
  intro u
  dsimp [cmsExampleKernel]
  by_cases h : u ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem h]
    norm_num
  · rw [indicator_of_notMem h]
    norm_num

private theorem cmsExample_fst_law : cmsExample.map Prod.fst = pmsExample := by
  rw [cmsExample, Measure.map_fst_prod, measure_univ, one_smul]

private theorem cmsExample_x2_law : cmsExample.map (cmsX2 (E := E2) (F := ℝ)) =
    pmsExample.map pmsX2 := by
  change cmsExample.map (pmsX2 ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_pmsX2 measurable_fst, cmsExample_fst_law]

private theorem cmsExample_index_law : cmsExample.map (indexPt cmsX1 cmsX2) =
    pmsExample.map (indexPt pmsX1 pmsX2) := by
  change cmsExample.map (indexPt pmsX1 pmsX2 ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_indexPt measurable_pmsX1 measurable_pmsX2)
    measurable_fst, cmsExample_fst_law]

private theorem integral_cmsExample_weight_mul_fst {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (g : PanelData → ℝ) :
    (∫ z, cmsWeight cmsExampleKernel b z * g z.1 ∂cmsExample) =
      2⁻¹ * ∫ z, pmsY z * g z ∂pmsExample := by
  have he : (fun z : CMSData => cmsWeight cmsExampleKernel b z * g z.1) =
      fun z => (pmsY z.1 * g z.1) * (2⁻¹ * (Icc (-b) b).indicator 1 z.2 / b) := by
    funext z
    rw [cmsWeight, cmsKernel_eq hb]
    ring
  rw [he, cmsExample, integral_prod_mul (f := fun z => pmsY z * g z)
    (g := fun t => 2⁻¹ * (Icc (-b) b).indicator 1 t / b),
    integral_indicator_div_cmsWLaw hb hb1]
  ring

private theorem integral_cmsExample_absWeight_mul_fst {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (g : PanelData → ℝ) :
    (∫ z, |cmsWeight cmsExampleKernel b z| * g z.1 ∂cmsExample) =
      2⁻¹ * ∫ z, |pmsY z| * g z ∂pmsExample := by
  have hkn : ∀ t : ℝ, 0 ≤ 2⁻¹ * (Icc (-b) b).indicator (1 : ℝ → ℝ) t / b := by
    intro t
    have h0 : 0 ≤ (Icc (-b) b).indicator (1 : ℝ → ℝ) t :=
      indicator_nonneg (fun _ _ => by norm_num) _
    positivity
  have he : (fun z : CMSData => |cmsWeight cmsExampleKernel b z| * g z.1) =
      fun z => (|pmsY z.1| * g z.1) * (2⁻¹ * (Icc (-b) b).indicator 1 z.2 / b) := by
    funext z
    rw [cmsWeight, cmsKernel_eq hb, abs_mul, abs_of_nonneg (hkn z.2)]
    ring
  rw [he, cmsExample, integral_prod_mul (f := fun z => |pmsY z| * g z)
    (g := fun t => 2⁻¹ * (Icc (-b) b).indicator 1 t / b),
    integral_indicator_div_cmsWLaw hb hb1]
  ring

private def cmsExampleSignedDensity (v : E2) (t : ℝ) : ℝ :=
  2⁻¹ * pmsExampleSignedDensity v t

private theorem hasSignedIndexDensity_cmsExample_kernel {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    HasSignedIndexDensity cmsExample (cmsWeight cmsExampleKernel b) cmsX1 cmsX2
      cmsExampleSignedDensity := by
  intro g hg hg1
  change (∫ z, cmsWeight cmsExampleKernel b z * g (pmsX2 z.1, pmsX1 z.1) ∂cmsExample) = _
  rw [integral_cmsExample_weight_mul_fst hb hb1 (fun z => g (pmsX2 z, pmsX1 z)),
    hasSignedIndexDensity_pmsExample g hg hg1]
  have he : ∀ v t, g (v, t) * cmsExampleSignedDensity v t =
      2⁻¹ * (g (v, t) * pmsExampleSignedDensity v t) := by
    intros
    dsimp [cmsExampleSignedDensity]
    ring
  simp only [cmsX2]
  simp_rw [he, integral_const_mul]
  rw [integral_comp_fst_cmsExample
    (fun z => ∫ t, g (pmsX2 z, t) * pmsExampleSignedDensity (pmsX2 z) t)]

private theorem cmsExample_weightDensity {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (v : CMSData → ℝ)
    (hv : ∀ z, v z ^ 2 = pmsY z.1 ^ 2 *
      (c * (Icc (-b) b).indicator 1 z.2 / b)) :
    HasIndexWeightDensity cmsExample v cmsX1 cmsX2
      (fun u t => c * pmsExampleWeightDensity u t) := by
  intro g hg
  have hKm : ∀ c : ℝ, Measurable fun w : ℝ =>
      c * (Icc (-b) b).indicator (1 : ℝ → ℝ) w / b := fun c =>
    (measurable_const.mul (measurable_one.indicator measurableSet_Icc)).div_const b
  have hpw := hasIndexWeightDensity_pmsExample g hg
  have hΨ : Measurable fun u : E2 =>
      ∫⁻ t, g (u, t) * ENNReal.ofReal (pmsExampleWeightDensity u t) :=
    Measurable.lintegral_prod_right' (f := fun p : E2 × ℝ =>
      g p * ENNReal.ofReal (pmsExampleWeightDensity p.1 p.2))
      (hg.mul (ENNReal.measurable_ofReal.comp measurable_pmsExampleWeightDensity))
  have hreg : Measurable fun z : Bool × Bool × ℝ × E2 => (pmsX2 z, pmsX1 z) :=
    measurable_pmsX2.prodMk measurable_pmsX1
  have e1 : (fun z : (Bool × Bool × ℝ × E2) × ℝ => ENNReal.ofReal (v z ^ 2) *
      g (cmsX2 z, cmsX1 z)) = fun z => (ENNReal.ofReal (pmsY z.1 ^ 2) *
        g (pmsX2 z.1, pmsX1 z.1)) *
        ENNReal.ofReal (c * (Icc (-b) (b)).indicator 1 z.2 / b) := by
    funext z
    have h0 : 0 ≤ c * (Icc (-b) (b)).indicator (1 : ℝ → ℝ) z.2 / b := by
      have : 0 ≤ (Icc (-b) (b)).indicator (1 : ℝ → ℝ) z.2 :=
        indicator_nonneg (fun _ _ => by norm_num) _
      have := hb
      positivity
    rw [hv, ENNReal.ofReal_mul (sq_nonneg _)]
    simp only [cmsX1, cmsX2]
    ring
  have e2 : (fun z : (Bool × Bool × ℝ × E2) × ℝ => ∫⁻ t, g (cmsX2 z, t) *
      ENNReal.ofReal (c * pmsExampleWeightDensity (cmsX2 z) t)) = fun z =>
      ENNReal.ofReal c * ∫⁻ t, g (pmsX2 z.1, t) *
        ENNReal.ofReal (pmsExampleWeightDensity (pmsX2 z.1) t) := by
    funext z
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t => ?_
    rw [ENNReal.ofReal_mul hc]
    simp only [cmsX2]
    ring
  rw [e1, e2, cmsExample, lintegral_prod_mul
    (f := fun x => ENNReal.ofReal (pmsY x ^ 2) * g (pmsX2 x, pmsX1 x))
    (g := fun w => ENNReal.ofReal (c * (Icc (-b) (b)).indicator 1 w / b))
    ((ENNReal.measurable_ofReal.comp (measurable_pmsY.pow_const 2)).mul
      (hg.comp hreg)).aemeasurable
    (ENNReal.measurable_ofReal.comp (hKm c)).aemeasurable,
    lintegral_indicator_div_cmsWLaw (hb) (hb1) hc, ← cmsExample,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_fst_cmsExample (g := fun x => ∫⁻ t, g (pmsX2 x, t) *
      ENNReal.ofReal (pmsExampleWeightDensity (pmsX2 x) t)) (hΨ.comp measurable_pmsX2), hpw]
  exact mul_comm _ _

private theorem cmsExample_squaredWeightDensity {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    HasIndexWeightDensity cmsExample
      (fun z => Real.sqrt b * cmsWeight cmsExampleKernel b z) cmsX1 cmsX2
      (fun v t => 4⁻¹ * pmsExampleWeightDensity v t) := by
  apply cmsExample_weightDensity hb hb1 (by norm_num)
  intro z
  have hi : ((Icc (-b) b).indicator (1 : ℝ → ℝ) z.2) ^ 2 =
      (Icc (-b) b).indicator (1 : ℝ → ℝ) z.2 := by
    by_cases hz : z.2 ∈ Icc (-b) b
    · rw [indicator_of_mem hz]
      norm_num
    · rw [indicator_of_notMem hz]
      norm_num
  rw [mul_pow, Real.sq_sqrt hb.le, cmsWeight, cmsKernel_eq hb]
  simp only [mul_pow, div_pow, hi]
  field_simp
  ring

private theorem cmsExample_absWeightDensity {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    HasIndexWeightDensity cmsExample (fun z => Real.sqrt |cmsWeight cmsExampleKernel b z|)
      cmsX1 cmsX2 (fun v t => 2⁻¹ * pmsExampleWeightDensity v t) := by
  apply cmsExample_weightDensity hb hb1 (by norm_num)
  intro z
  have hi : 0 ≤ 2⁻¹ * (Icc (-b) b).indicator (1 : ℝ → ℝ) z.2 / b := by
    have h0 : 0 ≤ (Icc (-b) b).indicator (1 : ℝ → ℝ) z.2 :=
      indicator_nonneg (fun _ _ => by norm_num) _
    positivity
  rw [Real.sq_sqrt (abs_nonneg _), cmsWeight, cmsKernel_eq hb, abs_mul,
    abs_of_nonneg hi, ← pmsY_sq_eq_abs]

private theorem integrable_abs_pmsY_norm_four :
    Integrable (fun z : PanelData => |pmsY z| * ‖pmsX2 z‖ ^ 4) pmsExample := by
  apply integrable_norm_pmsX2_pow_four_pmsExample.mono'
    ((measurable_pmsY.norm).mul (measurable_pmsX2.norm.pow_const 4)).aestronglyMeasurable
  filter_upwards [] with z
  change abs (abs (pmsY z) * ‖pmsX2 z‖ ^ 4) ≤ ‖pmsX2 z‖ ^ 4
  rw [abs_mul, abs_abs, abs_of_nonneg (by positivity : 0 ≤ ‖pmsX2 z‖ ^ 4)]
  exact mul_le_of_le_one_left (by positivity) (abs_pmsY_le_one z)

private theorem cmsExample_weighted_fourth {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    Integrable (fun z : CMSData => |cmsWeight cmsExampleKernel b z| * ‖cmsX2 z‖ ^ 4)
      cmsExample ∧
    (∫ z, |cmsWeight cmsExampleKernel b z| * ‖cmsX2 z‖ ^ 4 ∂cmsExample) ≤
      ∫ z, ‖pmsX2 z‖ ^ 4 ∂pmsExample := by
  have hw : ∀ z : CMSData, |cmsWeight cmsExampleKernel b z| ≤ 2⁻¹ / b := by
    intro z
    have h := mul_abs_cmsWeight_le cmsExample_kernel_abs hb z
    rw [Module.finrank_self, pow_one] at h
    exact (le_div_iff₀ hb).mpr (by nlinarith [h])
  have hi : Integrable (fun z : CMSData => ‖cmsX2 z‖ ^ 4) cmsExample :=
    integrable_norm_pmsX2_pow_four_pmsExample.comp_fst cmsWLaw
  have hm : Measurable fun z : CMSData => |cmsWeight cmsExampleKernel b z| * ‖cmsX2 z‖ ^ 4 :=
    (continuous_abs.measurable.comp (measurable_cmsWeight cmsExample_kernel_measurable b)).mul
      (measurable_cmsX2.norm.pow_const 4)
  have hwi : Integrable (fun z : CMSData => |cmsWeight cmsExampleKernel b z| * ‖cmsX2 z‖ ^ 4)
      cmsExample := by
    apply (hi.const_mul (2⁻¹ / b)).mono' hm.aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hw z) (by positivity)
  refine ⟨hwi, ?_⟩
  rw [show (fun z : CMSData => |cmsWeight cmsExampleKernel b z| * ‖cmsX2 z‖ ^ 4) =
      (fun z => |cmsWeight cmsExampleKernel b z| * ‖pmsX2 z.1‖ ^ 4) from rfl,
    integral_cmsExample_absWeight_mul_fst hb hb1 (fun z => ‖pmsX2 z‖ ^ 4)]
  have hle : (∫ z, |pmsY z| * ‖pmsX2 z‖ ^ 4 ∂pmsExample) ≤
      ∫ z, ‖pmsX2 z‖ ^ 4 ∂pmsExample :=
    integral_mono integrable_abs_pmsY_norm_four integrable_norm_pmsX2_pow_four_pmsExample
      (fun z => mul_le_of_le_one_left (by positivity) (abs_pmsY_le_one z))
  have hnonneg : 0 ≤ ∫ z, ‖pmsX2 z‖ ^ 4 ∂pmsExample := integral_nonneg fun _ => by positivity
  linarith

private theorem cmsExample_band :
    (∀ᵐ v ∂(cmsExample.map (cmsX2 (E := E2) (F := ℝ))), ∀ t,
      |t + ⟪v, msVecTheta0⟫| < 2⁻¹ * ‖v‖ → HasDerivAt (cmsExampleSignedDensity v) 2⁻¹ t) ∧
    (∀ᵐ v ∂(cmsExample.map (cmsX2 (E := E2) (F := ℝ))), ∀ t,
      |t + ⟪v, msVecTheta0⟫| < 2⁻¹ * ‖v‖ → |(fun _ _ => (2⁻¹ : ℝ)) v t| ≤ 2⁻¹) := by
  rw [cmsExample_x2_law]
  refine ⟨?_, ae_of_all _ fun _ _ _ => by norm_num⟩
  filter_upwards [pmsExample_band.1] with v hv t ht
  change HasDerivAt (fun t => 2⁻¹ * pmsExampleSignedDensity v t) 2⁻¹ t
  simpa only [mul_one] using (hv t ht).const_mul (2⁻¹ : ℝ)

private def cmsExampleRate (n : ℕ) : ℝ := ((n : ℝ) * cmsBandwidth n) ^ (1 / 3 : ℝ)

/-- The independent CMS model admits the joint bandwidths `bₙ=(n+1)^{-1/2}` and
`hₙ=n^{-1/16}` (with the defined positive initial value). Both variance and pathwise
remainder sufficient conditions hold. The remainder lower-bound exponent is `1/96`. -/
theorem cmsExample_kernelHessian_joint_bandwidths :
    Tendsto (fun n : ℕ => n * cmsBandwidth n * msExampleBandwidth n ^ 3) atTop atTop ∧
    Tendsto (fun n : ℕ => ((n : ℝ) * cmsBandwidth n) ^ (1 / 3 : ℝ) *
      (msExampleBandwidth n ^ 2 * Real.sqrt (msExampleBandwidth n))) atTop atTop := by
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 6 : ℝ) *
      (msExampleBandwidth n ^ 2 * Real.sqrt (msExampleBandwidth n))) atTop atTop := by
    have hp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 96)).comp
      tendsto_natCast_atTop_atTop
    apply hp.congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [Function.comp_apply, msExampleBandwidth, hn, ite_false]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hn'.le, ← Real.rpow_add hn', ← Real.rpow_add hn']
    norm_num
  have hrem : Tendsto (fun n => cmsExampleRate n *
      (msExampleBandwidth n ^ 2 * Real.sqrt (msExampleBandwidth n))) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hbase.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h := mul_le_mul_of_nonneg_right (rpow_div_two_le_cmsRate hn)
      (by have := msExampleBandwidth_pos n; positivity :
        0 ≤ msExampleBandwidth n ^ 2 * Real.sqrt (msExampleBandwidth n))
    simpa only [Module.finrank_self, pow_one, cmsExampleRate, div_mul_eq_mul_div] using h
  have hlinear : Tendsto (fun n => cmsExampleRate n * msExampleBandwidth n) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hrem
    filter_upwards [tendsto_msExampleBandwidth.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with n hn
    have hh0 := msExampleBandwidth_pos n
    have hs0 : 0 ≤ Real.sqrt (msExampleBandwidth n) := Real.sqrt_nonneg _
    have hs1 : Real.sqrt (msExampleBandwidth n) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hn.le
    have hscale : msExampleBandwidth n ^ 2 * Real.sqrt (msExampleBandwidth n) ≤
        msExampleBandwidth n := by
      apply (mul_le_of_le_one_right (sq_nonneg _) hs1).trans
      nlinarith [mul_nonneg hh0.le (sub_nonneg.mpr hn.le)]
    exact mul_le_mul_of_nonneg_left hscale
      (Real.rpow_nonneg (by have := cmsBandwidth_pos n; positivity) _)
  have hcube := (tendsto_pow_atTop (n := 3) (by norm_num)).comp hlinear
  have hvar : Tendsto (fun n : ℕ => n * cmsBandwidth n * msExampleBandwidth n ^ 3)
      atTop atTop := by
    convert hcube using 1
    funext n
    change (n : ℝ) * cmsBandwidth n * msExampleBandwidth n ^ 3 =
      (cmsExampleRate n * msExampleBandwidth n) ^ 3
    rw [mul_pow]
    have he : cmsExampleRate n ^ 3 = (n : ℝ) * cmsBandwidth n := by
      dsimp [cmsExampleRate]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := cmsBandwidth_pos n; positivity)]
      norm_num
    rw [he]
  exact ⟨hvar, hrem⟩

/-- The CMS localization weights in the example grow at a fixed observation as the
bandwidth shrinks. This verifies that the triangular family uses genuinely growing
weights. -/
theorem cmsExample_kernelWeight_tendsto_atTop :
    Tendsto (fun n => cmsWeight cmsExampleKernel (cmsBandwidth n)
      ((false, true, (3 / 4 : ℝ), msVecBasis 0), (0 : ℝ))) atTop atTop := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono' atTop (Eventually.of_forall fun n => by linarith)
      tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hnat
  apply (hsqrt.atTop_div_const (by norm_num : (0 : ℝ) < 2)).congr'
  filter_upwards [] with n
  rw [cmsWeight, cmsKernel_eq (cmsBandwidth_pos n)]
  have hmem : (0 : ℝ) ∈ Icc (-cmsBandwidth n) (cmsBandwidth n) := by
    have := cmsBandwidth_pos n
    constructor <;> linarith
  rw [indicator_of_mem hmem]
  norm_num [pmsY, cmsBandwidth]
  ring

/-- Consistency of the independent CMS model's kernel Hessian at any estimator with
the rate `rₙ=(n bₙ)^{1/3}`. The nonconstant biweight derivative kernel and joint bandwidth
conditions are verified for the specified model. -/
theorem tendstoOuterProb_cmsKernelHess_cmsExample_of_rate
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → CMSData} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => cmsExample)
    {θhat : ℕ → Ω → E2}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω =>
      ((n : ℝ) * cmsBandwidth n) ^ (1 / 3 : ℝ) * ‖θhat n ω - msVecTheta0‖) :
    TendstoOuterProb μ
      (fun n ω => cmsKernelHess cmsExampleKernel (cmsBandwidth n) biweightDeriv
        (msExampleBandwidth n) (θhat n ω) (fun i : Fin n => X i ω)) atTop
      (fun _ => -indexHess (cmsExample.map (cmsX2 (E := E2) (F := ℝ)))
        (fun _ _ => (2⁻¹ : ℝ)) msVecTheta0) := by
  have hx4 : Integrable (fun z : CMSData => ‖cmsX2 z‖ ^ 4) cmsExample :=
    integrable_norm_pmsX2_pow_four_pmsExample.comp_fst cmsWLaw
  have hd : HasMsCondDensity (cmsExample.map (indexPt cmsX1 cmsX2)) msVecDensity := by
    rw [cmsExample_index_law]
    exact hasMsCondDensity_pmsExample
  have hwm : ∀ n, Measurable (cmsWeight cmsExampleKernel (cmsBandwidth n) : CMSData → ℝ) :=
    fun n => measurable_cmsWeight cmsExample_kernel_measurable _
  have hw0 : ∀ z : CMSData, |cmsWeight cmsExampleKernel (cmsBandwidth 0) z| ≤ 1 := by
    intro z
    have hb0 : cmsBandwidth 0 = 1 := by norm_num [cmsBandwidth]
    have h := mul_abs_cmsWeight_le cmsExample_kernel_abs (cmsBandwidth_pos 0) z
    rw [Module.finrank_self, pow_one, hb0, one_mul] at h
    rw [hb0]
    exact h.trans (by norm_num)
  have hψ : ∀ n, HasIndexWeightDensity cmsExample
      (fun z => Real.sqrt (cmsBandwidth n) * cmsWeight cmsExampleKernel (cmsBandwidth n) z)
      cmsX1 cmsX2 (fun v t => 4⁻¹ * pmsExampleWeightDensity v t) :=
    fun n => cmsExample_squaredWeightDensity (cmsBandwidth_pos n) (cmsBandwidth_le_one n)
  have hφ : ∀ n, HasIndexWeightDensity cmsExample
      (fun z => Real.sqrt |cmsWeight cmsExampleKernel (cmsBandwidth n) z|) cmsX1 cmsX2
      (fun v t => 2⁻¹ * pmsExampleWeightDensity v t) :=
    fun n => cmsExample_absWeightDensity (cmsBandwidth_pos n) (cmsBandwidth_le_one n)
  have hψB : ∀ n v t, (fun (_ : ℕ) v t => (4⁻¹ : ℝ) * pmsExampleWeightDensity v t) n v t ≤ 1 := by
    intro n v t
    dsimp [pmsExampleWeightDensity]
    have h := msVecDensity_le_one v t
    norm_num at h ⊢
    linarith
  have hφB : ∀ n v t, (fun (_ : ℕ) v t => (2⁻¹ : ℝ) * pmsExampleWeightDensity v t) n v t ≤ 1 := by
    intro n v t
    dsimp [pmsExampleWeightDensity]
    have h := msVecDensity_le_one v t
    norm_num at h ⊢
    linarith
  have hκ : ∀ n, HasSignedIndexDensity cmsExample
      (cmsWeight cmsExampleKernel (cmsBandwidth n)) cmsX1 cmsX2 cmsExampleSignedDensity :=
    fun n => hasSignedIndexDensity_cmsExample_kernel (cmsBandwidth_pos n) (cmsBandwidth_le_one n)
  have hκm : Measurable (Function.uncurry cmsExampleSignedDensity) :=
    measurable_pmsExampleSignedDensity.const_mul _
  have hκB : ∀ v t, |cmsExampleSignedDensity v t| ≤ (1 : ℝ) := by
    intro v t
    have h := abs_msVecSignedDensity_le v t
    norm_num [cmsExampleSignedDensity, pmsExampleSignedDensity, abs_mul] at h ⊢
    linarith
  have hw4i : ∀ n, Integrable
      (fun z : CMSData => |cmsWeight cmsExampleKernel (cmsBandwidth n) z| * ‖cmsX2 z‖ ^ 4)
      cmsExample := fun n =>
    (cmsExample_weighted_fourth (cmsBandwidth_pos n) (cmsBandwidth_le_one n)).1
  have hw4 : ∀ n, (∫ z : CMSData,
      |cmsWeight cmsExampleKernel (cmsBandwidth n) z| * ‖cmsX2 z‖ ^ 4 ∂cmsExample) ≤
        ∫ z, ‖pmsX2 z‖ ^ 4 ∂pmsExample := fun n =>
    (cmsExample_weighted_fourth (cmsBandwidth_pos n) (cmsBandwidth_le_one n)).2
  obtain ⟨hderiv, hbound'⟩ := cmsExample_band
  have h := tendstoOuterProb_indexKernelHess_stable_density_seq cmsExample hwm
    measurable_cmsX1 measurable_cmsX2 hw0 cmsBandwidth_pos hψ (by norm_num) hψB
    hd zero_le_one msVecDensity_le_one hx4 (by norm_num : (0 : ℝ) < 2⁻¹) hκ hκm
    measurable_const hκB hderiv hbound' integrable_biweightDeriv integrable_mul_biweightDeriv
    integrable_biweightDeriv_sq integral_biweightDeriv integral_mul_biweightDeriv
    msExampleBandwidth_pos tendsto_msExampleBandwidth hφ (by norm_num) hφB hw4i hw4
    abs_biweightDeriv_sub_le continuous_biweightLip.measurable integrable_biweightLip_sq
    cmsExample_kernelHessian_joint_bandwidths.1 cmsExample_kernelHessian_joint_bandwidths.2
    hX hlawn (θhat := θhat) hrate
  simpa only [cmsKernelHess] using h

/-- Fully discharged non-vacuity on the canonical i.i.d. space: the independent CMS
model's kernel Hessian is consistent at its true parameter. The localization weights
grow with sample size, and the target quadratic form is `‖s‖²/4`. -/
theorem tendstoOuterProb_cmsKernelHess_cmsExample :
    TendstoOuterProb (Measure.infinitePi fun _ : ℕ => cmsExample)
      (fun n ω => cmsKernelHess cmsExampleKernel (cmsBandwidth n) biweightDeriv
        (msExampleBandwidth n) msVecTheta0 (fun i : Fin n => ω i)) atTop
      (fun _ => -indexHess (cmsExample.map (cmsX2 (E := E2) (F := ℝ)))
        (fun _ _ => (2⁻¹ : ℝ)) msVecTheta0) :=
  tendstoOuterProb_cmsKernelHess_cmsExample_of_rate (fun i => measurable_pi_apply i)
    (fun n => Measure.map_infinitePi_fin_eq_pi cmsExample n)
    (θhat := fun _ _ => msVecTheta0) (fun ε hε => ⟨0, Eventually.of_forall fun n => by simp⟩)

/-- The CMS model's population Hessian target is positive definite: its negative
population criterion Hessian has quadratic form `‖s‖²/4`. -/
theorem indexHess_cmsExample (s : E2) :
    indexHess (cmsExample.map (cmsX2 (E := E2) (F := ℝ))) (fun _ _ => (2⁻¹ : ℝ))
      msVecTheta0 s s = -(4⁻¹ * ‖s‖ ^ 2) := by
  have h := indexHess_pmsExample s
  rw [cmsExample_x2_law]
  have he : (fun (_ : E2) (_ : ℝ) => (2⁻¹ : ℝ)) =
      fun v t => 2⁻¹ * (fun (_ : E2) (_ : ℝ) => (1 : ℝ)) v t := by
    funext v t
    norm_num
  rw [he]
  unfold indexHess at h ⊢
  simp only [neg_mul_eq_mul_neg, ← smul_smul] at h ⊢
  rw [integral_smul, smul_apply, smul_apply, h, smul_eq_mul]
  ring

end

end EmpiricalProcess.CubeRoot
