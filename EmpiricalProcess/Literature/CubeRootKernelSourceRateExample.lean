/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootKernelSourceRate
import EmpiricalProcess.Literature.CubeRootBiweightBootstrap
import EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessianMSE

/-!
# A source-bandwidth kernel client with a derived estimator rate

Cattaneo–Jansson–Nagasawa (2020), Section 4.1, p. 2212, supplement
Corollary MS and Lemma MS(i), pp. 15–18. The bandwidth (n+1)^(-1/4)
satisfies n*h^3 → infinity, whereas n*h^4 stays bounded. The sample
estimator is an actual measurable near maximizer of the original criterion.
Its cube-root rate is derived; no consistency or rate is supplied as a premise.
The finite-feature model is local IndexRegular, not global Condition MS.
-/

namespace EmpiricalProcess.CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Real
open scoped ENNReal RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- An everywhere positive bandwidth inside the source n*h^3 regime. -/
noncomputable def biweightQuarterBandwidth (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))

/-- Positivity includes n=0; asymptotic sample requirements remain separate. -/
theorem biweightQuarterBandwidth_pos (n : ℕ) : 0 < biweightQuarterBandwidth n :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem tendsto_nat_add_one_source :
    Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- The source-bandwidth client tends to zero. -/
theorem tendsto_biweightQuarterBandwidth :
    Tendsto biweightQuarterBandwidth atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_nat_add_one_source

private theorem tendsto_nat_div_add_one_source :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have he : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
      fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by funext n; field_simp; ring
  rw [he]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- The quarter-power bandwidth satisfies the source n*h^3 divergence. -/
theorem tendsto_nat_mul_biweightQuarterBandwidth_pow_three :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * biweightQuarterBandwidth n ^ 3) atTop atTop := by
  have hp : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_nat_add_one_source
  have ht := Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1)
    tendsto_nat_div_add_one_source hp
  refine ht.congr (fun n ↦ ?_)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hpow : biweightQuarterBandwidth n ^ 3 = ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := by
    rw [biweightQuarterBandwidth, ← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    norm_num
  have he : ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) =
      ((n : ℝ) + 1) ^ (1 / 4 : ℝ) / ((n : ℝ) + 1) := by
    rw [show -(3 / 4 : ℝ) = 1 / 4 - 1 by ring, Real.rpow_sub hn, Real.rpow_one]
  rw [hpow, he]
  ring

/-- The same bandwidth does not satisfy the previous n*h^4 divergence:
that sequence tends to one. This comparison makes no bandwidth-optimality claim. -/
theorem tendsto_nat_mul_biweightQuarterBandwidth_pow_four :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * biweightQuarterBandwidth n ^ 4) atTop (𝓝 1) := by
  refine tendsto_nat_div_add_one_source.congr (fun n ↦ ?_)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have he : biweightQuarterBandwidth n ^ 4 = ((n : ℝ) + 1)⁻¹ := by
    rw [biweightQuarterBandwidth, ← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    norm_num [Real.rpow_neg_one]
  rw [he, div_eq_mul_inv]

/-- An actual measurable ORIGINAL-sample near maximizer has a DERIVED
cube-root rate in the nondegenerate two-feature maximum-score model.
The original sample selection from the feasible biweight construction is
reused; its old bootstrap selection and bandwidth are not used here.
CJN (2020), supplement Corollary MS and Lemmas A.1/A.3, pp. 1–3 and 15. -/
theorem exists_msVecExample_sample_nearMax_cubeRoot :
    ∃ θhat : ℕ → (ℕ → Bool × ℝ × E2) → E2,
      (∀ n, Measurable (θhat n)) ∧
      (∀ n ω, θhat n ω ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (canonLaw msVecExample)
        {ω | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (θhat n ω) (ω i) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (ω i)}) atTop (𝓝 0)) ∧
      TendstoOuterProb (canonLaw msVecExample) θhat atTop (fun _ ↦ msVecTheta0) ∧
      MEstimators.BoundedOuterProb (fun _ : ℕ ↦ canonLaw msVecExample)
        (fun n ω ↦ (n : ℝ) ^ (1 / 3 : ℝ) * ‖θhat n ω - msVecTheta0‖) := by
  obtain ⟨Ω', _, P', G0, sl, hat, boot, hP', hGm, hGc, hG, hslm, hsl,
    hhatm, hbootm, hhatΘ, hbootΘ, hnear, hnearb, hH, hBoot⟩ :=
    condWeakConvOuterProb_msVecExample_bootstrap_argmax_biweightSeventh
  let θ0 := msVecTheta0
  let Θ : Set E2 := closedBall θ0 2⁻¹
  let Z := Bool × ℝ × E2
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
  have hΘc : Convex ℝ Θ := convex_closedBall θ0 2⁻¹
  have hball : ball θ0 2⁻¹ ⊆ Θ := ball_subset_closedBall
  have hX : ∀ i, Measurable fun ω : ℕ → Z ↦ ω i := fun i ↦ measurable_pi_apply i
  have hlawn : ∀ n, (canonLaw msVecExample).map (fun (ω : ℕ → Z) (i : Fin n) ↦ ω i) =
      Measure.pi fun _ ↦ msVecExample :=
    fun n ↦ Measure.map_infinitePi_fin_eq_pi msVecExample n
  have hreg := indexRegular_msVecExample
  have hhess : ∀ v : E2, indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2)
      (fun _ _ => 2) θ0 v v = -‖v‖ ^ 2 := indexHess_msVecExample
  have hpd : ∀ v : E2, v ≠ 0 →
      indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2) (fun _ _ => 2) θ0 v v < 0 := by
    intro v hv
    rw [hhess, neg_lt_zero]
    exact pow_pos (norm_pos_iff.2 hv) 2
  have huniq : ∀ θ ∈ Θ, θ ≠ θ0 →
      ∫ z, msCritVec θ z ∂msVecExample < ∫ z, msCritVec θ0 z ∂msVecExample := by
    intro θ hθ hne
    rw [integral_msCritVec_msVecExample hθ,
      integral_msCritVec_msVecExample (mem_closedBall_self hη.le), sub_self, norm_zero]
    have : 0 < ‖θ - θ0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  let Q : Measure E2 := msVecExample.map fun z : Z => z.2.2
  have hx2m : Measurable (fun z : Z => z.2.2) := measurable_snd.comp measurable_snd
  have hMfun : (fun θ => ∫ z, msCritVec θ z ∂msVecExample) =
      fun θ => ∫ v, indexTail msVecSignedDensity v ⟪v, θ⟫ ∂Q := by
    funext θ
    rw [msCritVec_eq_indexCrit]
    exact integral_indexCrit_eq hasSignedIndexDensity_msVecExample hx2m hreg.measurable θ
  have hDM : ∀ θ ∈ ball θ0 2⁻¹,
      HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂msVecExample)
        (indexGrad Q msVecSignedDensity θ) θ := by
    intro θ hθ
    rw [hMfun]
    exact hasFDerivAt_integral_indexTail hreg hθ
  have hD2M : ∀ θ ∈ ball θ0 2⁻¹,
      HasFDerivAt (indexGrad Q msVecSignedDensity) (indexHess Q (fun _ _ => 2) θ) θ :=
    fun θ hθ => hasFDerivAt_indexGrad hreg hθ
  have hD2c : ContinuousAt (indexHess Q (fun _ _ => 2)) θ0 :=
    continuousAt_indexHess hreg hη (Eventually.of_forall fun _ => continuousAt_const)
  have hr := tendstoOuterProb_and_boundedOuterProb_msVec msVecExample
    hasMsCondDensity_msVecExample msVecDensity_nonneg msVecDensity_le_one
    integrable_norm_x2_msVecExample (isCompact_closedBall θ0 2⁻¹) hΘc hη hball
    hDM hD2M hD2c hpd huniq hX hlawn hhatΘ hnear
  exact ⟨hat, hhatm, hhatΘ, hnear, hr.1, hr.2⟩

/-- The actual two-feature model has a proper sixth moment; the proof uses
its actual pushforward category laws rather than a supplied moment conclusion. -/
theorem integrable_norm_x2_pow_six_msVecExample :
    Integrable (fun z : Bool × ℝ × E2 ↦ ‖z.2.2‖ ^ 6) msVecExample := by
  have hm : Measurable fun z : Bool × ℝ × E2 ↦ ‖z.2.2‖ ^ 6 :=
    (measurable_snd.comp measurable_snd).norm.pow_const 6
  have hi : ∀ j : Fin 2, Integrable (fun z : Bool × ℝ × E2 ↦ ‖z.2.2‖ ^ 6)
      (ermExample.map (msVecEmbed (msVecBasis j))) := fun j ↦
    (integrable_map_measure hm.aestronglyMeasurable
      (measurable_msVecEmbed _).aemeasurable).mpr (by
        simp only [Function.comp_def, msVecEmbed]
        exact integrable_const _)
  exact (hi 0).smul_measure_nnreal.add_measure (hi 1).smul_measure_nnreal

/-- The full weighted third absolute kernel moment in source Condition K(i)
is proper for the biweight derivative. -/
theorem integrable_biweightDeriv_weighted_third :
    Integrable (fun s : ℝ ↦ (1 + |s| ^ 3) * |biweightDeriv s|) := by
  have hc : Continuous (fun s : ℝ ↦ (1 + |s| ^ 3) * |biweightDeriv s|) := by
    exact (continuous_const.add (continuous_abs.pow 3)).mul continuous_biweightDeriv.abs
  have hs : HasCompactSupport (fun s : ℝ ↦ (1 + |s| ^ 3) * |biweightDeriv s|) :=
    hasCompactSupport_of_eq_zero_off_Icc fun s hs ↦ by
      rw [biweightDeriv_eq_zero hs, abs_zero, mul_zero]
  exact hc.integrable_of_hasCompactSupport hs

/-- The source signed moments and proper weighted third and square moments,
using the existing exact compact-support moment owners. -/
theorem biweight_source_kernel_moments :
    Integrable (fun s : ℝ ↦ (1 + |s| ^ 3) * |biweightDeriv s|) ∧
      Integrable (fun s : ℝ ↦ biweightDeriv s ^ 2) ∧
      (∫ s : ℝ, biweightDeriv s) = 0 ∧
      (∫ s : ℝ, s * biweightDeriv s) = -1 ∧
      (∫ s : ℝ, s ^ 2 * biweightDeriv s) = 0 :=
  ⟨integrable_biweightDeriv_weighted_third, integrable_biweightDeriv_sq,
    integral_biweightDeriv, integral_mul_biweightDeriv, integral_sq_mul_biweightDeriv⟩

/-- A concrete measurable extended global secant majorant satisfying proper
source K(iii) for the active biweight model. -/
theorem biweight_extended_secant :
    Measurable (fun s ↦ ENNReal.ofReal (biweightLip s)) ∧
      (∫⁻ s, ENNReal.ofReal (biweightLip s) ^ 2) ≠ ∞ ∧
      HasKernelSecantEnvelope biweightDeriv (fun s ↦ ENNReal.ofReal (biweightLip s)) := by
  have hp : ∀ s, 0 ≤ biweightLip s := fun s ↦ by dsimp only [biweightLip]; positivity
  refine ⟨continuous_biweightLip.measurable.ennreal_ofReal, ?_, ?_⟩
  · have hi := integrable_biweightLip_sq.hasFiniteIntegral.ne
    simpa only [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (hp _)] using hi
  · intro s t
    rw [← ENNReal.ofReal_mul (hp s)]
    exact ENNReal.ofReal_le_ofReal (abs_biweightDeriv_sub_le s t)

/-- A positive all-n version of the cube-root rate, equal to n^(1/3)
for positive integer n. It handles the empty empirical row without changing
any asymptotic sample-rate conclusion. -/
noncomputable def positiveCubeRootRate (n : ℕ) : ℝ := max 1 ((n : ℝ) ^ (1 / 3 : ℝ))

/-- Positivity of the repaired cube-root rate includes n=0. -/
theorem positiveCubeRootRate_pos (n : ℕ) : 0 < positiveCubeRootRate n :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

/-- The positive rate equals the usual cube-root rate for every positive n. -/
theorem positiveCubeRootRate_eq {n : ℕ} (hn : 1 ≤ n) :
    positiveCubeRootRate n = (n : ℝ) ^ (1 / 3 : ℝ) := by
  exact max_eq_right (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))

/-- Source n*h^3 divergence itself implies r*h divergence at the cube-root
rate. No stronger smoothing-bandwidth restriction is introduced. -/
theorem tendsto_positiveCubeRootRate_mul_of_nh3 {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n)
    (hnh : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n ^ 3) atTop atTop) :
    Tendsto (fun n ↦ positiveCubeRootRate n * h n) atTop atTop := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hnh
  apply tendsto_atTop_mono _ ht
  intro n
  change ((n : ℝ) * h n ^ 3) ^ (1 / 3 : ℝ) ≤ _
  rw [Real.mul_rpow (Nat.cast_nonneg n) (pow_nonneg (hh n).le 3)]
  have hp : (h n ^ 3) ^ (1 / 3 : ℝ) = h n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hh n).le]
    norm_num
  rw [hp]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hh n).le

/-- The active model's response mean; the conditional density truncates
its product to the actual index support [0,1]. -/
noncomputable def msVecSourceResponse (_v : E2) (t : ℝ) : ℝ := 2 * t - 1

/-- All boundary-product primitives for the actual nondegenerate source-rate
client are discharged under its OWN feature law. The density is discontinuous
at the support endpoints, which are away from the median boundary. -/
theorem msVecExample_boundary_product_conditions :
    let Q := msVecExample.map fun z : Bool × ℝ × E2 ↦ z.2.2
    HasSignedIndexDensity msVecExample (fun z ↦ boolSign z.1)
      (fun z ↦ z.2.1) (fun z ↦ z.2.2)
      (fun v t ↦ msVecSourceResponse v t * msVecDensity v t) ∧
      Measurable (Function.uncurry msVecSourceResponse) ∧
      (∀ v t, |msVecSourceResponse v t * msVecDensity v t| ≤ 1) ∧
      (∀ᵐ v ∂Q, msVecSourceResponse v (-⟪v, msVecTheta0⟫) = 0) ∧
      (∀ᵐ v ∂Q, HasDerivAt (msVecSourceResponse v) 2 (-⟪v, msVecTheta0⟫)) ∧
      (∀ᵐ v ∂Q, ContinuousAt (msVecDensity v) (-⟪v, msVecTheta0⟫)) ∧
      (∀ v t, |msVecSourceResponse v t - msVecSourceResponse v (-⟪v, msVecTheta0⟫)| ≤
        2 * |t + ⟪v, msVecTheta0⟫|) := by
  intro Q
  have he : (fun v t ↦ msVecSourceResponse v t * msVecDensity v t) =
      msVecSignedDensity := by
    funext v t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simp only [msVecSourceResponse, msVecDensity, msVecSignedDensity,
        indicator_of_mem ht, Pi.one_apply, mul_one]
    · simp only [msVecDensity, msVecSignedDensity, indicator_of_notMem ht, mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact hasSignedIndexDensity_msVecExample
  · dsimp only [msVecSourceResponse, Function.uncurry_def]
    fun_prop
  · intro v t
    rw [congrFun (congrFun he v) t]
    exact abs_msVecSignedDensity_le v t
  · filter_upwards [ae_map_x2_msVecExample] with v hv
    rcases hv with rfl | rfl <;> rw [inner_basis_msVecTheta0] <;>
      norm_num [msVecSourceResponse]
  · exact ae_of_all _ fun v ↦ by
      change HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 _
      simpa only [mul_one, id_eq] using
        ((hasDerivAt_id (-⟪v, msVecTheta0⟫)).const_mul 2).sub_const 1
  · filter_upwards [ae_map_x2_msVecExample] with v hv
    have ht : -⟪v, msVecTheta0⟫ = (2⁻¹ : ℝ) := by
      rcases hv with rfl | rfl <;> rw [inner_basis_msVecTheta0] <;> norm_num
    rw [ht]
    have hI : Ioo (0 : ℝ) 1 ∈ 𝓝 (2⁻¹ : ℝ) :=
      isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hI] with t ht
    simp [msVecDensity, indicator_of_mem (Ioo_subset_Icc_self ht)]
  · intro v t
    dsimp only [msVecSourceResponse]
    rw [show 2 * t - 1 - (2 * -⟪v, msVecTheta0⟫ - 1) =
      2 * (t + ⟪v, msVecTheta0⟫) by ring, abs_mul]
    norm_num

/-- The active model's ACTUAL boundary-product moment matrix is +I.
This pins the full bilinear form, not only its diagonal or a variance scalar. -/
theorem msVecExample_boundary_Hessian_eq :
    -indexHess (msVecExample.map fun z : Bool × ℝ × E2 ↦ z.2.2)
      (fun v (_ : ℝ) ↦ (2 : ℝ) * msVecDensity v (-⟪v, msVecTheta0⟫)) msVecTheta0 =
        (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) := by
  have he : indexHess (msVecExample.map fun z : Bool × ℝ × E2 ↦ z.2.2)
      (fun v (_ : ℝ) ↦ (2 : ℝ) * msVecDensity v (-⟪v, msVecTheta0⟫)) msVecTheta0 =
        indexHess (msVecExample.map fun z : Bool × ℝ × E2 ↦ z.2.2)
          (fun _ _ ↦ 2) msVecTheta0 := by
    unfold indexHess
    apply integral_congr_ae
    filter_upwards [ae_map_x2_msVecExample] with v hv
    have hf : msVecDensity v (-⟪v, msVecTheta0⟫) = 1 := by
      rcases hv with rfl | rfl <;> rw [inner_basis_msVecTheta0] <;>
        norm_num [msVecDensity, Set.indicator]
    rw [hf, mul_one]
  rw [he]
  ext u w
  simp only [_root_.neg_apply]
  rw [indexHess_apply indexRegular_msVecExample
    (mem_ball_self (by norm_num : (0 : ℝ) < 2⁻¹)),
    integral_map_x2_msVecExample (by fun_prop), innerSL_apply_apply]
  have hs := msVecBasis.sum_inner_mul_inner u w
  rw [Fin.sum_univ_two, ← real_inner_comm u (msVecBasis 0),
    ← real_inner_comm u (msVecBasis 1)] at hs
  nlinarith only [hs]

/-- A fully discharged source n*h^3 kernel-consistency client at h=(n+1)^(-1/4).
The estimator is an actual measurable original-sample near maximizer, and its
cube-root rate is DERIVED through the proved rate owner. The SAME empirical
biweight Hessian at that estimator converges in full operator norm to +I.
This nondegenerate finite-feature law is local IndexRegular, not global MS;
there is no supplied consistency/rate/entropy/moment/Gaussian premise.
CJN (2020), p. 2212, supplement Corollary MS and Lemma MS(i), pp. 15–18. -/
theorem exists_msVecExample_biweightQuarter_curvature :
    ∃ θhat : ℕ → (ℕ → Bool × ℝ × E2) → E2,
      (∀ n, Measurable (θhat n)) ∧
      (∀ n ω, θhat n ω ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (canonLaw msVecExample)
        {ω | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (θhat n ω) (ω i) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (ω i)}) atTop (𝓝 0)) ∧
      MEstimators.BoundedOuterProb (fun _ : ℕ ↦ canonLaw msVecExample)
        (fun n ω ↦ (n : ℝ) ^ (1 / 3 : ℝ) * ‖θhat n ω - msVecTheta0‖) ∧
      TendstoOuterProb (canonLaw msVecExample)
        (fun n ω ↦ msKernelHess biweightDeriv (biweightQuarterBandwidth n)
          (θhat n ω) (fun i : Fin n ↦ ω i)) atTop
            (fun _ ↦ (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)) := by
  obtain ⟨hat, hhatm, hhatΘ, hnear, hcons, hrate⟩ := exists_msVecExample_sample_nearMax_cubeRoot
  obtain ⟨hκ, hmm, hκB, hm0, hd, hfc, hinc⟩ := msVecExample_boundary_product_conditions
  obtain ⟨hGm, hG2, hsec⟩ := biweight_extended_secant
  have hrate' : MEstimators.BoundedOuterProb (fun _ : ℕ ↦ canonLaw msVecExample)
      (fun n ω ↦ positiveCubeRootRate n * ‖hat n ω - msVecTheta0‖) :=
    by
      intro e he
      obtain ⟨K, hK⟩ := hrate e he
      refine ⟨K, ?_⟩
      filter_upwards [hK, eventually_ge_atTop (1 : ℕ)] with n hn hp
      simpa only [positiveCubeRootRate_eq hp] using hn
  have hH := tendstoOuterProb_msKernelHess_of_source_rate
    hasMsCondDensity_msVecExample (by norm_num : (0 : ℝ) ≤ 1)
    (fun v t ↦ by rw [abs_of_nonneg (msVecDensity_nonneg v t)]; exact msVecDensity_le_one v t)
    integrable_norm_x2_pow_six_msVecExample hκ hmm measurable_msVecDensity measurable_const
    hκB (by norm_num : (0 : ℝ) ≤ 2) hm0 hd hfc (ae_of_all _ hinc)
    continuous_biweightDeriv.measurable integrable_biweightDeriv integrable_mul_biweightDeriv
    integrable_biweightDeriv_sq integral_mul_biweightDeriv hsec hGm hG2 msVecBasis
    biweightQuarterBandwidth_pos tendsto_biweightQuarterBandwidth positiveCubeRootRate_pos
    (tendsto_positiveCubeRootRate_mul_of_nh3 biweightQuarterBandwidth_pos
      tendsto_nat_mul_biweightQuarterBandwidth_pow_three)
    tendsto_nat_mul_biweightQuarterBandwidth_pow_three (fun i ↦ measurable_pi_apply i)
    (fun n ↦ Measure.map_infinitePi_fin_eq_pi msVecExample n) hrate'
  rw [msVecExample_boundary_Hessian_eq] at hH
  exact ⟨hat, hhatm, hhatΘ, hnear, hrate, hH⟩

/-- The active quarter-power bandwidth also fails the old pathwise
r*h^(5/2) divergence: that factor tends to zero even for the positive
cube-root rate. This separates proved source-rate coverage from the
older sufficient pathwise-remainder condition, with no optimality claim. -/
theorem tendsto_biweightQuarter_old_remainder_factor :
    Tendsto (fun n ↦ positiveCubeRootRate n *
      (biweightQuarterBandwidth n ^ 2 * Real.sqrt (biweightQuarterBandwidth n)))
        atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(7 / 24 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 24)).comp
      tendsto_nat_add_one_source
  apply squeeze_zero _ _ ht
  · intro n
    have hp := positiveCubeRootRate_pos n
    positivity
  · intro n
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hrate : positiveCubeRootRate n ≤ ((n : ℝ) + 1) ^ (1 / 3 : ℝ) := by
      apply max_le
      · exact Real.one_le_rpow (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by norm_num)
      · exact Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) (by norm_num)
    have hh : biweightQuarterBandwidth n ^ 2 * Real.sqrt (biweightQuarterBandwidth n) =
        ((n : ℝ) + 1) ^ (-(5 / 8 : ℝ)) := by
      rw [biweightQuarterBandwidth, ← Real.rpow_natCast, ← Real.rpow_mul hn.le,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
      norm_num
    rw [hh]
    calc
      _ ≤ ((n : ℝ) + 1) ^ (1 / 3 : ℝ) * ((n : ℝ) + 1) ^ (-(5 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_right hrate (Real.rpow_nonneg hn.le _)
      _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring

end EmpiricalProcess.CubeRoot
