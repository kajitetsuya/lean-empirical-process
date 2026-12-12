/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootKernelFeasibleSelections
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrap

/-!
# Actual quarter-bandwidth kernel reshaping

Cattaneo, Jansson and Nagasawa (2020), Theorem 1, display (10), p. 2210,
and Section 4.1, p. 2212. The sample estimator is the original measurable
near maximizer with derived cube-root rate. The empirical biweight Hessian
uses the positive bandwidth (n+1)^(-1/4) at THAT same estimator. NEW joint
bootstrap near maximizers optimize its actual reshape. No old bootstrap
selection or stronger-bandwidth consistency theorem is substituted.
This local IndexRegular finite-feature model is not global Condition MS,
CMS, Honoré–Kyriazidou identification or an AMSE optimality theorem.
-/

namespace EmpiricalProcess.CubeRoot

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The ACTUAL sample witness and quarter-bandwidth empirical Hessian are
retained while NEW jointly measurable bootstrap near maximizers are derived
for the SAME original criterion reshape. Proper curvature and rate are
reused from their proved source-rate owners, not supplied as assumptions.
CJN (2020), Theorem 1, p. 2210 and supplement Lemma MS(i), pp. 16–18. -/
theorem exists_msVecExample_biweightQuarter_bootstrap_inputs :
    ∃ (θhat : ℕ → (ℕ → Bool × ℝ × E2) → E2)
      (θt : ∀ n, (ℕ → Bool × ℝ × E2) → (Fin n → Fin n) → E2),
      (∀ n, Measurable (θhat n)) ∧
      (∀ n, Measurable (Function.uncurry (θt n))) ∧
      (∀ n ω, θhat n ω ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ n ω w, θt n ω w ∈ closedBall msVecTheta0 2⁻¹) ∧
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
            (fun _ ↦ (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)) ∧
      (∀ n, Measurable (fun ω ↦ msKernelHess biweightDeriv (biweightQuarterBandwidth n)
        (θhat n ω) (fun i : Fin n ↦ ω i))) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
        ((canonLaw msVecExample).prod (efronMeasure n)) {p | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
            (sampleMean (fun z θ ↦ msCritVec θ z) (fun i : Fin n ↦ p.1 i)) (θhat n p.1)
            (msKernelHess biweightDeriv (biweightQuarterBandwidth n) (θhat n p.1)
              (fun i : Fin n ↦ p.1 i)) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
            (sampleMean (fun z θ ↦ msCritVec θ z) (fun i : Fin n ↦ p.1 i)) (θhat n p.1)
            (msKernelHess biweightDeriv (biweightQuarterBandwidth n) (θhat n p.1)
              (fun i : Fin n ↦ p.1 i)) θ}) atTop (𝓝 0)) := by
  obtain ⟨hat, hhatm, hhatΘ, hnear, hrate, hH⟩ :=
    exists_msVecExample_biweightQuarter_curvature
  let H : ℕ → (ℕ → Bool × ℝ × E2) → E2 →L[ℝ] E2 →L[ℝ] ℝ := fun n ω ↦
    msKernelHess biweightDeriv (biweightQuarterBandwidth n) (hat n ω) (fun i : Fin n ↦ ω i)
  have hHm : ∀ n, Measurable (H n) := fun n ↦
    measurable_msKernelHess_comp (hhatm n) (fun i ↦ measurable_pi_apply (i : ℕ))
      continuous_biweightDeriv.measurable (biweightQuarterBandwidth n)
  obtain ⟨boot, hbootm, hbootΘ, hnearb⟩ :=
    exists_msVecExample_reshaped_bootstrap_nearMax hat hhatm hhatΘ H hHm
  exact ⟨hat, boot, hhatm, hbootm, hhatΘ, hbootΘ, hnear, hrate, hH, hHm, hnearb⟩

private theorem kernelQuarter_target_eq_inner :
    -indexHess (msVecExample.map fun z : Bool × ℝ × E2 ↦ z.2.2)
      (fun _ _ ↦ (2 : ℝ)) msVecTheta0 =
        (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) := by
  ext u w
  simp only [_root_.neg_apply]
  rw [indexHess_apply indexRegular_msVecExample
    (mem_ball_self (by norm_num : (0 : ℝ) < 2⁻¹)),
    integral_map_x2_msVecExample (by fun_prop), innerSL_apply_apply]
  have hs := msVecBasis.sum_inner_mul_inner u w
  rw [Fin.sum_univ_two, ← real_inner_comm u (msVecBasis 0),
    ← real_inner_comm u (msVecBasis 1)] at hs
  nlinarith only [hs]

/-- Fully feasible conditional display (10) at h_n=(n+1)^(-1/4).
The original actual sample near maximizer and SAME empirical Hessian from
the source-rate construction are held fixed across resamples. The bootstrap
near maximizer is NEW and jointly measurable; the actual Efron law, full GP
covariance and strict unique argmax are derived from proved model owners.
No Gaussian/rate/curvature/near-max conclusion is an assumed hypothesis.
This local IndexRegular model is not all of global MS, CMS or optimality.
CJN (2020), Theorem 1, display (10), p. 2210 and Section 4.1, p. 2212. -/
theorem condWeakConvOuterProb_msVecExample_bootstrap_argmax_biweightQuarter :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → E2 → ℝ) (sl : Ω' → E2)
      (θhat : ℕ → (ℕ → Bool × ℝ × E2) → E2)
      (θt : ∀ n, (ℕ → Bool × ℝ × E2) → (Fin n → Fin n) → E2),
      IsProbabilityMeasure P' ∧ (∀ s, Measurable fun ω => G0 ω s) ∧
      (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s)
        (fun s t => ∑ j : Fin 2, twoSidedBrownianCov 2⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫)
        P' ∧ Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
        G0 ω s - ‖s‖ ^ 2 / 2 < G0 ω (sl ω) - ‖sl ω‖ ^ 2 / 2) ∧
      (∀ n, Measurable (θhat n)) ∧ (∀ n, Measurable (Function.uncurry (θt n))) ∧
      (∀ n ω, θhat n ω ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ n ω w, θt n ω w ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => msVecExample)
        {ω | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (θhat n ω) (ω i) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (ω i)})
        atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
        ((Measure.infinitePi fun _ : ℕ => msVecExample).prod (efronMeasure n))
        {p | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
            (msKernelHess biweightDeriv (biweightQuarterBandwidth n) (θhat n p.1)
              fun i : Fin n => p.1 i) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
            (msKernelHess biweightDeriv (biweightQuarterBandwidth n) (θhat n p.1)
              fun i : Fin n => p.1 i) θ}) atTop (𝓝 0)) ∧
      TendstoOuterProb (canonLaw msVecExample)
        (fun n ω => msKernelHess biweightDeriv (biweightQuarterBandwidth n)
          (θhat n ω) (fun i : Fin n => ω i)) atTop
        (fun _ => (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)) ∧
      CondWeakConvOuterProb (Measure.infinitePi fun _ : ℕ => msVecExample)
        (fun n ω => (efronMeasure n).map fun w =>
          (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω w - θhat n ω)) atTop (P'.map sl) := by
  obtain ⟨Ω', _, P', G0, sl, hP', hG0m, hG0c, hG0, hslm, hsl⟩ := exists_msVecLimit
  set θ0 := msVecTheta0
  set Θ : Set E2 := closedBall θ0 2⁻¹
  set Z := Bool × ℝ × E2
  set μ : Measure (ℕ → Z) := Measure.infinitePi fun _ : ℕ => msVecExample
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
  have hΘc : Convex ℝ Θ := convex_closedBall θ0 2⁻¹
  have hball : ball θ0 2⁻¹ ⊆ Θ := ball_subset_closedBall
  have hX : ∀ i, Measurable fun ω : ℕ → Z => ω i := fun i => measurable_pi_apply i
  have hlawn : ∀ n, μ.map (fun (ω : ℕ → Z) (i : Fin n) => ω i) =
      Measure.pi fun _ => msVecExample :=
    fun n => Measure.map_infinitePi_fin_eq_pi msVecExample n
  obtain ⟨hat, boot, hθhatm, hθtm, hθhatΘ, hθtΘ, hnear, _, hHquarter, _, hnearb⟩ :=
    exists_msVecExample_biweightQuarter_bootstrap_inputs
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
  have hfc : ∀ᵐ z ∂msVecExample, ContinuousAt (msVecDensity z.2.2) (-⟪z.2.2, θ0⟫) := by
    have hS : MeasurableSet {z : Bool × ℝ × E2 | z.2.2 ∉ ({msVecBasis 0, msVecBasis 1} :
        Set E2)} :=
      ((measurableSet_insert.2 (measurableSet_singleton _)).compl).preimage
        (measurable_snd.comp measurable_snd)
    have hnull' : msVecExample {z : Bool × ℝ × E2 | z.2.2 ∉ ({msVecBasis 0, msVecBasis 1} :
        Set E2)} = 0 := by
      rw [msVecExample, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.map_apply (measurable_msVecEmbed _) hS,
        Measure.map_apply (measurable_msVecEmbed _) hS]
      have e : ∀ j : Fin 2, msVecEmbed (msVecBasis j) ⁻¹' {z : Bool × ℝ × E2 |
          z.2.2 ∉ ({msVecBasis 0, msVecBasis 1} : Set E2)} = ∅ := fun j => by
        ext w; fin_cases j <;> simp [msVecEmbed]
      rw [e, e]; simp
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) hnull'
    simp only [mem_ofPred_eq] at hz ⊢
    intro hmem
    apply hz
    have hval : -⟪z.2.2, θ0⟫ = 2⁻¹ := by
      rcases hmem with h | h <;> rw [h, inner_basis_msVecTheta0] <;> norm_num
    rw [hval]
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 (2⁻¹ : ℝ) := isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hIoo] with t ht
    simp [msVecDensity, indicator_of_mem (Ioo_subset_Icc_self ht)]
  have hcov : msCov msVecExample msVecDensity θ0 = fun s t =>
      ∑ j : Fin 2, twoSidedBrownianCov 2⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫ :=
    funext fun s => funext fun t => msCov_msVecExample s t
  have hsl' : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2) (fun _ _ => 2) θ0
        s s / 2 < G0 ω (sl ω) + indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2)
          (fun _ _ => 2) θ0 (sl ω) (sl ω) / 2 := by
    filter_upwards [hsl] with ω h s hs
    rw [hhess, hhess]
    have := h s hs
    linarith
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
  have hH : TendstoOuterProb μ
      (fun n ω ↦ msKernelHess biweightDeriv (biweightQuarterBandwidth n)
        (hat n ω) (fun i : Fin n ↦ ω i)) atTop
      (fun _ ↦ -indexHess Q (fun _ _ ↦ 2) θ0) := by
    rw [kernelQuarter_target_eq_inner]
    exact hHquarter
  have hBoot : CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun w =>
        (n : ℝ) ^ (1 / 3 : ℝ) • (boot n ω w - hat n ω)) atTop (P'.map sl) := by
    exact condWeakConvOuterProb_msVecBootstrap_argmax msVecExample
      hasMsCondDensity_msVecExample measurable_msVecDensity msVecDensity_nonneg
      msVecDensity_le_one integrable_norm_x2_msVecExample (isCompact_closedBall θ0 2⁻¹)
      hΘc hη hball hfc hDM hD2M hD2c hpd huniq hG0m hG0c (hcov ▸ hG0) hslm hsl'
      hX hlawn hθhatm hθhatΘ hnear hH hθtm hθtΘ hnearb
  exact ⟨Ω', inferInstance, P', G0, sl, hat, boot, hP', hG0m, hG0c, hG0, hslm, hsl,
    hθhatm, hθtm, hθhatΘ, hθtΘ, hnear, hnearb, hHquarter, hBoot⟩


end EmpiricalProcess.CubeRoot
