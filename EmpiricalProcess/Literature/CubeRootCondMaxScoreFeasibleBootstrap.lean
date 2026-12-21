/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootCondMaxScoreKernelHessian
import EmpiricalProcess.Literature.CubeRootCondMaxScoreBootstrapExample
import EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessianBootstrap

/-!
# Feasible kernel-curvature bootstrap for conditional maximum score

Cattaneo, Jansson and Nagasawa (2020), Theorem 1, display (10), p. 2210, and
Section 4.3, p. 2213, describe reshaped bootstrap inference for conditional maximum
score. Here both maximizers are measurable data-dependent near maximizers and the
curvature is the actual empirical derivative-kernel Hessian evaluated at the sample
estimator. The model has an independent localization coordinate and the verified
joint bandwidths `bₙ=(n+1)^{-1/2}`, `hₙ=n^{-1/16}`.
-/

namespace EmpiricalProcess.CubeRoot

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ZCMS" => (Bool × Bool × ℝ × E2) × ℝ
local notation "Bilin" => E2 →L[ℝ] E2 →L[ℝ] ℝ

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

private theorem cmsExample_curvature_identity :
    -indexHess (cmsExample.map (cmsX2 (E := E2) (F := ℝ))) (fun _ _ => (2⁻¹ : ℝ))
      msVecTheta0 = (4⁻¹ : ℝ) • innerSL ℝ := by
  let Q := cmsExample.map (cmsX2 (E := E2) (F := ℝ))
  let B : Bilin := indexHess Q (fun _ _ => (2⁻¹ : ℝ)) msVecTheta0
  have h4 : Integrable (fun z : ZCMS => ‖cmsX2 z‖ ^ 4) cmsExample :=
    integrable_norm_pmsX2_pow_four_pmsExample.comp_fst cmsWLaw
  have h2 : Integrable (fun z : ZCMS => ‖cmsX2 z‖ ^ 2) cmsExample := by
    apply (h4.add (integrable_const 1)).mono'
      (measurable_cmsX2.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖cmsX2 z‖ ^ 2 ≤ ‖cmsX2 z‖ ^ 4 + 1
    nlinarith [sq_nonneg (‖cmsX2 z‖ ^ 2 - 1)]
  have hQ2 : Integrable (fun v : E2 => ‖v‖ ^ 2) Q :=
    (integrable_map_measure (by fun_prop) measurable_cmsX2.aemeasurable).mpr h2
  have heval : ∀ s t : E2, B s t = -∫ v, (2⁻¹ : ℝ) * (⟪v, s⟫ * ⟪v, t⟫) ∂Q := fun s t =>
    indexHess_apply_of_bound (η := 1) (B' := 2⁻¹) one_pos measurable_const hQ2
      (ae_of_all _ fun _ _ _ => by norm_num) s t
  have hsym : ∀ s t : E2, B s t = B t s := by
    intro s t
    rw [heval, heval]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun v => by ring
  have hdiag : ∀ s : E2, B s s = -(4⁻¹ * ‖s‖ ^ 2) := indexHess_cmsExample
  have hpol : ∀ s t : E2, B s t = -(4⁻¹ * ⟪s, t⟫) := by
    intro s t
    have h := hdiag (s + t)
    simp only [map_add, add_apply] at h
    rw [hdiag s, hdiag t, hsym t s, norm_add_sq_real] at h
    nlinarith
  apply ContinuousLinearMap.ext
  intro s
  apply ContinuousLinearMap.ext
  intro t
  change -B s t = (4⁻¹ : ℝ) * ⟪s, t⟫
  rw [hpol]
  ring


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

/-- Feasible conditional bootstrap inference for `cmsExample`, with no hypotheses.
Both near maximizers use the empirical criteria, and the reshaping matrix is
`cmsKernelHess` at the measurable sample near maximizer. The theorem also supplies
its localized cube-root rate and convergence of the measurable empirical matrix
to `¼ I`, with `bₙ=(n+1)^{-1/2}` and `hₙ=n^{-1/16}`. The nondegenerate Gaussian
limit and its unique argmax are explicit. The matrix need not be positive definite
for each sample: compactness bounds the objective for the bootstrap selection.

This verifies Theorem 1, display (10), of Cattaneo, Jansson and Nagasawa (2020),
p. 2210, for a model with independent localization using the criterion of
Section 4.3, p. 2213. It uses
the sufficient joint bandwidths of `cmsExample_kernelHessian_joint_bandwidths`.
General varying signed-density bias and the paper's weaker bandwidth conditions
are not asserted. No literature proposition is assumed. -/
theorem condWeakConvOuterProb_cmsExample_bootstrap_argmax_kernelHess :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → E2 → ℝ) (sl : Ω' → E2)
      (θhat : ℕ → (ℕ → (Bool × Bool × ℝ × E2) × ℝ) → E2)
      (θt : ∀ n, (ℕ → (Bool × Bool × ℝ × E2) × ℝ) → (Fin n → Fin n) → E2),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s)
        (fun s t => ∑ j : Fin 2, twoSidedBrownianCov 16⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫)
        P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - 8⁻¹ * ‖s‖ ^ 2 < G0 ω (sl ω) - 8⁻¹ * ‖sl ω‖ ^ 2) ∧
      (∀ n, Measurable (θhat n)) ∧ (∀ n, Measurable (Function.uncurry (θt n))) ∧
      (∀ n ω, θhat n ω ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ n ω v, θt n ω v ∈ closedBall msVecTheta0 2⁻¹) ∧
      TendstoOuterProb (Measure.infinitePi fun _ : ℕ => cmsExample) θhat atTop
        (fun _ => msVecTheta0) ∧
      MEstimators.BoundedOuterProb (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => cmsExample)
        (fun n ω => ((n : ℝ) * cmsBandwidth n) ^ (1 / 3 : ℝ) * ‖θhat n ω - msVecTheta0‖) ∧
      (∀ n, Measurable (fun ω =>
        cmsKernelHess cmsExampleKernel (cmsBandwidth n) biweightDeriv
          (msExampleBandwidth n) (θhat n ω) (fun i : Fin n => ω i))) ∧
      TendstoOuterProb (Measure.infinitePi fun _ : ℕ => cmsExample)
        (fun n ω => cmsKernelHess cmsExampleKernel (cmsBandwidth n) biweightDeriv
          (msExampleBandwidth n) (θhat n ω) (fun i : Fin n => ω i)) atTop
        (fun _ => (4⁻¹ : ℝ) • innerSL ℝ) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => cmsExample)
        {ω | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          (n : ℝ)⁻¹ * ∑ i : Fin n, cmsCrit cmsExampleKernel (cmsBandwidth n) (θhat n ω) (ω i) +
            ε / (((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          (n : ℝ)⁻¹ * ∑ i : Fin n, cmsCrit cmsExampleKernel (cmsBandwidth n) θ (ω i)})
        atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
        ((Measure.infinitePi fun _ : ℕ => cmsExample).prod (efronMeasure n))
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
      CondWeakConvOuterProb (Measure.infinitePi fun _ : ℕ => cmsExample)
        (fun n ω => (efronMeasure n).map fun v =>
          ((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ) •
            (θt n ω v - θhat n ω)) atTop (P'.map sl) := by
  obtain ⟨Ω', _, P', G0, sl, hP', hG0m, hG0c, hG0, hslm, hsl⟩ :=
    exists_basisLimit 16⁻¹ 8⁻¹ (by norm_num) (by norm_num)
  set θ0 := msVecTheta0
  set Θ : Set E2 := closedBall θ0 2⁻¹
  set b := cmsBandwidth
  set κ := cmsExampleKernel
  set Z := (Bool × Bool × ℝ × E2) × ℝ
  set μ : Measure (ℕ → Z) := Measure.infinitePi fun _ : ℕ => cmsExample with hμdef
  set r : ℕ → ℝ := fun n => ((n : ℝ) * b n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ) with hrdef
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
  have hΘc : Convex ℝ Θ := convex_closedBall θ0 2⁻¹
  have hball : ball θ0 2⁻¹ ⊆ Θ := ball_subset_closedBall
  have hb := cmsBandwidth_pos
  have hb1 := cmsBandwidth_le_one
  have hfst : Measurable fun z : (Bool × Bool × ℝ × E2) × ℝ => z.1 := measurable_fst
  have hκm : Measurable κ := measurable_const.mul (measurable_one.indicator measurableSet_Icc)
  have hκ : ∀ u, |κ u| ≤ 2⁻¹ := fun u => by
    simp only [κ, cmsExampleKernel]
    by_cases h : u ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num
  have hK : ∀ n w, cmsKernel κ (b n) w = 2⁻¹ * (Icc (-b n) (b n)).indicator 1 w / b n :=
    fun n w => cmsKernel_eq (hb n) w
  have hKm' : ∀ n (c : ℝ), Measurable fun w : ℝ =>
      c * (Icc (-b n) (b n)).indicator (1 : ℝ → ℝ) w / b n :=
    fun n c => (measurable_const.mul (measurable_one.indicator measurableSet_Icc)).div_const _
  have hcrit : ∀ n θ z, cmsCrit κ (b n) θ z =
      pmsCrit θ z.1 * (2⁻¹ * (Icc (-b n) (b n)).indicator 1 z.2 / b n) := fun n θ z => by
    have e : indexPt (cmsX1 (E := E2) (F := ℝ)) cmsX2 z = indexPt pmsX1 pmsX2 z.1 := rfl
    rw [cmsCrit, pmsCrit, indexCrit_eq_mul_msCritVec, indexCrit_eq_mul_msCritVec, e, cmsWeight,
      hK]
    ring
  -- the population criterion
  have hM : ∀ n, ∀ θ ∈ Θ, ∫ z, cmsCrit κ (b n) θ z ∂cmsExample =
      16⁻¹ - 8⁻¹ * ‖θ - θ0‖ ^ 2 := by
    intro n θ hθ
    simp_rw [hcrit]
    rw [cmsExample, integral_prod_mul (f := fun z => pmsCrit θ z)
      (g := fun w => 2⁻¹ * (Icc (-b n) (b n)).indicator 1 w / b n),
      integral_pmsCrit_pmsExample hθ,
      integral_indicator_div_cmsWLaw (hb n) (hb1 n)]
    ring
  obtain ⟨-, -, -, -, hψc⟩ := pmsExample_conditions
  set M0 : E2 → ℝ := fun θ => 16⁻¹ - 8⁻¹ * ‖θ - θ0‖ ^ 2 with hM0
  set DM : E2 → E2 →L[ℝ] ℝ := fun θ => -(4⁻¹ : ℝ) • innerSL ℝ (θ - θ0) with hDMdef
  set D2 : E2 →L[ℝ] E2 →L[ℝ] ℝ := -(4⁻¹ : ℝ) • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) with hD2def
  have hform : ∀ θ : E2, HasFDerivAt M0 (DM θ) θ := by
    intro θ
    have h1 := (hasStrictFDerivAt_norm_sq (θ - θ0)).hasFDerivAt.comp θ
      ((hasFDerivAt_id θ).sub_const θ0)
    have h2 := (h1.const_mul (8⁻¹ : ℝ)).const_sub (16⁻¹ : ℝ)
    refine h2.congr_fderiv ?_
    ext h
    simp [hDMdef]
    ring
  have hDM : ∀ n, ∀ θ ∈ ball θ0 2⁻¹,
      HasFDerivAt (fun θ => ∫ z, cmsCrit κ (b n) θ z ∂cmsExample) (DM θ) θ := by
    intro n θ hθ
    refine (hform θ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hθ] with θ' hθ'
    exact hM n θ' (ball_subset_closedBall hθ')
  have hD2M : ∀ θ ∈ ball θ0 2⁻¹, HasFDerivAt DM D2 θ := by
    intro θ _
    have heq : DM = fun θ => -(4⁻¹ : ℝ) • ((innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) θ -
        innerSL ℝ θ0) := by
      funext θ; simp [hDMdef, map_sub]
    rw [heq]
    exact (((innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ).hasFDerivAt.sub_const _).const_smul
      (-(4⁻¹ : ℝ)))
  have hi : ∀ v : E2, D2 v v = -(4⁻¹ * ‖v‖ ^ 2) := fun v => by
    show -(4⁻¹ : ℝ) * ⟪v, v⟫ = _
    rw [real_inner_self_eq_norm_sq]; ring
  have hpd : ∀ h : E2, h ≠ 0 → D2 h h < 0 := by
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
  -- the densities
  have hdmap : cmsExample.map (indexPt cmsX1 cmsX2) = pmsExample.map (indexPt pmsX1 pmsX2) := by
    have e : indexPt (cmsX1 (E := E2) (F := ℝ)) cmsX2 = indexPt pmsX1 pmsX2 ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map (measurable_indexPt measurable_pmsX1 measurable_pmsX2) hfst,
      cmsExample, Measure.map_fst_prod, measure_univ, one_smul]
  have hd : HasMsCondDensity (cmsExample.map (indexPt cmsX1 cmsX2)) msVecDensity := by
    rw [hdmap]; exact hasMsCondDensity_pmsExample
  have hx2i : Integrable (fun z => ‖cmsX2 z‖) cmsExample :=
    integrable_norm_pmsX2_pmsExample.comp_fst cmsWLaw
  set ψn : ℕ → E2 → ℝ → ℝ := fun _ v t => 4⁻¹ * pmsExampleWeightDensity v t with hψndef
  set φn : ℕ → E2 → ℝ → ℝ := fun _ v t => 2⁻¹ * pmsExampleWeightDensity v t with hφndef
  have hdens : ∀ (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (v : (Bool × Bool × ℝ × E2) × ℝ → ℝ),
      (∀ z, v z ^ 2 = pmsY z.1 ^ 2 * (c * (Icc (-b n) (b n)).indicator 1 z.2 / b n)) →
      HasIndexWeightDensity cmsExample v cmsX1 cmsX2
        (fun v t => c * pmsExampleWeightDensity v t) := by
    intro n c hc v hv g hg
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
          ENNReal.ofReal (c * (Icc (-b n) (b n)).indicator 1 z.2 / b n) := by
      funext z
      have h0 : 0 ≤ c * (Icc (-b n) (b n)).indicator (1 : ℝ → ℝ) z.2 / b n := by
        have : 0 ≤ (Icc (-b n) (b n)).indicator (1 : ℝ → ℝ) z.2 :=
          indicator_nonneg (fun _ _ => by norm_num) _
        have := hb n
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
      (g := fun w => ENNReal.ofReal (c * (Icc (-b n) (b n)).indicator 1 w / b n))
      ((ENNReal.measurable_ofReal.comp (measurable_pmsY.pow_const 2)).mul
        (hg.comp hreg)).aemeasurable
      (ENNReal.measurable_ofReal.comp (hKm' n c)).aemeasurable,
      lintegral_indicator_div_cmsWLaw (hb n) (hb1 n) hc, ← cmsExample,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_comp_fst_cmsExample (g := fun x => ∫⁻ t, g (pmsX2 x, t) *
        ENNReal.ofReal (pmsExampleWeightDensity (pmsX2 x) t)) (hΨ.comp measurable_pmsX2), hpw]
    exact mul_comm _ _
  have hind2 : ∀ n w, ((Icc (-b n) (b n)).indicator (1 : ℝ → ℝ) w) ^ 2 =
      (Icc (-b n) (b n)).indicator (1 : ℝ → ℝ) w := fun n w => by
    by_cases h : w ∈ Icc (-b n) (b n)
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num
  have hind0 : ∀ n w, 0 ≤ (Icc (-b n) (b n)).indicator (1 : ℝ → ℝ) w := fun n w =>
    indicator_nonneg (fun _ _ => by norm_num) _
  have hsqw : ∀ n (z : (Bool × Bool × ℝ × E2) × ℝ), b n * cmsWeight κ (b n) z ^ 2 =
      pmsY z.1 ^ 2 * (4⁻¹ * (Icc (-b n) (b n)).indicator 1 z.2 / b n) := fun n z => by
    have hbn := (hb n).ne'
    rw [cmsWeight, hK, mul_pow, div_pow, mul_pow, hind2]
    field_simp
    ring
  have hψ : ∀ n, HasIndexWeightDensity cmsExample
      (fun z => Real.sqrt (b n ^ Module.finrank ℝ ℝ) * cmsWeight κ (b n) z) cmsX1 cmsX2
      (ψn n) := fun n => hdens n 4⁻¹ (by norm_num) _ fun z => by
    rw [Module.finrank_self, pow_one, mul_pow, Real.sq_sqrt (hb n).le, hsqw]
  have hφ : ∀ n, HasIndexWeightDensity cmsExample (fun z => Real.sqrt |cmsWeight κ (b n) z|)
      cmsX1 cmsX2 (φn n) := fun n => hdens n 2⁻¹ (by norm_num) _ fun z => by
    have hKn : 0 ≤ 2⁻¹ * (Icc (-b n) (b n)).indicator (1 : ℝ → ℝ) z.2 / b n := by
      have := hind0 n z.2; have := hb n; positivity
    rw [Real.sq_sqrt (abs_nonneg _), cmsWeight, hK, abs_mul, abs_of_nonneg hKn,
      ← pmsY_sq_eq_abs]
  have hψ0 : ∀ n v t, 0 ≤ ψn n v t := fun n v t =>
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (msVecDensity_nonneg v t))
  have hψB : ∀ n v t, ψn n v t ≤ 8⁻¹ := fun n v t => by
    have := msVecDensity_le_one v t
    simp only [hψndef, pmsExampleWeightDensity]
    nlinarith [msVecDensity_nonneg v t]
  have hφ0 : ∀ n v t, 0 ≤ φn n v t := fun n v t =>
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (msVecDensity_nonneg v t))
  have hφB : ∀ n v t, φn n v t ≤ 4⁻¹ := fun n v t => by
    have := msVecDensity_le_one v t
    simp only [hφndef, pmsExampleWeightDensity]
    nlinarith [msVecDensity_nonneg v t]
  have hψm : ∀ n, Measurable (Function.uncurry (ψn n)) := fun n =>
    measurable_const.mul measurable_pmsExampleWeightDensity
  have hmom0 : ∀ᶠ n in atTop,
      b n ^ Module.finrank ℝ ℝ * ∫ z, cmsWeight κ (b n) z ^ 2 ∂cmsExample ≤ 8⁻¹ :=
    Eventually.of_forall fun n => by
      rw [Module.finrank_self, pow_one, ← integral_const_mul]
      simp_rw [hsqw]
      rw [cmsExample, integral_prod_mul (f := fun z => pmsY z ^ 2)
        (g := fun w => 4⁻¹ * (Icc (-b n) (b n)).indicator 1 w / b n),
        integral_pmsY_sq_pmsExample, integral_indicator_div_cmsWLaw (hb n) (hb1 n)]
      norm_num
  -- continuity of the weighted density at the index
  set ψ : E2 → ℝ → ℝ := fun v t => 4⁻¹ * pmsExampleWeightDensity v t with hψdef
  have hψc' : ∀ᵐ z ∂cmsExample, ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ x,
      |x - -⟪cmsX2 z, θ0⟫| < ρ → |ψn n (cmsX2 z) x - ψ (cmsX2 z) (-⟪cmsX2 z, θ0⟫)| ≤ ε := by
    have h := (measurePreserving_fst (μ := pmsExample) (ν := cmsWLaw)).quasiMeasurePreserving.ae
      hψc
    filter_upwards [h] with z hz ε hε
    obtain ⟨ρ, hρ, hρg⟩ := Metric.continuousAt_iff.1 hz ε hε
    refine ⟨ρ, hρ, Eventually.of_forall fun n x hx => ?_⟩
    have := hρg (show dist x (-⟪pmsX2 z.1, θ0⟫) < ρ by rw [Real.dist_eq]; exact hx)
    rw [Real.dist_eq] at this
    simp only [hψndef, hψdef, cmsX2]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
    nlinarith [abs_nonneg (pmsExampleWeightDensity (pmsX2 z.1) x -
      pmsExampleWeightDensity (pmsX2 z.1) (-⟪pmsX2 z.1, θ0⟫))]
  -- the covariance kernel and the limit process
  have hcov : indexCov cmsExample cmsX2 ψ θ0 = fun s t =>
      ∑ j : Fin 2, twoSidedBrownianCov 16⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫ := by
    funext s t
    set Fc : Bool × Bool × ℝ × E2 → ℝ := fun x => 4⁻¹ *
        (pmsExampleWeightDensity (pmsX2 x) (-⟪pmsX2 x, θ0⟫) *
          twoSidedBrownianCov 1 ⟪pmsX2 x, s⟫ ⟪pmsX2 x, t⟫) with hFc
    have e : indexCov cmsExample cmsX2 ψ θ0 s t = ∫ z, Fc z.1 ∂cmsExample := by
      simp only [indexCov, hψdef, cmsX2, hFc, mul_assoc]
    rw [e, integral_comp_fst_cmsExample Fc, hFc, integral_const_mul]
    have h2 := indexCov_pmsExample s t
    rw [indexCov] at h2
    rw [h2]
    simp only [twoSidedBrownianCov, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsl' : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2 s s / 2 < G0 ω (sl ω) + D2 (sl ω) (sl ω) / 2 := by
    filter_upwards [hsl] with ω h s hs
    rw [hi, hi]
    have := h s hs
    linarith
  have hDM0 : DM θ0 = 0 := by simp [hDMdef]
  have hD1 : Tendsto (fun n : ℕ => ((n : ℝ) * b n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ) *
      ‖(fun _ : ℕ => DM) n θ0‖) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => by simp only [hDM0, norm_zero, mul_zero]
  have hG0' : IsCenteredGaussianProcess (fun s ω => G0 ω s) (indexCov cmsExample cmsX2 ψ θ0)
      P' := by
    rw [hcov]; exact hG0
  -- the data, the weights and the tilted criteria
  have hnull : ∀ θ : E2, cmsExample {z | cmsX1 z + ⟪cmsX2 z, θ⟫ = 0} = 0 :=
    measure_index_eq_zero measurable_cmsX1 measurable_cmsX2 hd msVecDensity_le_one
  have hX : ∀ i, Measurable fun ω : ℕ → Z => ω i := fun i => measurable_pi_apply i
  have hlawn : ∀ n, μ.map (fun (ω : ℕ → Z) (i : Fin n) => ω i) =
      Measure.pi fun _ => cmsExample :=
    fun n => Measure.map_infinitePi_fin_eq_pi cmsExample n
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
  have hnear := (tendsto_near_indexTilt_iff_indexCrit_seq_iid (μ := μ) (P := cmsExample)
    measurable_cmsX1 measurable_cmsX2 hW hr hrW hnull θ0 (Θ := Θ)
    (X := fun i (ω : ℕ → Z) => ω i) hX hlawn (θhat := θhat)).2 hnearT
  have hnearb := (tendsto_near_reshape_indexTilt_iff_indexCrit_seq (μ := μ) (P := cmsExample)
    measurable_cmsX1 measurable_cmsX2 hW hr hrW
    (fun c hc => tendsto_efronMeasure_exists_le_bootCount_of_log hr tendsto_log_div_cmsRate hc)
    hnull θ0 (Θ := Θ) (X := fun i (ω : ℕ → Z) => ω i) hX hlawn (θhat := θhat)
    (Ht := Ht) (θt := θt)).2 hnearbT
  -- The actual empirical near maximizer has the required localized cube-root rate.
  have hMeq : ∀ n θ, ∫ z, m n θ z ∂cmsExample = ∫ z, cmsCrit κ (b n) θ z ∂cmsExample :=
    fun n θ => integral_indexTiltCrit_eq measurable_cmsX1 measurable_cmsX2 hd
      msVecDensity_le_one θ0 θ
  have hDMm : ∀ n, ∀ θ ∈ ball θ0 2⁻¹,
      HasFDerivAt (fun θ => ∫ z, m n θ z ∂cmsExample) (DM θ) θ := by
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
        ∫ z, indexEnv (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 δ z ^ 2 ∂cmsExample ≤
          (2 * 8⁻¹ * ∫ z, ‖cmsX2 z‖ ∂cmsExample) * δ :=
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
  have hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => cmsExample)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal
        |(n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂cmsExample|) ≤
      ENNReal.ofReal (Cp * Real.sqrt ((∫ z, cmsWeight κ (b n) z ^ 2 ∂cmsExample) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn =>
      (hCp cmsExample _ (measurable_cmsWeight hκm _) (hW n) (by omega)).1 Θ hΘc _ hη hball⟩
  have hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < 2⁻¹ →
      outerLIntegral (Measure.pi fun _ : Fin n => cmsExample) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂cmsExample)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
      ENNReal.ofReal (Cp * Real.sqrt
        ((∫ z, indexEnv (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 δ z ^ 2 ∂cmsExample) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ hδ _ =>
      (hCp cmsExample _ (measurable_cmsWeight hκm _) (hW n) (by omega)).2 δ hδ⟩
  have hcoer : ∀ s : E2, 2 * (8⁻¹ : ℝ) * ‖s‖ ^ 2 ≤ (-D2) s s := by
    intro s
    simp only [neg_apply, hi]
    norm_num
  obtain ⟨hcons, hrate⟩ := tendstoOuterProb_and_boundedOuterProb_of_CRA_iid cmsExample hX hlawn
    hη hball hr hrq (Eventually.of_forall hq) (m := m) (M0 := M0)
    (fun ε hε => Eventually.of_forall fun n θ hθ => by
      rw [hMeq, hM n θ hθ, sub_self, abs_zero]; exact hε.le)
    (fun δ hδ => exists_gap_of_isCompact (isCompact_closedBall θ0 2⁻¹) hM0c.continuousOn
      huniq hδ)
    (DM := fun _ => DM) (D2M := fun _ _ => D2) (D2M0 := fun _ => D2) hDMm
    (fun _ θ hθ => hD2M θ hθ)
    (fun ε hε => Eventually.of_forall fun _ θ _ => by simpa using hε.le)
    continuousAt_const hD1 (by norm_num : (0 : ℝ) < 8⁻¹) hcoer hmax0 hmom0 hmax hmom
    hθhatΘ hnearT
  have hrate' : MEstimators.BoundedOuterProb (fun _ : ℕ => μ)
      (fun n ω => ((n : ℝ) * cmsBandwidth n) ^ (1 / 3 : ℝ) * ‖θhat n ω - msVecTheta0‖) := by
    simpa only [hrdef, Module.finrank_self, pow_one] using hrate
  have hH : TendstoOuterProb μ Ht atTop (fun _ => -D2) := by
    have h := tendstoOuterProb_cmsKernelHess_cmsExample_of_rate hX hlawn hrate'
    rw [cmsExample_curvature_identity] at h
    simpa only [hD2def, neg_smul, neg_neg] using h
  have hH' : TendstoOuterProb μ Ht atTop (fun _ => (4⁻¹ : ℝ) • innerSL ℝ) := by
    simpa only [hD2def, neg_smul, neg_neg] using hH
  refine ⟨Ω', inferInstance, P', G0, sl, θhat, θt, hP', hG0c, hG0, hslm, hsl, hθhatm,
    fun n => hgm n, hθhatΘ, fun n ω v => hgΘ n (ω, v), hcons, hrate', hHtm, hH',
    hnear, hnearb, ?_⟩
  exact condWeakConvOuterProb_cmsBootstrap_argmax (E := E2) (F := ℝ) cmsExample hκm hκ hb
    tendsto_log_div_cmsRate hmom0 hd
    msVecDensity_le_one hx2i hψ hψm hψ0 hψB hφ hφ0 hφB (isCompact_closedBall θ0 2⁻¹)
    hΘc hη hball hψc' (M0 := M0)
    (fun ε hε => Eventually.of_forall fun n θ hθ => by
      rw [hM n θ hθ, sub_self, abs_zero]; exact hε.le)
    (fun δ hδ => exists_gap_of_isCompact (isCompact_closedBall θ0 2⁻¹) hM0c.continuousOn
      huniq hδ)
    (DM := fun _ => DM) (D2M := fun _ _ => D2) (D2M0 := fun _ => D2) hDM
    (fun _ θ hθ => hD2M θ hθ)
    (fun ε hε => Eventually.of_forall fun _ θ _ => by
      simpa using hε.le) continuousAt_const
    hD1 hpd hG0m hG0c hG0' hslm hsl' hX hlawn hθhatm hθhatΘ hnear hH
    (θt := θt) (fun n => hgm n) (fun n ω v => hgΘ n (ω, v)) hnearb

end

end EmpiricalProcess.CubeRoot
