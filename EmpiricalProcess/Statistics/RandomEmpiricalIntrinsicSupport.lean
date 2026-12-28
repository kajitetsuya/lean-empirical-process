/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianRKHSProjection
import EmpiricalProcess.Statistics.RandomEmpiricalGaussianSupport

/-!
# Intrinsic open RKHS balls carry Gaussian support

Problem 3.13.1 in van der Vaart and Wellner (2023), p. 583, with the OPEN RKHS ball
of Appendix A.2, pp. 611–612. A zero-mean Gaussian law on a separable Banach space
gives probability one to the union of the delta-enlargements of integer multiples
of its EXISTING intrinsic ball. The almost-sure conclusion holds simultaneously
for every positive delta. No desired support or ball identification is assumed.

The proof uses the already proved support of the second-moment dual range and the
strict all-L2 image of the intrinsic ball. Closed coefficient balls are never
identified with the open ball. Proper integrals and the SAME Gaussian law are kept.
-/

namespace EmpiricalProcess.GaussianIntrinsicSupport

open MeasureTheory ProbabilityTheory Filter Topology Set Metric GaussianSeries
open scoped ENNReal Pointwise RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

private theorem ae_forall_exists_mem_thickening_dualImage (μ : Measure E) [IsGaussian μ] :
    ∀ᵐ x ∂μ, ∀ δ : ℝ, 0 < δ →
      ∃ m : ℕ, x ∈ thickening δ ((m : ℝ) • rkhsUnitBall μ) := by
  filter_upwards [GaussianSupport.ae_mem_closure_range_integral_smul
    (IsGaussian.memLp_two_id (μ := μ))] with x hx δ hδ
  obtain ⟨_, ⟨L, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hx δ hδ
  let f : Lp ℝ 2 μ := StrongDual.toLp μ 2 L
  have he : (∫ y, f y • y ∂μ) = ∫ y, L y • y ∂μ := by
    apply integral_congr_ae
    have hf : (f : E → ℝ) =ᵐ[μ] L := by
      dsimp [f]
      rw [StrongDual.toLp_apply IsGaussian.memLp_two_id]
      exact MemLp.coeFn_toLp (IsGaussian.memLp_two_id.continuousLinearMap_comp L)
    filter_upwards [hf] with y hy
    rw [hy]
  obtain ⟨m, hm⟩ := mem_iUnion.1 (integral_Lp_smul_mem_iUnion_smul_rkhsUnitBall μ f)
  rw [he] at hm
  exact ⟨m, mem_thickening_iff.2 ⟨_, hm, hd⟩⟩

/-- Literal Problem 3.13.1: for the SAME zero-mean Gaussian law, almost every point
lies, for ALL positive delta simultaneously, near some integer intrinsic OPEN ball. -/
theorem ae_forall_exists_mem_thickening_rkhsUnitBall (μ : Measure E) [IsGaussian μ]
    (hmean : ∫ x, x ∂μ = 0) :
    ∀ᵐ x ∂μ, ∀ δ : ℝ, 0 < δ →
      ∃ m : ℕ, x ∈ thickening δ ((m : ℝ) • rkhsUnitBall μ) := by
  simpa only [centered_eq_self μ hmean] using
    ae_forall_exists_mem_thickening_dualImage (centered μ)

/-- The full-measure intrinsic OPEN-ball union in Problem 3.13.1. The union is Borel
because each thickening is open, regardless of measurability of the original ball. -/
theorem measure_iUnion_thickening_rkhsUnitBall (μ : Measure E) [IsGaussian μ]
    (hmean : ∫ x, x ∂μ = 0) {δ : ℝ} (hδ : 0 < δ) :
    μ (⋃ m : ℕ, thickening δ ((m : ℝ) • rkhsUnitBall μ)) = 1 := by
  rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion fun m =>
    isOpen_thickening.measurableSet)]
  refine measure_mono_null (fun x hx => ?_)
    (ae_iff.1 (ae_forall_exists_mem_thickening_rkhsUnitBall μ hmean))
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hx
  simp only [mem_ofPred_eq, not_forall, not_exists]
  exact ⟨δ, hδ, hx⟩

/-- The SAME-law intrinsic support statement for a measurable Gaussian random
element on any probability space. Only measurable/null pullback is used. -/
theorem ae_forall_exists_mem_thickening_rkhsUnitBall_of_map_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} (hX : Measurable X) {μ : Measure E} [IsGaussian μ]
    (hlaw : P.map X = μ) (hmean : ∫ x, x ∂μ = 0) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
      ∃ m : ℕ, X ω ∈ thickening δ ((m : ℝ) • rkhsUnitBall μ) := by
  have h : ∀ᵐ y ∂P.map X, ∀ δ : ℝ, 0 < δ →
      ∃ m : ℕ, y ∈ thickening δ ((m : ℝ) • rkhsUnitBall μ) := by
    rw [hlaw]
    exact ae_forall_exists_mem_thickening_rkhsUnitBall μ hmean
  exact ae_of_ae_map hX.aemeasurable h

private theorem integral_inlGaussian :
    (∫ x : ℝ × ℝ, x ∂GaussianSupport.inlGaussian) = 0 := by
  rw [GaussianSupport.inlGaussian, integral_map (by fun_prop) (by fun_prop)]
  rw [(ContinuousLinearMap.inl ℝ ℝ ℝ).integral_comp_comm
    (IsGaussian.integrable_fun_id (μ := gaussianReal 0 1))]
  simp only [integral_id_gaussianReal, map_zero]

private theorem ae_snd_inlGaussian :
    ∀ᵐ x ∂GaussianSupport.inlGaussian, x.2 = 0 := by
  rw [GaussianSupport.inlGaussian, ae_map_iff
    (ContinuousLinearMap.inl ℝ ℝ ℝ).continuous.aemeasurable
    (measurableSet_eq_fun measurable_snd measurable_const)]
  exact ae_of_all _ fun x => rfl

private theorem integral_fst_sq_inlGaussian :
    (∫ x : ℝ × ℝ, x.1 ^ 2 ∂GaussianSupport.inlGaussian) = 1 := by
  rw [GaussianSupport.inlGaussian, integral_map (by fun_prop) (by fun_prop)]
  change (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1
  have hv := variance_of_integral_eq_zero (μ := gaussianReal 0 1)
    (X := fun x : ℝ => x) measurable_id.aemeasurable integral_id_gaussianReal
  rw [variance_fun_id_gaussianReal] at hv
  simpa using hv.symm

private noncomputable def firstCoordinateLp : Lp ℝ 2 GaussianSupport.inlGaussian :=
  StrongDual.toLp GaussianSupport.inlGaussian 2 (ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem norm_firstCoordinateLp : ‖firstCoordinateLp‖ = 1 := by
  have hn : ‖firstCoordinateLp‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold firstCoordinateLp
    rw [inner_toLp]
    change (∫ x : ℝ × ℝ, x.1 * x.1 ∂GaussianSupport.inlGaussian) = 1
    simpa only [sq] using integral_fst_sq_inlGaussian
  nlinarith [norm_nonneg firstCoordinateLp]

private theorem snd_integral_Lp_smul_inl (f : Lp ℝ 2 GaussianSupport.inlGaussian) :
    (∫ x, f x • x ∂GaussianSupport.inlGaussian).2 = 0 := by
  have he := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm (integrable_Lp_smul f)
  have hz : (∫ x, f x * x.2 ∂GaussianSupport.inlGaussian) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_snd_inlGaussian] with x hx
    simp only [hx, mul_zero, Pi.zero_apply]
  have he' : (∫ x, f x • x ∂GaussianSupport.inlGaussian).2 =
      ∫ x, f x * x.2 ∂GaussianSupport.inlGaussian := by
    simpa only [ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_eq_mul] using he.symm
  exact he'.trans hz

private theorem integral_firstCoordinateLp :
    (∫ x, firstCoordinateLp x • x ∂GaussianSupport.inlGaussian) = (1, 0) := by
  apply Prod.ext
  · have he := apply_integral_Lp_smul firstCoordinateLp (ContinuousLinearMap.fst ℝ ℝ ℝ)
    change (∫ x, firstCoordinateLp x • x ∂GaussianSupport.inlGaussian).1 =
      ⟪firstCoordinateLp, firstCoordinateLp⟫ at he
    rw [he, real_inner_self_eq_norm_sq, norm_firstCoordinateLp, one_pow]
  · exact snd_integral_Lp_smul_inl firstCoordinateLp

/-- For the ACTUAL law of (Z,0), the intrinsic open RKHS unit ball is exactly the
open unit segment on the first axis. The endpoint and null direction are retained. -/
theorem rkhsUnitBall_inlGaussian :
    rkhsUnitBall GaussianSupport.inlGaussian = {y : ℝ × ℝ | y.2 = 0 ∧ |y.1| < 1} := by
  rw [rkhsUnitBall_eq_integral_image]
  ext y
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨snd_integral_Lp_smul_inl f, ?_⟩
    have he := apply_integral_Lp_smul f (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have hcs := abs_real_inner_le_norm firstCoordinateLp f
    change (∫ x, f x • x ∂GaussianSupport.inlGaussian).1 = ⟪firstCoordinateLp, f⟫ at he
    rw [← he, norm_firstCoordinateLp, one_mul] at hcs
    exact hcs.trans_lt hf
  · rintro ⟨hy, ha⟩
    refine ⟨y.1 • firstCoordinateLp, ?_, ?_⟩
    · simpa only [norm_smul, Real.norm_eq_abs, norm_firstCoordinateLp, mul_one] using ha
    · rw [integral_smul_Lp_smul, integral_firstCoordinateLp]
      apply Prod.ext <;> simp [hy]

/-- A genuinely nonzero vector belongs to the actual OPEN RKHS ball. -/
theorem half_mem_rkhsUnitBall_inlGaussian :
    ((1 / 2 : ℝ), (0 : ℝ)) ∈ rkhsUnitBall GaussianSupport.inlGaussian ∧
      ((1 / 2 : ℝ), (0 : ℝ)) ≠ 0 := by
  rw [rkhsUnitBall_inlGaussian]
  norm_num

/-- The positive unit endpoint is EXCLUDED; a closed coefficient ball would include
it. This pins the strict ball convention on the same nonzero Gaussian model. -/
theorem unit_not_mem_rkhsUnitBall_inlGaussian :
    ((1 : ℝ), (0 : ℝ)) ∉ rkhsUnitBall GaussianSupport.inlGaussian := by
  rw [rkhsUnitBall_inlGaussian]
  norm_num

/-- The NEW intrinsic-ball support frontend applies to the actual law of (Z,0),
with Gaussianity, proper moments and zero mean all discharged. -/
theorem measure_iUnion_thickening_rkhsUnitBall_inlGaussian {δ : ℝ} (hδ : 0 < δ) :
    GaussianSupport.inlGaussian
      (⋃ m : ℕ, thickening δ ((m : ℝ) • rkhsUnitBall GaussianSupport.inlGaussian)) = 1 :=
  measure_iUnion_thickening_rkhsUnitBall GaussianSupport.inlGaussian integral_inlGaussian hδ

/-- The intrinsic support statement is not a tautology about the whole ambient
space: (0,2) lies outside every radius-one thickening of its integer RKHS balls. -/
theorem not_mem_iUnion_thickening_rkhsUnitBall_inlGaussian :
    ((0 : ℝ), (2 : ℝ)) ∉ ⋃ m : ℕ,
      thickening 1 ((m : ℝ) • rkhsUnitBall GaussianSupport.inlGaussian) := by
  simp only [mem_iUnion, not_exists]
  intro m hm
  obtain ⟨y, hy, hd⟩ := mem_thickening_iff.1 hm
  obtain ⟨z, hz, rfl⟩ := mem_smul_set.1 hy
  have hz0 : z.2 = 0 := by
    rw [rkhsUnitBall_inlGaussian] at hz
    exact hz.1
  have hle : dist ((0 : ℝ), (2 : ℝ)).2 ((m : ℝ) • z).2 ≤
      dist ((0 : ℝ), (2 : ℝ)) ((m : ℝ) • z) := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  simp only [Prod.smul_snd, smul_eq_mul, hz0, mul_zero, Real.dist_eq] at hle
  norm_num at hle
  linarith

end EmpiricalProcess.GaussianIntrinsicSupport
