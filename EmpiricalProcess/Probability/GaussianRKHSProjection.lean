/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianSeriesRepresentation
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Covariance integrals and the intrinsic Gaussian RKHS ball

For a Gaussian law on a separable real Banach space, projecting an arbitrary scalar
`L2` coefficient onto the closed dual subspace preserves its second-moment integral
and decreases its norm. For a centered law this is its covariance integral.
Proper Bochner integrability follows from Fernique and
the existing `integrable_Lp_smul`; continuous duals separate the resulting vectors.

The intrinsic ball `rkhsUnitBall` uses a STRICT coefficient norm bound, as does the
open RKHS unit ball in van der Vaart and Wellner (2023), Appendix A.2, pp. 611–612.
No equality with a closed coefficient ball or equality of Gaussian laws is inferred.
-/

namespace EmpiricalProcess.GaussianSeries

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsGaussian μ]

/-- The closed dual subspace of scalar L2 is complete, so its orthogonal projection
is available without an additional completeness or projection hypothesis. -/
instance instCompleteSpaceDualClosure : CompleteSpace (dualClosure μ) := by
  unfold dualClosure
  infer_instance

/-- Projection onto the closed dual subspace preserves the proper covariance
integral. The proof tests the SAME vector-valued integrals against every dual. -/
theorem integral_smul_starProjection_dualClosure (f : Lp ℝ 2 μ) :
    (∫ x, ((dualClosure μ).starProjection f) x • x ∂μ) = ∫ x, f x • x ∂μ := by
  apply sub_eq_zero.mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro L
  rw [map_sub, apply_integral_Lp_smul, apply_integral_Lp_smul]
  have hL : StrongDual.toLp μ 2 L ∈ dualClosure μ :=
    Submodule.le_topologicalClosure _ ⟨L, rfl⟩
  have ho : ⟪StrongDual.toLp μ 2 L, f - (dualClosure μ).starProjection f⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero f _ hL
  rw [inner_sub_right] at ho
  linarith

omit [CompleteSpace E] [SecondCountableTopology E] [IsGaussian μ] in
/-- The coefficient reduction used for the intrinsic RKHS ball is norm-contracting;
in particular it preserves every strict positive coefficient-radius bound. -/
theorem norm_starProjection_dualClosure_le (f : Lp ℝ 2 μ) :
    ‖(dualClosure μ).starProjection f‖ ≤ ‖f‖ :=
  (dualClosure μ).norm_starProjection_apply_le f

/-- The existing intrinsic OPEN unit ball is the covariance image of ALL scalar
L2 coefficients of norm strictly less than one. Projection preserves that image. -/
theorem rkhsUnitBall_eq_integral_image :
    rkhsUnitBall μ = {y | ∃ f : Lp ℝ 2 μ, ‖f‖ < 1 ∧ ∫ x, f x • x ∂μ = y} := by
  ext y
  constructor
  · rintro ⟨f, _, hf, hy⟩
    exact ⟨f, hf, hy⟩
  · rintro ⟨f, hf, rfl⟩
    refine ⟨(dualClosure μ).starProjection f, Submodule.starProjection_apply_mem _ _,
      (norm_starProjection_dualClosure_le μ f).trans_lt hf, ?_⟩
    exact integral_smul_starProjection_dualClosure μ f

omit [CompleteSpace E] [SecondCountableTopology E] [BorelSpace E] [IsGaussian μ] in
/-- Coefficient scaling commutes with the vector integral, including its totalized
values. In Gaussian applications `integrable_Lp_smul` proves properness separately.
Canonical Lp representatives agree with scaling only almost surely. -/
theorem integral_smul_Lp_smul (c : ℝ) (f : Lp ℝ 2 μ) :
    (∫ x, (c • f) x • x ∂μ) = c • ∫ x, f x • x ∂μ := by
  calc
    (∫ x, (c • f) x • x ∂μ) = ∫ x, c • (f x • x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c f] with x hx
      rw [hx]
      simp only [Pi.smul_apply, smul_smul, smul_eq_mul]
    _ = c • ∫ x, f x • x ∂μ := integral_smul c _

/-- Every proper L2 covariance integral lies in an integer multiple of the intrinsic
OPEN ball. Integer enlargement avoids any closed/open or zero-radius identification. -/
theorem integral_Lp_smul_mem_iUnion_smul_rkhsUnitBall (f : Lp ℝ 2 μ) :
    (∫ x, f x • x ∂μ) ∈ ⋃ m : ℕ, (m : ℝ) • rkhsUnitBall μ := by
  let m : ℕ := ⌈‖f‖⌉₊ + 1
  have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
  have hfm : ‖f‖ < (m : ℝ) := by
    have hle := Nat.le_ceil ‖f‖
    dsimp [m]
    push_cast
    linarith
  have hf : ‖(m : ℝ)⁻¹ • f‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm]
    exact (inv_mul_lt_iff₀ hm).2 (by simpa using hfm)
  refine Set.mem_iUnion.2 ⟨m, ?_⟩
  refine Set.mem_smul_set.2 ⟨∫ x, ((m : ℝ)⁻¹ • f) x • x ∂μ, ?_, ?_⟩
  · rw [rkhsUnitBall_eq_integral_image]
    exact ⟨(m : ℝ)⁻¹ • f, hf, rfl⟩
  · rw [integral_smul_Lp_smul, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]

end EmpiricalProcess.GaussianSeries
