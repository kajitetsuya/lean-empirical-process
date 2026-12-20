/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.TrimmedMeanCovarianceLimit
import EmpiricalProcess.Statistics.KaplanMeierFG

/-!
# A nonzero double-surface covariance for the geometric trimmed mean

For the uniform law on `[-1/2,1/2]`, trimming level `1/4`, the actual Haar
surface measure on the one-dimensional unit sphere has mass one at each of
`1` and `-1`. The double-surface covariance reduces to four terms and
equals `a*b/8` for scalar tests `a,b`. The covariance consumer gives the
original empirical geometric trimmed mean its scalar `N(0,1/8)` limit.
This instantiates the derived covariance reduction of Example 3.10.35,
van der Vaart and Wellner (2023), p. 543.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

private noncomputable def uniformTrimSupport (u : Metric.sphere (0 : ℝ) 1) : Set ℝ :=
  trimHalfSpace (u : ℝ) (1 / 4)

private theorem uniformTrimSupport_pos :
    uniformTrimSupport trimExampleP = Iic (1 / 4 : ℝ) := by
  ext x
  simp [uniformTrimSupport, trimHalfSpace, trimExampleP]

private theorem uniformTrimSupport_neg :
    uniformTrimSupport trimExampleM = Ici (-(1 / 4) : ℝ) := by
  ext x
  simp only [uniformTrimSupport, trimHalfSpace, trimExampleM, mem_ofPred_eq,
    trimExample_inner, neg_one_mul, mem_Ici]
  constructor <;> intro h <;> linarith

private theorem uniformTrimSupport_cross :
    trimExampleMeasure.real
      (uniformTrimSupport trimExampleP ∩ uniformTrimSupport trimExampleM) = 1 / 2 := by
  rw [uniformTrimSupport_pos, uniformTrimSupport_neg]
  have he : Iic (1 / 4 : ℝ) ∩ Ici (-(1 / 4)) = Icc (-(1 / 4)) (1 / 4) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ici, mem_Icc, and_comm]
  rw [he, trimExampleMeasure, measureReal_restrict_apply measurableSet_Icc]
  have hs : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ Icc (-1 / 2) (1 / 2) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [inter_eq_left.2 hs, Real.volume_real_Icc]
  norm_num

private theorem uniformTrimSupport_inter (u v : Metric.sphere (0 : ℝ) 1) :
    trimExampleMeasure.real (trimHalfSpace (u : ℝ) (1 / 4) ∩
      trimHalfSpace (v : ℝ) (1 / 4)) =
      if u = v then 3 / 4 else 1 / 2 := by
  change trimExampleMeasure.real (uniformTrimSupport u ∩ uniformTrimSupport v) = _
  have hprob (t : Metric.sphere (0 : ℝ) 1) :
      trimExampleMeasure.real (uniformTrimSupport t) = 3 / 4 := by
    simpa only [halfSpaceProb, measureReal_def, uniformTrimSupport] using
      trimExample_halfSpaceProb_quarter t
  have hne : trimExampleP ≠ trimExampleM := by
    intro h
    have he := congrArg Subtype.val h
    norm_num [trimExampleP, trimExampleM] at he
  rcases trimExample_eq_or u with rfl | rfl <;>
    rcases trimExample_eq_or v with rfl | rfl
  · simp [hprob]
  · simp only [hne, ite_false]
    exact uniformTrimSupport_cross
  · simp only [Ne.symm hne, ite_false]
    rw [inter_comm]
    exact uniformTrimSupport_cross
  · simp [hprob]

/-- Explicit evaluation of the double-surface covariance in the uniform
geometric trimming example (p. 543). Both actual sphere directions are
integrated, giving `a*b/8` for ALL scalar linear tests. -/
theorem trimMeanCovariance_uniform (a b : ℝ) :
    trimMeanCovariance volume trimExampleMeasure (1 / 4) id (fun _ _ => 1) a b = a * b / 8 := by
  have hD : trimMeanDen volume (trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure)) = 1 / 2 := by
    rw [trimMeanDen_trimMap volume (by norm_num) trimExample_hyp.zero_mem, trimExample_region,
      Real.volume_real_Icc]
    norm_num
  have hR (u : Metric.sphere (0 : ℝ) 1) :
      trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure) u = 1 / 4 := by
    rw [trimMap_halfSpaceCdf_apply (by norm_num), trimExample_radius]
  have hd (u : Metric.sphere (0 : ℝ) 1) : ⟪(u : ℝ), (u : ℝ)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_coe_sphere, one_pow]
  unfold trimMeanCovariance
  dsimp only
  simp_rw [hD, trimExample_level, id_eq, hd, mul_one]
  simp_rw [uniformTrimSupport_inter]
  rw [trimExample_integral_toSphere]
  simp_rw [trimExample_integral_toSphere]
  have hT : trimMeanMap volume (trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure)) = 0 :=
    trimMeanExample_fun
  have hne : trimExampleP ≠ trimExampleM := by
    intro h
    have he := congrArg Subtype.val h
    norm_num [trimExampleP, trimExampleM] at he
  simp only [trimMeanWeight, hT, hR, Module.finrank_self, Nat.sub_self, pow_zero,
    sub_zero, smul_eq_mul, trimExample_inner]
  norm_num [trimExampleP, trimExampleM, hne, Ne.symm hne]
  ring

/-- The explicit double integral is strictly positive at the unit scalar
test. The independent influence-function variance `1/8` agrees with it. -/
theorem trimMeanCovariance_uniform_nonzero :
    0 < trimMeanCovariance volume trimExampleMeasure (1 / 4) id (fun _ _ => 1) 1 1 ∧
      Var[trimMeanInfl volume trimExampleMeasure (1 / 4) id (fun _ _ => 1);
        trimExampleMeasure] =
        trimMeanCovariance volume trimExampleMeasure (1 / 4) id (fun _ _ => 1) 1 1 := by
  rw [trimMeanCovariance_uniform, variance_trimExample_trimMeanInfl]
  norm_num

private theorem map_eval_gaussian_one {s : ℝ} (hs : 0 ≤ s) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
      (Matrix.of fun _ _ : Fin 1 => s)).map (fun z => z 0) =
        gaussianReal 0 s.toNNReal := by
  have he : (Matrix.of fun _ _ : Fin 1 => s) = Matrix.diagonal (fun _ : Fin 1 => s) := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp
  have hS : (Matrix.of fun _ _ : Fin 1 => s).PosSemidef := by
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun _ => hs)
  simpa only [PiLp.zero_apply, Matrix.of_apply] using
    (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
      hS (i := (0 : Fin 1))).map_eq

/-- The double-covariance consumer is fully instantiated on the actual
empirical geometric trimmed mean of the uniform law: its scalar limit is
`N(0,1/8)`, with the covariance obtained by the explicit double-sphere
calculation rather than supplied as a limit hypothesis (Example 3.10.35,
p. 543). -/
theorem weakConv_trimmedMean_uniform_doubleCovariance :
    WeakConv (fun _ : ℕ => canonLaw trimExampleMeasure)
      (fun n ω => Real.sqrt n •
        (trimmedMean volume (1 / 4) (empMeasureOr trimExampleMeasure n ω) -
          trimmedMean volume (1 / 4) trimExampleMeasure)) atTop
      (gaussianReal 0 (1 / 8 : ℝ).toNNReal) := by
  obtain ⟨L, _hL, _hinput, hmean, hgauss⟩ :=
    weakConv_trimmedMean_empirical_doubleCovariance volume trimExample_hyp
  let ν := L.map (trimMeanDeriv volume (trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure)) ∘
    trimDeriv (trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure)) id (fun _ _ => 1))
  have hv : ν.map (fun y : ℝ => WithLp.toLp 2 fun _ : Fin 1 => ⟪(1 : ℝ), y⟫) =
      multivariateGaussian 0 (Matrix.of fun _ _ : Fin 1 => (1 / 8 : ℝ)) := by
    simpa only [trimMeanCovariance_uniform, one_mul] using
      hgauss 1 (fun _ => (1 : ℝ))
  have hν : ν = gaussianReal 0 (1 / 8 : ℝ).toNNReal := by
    have he := congrArg (fun M : Measure (EuclideanSpace ℝ (Fin 1)) =>
      M.map (fun z => z 0)) hv
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at he
    have hcomp : ((fun z : EuclideanSpace ℝ (Fin 1) => z 0) ∘
        fun y : ℝ => WithLp.toLp 2 fun _ : Fin 1 => ⟪(1 : ℝ), y⟫) = id := by
      funext y
      change ⟪(1 : ℝ), y⟫ = y
      rw [trimExample_inner, one_mul]
    rw [hcomp, Measure.map_id] at he
    exact he.trans (map_eval_gaussian_one (by norm_num))
  change WeakConv _ _ _ ν at hmean
  rw [hν] at hmean
  exact hmean

end EmpiricalProcess
