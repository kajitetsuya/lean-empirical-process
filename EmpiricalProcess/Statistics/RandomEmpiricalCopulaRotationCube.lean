/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalCopulaRotationTail

/-!
# Rotation counterexample on the literal unit-cube test-function domain

The source class in Corollary 3.13.21 of van der Vaart and Wellner (2023), p. 583,
consists of functions on `[0,1]^2`. The functions here are restrictions of the
globally continuously differentiable transverse sine class. Population and empirical
marginal distribution vectors are lifted to the cube, including the empty sample.
Continuous coordinate pullback gives the failure of weak convergence for this literal
restricted test-function class.
-/

namespace EmpiricalProcess.RandomEmpirical

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-- The transverse sine test function restricted to the unit square. -/
noncomputable def copulaRotationSinCube (k : ℕ) (u : Fin 2 → Icc (0 : ℝ) 1) : ℝ :=
  copulaRotationSin k (fun j => (u j : ℝ))

private noncomputable def rotationMargCdfCube (P : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure P]
    (x : Fin 2 → ℝ) : Fin 2 → Icc (0 : ℝ) 1 :=
  fun j => ⟨margCdf P x j, measureReal_nonneg, measureReal_le_one⟩

private theorem margEmpCdf_mem_cube {n : ℕ} (y : Fin n → Fin 2 → ℝ) (x : Fin 2 → ℝ)
    (j : Fin 2) : margEmpCdf y x j ∈ Icc (0 : ℝ) 1 := by
  have he : margEmpCdf y x j = copulaAtomFrac (fun i : Fin n => fun _ : Fin 1 => y i j - x j) := by
    change (n : ℝ)⁻¹ * ∑ i, (Iic (x j)).indicator (1 : ℝ → ℝ) (y i j) =
      (n : ℝ)⁻¹ * ∑ i, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (y i j - x j)
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [indicator_apply, mem_Iic, Pi.one_apply, sub_nonpos]
  rw [he]
  exact copulaAtomFrac_mem_Icc _

private noncomputable def rotationMargEmpCdfCube {n : ℕ} (y : Fin n → Fin 2 → ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → Icc (0 : ℝ) 1 :=
  fun j => ⟨margEmpCdf y x j, margEmpCdf_mem_cube y x j⟩

/-- The literal cube-domain class is countable, pointwise measurable and has finite
uniform entropy integral. Every member is explicitly the restriction of its globally
continuously differentiable extension, whose derivative operator norm is at most one. -/
theorem copulaRotationSinCube_hypotheses :
    (range copulaRotationSinCube).Countable ∧
    IsPointwiseMeasurable (range copulaRotationSinCube) ∧
    uniformEntropyIntegral (range copulaRotationSinCube) (fun _ => 1) 1 ≠ ⊤ ∧
    (∀ k u, copulaRotationSinCube k u = copulaRotationSin k (fun j => (u j : ℝ))) ∧
    (∀ k u, HasFDerivAt (copulaRotationSin k) (copulaRotationSinFDeriv k u) u) ∧
    (∀ k, Continuous (copulaRotationSinFDeriv k)) ∧
    (∀ k u, ‖copulaRotationSinFDeriv k u‖ ≤ 1) := by
  have hEmb : Continuous (fun u : Fin 2 → Icc (0 : ℝ) 1 => fun j => (u j : ℝ)) :=
    continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)
  have hm : ∀ k, Measurable (copulaRotationSinCube k) := fun k =>
    (((Real.continuous_sin.comp (continuous_const.mul copulaRotationDiff.continuous)).div_const
      (2 * copulaRotationFrequency k)).comp hEmb).measurable
  have hpm : IsPointwiseMeasurable (range copulaRotationSinCube) := by
    refine ⟨?_, range copulaRotationSinCube, subset_rfl, countable_range _, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact hm k
    · intro f hf
      exact ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩
  have hJ : uniformEntropyIntegral (range copulaRotationSinCube) (fun _ => 1) 1 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (uniformEntropyIntegral_range_le_of_abs_le hm (fun k u => abs_copulaRotationSin_le k _) 1)
  exact ⟨countable_range _, hpm, hJ, fun _ _ => rfl, hasFDerivAt_copulaRotationSin,
    continuous_copulaRotationSinFDeriv, norm_copulaRotationSinFDeriv_le⟩

/-- The empirical copula indexed by the restricted cube-domain image class.
The centering integrates against the marginal transform of the rotation law,
which equals the true copula law. -/
noncomputable def copulaRotationCubeProc {Ω : Type*} (X : ℕ → Ω → Fin 2 → ℝ)
    (n : ℕ) (ω : Ω) : LInf (range copulaRotationSinCube) :=
  ⟨fun f => Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      f.1 (rotationMargEmpCdfCube (fun i : Fin n => X i ω) (X i ω)) -
        ∫ x, f.1 (rotationMargCdfCube copulaRotationLaw x) ∂copulaRotationLaw),
    memℓp_infty_iff.2 ⟨Real.sqrt n, by
      rintro _ ⟨f, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs]
      obtain ⟨k, hk⟩ := f.2
      rw [← hk]
      change |copulaRotationProc X n ω k| ≤ Real.sqrt n
      exact (copulaRotationProc_decay X n ω k).trans
        (div_le_self (Real.sqrt_nonneg _) (by
          have hk0 := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
          linarith))⟩⟩

/-- The literal unit-cube-domain test-function class yields no weak limit under
the rotation copula, whose coordinate marginals are uniform and continuous. -/
theorem not_weakConv_copulaRotationCubeProc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 2 → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hP : μ.map (X 0) = copulaRotationLaw)
    (ν : Measure (LInf (range copulaRotationSinCube))) [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => μ) (copulaRotationCubeProc X) atTop ν := by
  intro hW
  let φ : ℕ → range copulaRotationSinCube := fun k => ⟨copulaRotationSinCube k, mem_range_self k⟩
  have hm := hW.map (continuous_lInfPrecomp φ)
  have he : (fun n ω => lInfPrecomp φ (copulaRotationCubeProc X n ω)) =
      copulaRotationProc X := by
    funext n ω
    ext k
    rfl
  rw [he] at hm
  exact not_weakConv_copulaRotationProc hX hind hid hP (ν.map (lInfPrecomp φ)) hm

/-- **Corollary 3.13.21 fails under continuous marginal laws**, on its literal
unit-cube test-function domain. The law, countable smooth class, entropy bound,
canonical i.i.d. sample and empirical-copula estimator are all fixed explicitly. -/
theorem not_weakConv_copulaRotationCubeProc_canon
    (ν : Measure (LInf (range copulaRotationSinCube))) [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => canonLaw copulaRotationLaw)
      (copulaRotationCubeProc canonSample) atTop ν :=
  not_weakConv_copulaRotationCubeProc measurable_canonSample (iIndepFun_canonSample _)
    (identDistrib_canonSample _) (map_canonSample _ 0) ν

end EmpiricalProcess.RandomEmpirical
