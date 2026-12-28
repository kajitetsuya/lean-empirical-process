/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniformDonskerCanonicalConsumers
import EmpiricalProcess.Donsker.UniformInPStdDev
import Mathlib.Order.Interval.Set.Infinite

/-!
# Infinite VC-class nonvacuity of the canonical expectation upgrade

The unit-level class of rational thresholds gives a nonzero infinite-class
application of Theorem 2.8.3 (van der Vaart and Wellner (2023), p. 262).
The constructed laws retain actual empirical weak and uniform BL convergence.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-- The rational unit-level class satisfies the canonical expectation-form
Theorem 2.8.3 (van der Vaart and Wellner (2023), p. 262), uniformly over
any family of probability laws on the real line. All envelope, entropy and
measurability hypotheses are discharged by the concrete class. -/
theorem exists_uniformDonsker_canonical_unitLevelClass {I : Type*}
    (P : I → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] :
    ∃ hGi : ∀ i, Integrable (fun _ : ℝ => (1 : ℝ)) (P i), ∃ ν : I → Measure (LInf unitLevelClass),
      (∀ i, IsProbabilityMeasure (ν i)) ∧
      (∀ i, ∀ a : ℝ, 0 < a → ∃ K : Set (LInf unitLevelClass), IsCompact K ∧
        ENNReal.ofReal (1 - a) ≤ ν i K) ∧
      (∀ i k (c : Fin k → unitLevelClass), (ν i).map (coordVec c) =
        multivariateGaussian 0 (Matrix.of fun j l => cov[(c j : ℝ → ℝ), (c l : ℝ → ℝ); P i])) ∧
      (∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
        (fun _n y => empProcLInf (P i) (hGi i)
          (fun _ hf x => abs_le_one_of_mem_unitLevelClass hf x) y) atTop (ν i)) ∧
      (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ i,
        Integrable (fun z => (lInfModulus
          (fun f g : unitLevelClass => centeredL2Dist (P i) (f : ℝ → ℝ) g)
            (ENNReal.ofReal r) z).toReal)
            (ν i) ∧ ∫ z, (lInfModulus
              (fun f g : unitLevelClass => centeredL2Dist (P i) (f : ℝ → ℝ) g)
                (ENNReal.ofReal r) z).toReal ∂ν i ≤ η) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ i, Integrable (fun z : LInf unitLevelClass => ‖z‖) (ν i) ∧
        ∫ z : LInf unitLevelClass, ‖z‖ ∂ν i ≤ C) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (hGi i)
            (fun _ hf x => abs_le_one_of_mem_unitLevelClass hf x) y) (ν i) ≤ ε := by
  exact exists_uniformDonsker_canonical_of_vc 2
    (Set.Nonempty.image _ (⟨0, le_rfl, zero_le_one⟩ : {q : ℚ | 0 ≤ q ∧ q ≤ 1}.Nonempty))
    (fun _ hf => measurable_of_mem_unitLevelClass hf) measurable_const (fun _ => zero_le_one)
    (fun _ hf x => abs_le_one_of_mem_unitLevelClass hf x) (isUniformlySqIntegrable_one P)
    unitLevelClass_countable card_le_two_of_shatters_unitLevelClass

/-- The concrete unit-level class used for Theorem 2.8.3 (van der Vaart and
Wellner (2023), p. 262) is genuinely infinite, since its values at one
recover the rational threshold parameters. -/
theorem unitLevelClass_infinite : unitLevelClass.Infinite := by
  change ((fun q : ℚ => levelIndicator id (q : ℝ)) '' Icc 0 1).Infinite
  apply (Icc_infinite (by norm_num : (0 : ℚ) < 1)).image
  intro q hq r hr he
  have hv := congrFun he 1
  have hq1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq.2
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr.2
  simp only [levelIndicator, id_eq, ite_eq_left hq1, ite_eq_left hr1] at hv
  exact_mod_cast hv

/-- Nonzero bridge variance in the infinite-class Theorem 2.8.3 application
(van der Vaart and Wellner (2023), p. 262): under the fair law on zero and
one, the threshold at one has variance one quarter. -/
theorem unitLevelClass_variance_uniformPair :
    ∃ f ∈ unitLevelClass, Var[f; uniformPairLaw 0 1] = 1 / 4 := by
  let f : ℝ → ℝ := levelIndicator id 1
  have hf : f ∈ unitLevelClass := ⟨1, by norm_num, by simp only [Rat.cast_one]; rfl⟩
  refine ⟨f, hf, ?_⟩
  rw [variance_uniformPairLaw 0 1 (measurable_of_mem_unitLevelClass hf)]
  norm_num [f, levelIndicator]

end EmpiricalProcess
