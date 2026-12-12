/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniformPMeasurableModulus
import EmpiricalProcess.Statistics.UniformEntropyPopulationNets
import EmpiricalProcess.Statistics.UniformEntropyInsideCovering
import EmpiricalProcess.Statistics.UniformDonskerCanonical

/-!
# Uniform Donsker laws from genuine P-measurable uniform entropy

Theorem 2.8.3, van der Vaart and Wellner (2023), p. 262, is assembled
with its actual raw-L2-localized differences and global squared pairs.
The laws, original empirical processes, covariance marginals and uniform
bounded-Lipschitz convergence are constructed, not supplied. Proper norm
and intrinsic-modulus expectations are retained through the canonical
actual-pair transfer, and no pointwise approximating subclass is assumed.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
variable {X I : Type*} [MeasurableSpace X] {P : I → Measure X}
  [∀ i, IsProbabilityMeasure (P i)]

/-- Theorem 2.8.3 (van der Vaart and Wellner (2023), p. 262), in the
library outside-sup strict-packing entropy convention. All actual localized
difference and global squared-pair P-measurability inputs are explicit.
Original entropy derives uniform nets and uniform outer-probability
asymptotic equicontinuity. The resulting ORIGINAL empirical processes converge
to the constructed tight Brownian-bridge laws uniformly in bounded-Lipschitz
distance. Canonical expectation-form pre-Gaussianity includes proper
integrable norms and intrinsic expected moduli. Nonemptiness is a convenience. -/
theorem exists_uniformDonsker_of_pMeasurable_uniformEntropy
    {F : Set (X → ℝ)} (hFne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f)
    {G : X → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hFG : ∀ f ∈ F, ∀ x, |f x| ≤ G x) (hSI : IsUniformlySqIntegrable P G)
    (hLocal : ∀ i (δ : ℝ), 0 < δ → IsPMeasurableClass (P i) (closeDiffs (P i) F δ))
    (hSq : ∀ i, IsPMeasurableClass (P i) (image2 (fun f g x => (f x - g x) ^ 2) F F))
    (hJ : uniformEntropyIntegral F G 1 ≠ ⊤) :
    ∃ hGi : ∀ i, Integrable G (P i), ∃ ν : I → Measure (LInf F),
      (∀ i, IsProbabilityMeasure (ν i)) ∧
      (∀ i, ∀ a : ℝ, 0 < a → ∃ K : Set (LInf F), IsCompact K ∧
        ENNReal.ofReal (1 - a) ≤ ν i K) ∧
      (∀ i k (c : Fin k → F), (ν i).map (coordVec c) =
        multivariateGaussian 0 (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ); P i])) ∧
      (∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
        (fun _n y => empProcLInf (P i) (hGi i) hFG y) atTop (ν i)) ∧
      (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ i,
        Integrable (fun z => (lInfModulus
          (fun f g : F => centredL2Dist (P i) (f : X → ℝ) g) (ENNReal.ofReal r) z).toReal)
            (ν i) ∧ ∫ z, (lInfModulus
              (fun f g : F => centredL2Dist (P i) (f : X → ℝ) g)
                (ENNReal.ofReal r) z).toReal ∂ν i ≤ η) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ i, Integrable (fun z : LInf F => ‖z‖) (ν i) ∧
        ∫ z : LInf F, ‖z‖ ∂ν i ≤ C) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (hGi i) hFG y) (ν i) ≤ ε := by
  exact exists_uniformDonsker_canonical_of_l2 hFne hFm hGm hG0 hFG hSI
    (fun _r hr => exists_card_le_net_of_uniformEntropy_uniform hFne hFm hGm hG0 hFG hSI hJ hr)
    (fun x hx η hη => eventually_measure_empModulus_le_of_pMeasurable_uniformEntropy
      hFm hLocal hSq hGm hG0 hFG hSI
      (tendsto_uniformEntropyIntegral_zero_of_ne_top hGm hJ) (x := x) hx (η := η) hη)

/-- Theorem 2.8.3 (van der Vaart and Wellner (2023), p. 262), with the
source inside-sup sqrt(log N) open external covering integral (2.5.1), p. 192.
The actual raw-L2-localized and global squared-PAIR P-measurability assumptions
are retained. The source entropy bridge integrates its additive baseline only
on a finite interval. All target laws, original empirical weak convergence,
uniform bounded-Lipschitz convergence and proper expectation-form intrinsic
pre-Gaussianity are conclusions, without a supplied CLT or separant. -/
theorem exists_uniformDonsker_of_pMeasurable_sourceEntropy
    {F : Set (X → ℝ)} (hFne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f)
    {G : X → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hFG : ∀ f ∈ F, ∀ x, |f x| ≤ G x) (hSI : IsUniformlySqIntegrable P G)
    (hLocal : ∀ i (δ : ℝ), 0 < δ → IsPMeasurableClass (P i) (closeDiffs (P i) F δ))
    (hSq : ∀ i, IsPMeasurableClass (P i) (image2 (fun f g x => (f x - g x) ^ 2) F F))
    (hJ : sourceInsideCoveringEntropyIntegral F hFm G hGm ≠ ⊤) :
    ∃ hGi : ∀ i, Integrable G (P i), ∃ ν : I → Measure (LInf F),
      (∀ i, IsProbabilityMeasure (ν i)) ∧
      (∀ i, ∀ a : ℝ, 0 < a → ∃ K : Set (LInf F), IsCompact K ∧
        ENNReal.ofReal (1 - a) ≤ ν i K) ∧
      (∀ i k (c : Fin k → F), (ν i).map (coordVec c) =
        multivariateGaussian 0 (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ); P i])) ∧
      (∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
        (fun _n y => empProcLInf (P i) (hGi i) hFG y) atTop (ν i)) ∧
      (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ i,
        Integrable (fun z => (lInfModulus
          (fun f g : F => centredL2Dist (P i) (f : X → ℝ) g) (ENNReal.ofReal r) z).toReal)
            (ν i) ∧ ∫ z, (lInfModulus
              (fun f g : F => centredL2Dist (P i) (f : X → ℝ) g)
                (ENNReal.ofReal r) z).toReal ∂ν i ≤ η) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ i, Integrable (fun z : LInf F => ‖z‖) (ν i) ∧
        ∫ z : LInf F, ‖z‖ ∂ν i ≤ C) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (hGi i) hFG y) (ν i) ≤ ε := by
  exact exists_uniformDonsker_of_pMeasurable_uniformEntropy hFne hFm hGm hG0 hFG hSI
    hLocal hSq (uniformEntropyIntegral_ne_top_of_tendsto
      (tendsto_uniformEntropyIntegral_of_sourceInsideCovering F hFm hGm hJ) 1)

end EmpiricalProcess
