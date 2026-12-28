/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniformDonskerCanonical

/-!
# Canonical expectations in VC and bracketing Donsker constructions

These active forms of Theorems 2.8.3 and 2.8.4 (van der Vaart and Wellner
(2023), pp. 262–263) retain the constructed laws and actual weak and uniform
bounded-Lipschitz convergence. The new conclusion uses centered canonical
metrics and proper expected moduli and norms. The VC branch is countable;
the bracketing branch uses the library's strict sqrt(1+log N) convention.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {X I : Type*} [MeasurableSpace X] {P : I → Measure X}
    [∀ i, IsProbabilityMeasure (P i)]

/-- Countable VC-subgraph case of Theorem 2.8.3 (van der Vaart and Wellner
(2023), p. 262), with intrinsic expected moduli and integrable norms whose
expectations are uniformly bounded, added to the actual weak/BL conclusions.
Countability is retained; general P-measurable classes are separate. -/
theorem exists_uniformDonsker_canonical_of_vc (V : ℕ) {F : Set (X → ℝ)}
    (hFne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f) {G : X → ℝ}
    (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hFG : ∀ f ∈ F, ∀ x, |f x| ≤ G x)
    (hSI : IsUniformlySqIntegrable P G)
    (hFc : F.Countable)
    (hV : ∀ s : Finset (X × ℝ), Shatters (subgraph '' F) s → s.card ≤ V) :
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
          (fun f g : F => centeredL2Dist (P i) (f : X → ℝ) g) (ENNReal.ofReal r) z).toReal)
            (ν i) ∧ ∫ z, (lInfModulus
              (fun f g : F => centeredL2Dist (P i) (f : X → ℝ) g)
                (ENNReal.ofReal r) z).toReal ∂ν i ≤ η) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ i, Integrable (fun z : LInf F => ‖z‖) (ν i) ∧
        ∫ z : LInf F, ‖z‖ ∂ν i ≤ C) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (hGi i) hFG y) (ν i) ≤ ε := by
  obtain ⟨B, hB0, hB⟩ := hSI.exists_integral_sq_le hGm hG0
  exact exists_uniformDonsker_canonical_of_l2 hFne hFm hGm hG0 hFG hSI
    (fun r hr => exists_card_le_net_of_vc_uniform V hFm hGm hG0 hFG hV
      (fun i => (hB i).1) hB0 (fun i => (hB i).2) hr)
    (fun x hx η hη => eventually_measure_empModulus_le_of_vc_uniform V hFc hFm
      hGm hG0 hFG hV hSI hx hη)

/-- Bracketing case of Theorem 2.8.4 (van der Vaart and Wellner (2023),
p. 263), with intrinsic expected moduli and integrable norms whose
expectations are uniformly bounded. Uniformly shrinking library bracketing integrals are used;
actual empirical weak and uniform BL convergence retain the same laws. -/
theorem exists_uniformDonsker_canonical_of_l2Bracketing {F : Set (X → ℝ)}
    (hFne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f) {G : X → ℝ}
    (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hFG : ∀ f ∈ F, ∀ x, |f x| ≤ G x)
    (hSI : IsUniformlySqIntegrable P G)
    (hJ : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ i,
      l2BracketingIntegral (P i) δ F ≤ ENNReal.ofReal ε) :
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
          (fun f g : F => centeredL2Dist (P i) (f : X → ℝ) g) (ENNReal.ofReal r) z).toReal)
            (ν i) ∧ ∫ z, (lInfModulus
              (fun f g : F => centeredL2Dist (P i) (f : X → ℝ) g)
                (ENNReal.ofReal r) z).toReal ∂ν i ≤ η) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ i, Integrable (fun z : LInf F => ‖z‖) (ν i) ∧
        ∫ z : LInf F, ‖z‖ ∂ν i ≤ C) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (hGi i) hFG y) (ν i) ≤ ε := by
  obtain ⟨δ, hδ, hJδ⟩ := hJ 1 one_pos
  exact exists_uniformDonsker_canonical_of_l2 hFne hFm hGm hG0 hFG hSI
    (fun r hr => exists_card_le_net_of_l2Bracketing_uniform hFm hδ hJδ hr)
    (fun x hx η hη => eventually_measure_empModulus_le_of_l2Bracketing_uniform
      hFm hGm hG0 hFG hSI hJ hx hη)

end EmpiricalProcess
