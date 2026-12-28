/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.AllLawEmpiricalEquicontinuity
import EmpiricalProcess.Statistics.AllLawRawNets
import EmpiricalProcess.Statistics.AllLawEnvelopeBound
import EmpiricalProcess.Statistics.UniformDonskerCanonical

/-!
# Uniform Donsker convergence from all-law uniform pre-Gaussianity

The remark of van der Vaart and Wellner (2023), p. 262, follows from the
given all-law Gaussian norm and intrinsic expected-modulus bounds, the
standing all-law uniform square-integrability condition (p. 260), and the
actual raw-local and global squared-PAIR P-measurability assumptions.

Dirac laws first force a global original-envelope bound. Full signed
Gaussian covariance comparison and completed paired Fubini derive empirical
equicontinuity; Sudakov and finite population-mean cells derive raw L2 nets.
The constructed tight limit laws are identified with the SAME GIVEN laws
using both tightness and all finite marginals. No entropy integral,
countable approximating class, supplied CLT or random-law selector occurs.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

private theorem compact_compl_of_lower {T : Type*} (ν : Measure (LInf T))
    [IsProbabilityMeasure ν]
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ν Kᶜ ≤ ENNReal.ofReal ε := by
  intro ε hε
  let a := min (ε / 2) (1 / 2 : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 / 2 := min_le_right _ _
  have haε : a ≤ ε := (min_le_left _ _).trans (by linarith)
  obtain ⟨K, hK, hνK⟩ := h a ha
  refine ⟨K, hK, ?_⟩
  calc
    ν Kᶜ = 1 - ν K := by
      rw [measure_compl hK.isClosed.measurableSet (measure_ne_top ν K), measure_univ]
    _ ≤ 1 - ENNReal.ofReal (1 - a) := tsub_le_tsub_left hνK 1
    _ = ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith : 0 ≤ 1 - a)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal haε

/-- The all-law uniform pre-Gaussian remark of van der Vaart and Wellner
(2023), p. 262, under the standing envelope condition on p. 260 and the
actual raw-L2-localized/global squared-PAIR P-measurability interfaces.
Uniform norm and intrinsic expected-modulus bounds of the GIVEN tight
full-covariance centered Gaussian laws imply uniform Donsker convergence
to those SAME laws. The actual empirical process, weak convergence,
uniform outer bounded-Lipschitz convergence and proper expectation-form
intrinsic conclusions are retained. No finite entropy integral or supplied
empirical equicontinuity, nets, CLT or original-class separant is assumed. -/
theorem uniformDonsker_of_allLawPreGaussian
    {G : Set (X → ℝ)} (hG : G.Nonempty) (hm : ∀ f ∈ G, Measurable f)
    {F : X → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hGF : ∀ f ∈ G, ∀ x, |f x| ≤ F x)
    (hSI : IsUniformlySqIntegrable (fun Q : ProbabilityMeasure X => (Q : Measure X)) F)
    (hLocal : ∀ P : ProbabilityMeasure X, ∀ δ : ℝ, 0 < δ →
      IsPMeasurableClass (P : Measure X) (closeDiffs (P : Measure X) G δ))
    (hSq : ∀ P : ProbabilityMeasure X, IsPMeasurableClass (P : Measure X)
      (image2 (fun f g x => (f x - g x) ^ 2) G G))
    (ν : ProbabilityMeasure X → Measure (LInf G))
    (hprob : ∀ Q, IsProbabilityMeasure (ν Q))
    (ht : ∀ Q (ε : ℝ), 0 < ε → ∃ K : Set (LInf G), IsCompact K ∧
      ν Q Kᶜ ≤ ENNReal.ofReal ε)
    (hν : ∀ Q k (c : Fin k → G), (ν Q).map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ); (Q : Measure X)]))
    {C : ℝ≥0∞} (hCt : C ≠ ⊤) (hC : ∀ Q, ∫⁻ z, ‖z‖ₑ ∂ν Q ≤ C)
    (hE : ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ Q,
      ∫⁻ z, lInfModulus (fun f g : G => centeredL2Dist (Q : Measure X)
        (f : X → ℝ) g) (ENNReal.ofReal r) z ∂ν Q ≤ ε) :
    ∃ hFi : ∀ Q : ProbabilityMeasure X, Integrable F (Q : Measure X),
      (∀ Q : ProbabilityMeasure X,
        WeakConv (fun n => Measure.pi fun _ : Fin n => (Q : Measure X))
        (fun _n y => empProcLInf (Q : Measure X) (hFi Q) hGF y) atTop (ν Q)) ∧
      (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
        ∀ Q : ProbabilityMeasure X,
        Integrable (fun z => (lInfModulus
          (fun f g : G => centeredL2Dist (Q : Measure X) (f : X → ℝ) g)
            (ENNReal.ofReal r) z).toReal) (ν Q) ∧
          ∫ z, (lInfModulus (fun f g : G => centeredL2Dist (Q : Measure X)
            (f : X → ℝ) g) (ENNReal.ofReal r) z).toReal ∂ν Q ≤ η) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ Q : ProbabilityMeasure X,
        Integrable (fun z : LInf G => ‖z‖) (ν Q) ∧
        ∫ z : LInf G, ‖z‖ ∂ν Q ≤ B) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ Q : ProbabilityMeasure X,
        outerBLDist (Measure.pi fun _ : Fin n => (Q : Measure X))
          (fun y => empProcLInf (Q : Measure X) (hFi Q) hGF y) (ν Q) ≤ ε := by
  obtain ⟨M₀, hM₀, hFM⟩ := exists_bound_of_all_law_uniformlySqIntegrable hFm hF0 hSI
  let M := M₀ + 1
  have hM : 0 < M := by dsimp [M]; linarith
  have hGM : ∀ f ∈ G, ∀ x, |f x| ≤ M := fun f hf x =>
    (hGF f hf x).trans ((hFM x).trans (by dsimp [M]; linarith))
  have hnet := exists_raw_l2_nets_of_allLaw
    (fun Q : ProbabilityMeasure X => (Q : Measure X)) hm hGM ν hν hCt hC
  have hmean := exists_uniform_empModulus_outerMean_of_allLaw
    hG hm hM hGM hLocal hSq ν hprob ht hν hCt hC hE
  have hAEC : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ Q : ProbabilityMeasure X,
        (Measure.pi fun _ : Fin n => (Q : Measure X))
          {y | ENNReal.ofReal x < empModulus (Q : Measure X) G δ y} ≤ η := by
    intro x hx η hη
    have hε : 0 < η * ENNReal.ofReal x :=
      ENNReal.mul_pos hη.ne' (ENNReal.ofReal_pos.2 hx).ne'
    obtain ⟨δ, hδ, he⟩ := hmean _ hε
    refine ⟨δ, hδ, he.mono fun n hn Q => ?_⟩
    calc
      _ ≤ outerLIntegral (Measure.pi fun _ : Fin n => (Q : Measure X))
          (empModulus (Q : Measure X) G δ) / ENNReal.ofReal x :=
        measure_lt_le_outerLIntegral_div _ _ (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top
      _ ≤ (η * ENNReal.ofReal x) / ENNReal.ofReal x := by gcongr; exact hn Q
      _ = η := ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hx).ne'
        ENNReal.ofReal_ne_top
  obtain ⟨hFi, L, hLprob, hLt, hLm, hw, hmod, hnorm, hBL⟩ :=
    exists_uniformDonsker_canonical_of_l2 hG hm hFm hF0 hGF hSI hnet hAEC
  let : ∀ Q, IsProbabilityMeasure (L Q) := hLprob
  let : ∀ Q, IsProbabilityMeasure (ν Q) := hprob
  have heq : L = ν := by
    funext Q
    exact measure_eq_of_map_coordVec_eq (compact_compl_of_lower _ (hLt Q)) (ht Q)
      (fun k c => (hLm Q k c).trans (hν Q k c).symm)
  rw [heq] at hw hmod hnorm hBL
  exact ⟨hFi, hw, hmod, hnorm, hBL⟩

end EmpiricalProcess
