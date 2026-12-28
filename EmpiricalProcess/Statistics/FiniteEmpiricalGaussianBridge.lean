/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.LipschitzGaussianization
import EmpiricalProcess.Weak.UlamTight

/-!
# The Gaussian bridge at a fixed empirical law

For each FIXED sample the centered Gaussian multiplier process is a
continuous finite-dimensional map into the original LInf class. Its FULL
covariance is the empirical Brownian-bridge covariance. Both tight laws and
all finite-dimensional marginals identify it with any given empirical-law
bridge, as needed for the all-law remark of van der Vaart and Wellner
(2023), p. 262. No sample-measurable selection of bridge laws is assumed.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open GaussianComparison LipschitzGaussianization WithLp
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

private theorem empirical_gaussian_bridge_marginals
    {G : Set (X → ℝ)} (hm : ∀ f ∈ G, Measurable f) {F : X → ℝ} (hFm : Measurable F)
    (hGF : ∀ f ∈ G, ∀ x, |f x| ≤ F x) {n : ℕ} (y : Fin n → X)
    (k : ℕ) (c : Fin k → G) :
    (multCondLaw (empiricalMeasure y) (integrable_empiricalMeasure y hFm) hGF
      (gaussianReal 0 1) y).map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ); empiricalMeasure y]) := by
  classical
  let Q := empiricalMeasure y
  let A : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun j i => (Real.sqrt n)⁻¹ *
    ((c j : X → ℝ) (y i) - ∫ z, (c j : X → ℝ) z ∂Q)
  rw [multCondLaw, Measure.map_map (continuous_coordVec c).measurable
    (continuous_multProcCenteredLInf_weights (integrable_empiricalMeasure y hFm) hGF y).measurable]
  have he : ((coordVec c) ∘ fun ξ : Fin n → ℝ =>
      multProcCenteredLInf Q (integrable_empiricalMeasure y hFm) hGF (fun i => (ξ i, y i))) =
      (fun ξ => (toLp 2 (A *ᵥ ξ) : EuclideanSpace ℝ (Fin k))) := by
    funext ξ
    change toLp 2 (fun j => multProcCenteredLInf Q _ hGF (fun i => (ξ i, y i)) (c j)) = _
    congr 1
    funext j
    simp only [multProcCenteredLInf_apply, A, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [he, map_mulVec_gaussPi]
  congr 1
  ext j l
  have hs : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  change (∑ i, ((Real.sqrt n)⁻¹ *
      ((c j : X → ℝ) (y i) - ∫ z, (c j : X → ℝ) z ∂Q)) *
      ((Real.sqrt n)⁻¹ * ((c l : X → ℝ) (y i) - ∫ z, (c l : X → ℝ) z ∂Q))) =
        cov[(c j : X → ℝ), (c l : X → ℝ); Q]
  have hprod : Measurable (fun z =>
      ((c j : X → ℝ) z - ∫ x, (c j : X → ℝ) x ∂Q) *
      ((c l : X → ℝ) z - ∫ x, (c l : X → ℝ) x ∂Q)) :=
    ((hm (c j) (c j).2).sub_const _).mul ((hm (c l) (c l).2).sub_const _)
  unfold covariance
  calc (∑ i, ((Real.sqrt n)⁻¹ *
      ((c j : X → ℝ) (y i) - ∫ z, (c j : X → ℝ) z ∂Q)) *
      ((Real.sqrt n)⁻¹ * ((c l : X → ℝ) (y i) - ∫ z, (c l : X → ℝ) z ∂Q))) =
      ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) *
        ∑ i, ((c j : X → ℝ) (y i) - ∫ z, (c j : X → ℝ) z ∂Q) *
          ((c l : X → ℝ) (y i) - ∫ z, (c l : X → ℝ) z ∂Q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _hi
        ring
    _ = _ := by
      rw [hs]
      exact (integral_empiricalMeasure y hprod).symm

private theorem empirical_gaussian_bridge_tight
    {G : Set (X → ℝ)} {F : X → ℝ} (hFm : Measurable F)
    (hGF : ∀ f ∈ G, ∀ x, |f x| ≤ F x) {n : ℕ} (y : Fin n → X) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf G), IsCompact K ∧
      (multCondLaw (empiricalMeasure y) (integrable_empiricalMeasure y hFm) hGF
        (gaussianReal 0 1) y) Kᶜ ≤ ENNReal.ofReal ε := by
  have ht : IsTightMeasureSet {gaussPi (Fin n)} :=
    isTightMeasureSet_singleton_of_isSeparable (S := univ)
      (TopologicalSpace.IsSeparable.of_separableSpace (univ : Set (Fin n → ℝ))) (by simp)
  let μ : Measure (LInf G) := multCondLaw (empiricalMeasure y)
    (integrable_empiricalMeasure y hFm) hGF (gaussianReal 0 1) y
  have hmap : IsTightMeasureSet {μ} := by
    simpa only [image_singleton, μ, multCondLaw] using ht.map
      (continuous_multProcCenteredLInf_weights (integrable_empiricalMeasure y hFm) hGF y)
  intro ε hε
  obtain ⟨K, hK, hμK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hmap
    _ (ENNReal.ofReal_pos.2 hε)
  exact ⟨K, hK, hμK _ (mem_singleton _)⟩

/-- Fixed-sample Gaussian bridge identification for the all-law remark
(van der Vaart and Wellner (2023), p. 262), by Lemma 1.5.3 (p. 34).
The centered finite Gaussian multiplier process has the given empirical-law
Brownian-bridge law: FULL covariance marginals and BOTH tightness witnesses
are proved/supplied explicitly. The original function index class is kept.
No sample-measurable family of bridge laws, supplied CLT, or pointwise
approximating subclass is required. -/
theorem multCondLaw_empirical_eq_of_tight_gaussian_marginals
    {G : Set (X → ℝ)} (hm : ∀ f ∈ G, Measurable f) {F : X → ℝ} (hFm : Measurable F)
    (hGF : ∀ f ∈ G, ∀ x, |f x| ≤ F x) {n : ℕ} (y : Fin n → X)
    (ν : Measure (LInf G)) [IsProbabilityMeasure ν]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf G), IsCompact K ∧ ν Kᶜ ≤ ENNReal.ofReal ε)
    (hν : ∀ k (c : Fin k → G), ν.map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ); empiricalMeasure y])) :
    multCondLaw (empiricalMeasure y) (integrable_empiricalMeasure y hFm) hGF
      (gaussianReal 0 1) y = ν := by
  apply measure_eq_of_map_coordVec_eq (empirical_gaussian_bridge_tight hFm hGF y) ht
  intro k c
  exact (empirical_gaussian_bridge_marginals hm hFm hGF y k c).trans (hν k c).symm

/-- The GIVEN all-law Gaussian norm bound controls the finite empirical
bridge for EVERY fixed positive-size sample, in the proof of the all-law
remark (van der Vaart and Wellner (2023), p. 262). The law is identified
through FULL covariance and BOTH tightness witnesses before integrating.
Expectations are extended nonnegative integrals with a finite common bound;
no real-integral junk value or data-measurable law selector is used. -/
theorem lintegral_norm_empirical_gaussian_bridge_le_allLaw
    {G : Set (X → ℝ)} (hm : ∀ f ∈ G, Measurable f) {F : X → ℝ} (hFm : Measurable F)
    (hGF : ∀ f ∈ G, ∀ x, |f x| ≤ F x)
    (ν : ProbabilityMeasure X → Measure (LInf G))
    (hprob : ∀ Q, IsProbabilityMeasure (ν Q))
    (ht : ∀ Q (ε : ℝ), 0 < ε → ∃ K : Set (LInf G), IsCompact K ∧
      ν Q Kᶜ ≤ ENNReal.ofReal ε)
    (hν : ∀ Q k (c : Fin k → G), (ν Q).map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ); (Q : Measure X)]))
    {C : ℝ≥0∞} (_hCt : C ≠ ⊤) (hC : ∀ Q, ∫⁻ z, ‖z‖ₑ ∂ν Q ≤ C)
    {n : ℕ} (hn : 0 < n) (y : Fin n → X) :
    (∫⁻ ξ, ‖multProcCenteredLInf (empiricalMeasure y) (integrable_empiricalMeasure y hFm)
      hGF (fun i => (ξ i, y i))‖ₑ ∂gaussPi (Fin n)) ≤ C := by
  let Q : ProbabilityMeasure X := ⟨empiricalMeasure y, isProbabilityMeasure_empiricalMeasure y hn⟩
  have : IsProbabilityMeasure (ν Q) := hprob Q
  have he := multCondLaw_empirical_eq_of_tight_gaussian_marginals hm hFm hGF y
    (ν Q) (ht Q) (hν Q)
  have hb := hC Q
  rw [← he, multCondLaw] at hb
  have hmL : Measurable (fun ξ : Fin n → ℝ =>
      multProcCenteredLInf (empiricalMeasure y) (integrable_empiricalMeasure y hFm)
        hGF (fun i => (ξ i, y i))) :=
    (continuous_multProcCenteredLInf_weights
      (integrable_empiricalMeasure y hFm) hGF y).measurable
  rw [lintegral_map measurable_eNorm hmL] at hb
  exact hb

end EmpiricalProcess
