/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.PairedConditionalGaussian
import EmpiricalProcess.Statistics.FiniteEmpiricalGaussianBridge
import EmpiricalProcess.Statistics.RademacherGaussianAbsSup
import EmpiricalProcess.Donsker.Uniform
import EmpiricalProcess.Donsker.PreGaussianEntropy

/-!
# Conditional paired bounds by the given pooled bridge modulus

The all-law remark of van der Vaart and Wellner (2023), p. 262, uses the
given bridge at each fixed pooled empirical law. This pointwise comparison
does not integrate a data-dependent choice of Gaussian law. The actual
localized class is represented by original pairs; its P-measurability is
needed separately when integrating over the data.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology GaussianComparison
open LipschitzGaussianization
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

private theorem measurable_modulus {T : Type*} (ρ : T → T → ℝ≥0∞) (r : ℝ≥0∞) :
    Measurable (lInfModulus ρ r) := by
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_iSup fun s => lowerSemicontinuous_iSup fun t =>
    lowerSemicontinuous_iSup fun _ => ?_
  exact (ENNReal.continuous_ofReal.comp
    ((continuous_apply_linf s).sub (continuous_apply_linf t)).abs).lowerSemicontinuous

omit [MeasurableSpace X] in
private theorem paired_rad_le_gauss
    {H : Set (X → ℝ)} (h0 : (0 : X → ℝ) ∈ H) (hneg : ∀ h ∈ H, -h ∈ H)
    {n : ℕ} (x y : Fin n → X) :
    (∫⁻ e, ⨆ h : H, ‖∑ i,
      ((Real.sqrt n)⁻¹ * ((h : X → ℝ) (x i) - (h : X → ℝ) (y i))) * boolSign (e i)‖ₑ
        ∂rademacherMeasure n) ≤ ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
      ∫⁻ ξ, ⨆ h : H, ‖∑ i,
        ((Real.sqrt n)⁻¹ * ((h : X → ℝ) (x i) - (h : X → ℝ) (y i))) * ξ i‖ₑ
          ∂gaussPi (Fin n) := by
  let a (h : H) : Fin n → ℝ := fun i =>
    (Real.sqrt n)⁻¹ * ((h : X → ℝ) (x i) - (h : X → ℝ) (y i))
  let S := range a
  have hz : (0 : Fin n → ℝ) ∈ S := ⟨⟨0, h0⟩, by ext i; simp [a]⟩
  have hs : ∀ t ∈ S, -t ∈ S := by
    rintro t ⟨h, rfl⟩
    refine ⟨⟨-h.1, hneg h.1 h.2⟩, ?_⟩
    ext i
    simp only [a, Pi.neg_apply]
    ring
  have he (ξ : Fin n → ℝ) : (⨆ t : S, ‖∑ i, t.1 i * ξ i‖ₑ) =
      ⨆ h : H, ‖∑ i, a h i * ξ i‖ₑ := by
    refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun h => ?_)
    · obtain ⟨h, hh⟩ := t.2
      exact le_iSup_of_le h (by rw [hh])
    · exact le_iSup_of_le (⟨a h, ⟨h, rfl⟩⟩ : S) le_rfl
  simpa only [he, BernoulliProcess.stdGaussianPi] using
    lintegral_iSup_abs_rademacher_le_gaussian hz hs

/-- Conditional local signed bound in the all-law uniform pre-Gaussian
remark (van der Vaart and Wellner (2023), p. 262). Each indexed difference
has an actual original pair with pooled intrinsic distance below r. The
given tight full-covariance Gaussian law is identified with the finite
empirical bridge, yielding a literal extended-expectation bound.
No measurable selector of bridge laws or intrinsic-local Pm is assumed. -/
theorem lintegral_paired_rademacher_le_bridge_modulus
    {G H : Set (X → ℝ)} (hm : ∀ f ∈ G, Measurable f)
    {F : X → ℝ} (hFm : Measurable F) (hGF : ∀ f ∈ G, ∀ x, |f x| ≤ F x)
    (h0 : (0 : X → ℝ) ∈ H) (hneg : ∀ h ∈ H, -h ∈ H)
    {n : ℕ} (hn : 0 < n) (x y : Fin n → X) {r : ℝ≥0∞}
    (hH : ∀ h ∈ H, ∃ f ∈ G, ∃ g ∈ G, h = f - g ∧
      centeredL2Dist (pooledEmpiricalMeasure x y) f g < r)
    (ν : Measure (LInf G)) [IsProbabilityMeasure ν]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf G), IsCompact K ∧ ν Kᶜ ≤ ENNReal.ofReal ε)
    (hν : ∀ k (c : Fin k → G), ν.map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ);
        pooledEmpiricalMeasure x y])) :
    (∫⁻ e, ⨆ h : H, ‖∑ i,
      ((Real.sqrt n)⁻¹ * ((h : X → ℝ) (x i) - (h : X → ℝ) (y i))) * boolSign (e i)‖ₑ
        ∂rademacherMeasure n) ≤ (2 * ENNReal.ofReal (Real.sqrt (Real.pi / 2))) *
      ∫⁻ z, lInfModulus (fun f g : G =>
        centeredL2Dist (pooledEmpiricalMeasure x y) (f : X → ℝ) g) r z ∂ν := by
  let : NeZero n := ⟨hn.ne'⟩
  let z := Fin.append x y
  let Q := pooledEmpiricalMeasure x y
  let L (ξ : Fin (n + n) → ℝ) : LInf G :=
    multProcCenteredLInf Q (integrable_empiricalMeasure z hFm) hGF (fun j => (ξ j, z j))
  let ρ (f g : G) := centeredL2Dist Q (f : X → ℝ) g
  have hmH : ∀ h ∈ H, Measurable h := by
    intro h hh
    obtain ⟨f, hf, g, hg, rfl, _⟩ := hH h hh
    exact (hm f hf).sub (hm g hg)
  have hpoint (ξ : Fin (n + n) → ℝ) :
      (⨆ h : H, ‖∑ j, (2 * (Real.sqrt (n + n))⁻¹ *
        ((h : X → ℝ) (z j) - ∫ a, (h : X → ℝ) a ∂Q)) * ξ j‖ₑ) ≤ 2 * lInfModulus ρ r (L ξ) := by
    refine iSup_le fun h => ?_
    obtain ⟨f, hf, g, hg, he, hfg⟩ := hH h.1 h.2
    have hi : (∫ a, f a - g a ∂Q) = (∫ a, f a ∂Q) - ∫ a, g a ∂Q :=
      integral_sub (integrable_empiricalMeasure z (hm f hf))
        (integrable_empiricalMeasure z (hm g hg))
    have hL (u : G) : L ξ u = (Real.sqrt (n + n))⁻¹ *
        ∑ j, ξ j * ((u : X → ℝ) (z j) - ∫ a, (u : X → ℝ) a ∂Q) := by
      calc L ξ u = (Real.sqrt ((n + n : ℕ) : ℝ))⁻¹ *
          ∑ j, ξ j * ((u : X → ℝ) (z j) - ∫ a, (u : X → ℝ) a ∂Q) :=
          multProcCenteredLInf_apply (integrable_empiricalMeasure z hFm) hGF
            (fun j => (ξ j, z j)) u
        _ = _ := by rw [Nat.cast_add]
    have hd : (∑ j, (2 * (Real.sqrt (n + n))⁻¹ *
        ((h : X → ℝ) (z j) - ∫ a, (h : X → ℝ) a ∂Q)) * ξ j) =
          2 * (L ξ ⟨f, hf⟩ - L ξ ⟨g, hg⟩) := by
      rw [he, hL ⟨f, hf⟩, hL ⟨g, hg⟩]
      simp only [Pi.sub_apply]
      rw [hi]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hd, eNorm_mul, show ‖(2 : ℝ)‖ₑ = 2 by norm_num [Real.eNorm_eq_ofReal_abs]]
    apply mul_le_mul' le_rfl
    rw [Real.eNorm_eq_ofReal_abs]
    exact le_iSup_of_le (⟨f, hf⟩ : G) (le_iSup_of_le (⟨g, hg⟩ : G)
      (le_iSup_of_le hfg le_rfl))
  have hmap := multCondLaw_empirical_eq_of_tight_gaussian_marginals hm hFm hGF z ν ht hν
  have hLi : (∫⁻ ξ, lInfModulus ρ r (L ξ) ∂gaussPi (Fin (n + n))) =
      ∫⁻ a, lInfModulus ρ r a ∂ν := by
    rw [← hmap, multCondLaw]
    have hcont : Continuous L :=
      continuous_multProcCenteredLInf_weights (integrable_empiricalMeasure z hFm) hGF z
    have hmL : Measurable L := hcont.measurable
    exact (lintegral_map (measurable_modulus ρ r)
      hmL).symm
  refine (paired_rad_le_gauss h0 hneg x y).trans ?_
  calc _ ≤ ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
      ∫⁻ ξ, ⨆ h : H, ‖∑ j, (2 * (Real.sqrt (n + n))⁻¹ *
        ((h : X → ℝ) (z j) - ∫ a, (h : X → ℝ) a ∂Q)) * ξ j‖ₑ ∂gaussPi (Fin (n + n)) :=
      mul_le_mul' le_rfl (lintegral_paired_gaussian_le_centered hmH h0 hneg hn x y)
    _ ≤ ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
        ∫⁻ ξ, 2 * lInfModulus ρ r (L ξ) ∂gaussPi (Fin (n + n)) :=
      mul_le_mul' le_rfl (lintegral_mono hpoint)
    _ = _ := by rw [lintegral_const_mul' _ _ (by norm_num), hLi]; ring

end EmpiricalProcess
