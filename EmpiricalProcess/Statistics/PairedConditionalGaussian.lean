/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LiteralGaussianComparison
import EmpiricalProcess.Statistics.PairedGaussianCovariance

/-!
# Literal paired Gaussian comparison

For the all-law remark of van der Vaart and Wellner (2023), p. 262,
Proposition A.2.5 (p. 606) compares the paired process to twice the bridge
at the pooled empirical law. Every signed linear combination is covered
by the covariance inequality. The class below can be an actual raw-local
difference class; no intrinsic-local measurability premise is introduced.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology GaussianComparison
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

private theorem sum_normalized_sq {N : ℕ} (v : Fin N → ℝ) :
    (∑ i, ((Real.sqrt N)⁻¹ * v i) ^ 2) = (N : ℝ)⁻¹ * ∑ i, v i ^ 2 := by
  simp_rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  exact (Finset.mul_sum _ _ _).symm

private theorem pooled_centered_coeff_sq {n : ℕ} (x y : Fin n → X)
    {v : X → ℝ} (hv : Measurable v) :
    (∑ j, (2 * (Real.sqrt (n + n))⁻¹ *
      (v (Fin.append x y j) - ∫ z, v z ∂pooledEmpiricalMeasure x y)) ^ 2) =
        4 * Var[v; pooledEmpiricalMeasure x y] := by
  rw [variance_eq_integral hv.aemeasurable]
  rw [show (∫ z, (v z - ∫ a, v a ∂pooledEmpiricalMeasure x y) ^ 2
      ∂pooledEmpiricalMeasure x y) = (n + n : ℝ)⁻¹ *
      ∑ j, (v (Fin.append x y j) - ∫ a, v a ∂pooledEmpiricalMeasure x y) ^ 2 by
        simpa only [pooledEmpiricalMeasure, Nat.cast_add] using
          integral_empiricalMeasure (Fin.append x y)
            ((hv.sub_const _).pow_const 2)]
  simp_rw [show ∀ j : Fin (n + n), (2 * (Real.sqrt (n + n))⁻¹ *
      (v (Fin.append x y j) - ∫ z, v z ∂pooledEmpiricalMeasure x y)) ^ 2 =
        4 * ((Real.sqrt (n + n))⁻¹ *
          (v (Fin.append x y j) - ∫ z, v z ∂pooledEmpiricalMeasure x y)) ^ 2 by
      intro j; ring]
  rw [← Finset.mul_sum]
  apply congrArg (fun u : ℝ => 4 * u)
  simpa only [Nat.cast_add] using sum_normalized_sq
    (fun j => v (Fin.append x y j) - ∫ z, v z ∂pooledEmpiricalMeasure x y)

/-- Literal expected-supremum comparison for the paired Gaussian process
in the all-law uniform pre-Gaussian remark (van der Vaart and Wellner
(2023), p. 262), using Proposition A.2.5 (p. 606). A symmetric measurable
class containing zero is allowed without countability or boundedness.
The right side is twice the pooled centered Gaussian coefficient process.
Both sides retain extended expectations. -/
theorem lintegral_paired_gaussian_le_centered
    {H : Set (X → ℝ)} (hm : ∀ h ∈ H, Measurable h) (h0 : (0 : X → ℝ) ∈ H)
    (hneg : ∀ h ∈ H, -h ∈ H) {n : ℕ} (hn : 0 < n) (x y : Fin n → X) :
    (∫⁻ ξ, ⨆ h : H, ‖∑ i,
      ((Real.sqrt n)⁻¹ * ((h : X → ℝ) (x i) - (h : X → ℝ) (y i))) * ξ i‖ₑ
        ∂gaussPi (Fin n)) ≤
      ∫⁻ ξ, ⨆ h : H, ‖∑ j, (2 * (Real.sqrt (n + n))⁻¹ *
        ((h : X → ℝ) (Fin.append x y j) - ∫ z, (h : X → ℝ) z ∂pooledEmpiricalMeasure x y)) * ξ j‖ₑ
          ∂gaussPi (Fin (n + n)) := by
  let : NeZero n := ⟨hn.ne'⟩
  let Q := pooledEmpiricalMeasure x y
  let a (h : X → ℝ) : Fin n → ℝ := fun i =>
    (Real.sqrt n)⁻¹ * (h (x i) - (h : X → ℝ) (y i))
  let b (h : X → ℝ) : Fin (n + n) → ℝ := fun j =>
    2 * (Real.sqrt (n + n))⁻¹ * (h (Fin.append x y j) - ∫ z, (h : X → ℝ) z ∂Q)
  let S := range (fun h : H => (a h, b h))
  have hz : ((0 : Fin n → ℝ), (0 : Fin (n + n) → ℝ)) ∈ S := by
    refine ⟨⟨0, h0⟩, ?_⟩
    ext i <;> simp [a, b]
  have hbneg (h : H) : b (-h.1) = -b h := by
    funext j
    simp only [b, Pi.neg_apply, integral_neg]
    ring
  have haNeg (h : H) : a (-h.1) = -a h := by
    funext i
    simp only [a, Pi.neg_apply]
    ring
  have hsneg : ∀ p ∈ S, (-p.1, -p.2) ∈ S := by
    rintro p ⟨h, rfl⟩
    refine ⟨⟨-h.1, hneg h.1 h.2⟩, ?_⟩
    change (a (-h.1), b (-h.1)) = (-a h.1, -b h.1)
    rw [haNeg h, hbneg h]
  have hi : ∀ p q : S, ∑ i, (p.1.1 i - q.1.1 i) ^ 2 ≤
      ∑ j, (p.1.2 j - q.1.2 j) ^ 2 := by
    intro p q
    obtain ⟨h, hp⟩ := p.2
    obtain ⟨k, hq⟩ := q.2
    have hh := hm h.1 h.2
    have hk := hm k.1 k.2
    have hsub : b (h.1 - k.1) = b h.1 - b k.1 := by
      funext j
      dsimp only [b]
      rw [show (∫ z, (h.1 - k.1) z ∂Q) = (∫ z, (h : X → ℝ) z ∂Q) - ∫ z, (k : X → ℝ) z ∂Q by
        exact integral_sub (integrable_empiricalMeasure (Fin.append x y) hh)
          (integrable_empiricalMeasure (Fin.append x y) hk)]
      simp only [Pi.sub_apply]
      ring
    have hasub : a (h.1 - k.1) = a h.1 - a k.1 := by
      funext i
      simp only [a, Pi.sub_apply]
      ring
    rw [← hp, ← hq]
    change (∑ i, (a h.1 i - a k.1 i) ^ 2) ≤ ∑ j, (b h.1 j - b k.1 j) ^ 2
    change (∑ i, ((a h.1 - a k.1) i) ^ 2) ≤ ∑ j, ((b h.1 - b k.1) j) ^ 2
    rw [← hasub, ← hsub]
    calc (∑ i, (a (h.1 - k.1) i) ^ 2) = (n : ℝ)⁻¹ *
        ∑ i, ((h.1 - k.1) (x i) - (h.1 - k.1) (y i)) ^ 2 := sum_normalized_sq _
      _ ≤ 4 * Var[h.1 - k.1; pooledEmpiricalMeasure x y] :=
        paired_empirical_sq_le_four_variance x y (hh.sub hk)
      _ = _ := (pooled_centered_coeff_sq x y (hh.sub hk)).symm
  have hsup (ξ : Fin n → ℝ) :
      (⨆ p : S, ‖∑ i, p.1.1 i * ξ i‖ₑ) = ⨆ h : H, ‖∑ i, a h i * ξ i‖ₑ := by
    refine le_antisymm (iSup_le fun p => ?_) (iSup_le fun h => ?_)
    · obtain ⟨h, he⟩ := p.2
      exact le_iSup_of_le h (by rw [← he])
    · exact le_iSup_of_le (⟨(a h, b h), ⟨h, rfl⟩⟩ : S) le_rfl
  have hsup' (ξ : Fin (n + n) → ℝ) :
      (⨆ p : S, ‖∑ j, p.1.2 j * ξ j‖ₑ) = ⨆ h : H, ‖∑ j, b h j * ξ j‖ₑ := by
    refine le_antisymm (iSup_le fun p => ?_) (iSup_le fun h => ?_)
    · obtain ⟨h, he⟩ := p.2
      exact le_iSup_of_le h (by rw [← he])
    · exact le_iSup_of_le (⟨(a h, b h), ⟨h, rfl⟩⟩ : S) le_rfl
  simpa only [hsup, hsup'] using lintegral_literal_gaussian_absSup_le hz hsneg hi

end EmpiricalProcess
