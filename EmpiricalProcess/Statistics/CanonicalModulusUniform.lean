/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CanonicalModulusTransfer

/-!
# Uniform expectation transfer with actual anchors

Uniform finite covers and old expected moduli give a canonical expected
modulus. The order of choices is important: first the old radius, then its
uniform finite cardinality, then the canonical radius. This extends the
Theorem 2.8.2 arguments of van der Vaart and Wellner (2023), pp. 259–261.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-- Uniform integrable canonical moduli from finite small-diameter covers and
old expected moduli, extending Theorem 2.8.2 (van der Vaart and Wellner (2023),
pp. 259–261). Every actual rho-small increment has explicit integrable first
absolute moment at most its radius. In centered applications this is derived
from proper second moments. Cover points and anchors may vary with the law,
but their cardinal bound is uniform. The radius is chosen AFTER fixing that
cardinality. All sufficiently small positive canonical moduli are integrable.
No countability, path-law tightness or zero-mean assertion is inferred from
the old modulus; first-moment control is retained explicitly. -/
theorem uniform_integral_lInfModulus_of_finite_covers {I T C : Type*}
    (ν : I → Measure (LInf T)) (d ρ : I → T → T → ℝ≥0∞)
    (hC : ∀ a : ℝ, 0 < a → ∃ N : ℕ, ∀ i, ∃ S : Finset C, S.card ≤ N ∧
      ∃ cell : C → Set T, (∀ t, ∃ c ∈ S, t ∈ cell c) ∧
        ∀ c ∈ S, ∀ s ∈ cell c, ∀ t ∈ cell c, d i s t < ENNReal.ofReal a)
    (hOld : ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ i,
      Integrable (fun z => (lInfModulus (d i) (ENNReal.ofReal a) z).toReal) (ν i) ∧
        ∫ z, (lInfModulus (d i) (ENNReal.ofReal a) z).toReal ∂ν i ≤ η)
    (hinc : ∀ i (r : ℝ), 0 < r → ∀ s t, ρ i s t < ENNReal.ofReal r →
      Integrable (fun z : LInf T => |z s - z t|) (ν i) ∧
        ∫ z, |z s - z t| ∂ν i ≤ r) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ i,
      Integrable (fun z => (lInfModulus (ρ i) (ENNReal.ofReal r) z).toReal) (ν i) ∧
        ∫ z, (lInfModulus (ρ i) (ENNReal.ofReal r) z).toReal ∂ν i ≤ η := by
  intro η hη
  obtain ⟨a, ha, hA⟩ := hOld (η / 4) (by positivity)
  obtain ⟨N, hN⟩ := hC a ha
  let δ : ℝ := η / (2 * ((N : ℝ) ^ 2 + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcancel : ((N : ℝ) ^ 2 + 1) * δ = η / 2 := by
    dsimp [δ]
    field_simp [show (N : ℝ) ^ 2 + 1 ≠ 0 from by positivity]
  have hsmall : (N : ℝ) ^ 2 * δ ≤ η / 2 := by
    calc (N : ℝ) ^ 2 * δ ≤ ((N : ℝ) ^ 2 + 1) * δ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = η / 2 := hcancel
  refine ⟨δ, hδ, fun r hr hrδ i => ?_⟩
  obtain ⟨S, hSc, cell, hcover, hdiam⟩ := hN i
  obtain ⟨hI, hB⟩ := integral_lInfModulus_le_of_finite_cover (ν i) S cell (d i) (ρ i)
    (ENNReal.ofReal a) hr.le hcover hdiam (hA i).1 (hinc i r hr)
  refine ⟨hI, hB.trans ?_⟩
  have hc : (S.card : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg S.card) (by exact_mod_cast hSc) 2
  have hm : (S.card : ℝ) ^ 2 * r ≤ (N : ℝ) ^ 2 * δ :=
    mul_le_mul hc hrδ hr.le (sq_nonneg _)
  have hmean := (hA i).2
  linarith

end EmpiricalProcess
