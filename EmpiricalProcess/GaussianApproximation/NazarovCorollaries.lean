/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.ComparisonMax
import EmpiricalProcess.Probability.Nazarov

/-!
# Consequences of Nazarov's inequality

Nazarov's inequality is proved in `EmpiricalProcess.Probability.Nazarov`
(`Nazarov.measureReal_rect_sub_le`, with the explicit constant of [SupremumCoupling], Proposition 1,
p. 433, and [CCK17b]:
`P(Y ≤ y + a) − P(Y ≤ y) ≤ (a / √b) (√(2 log p) + 2)`). This file discharges the hypothesis
`GaussianApprox.NazarovInequality` ([CCK17], Lemma A.1, p. 2323) and records unconditional forms
of the results of `GaussianApproximation.Basic` and `GaussianApproximation.ComparisonMax` that
assumed it.

* `nazarovInequality : NazarovInequality`, with `C = (√2 + 2) / √b` (the library's own constant,
  obtained from `√(2 log p) + 2 ≤ (√2 + 2) √(log p)` for `p ≥ 3`, since `log 3 ≥ 1`).
* `nazarov_max_explicit`: `P(t < max_j Yⱼ ≤ t + a) ≤ (a / √b) (√(2 log p) + 2)`, all `p`.
* `rect_increment_mulVec_le_explicit`: the same for `Y = Bη`.
* `abs_gaussian_rect_sub_le_explicit`, `abs_multiplier_rect_sub_le_explicit`: the Gaussian
  comparison and multiplier-bootstrap bounds for rectangles ([CCK17], (39), p. 2342, Theorem 4.1
  and Remark 4.1, p. 2319) with the anti-concentration modulus `L = (√(2 log p) + 2) / √b`.
* `abs_gaussian_rect_sub_le_log`, `abs_multiplier_rect_sub_le_log`: the final forms
  `C (Δ (log p)²)^{1/3}` of `GaussianApproximation.ComparisonMax`, now unconditional.

References:
* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.
* [CCK17b] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Detailed proof of Nazarov's
  inequality, arXiv:1711.10696 (not checked against a local copy).
* [SupremumCoupling] V. Chernozhukov, D. Chetverikov, K. Kato and Y. Koike (2023), High-dimensional
  data bootstrap, *Annu. Rev. Stat. Appl.* 10, 427–449, Proposition 1, p. 433.
-/

namespace EmpiricalProcess
namespace NazarovCorollaries

open MeasureTheory ProbabilityTheory Real Set GaussianApprox GaussianComparison
  GaussianComparisonMax
open scoped ENNReal NNReal Matrix

/-- `√(2 log p) + 2 ≤ (√2 + 2) √(log p)` for `p ≥ 3` (uses `log 3 ≥ 1`). -/
lemma sqrt_two_log_add_two_le {p : ℕ} (hp : 3 ≤ p) :
    √(2 * Real.log p) + 2 ≤ (√2 + 2) * √(Real.log p) := by
  have hlog := one_le_log_of_three_le hp
  have h1 : 1 ≤ √(Real.log p) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hlog
  rw [Real.sqrt_mul (by norm_num)]
  nlinarith [Real.sqrt_nonneg 2]

/-- **Nazarov's inequality** ([CCK17], Lemma A.1, pp. 2323–2324), discharging the hypothesis
`GaussianApprox.NazarovInequality`, with `C = (√2 + 2) / √b`. Centering is not used. -/
theorem nazarovInequality : NazarovInequality := by
  intro b hb
  refine ⟨(√2 + 2) / √b, fun p hp μ _ _ hvar y a ha => ?_⟩
  refine (Nazarov.measureReal_rect_sub_le μ hb hvar y ha.le).trans ?_
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have h := sqrt_two_log_add_two_le hp
  calc a / √b * (√(2 * Real.log p) + 2) ≤ a / √b * ((√2 + 2) * √(Real.log p)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Nazarov's inequality for the maximum, with the explicit constant and for all `p ≥ 1`:
`P(t < max_j Yⱼ ≤ t + a) ≤ (a / √b) (√(2 log p) + 2)` ([CCK17], Lemma A.1 with
`y = (t, …, t)`). No centering is assumed. -/
theorem nazarov_max_explicit {p : ℕ} [NeZero p] (μ : Measure (Fin p → ℝ)) [IsGaussian μ]
    {b : ℝ} (hb : 0 < b) (hvar : ∀ j, b ≤ Var[fun x => x j; μ]) (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {x | t < vmax x ∧ vmax x ≤ t + a} ≤ a / √b * (√(2 * Real.log p) + 2) :=
  (real_vmax_Ioc_le_increment μ t ha).trans
    (Nazarov.measureReal_rect_sub_le μ hb hvar (fun _ => t) ha)

/-- Nazarov's inequality for `Y = Bη` with `η` standard Gaussian and `∑ₖ Bⱼₖ² ≥ b > 0`:
`P(Y ≤ y + a) − P(Y ≤ y) ≤ ((√(2 log p) + 2) / √b) · a`. -/
theorem rect_increment_mulVec_le_explicit {p : ℕ} {κ : Type*} [Fintype κ]
    (B : Matrix (Fin p) κ ℝ) {b : ℝ} (hb : 0 < b) (hvar : ∀ j, b ≤ ∑ k, B j k ^ 2)
    (y : Fin p → ℝ) (a : ℝ) (ha : 0 < a) :
    (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y j + a}
        - (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y j}
      ≤ (√(2 * Real.log p) + 2) / √b * a := by
  have := isGaussian_map_mulVec B
  have h := Nazarov.measureReal_rect_sub_le ((gaussPi κ).map fun x => B *ᵥ x) hb
    (fun j => by rw [variance_map_mulVec_coord]; exact hvar j) y ha.le
  have h1 := real_map_mulVec_rect B fun j => y j + a
  have h2 := real_map_mulVec_rect B y
  beta_reduce at h1
  rw [h1, h2] at h
  calc _ ≤ a / √b * (√(2 * Real.log p) + 2) := h
    _ = _ := by ring

/-- **Gaussian comparison for rectangles with Nazarov's modulus** ([CCK17], (39), p. 2342, and
Remark 4.1, p. 2319), unconditional and with explicit constants: for centered Gaussian `X = Aξ`,
`Y = Bη` in `ℝᵖ`, `log p ≥ 1`, `∑ₖ Bⱼₖ² ≥ b > 0` and `max_{j,k} |Σˣⱼₖ − Σʸⱼₖ| ≤ Δ`,
`|P(X ≤ y) − P(Y ≤ y)| ≤ (c₂/2 + c₁ + 2) (L² Δ log p)^{1/3}` with
`L = (√(2 log p) + 2) / √b`. -/
theorem abs_gaussian_rect_sub_le_explicit {p : ℕ} [NeZero p] {κ₁ κ₂ : Type*} [Fintype κ₁]
    [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂] (A : Matrix (Fin p) κ₁ ℝ)
    (B : Matrix (Fin p) κ₂ ℝ) {b : ℝ} (hb : 0 < b) (hvar : ∀ j, b ≤ ∑ k, B j k ^ 2) {Δ : ℝ}
    (hΔ : ∀ i j, |(A * A.transpose) i j - (B * B.transpose) i j| ≤ Δ)
    (hlog : 1 ≤ Real.log p) (y : Fin p → ℝ) :
    |(gaussPi κ₁).real {x | ∀ j, (A *ᵥ x) j ≤ y j}
        - (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ y j}|
      ≤ (stepC₂ / 2 + stepC₁ + 2)
        * (((√(2 * Real.log p) + 2) / √b) ^ 2 * Δ * Real.log p) ^ (1 / 3 : ℝ) :=
  abs_gaussian_rect_sub_le_rate A B hΔ hlog (rect_increment_mulVec_le_explicit B hb hvar) y

/-- **Gaussian multiplier bootstrap for rectangles with Nazarov's modulus** ([CCK17],
Theorem 4.1 and Remark 4.1, p. 2319), unconditional and with explicit constants: with
`Σ̂ = n⁻¹ ∑ᵢ XᵢXᵢᵀ`, `max |Σ̂ⱼₖ − Σʸⱼₖ| ≤ Δ̂`, `∑ₖ Bⱼₖ² ≥ b > 0` and `log p ≥ 1`,
`|P_e(n^{-1/2} ∑ eᵢ Xᵢ ≤ y) − P(Y ≤ y)| ≤ (c₂/2 + c₁ + 2) (L² Δ̂ log p)^{1/3}` with
`L = (√(2 log p) + 2) / √b`. -/
theorem abs_multiplier_rect_sub_le_explicit {n p : ℕ} [NeZero p] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (X : Fin n → Fin p → ℝ) (B : Matrix (Fin p) κ ℝ) {b : ℝ} (hb : 0 < b)
    (hvar : ∀ j, b ≤ ∑ k, B j k ^ 2) {Δ : ℝ}
    (hΔ : ∀ j k, |(n : ℝ)⁻¹ * ∑ i, X i j * X i k - (B * B.transpose) j k| ≤ Δ)
    (hlog : 1 ≤ Real.log p) (y : Fin p → ℝ) :
    |(gaussPi (Fin n)).real {e | ∀ j, (√n)⁻¹ * ∑ i, e i * X i j ≤ y j}
        - (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y j}|
      ≤ (stepC₂ / 2 + stepC₁ + 2)
        * (((√(2 * Real.log p) + 2) / √b) ^ 2 * Δ * Real.log p) ^ (1 / 3 : ℝ) :=
  abs_multiplier_rect_sub_le_rate X B hΔ hlog (rect_increment_mulVec_le_explicit B hb hvar) y

/-- `GaussianComparisonMax.abs_gaussian_rect_sub_le_nazarov` without the hypothesis: for every
`b > 0` there is `C` with `|P(X ≤ y) − P(Y ≤ y)| ≤ C (Δ (log p)²)^{1/3}` ([CCK17], (39),
p. 2342, and Remark 4.1, p. 2319). -/
theorem abs_gaussian_rect_sub_le_log {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, ∀ (p : ℕ) [NeZero p], 3 ≤ p → ∀ (κ₁ κ₂ : Type) [Fintype κ₁] [Fintype κ₂]
      [DecidableEq κ₁] [DecidableEq κ₂] (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ),
      (∀ j, b ≤ ∑ k, B j k ^ 2) → ∀ Δ : ℝ,
      (∀ i j, |(A * A.transpose) i j - (B * B.transpose) i j| ≤ Δ) → ∀ y : Fin p → ℝ,
      |(gaussPi κ₁).real {x | ∀ j, (A *ᵥ x) j ≤ y j}
          - (gaussPi κ₂).real {x | ∀ j, (B *ᵥ x) j ≤ y j}|
        ≤ C * (Δ * Real.log p ^ 2) ^ (1 / 3 : ℝ) :=
  abs_gaussian_rect_sub_le_nazarov nazarovInequality hb

/-- `GaussianComparisonMax.abs_multiplier_rect_sub_le_nazarov` without the hypothesis: for every
`b > 0` there is `C` with
`|P_e(n^{-1/2} ∑ eᵢ Xᵢ ≤ y) − P(Y ≤ y)| ≤ C (Δ̂ (log p)²)^{1/3}` ([CCK17], Theorem 4.1 and
Remark 4.1, p. 2319). -/
theorem abs_multiplier_rect_sub_le_log {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, ∀ (n p : ℕ) [NeZero p], 3 ≤ p → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
      (X : Fin n → Fin p → ℝ) (B : Matrix (Fin p) κ ℝ),
      (∀ j, b ≤ ∑ k, B j k ^ 2) → ∀ Δ : ℝ,
      (∀ j k, |(n : ℝ)⁻¹ * ∑ i, X i j * X i k - (B * B.transpose) j k| ≤ Δ) →
      ∀ y : Fin p → ℝ,
      |(gaussPi (Fin n)).real {e | ∀ j, (√n)⁻¹ * ∑ i, e i * X i j ≤ y j}
          - (gaussPi κ).real {x | ∀ j, (B *ᵥ x) j ≤ y j}|
        ≤ C * (Δ * Real.log p ^ 2) ^ (1 / 3 : ℝ) :=
  abs_multiplier_rect_sub_le_nazarov nazarovInequality hb

end NazarovCorollaries
end EmpiricalProcess
