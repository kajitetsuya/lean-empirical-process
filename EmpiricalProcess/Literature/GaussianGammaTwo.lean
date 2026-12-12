/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaChaining
import EmpiricalProcess.Maximal.MajorizingMeasureLower

/-!
# The lower half of the Fernique–Talagrand estimate in the setting of [BL14]

The lower half of display (1) of [BL14] (p. 1168), `γ₂(T, d₂) ≤ L g(T)`, for finite
`T ⊆ ℝⁿ`, with `L = 21000`, from Talagrand's majorizing measure theorem as proved in
`EmpiricalProcess.Maximal.MajorizingMeasureLower`. This discharges the hypothesis
`MajorizingMeasureLowerBound` of `EmpiricalProcess.Literature.BednorzLatalaChaining`, so the
`γ₂` form of Theorem 1.1 of [BL14] there holds conditionally on the Bernoulli conjecture
alone; the conjecture is proved as `bernoulliConjecture`, and the unconditional `γ₂` form is
`exists_finset_decomposition_gammaTwo_le`
(`EmpiricalProcess.Literature.BednorzLatalaProposition62`).

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203.

## Main declarations

* `finSupMean_gaussProc_eq`: `E max_{t ∈ F} G_t` of [BL14] is the functional
  `MajorizingMeasureLower.gaussSupMean` of the lower-bound proof.
* `gammaTwo_le_gaussianG`: `γ₂(F) ≤ 21000 g(F)` for every finite `F ⊆ ℝⁿ`; with
  `gaussianG_le_gammaTwo` this is display (1) of [BL14] for finite sets,
  `γ₂(F)/21000 ≤ g(F) ≤ 2160 γ₂(F)`.
* `majorizingMeasureLowerBound`: the hypothesis `MajorizingMeasureLowerBound 21000` holds.
* `exists_decomposition_gammaTwo_le_of_bernoulliConjecture`: the `γ₂` form of Theorem 1.1 of
  [BL14] for finite `T`, from `BernoulliConjecture L` (`γ₂(T₂) ≤ 21000 L b(T)`); with
  `bernoulliConjecture` this is `exists_finset_decomposition_gammaTwo_le`.

## Deviations from [BL14]

* `γ₂` is the library's functional `gammaTwo` (at most that of [BL14]; see
  `EmpiricalProcess.Literature.BednorzLatalaChaining`), so the bound proved here is weaker
  than the lower half of (1) with the functional of [BL14] by at most a universal factor.
* The constant `21000` is explicit; [BL14] writes a universal `L`.
* Only finite sets are treated.
-/

namespace EmpiricalProcess.BednorzLatala

open MeasureTheory Finset
open scoped ENNReal Pointwise

variable {n : ℕ}

/-- `E max_{t ∈ F} ∑ᵢ tᵢ gᵢ` in the notation of [BL14] is `gaussSupMean F`. -/
theorem finSupMean_gaussProc_eq (F : Finset (Fin n → ℝ)) :
    finSupMean (stdGaussianPi n) gaussProc F = MajorizingMeasureLower.gaussSupMean F := rfl

/-- **The lower half of display (1) of [BL14]** (p. 1168), for finite sets:
`γ₂(F, d₂) ≤ 21000 g(F)`, from Talagrand's majorizing measure theorem
(`MajorizingMeasureLower.gammaFunctional_le_gaussSupMean`). -/
theorem gammaTwo_le_gaussianG (F : Finset (Fin n → ℝ)) :
    gammaTwo (F : Set (Fin n → ℝ)) ≤ ENNReal.ofReal 21000 * gaussianG (F : Set (Fin n → ℝ)) := by
  calc gammaTwo (F : Set (Fin n → ℝ))
      ≤ ENNReal.ofReal (21000 * MajorizingMeasureLower.gaussSupMean F) :=
        MajorizingMeasureLower.gammaFunctional_le_gaussSupMean F
    _ = ENNReal.ofReal 21000 * ENNReal.ofReal (finSupMean (stdGaussianPi n) gaussProc F) := by
        rw [ENNReal.ofReal_mul (by norm_num), finSupMean_gaussProc_eq]
    _ ≤ ENNReal.ofReal 21000 * gaussianG (F : Set (Fin n → ℝ)) := by
        gcongr
        exact le_iSup₂_of_le (f := fun (G : Finset (Fin n → ℝ))
          (_ : (G : Set (Fin n → ℝ)) ⊆ (F : Set (Fin n → ℝ))) =>
            ENNReal.ofReal (finSupMean (stdGaussianPi n) gaussProc G)) F subset_rfl le_rfl

/-- The hypothesis `MajorizingMeasureLowerBound` (the lower half of display (1) of [BL14] for
finite sets) holds with `L = 21000`. -/
theorem majorizingMeasureLowerBound : MajorizingMeasureLowerBound 21000 :=
  fun _ F => gammaTwo_le_gaussianG F

/-- **Theorem 1.1 of [BL14]** (p. 1169) in the `γ₂` form of p. 1169, for finite `T`,
from the Bernoulli conjecture with constant `L` (`BernoulliConjecture L`): every finite
`T ⊆ ℝⁿ` has a decomposition `T ⊆ T₁ + T₂` into finite sets with `‖t‖₁ ≤ L b(T)` on `T₁` and
`γ₂(T₂) ≤ 21000 L b(T)`. `majorizingMeasureLowerBound` removes the second hypothesis of
`exists_decomposition_gammaTwo_le`. The hypothesis holds by `bernoulliConjecture`
(`EmpiricalProcess.Literature.BednorzLatalaProposition62`), which gives the unconditional
form `exists_finset_decomposition_gammaTwo_le`; so the theorem is not vacuous. -/
theorem exists_decomposition_gammaTwo_le_of_bernoulliConjecture {L : ℝ}
    (hBL : BernoulliConjecture L) (F : Finset (Fin n → ℝ)) :
    ∃ F₁ F₂ : Finset (Fin n → ℝ), (F : Set (Fin n → ℝ)) ⊆ (F₁ : Set _) + (F₂ : Set _) ∧
      (∀ t ∈ F₁, ENNReal.ofReal (lOne t) ≤
        ENNReal.ofReal L * bernoulliB (F : Set (Fin n → ℝ))) ∧
      gammaTwo (F₂ : Set (Fin n → ℝ)) ≤
        ENNReal.ofReal 21000 * (ENNReal.ofReal L * bernoulliB (F : Set (Fin n → ℝ))) :=
  exists_decomposition_gammaTwo_le hBL majorizingMeasureLowerBound F

/-- Non-vacuity of `gammaTwo_le_gaussianG`: display (1) of [BL14] for a finite set, both
halves, `γ₂(F) ≤ 21000 g(F)` and `g(F) ≤ 2160 γ₂(F)`. -/
example (F : Finset (Fin n → ℝ)) :
    gammaTwo (F : Set (Fin n → ℝ)) ≤ ENNReal.ofReal 21000 * gaussianG (F : Set (Fin n → ℝ)) ∧
      gaussianG (F : Set (Fin n → ℝ)) ≤ 2160 * gammaTwo (F : Set (Fin n → ℝ)) :=
  ⟨gammaTwo_le_gaussianG F, gaussianG_le_gammaTwo _⟩

end EmpiricalProcess.BednorzLatala
