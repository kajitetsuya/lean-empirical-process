/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliEnvelope
import EmpiricalProcess.Donsker.GlivenkoCantelliEntropy

/-!
# Total boundedness of Glivenko–Cantelli classes in `L_r(P)` for `r ≤ 1`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.4,
Problem 2.4.11 (p. 191): a `P`-Glivenko–Cantelli class `𝓕` with `‖P‖_𝓕 < ∞` is totally bounded
in `L₁(P)`, and, if it has an envelope in `L_r(P)`, in `L_r(P)` for every `r ∈ (1, ∞)`.

The book does not state the problem for exponents `0 < r < 1`. This file records the
complement for those exponents: there `‖h‖_{P,r} = (P|h|^r)^{1/r}` is only a quasi-norm, and on a
probability space `‖h‖_{P,r} ≤ ‖h‖_{P,1}` for `r ≤ 1` (Hölder's inequality), so every `L₁(P)`
net is an `L_r(P)` net. No envelope condition beyond the book's `‖P‖_𝓕 < ∞` is needed.

## Main results

* `IsGlivenkoCantelli.exists_finset_lpNet_of_le_one`: for every `r ≤ 1` (in particular every
  `0 < r < 1`), a `P`-Glivenko–Cantelli class with `‖P‖_𝓕 < ∞` has, for every `ε > 0`, a finite
  `ε`-net inside `𝓕` for the `L_r(P)` quasi-norm.
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- **Complement to Problem 2.4.11** (van der Vaart and Wellner 2023, p. 191) for exponents
`r ≤ 1`, which the book does not treat: a `P`-Glivenko–Cantelli class with `‖P‖_𝓕 < ∞` is totally
bounded in `L_r(P)`, with nets inside `𝓕`, for the quasi-norm `‖h‖_{P,r} = (P|h|^r)^{1/r}` of
`0 < r < 1` (and trivially for `r = 0`). It follows from the first assertion of the problem
(`IsGlivenkoCantelli.exists_finset_l1Net_of_iSup_abs_integral_ne_top`) and
`‖h‖_{P,r} ≤ ‖h‖_{P,1}` on a probability space. Unlike the book's assertion for `r > 1`, no
envelope in `L_r(P)` is assumed. -/
theorem IsGlivenkoCantelli.exists_finset_lpNet_of_le_one (hGC : IsGlivenkoCantelli P 𝓕)
    (hP : (⨆ f ∈ 𝓕, ENNReal.ofReal |∫ z, f z ∂P|) ≠ ∞) {r : ℝ≥0∞} (hr : r ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) r P < ENNReal.ofReal ε := by
  obtain ⟨S, hS, hnet⟩ := hGC.exists_finset_l1Net_of_iSup_abs_integral_ne_top hP hε
  refine ⟨S, hS, fun f hf => ?_⟩
  obtain ⟨g, hg, hfg⟩ := hnet f hf
  exact ⟨g, hg, (eLpNorm_le_eLpNorm_of_exponent_le hr).trans_lt hfg⟩

/-- **Non-vacuity**: the half-lines `1_{(−∞, t]}` are Glivenko–Cantelli under every law on `ℝ`,
with `‖P‖_𝓕 ≤ 1`; hence they are totally bounded in `L_{1/2}(P)`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℝ → ℝ),
      (S : Set (ℝ → ℝ)) ⊆ range (fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) ∧
      ∀ f ∈ range (fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)), ∃ g ∈ S,
        eLpNorm (f - g) (1 / 2) P < ENNReal.ofReal ε := by
  refine (isGlivenkoCantelli_Iic P).exists_finset_lpNet_of_le_one
    (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) (by norm_num) hε
  refine iSup₂_le fun f hf => ?_
  obtain ⟨t, rfl⟩ := hf
  rw [integral_indicator_one measurableSet_Iic, abs_of_nonneg measureReal_nonneg]
  exact ENNReal.ofReal_le_one.2 measureReal_le_one

end EmpiricalProcess
