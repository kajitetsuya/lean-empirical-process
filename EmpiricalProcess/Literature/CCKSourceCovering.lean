/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKSourceInputs
import EmpiricalProcess.Literature.CCKPopulationNet

/-!
# Recovering native CCK internal covers from packing estimates

The positive-radius maximal-packing construction supplies internal open covers.
This is useful for checking the native source input on concrete classes; it
does not identify internal and external covering numbers at the same radius.
-/

namespace EmpiricalProcess.CCKSourceCovering

noncomputable section

open MeasureTheory ProbabilityTheory Set CCKModuli CCKPopulationNet CCKSourceInputs
open scoped ENNReal NNReal

variable {S : Type*} [MeasurableSpace S]

private theorem memLp_two_of_finitelyDiscrete {Q : Measure S} (hQ : IsFinitelyDiscrete Q)
    {g : S → ℝ} (hg : Measurable g) : MemLp g 2 Q :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    lt_top_iff_ne_top.2 (hQ.eLpNorm_ne_top hg two_ne_zero ENNReal.ofNat_ne_top)

private theorem internalOpenCoveringNumber_le_packing (Q : Measure S)
    (𝓕 : Set (S → ℝ)) {r : ℝ} (hr : 0 < r) :
    internalOpenCoveringNumber Q 𝓕 (ENNReal.ofReal (2 * r)) ≤
      lpPackingNumber 2 Q (ENNReal.ofReal r) 𝓕 := by
  classical
  by_cases htop : lpPackingNumber 2 Q (ENNReal.ofReal r) 𝓕 = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.1 htop
  obtain ⟨C, hC, hc, hnet⟩ := exists_finset_net_of_lpPackingNumber_le (le_of_eq hM.symm)
  have hopen : ∀ f ∈ 𝓕, ∃ g ∈ (C : Set (S → ℝ)),
      eLpNorm (f - g) 2 Q < ENNReal.ofReal (2 * r) := by
    intro f hf
    obtain ⟨g, hg, hfg⟩ := hnet f hf
    exact ⟨g, hg, hfg.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (by linarith))⟩
  have hi : internalOpenCoveringNumber Q 𝓕 (ENNReal.ofReal (2 * r)) ≤
      (C : Set (S → ℝ)).encard :=
    iInf_le_of_le (C : Set (S → ℝ)) (iInf_le_of_le hC (iInf_le_of_le hopen le_rfl))
  rw [← hM]
  exact hi.trans (by simpa only [Finset.coe_sort_coe, Set.encard_coe_eq_coe_finsetCard]
    using (show (C.card : ℕ∞) ≤ M by exact_mod_cast hc))

/-- Native internal-open VC covers from a packing estimate, by the maximal
packing argument used in CCK (2016), Definition 2.1, p. 3635, and Step 1,
p. 3639. Library packing constants `(A,v)` imply source covering constants
`(2A,v)`. All finitely discrete probability laws are covered, including
unbounded measurable members; the positive-normalizer guard remains explicit.
This factor-two comparison does not equate the two conventions at one radius. -/
theorem hasSourceVCType_of_isVCType {𝓕 : Set (S → ℝ)} {F : S → ℝ} {A v : ℝ}
    (hVC : IsVCType 𝓕 F A v) (hA : 0 ≤ A)
    (hFm : Measurable F) (hfm : ∀ g ∈ 𝓕, Measurable g) :
    HasSourceVCType 𝓕 F (2 * A) v := by
  intro Q hQ hprob hFn ε hε hε1
  have : IsProbabilityMeasure Q := hprob
  have hF2 := memLp_two_of_finitelyDiscrete hQ hFm
  have hFnpos : 0 < (eLpNorm F 2 Q).toReal :=
    ENNReal.toReal_pos hFn hF2.eLpNorm_ne_top
  have hp := CCKPopulationNet.IsVCType.lpPackingNumber_le_of_memLp hVC hA Q hFm hF2 hFn hfm
    (fun g hg => memLp_two_of_finitelyDiscrete hQ (hfm g hg))
    (ε := ε / 2) (by positivity) (by linarith)
  have hc := internalOpenCoveringNumber_le_packing Q 𝓕
    (mul_pos (half_pos hε) hFnpos)
  have he : 2 * (ε / 2 * (eLpNorm F 2 Q).toReal) =
      ε * (eLpNorm F 2 Q).toReal := by ring
  rw [he] at hc
  have hd : A / (ε / 2) = 2 * A / ε := by ring
  exact (ENat.toENNReal_le.2 hc).trans (by
    simpa only [hd, ENNReal.ofNNReal_toNNReal] using hp)

end

end EmpiricalProcess.CCKSourceCovering
