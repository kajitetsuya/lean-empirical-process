/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.MixingArray
import DependentEmpiricalProcess.StationaryUniformLaw
import DependentEmpiricalProcess.SufficientConditions

/-!
# Independent observations as mixing sequences

* `isAbsolutelyRegular_of_iIndepFun`, `isStationary_of_iIndepFun`: an independent sequence is absolutely regular with the
  coefficients `1` at lag `0` and `0` at every later lag, and it is strictly stationary if its members have the same distribution.
* `isUniformEnvelope_of_uniformIntegrable`: for these coefficients, the condition on the envelope of a triangular array says that
  its squares are uniformly integrable.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

section Sequence

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [m𝒳 : MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳}

/-- An independent sequence is absolutely regular with the smallest possible coefficients. -/
theorem isAbsolutelyRegular_of_iIndepFun (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) :
    IsAbsolutelyRegular μ (fun t => ⨆ i ∈ Iic t, m𝒳.comap (X i)) (fun t => ⨆ i ∈ Ici t, m𝒳.comap (X i)) X
      (fun k => if k = 0 then 1 else 0) where
  past_mono _ _ h := biSup_mono fun _ hi => le_trans (mem_Iic.1 hi) h
  past_le t := iSup₂_le fun i _ => (hXm i).comap_le
  future_anti _ _ h := biSup_mono fun _ hi => le_trans h (mem_Ici.1 hi)
  future_le t := iSup₂_le fun i _ => (hXm i).comap_le
  measurable_past i := measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ Iic i) => m𝒳.comap (X j)) i self_mem_Iic)
  measurable_future i :=
    measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ Ici i) => m𝒳.comap (X j)) i self_mem_Ici)
  mixing t k := by
    split_ifs with hk
    · exact absolutelyRegularLE_one
    · refine absolutelyRegularLE_zero_of_indep (iSup₂_le fun i _ => (hXm i).comap_le)
        (iSup₂_le fun i _ => (hXm i).comap_le) (indep_iSup_of_disjoint (fun i => (hXm i).comap_le) hX ?_)
      exact Set.disjoint_left.2 fun i h1 h2 => by
        have := mem_Iic.1 h1; have := mem_Ici.1 h2; omega
  rate_anti i j h := by beta_reduce; split_ifs <;> first | omega | norm_num
  rate_le_one k := by split_ifs <;> norm_num

/-- An independent sequence with a common distribution is strictly stationary. -/
theorem isStationary_of_iIndepFun {P : Measure 𝒳} (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (hP : ∀ i, μ.map (X i) = P) :
    IsStationary μ X := by
  have h1 := (iIndepFun_iff_map_fun_eq_infinitePi_map hm).1 hi
  have h2 := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => hm (i + 1))).1
    (hi.precomp (g := fun i : ℕ => i + 1) (add_left_injective 1))
  simp only [hP] at h1 h2
  exact h2.trans h1.symm

end Sequence

section Envelope

variable {ι 𝒳 : Type*} [MeasurableSpace 𝒳] {P : ι → Measure 𝒳} [∀ i, IsProbabilityMeasure (P i)] {F : 𝒳 → ℝ}

/-- The integral of the squared quantile function near zero, by the excess of the squares over a level. -/
theorem setLIntegral_normQuantile_sq_le (Q : Measure 𝒳) [IsProbabilityMeasure Q] (hF : Measurable F) (s : ℝ) (T : ℝ≥0∞) :
    ∫⁻ u in Ioo 0 s, normQuantile Q F u ^ 2 ≤ (∫⁻ x, (‖F x‖ₑ ^ 2 - T) ∂Q) + T * ENNReal.ofReal s := by
  have hm : Measurable fun x => ‖F x‖ₑ ^ 2 - T := (hF.eNorm.pow_const 2).sub_const _
  have h1 : ∀ u, normQuantile Q F u ^ 2 ≤ tailQuantile Q (fun x => ‖F x‖ₑ ^ 2 - T) u + T := fun u => by
    have h2 := tailQuantile_rpow (μ := Q) (fun x => ‖F x‖ₑ) (p := 2) two_pos u
    simp only [ENNReal.rpow_two] at h2
    change tailQuantile Q (fun x => ‖F x‖ₑ) u ^ 2 ≤ _
    rw [← h2, tailQuantile_le_iff]
    refine (measure_mono fun x hx => ?_).trans (tailQuantile_le_iff.1 (le_refl (tailQuantile Q (fun x => ‖F x‖ₑ ^ 2 - T) u)))
    exact lt_tsub_iff_right.2 (show _ + T < _ from hx)
  have h3 : ∫⁻ u in Ioo 0 s, tailQuantile Q (fun x => ‖F x‖ₑ ^ 2 - T) u ≤ ∫⁻ x, (‖F x‖ₑ ^ 2 - T) ∂Q := by
    rw [lintegral_eq_lintegral_tailQuantile hm.aemeasurable, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun u => ?_
    by_cases hu : u ∈ Ioo 0 s
    · by_cases h1 : u < 1
      · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ Ioo (0 : ℝ) 1 from ⟨hu.1, h1⟩)]
      · rw [indicator_of_mem hu]
        have : tailQuantile Q (fun x => ‖F x‖ₑ ^ 2 - T) u = 0 := le_antisymm (tailQuantile_le_iff.2
          (prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (not_lt.1 h1)))) zero_le
        rw [this]; exact zero_le
    · rw [indicator_of_notMem hu]; exact zero_le
  calc ∫⁻ u in Ioo 0 s, normQuantile Q F u ^ 2 ≤ ∫⁻ u in Ioo 0 s, (tailQuantile Q (fun x => ‖F x‖ₑ ^ 2 - T) u + T) :=
        lintegral_mono h1
    _ = (∫⁻ u in Ioo 0 s, tailQuantile Q (fun x => ‖F x‖ₑ ^ 2 - T) u) + T * ENNReal.ofReal s := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo, sub_zero]
    _ ≤ _ := add_le_add h3 le_rfl

/-- **Independent rows.** For the mixing coefficients of independent sequences, it suffices that the squares of the envelope are
uniformly integrable. -/
theorem isUniformEnvelope_of_uniformIntegrable (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ i, ∫⁻ x, (‖F x‖ₑ ^ 2 - ENNReal.ofReal T) ∂P i ≤ ENNReal.ofReal ε) :
    IsUniformEnvelope P (fun k => if k = 0 then 1 else 0) F := by
  refine ⟨hF, hF0, ?_, fun ε hε => ?_⟩
  · obtain ⟨T, hT, h⟩ := hu 1 one_pos
    refine ⟨fun k => if k = 0 then 1 + T else 0, fun k => by beta_reduce; split_ifs <;> positivity, ?_, fun i k => ?_⟩
    · exact summable_of_ne_finset_zero (s := {0}) fun k hk => by simp at hk; simp [hk]
    · beta_reduce; split_ifs with hk
      · refine (setLIntegral_normQuantile_sq_le (P i) hF 1 (ENNReal.ofReal T)).trans ?_
        rw [ENNReal.ofReal_one, mul_one, ENNReal.ofReal_add zero_le_one hT]
        exact add_le_add (h i) le_rfl
      · simp
  · obtain ⟨T, hT, h⟩ := hu (ε / 2) (by positivity)
    refine ⟨ε / (2 * (T + 1)), by positivity, fun i => ?_⟩
    refine (setLIntegral_normQuantile_sq_le (P i) hF _ (ENNReal.ofReal T)).trans ((add_le_add (h i) le_rfl).trans ?_)
    rw [← ENNReal.ofReal_mul hT, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : T * (ε / (2 * (T + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith

end Envelope

end DependentEmpiricalProcess
