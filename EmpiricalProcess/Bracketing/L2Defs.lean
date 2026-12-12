/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# `L₂(P)` brackets

`L₂(P)`-bracketing numbers `N_[](ε, 𝓕, L₂(P))` (van der Vaart and Wellner 2023, Definition
2.1.6, p. 132) and the nonstandardized bracketing integral of p. 338,
`J̃_[](δ, 𝓕, L₂(P)) = ∫₀^δ √(1 + log N_[](ε)) dε`,
in the generic framework of `EmpiricalProcess.Bracketing.Defs`. Bracket endpoints are measurable
and square integrable; brackets have size `‖u − l‖_{P,2} < ε`.
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `L₂(P)` brackets: measurable, square-integrable endpoints. -/
def L2Admissible (P : Measure 𝒳) (l u : 𝒳 → ℝ) : Prop :=
  Measurable l ∧ Measurable u ∧ MemLp l 2 P ∧ MemLp u 2 P

/-- Bracket size `‖u − l‖_{P,2}`. -/
noncomputable def l2BracketSize (P : Measure 𝒳) (l u : 𝒳 → ℝ) : ℝ≥0∞ :=
  eLpNorm (u - l) 2 P

/-- `N_[](ε, 𝓕, L₂(P))` (Definition 2.1.6, p. 132). -/
noncomputable def l2BracketingNumber (P : Measure 𝒳) (ε : ℝ≥0∞) (F : Set (𝒳 → ℝ)) : ℕ∞ :=
  bracketingNumber (L2Admissible P) (l2BracketSize P) ε F

/-- `J_[](δ, 𝓕, L₂(P)) = ∫₀^δ √(1 + log N_[](ε, 𝓕, L₂(P))) dε`, in extended values. -/
noncomputable def l2BracketingIntegral (P : Measure 𝒳) (δ : ℝ) (F : Set (𝒳 → ℝ)) : ℝ≥0∞ :=
  bracketingIntegral (L2Admissible P) (l2BracketSize P) δ F

/-! ### Change of variables on `(0, ct]` -/

/-- `∫_{(0, ct]} g = c ∫_{(0, t]} g(c ·)` for `c > 0`, in extended values. -/
theorem setLIntegral_Ioc_mul (g : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ∫⁻ ε in Ioc 0 (c * t), g ε = ENNReal.ofReal c * ∫⁻ s in Ioc 0 t, g (c * s) := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  have hind : ∀ s, (Ioc 0 t).indicator (fun s ↦ g (c * s)) s =
      (Ioc 0 (c * t)).indicator g (c * s) := by
    intro s
    have hmem : c * s ∈ Ioc 0 (c * t) ↔ s ∈ Ioc 0 t := by
      simp only [mem_Ioc, mul_pos_iff_of_pos_left hc, mul_le_mul_iff_right₀ hc]
    by_cases hs : s ∈ Ioc 0 t
    · rw [indicator_of_mem hs, indicator_of_mem (hmem.mpr hs)]
    · rw [indicator_of_notMem hs, indicator_of_notMem (mt hmem.mp hs)]
  simp_rw [hind]
  have hmap := lintegral_map_equiv ((Ioc 0 (c * t)).indicator g)
    (MeasurableEquiv.mulLeft₀ c hc.ne') (μ := volume)
  rw [MeasurableEquiv.coe_mulLeft₀, Real.map_volume_mul_left hc.ne',
    lintegral_smul_measure] at hmap
  rw [← hmap, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hc.le,
    abs_of_pos (inv_pos.mpr hc), mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

/-- For an antitone integrand and `c ≥ 1`, `∫_{(0, ct]} g ≤ c ∫_{(0, t]} g`. -/
theorem setLIntegral_Ioc_mul_le {g : ℝ → ℝ≥0∞} (hg : Antitone g) {c : ℝ} (hc : 1 ≤ c)
    (t : ℝ) : ∫⁻ ε in Ioc 0 (c * t), g ε ≤ ENNReal.ofReal c * ∫⁻ ε in Ioc 0 t, g ε := by
  have hc0 : 0 < c := one_pos.trans_le hc
  rw [setLIntegral_Ioc_mul g hc0 t]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact
    setLIntegral_mono' measurableSet_Ioc fun s hs ↦ hg (le_mul_of_one_le_left hs.1.le hc)

end EmpiricalProcess
