/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Maximal
import EmpiricalProcess.Bracketing.L2Defs

/-!
# The bracketing maximal inequality for bounded classes in `L₂(P)` brackets

For functions bounded by `1`, the Bernstein "norm" of van der Vaart and Wellner (2023), p. 338,
is at most `√2` times the `L₂(P)` norm, since `2 (e^{|t|} − 1 − |t|) ≤ 2 t²` for `|t| ≤ 1`.
Clamping the endpoints of an `L₂(P)` bracket to `[−1/2, 1/2]` turns it into a Bernstein bracket
for a class with values in `[−1/2, 1/2]`. Hence the Bernstein bracketing integral at `√2 δ` is at
most `√2` times the `L₂(P)` bracketing integral at `δ`, and the maximal inequality of
Theorem 2.14.18′ (p. 339) in Bernstein brackets gives the `L₂(P)` form for classes bounded by
`1/2`, with constant `120`.

## Main declarations

* `bernsteinKernel_one_le_two_mul_sq`, `bernsteinFunSq_le_two_mul_eLpNorm_sq`,
  `bernsteinFun_le_sqrt_two_mul_eLpNorm`, `bernsteinFun_lt_top_of_abs_le_one`.
* `clampHalf` and its basic properties.
* `bracketingNumber_bernstein_le_l2BracketingNumber`,
  `bBracketingIntegral_le_sqrt_two_mul_l2BracketingIntegral`.
* `outerLIntegral_empProcSup_le_l2Bracketing_of_bounded`.
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal NNReal

/-- For `|t| ≤ 1`, the Bernstein kernel `2 (e^{|t|} − 1 − |t|)` (van der Vaart and Wellner
2023, p. 338) is at most `2 t²`. -/
theorem bernsteinKernel_one_le_two_mul_sq {t : ℝ} (ht : |t| ≤ 1) :
    bernsteinKernel 1 t ≤ 2 * t ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := |t|) (by rwa [abs_abs])
  rw [sq_abs] at h
  unfold bernsteinKernel
  rw [one_mul]
  linarith [le_abs_self (Real.exp |t| - 1 - |t|)]

section Bounded

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- For `|d| ≤ 1`, `‖d‖²_{P,B} ≤ 2 ‖d‖²_{P,2}` (Bernstein "norm" of van der Vaart and Wellner
2023, p. 338). -/
theorem bernsteinFunSq_le_two_mul_eLpNorm_sq (P : Measure 𝒳) {d : 𝒳 → ℝ}
    (hd : ∀ x, |d x| ≤ 1) : bernsteinFunSq P d ≤ 2 * eLpNorm d 2 P ^ 2 := by
  by_cases hf : AEStronglyMeasurable d P
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    simp
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at h2
  rw [h2, ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  refine lintegral_mono fun x ↦ ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (bernsteinKernel_one_le_two_mul_sq (hd x))

/-- For `|d| ≤ 1`, `‖d‖_{P,B} ≤ √2 ‖d‖_{P,2}` (Bernstein "norm" of van der Vaart and Wellner
2023, p. 338). -/
theorem bernsteinFun_le_sqrt_two_mul_eLpNorm (P : Measure 𝒳) {d : 𝒳 → ℝ}
    (hd : ∀ x, |d x| ≤ 1) :
    bernsteinFun P d ≤ ENNReal.ofReal (Real.sqrt 2) * eLpNorm d 2 P := by
  unfold bernsteinFun
  calc bernsteinFunSq P d ^ (1 / 2 : ℝ) ≤ (2 * eLpNorm d 2 P ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (bernsteinFunSq_le_two_mul_eLpNorm_sq P hd) (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt 2) * eLpNorm d 2 P := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul, Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), ENNReal.ofReal_ofNat]
        norm_num

/-- A function bounded by `1` has finite Bernstein "norm" under a finite measure. -/
theorem bernsteinFun_lt_top_of_abs_le_one (P : Measure 𝒳) [IsFiniteMeasure P] {d : 𝒳 → ℝ}
    (hd : ∀ x, |d x| ≤ 1) : bernsteinFun P d < ∞ := by
  have hk : ∀ x, bernsteinKernel 1 (d x) ≤ 2 := fun x ↦ by
    have h1 := bernsteinKernel_one_le_two_mul_sq (hd x)
    have h2 : d x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (d x), hd x]
    linarith
  have hsq : bernsteinFunSq P d < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hk x)) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hsq.ne

/-! ### Clamping brackets to `[−1/2, 1/2]` -/

/-- The clamp `t ↦ max (−1/2) (min t (1/2))` onto `[−1/2, 1/2]`. -/
noncomputable def clampHalf (t : ℝ) : ℝ := max (-(1 / 2)) (min t (1 / 2))

theorem clampHalf_mono : Monotone clampHalf :=
  fun _ _ h ↦ max_le_max le_rfl (min_le_min h le_rfl)

theorem abs_clampHalf_le (t : ℝ) : |clampHalf t| ≤ 1 / 2 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem clampHalf_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 2) : clampHalf t = t := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  rw [clampHalf, min_eq_left h2, max_eq_right h1]

theorem clampHalf_sub_le {a b : ℝ} (h : a ≤ b) : clampHalf b - clampHalf a ≤ b - a := by
  simp only [clampHalf, max_def, min_def]
  split_ifs <;> linarith

theorem measurable_clampHalf_comp {f : 𝒳 → ℝ} (hf : Measurable f) :
    Measurable fun x ↦ clampHalf (f x) :=
  measurable_const.max (hf.min measurable_const)

/-! ### Comparison of bracketing numbers and integrals -/

/-- For a class with values in `[−1/2, 1/2]`, an `L₂(P)` bracket of size `< ε`, clamped to
`[−1/2, 1/2]`, is a Bernstein bracket of size `< √2 ε`. Hence
`N_[](√2 ε, H, ‖·‖_{P,B}) ≤ N_[](ε, H, L₂(P))` (Bernstein "norm" of van der Vaart and Wellner
2023, p. 338). -/
theorem bracketingNumber_bernstein_le_l2BracketingNumber (P : Measure 𝒳) [IsFiniteMeasure P]
    {H : Set (𝒳 → ℝ)} (hH : ∀ h ∈ H, ∀ x, |h x| ≤ 1 / 2) (ε : ℝ) :
    bracketingNumber (BernsteinAdmissible P) (bernsteinBracketSize P)
      (ENNReal.ofReal (Real.sqrt 2 * ε)) H ≤ l2BracketingNumber P (ENNReal.ofReal ε) H := by
  refine le_iInf₂ fun n ⟨b, hb⟩ ↦ iInf₂_le_of_le n
    ⟨fun i ↦ (fun x ↦ clampHalf ((b i).1 x), fun x ↦ clampHalf ((b i).2 x)),
      fun i ↦ ?_, fun f hf ↦ ?_⟩ le_rfl
  · obtain ⟨⟨hlm, hum, -, -⟩, hlu, hsize⟩ := hb.1 i
    have hsub : ∀ x, 0 ≤ clampHalf ((b i).2 x) - clampHalf ((b i).1 x) := fun x ↦
      sub_nonneg.mpr (clampHalf_mono (hlu x))
    have hd : ∀ x,
        |((fun x ↦ clampHalf ((b i).2 x)) - fun x ↦ clampHalf ((b i).1 x)) x| ≤ 1 := fun x ↦ by
      have h1 := abs_le.mp (abs_clampHalf_le ((b i).1 x))
      have h2 := abs_le.mp (abs_clampHalf_le ((b i).2 x))
      rw [Pi.sub_apply, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hs2 : ENNReal.ofReal (Real.sqrt 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr two_pos)).ne'
    refine ⟨⟨measurable_clampHalf_comp hlm, measurable_clampHalf_comp hum,
      bernsteinFun_lt_top_of_abs_le_one P fun x ↦ (abs_clampHalf_le _).trans (by norm_num),
      bernsteinFun_lt_top_of_abs_le_one P fun x ↦ (abs_clampHalf_le _).trans (by norm_num)⟩,
      fun x ↦ clampHalf_mono (hlu x), ?_⟩
    unfold bernsteinBracketSize
    calc bernsteinFun P ((fun x ↦ clampHalf ((b i).2 x)) - fun x ↦ clampHalf ((b i).1 x))
        ≤ ENNReal.ofReal (Real.sqrt 2) *
            eLpNorm ((fun x ↦ clampHalf ((b i).2 x)) - fun x ↦ clampHalf ((b i).1 x)) 2 P :=
          bernsteinFun_le_sqrt_two_mul_eLpNorm P hd
      _ ≤ ENNReal.ofReal (Real.sqrt 2) * eLpNorm ((b i).2 - (b i).1) 2 P := by
          gcongr
          refine eLpNorm_mono ((measurable_clampHalf_comp hum).sub
            (measurable_clampHalf_comp hlm)).aestronglyMeasurable fun x ↦ ?_
          rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply,
            abs_of_nonneg (hsub x), abs_of_nonneg (sub_nonneg.mpr (hlu x))]
          exact clampHalf_sub_le (hlu x)
      _ < ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal ε := by
          rw [mul_comm _ (eLpNorm _ _ _), mul_comm _ (ENNReal.ofReal ε)]
          exact ENNReal.mul_lt_mul_left hs2 ENNReal.ofReal_ne_top hsize
      _ = ENNReal.ofReal (Real.sqrt 2 * ε) := (ENNReal.ofReal_mul (Real.sqrt_nonneg 2)).symm
  · obtain ⟨i, hl, hu⟩ := hb.2 f hf
    refine ⟨i, fun x ↦ ?_, fun x ↦ ?_⟩
    · calc clampHalf ((b i).1 x) ≤ clampHalf (f x) := clampHalf_mono (hl x)
        _ = f x := clampHalf_of_abs_le (hH f hf x)
    · calc f x = clampHalf (f x) := (clampHalf_of_abs_le (hH f hf x)).symm
        _ ≤ clampHalf ((b i).2 x) := clampHalf_mono (hu x)

/-- For a class with values in `[−1/2, 1/2]`,
`J̃_[](√2 δ, H, ‖·‖_{P,B}) ≤ √2 J_[](δ, H, L₂(P))` (van der Vaart and Wellner 2023, p. 338). -/
theorem bBracketingIntegral_le_sqrt_two_mul_l2BracketingIntegral (P : Measure 𝒳)
    [IsFiniteMeasure P] {H : Set (𝒳 → ℝ)} (hH : ∀ h ∈ H, ∀ x, |h x| ≤ 1 / 2) (δ : ℝ) :
    bBracketingIntegral P (Real.sqrt 2 * δ) H ≤
      ENNReal.ofReal (Real.sqrt 2) * l2BracketingIntegral P δ H := by
  unfold bBracketingIntegral l2BracketingIntegral bracketingIntegral
  rw [setLIntegral_Ioc_mul _ (Real.sqrt_pos.mpr two_pos) δ]
  gcongr with s
  exact entropyIntegrand_mono (bracketingNumber_bernstein_le_l2BracketingNumber P hH s)

end Bounded

/-! ### The maximal inequality -/

/-- The bracketing maximal inequality in `L₂(P)` brackets for a class bounded by `1/2`
(van der Vaart and Wellner 2023, Theorem 2.14.17′, p. 338, with `M = 1/2` and `‖h‖_{P,2} ≤ δ`;
here derived from Theorem 2.14.18′, p. 339): if every `h ∈ H` is measurable with `|h| ≤ 1/2`
and `‖h‖_{P,2} ≤ δ`, then
`E* ‖𝔾ₙ‖_H ≤ 120 J_[](δ, H, L₂(P)) (1 + J_[](δ, H, L₂(P)) / (δ² √n))`.
It follows from the Bernstein form `outerLIntegral_empProcSup_le_bracketing_of_le` at radius
`√2 δ`, since `‖·‖_{P,B} ≤ √2 ‖·‖_{P,2}` for functions bounded by `1`. -/
theorem outerLIntegral_empProcSup_le_l2Bracketing_of_bounded {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (H : Set (𝒳 → ℝ)) {n : ℕ} {δ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ)
    (hH : ∀ h ∈ H, Measurable h ∧ (∀ x, |h x| ≤ 1 / 2) ∧ eLpNorm h 2 P ≤ ENNReal.ofReal δ) :
    outerLIntegral (Measure.pi fun _ : Fin n ↦ P) (empProcSup P H) ≤
      ((120 : ℝ≥0) : ℝ≥0∞) * l2BracketingIntegral P δ H *
        (1 + l2BracketingIntegral P δ H / ENNReal.ofReal (δ ^ 2 * Real.sqrt n)) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  set a := ENNReal.ofReal (Real.sqrt 2) with ha
  set J := l2BracketingIntegral P δ H with hJ
  set c := ENNReal.ofReal (δ ^ 2 * Real.sqrt n) with hc
  have hF : ∀ h ∈ H, Measurable h ∧ bernsteinFun P h ≤ ENNReal.ofReal (Real.sqrt 2 * δ) :=
    fun h hh ↦ by
      obtain ⟨hm, hb, hL⟩ := hH h hh
      refine ⟨hm, (bernsteinFun_le_sqrt_two_mul_eLpNorm P
        fun x ↦ (hb x).trans (by norm_num)).trans ?_⟩
      rw [ENNReal.ofReal_mul hs2.le]
      gcongr
  have hmax := outerLIntegral_empProcSup_le_bracketing_of_le P H hn (mul_pos hs2 hδ) hF
  have hJ' := bBracketingIntegral_le_sqrt_two_mul_l2BracketingIntegral P
    (fun h hh ↦ (hH h hh).2.1) δ
  have hc2 : ENNReal.ofReal ((Real.sqrt 2 * δ) ^ 2 * Real.sqrt n) = 2 * c := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_assoc,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [hc2] at hmax
  refine hmax.trans ((?_ : _ ≤ ((80 : ℝ≥0) : ℝ≥0∞) * (a * J) * (1 + a * J / (2 * c))).trans ?_)
  · gcongr
  have haa : a * a = 2 := by
    rw [ha, ← ENNReal.ofReal_mul hs2.le, Real.mul_self_sqrt (by norm_num), ENNReal.ofReal_ofNat]
  have h80a : ((80 : ℝ≥0) : ℝ≥0∞) * a ≤ ((120 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := 120), ha,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h80 : ((80 : ℝ≥0) : ℝ≥0∞) ≤ ((120 : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (by norm_num : (80 : ℝ≥0) ≤ 120)
  rw [div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  calc ((80 : ℝ≥0) : ℝ≥0∞) * (a * J) * (1 + a * J * (2⁻¹ * c⁻¹))
      = ((80 : ℝ≥0) : ℝ≥0∞) * a * J +
          ((80 : ℝ≥0) : ℝ≥0∞) * J * (J * c⁻¹) * (a * a * 2⁻¹) := by
        ring
    _ = ((80 : ℝ≥0) : ℝ≥0∞) * a * J + ((80 : ℝ≥0) : ℝ≥0∞) * J * (J * c⁻¹) := by
        rw [haa, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    _ ≤ ((120 : ℝ≥0) : ℝ≥0∞) * J + ((120 : ℝ≥0) : ℝ≥0∞) * J * (J * c⁻¹) := by
        gcongr
    _ = ((120 : ℝ≥0) : ℝ≥0∞) * J * (1 + J * c⁻¹) := by ring

end EmpiricalProcess
