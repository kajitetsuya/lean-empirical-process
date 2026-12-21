/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.UniformEntropyPermanence

/-!
# Fixed-law packing under population centering

The entropy step for corrected Theorem 2.8.9 of van der Vaart and Wellner
(2023), p. 265, follows from the two-coordinate subtraction case of
Theorem 2.10.22, p. 290. The original class is enlarged by an interval of
constant functions. Both packing factors keep the SAME law Q, so their
integrals can subsequently retain the outside supremum convention.
No bound on the population means is supplied: it follows from the envelope.
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

private theorem enorm_sub_sub_sq_le (a b c d : ℝ) :
    ‖(a - b) - (c - d)‖ₑ ^ (2 : ℝ) ≤
      2 * ‖a - c‖ₑ ^ (2 : ℝ) + 2 * ‖b - d‖ₑ ^ (2 : ℝ) := by
  simp only [enorm_rpow_two_eq_ofReal_sq]
  have h : ((a - b) - (c - d)) ^ 2 ≤ 2 * (a - c) ^ 2 + 2 * (b - d) ^ 2 := by
    nlinarith [sq_nonneg ((a - c) + (b - d))]
  calc ENNReal.ofReal (((a - b) - (c - d)) ^ 2) ≤
      ENNReal.ofReal (2 * (a - c) ^ 2 + 2 * (b - d) ^ 2) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
      norm_num

private theorem enorm_envelope_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * ‖a‖ₑ ^ (2 : ℝ) + 2 * ‖b‖ₑ ^ (2 : ℝ) ≤ 4 * ‖a + b‖ₑ ^ (2 : ℝ) := by
  simp only [enorm_rpow_two_eq_ofReal_sq]
  have h : 2 * a ^ 2 + 2 * b ^ 2 ≤ 4 * (a + b) ^ 2 := by
    nlinarith [mul_nonneg ha hb, sq_nonneg a, sq_nonneg b]
  calc 2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2) =
      ENNReal.ofReal (2 * a ^ 2 + 2 * b ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal (4 * (a + b) ^ 2) := ENNReal.ofReal_le_ofReal h
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num

private theorem subtraction_packing_product (Q : Measure X)
    {A B : Set (X → ℝ)} (hAm : ∀ f ∈ A, Measurable f) (hBm : ∀ f ∈ B, Measurable f)
    {F : X → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    {M : ℝ} (hM : 0 ≤ M) (ε : ℝ≥0∞) :
    lpPackingNumber 2 Q (4 * ε * eLpNorm (fun x => F x + M) 2 Q)
        (image2 (fun f g : X → ℝ => f - g) A B) ≤
      lpPackingNumber 2 Q (ε * eLpNorm F 2 Q) A *
        lpPackingNumber 2 Q (ε * eLpNorm (fun _ : X => M) 2 Q) B := by
  let C : Fin 2 → Set (X → ℝ) := ![A, B]
  let E : Fin 2 → X → ℝ := ![F, fun _ => M]
  let L : Fin 2 → X → ℝ≥0∞ := fun _ _ => 2
  let φ : (Fin 2 → ℝ) → ℝ := fun v => v 0 - v 1
  have hCm : ∀ i, ∀ f ∈ C i, Measurable f := by
    intro i
    fin_cases i
    · exact hAm
    · exact hBm
  have hEm : ∀ i, Measurable (E i) := by
    intro i
    fin_cases i
    · exact hFm
    · exact measurable_const
  have hL : ∀ i, Measurable (L i) := fun _ => measurable_const
  have hLip : ∀ f g : Fin 2 → X → ℝ, (∀ i, f i ∈ C i) → (∀ i, g i ∈ C i) → ∀ x,
      ‖φ (fun i => f i x) - φ (fun i => g i x)‖ₑ ^ (2 : ℝ) ≤
        ∑ i, L i x * ‖f i x - g i x‖ₑ ^ ((fun _ : Fin 2 => (2 : ℝ)) i) := by
    intro f g _hf _hg x
    rw [Fin.sum_univ_two]
    exact enorm_sub_sub_sq_le _ _ _ _
  have hm : ∀ h ∈ compClass φ C, AEStronglyMeasurable h Q := by
    rintro _ ⟨w, hw, rfl⟩
    exact ((hCm 0 _ (hw 0 (mem_univ _))).sub
      (hCm 1 _ (hw 1 (mem_univ _)))).aestronglyMeasurable
  have key := lpPackingNumber_compClass_le_envelope Q hCm hL (p := fun _ => 2)
    (fun _ => two_pos) hLip hm hEm ε
  simp only [Fin.prod_univ_two, ENNReal.ofReal_ofNat, div_self (two_ne_zero' ℝ),
    ENNReal.rpow_one] at key
  have hroot : (∫⁻ x, ∑ i, L i x * ‖E i x‖ₑ ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) ≤
      2 * eLpNorm (fun x => F x + M) 2 Q := by
    have hGm : Measurable (fun x => F x + M) := hFm.add_const M
    have hpt : ∀ x, (∑ i, L i x * ‖E i x‖ₑ ^ (2 : ℝ)) ≤
        4 * ‖F x + M‖ₑ ^ (2 : ℝ) := by
      intro x
      rw [Fin.sum_univ_two]
      exact enorm_envelope_sq_le (hF0 x) hM
    calc (∫⁻ x, ∑ i, L i x * ‖E i x‖ₑ ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) ≤
        (∫⁻ x, 4 * ‖F x + M‖ₑ ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (lintegral_mono hpt) (by norm_num)
      _ = 2 * eLpNorm (fun x => F x + M) 2 Q := by
        rw [lintegral_const_mul _ (hGm.eNorm.pow_const _),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            hGm.aestronglyMeasurable]
        have h4 : (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 := by
          rw [show (4 : ℝ≥0∞) = 2 ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]
          norm_num
        rw [h4, ENNReal.toReal_ofNat]
  have hr : 2 * (ε * (∫⁻ x, ∑ i, L i x * ‖E i x‖ₑ ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ)) ≤
      4 * ε * eLpNorm (fun x => F x + M) 2 Q := by
    calc _ ≤ 2 * (ε * (2 * eLpNorm (fun x => F x + M) 2 Q)) := by gcongr
      _ = _ := by ring
  have hsub : image2 (fun f g : X → ℝ => f - g) A B ⊆ compClass φ C := by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    refine ⟨![f, g], (fun i _ => ?_), ?_⟩
    · fin_cases i
      · exact hf
      · exact hg
    · rfl
  refine (lpPackingNumber_mono hsub).trans ((lpPackingNumber_anti hr).trans ?_)
  have hD : Q.withDensity (fun _ => (2 : ℝ≥0∞)) = (2 : ℝ≥0∞) • Q := withDensity_const _
  simpa only [C, E, L, hD, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, lpPackingNumber_smul_measure Q (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] using key

/-- Population-centering packing bound at a FIXED probability Q, the entropy
step for corrected Theorem 2.8.9 (van der Vaart and Wellner (2023), p. 265)
from Theorem 2.10.22 (p. 290). With M=PF, the radius is 4epsilon||F+M||Q.
The original class and the interval of constants BOTH retain Q; no exchange
of supremum and integral or bounded-mean premise is used. Members and the
envelope are measurable, and the envelope has a proper L2 moment under P.
Strict packing and infinite cardinalities are retained. -/
theorem lpPackingNumber_centeredClass_le_product
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set (X → ℝ)} (hAm : ∀ f ∈ A, Measurable f)
    {F : X → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hAF : ∀ f ∈ A, ∀ x, |f x| ≤ F x) (hF2 : MemLp F 2 P) (ε : ℝ≥0∞) :
    lpPackingNumber 2 Q (4 * ε * eLpNorm (fun x => F x + ∫ y, F y ∂P) 2 Q)
        ((fun f : X → ℝ => fun x => f x - ∫ y, f y ∂P) '' A) ≤
      lpPackingNumber 2 Q (ε * eLpNorm F 2 Q) A *
        lpPackingNumber 2 Q (ε * ENNReal.ofReal (∫ y, F y ∂P))
          ((fun c : ℝ => fun _ : X => c) '' Icc (-(∫ y, F y ∂P)) (∫ y, F y ∂P)) := by
  let M : ℝ := ∫ y, F y ∂P
  let B : Set (X → ℝ) := (fun c : ℝ => fun _ : X => c) '' Icc (-M) M
  have hM : 0 ≤ M := integral_nonneg hF0
  have hBm : ∀ g ∈ B, Measurable g := by
    rintro _ ⟨c, _hc, rfl⟩
    exact measurable_const
  have hsub : ((fun f : X → ℝ => fun x => f x - ∫ y, f y ∂P) '' A) ⊆
      image2 (fun f g : X → ℝ => f - g) A B := by
    rintro _ ⟨f, hf, rfl⟩
    have hf2 : MemLp f 2 P :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
        (eLpNorm_mono_real (hAm f hf).aestronglyMeasurable (hAF f hf)).trans_lt hF2.eLpNorm_lt_top
    have hi := hf2.integrable one_le_two
    have hFi := hF2.integrable one_le_two
    have hmean : |∫ y, f y ∂P| ≤ M := by
      calc |∫ y, f y ∂P| ≤ ∫ y, |f y| ∂P := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
        _ ≤ ∫ y, F y ∂P := integral_mono hi.abs hFi (hAF f hf)
    exact ⟨f, hf, (fun _ => ∫ y, f y ∂P),
      ⟨∫ y, f y ∂P, abs_le.1 hmean, rfl⟩, rfl⟩
  have h := (lpPackingNumber_mono hsub).trans
    (subtraction_packing_product Q hAm hBm hFm hF0 hM ε)
  have hnorm : eLpNorm (fun _ : X => M) 2 Q = ENNReal.ofReal M := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero Q), measure_univ,
      ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal hM]
  simpa only [hnorm] using h

end EmpiricalProcess
