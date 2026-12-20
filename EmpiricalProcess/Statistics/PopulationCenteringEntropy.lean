/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.PopulationCenteringPacking
import EmpiricalProcess.Maximal.UniformEntropy

/-!
# Uniform entropy of population-centered classes

Corrected Theorem 2.8.9 of van der Vaart and Wellner (2023), p. 265,
uses row centering without mean equicontinuity. The bound here is derived
from original entropy at the SAME finitely discrete law before taking the
outside supremum. The constant interval is normalized by its own radius,
so no uniform bound on population means enters the entropy argument.
Strict packing, zero component norms and infinite counts are retained.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

private def intervalConstants (M : ℝ) : Set (X → ℝ) :=
  (fun c : ℝ => fun _ : X => c) '' Icc (-M) M

private theorem one_le_packing_unitConstants (Q : Measure X) (ε : ℝ≥0∞) :
    1 ≤ lpPackingNumber 2 Q ε (intervalConstants (X := X) 1) := by
  have h0 : (fun _ : X => (0 : ℝ)) ∈ intervalConstants (X := X) 1 :=
    ⟨0, by norm_num, rfl⟩
  refine le_iSup_of_le {(fun _ : X => (0 : ℝ))}
    (le_iSup_of_le (singleton_subset_iff.2 h0)
      (le_iSup_of_le (pairwise_singleton _ _) ?_))
  simp

private theorem packing_intervalConstants_le (Q : Measure X) {M : ℝ} (hM : 0 ≤ M)
    (ε : ℝ≥0∞) :
    lpPackingNumber 2 Q (ε * ENNReal.ofReal M) (intervalConstants (X := X) M) ≤
      lpPackingNumber 2 Q ε (intervalConstants (X := X) 1) := by
  by_cases hM0 : M = 0
  · subst M
    have hb : ∀ f ∈ intervalConstants (X := X) 0, ∀ x, |f x| ≤ (fun _ : X => 0) x := by
      rintro _ ⟨c, hc, rfl⟩ x
      have he : c = 0 := by linarith [hc.1, hc.2]
      simp [he]
    exact (lpPackingNumber_le_one_of_ae_envelope_eq_zero two_ne_zero hb
      (by simp) _).trans (one_le_packing_unitConstants Q ε)
  have hMp : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  let v : (X → ℝ) → X → ℝ := fun f x => f x / M
  have hinj : Function.Injective v := by
    intro f g h
    funext x
    have hx := congrFun h x
    change f x / M = g x / M at hx
    exact (div_left_inj₀ hM0).1 hx
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun hsep => ?_
  rw [← hinj.injOn.encard_image]
  refine le_iSup_of_le (v '' S) (le_iSup_of_le ?_ (le_iSup_of_le ?_ le_rfl))
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨c, hc, rfl⟩ := hS hf
    have hca : |c| ≤ M := abs_le.2 hc
    have hc1 : |c / M| ≤ 1 := by
      rw [abs_div, abs_of_pos hMp, div_le_one hMp]
      exact hca
    exact ⟨c / M, abs_le.1 hc1, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne
    have hfg : f ≠ g := fun h => hne (h ▸ rfl)
    have h := hsep hf hg hfg
    have he : f - g = M • (v f - v g) := by
      funext x
      simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hM0]
    change ε * ENNReal.ofReal M < eLpNorm (f - g) 2 Q at h
    rw [he, eLpNorm_const_smul, Real.eNorm_eq_ofReal hM] at h
    rw [mul_comm ε (ENNReal.ofReal M)] at h
    exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hMp).ne'
      ENNReal.ofReal_ne_top).1 h

private theorem measurable_fixed_entropy (Q : Measure X) (A : Set (X → ℝ)) (c : ℝ≥0∞) :
    Measurable (fun u : ℝ => youngInv (psiExp 2)
      (lpPackingNumber 2 Q (ENNReal.ofReal u * c) A)) := by
  have h : Antitone (fun u : ℝ => youngInv (psiExp 2)
      (lpPackingNumber 2 Q (ENNReal.ofReal u * c) A)) := by
    intro u v huv
    apply youngInv_mono
    exact ENat.toENNReal_le.2 (lpPackingNumber_anti
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal huv) zero_le))
  exact h.measurable

private theorem fixed_entropy_le_library_add_base {Q : Measure X}
    (hQ : IsFinitelyDiscrete Q) {A : Set (X → ℝ)} {F : X → ℝ}
    (hFm : Measurable F) (hAF : ∀ f ∈ A, ∀ x, |f x| ≤ F x) (δ : ℝ) :
    measureEntropyIntegral A F Q δ ≤ uniformEntropyIntegral A F δ +
      ENNReal.ofReal δ * youngInv (psiExp 2) 1 := by
  by_cases h0 : eLpNorm F 2 Q = 0
  · have hpt : ∀ u, youngInv (psiExp 2)
        (lpPackingNumber 2 Q ((u * (eLpNorm F 2 Q).toReal).toNNReal : ℝ≥0∞) A) ≤
          youngInv (psiExp 2) 1 := by
      intro u
      apply youngInv_mono
      have h := ENat.toENNReal_le.2 (lpPackingNumber_le_one_of_ae_envelope_eq_zero
        two_ne_zero hAF h0 ((u * (eLpNorm F 2 Q).toReal).toNNReal : ℝ≥0∞))
      simpa only [ENat.toENNReal_one] using h
    refine (lintegral_mono hpt).trans ?_
    simpa only [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm] using
      (le_add_self : ENNReal.ofReal δ * youngInv (psiExp 2) 1 ≤
        uniformEntropyIntegral A F δ + ENNReal.ofReal δ * youngInv (psiExp 2) 1)
  · exact (measureEntropyIntegral_le_uniformEntropyIntegral hQ hFm h0 A δ).trans le_self_add

private theorem fixed_centered_entropy_le (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQ : IsFinitelyDiscrete Q)
    {A : Set (X → ℝ)} (hAm : ∀ f ∈ A, Measurable f)
    {F : X → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hAF : ∀ f ∈ A, ∀ x, |f x| ≤ F x) (hF2 : MemLp F 2 P) (δ : ℝ) :
    measureEntropyIntegral ((fun f : X → ℝ => fun x => f x - ∫ y, f y ∂P) '' A)
        (fun x => F x + ∫ y, F y ∂P) Q (4 * δ) ≤
      4 * (uniformEntropyIntegral A F δ +
        uniformEntropyIntegral (intervalConstants (X := X) 1) (fun _ => 1) δ +
          ENNReal.ofReal δ * youngInv (psiExp 2) 1) := by
  let M : ℝ := ∫ y, F y ∂P
  let G : X → ℝ := fun x => F x + M
  let C : Set (X → ℝ) := (fun f : X → ℝ => fun x => f x - ∫ y, f y ∂P) '' A
  let O : ℝ → ℝ≥0∞ := fun u => youngInv (psiExp 2)
    (lpPackingNumber 2 Q (ENNReal.ofReal u * eLpNorm F 2 Q) A)
  let K : ℝ → ℝ≥0∞ := fun u => youngInv (psiExp 2)
    (lpPackingNumber 2 Q (ENNReal.ofReal u) (intervalConstants (X := X) 1))
  have hM : 0 ≤ M := integral_nonneg hF0
  have hGm : Measurable G := hFm.add_const _
  have hGt := hQ.eLpNorm_ne_top hGm two_ne_zero ENNReal.ofNat_ne_top
  have hFt := hQ.eLpNorm_ne_top hFm two_ne_zero ENNReal.ofNat_ne_top
  have hunit : eLpNorm (fun _ : X => (1 : ℝ)) 2 Q = 1 := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero Q), measure_univ,
      ENNReal.one_rpow, mul_one]
    norm_num
  have hpt : ∀ u, youngInv (psiExp 2)
      (lpPackingNumber 2 Q (((4 * u) * (eLpNorm G 2 Q).toReal).toNNReal : ℝ≥0∞) C) ≤
        O u + K u := by
    intro u
    have hp := lpPackingNumber_centeredClass_le_product P Q hAm hFm hF0 hAF hF2
      (ENNReal.ofReal u)
    have hc := packing_intervalConstants_le Q hM (ENNReal.ofReal u)
    have hp' := hp.trans (mul_le_mul' le_rfl hc)
    have hr : (((4 * u) * (eLpNorm G 2 Q).toReal).toNNReal : ℝ≥0∞) =
        4 * ENNReal.ofReal u * eLpNorm G 2 Q := by
      rw [coe_toNNReal_mul_toReal_eq hGt, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [hr]
    have hy := youngInv_psiExp_two_mul_le
      (lpPackingNumber 2 Q (ENNReal.ofReal u * eLpNorm F 2 Q) A : ℝ≥0∞)
      (lpPackingNumber 2 Q (ENNReal.ofReal u) (intervalConstants (X := X) 1) : ℝ≥0∞)
    exact (youngInv_mono _ (ENat.toENNReal_le.2 hp')).trans
      (by simpa only [ENat.toENNReal_mul] using hy)
  have hO : (∫⁻ u in Ioc 0 δ, O u) = measureEntropyIntegral A F Q δ := by
    unfold measureEntropyIntegral
    simp_rw [coe_toNNReal_mul_toReal_eq hFt]
    rfl
  have hK : (∫⁻ u in Ioc 0 δ, K u) =
      measureEntropyIntegral (intervalConstants (X := X) 1) (fun _ => 1) Q δ := by
    have h1t : eLpNorm (fun _ : X => (1 : ℝ)) 2 Q ≠ ⊤ := by
      rw [hunit]
      exact ENNReal.one_ne_top
    unfold measureEntropyIntegral
    simp_rw [coe_toNNReal_mul_toReal_eq h1t, hunit, mul_one]
    rfl
  have hOLe := fixed_entropy_le_library_add_base hQ hFm hAF δ
  have hKLe := measureEntropyIntegral_le_uniformEntropyIntegral hQ
    (F := fun _ : X => (1 : ℝ)) measurable_const (by rw [hunit]; exact one_ne_zero)
    (intervalConstants (X := X) 1) δ
  change (∫⁻ u in Ioc 0 (4 * δ), youngInv (psiExp 2)
      (lpPackingNumber 2 Q ((u * (eLpNorm G 2 Q).toReal).toNNReal : ℝ≥0∞) C)) ≤ _
  rw [setLIntegral_Ioc_mul_left (by norm_num : (0 : ℝ) < 4) δ]
  refine (mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc
    (fun u _hu => hpt u)) zero_le).trans ?_
  rw [lintegral_add_left (measurable_fixed_entropy Q A (eLpNorm F 2 Q)), hO, hK]
  rw [ENNReal.ofReal_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  calc _ ≤ (uniformEntropyIntegral A F δ + ENNReal.ofReal δ * youngInv (psiExp 2) 1) +
        uniformEntropyIntegral (intervalConstants (X := X) 1) (fun _ => 1) δ :=
          add_le_add hOLe hKLe
    _ = _ := by ac_rfl

/-- Derived population-centering entropy bound for corrected Theorem 2.8.9
(van der Vaart and Wellner (2023), p. 265; transformation step p. 290).
For M=PF the centered class uses envelope F+M. Both factors are integrated
at the SAME finitely discrete Q before its supremum is taken. The constant
class is normalized independently of M; the explicit delta baseline handles
zero original-component norms. No bounded-mean premise or exchange of
supremum and integral is introduced. The integral is the library's outside-
sup strict-packing / psi2-inverse convention, not the source inside-sup N. -/
theorem uniformEntropyIntegral_centeredClass_le
    (P : Measure X) [IsProbabilityMeasure P]
    {A : Set (X → ℝ)} (hAm : ∀ f ∈ A, Measurable f)
    {F : X → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hAF : ∀ f ∈ A, ∀ x, |f x| ≤ F x) (hF2 : MemLp F 2 P) (δ : ℝ) :
    uniformEntropyIntegral ((fun f : X → ℝ => fun x => f x - ∫ y, f y ∂P) '' A)
        (fun x => F x + ∫ y, F y ∂P) (4 * δ) ≤
      4 * (uniformEntropyIntegral A F δ +
        uniformEntropyIntegral ((fun c : ℝ => fun _ : X => c) '' Icc (-1) 1)
          (fun _ => 1) δ + ENNReal.ofReal δ * youngInv (psiExp 2) 1) := by
  rw [← finitelyDiscreteUniformEntropyIntegral_eq _ (hFm.add_const _)]
  refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun hP => iSup_le fun _hG => ?_
  have : IsProbabilityMeasure Q := hP
  exact fixed_centered_entropy_le P Q hQ hAm hFm hF0 hAF hF2 δ

end EmpiricalProcess
