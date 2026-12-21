/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.UniformEntropyPermanence
import EmpiricalProcess.Donsker.GlivenkoCantelliUniformEntropy

/-!
# Uniform entropy of product classes

Quantitative form of the product comparison in van der Vaart and Wellner (2023),
Theorem 2.10.22 and Example 2.10.25, pp. 290–291, for the integral of p. 330.
The supremum over measures stays outside the integral. At each fixed empirical measure
the two tilted finite measures are discrete and serve all radii simultaneously.
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {F G : X → ℝ} {Q : Measure X}

private noncomputable def tilt (G : X → ℝ) (Q : Measure X) : Measure X :=
  Q.withDensity fun x => ENNReal.ofReal (2 * G x ^ 2)

private theorem discrete_tilt (hQ : IsFinitelyDiscrete Q) (hG : Measurable G) :
    IsFinitelyDiscrete (tilt G Q) :=
  hQ.withDensity (ENNReal.measurable_ofReal.comp (measurable_const.mul (hG.pow_const 2)))
    (fun _ => ENNReal.ofReal_ne_top)

private theorem norm_tilt_ne_zero (hG : Measurable G)
    (h : eLpNorm (fun x => F x * G x) 2 Q ≠ 0) : eLpNorm F 2 (tilt G Q) ≠ 0 := by
  intro hz
  apply h
  have ha : ∀ᵐ x ∂tilt G Q, F x = 0 := (eLpNorm_eq_zero_iff two_ne_zero).mp hz
  have hw : Measurable (fun x => ENNReal.ofReal (2 * G x ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (hG.pow_const 2))
  apply (eLpNorm_eq_zero_iff two_ne_zero).mpr
  filter_upwards [(ae_withDensity_iff hw).mp ha] with x hx
  change F x * G x = 0
  by_cases hg : G x = 0
  · exact mul_eq_zero_of_right _ hg
  · exact mul_eq_zero_of_left (hx (by positivity)) _

private noncomputable def packingTerm (A : Set (X → ℝ)) (F : X → ℝ)
    (Q : Measure X) (u : ℝ) : ℝ≥0∞ :=
  youngInv (psiExp 2) (lpPackingNumber 2 Q (ENNReal.ofReal u * eLpNorm F 2 Q) A)

private theorem integral_packingTerm (A : Set (X → ℝ)) (hF : Measurable F)
    (hQ : IsFinitelyDiscrete Q) (t : ℝ) :
    ∫⁻ u in Ioc (0 : ℝ) t, packingTerm A F Q u = measureEntropyIntegral A F Q t := by
  unfold measureEntropyIntegral packingTerm
  simp_rw [coe_toNNReal_mul_toReal_eq (hQ.eLpNorm_ne_top hF two_ne_zero ENNReal.ofNat_ne_top)]

/-- Product entropy with the supremum outside the integral (van der Vaart and Wellner
(2023), Example 2.10.25, p. 291 and §2.14.1, p. 330). The factor four comes from the
strict-packing comparison. The two classes can have distinct measurable envelopes. -/
theorem uniformEntropyIntegral_image2_mul_le {A B : Set (X → ℝ)}
    (ha : ∀ f ∈ A, Measurable f) (hb : ∀ g ∈ B, Measurable g)
    (hFm : Measurable F) (hGm : Measurable G)
    (hF : ∀ f ∈ A, ∀ x, |f x| ≤ F x) (hG : ∀ g ∈ B, ∀ x, |g x| ≤ G x) (t : ℝ) :
    uniformEntropyIntegral (image2 (· * ·) A B) (fun x => F x * G x) t ≤
      4 * (uniformEntropyIntegral A F (t / 4) + uniformEntropyIntegral B G (t / 4)) := by
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hfg => ?_
  let Q := empiricalMeasure y
  have hQ := isFinitelyDiscrete_empiricalMeasure y
  have hR := discrete_tilt hQ hGm
  have hS := discrete_tilt hQ hFm
  have hr := norm_tilt_ne_zero hGm (F := F) (Q := Q) hfg
  have hs := norm_tilt_ne_zero hFm (F := G) (Q := Q) (by simpa only [mul_comm] using hfg)
  have hm : Measurable (packingTerm A F (tilt G Q)) := by
    apply Antitone.measurable
    intro u v huv
    exact youngInv_mono _ (ENat.toENNReal_le.2 (lpPackingNumber_anti
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal huv) _)))
  rw [sampleEntropyIntegral_eq_measureEntropyIntegral,
    ← integral_packingTerm (F := fun x => F x * G x) _ (hFm.mul hGm) hQ]
  have hc : (0 : ℝ) < 4 := by norm_num
  calc
    _ = ∫⁻ u in Ioc (0 : ℝ) (4 * (t / 4)),
        packingTerm (image2 (· * ·) A B) (fun x => F x * G x) Q u := by
          rw [mul_div_cancel₀ t hc.ne']
    _ ≤ ENNReal.ofReal 4 * ∫⁻ u in Ioc (0 : ℝ) (t / 4),
        packingTerm A F (tilt G Q) u + packingTerm B G (tilt F Q) u := by
          rw [setLIntegral_Ioc_mul_left hc]
          refine mul_le_mul_right (lintegral_mono fun u => ?_) _
          unfold packingTerm tilt
          rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_ofNat]
          refine (youngInv_mono _ (ENat.toENNReal_le.2
            (lpPackingNumber_image2_mul_le Q ha hb hFm hGm hF hG (ENNReal.ofReal u)))).trans ?_
          rw [ENat.toENNReal_mul]
          exact youngInv_psiExp_two_mul_le _ _
    _ ≤ _ := by
          rw [lintegral_add_left hm, integral_packingTerm A hFm hR,
            integral_packingTerm B hGm hS, ENNReal.ofReal_ofNat]
          exact mul_le_mul_right (add_le_add
            (measureEntropyIntegral_le_uniformEntropyIntegral hR hFm hr A _)
            (measureEntropyIntegral_le_uniformEntropyIntegral hS hGm hs B _)) _

end EmpiricalProcess
