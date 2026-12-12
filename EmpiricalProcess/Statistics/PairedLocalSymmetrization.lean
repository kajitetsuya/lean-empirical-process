/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.PairedPMeasurableSymmetrization
import EmpiricalProcess.Donsker.Equicontinuity
import EmpiricalProcess.Outer.Transform

/-!
# Paired symmetrization at empirical-process scale

The local step in the all-law remark of van der Vaart and Wellner (2023),
p. 262, retains the paired sample and the actual raw-L2-local class.
Completion-measurability of the paired signed supremum follows from this
class's given P-measurability; the original empirical modulus remains outer.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

omit [MeasurableSpace X] in
private theorem normalized_pair_eq_scaled {H : Set (X → ℝ)} {n : ℕ} (hn : 0 < n)
    (e : Fin n → Bool) (q : (Fin n → X) × (Fin n → X)) :
    (⨆ h : H, ‖∑ i, ((Real.sqrt n)⁻¹ *
      ((h : X → ℝ) (q.1 i) - (h : X → ℝ) (q.2 i))) * boolSign (e i)‖ₑ) =
        ENNReal.ofReal (Real.sqrt n) * diffSup H n e q := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have hscale : (Real.sqrt n)⁻¹ = Real.sqrt n * (n : ℝ)⁻¹ := by
    field_simp
    exact (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  simp only [diffSup, ENNReal.mul_iSup]
  rw [iSup_subtype]
  apply iSup_congr
  intro h
  apply iSup_congr
  intro _hh
  rw [← Real.enorm_of_nonneg (Real.sqrt_nonneg n), ← enorm_mul]
  congr 1
  rw [hscale, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Paired expected-modulus bound for the all-law uniform pre-Gaussian
remark (van der Vaart and Wellner (2023), p. 262), from Lemma 2.3.1
(p. 172). Only the actual raw-L2-local difference class's P-measurability
is used. No countable class or intrinsic-local measurability is supplied. -/
theorem outerLIntegral_empModulus_le_paired_normalized
    (P : Measure X) [IsProbabilityMeasure P] {G : Set (X → ℝ)}
    {M : ℝ} (hGM : ∀ f ∈ G, ∀ x, |f x| ≤ M) {δ : ℝ}
    (hPm : IsPMeasurableClass P (closeDiffs P G δ)) {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (empModulus P G δ) ≤
      ∫⁻ q, ∫⁻ e, ⨆ h : closeDiffs P G δ, ‖∑ i,
        ((Real.sqrt n)⁻¹ * ((h : X → ℝ) (q.1 i) - (h : X → ℝ) (q.2 i))) * boolSign (e i)‖ₑ
          ∂rademacherMeasure n
            ∂((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P)) := by
  let H := closeDiffs P G δ
  let Pn := Measure.pi fun _ : Fin n => P
  let μ := Pn.prod Pn
  have hi : ∀ h ∈ H, Integrable h P := by
    rintro h ⟨p, hp, rfl⟩
    apply Integrable.of_bound (hPm.1 _ ⟨p, hp, rfl⟩).aestronglyMeasurable (2 * M)
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hGM p.1 hp.1 x, hGM p.2 hp.2.1 x])
  have hb := outerLIntegral_empiricalSup_le_paired_of_pMeasurable hPm hi n
  have hscale : outerLIntegral Pn (fun y => ENNReal.ofReal (Real.sqrt n) *
      empiricalSup P H n y) = ENNReal.ofReal (Real.sqrt n) *
        outerLIntegral Pn (empiricalSup P H n) :=
    outerLIntegral_const_mul (Real.sqrt n).toNNReal _
  calc outerLIntegral Pn (empModulus P G δ) ≤ outerLIntegral Pn (fun y =>
      ENNReal.ofReal (Real.sqrt n) * empiricalSup P H n y) :=
        outerLIntegral_mono fun y => empModulus_le P G δ y
    _ ≤ ENNReal.ofReal (Real.sqrt n) *
        ∫⁻ q, ∫⁻ e, diffSup H n e q ∂rademacherMeasure n ∂μ := by
      rw [hscale]
      exact mul_le_mul' le_rfl hb
    _ = _ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro q
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun e => (normalized_pair_eq_scaled hn e q).symm

end EmpiricalProcess
