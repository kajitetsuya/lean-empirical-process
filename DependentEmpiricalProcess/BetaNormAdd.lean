/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BetaNorm
import StrongMixing.Conditions

/-!
# Sums and centering in the norm of Doukhan, Massart, and Rio

* `betaNormSq_add_le`: the squared norm of a sum is at most twice the sum of the squared norms.
* `betaNormSq_sub_integral_le`: centering a function increases its squared norm by a factor of at most four.
* `mixingIntegral_le_two_mul_betaNormSq`: a function with a finite norm satisfies the condition of the central limit
  theorem for strongly mixing sequences.
-/

open MeasureTheory ProbabilityTheory Set StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {b : ℕ → ℝ} {g h : 𝒳 → ℝ}

omit [IsProbabilityMeasure P] in
theorem tailQuantile_eNorm_sq (h : 𝒳 → ℝ) (u : ℝ) :
    tailQuantile P (fun x => ‖h x‖ₑ ^ 2) u = normQuantile P h u ^ 2 := by
  have := tailQuantile_rpow (μ := P) (fun x => ‖h x‖ₑ) (p := 2) two_pos u
  simpa only [ENNReal.rpow_two] using this

/-- The squared norm of a function whose square is dominated by a sum of squares. -/
theorem betaNormSq_le_mul_sum {κ : Type*} (s : Finset κ) {g : κ → 𝒳 → ℝ} (hg : ∀ k ∈ s, Measurable (g k)) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ∞) (hle : ∀ x, ‖h x‖ₑ ^ 2 ≤ c * ∑ k ∈ s, ‖g k x‖ₑ ^ 2) :
    betaNormSq P b h ≤ c * ∑ k ∈ s, betaNormSq P b (g k) := by
  classical
  have hw : Antitone (betaLength b) := antitone_mixingLength _
  have h1 : ∀ s : Finset κ, (∀ k ∈ s, Measurable (g k)) →
      ∫⁻ u in Ioo 0 1, tailQuantile P (fun x => ∑ k ∈ s, ‖g k x‖ₑ ^ 2) u * betaLength b u ≤
        ∑ k ∈ s, betaNormSq P b (g k) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have : ∀ u, tailQuantile P (fun _ : 𝒳 => (0 : ℝ≥0∞)) u = 0 := fun u =>
        le_antisymm (tailQuantile_le_of_ae_le (.of_forall fun _ => le_rfl) u) zero_le
      simp [this]
    | insert k s hk ih =>
      intro hm
      simp only [Finset.sum_insert hk]
      have hk' := hm k (Finset.mem_insert_self _ _)
      have hs' : ∀ j ∈ s, Measurable (g j) := fun j hj => hm j (Finset.mem_insert_of_mem hj)
      refine (lintegral_tailQuantile_add_mul_le (hk'.eNorm.pow_const 2).aemeasurable
        (Finset.measurable_fun_sum _ fun j hj => (hs' j hj).eNorm.pow_const 2).aemeasurable hw 1).trans ?_
      simp only [add_mul]
      rw [lintegral_add_left (f := fun u => tailQuantile P (fun x => ‖g k x‖ₑ ^ 2) u * betaLength b u)
        ((measurable_tailQuantile _ _).mul (measurable_betaLength b))]
      refine add_le_add (le_of_eq (lintegral_congr fun u => ?_)) (ih hs')
      rw [tailQuantile_eNorm_sq, mul_comm]
  calc betaNormSq P b h = ∫⁻ u in Ioo 0 1, tailQuantile P (fun x => ‖h x‖ₑ ^ 2) u * betaLength b u := by
        refine lintegral_congr fun u => ?_
        rw [tailQuantile_eNorm_sq, mul_comm]
    _ ≤ ∫⁻ u in Ioo 0 1, c * (tailQuantile P (fun x => ∑ k ∈ s, ‖g k x‖ₑ ^ 2) u * betaLength b u) := by
        refine lintegral_mono fun u => ?_
        rw [← mul_assoc, ← tailQuantile_const_mul _ hc0 hc]
        exact mul_le_mul' (tailQuantile_mono_ae (.of_forall hle) u) le_rfl
    _ ≤ c * ∑ k ∈ s, betaNormSq P b (g k) := by
        rw [lintegral_const_mul' _ _ hc]
        exact mul_le_mul' le_rfl (h1 s hg)

theorem betaNormSq_add_le (hg : Measurable g) (hh : Measurable h) :
    betaNormSq P b (fun x => g x + h x) ≤ 2 * (betaNormSq P b g + betaNormSq P b h) := by
  have := betaNormSq_le_mul_sum (P := P) (b := b) (h := fun x => g x + h x) (Finset.univ : Finset (Fin 2))
    (g := ![g, h]) (fun k _ => by fin_cases k <;> assumption) two_ne_zero ENNReal.ofNat_ne_top fun x => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (g x - h x)])
  simpa [Fin.sum_univ_two] using this

/-- A constant that is at most the second moment of a function has a smaller norm than the function. -/
theorem betaNormSq_const_le (hh : Measurable h) {c : ℝ} (hc : ‖c‖ₑ ^ 2 ≤ ∫⁻ x, ‖h x‖ₑ ^ 2 ∂P) :
    betaNormSq P b (fun _ => c) ≤ betaNormSq P b h := by
  have hw : Antitone (betaLength b) := antitone_mixingLength _
  have h1 : ∀ s : ℝ, ∫⁻ _u in Ioo 0 s, ‖c‖ₑ ^ 2 * (Iio 1).indicator (1 : ℝ → ℝ≥0∞) _u ≤
      ∫⁻ u in Ioo 0 s, normQuantile P h u ^ 2 := fun s => by
    set t := min s 1 with ht
    have h2 : ∫⁻ u in Ioo 0 s, ‖c‖ₑ ^ 2 * (Iio 1).indicator (1 : ℝ → ℝ≥0∞) u = ENNReal.ofReal t * ‖c‖ₑ ^ 2 := by
      rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Iio), lintegral_indicator_one measurableSet_Iio,
        Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioo, Real.volume_Ioo, sub_zero, min_comm, mul_comm]
    have ht1 : ENNReal.ofReal t ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    have h3 := lintegral_le_tailQuantile (μ := P) (ν := ENNReal.ofReal t • P) (a := t)
      (Measure.le_iff.2 fun A _ => by
        rw [smul_apply, smul_eq_mul]; exact mul_le_of_le_one_left' ht1) (by simp)
      (hh.eNorm.pow_const 2).aemeasurable
    rw [lintegral_smul_measure, smul_eq_mul] at h3
    rw [h2]
    refine (mul_le_mul' le_rfl hc).trans (h3.trans ?_)
    simp only [tailQuantile_eNorm_sq]
    exact lintegral_mono_set (Ioo_subset_Ioo_right (min_le_left _ _))
  have h4 := lintegral_mul_le_of_forall_lintegral_le (by fun_prop (disch := measurability))
    ((measurable_tailQuantile _ _).pow_const 2) h1 hw 1
  refine le_trans (setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun u hu => ?_))
    (h4.trans (le_of_eq (lintegral_congr fun u => mul_comm _ _)))
  rw [indicator_of_mem hu.2, Pi.one_apply, mul_one, mul_comm]
  exact mul_le_mul' (pow_le_pow_left (tailQuantile_le_of_ae_le (.of_forall fun _ => le_rfl) u) 2) le_rfl

theorem eNorm_integral_sq_le (hh : Measurable h) : ‖∫ x, h x ∂P‖ₑ ^ 2 ≤ ∫⁻ x, ‖h x‖ₑ ^ 2 ∂P := by
  have h1 : ∫⁻ x, ‖h x‖ₑ ∂P ≤ eLpNorm h 2 P := by
    exact lintegral_eNorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  refine (pow_le_pow_left ((eNorm_integral_le_lintegral_eNorm h).trans h1) 2).trans (le_of_eq ?_)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh.aestronglyMeasurable, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

/-- Centering a function increases its squared norm by a factor of at most four. -/
theorem betaNormSq_sub_integral_le (hh : Measurable h) :
    betaNormSq P b (fun x => h x - ∫ y, h y ∂P) ≤ 4 * betaNormSq P b h := by
  have h1 := betaNormSq_add_le (P := P) (b := b) hh (measurable_const (a := -∫ y, h y ∂P))
  have h2 : betaNormSq P b (fun _ => -∫ y, h y ∂P) ≤ betaNormSq P b h :=
    betaNormSq_const_le hh (by rw [eNorm_neg]; exact eNorm_integral_sq_le hh)
  simp only [← sub_eq_add_neg] at h1
  refine h1.trans ((mul_le_mul' le_rfl (add_le_add le_rfl h2)).trans (le_of_eq ?_))
  ring

/-- A function with a finite norm satisfies the condition of Doukhan, Massart, and Rio (1994) for the central limit
theorem with the strong mixing coefficients `b k / 2`. -/
theorem mixingIntegral_le_two_mul_betaNormSq (hh : Measurable h) :
    mixingIntegral P (fun k => b k / 2) h ≤ 2 * betaNormSq P b h := by
  have e : ∀ k, 2 * (b k / 2) = b k := fun k => by ring
  rw [mixingIntegral, tsum_eq_zero_add' CompleteLattice.summable]
  simp only [e]
  have h1 : ∫⁻ u in Ioo 0 (b 0), normQuantile P h u ^ 2 ≤ betaNormSq P b h := by
    have := setLIntegral_Ioo_le (P := P) (h := h) (b 0) (fun _ => 1)
    simp only [one_mul] at this
    refine this.trans (lintegral_mono fun u => ?_)
    exact le_mul_of_one_le_left' (by unfold betaLength mixingLength; exact le_self_add)
  rw [two_mul]
  refine add_le_add h1 ?_
  rw [betaNormSq_eq hh]
  exact le_add_self

end DependentEmpiricalProcess
