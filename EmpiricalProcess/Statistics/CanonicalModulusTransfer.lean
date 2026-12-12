/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CanonicalModulusAnchors

/-!
# Integrable canonical-modulus transfer

Actual finite anchors turn a modulus in a dominating distance into a canonical
expected modulus. This extends the arguments for Theorem 2.8.2 of van der
Vaart and Wellner (2023), pp. 259–261. First absolute moments of actual anchor
increments are controlled explicitly; a variance bound alone would not suffice
for noncentered increments.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

private theorem modulus_finite {T : Type*} (ρ : T → T → ℝ≥0∞)
    (δ : ℝ≥0∞) (z : LInf T) : lInfModulus ρ δ z ≠ ⊤ := by
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal (2 * ‖z‖)) ENNReal.ofReal_ne_top
  refine iSup₂_le fun s t => iSup_le fun _ => ENNReal.ofReal_le_ofReal ?_
  exact (abs_sub _ _).trans (by linarith [abs_apply_le_norm z s, abs_apply_le_norm z t])

private theorem real_modulus_le_add {T : Type*} (ρ : T → T → ℝ≥0∞)
    (δ : ℝ≥0∞) (z w : LInf T) : (lInfModulus ρ δ z).toReal ≤
      (lInfModulus ρ δ w).toReal + 2 * dist z w := by
  calc (lInfModulus ρ δ z).toReal ≤
      (lInfModulus ρ δ w + ENNReal.ofReal (2 * dist z w)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2
          ⟨modulus_finite ρ δ w, ENNReal.ofReal_ne_top⟩) (lInfModulus_le_add ρ δ z w)
    _ = _ := by
      rw [ENNReal.toReal_add (modulus_finite ρ δ w) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)]

private theorem continuous_real_lInfModulus {T : Type*} (ρ : T → T → ℝ≥0∞)
    (δ : ℝ≥0∞) : Continuous (fun z : LInf T => (lInfModulus ρ δ z).toReal) := by
  have hL : LipschitzWith 2 (fun z : LInf T => (lInfModulus ρ δ z).toReal) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Real.dist_eq]
    have h1 := real_modulus_le_add ρ δ z w
    have h2 := real_modulus_le_add ρ δ w z
    rw [dist_comm w z] at h2
    change |(lInfModulus ρ δ z).toReal - (lInfModulus ρ δ w).toReal| ≤ 2 * dist z w
    rw [abs_le]
    constructor <;> linarith
  exact hL.continuous

private theorem real_modulus_le_sum {T : Type*} (A : Finset (T × T))
    (d ρ : T → T → ℝ≥0∞) (ε δ : ℝ≥0∞)
    (hA : ∀ s t, ρ s t < δ → ∃ p ∈ A, d s p.1 < ε ∧ d t p.2 < ε)
    (z : LInf T) : (lInfModulus ρ δ z).toReal ≤
      2 * (lInfModulus d ε z).toReal + ∑ p ∈ A, |z p.1 - z p.2| := by
  classical
  have hN : 0 ≤ 2 * (lInfModulus d ε z).toReal + ∑ p ∈ A, |z p.1 - z p.2| := by
    exact add_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  apply ENNReal.toReal_le_of_le_ofReal hN
  refine iSup₂_le fun s t => iSup_le fun hst => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨p, hp, hs, ht⟩ := hA s t hst
  have hs' : |z s - z p.1| ≤ (lInfModulus d ε z).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal (modulus_finite d ε z)).1
    exact le_iSup₂_of_le s p.1 (le_iSup_of_le hs le_rfl)
  have ht' : |z t - z p.2| ≤ (lInfModulus d ε z).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal (modulus_finite d ε z)).1
    exact le_iSup₂_of_le t p.2 (le_iSup_of_le ht le_rfl)
  have hp' : |z p.1 - z p.2| ≤ ∑ q ∈ A, |z q.1 - z q.2| :=
    Finset.single_le_sum (f := fun q : T × T => |z q.1 - z q.2|)
      (fun q _ => abs_nonneg (z q.1 - z q.2)) hp
  have h1 := abs_sub_le (z s) (z p.1) (z t)
  have h2 := abs_sub_le (z p.1) (z p.2) (z t)
  rw [abs_sub_comm (z p.2) (z t)] at h2
  linarith

/-- Integrable expected-modulus transfer through a deterministic finite cover,
an extension of the canonical-modulus step for Theorem 2.8.2 (van der Vaart
and Wellner (2023), pp. 259–261). Actual rho-small increments have integrable
absolute values with mean at most delta. The old d-modulus is integrable.
The NEW literal rho-modulus is proved integrable before comparing real means.
For centered L2 increments the first-moment input follows from Cauchy–Schwarz
and the canonical variance bound; it is not asserted for arbitrary nonzero
means. No original-index countability or path-law tightness is needed here. -/
theorem integral_lInfModulus_le_of_finite_cover {T C : Type*}
    (ν : Measure (LInf T)) (S : Finset C) (cell : C → Set T)
    (d ρ : T → T → ℝ≥0∞) (ε : ℝ≥0∞) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcover : ∀ t, ∃ c ∈ S, t ∈ cell c)
    (hdiam : ∀ c ∈ S, ∀ s ∈ cell c, ∀ t ∈ cell c, d s t < ε)
    (hOld : Integrable (fun z => (lInfModulus d ε z).toReal) ν)
    (hinc : ∀ s t, ρ s t < ENNReal.ofReal δ →
      Integrable (fun z : LInf T => |z s - z t|) ν ∧ ∫ z, |z s - z t| ∂ν ≤ δ) :
    Integrable (fun z => (lInfModulus ρ (ENNReal.ofReal δ) z).toReal) ν ∧
      ∫ z, (lInfModulus ρ (ENNReal.ofReal δ) z).toReal ∂ν ≤
        2 * (∫ z, (lInfModulus d ε z).toReal ∂ν) + (S.card : ℝ) ^ 2 * δ := by
  classical
  obtain ⟨A, hcard, hclose, hA, -⟩ :=
    exists_finite_anchor_modulus_le S cell d ρ ε (ENNReal.ofReal δ) hcover hdiam
  have hAi : ∀ p ∈ A, Integrable (fun z : LInf T => |z p.1 - z p.2|) ν :=
    fun p hp => (hinc p.1 p.2 (hclose p hp)).1
  have hSum : Integrable (fun z : LInf T => ∑ p ∈ A, |z p.1 - z p.2|) ν :=
    integrable_finsetSum A hAi
  have hDom := (hOld.const_mul 2).add hSum
  have hNew : Integrable (fun z => (lInfModulus ρ (ENNReal.ofReal δ) z).toReal) ν :=
    hDom.mono' (continuous_real_lInfModulus ρ _).measurable.aestronglyMeasurable
      (ae_of_all ν fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact real_modulus_le_sum A d ρ ε _ hA z)
  refine ⟨hNew, ?_⟩
  calc (∫ z, (lInfModulus ρ (ENNReal.ofReal δ) z).toReal ∂ν) ≤
      ∫ z, 2 * (lInfModulus d ε z).toReal + ∑ p ∈ A, |z p.1 - z p.2| ∂ν :=
        integral_mono hNew hDom (real_modulus_le_sum A d ρ ε _ hA)
    _ = 2 * (∫ z, (lInfModulus d ε z).toReal ∂ν) + ∑ p ∈ A, ∫ z, |z p.1 - z p.2| ∂ν := by
      rw [integral_add (hOld.const_mul 2) hSum, integral_const_mul,
        integral_finsetSum A hAi]
    _ ≤ 2 * (∫ z, (lInfModulus d ε z).toReal ∂ν) + ∑ _p ∈ A, δ :=
      add_le_add le_rfl (Finset.sum_le_sum fun p hp => (hinc _ _ (hclose p hp)).2)
    _ ≤ 2 * (∫ z, (lInfModulus d ε z).toReal ∂ν) + (S.card : ℝ) ^ 2 * δ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hc : (A.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast hcard
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hδ)

end EmpiricalProcess
