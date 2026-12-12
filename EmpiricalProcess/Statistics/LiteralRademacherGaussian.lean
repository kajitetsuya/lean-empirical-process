/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatala
import EmpiricalProcess.Symmetrization.Contraction

/-!
# Literal Gaussian and Rademacher absolute suprema

The finite-sign Gaussian comparison used for the all-law uniform
pre-Gaussian remark (van der Vaart and Wellner (2023), p. 262) is passed
from finite expected maxima to literal extended-value integrals. The sign
space is finite, so directed finite-subset suprema commute with its finite
average. No countable approximating subclass or entropy integral is assumed.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BednorzLatala
variable {n : ℕ} {S : Set (Fin n → ℝ)}

private theorem finite_rad_absSup_le_bernoulliB
    (h0 : (0 : Fin n → ℝ) ∈ S) (hneg : ∀ t ∈ S, -t ∈ S) (T : Finset S) :
    (∫⁻ e, ⨆ t ∈ T, ‖∑ i, (t : Fin n → ℝ) i * boolSign (e i)‖ₑ
      ∂rademacherMeasure n) ≤ bernoulliB S := by
  classical
  let F : Finset (Fin n → ℝ) := insert 0
    ((T.image fun t : S => (t : Fin n → ℝ)) ∪ T.image fun t : S => -(t : Fin n → ℝ))
  have hF : F.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hFS : (F : Set (Fin n → ℝ)) ⊆ S := by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact h0
    · rcases Finset.mem_union.1 ht with ht | ht
      · obtain ⟨u, _hu, rfl⟩ := Finset.mem_image.1 ht
        exact u.2
      · obtain ⟨u, _hu, rfl⟩ := Finset.mem_image.1 ht
        exact hneg u u.2
  let Z : (Fin n → Bool) → ℝ := fun e => F.sup' hF fun t => bernoulliProc t e
  have hZ0 : ∀ e, 0 ≤ Z e := by
    intro e
    change 0 ≤ F.sup' hF (fun t => bernoulliProc t e)
    have h0F : (0 : Fin n → ℝ) ∈ F := Finset.mem_insert_self _ _
    have h := Finset.le_sup' (fun t => bernoulliProc t e) h0F
    simpa only [bernoulliProc, Pi.zero_apply, zero_mul, Finset.sum_const_zero] using h
  have hpt : ∀ e, (⨆ t ∈ T, ‖∑ i, (t : Fin n → ℝ) i * boolSign (e i)‖ₑ) ≤
      ENNReal.ofReal (Z e) := by
    intro e
    refine iSup₂_le fun t ht => ?_
    have htF : (t : Fin n → ℝ) ∈ F :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
    have hntF : -(t : Fin n → ℝ) ∈ F :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))
    have hp := Finset.le_sup' (fun v => bernoulliProc v e) htF
    have hn := Finset.le_sup' (fun v => bernoulliProc v e) hntF
    simp only [bernoulliProc, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hp hn
    change (∑ i, (t : Fin n → ℝ) i * boolSign (e i)) ≤ Z e at hp
    change -(∑ i, (t : Fin n → ℝ) i * boolSign (e i)) ≤ Z e at hn
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith [hn], hp⟩)
  calc _ ≤ ∫⁻ e, ENNReal.ofReal (Z e) ∂rademacherMeasure n := lintegral_mono hpt
    _ = ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc F) := by
      rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (Eventually.of_forall hZ0)]
      simp only [finSupMean, dite_eq_left hF, Z]
    _ ≤ bernoulliB S := le_iSup₂_of_le F hFS le_rfl

private theorem literal_rad_absSup_le_bernoulliB
    (h0 : (0 : Fin n → ℝ) ∈ S) (hneg : ∀ t ∈ S, -t ∈ S) :
    (∫⁻ e, ⨆ t : S, ‖∑ i, (t : Fin n → ℝ) i * boolSign (e i)‖ₑ
      ∂rademacherMeasure n) ≤ bernoulliB S := by
  classical
  have hdir : ∀ F G : Finset S, ∃ K : Finset S, ∀ e : Fin n → Bool,
      (⨆ t ∈ F, ‖∑ i, (t : Fin n → ℝ) i * boolSign (e i)‖ₑ) ≤
        ⨆ t ∈ K, ‖∑ i, (t : Fin n → ℝ) i * boolSign (e i)‖ₑ ∧
      (⨆ t ∈ G, ‖∑ i, (t : Fin n → ℝ) i * boolSign (e i)‖ₑ) ≤
        ⨆ t ∈ K, ‖∑ i, (t : Fin n → ℝ) i * boolSign (e i)‖ₑ := by
    intro F G
    exact ⟨F ∪ G, fun e => ⟨biSup_mono fun t ht => Finset.mem_union_left _ ht,
      biSup_mono fun t ht => Finset.mem_union_right _ ht⟩⟩
  rw [lintegral_rademacherMeasure_eq_sum,
    Finset.sum_congr rfl fun e _ => iSup_eq_iSup_finset
      (fun t : S => ‖∑ i, (t : Fin n → ℝ) i * boolSign (e i)‖ₑ),
    ENNReal.finsetSum_iSup hdir, ENNReal.mul_iSup]
  refine iSup_le fun T => ?_
  have h := finite_rad_absSup_le_bernoulliB h0 hneg T
  rwa [lintegral_rademacherMeasure_eq_sum] at h

private theorem gaussianG_le_literal_gauss_absSup (S : Set (Fin n → ℝ)) :
    gaussianG S ≤ ∫⁻ g, ⨆ t : S, ‖∑ i, (t : Fin n → ℝ) i * g i‖ₑ ∂stdGaussianPi n := by
  classical
  refine iSup₂_le fun F hF => ?_
  unfold finSupMean
  split_ifs with hFne
  · have _hproper : Integrable (fun g => F.sup' hFne fun t => gaussProc t g)
        (stdGaussianPi n) := integrable_supLin (fun i => integrable_coord i) hFne
    calc ENNReal.ofReal (∫ g, F.sup' hFne (fun t => gaussProc t g) ∂stdGaussianPi n) ≤
        ‖∫ g, F.sup' hFne (fun t => gaussProc t g) ∂stdGaussianPi n‖ₑ := by
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ ≤ ∫⁻ g, ‖F.sup' hFne (fun t => gaussProc t g)‖ₑ ∂stdGaussianPi n :=
        enorm_integral_le_lintegral_enorm _
      _ ≤ _ := by
        refine lintegral_mono fun g => ?_
        obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup' hFne (fun t => gaussProc t g)
        rw [he]
        exact le_iSup_of_le (⟨t, hF ht⟩ : S) le_rfl
  · simp

/-- A literal-integral Gaussian/Rademacher comparison for the all-law
pre-Gaussian remark (van der Vaart and Wellner (2023), p. 262).
For a symmetric coefficient set containing zero, the expected ACTUAL
Rademacher absolute supremum is at most sqrt(pi/2) times its Gaussian
counterpart. This extends the finite expected-maximum comparison by a
directed finite-subset/finite-sign argument, not by assuming countability
of the indexed function class or finiteness of an entropy integral.
Both sides retain their extended values. -/
theorem lintegral_literal_rademacher_le_gaussian
    (h0 : (0 : Fin n → ℝ) ∈ S) (hneg : ∀ t ∈ S, -t ∈ S) :
    (∫⁻ e, ⨆ t : S, ‖∑ i, (t : Fin n → ℝ) i * boolSign (e i)‖ₑ
      ∂rademacherMeasure n) ≤ ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
        ∫⁻ g, ⨆ t : S, ‖∑ i, (t : Fin n → ℝ) i * g i‖ₑ ∂stdGaussianPi n := by
  refine (literal_rad_absSup_le_bernoulliB h0 hneg).trans
    ((bernoulliB_le_sqrt_mul_gaussianG S).trans ?_)
  exact mul_le_mul' le_rfl (gaussianG_le_literal_gauss_absSup S)

end EmpiricalProcess
