/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianComparison
import Mathlib.Topology.Bases

/-!
# Literal Gaussian comparison on finite-dimensional coefficient images

The finite Sudakov-Fernique comparison, Proposition A.2.5 of van der Vaart
and Wellner (2023), p. 606, is extended to literal absolute suprema over
arbitrary coefficient sets. A countable dense subset of the FIXED joint
finite-dimensional coefficient image supplies monotone convergence; no
countable pointwise approximating subclass of the original data functions
is assumed. This is the comparison step of the all-law remark on p. 262.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open GaussianComparison GaussianApprox
open scoped ENNReal NNReal
variable {n m : ℕ} {S : Set ((Fin n → ℝ) × (Fin m → ℝ))}

private theorem finite_gaussian_absSup_le {J : Type*}
    (h0 : ((0 : Fin n → ℝ), (0 : Fin m → ℝ)) ∈ S)
    (hneg : ∀ p ∈ S, (-p.1, -p.2) ∈ S)
    (hinc : ∀ p q : S, ∑ i, (p.1.1 i - q.1.1 i) ^ 2 ≤
      ∑ j, (p.1.2 j - q.1.2 j) ^ 2) (t : J → S) (T : Finset J) :
    (∫⁻ g, ⨆ j ∈ T, ‖∑ i, (t j).1.1 i * g i‖ₑ ∂gaussPi (Fin n)) ≤
      ∫⁻ g, ⨆ p : S, ‖∑ j, p.1.2 j * g j‖ₑ ∂gaussPi (Fin m) := by
  classical
  let z0 : S := ⟨(0, 0), h0⟩
  let negP : S → S := fun p => ⟨(-p.1.1, -p.1.2), hneg p p.2⟩
  let R : Finset S := insert z0 ((T.image t) ∪ T.image fun j => negP (t j))
  have hR : R.Nonempty := ⟨z0, Finset.mem_insert_self _ _⟩
  let : NeZero R.card := ⟨ne_of_gt (Finset.card_pos.2 hR)⟩
  let e := R.equivFin
  let c : Fin R.card → S := fun j => (e.symm j).1
  let A : Matrix (Fin R.card) (Fin n) ℝ := Matrix.of fun j i => (c j).1.1 i
  let B : Matrix (Fin R.card) (Fin m) ℝ := Matrix.of fun j i => (c j).1.2 i
  let j0 : Fin R.card := e ⟨z0, Finset.mem_insert_self _ _⟩
  have hA0 : ∀ g, 0 ≤ vmax (A *ᵥ g) := by
    intro g
    have he : (A *ᵥ g) j0 = 0 := by
      simp [A, c, j0, z0, Matrix.mulVec, dotProduct]
    exact he ▸ le_vmax (A *ᵥ g) j0
  have hpt : ∀ g, (⨆ j ∈ T, ‖∑ i, (t j).1.1 i * g i‖ₑ) ≤
      ENNReal.ofReal (vmax (A *ᵥ g)) := by
    intro g
    refine iSup₂_le fun j hj => ?_
    have hpos : t j ∈ R :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))
    have hminus : negP (t j) ∈ R :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
    have hp := le_vmax (A *ᵥ g) (e ⟨t j, hpos⟩)
    have hn := le_vmax (A *ᵥ g) (e ⟨negP (t j), hminus⟩)
    have hep : (A *ᵥ g) (e ⟨t j, hpos⟩) = ∑ i, (t j).1.1 i * g i := by
      simp [A, c, Matrix.mulVec, dotProduct]
    have hen : (A *ᵥ g) (e ⟨negP (t j), hminus⟩) = -(∑ i, (t j).1.1 i * g i) := by
      simp [A, c, negP, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
    rw [hep] at hp
    rw [hen] at hn
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, hp⟩)
  have hAB : ∫ g, vmax (A *ᵥ g) ∂gaussPi (Fin n) ≤
      ∫ g, vmax (B *ᵥ g) ∂gaussPi (Fin m) :=
    integral_vmax_mulVec_le A B (fun j k => hinc (c j) (c k))
  calc _ ≤ ∫⁻ g, ENNReal.ofReal (vmax (A *ᵥ g)) ∂gaussPi (Fin n) := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ g, vmax (A *ᵥ g) ∂gaussPi (Fin n)) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_vmax_mulVec A)
        (Eventually.of_forall hA0)).symm
    _ ≤ ENNReal.ofReal (∫ g, vmax (B *ᵥ g) ∂gaussPi (Fin m)) :=
      ENNReal.ofReal_le_ofReal hAB
    _ ≤ ‖∫ g, vmax (B *ᵥ g) ∂gaussPi (Fin m)‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ g, ‖vmax (B *ᵥ g)‖ₑ ∂gaussPi (Fin m) := eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := by
      refine lintegral_mono fun g => ?_
      obtain ⟨j, _hj, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (B *ᵥ g)
      change ‖Finset.univ.sup' Finset.univ_nonempty (B *ᵥ g)‖ₑ ≤ _
      rw [he]
      exact le_iSup_of_le (c j) le_rfl

private theorem exists_countable_joint_norming (S : Set ((Fin n → ℝ) × (Fin m → ℝ))) :
    ∃ D : Set ((Fin n → ℝ) × (Fin m → ℝ)), D.Countable ∧ D ⊆ S ∧
      ∀ g : Fin n → ℝ,
        (⨆ p : S, ENNReal.ofReal |∑ i, p.1.1 i * g i|) =
          ⨆ p : D, ENNReal.ofReal |∑ i, p.1.1 i * g i| := by
  obtain ⟨D, hDc, hDS, hSD⟩ := TopologicalSpace.exists_countable_dense_subset S
  refine ⟨D, hDc, hDS, fun g => ?_⟩
  let φ : (Fin n → ℝ) × (Fin m → ℝ) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal |∑ i, p.1 i * g i|
  have hc : Continuous φ := by
    unfold φ
    exact ENNReal.continuous_ofReal.comp (continuous_abs.comp (by fun_prop))
  have hclosed : IsClosed {p | φ p ≤ ⨆ d : D, φ d.1} := isClosed_le hc continuous_const
  have hDle : D ⊆ {p | φ p ≤ ⨆ d : D, φ d.1} :=
    fun p hp => le_iSup (fun d : D => φ d.1) ⟨p, hp⟩
  have hSle := hSD.trans (closure_minimal hDle hclosed)
  exact le_antisymm (iSup_le fun p => hSle p.2)
    (iSup_le fun p => le_iSup (fun s : S => φ s.1) ⟨p.1, hDS p.2⟩)

/-- Proposition A.2.5 (van der Vaart and Wellner (2023), p. 606),
literal-integral absolute-sup comparison on arbitrary finite-dimensional
joint coefficient images, used in the all-law remark on p. 262.
The coefficient set contains zero and is symmetric; ALL signed increment
variances are dominated. A countable norming subset is DERIVED only in the
fixed joint coefficient image, not assumed for the original data functions.
The Gaussian suprema and expectations retain extended values. -/
theorem lintegral_literal_gaussian_absSup_le
    (h0 : ((0 : Fin n → ℝ), (0 : Fin m → ℝ)) ∈ S)
    (hneg : ∀ p ∈ S, (-p.1, -p.2) ∈ S)
    (hinc : ∀ p q : S, ∑ i, (p.1.1 i - q.1.1 i) ^ 2 ≤
      ∑ j, (p.1.2 j - q.1.2 j) ^ 2) :
    (∫⁻ g, ⨆ p : S, ‖∑ i, p.1.1 i * g i‖ₑ ∂gaussPi (Fin n)) ≤
      ∫⁻ g, ⨆ p : S, ‖∑ j, p.1.2 j * g j‖ₑ ∂gaussPi (Fin m) := by
  classical
  obtain ⟨D, hDc, hDS, hnorm⟩ := exists_countable_joint_norming S
  let : Countable D := hDc.to_subtype
  let t : D → S := fun p => ⟨p.1, hDS p.2⟩
  let f (T : Finset D) (g : Fin n → ℝ) : ℝ≥0∞ :=
    ⨆ p ∈ T, ‖∑ i, p.1.1 i * g i‖ₑ
  have hfm : ∀ T : Finset D, Measurable (f T) := by
    intro T
    exact Measurable.iSup fun p => Measurable.iSup fun _hp =>
      (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _).enorm
  have hdir : Directed (· ≤ ·) f := by
    intro F G
    exact ⟨F ∪ G, fun g => biSup_mono fun p hp => Finset.mem_union_left _ hp,
      fun g => biSup_mono fun p hp => Finset.mem_union_right _ hp⟩
  have hpoint : ∀ g, (⨆ p : S, ‖∑ i, p.1.1 i * g i‖ₑ) = ⨆ T : Finset D, f T g := by
    intro g
    simp only [f, Real.eNorm_eq_ofReal_abs]
    rw [hnorm]
    exact iSup_eq_iSup_finset _
  calc _ = ∫⁻ g, ⨆ T : Finset D, f T g ∂gaussPi (Fin n) := lintegral_congr hpoint
    _ = ⨆ T : Finset D, ∫⁻ g, f T g ∂gaussPi (Fin n) :=
      lintegral_iSup_directed_of_measurable hfm hdir
    _ ≤ _ := iSup_le fun T => finite_gaussian_absSup_le h0 hneg hinc t T

end EmpiricalProcess
