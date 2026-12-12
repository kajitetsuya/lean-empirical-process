/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CanonicalModulusAnchors
import Mathlib.Probability.Moments.Variance

/-!
# Outer-probability canonical-modulus transfer

Deterministic actual-pair anchors transfer empirical equicontinuity without
requiring measurability of the full localized class. This extends the modulus
arguments in van der Vaart and Wellner (2023), Theorem 2.8.2, pp. 259–261.
Scalar increments have proper L2 moments and zero means before Chebyshev is
used. The random path itself need not be measurable.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

private theorem modulus_event_subset_anchor_union {Ω T : Type*} (X : Ω → LInf T)
    (A : Finset (T × T)) (d ρ : T → T → ℝ≥0∞) (ε δ : ℝ≥0∞)
    (hM : ∀ z : LInf T, lInfModulus ρ δ z ≤ 2 * lInfModulus d ε z +
      ⨆ p ∈ A, ENNReal.ofReal |z p.1 - z p.2|) {x : ℝ} (hx : 0 < x) :
    {ω | ENNReal.ofReal x < lInfModulus ρ δ (X ω)} ⊆
      {ω | ENNReal.ofReal (x / 4) < lInfModulus d ε (X ω)} ∪
        ⋃ p ∈ A, {ω | x / 2 < |X ω p.1 - X ω p.2|} := by
  intro ω hω
  by_cases hOld : ENNReal.ofReal (x / 4) < lInfModulus d ε (X ω)
  · exact Or.inl hOld
  by_cases hA : ∃ p ∈ A, x / 2 < |X ω p.1 - X ω p.2|
  · obtain ⟨p, hp, hlarge⟩ := hA
    exact Or.inr (mem_iUnion₂.2 ⟨p, hp, hlarge⟩)
  have hOld' : lInfModulus d ε (X ω) ≤ ENNReal.ofReal (x / 4) := not_lt.1 hOld
  have hAnchor : (⨆ p ∈ A, ENNReal.ofReal |X ω p.1 - X ω p.2|) ≤
      ENNReal.ofReal (x / 2) := by
    refine iSup₂_le fun p hp => ENNReal.ofReal_le_ofReal ?_
    exact le_of_not_gt fun h => hA ⟨p, hp, h⟩
  have hsum : 2 * ENNReal.ofReal (x / 4) + ENNReal.ofReal (x / 2) =
      ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hb : lInfModulus ρ δ (X ω) ≤ ENNReal.ofReal x :=
    (hM (X ω)).trans ((add_le_add
      (mul_le_mul_of_nonneg_left hOld' (by norm_num)) hAnchor).trans_eq hsum)
  exact False.elim ((not_lt_of_ge hb) hω)

/-- Outer-probability canonical-modulus transfer through a finite deterministic
cover, an extension of Theorem 2.8.2's equicontinuity arguments (van der Vaart
and Wellner (2023), pp. 259–261). Actual rho-small increments are in L2, have
mean zero and variance at most delta squared. There are at most card(S)^2
actual anchors. No measurability of the full modulus, localized index class or
random path is imposed; only the proper scalar moments used by Chebyshev.
The old modulus is tested at x/4 and anchors at x/2. -/
theorem measure_lInfModulus_le_of_finite_cover {Ω T C : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → LInf T)
    (S : Finset C) (cell : C → Set T) (d ρ : T → T → ℝ≥0∞) (ε : ℝ≥0∞)
    {δ x : ℝ} (hx : 0 < x)
    (hcover : ∀ t, ∃ c ∈ S, t ∈ cell c)
    (hdiam : ∀ c ∈ S, ∀ s ∈ cell c, ∀ t ∈ cell c, d s t < ε)
    (hinc : ∀ s t, ρ s t < ENNReal.ofReal δ →
      MemLp (fun ω => X ω s - X ω t) 2 μ ∧
        (∫ ω, X ω s - X ω t ∂μ) = 0 ∧ Var[fun ω => X ω s - X ω t; μ] ≤ δ ^ 2) :
    μ {ω | ENNReal.ofReal x < lInfModulus ρ (ENNReal.ofReal δ) (X ω)} ≤
      μ {ω | ENNReal.ofReal (x / 4) < lInfModulus d ε (X ω)} +
        ENNReal.ofReal (4 * (S.card : ℝ) ^ 2 * δ ^ 2 / x ^ 2) := by
  classical
  obtain ⟨A, hcard, hclose, -, hM⟩ :=
    exists_finite_anchor_modulus_le S cell d ρ ε (ENNReal.ofReal δ) hcover hdiam
  have hsub := modulus_event_subset_anchor_union X A d ρ ε (ENNReal.ofReal δ) hM hx
  have hTail : ∀ p ∈ A, μ {ω | x / 2 < |X ω p.1 - X ω p.2|} ≤
      ENNReal.ofReal (4 * δ ^ 2 / x ^ 2) := by
    intro p hp
    obtain ⟨h2, h0, hV⟩ := hinc _ _ (hclose p hp)
    have hCheb := meas_ge_le_variance_div_sq h2 (by positivity : 0 < x / 2)
    rw [h0] at hCheb
    simp only [sub_zero] at hCheb
    have he : δ ^ 2 / (x / 2) ^ 2 = 4 * δ ^ 2 / x ^ 2 := by
      field_simp [hx.ne']; ring
    refine (measure_mono fun ω hω => ?_).trans (hCheb.trans ?_)
    · change x / 2 < |X ω p.1 - X ω p.2| at hω
      exact hω.le
    · apply ENNReal.ofReal_le_ofReal
      rw [← he]
      exact div_le_div_of_nonneg_right hV (sq_nonneg _)
  have hSum : (∑ _p ∈ A, ENNReal.ofReal (4 * δ ^ 2 / x ^ 2)) ≤
      ENNReal.ofReal (4 * (S.card : ℝ) ^ 2 * δ ^ 2 / x ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hc : (A.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast hcard
    have h := mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ 4 * δ ^ 2 / x ^ 2)
    convert h using 1; ring
  calc μ {ω | ENNReal.ofReal x < lInfModulus ρ (ENNReal.ofReal δ) (X ω)} ≤
      μ {ω | ENNReal.ofReal (x / 4) < lInfModulus d ε (X ω)} +
        ∑ p ∈ A, μ {ω | x / 2 < |X ω p.1 - X ω p.2|} :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    _ ≤ μ {ω | ENNReal.ofReal (x / 4) < lInfModulus d ε (X ω)} +
        ∑ _p ∈ A, ENNReal.ofReal (4 * δ ^ 2 / x ^ 2) :=
      add_le_add le_rfl (Finset.sum_le_sum hTail)
    _ ≤ _ := add_le_add le_rfl hSum

end EmpiricalProcess
