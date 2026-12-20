/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.ConvexSets
import EmpiricalProcess.Donsker.PartitionExamples

/-!
# Closed convex sets in the plane (Example 2.10.29)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
Example 2.10.29 (p. 294): partition `ℝ²` into squares `𝒳ⱼ` of a fixed size; the class of closed
convex subsets of `ℝ²` is `P`-Donsker for every probability measure `P` with a density `p` such
that `∑ⱼ ‖p‖_{𝒳ⱼ}^{1/2} < ∞`.

## Main results

* `squareCell`: the half-open squares `[s i, s(i + 1)) × [s j, s(j + 1))`, `(i, j) ∈ ℤ²`,
  enumerated by `ℕ`; they partition `ℝ²` (`pairwise_disjoint_squareCell`,
  `iUnion_squareCell`).
* `isDonskerL2_closedConvex`: **Example 2.10.29**, with the density condition in the measure form
  `P(𝒳ⱼ ∩ A) ≤ Mⱼ λ(A)` and `∑ⱼ Mⱼ^{1/2} < ∞`.
* `isDonskerL2_closedConvex_of_density`: the book's form, for `P = p · λ` with `p ≤ Mⱼ` on
  `𝒳ⱼ` and `∑ⱼ Mⱼ^{1/2} < ∞`.
* `isDonskerL2_closedConvex_uniform`: the uniform law on the unit square.

The proof combines Theorem 2.10.27 in the form `isDonskerL2_of_partition_uniformBracketing` with
the bracketing integral bound `J̃_[](r, {1_{C ∩ 𝒳ⱼ}}, L₂(P)) ≤ 3433 r` for
`r ≥ s Mⱼ^{1/2}` (`l2BracketingIntegral_convexInter_le`).

## Deviations from the book

* The bracketing bound for convex sets used here is `log N_[](ε) ≲ ε^{−5/3}` (lattice polygons
  and Jarník's bound), not the book's `ε^{−1}` from Bronštein's Lemma 2.7.12; both give a finite
  bracketing integral. The route through Bronštein's bound, for general partitions into cells of
  bounded size, is `isDonskerL2_closedConvex_of_partition`
  (`EmpiricalProcess.Donsker.ConvexSetsBronstein`).
* The book's sufficient condition that `[(1 + |x|)(1 + |y|)]^{2+δ} p(x, y)` be bounded is
  `isDonskerL2_closedConvex_of_decay` (`EmpiricalProcess.Donsker.ConvexSetsBronstein`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace EmpiricalProcess

/-! ### The partition into squares -/

/-- The enumeration of `ℤ²` by `ℕ` used for the squares. -/
noncomputable def squareIndex : ℕ ≃ ℤ × ℤ := (Denumerable.eqv (ℤ × ℤ)).symm

/-- The half-open square `[s i, s(i + 1)) × [s j, s(j + 1))` with `(i, j) = squareIndex k`. -/
noncomputable def squareCell (s : ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  Ico (s * (squareIndex k).1) (s * ((squareIndex k).1 + 1)) ×ˢ
    Ico (s * (squareIndex k).2) (s * ((squareIndex k).2 + 1))

theorem measurableSet_squareCell (s : ℝ) (k : ℕ) : MeasurableSet (squareCell s k) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem mem_squareCell_iff {s : ℝ} (hs : 0 < s) {k : ℕ} {z : ℝ × ℝ} :
    z ∈ squareCell s k ↔ (⌊z.1 / s⌋, ⌊z.2 / s⌋) = squareIndex k := by
  simp only [squareCell, mem_prod, mem_Ico, Prod.ext_iff, Int.floor_eq_iff, le_div_iff₀ hs,
    div_lt_iff₀ hs]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem pairwise_disjoint_squareCell {s : ℝ} (hs : 0 < s) :
    Pairwise (Function.onFun Disjoint (squareCell s)) := by
  intro k l hkl
  refine Set.disjoint_left.2 fun z hk hl => hkl (squareIndex.injective ?_)
  rw [← (mem_squareCell_iff hs).1 hk, ← (mem_squareCell_iff hs).1 hl]

theorem iUnion_squareCell {s : ℝ} (hs : 0 < s) : ⋃ k, squareCell s k = univ := by
  refine eq_univ_of_forall fun z => mem_iUnion.2 ⟨squareIndex.symm (⌊z.1 / s⌋, ⌊z.2 / s⌋), ?_⟩
  rw [mem_squareCell_iff hs, Equiv.apply_symm_apply]

theorem squareCell_subset_Icc {s : ℝ} (k : ℕ) :
    squareCell s k ⊆ Icc (s * (squareIndex k).1) (s * (squareIndex k).1 + s) ×ˢ
      Icc (s * (squareIndex k).2) (s * (squareIndex k).2 + s) := by
  intro z hz
  simp only [squareCell, mem_prod, mem_Ico] at hz
  simp only [mem_prod, mem_Icc]
  refine ⟨⟨hz.1.1, ?_⟩, hz.2.1, ?_⟩ <;> linarith [hz.1.2, hz.2.2]

theorem volume_squareCell {s : ℝ} (hs : 0 < s) (k : ℕ) :
    volume (squareCell s k) = ENNReal.ofReal (s ^ 2) := by
  rw [squareCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    ← ENNReal.ofReal_mul (by nlinarith)]
  congr 1; ring

/-! ### Example 2.10.29 -/

/-- The class of indicators of closed convex subsets of `ℝ²`. -/
noncomputable def closedConvexClass : Set (ℝ × ℝ → ℝ) :=
  (fun C => C.indicator (1 : ℝ × ℝ → ℝ)) '' {C | IsClosed C ∧ Convex ℝ C}

/-- **Example 2.10.29** (p. 294), measure form. Let `𝒳ₖ` be the squares of side `s > 0`
(`squareCell`) and `P` a probability measure on `ℝ²` with `P(𝒳ₖ ∩ A) ≤ Mₖ λ(A)` for all
measurable `A`, where `Mₖ ≥ 0` and `∑ₖ Mₖ^{1/2} < ∞`. Then the closed convex subsets of `ℝ²`
form a `P`-Donsker class. For `P` with density `p`, `Mₖ = sup_{𝒳ₖ} p` is the book's
`‖p‖_{𝒳ₖ}` (`isDonskerL2_closedConvex_of_density`). The book's "in particular" sufficient
condition (`[(1 + |x|)(1 + |y|)]^{2+δ} p(x, y)` bounded) is
`isDonskerL2_closedConvex_of_decay`.

Proof: Theorem 2.10.27 (`isDonskerL2_of_partition_uniformBracketing`) with envelope `1`,
radii `rₖ = s Mₖ^{1/2} + 2^{−k}` and the bracketing integral bound
`J̃_[](rₖ, {1_{C ∩ 𝒳ₖ}}, L₂(P)) ≤ 3433 rₖ` (`l2BracketingIntegral_convexInter_le`). -/
theorem isDonskerL2_closedConvex (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] {s : ℝ}
    (hs : 0 < s) {M : ℕ → ℝ} (hM0 : ∀ k, 0 ≤ M k)
    (hP : ∀ k A, MeasurableSet A → P (squareCell s k ∩ A) ≤ ENNReal.ofReal (M k) * volume A)
    (hsum : Summable fun k => √(M k)) :
    IsDonskerL2 P closedConvexClass := by
  set r : ℕ → ℝ := fun k => s * √(M k) + (1 / 2 : ℝ) ^ k with hr
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hrs : ∀ k, s * √(M k) ≤ r k := fun k => by
    simp only [hr]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  have hrsum : Summable r :=
    (hsum.mul_left s).add (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine isDonskerL2_of_partition_uniformBracketing (measurableSet_squareCell s)
    (pairwise_disjoint_squareCell hs) (iUnion_squareCell hs) ?_ (F := fun _ => 1)
    measurable_const ?_ hr0 (fun k => ?_) (C := 3433) (fun k => ?_) hrsum
  · rintro _ ⟨C, ⟨hCc, -⟩, rfl⟩
    exact measurable_const.indicator hCc.measurableSet
  · rintro _ ⟨C, -, rfl⟩ z
    by_cases hz : z ∈ C <;> simp [hz]
  · -- the envelope on a cell
    rw [eLpNorm_indicator_const (measurableSet_squareCell s k).nullMeasurableSet two_ne_zero
      ENNReal.ofNat_ne_top, eNorm_one, one_mul]
    have hPk : P (squareCell s k) ≤ ENNReal.ofReal (M k * s ^ 2) := by
      have := hP k (squareCell s k) (measurableSet_squareCell s k)
      rwa [inter_self, volume_squareCell hs, ← ENNReal.ofReal_mul (hM0 k)] at this
    calc P (squareCell s k) ^ (1 / (2 : ℝ≥0∞).toReal)
        ≤ ENNReal.ofReal (M k * s ^ 2) ^ (1 / (2 : ℝ≥0∞).toReal) :=
          ENNReal.rpow_le_rpow hPk (by norm_num)
      _ = ENNReal.ofReal (s * √(M k)) := by
          rw [ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hM0 k) (sq_nonneg s))
              (by norm_num),
            ← Real.sqrt_eq_rpow, Real.sqrt_mul (hM0 k), Real.sqrt_sq hs.le, mul_comm]
      _ ≤ ENNReal.ofReal (r k) := ENNReal.ofReal_le_ofReal (hrs k)
  · -- the bracketing integral on a cell
    have himg : (fun f => (squareCell s k).indicator f) '' closedConvexClass =
        (fun C => (C ∩ squareCell s k).indicator (1 : ℝ × ℝ → ℝ)) ''
          {C | IsClosed C ∧ Convex ℝ C} := by
      ext f
      simp only [closedConvexClass, mem_image, exists_exists_and_eq_and,
        Set.indicator_indicator, inter_comm]
    rw [himg]
    refine l2BracketingIntegral_convexInter_le (measurableSet_squareCell s k) hs
      (squareCell_subset_Icc k) (hM0 k) (hP k) (hr0 k) ?_
    have h1 : (s * √(M k)) ^ 2 = M k * s ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hM0 k)]; ring
    have h2 : 0 ≤ s * √(M k) := by positivity
    nlinarith [hrs k]

/-- **Example 2.10.29** (p. 294), density form: if `P = p · λ` is a probability measure on
`ℝ²` with `p ≤ Mₖ` on the square `𝒳ₖ` of side `s > 0` and `∑ₖ Mₖ^{1/2} < ∞`, then the closed
convex subsets of `ℝ²` form a `P`-Donsker class. The book's "in particular" sufficient
condition (`[(1 + |x|)(1 + |y|)]^{2+δ} p` bounded) is `isDonskerL2_closedConvex_of_decay`. -/
theorem isDonskerL2_closedConvex_of_density {p : ℝ × ℝ → ℝ≥0∞}
    [IsProbabilityMeasure (volume.withDensity p)] {s : ℝ} (hs : 0 < s) {M : ℕ → ℝ}
    (hM0 : ∀ k, 0 ≤ M k) (hpM : ∀ k, ∀ z ∈ squareCell s k, p z ≤ ENNReal.ofReal (M k))
    (hsum : Summable fun k => √(M k)) :
    IsDonskerL2 (volume.withDensity p) closedConvexClass := by
  refine isDonskerL2_closedConvex _ hs hM0 (fun k A hA => ?_) hsum
  have hm := (measurableSet_squareCell s k).inter hA
  rw [withDensity_apply _ hm]
  calc ∫⁻ z in squareCell s k ∩ A, p z
      ≤ ∫⁻ _ in squareCell s k ∩ A, ENNReal.ofReal (M k) :=
        setLIntegral_mono measurable_const fun z hz => hpM k z hz.1
    _ = ENNReal.ofReal (M k) * volume (squareCell s k ∩ A) := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ENNReal.ofReal (M k) * volume A := by gcongr; exact inter_subset_right

/-- The uniform law on `[0, 1)²`. -/
noncomputable def uniformUnitSquare : Measure (ℝ × ℝ) :=
  volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure uniformUnitSquare := by
  constructor
  rw [uniformUnitSquare, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico]
  simp

/-- **Example 2.10.29, an instance**: the closed convex subsets of `ℝ²` form a Donsker class
for the uniform law on the unit square (squares of side `1`, `M = 1` on the cell `[0, 1)²` and
`0` elsewhere). This instance is checked directly; an instance with unbounded support through
the book's "in particular" condition is `isDonskerL2_closedConvex_productTail`
(`EmpiricalProcess.Donsker.ConvexSetsBronstein`). -/
theorem isDonskerL2_closedConvex_uniform :
    IsDonskerL2 uniformUnitSquare closedConvexClass := by
  classical
  set k₀ := squareIndex.symm (0, 0) with hk₀
  have hcell : squareCell 1 k₀ = Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
    simp [squareCell, hk₀]
  refine isDonskerL2_closedConvex _ one_pos (M := fun k => if k = k₀ then 1 else 0)
    (fun k => by split_ifs <;> norm_num) (fun k A hA => ?_) ?_
  · rw [uniformUnitSquare, Measure.restrict_apply ((measurableSet_squareCell 1 k).inter hA)]
    split_ifs with hk
    · rw [hk, hcell, ENNReal.ofReal_one, one_mul]
      exact measure_mono fun z hz => hz.1.2
    · have : squareCell 1 k ∩ A ∩ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) = ∅ := by
        rw [← hcell]
        refine eq_empty_of_forall_notMem fun z hz => ?_
        exact Set.disjoint_left.1 (pairwise_disjoint_squareCell one_pos hk) hz.1.1 hz.2
      rw [this]; simp
  · refine summable_of_ne_finset_zero (s := {k₀}) fun k hk => ?_
    rw [Finset.mem_singleton] at hk
    simp [hk]

end EmpiricalProcess
