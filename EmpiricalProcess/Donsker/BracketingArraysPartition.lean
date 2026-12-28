/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.ChangingClassesNormalized
import EmpiricalProcess.Weak.BoundedFunctions
import Mathlib.Topology.MetricSpace.PiNat

/-!
# The partition form of `N_[](ε, 𝓕, Lⁿ₂)` and partitions independent of `n` (Theorem 2.11.9)

van der Vaart and Wellner (2023), §2.11.2, pp. 301–302. For independent processes
`Z_{n1}, …, Z_{nmₙ}` indexed by `T` (`Z_{ni}(t) = Z n i (xᵢ, t)` on `(𝒳ₙ^{mₙ}, ⊗ᵢ P_{ni})`, the
convention of `EmpiricalProcess.Donsker.BracketingArrays`), the book defines `N_[](ε, 𝓕, Lⁿ₂)`
as the least number of sets in a partition `T = ∪ⱼ Tⱼ` with
`∑ᵢ E* sup_{s,t ∈ Tⱼ} |Z_{ni}(s) − Z_{ni}(t)|² ≤ ε²` for every `j` (p. 301). The library's
Theorem 2.11.9 (`asymptoticallyEquicontinuous_of_bracketing`) uses `L₂(νₙ)` brackets of the
functions `(i, y) ↦ Z_{ni}(y, t)` instead (`arrayMeasure`, `arrayClass`).

## Main declarations

* `arrayOscSq`, `IsArrayPartition`, `arrayPartitionNumber`: the book's partitions and the
  partition form of `N_[](ε, 𝓕, Lⁿ₂)`.
* `arrayPartitionNumber_le_l2BracketingNumber`: brackets give partitions,
  `N_part(ε) ≤ N_[](ε, 𝓩, L₂(ν))`.
* `l2BracketingNumber_le_of_isArrayPartition`, `l2BracketingNumber_le_arrayPartitionNumber`:
  partitions give brackets of twice the width, `N_[](ε', 𝓩, L₂(ν)) ≤ N_part(ε)` for `2ε < ε'`,
  given finite second moments and a measurable real envelope.
* `l2BracketingIntegral_le_of_bracketingNumber_le`: the resulting comparison of entropy integrals.
* `tendsto_partitionIntegral_of_l2BracketingIntegral`: the bracket entropy condition implies the
  partition one.
* `asymptoticallyEquicontinuous_of_partitionBracketing_of_tendsto`,
  `exists_weakConv_of_partitionBracketing`: **Theorem 2.11.9 with the book's partition form of
  the bracketing numbers**.
* `labelPseudoMetric`: the semimetric `(1/2)^k`, `k` the first level at which two points have
  different labels, for a sequence of labelings of `T`.
* `partitionCondition_of_uniformPartitions`, `exists_weakConv_of_uniformPartitions`: **the
  remark after Theorem 2.11.9** (p. 302): if the partitions can be chosen independent of `n`, the
  second display of Theorem 2.11.9 is unnecessary.

## Relation to the book

* The book identifies the partition and bracket forms only implicitly ("bracketing numbers").
  Here the comparison is proved in both directions: `N_part(ε) ≤ N_[](ε)` and
  `N_[](ε') ≤ N_part(ε)` for `2ε < ε'` (brackets have size `< ε`, partitions `≤ ε²`, hence the
  strict inequality). The second direction needs finite second moments `E Z_{ni}(t)² < ∞` (the
  book's standing assumption in Theorem 2.11.9) and a measurable real envelope
  `F_{ni} ≥ |Z_{ni}(·, t)|` (present in Theorem 2.11.9 through the Lindeberg condition). Without a
  real envelope it can fail, because the book's brackets are elements of `L₂` while the library's
  are pointwise. For example (not formalized), let `m = 1`, `P` the uniform law on `[0, 1]` and
  `W(y, t) = t 1{y = 0}`, `t ∈ ℕ`: every `W(·, t)` is `0` almost surely, so one cell is a
  partition at every level (its oscillation is `0` off the null set `{0}`, so its outer integral
  is `0`) and the second moments are finite, but no finite family of real brackets covers the
  values `W(0, t) = t`.
* The book's integrand is `√(log N)` (`sqrtLogIntegrand`); the partition forms of Theorem 2.11.9
  are stated with it.
* **The remark on p. 302.** If for every `ε > 0` one partition `T = ∪_{j<N(ε)} T_{εj}` works for
  all large `n` (uniformly in `ε`) and `∫₀^{δₙ} √(log N(ε)) dε → 0` for every `δₙ ↓ 0`, then
  neither the second display nor the semimetric `ρ` is needed. The proof is the library's own:
  the labelings at the levels `2^{-k}` define a semimetric (`labelPseudoMetric`) for which `T` is
  totally bounded and the second display holds automatically, and Theorem 2.11.9 is applied with
  it. The conclusion is the finite-partition condition (1.5.5) of Theorem 1.5.6
  (`PartitionCondition`), which with tight coordinates gives asymptotic tightness, and weak
  convergence given convergence of the marginals. No metric on `T` appears in the statement.
* **Not formalized:** the `L₂,∞` refinement of Theorem 2.11.9 with `n`-dependent partitions
  (p. 302) and the majorizing-measure condition (2.11.10). Related versions:
  `EmpiricalProcess.Donsker.MajorizingBracketCLT` (fixed admissible partitions with weak-`L₂`
  brackets) and `EmpiricalProcess.Donsker.GaussianDominatedCLT` (the ball condition (2.11.22)).

## Non-vacuity

* `partitionCondition_signSin`: for `Z_{ni}(y, t) = (−1)^t sin(y)/√n` on the infinite index set
  `ℕ` (uniform law on `[0, 1]`) every hypothesis of `partitionCondition_of_uniformPartitions`
  holds, with the partition `{even, odd}` at every level.
* The partition entropy condition follows from the bracket one
  (`tendsto_partitionIntegral_of_l2BracketingIntegral`).
* `EmpiricalProcess.Donsker.BracketingArraysPartitionExamples`: the empirical distribution
  function on `[0, 1]` (`Z_{ni}(y, t) = 1{y ≤ t}/√n`, uniform law) satisfies all hypotheses of
  `asymptoticallyEquicontinuous_of_partitionBracketing_of_tendsto`, and, with fixed partitions
  into `⌊ε⁻²⌋ + 2` intervals, all hypotheses of `partitionCondition_of_uniformPartitions`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Partitions and the partition form of the bracketing number -/

section Partition

variable {T : Type*} {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}

/-- The squared oscillation `sup_{s,t ∈ A} |Wᵢ(y, s) − Wᵢ(y, t)|²` of the `i`th process over a set
`A ⊆ T`, in extended values (`0` for empty `A`). -/
noncomputable def arrayOscSq (W : Fin m → 𝒳 → T → ℝ) (A : Set T) (i : Fin m) (y : 𝒳) :
    ℝ≥0∞ :=
  ⨆ (s ∈ A) (t ∈ A), ENNReal.ofReal ((W i y s - W i y t) ^ 2)

/-- A partition `T = ∪ⱼ c⁻¹{j}` (cell map `c : T → Fin N`) at level `ε` in the sense of the
book's `N_[](ε, 𝓕, Lⁿ₂)` (van der Vaart and Wellner (2023), p. 301):
`∑ᵢ E* sup_{s,t ∈ c⁻¹{j}} |Wᵢ(s) − Wᵢ(t)|² ≤ ε²` for every `j`, with `E*` the outer integral.
Here `E*` is taken on the factor `(𝒳, Pᵢ)`, the book's on the product `⊗ᵢ Pᵢ`; the two agree
because coordinate projections on a product probability space are perfect (Lemma 1.2.5, p. 10). -/
def IsArrayPartition (P : Fin m → Measure 𝒳) (W : Fin m → 𝒳 → T → ℝ) (ε : ℝ≥0∞) {N : ℕ}
    (c : T → Fin N) : Prop :=
  ∀ j, ∑ i, outerLIntegral (P i) (arrayOscSq W (c ⁻¹' {j}) i) ≤ ε ^ 2

/-- **The partition form of `N_[](ε, 𝓕, Lⁿ₂)`** (van der Vaart and Wellner (2023), p. 301): the
least number of sets in a partition at level `ε` (`IsArrayPartition`), `⊤` if there is no finite
one. -/
noncomputable def arrayPartitionNumber (P : Fin m → Measure 𝒳) (W : Fin m → 𝒳 → T → ℝ)
    (ε : ℝ≥0∞) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : ∃ c : T → Fin N, IsArrayPartition P W ε c), (N : ℕ∞)

theorem arrayPartitionNumber_le {P : Fin m → Measure 𝒳} {W : Fin m → 𝒳 → T → ℝ} {ε : ℝ≥0∞}
    {N : ℕ} {c : T → Fin N} (hc : IsArrayPartition P W ε c) : arrayPartitionNumber P W ε ≤ N :=
  iInf₂_le_of_le N ⟨c, hc⟩ le_rfl

omit [MeasurableSpace 𝒳] in
theorem ofReal_sq_le_arrayOscSq (W : Fin m → 𝒳 → T → ℝ) {A : Set T} {s t : T} (hs : s ∈ A)
    (ht : t ∈ A) (i : Fin m) (y : 𝒳) :
    ENNReal.ofReal ((W i y s - W i y t) ^ 2) ≤ arrayOscSq W A i y :=
  le_iSup₂_of_le s hs (le_iSup₂_of_le t ht le_rfl)

/-- `∑ᵢ ∫ g(i, ·)² dPᵢ = ‖g‖²_{L₂(ν)}` for `ν = arrayMeasure P`, in extended values. -/
theorem sum_lintegral_ofReal_sq_eq (P : Fin m → Measure 𝒳) {g : Fin m × 𝒳 → ℝ}
    (hg : Measurable g) :
    ∑ i, ∫⁻ y, ENNReal.ofReal (g (i, y) ^ 2) ∂P i = eLpNorm g 2 (arrayMeasure P) ^ 2 := by
  rw [eLpNorm_arrayMeasure P hg]
  simp_rw [enorm_rpow_two_eq_ofReal_sq]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- A measurable function on `{1, …, m} × 𝒳` whose slices are in `L₂(Pᵢ)` is in `L₂(ν)`. -/
theorem memLp_arrayMeasure (P : Fin m → Measure 𝒳) {g : Fin m × 𝒳 → ℝ} (hg : Measurable g)
    (hgi : ∀ i, MemLp (fun y => g (i, y)) 2 (P i)) : MemLp g 2 (arrayMeasure P) := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_arrayMeasure P hg]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.sum_ne_top.2 fun i _ => ?_)
  have h := (hgi i).eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (show AEStronglyMeasurable (fun y => g (i, y)) (P i) from
      (hg.comp measurable_prodMk_left).aestronglyMeasurable), ENNReal.toReal_ofNat] at h
  exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h).ne

/-- **Brackets give partitions** (the comparison behind the book's `N_[](ε, 𝓕, Lⁿ₂)`, p. 301):
a cover of `{(i, y) ↦ Wᵢ(y, t)}` by `N` brackets of `L₂(ν)`-size `< ε` gives a partition of `T`
into `N` sets at level `ε` (each `t` in the cell of a bracket containing it). -/
theorem arrayPartitionNumber_le_l2BracketingNumber (P : Fin m → Measure 𝒳)
    (W : Fin m → 𝒳 → T → ℝ) (ε : ℝ≥0∞) :
    arrayPartitionNumber P W ε ≤ l2BracketingNumber (arrayMeasure P) ε (arrayClass W) := by
  classical
  refine le_iInf₂ fun N ⟨b, hb⟩ => arrayPartitionNumber_le (c := fun t =>
    Classical.choose (hb.2 _ ⟨t, rfl⟩)) fun j => ?_
  obtain ⟨⟨hl, hu, -, -⟩, -, hs⟩ := hb.1 j
  have hm : Measurable ((b j).2 - (b j).1) := hu.sub hl
  calc ∑ i, outerLIntegral (P i) (arrayOscSq W _ i)
      ≤ ∑ i, ∫⁻ y, ENNReal.ofReal (((b j).2 - (b j).1) (i, y) ^ 2) ∂P i := by
        refine Finset.sum_le_sum fun i _ => outerLIntegral_le_lintegral
          (((hm.comp measurable_prodMk_left).pow_const 2).ennreal_ofReal) fun y => ?_
        refine iSup₂_le fun s hs' => iSup₂_le fun t ht' => ENNReal.ofReal_le_ofReal ?_
        have hs1 := Classical.choose_spec (hb.2 _ ⟨s, rfl⟩)
        have ht1 := Classical.choose_spec (hb.2 _ ⟨t, rfl⟩)
        rw [mem_preimage, mem_singleton_iff] at hs' ht'
        rw [hs'] at hs1
        rw [ht'] at ht1
        have a1 := hs1.1 (i, y)
        have a2 := hs1.2 (i, y)
        have a3 := ht1.1 (i, y)
        have a4 := ht1.2 (i, y)
        simp only [Pi.sub_apply] at a1 a2 a3 a4 ⊢
        nlinarith
    _ = eLpNorm ((b j).2 - (b j).1) 2 (arrayMeasure P) ^ 2 := sum_lintegral_ofReal_sq_eq P hm
    _ ≤ ε ^ 2 := by
        gcongr
        exact hs.le

/-- **The majorant of the oscillation on a cell** (proof of
`l2BracketingNumber_le_of_isArrayPartition`): on a cell `c⁻¹{j}` of a partition at level `ε`
there is a measurable `Δ ≥ 0` on `{1, …, m} × 𝒳` with `|Wᵢ(y, s) − Wᵢ(y, t)| ≤ Δ(i, y)` for `s, t`
in the cell and `‖Δ‖_{L₂(ν)} ≤ ε`: `Δ²` is the measurable cover of the squared oscillation,
truncated at `(2Fᵢ)²` to keep it finite. -/
theorem exists_cell_majorant (P : Fin m → Measure 𝒳) [∀ i, IsFiniteMeasure (P i)]
    {W : Fin m → 𝒳 → T → ℝ} {F : Fin m → 𝒳 → ℝ} (hFm : ∀ i, Measurable (F i))
    (hWF : ∀ i y t, |W i y t| ≤ F i y) {ε : ℝ≥0∞} (hεt : ε ≠ ⊤) {A : Set T}
    (hA : ∑ i, outerLIntegral (P i) (arrayOscSq W A i) ≤ ε ^ 2) :
    ∃ Δ : Fin m × 𝒳 → ℝ, Measurable Δ ∧ (∀ p, 0 ≤ Δ p) ∧
      (∀ i y s t, s ∈ A → t ∈ A → |W i y s - W i y t| ≤ Δ (i, y)) ∧
      eLpNorm Δ 2 (arrayMeasure P) ≤ ε := by
  have hMm : ∀ i, Measurable fun y => min (measurableCover (P i) (arrayOscSq W A i) y)
      (ENNReal.ofReal ((2 * F i y) ^ 2)) := fun i =>
    (measurable_measurableCover _ _).min ((((hFm i).const_mul 2).pow_const 2).ennreal_ofReal)
  have hMt : ∀ i y, min (measurableCover (P i) (arrayOscSq W A i) y)
      (ENNReal.ofReal ((2 * F i y) ^ 2)) ≠ ⊤ := fun i y =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have hDm : Measurable fun p : Fin m × 𝒳 => Real.sqrt (min (measurableCover (P p.1)
      (arrayOscSq W A p.1) p.2) (ENNReal.ofReal ((2 * F p.1 p.2) ^ 2))).toReal :=
    measurable_from_prod_countable_right fun i => (hMm i).ennreal_toReal.sqrt
  refine ⟨fun p => Real.sqrt (min (measurableCover (P p.1) (arrayOscSq W A p.1) p.2)
      (ENNReal.ofReal ((2 * F p.1 p.2) ^ 2))).toReal, hDm,
    fun p => Real.sqrt_nonneg _, fun i y s t hs ht => ?_, ?_⟩
  · have h1 : ENNReal.ofReal ((W i y s - W i y t) ^ 2) ≤
        min (measurableCover (P i) (arrayOscSq W A i) y) (ENNReal.ofReal ((2 * F i y) ^ 2)) := by
      refine le_min ((ofReal_sq_le_arrayOscSq W hs ht i y).trans (le_measurableCover _ _ _)) ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := abs_le.1 (hWF i y s)
      have h3 := abs_le.1 (hWF i y t)
      nlinarith
    rw [ENNReal.ofReal_le_iff_le_toReal (hMt i y)] at h1
    exact Real.abs_le_sqrt h1
  · have h := eLpNorm_arrayMeasure_le_of_sum_lintegral_sq_le P hDm ENNReal.toReal_nonneg
      (γ := ε.toReal) ?_
    · rwa [ENNReal.ofReal_toReal hεt] at h
    calc ∑ i, ∫⁻ y, ENNReal.ofReal ((Real.sqrt (min (measurableCover (P i) (arrayOscSq W A i) y)
          (ENNReal.ofReal ((2 * F i y) ^ 2))).toReal) ^ 2) ∂P i
        = ∑ i, ∫⁻ y, min (measurableCover (P i) (arrayOscSq W A i) y)
            (ENNReal.ofReal ((2 * F i y) ^ 2)) ∂P i := by
          refine Finset.sum_congr rfl fun i _ => lintegral_congr fun y => ?_
          rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hMt i y)]
      _ ≤ ∑ i, outerLIntegral (P i) (arrayOscSq W A i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [outerLIntegral_eq_lintegral_measurableCover]
          exact lintegral_mono fun y => min_le_left _ _
      _ ≤ ε ^ 2 := hA
      _ = ENNReal.ofReal (ε.toReal ^ 2) := by
          rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hεt]

/-- **Partitions give brackets of twice the width** (the comparison behind the book's
`N_[](ε, 𝓕, Lⁿ₂)`, p. 301). If `E Wᵢ(t)² < ∞`, `Wᵢ(·, t)` is measurable and `|Wᵢ(y, t)| ≤ Fᵢ(y)`
for a measurable real `Fᵢ`, then a partition into `N` sets at level `ε` gives `N` brackets of
`L₂(ν)`-size `≤ 2ε`: on a cell with member `t₀`, `[Wᵢ(t₀) − Δ, Wᵢ(t₀) + Δ]` with `Δ` from
`exists_cell_majorant`; so `N_[](ε', 𝓩, L₂(ν)) ≤ N` for `2ε < ε'`. -/
theorem l2BracketingNumber_le_of_isArrayPartition (P : Fin m → Measure 𝒳)
    [∀ i, IsFiniteMeasure (P i)] {W : Fin m → 𝒳 → T → ℝ}
    (hWm : ∀ i t, Measurable fun y => W i y t) (hW2 : ∀ i t, MemLp (fun y => W i y t) 2 (P i))
    {F : Fin m → 𝒳 → ℝ} (hFm : ∀ i, Measurable (F i)) (hWF : ∀ i y t, |W i y t| ≤ F i y)
    {ε ε' : ℝ≥0∞} (hεε : 2 * ε < ε') {N : ℕ} {c : T → Fin N} (hc : IsArrayPartition P W ε c) :
    l2BracketingNumber (arrayMeasure P) ε' (arrayClass W) ≤ N := by
  classical
  have hεt : ε ≠ ⊤ := by
    rintro rfl
    simp at hεε
  have hε'0 : 0 < ε' := lt_of_le_of_lt zero_le hεε
  choose Δ hΔm hΔ0 hosc hΔL using fun j => exists_cell_majorant P hFm hWF hεt (hc j)
  have hW2ν : ∀ t, MemLp (fun p : Fin m × 𝒳 => W p.1 p.2 t) 2 (arrayMeasure P) := fun t =>
    memLp_arrayMeasure P (measurable_from_prod_countable_right fun i => hWm i t)
      fun i => hW2 i t
  have hWm' : ∀ t, Measurable fun p : Fin m × 𝒳 => W p.1 p.2 t := fun t =>
    measurable_from_prod_countable_right fun i => hWm i t
  have hΔ2 : ∀ j, MemLp (Δ j) 2 (arrayMeasure P) := fun j =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hΔL j).trans_lt (lt_top_iff_ne_top.2 hεt))
  refine iInf₂_le_of_le N ⟨fun j => if h : ∃ t, c t = j then
      ((fun p => W p.1 p.2 (Classical.choose h) - Δ j p),
        (fun p => W p.1 p.2 (Classical.choose h) + Δ j p)) else (0, 0),
    fun j => ?_, ?_⟩ le_rfl
  · by_cases h : ∃ t, c t = j
    · simp only [h, ↓reduceDIte]
      refine ⟨⟨(hWm' _).sub (hΔm j), (hWm' _).add (hΔm j), (hW2ν _).sub (hΔ2 j),
        (hW2ν _).add (hΔ2 j)⟩, fun p => by linarith [hΔ0 j p], ?_⟩
      have heq : ((fun p : Fin m × 𝒳 => W p.1 p.2 (Classical.choose h) + Δ j p) -
          fun p => W p.1 p.2 (Classical.choose h) - Δ j p) = (2 : ℝ) • Δ j := by
        funext p
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      show eLpNorm _ 2 (arrayMeasure P) < ε'
      rw [heq, eLpNorm_const_smul]
      refine lt_of_le_of_lt ?_ hεε
      have h2 : ‖(2 : ℝ)‖ₑ = 2 := by
        rw [Real.eNorm_eq_ofReal_abs, abs_two, ENNReal.ofReal_ofNat]
      rw [h2]
      exact mul_le_mul_of_nonneg_left (hΔL j) zero_le
    · simp only [h, ↓reduceDIte]
      refine ⟨⟨measurable_const, measurable_const, MemLp.zero, MemLp.zero⟩, le_rfl, ?_⟩
      show eLpNorm _ 2 (arrayMeasure P) < ε'
      simpa using hε'0
  · rintro _ ⟨t, rfl⟩
    have h : ∃ t', c t' = c t := ⟨t, rfl⟩
    have hb := fun p : Fin m × 𝒳 =>
      abs_le.1 (hosc (c t) p.1 p.2 t (Classical.choose h) rfl (Classical.choose_spec h))
    refine ⟨c t, fun p => ?_, fun p => ?_⟩
    · simp only [h, ↓reduceDIte]
      have := hb p
      show W p.1 p.2 (Classical.choose h) - Δ (c t) p ≤ W p.1 p.2 t
      linarith
    · simp only [h, ↓reduceDIte]
      have := hb p
      show W p.1 p.2 t ≤ W p.1 p.2 (Classical.choose h) + Δ (c t) p
      linarith
/-- **Partitions give brackets**, in terms of the partition number: for `2ε < ε'`,
`N_[](ε', 𝓩, L₂(ν)) ≤ N_part(ε)` (hypotheses as in `l2BracketingNumber_le_of_isArrayPartition`). -/
theorem l2BracketingNumber_le_arrayPartitionNumber (P : Fin m → Measure 𝒳)
    [∀ i, IsFiniteMeasure (P i)] {W : Fin m → 𝒳 → T → ℝ}
    (hWm : ∀ i t, Measurable fun y => W i y t) (hW2 : ∀ i t, MemLp (fun y => W i y t) 2 (P i))
    {F : Fin m → 𝒳 → ℝ} (hFm : ∀ i, Measurable (F i)) (hWF : ∀ i y t, |W i y t| ≤ F i y)
    {ε ε' : ℝ≥0∞} (hεε : 2 * ε < ε') :
    l2BracketingNumber (arrayMeasure P) ε' (arrayClass W) ≤ arrayPartitionNumber P W ε :=
  le_iInf₂ fun _ ⟨_, hc⟩ => l2BracketingNumber_le_of_isArrayPartition P hWm hW2 hFm hWF hεε hc

theorem two_mul_ofReal_div_three_lt {ε : ℝ} (hε : 0 < ε) :
    2 * ENNReal.ofReal (ε / 3) < ENNReal.ofReal ε := by
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_lt_ofReal_iff hε]
  linarith

end Partition

/-- **Comparison of entropy integrals.** If `N_[](ε, 𝓖, L₂(Q)) ≤ G(ε/3)` for every `ε > 0`, then
for `δ ≥ 0`, `J_[](δ, 𝓖, L₂(Q)) ≤ δ + 3 ∫₀^δ √(log G(ε)) dε`. -/
theorem l2BracketingIntegral_le_of_bracketingNumber_le {α : Type*} [MeasurableSpace α]
    (Q : Measure α) (𝓖 : Set (α → ℝ)) (G : ℝ → ℕ∞)
    (hG : ∀ ε : ℝ, 0 < ε → l2BracketingNumber Q (ENNReal.ofReal ε) 𝓖 ≤ G (ε / 3)) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    l2BracketingIntegral Q δ 𝓖 ≤
      ENNReal.ofReal δ + 3 * ∫⁻ ε in Ioc 0 δ, sqrtLogIntegrand (G ε) := by
  have h1 : l2BracketingIntegral Q δ 𝓖 ≤ ∫⁻ ε in Ioc 0 δ,
      (1 + sqrtLogIntegrand (l2BracketingNumber Q (ENNReal.ofReal ε) 𝓖)) :=
    lintegral_mono fun ε => entropyIntegrand_le_one_add_sqrtLogIntegrand _
  rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul, Real.volume_Ioc,
    sub_zero] at h1
  refine h1.trans (add_le_add le_rfl ?_)
  set g : ℝ → ℝ≥0∞ := fun ε => sqrtLogIntegrand (G (ε / 3))
  have hδ3 : δ = 3 * (δ / 3) := by ring
  calc ∫⁻ ε in Ioc 0 δ, sqrtLogIntegrand (l2BracketingNumber Q (ENNReal.ofReal ε) 𝓖)
      ≤ ∫⁻ ε in Ioc 0 δ, g ε :=
        setLIntegral_mono' measurableSet_Ioc fun ε hε => sqrtLogIntegrand_mono (hG ε hε.1)
    _ = ENNReal.ofReal 3 * ∫⁻ s in Ioc 0 (δ / 3), g (3 * s) := by
        rw [← setLIntegral_Ioc_mul g (by norm_num : (0 : ℝ) < 3), ← hδ3]
    _ ≤ ENNReal.ofReal 3 * ∫⁻ s in Ioc 0 δ, g (3 * s) := by
        gcongr
        exact (show δ / 3 ≤ δ by linarith)
    _ = 3 * ∫⁻ ε in Ioc 0 δ, sqrtLogIntegrand (G ε) := by
        rw [ENNReal.ofReal_ofNat]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
        simp only [g]
        rw [mul_div_cancel_left₀ s (by norm_num : (3 : ℝ) ≠ 0)]

/-! ### Theorem 2.11.9 with the partition form of the bracketing numbers -/

section PartitionCLT

variable {T : Type*} {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ} {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}

/-- Under finite second moments (for large `n`) and real envelopes, the book's partition form of
the bracketing condition implies the library's: if
`∫₀^{δₙ} √(log N_part,n(ε)) dε → 0` for every `δₙ ↓ 0`, then `J_[](δₙ, 𝓩ₙ, L₂(νₙ)) → 0`. -/
theorem tendsto_l2BracketingIntegral_of_partition
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hZ2 : ∀ᶠ n in atTop, ∀ i t, MemLp (fun y => Z n i y t) 2 (P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ∫⁻ ε in Ioc 0 (δ n : ℝ),
        sqrtLogIntegrand (arrayPartitionNumber (P n) (Z n) (ENNReal.ofReal ε))) atTop (𝓝 0))
    (δ : ℕ → ℝ≥0) (hδa : Antitone δ) (hδp : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => l2BracketingIntegral (arrayMeasure (P n)) (δ n) (arrayClass (Z n)))
      atTop (𝓝 0) := by
  have hup : Tendsto (fun n => ENNReal.ofReal (δ n : ℝ) + 3 * ∫⁻ ε in Ioc 0 (δ n : ℝ),
      sqrtLogIntegrand (arrayPartitionNumber (P n) (Z n) (ENNReal.ofReal ε))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal (δ n : ℝ)) atTop (𝓝 0) := by
      simp_rw [ENNReal.ofReal_coe_nnreal]
      simpa using ENNReal.tendsto_coe.2 hδ0
    have h2 := ENNReal.Tendsto.const_mul (hJ δ hδa hδp hδ0) (a := 3) (Or.inr (by norm_num))
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hZ2] with n hn
  refine l2BracketingIntegral_le_of_bracketingNumber_le _ _ _ (fun ε hε => ?_) (δ n).2
  exact l2BracketingNumber_le_arrayPartitionNumber (P n) (hZm n) hn (hFm n) (hZF n)
    (two_mul_ofReal_div_three_lt hε)

/-- `√(log N) ≤ √(1 + log N)`. -/
theorem sqrtLogIntegrand_le_entropyIntegrand (N : ℕ∞) :
    sqrtLogIntegrand N ≤ entropyIntegrand N := by
  by_cases hN : N = ⊤
  · simp [sqrtLogIntegrand, entropyIntegrand, hN]
  simp only [sqrtLogIntegrand, entropyIntegrand, hN, ite_false]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith))

omit [∀ n i, IsProbabilityMeasure (P n i)] in
/-- **The bracket condition implies the partition condition**: if `J_[](δₙ, 𝓩ₙ, L₂(νₙ)) → 0`
for every `δₙ ↓ 0`, then `∫₀^{δₙ} √(log N_part,n(ε)) dε → 0` for every `δₙ ↓ 0`, since
`N_part ≤ N_[]` (`arrayPartitionNumber_le_l2BracketingNumber`) and `√(log N) ≤ √(1 + log N)`. -/
theorem tendsto_partitionIntegral_of_l2BracketingIntegral
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => l2BracketingIntegral (arrayMeasure (P n)) (δ n) (arrayClass (Z n)))
        atTop (𝓝 0))
    (δ : ℕ → ℝ≥0) (hδa : Antitone δ) (hδp : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ε in Ioc 0 (δ n : ℝ),
      sqrtLogIntegrand (arrayPartitionNumber (P n) (Z n) (ENNReal.ofReal ε))) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hJ δ hδa hδp hδ0)
    (fun _ => zero_le) fun _ => lintegral_mono fun _ =>
      (sqrtLogIntegrand_mono (arrayPartitionNumber_le_l2BracketingNumber _ _ _)).trans
        (sqrtLogIntegrand_le_entropyIntegrand _)

variable [PseudoMetricSpace T]

/-- **Theorem 2.11.9, asymptotic equicontinuity, with the book's partition form of
`N_[](ε, 𝓕, Lⁿ₂)`** (van der Vaart and Wellner (2023), §2.11.2, p. 301). The hypotheses are those
of `asymptoticallyEquicontinuous_of_bracketing_of_tendsto` (Lindeberg condition on measurable
envelopes `F_{ni} ≥ |Z_{ni}(·, t)|`, the `L₂`-equicontinuity display for every `δₙ ↓ 0`), the
book's finite second moments `E Z_{ni}(t)² < ∞` (for all large `n`), and the book's bracketing
display `∫₀^{δₙ} √(log N_[](ε, 𝓕, Lⁿ₂)) dε → 0` for every `δₙ ↓ 0`, with `N_[](ε, 𝓕, Lⁿ₂)` the
least size of a partition `T = ∪ⱼ Tⱼ` with `∑ᵢ E* sup_{s,t ∈ Tⱼ} |Z_{ni}(s) − Z_{ni}(t)|² ≤ ε²`
(`arrayPartitionNumber`). Then `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})` is asymptotically uniformly
`ρ`-equicontinuous in probability.

Integrability of `Z_{ni}(t)` is not assumed separately: it follows from the finite second
moments, since the `P_{ni}` are probability measures.

**Proof**: `N_[](ε, 𝓩ₙ, L₂(νₙ)) ≤ N_part(ε/3)` (`l2BracketingNumber_le_arrayPartitionNumber`), so
the library's bracketing condition holds (`tendsto_l2BracketingIntegral_of_partition`). -/
theorem asymptoticallyEquicontinuous_of_partitionBracketing_of_tendsto
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hZ2 : ∀ᶠ n in atTop, ∀ i t, MemLp (fun y => Z n i y t) 2 (P n i))
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ∑ i, ∫⁻ y, ENNReal.ofReal ((Z n i y s - Z n i y t) ^ 2) ∂P n i) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ∫⁻ ε in Ioc 0 (δ n : ℝ),
        sqrtLogIntegrand (arrayPartitionNumber (P n) (Z n) (ENNReal.ofReal ε))) atTop (𝓝 0)) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi (P n)) X atTop :=
  asymptoticallyEquicontinuous_of_bracketing_of_tendsto hZm
    (hZ2.mono fun _ hn i t => (hn i t).integrable one_le_two) hX F hFm hFi hZF hLind hL2
    (tendsto_l2BracketingIntegral_of_partition hZm hZ2 F hFm hZF hJ)

/-- **Theorem 2.11.9 with the book's partition form of `N_[](ε, 𝓕, Lⁿ₂)`** (van der Vaart and
Wellner (2023), p. 301): under the hypotheses of
`asymptoticallyEquicontinuous_of_partitionBracketing_of_tendsto` on a totally bounded `(T, ρ)`,
if the finite-dimensional marginals of `Xₙ` converge weakly to laws `Lm k c`, then `Xₙ` converges
weakly in `ℓ^∞(T)` to a tight Borel law with these marginals, almost all of whose paths are
uniformly `ρ`-continuous. -/
theorem exists_weakConv_of_partitionBracketing [Nonempty T] (hT : TotallyBounded (univ : Set T))
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hZ2 : ∀ᶠ n in atTop, ∀ i t, MemLp (fun y => Z n i y t) 2 (P n i))
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ∑ i, ∫⁻ y, ENNReal.ofReal ((Z n i y s - Z n i y t) ^ 2) ∂P n i) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ∫⁻ ε in Ioc 0 (δ n : ℝ),
        sqrtLogIntegrand (arrayPartitionNumber (P n) (Z n) (ENNReal.ofReal ε))) atTop (𝓝 0))
    (Lm : ∀ k, (Fin k → T) → Measure (EuclideanSpace ℝ (Fin k)))
    (hmarg : ∀ k (c : Fin k → T),
      WeakConv (fun n => Measure.pi (P n)) (fun n x => coordVec c (X n x)) atTop (Lm k c)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(Lm k c)) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε :=
  exists_weakConv_of_equicontinuous hT
    (asymptoticallyEquicontinuous_of_partitionBracketing_of_tendsto hZm hZ2 hX F hFm hFi hZF
      hLind hL2 hJ) Lm hmarg

end PartitionCLT

/-! ### The semimetric of a sequence of labelings -/

section Labels

variable {T : Type*}

/-- The semimetric of a sequence of labelings `lab k : T → ℕ`: `d(s, t) = (1/2)^k` with `k` the
first level at which `s` and `t` have different labels (`0` if there is none), pulled back from
the first-difference metric on `ℕ → ℕ`. -/
@[instance_reducible]
noncomputable def labelPseudoMetric (lab : ℕ → T → ℕ) : PseudoMetricSpace T :=
  PseudoMetricSpace.induced (fun t k => lab k t) PiNat.metricSpaceNatNat.toPseudoMetricSpace

/-- `d(s, t) < (1/2)^k` forces equal labels at the levels `j ≤ k`. -/
theorem labelPseudoMetric_eq_of_dist_lt (lab : ℕ → T → ℕ) {s t : T} {k : ℕ}
    (h : @dist T (labelPseudoMetric lab).toDist s t < (1 / 2) ^ k) {j : ℕ} (hj : j ≤ k) :
    lab j s = lab j t :=
  let _ : Dist (ℕ → ℕ) := PiNat.dist
  PiNat.apply_eq_of_dist_lt (x := fun k => lab k s) (y := fun k => lab k t) h hj

/-- Equal labels at the levels `j < k` give `d(s, t) ≤ (1/2)^k`. -/
theorem labelPseudoMetric_dist_le (lab : ℕ → T → ℕ) {s t : T} {k : ℕ}
    (h : ∀ j < k, lab j s = lab j t) :
    @dist T (labelPseudoMetric lab).toDist s t ≤ (1 / 2) ^ k := by
  let _ : Dist (ℕ → ℕ) := PiNat.dist
  exact PiNat.mem_cylinder_iff_dist_le.1 (PiNat.mem_cylinder_iff.2 h)

/-- If every labeling takes finitely many values, `T` is totally bounded for
`labelPseudoMetric`. -/
theorem totallyBounded_labelPseudoMetric (lab : ℕ → T → ℕ) (hfin : ∀ k, (range (lab k)).Finite) :
    @TotallyBounded T (labelPseudoMetric lab).toUniformSpace univ := by
  let _ := labelPseudoMetric lab
  refine Metric.totallyBounded_of_finite_discretization fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have : ∀ j : Fin k, Finite (range (lab j)) := fun j => (hfin j).to_subtype
  refine ⟨ULift (∀ j : Fin k, range (lab j)), Fintype.ofFinite _,
    fun x => ULift.up fun j => ⟨lab j x, mem_range_self _⟩, fun x y hxy => ?_⟩
  refine lt_of_le_of_lt (labelPseudoMetric_dist_le lab fun j hj => ?_) hk
  have := congrArg (fun z => (z.down ⟨j, hj⟩ : ℕ)) hxy
  simpa using this

end Labels

/-! ### The remark after Theorem 2.11.9: partitions independent of `n` -/

section UniformPartitions

variable {T : Type*} {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ} {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}

/-- **The remark after Theorem 2.11.9: partitions independent of `n`** (van der Vaart and Wellner
(2023), p. 302, "If the partitions can be chosen independent of `n`, then the middle of the
displayed conditions is unnecessary"). For each `n` let `Z_{n1}, …, Z_{nmₙ}` be independent
processes indexed by an arbitrary set `T`, with measurable coordinates, finite second moments and
the Lindeberg condition on measurable envelopes `F_{ni} ≥ |Z_{ni}(·, t)|` (first display of
Theorem 2.11.9), and `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})`. Suppose that for every `ε > 0` there is a
partition `T = ∪_{j < N(ε)} c_ε⁻¹{j}`, the same for all large `n`, with
`∑ᵢ E* sup_{s,t ∈ c_ε⁻¹{j}} |Z_{ni}(s) − Z_{ni}(t)|² ≤ ε²` for every `j`, and that
`∫₀^{δₙ} √(log N(ε)) dε → 0` for every `δₙ ↓ 0` (third display). Then `Xₙ` satisfies the
finite-partition condition (1.5.5) of Theorem 1.5.6 (`PartitionCondition`).

**Compared with the book.** The book keeps `T` a totally bounded semimetric space; here neither a
semimetric nor total boundedness is assumed, and no `L₂`-equicontinuity (second display) is
assumed; integrability of `Z_{ni}(t)` follows from the finite second moments. "Independent of
`n`" is read as: one partition for each `ε`, valid for all `n ≥ n₀` with
`n₀` not depending on `ε`. The book's conclusion "asymptotically tight" needs tight coordinates in
addition (`asymptoticallyTight_of_partition`); weak convergence given convergence of the
marginals is `exists_weakConv_of_uniformPartitions`.

**Proof** (the library's own). The labelings `c_{2^{-k}}` define the semimetric
`labelPseudoMetric`, for which `T` is totally bounded and `d(s, t) < 2^{-k}` puts `s, t` in one
cell of the level-`2^{-k}` partition; so the second display of Theorem 2.11.9 holds for `d`.
The partitions give brackets (`l2BracketingNumber_le_of_isArrayPartition`), so the third display
gives the library's bracketing condition. Theorem 2.11.9
(`asymptoticallyEquicontinuous_of_bracketing`) then gives asymptotic `d`-equicontinuity, and
total boundedness gives (1.5.5). -/
theorem partitionCondition_of_uniformPartitions
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hZ2 : ∀ᶠ n in atTop, ∀ i t, MemLp (fun y => Z n i y t) 2 (P n i))
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (N : ℝ → ℕ) (c : ∀ ε : ℝ, T → Fin (N ε))
    (hc : ∀ᶠ n in atTop, ∀ ε : ℝ, 0 < ε →
      IsArrayPartition (P n) (Z n) (ENNReal.ofReal ε) (c ε))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ∫⁻ ε in Ioc 0 (δ n : ℝ), sqrtLogIntegrand (N ε)) atTop (𝓝 0)) :
    PartitionCondition (fun n => Measure.pi (P n)) X atTop := by
  set lab : ℕ → T → ℕ := fun k t => (c ((1 / 2 : ℝ) ^ k) t : ℕ) with hlab
  let _ : PseudoMetricSpace T := labelPseudoMetric lab
  have hsame : ∀ k (s t : T), dist s t < (1 / 2 : ℝ) ^ k →
      c ((1 / 2 : ℝ) ^ k) s = c ((1 / 2 : ℝ) ^ k) t := fun k s t h =>
    Fin.ext (labelPseudoMetric_eq_of_dist_lt lab h le_rfl)
  have htb : TotallyBounded (univ : Set T) :=
    totallyBounded_labelPseudoMetric lab fun k =>
      (Set.finite_Iio (N ((1 / 2 : ℝ) ^ k))).subset (by rintro _ ⟨t, rfl⟩; exact (c _ t).2)
  refine partitionCondition_of_equicontinuous htb ?_
  refine asymptoticallyEquicontinuous_of_bracketing hZm
    (hZ2.mono fun _ hn i t => (hn i t).integrable one_le_two) hX F hFm hFi hZF hLind
    (fun γ hγ => ?_) (fun b hb => ?_)
  · -- the second display of Theorem 2.11.9 for the label semimetric
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hγ (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨(1 / 2 : ℝ) ^ k, by positivity, ?_⟩
    filter_upwards [hc] with n hn s t hst
    have hs := hsame k s t hst
    have hcell := hn ((1 / 2 : ℝ) ^ k) (by positivity) (c ((1 / 2 : ℝ) ^ k) t)
    refine eLpNorm_arrayMeasure_le_of_sum_lintegral_sq_le (P n)
      (measurable_from_prod_countable_right fun i => (hZm n i s).sub (hZm n i t)) hγ.le ?_
    calc ∑ i, ∫⁻ y, ENNReal.ofReal ((Z n i y s - Z n i y t) ^ 2) ∂P n i
        ≤ ∑ i, outerLIntegral (P n i)
            (arrayOscSq (Z n) (c ((1 / 2 : ℝ) ^ k) ⁻¹' {c ((1 / 2 : ℝ) ^ k) t}) i) :=
          Finset.sum_le_sum fun i _ => (lintegral_le_outerLIntegral _ _).trans
            (outerLIntegral_mono fun y => ofReal_sq_le_arrayOscSq (Z n)
              (show s ∈ c ((1 / 2 : ℝ) ^ k) ⁻¹' {c ((1 / 2 : ℝ) ^ k) t} from hs)
              (show t ∈ c ((1 / 2 : ℝ) ^ k) ⁻¹' {c ((1 / 2 : ℝ) ^ k) t} from rfl) i y)
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ^ 2 := hcell
      _ ≤ ENNReal.ofReal (γ ^ 2) := by
          rw [← ENNReal.ofReal_pow (by positivity)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hk.le 2)
  · -- the third display, through the comparison of partitions and brackets
    obtain ⟨γ₀, hγ₀, hev⟩ := exists_pos_eventually_le_of_forall_antitone
      (u := fun _ δ => ∫⁻ ε in Ioc 0 (δ : ℝ), sqrtLogIntegrand (N ε)) hJ
      (η := ENNReal.ofReal (b / 6)) (ENNReal.ofReal_pos.2 (by positivity))
    obtain ⟨n₀, hn₀⟩ := hev.exists
    set γ : ℝ := min (γ₀ : ℝ) (b / 2)
    have hγ : 0 < γ := lt_min (by exact_mod_cast hγ₀) (by positivity)
    refine ⟨γ, hγ, ?_⟩
    filter_upwards [hc, hZ2] with n hn hn2
    have hG : ∀ ε : ℝ, 0 < ε → l2BracketingNumber (arrayMeasure (P n)) (ENNReal.ofReal ε)
        (arrayClass (Z n)) ≤ (N (ε / 3) : ℕ∞) := fun ε hε =>
      l2BracketingNumber_le_of_isArrayPartition (P n) (hZm n) hn2 (hFm n) (hZF n)
        (two_mul_ofReal_div_three_lt hε) (hn (ε / 3) (by positivity))
    refine (l2BracketingIntegral_le_of_bracketingNumber_le _ _ (fun ε => (N ε : ℕ∞)) hG
      hγ.le).trans ?_
    have hI : ∫⁻ ε in Ioc 0 γ, sqrtLogIntegrand (N ε) ≤ ENNReal.ofReal (b / 6) :=
      (lintegral_mono_set (Ioc_subset_Ioc_right (min_le_left _ _))).trans hn₀
    calc ENNReal.ofReal γ + 3 * ∫⁻ ε in Ioc 0 γ, sqrtLogIntegrand (N ε)
        ≤ ENNReal.ofReal (b / 2) + 3 * ENNReal.ofReal (b / 6) := by
          gcongr
          exact min_le_right _ _
      _ = ENNReal.ofReal b := by
          rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring

/-- **The remark after Theorem 2.11.9, weak convergence** (van der Vaart and Wellner (2023),
p. 302): under the hypotheses of `partitionCondition_of_uniformPartitions` (partitions
independent of `n`; no semimetric on `T` and no `L₂`-equicontinuity), if the finite-dimensional
marginals of `Xₙ` converge weakly to laws `Lm k c`, then `Xₙ` converges weakly in `ℓ^∞(T)` to a
tight Borel law with these marginals (Theorems 1.5.4 and 1.5.6). -/
theorem exists_weakConv_of_uniformPartitions [Nonempty T]
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hZ2 : ∀ᶠ n in atTop, ∀ i t, MemLp (fun y => Z n i y t) 2 (P n i))
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (N : ℝ → ℕ) (c : ∀ ε : ℝ, T → Fin (N ε))
    (hc : ∀ᶠ n in atTop, ∀ ε : ℝ, 0 < ε →
      IsArrayPartition (P n) (Z n) (ENNReal.ofReal ε) (c ε))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ∫⁻ ε in Ioc 0 (δ n : ℝ), sqrtLogIntegrand (N ε)) atTop (𝓝 0))
    (Lm : ∀ k, (Fin k → T) → Measure (EuclideanSpace ℝ (Fin k)))
    (hmarg : ∀ k (c : Fin k → T),
      WeakConv (fun n => Measure.pi (P n)) (fun n x => coordVec c (X n x)) atTop (Lm k c)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      ∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(Lm k c) :=
  exists_weakConv_of_asymptoticallyTight Lm
    (asymptoticallyTight_of_partition
      (fun t => asymptoticallyTight_apply_of_weakConv t (hmarg 1 ![t]))
      (partitionCondition_of_uniformPartitions hZm hZ2 hX F hFm hFi hZF hLind N c hc hJ))
    hmarg

end UniformPartitions

/-! ### Non-vacuity -/

section Example

/-- The array of the non-vacuity example: `Z_{ni}(y, t) = (−1)^t sin(y)/√n`, `t ∈ ℕ`. -/
noncomputable def signSinArray (n : ℕ) (_ : Fin n) (y : ℝ) (t : ℕ) : ℝ :=
  (-1 : ℝ) ^ t * ((Real.sqrt n)⁻¹ * Real.sin y)

theorem abs_signSinArray_le (n : ℕ) (i : Fin n) (y : ℝ) (t : ℕ) :
    |signSinArray n i y t| ≤ (Real.sqrt n)⁻¹ := by
  rw [signSinArray, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  exact mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.abs_sin_le_one y)

theorem measurable_signSinArray (n : ℕ) (i : Fin n) (t : ℕ) :
    Measurable fun y => signSinArray n i y t :=
  (Real.continuous_sin.measurable.const_mul _).const_mul _

/-- The centered sums `∑ᵢ (Z_{ni} − E Z_{ni})` of the example, as elements of `ℓ^∞(ℕ)`. -/
noncomputable def signSinSum (P : Measure ℝ) (n : ℕ) (x : Fin n → ℝ) : LInf ℕ :=
  ⟨fun t => ∑ i, (signSinArray n i (x i) t - ∫ y, signSinArray n i y t ∂P), by
    have h : ∀ t, ∑ i, (signSinArray n i (x i) t - ∫ y, signSinArray n i y t ∂P) =
        (-1 : ℝ) ^ t * ∑ i, ((Real.sqrt n)⁻¹ * Real.sin (x i) -
          ∫ y, (Real.sqrt n)⁻¹ * Real.sin y ∂P) := fun t => by
      simp only [signSinArray, integral_const_mul, Finset.mul_sum, mul_sub]
    refine memℓp_infty ⟨|∑ i, ((Real.sqrt n)⁻¹ * Real.sin (x i) -
      ∫ y, (Real.sqrt n)⁻¹ * Real.sin y ∂P)|, ?_⟩
    rintro _ ⟨t, rfl⟩
    simp only [h, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      le_refl]⟩

/-- **Non-vacuity of `partitionCondition_of_uniformPartitions`**: for `Z_{ni}(y, t) =
(−1)^t sin(y)/√n` on the infinite index set `ℕ` under the uniform law on `[0, 1]`, every
hypothesis holds with the partition `{even, odd}` for every `ε` (oscillation `0` on each cell)
and the envelope `F_{ni} = n^{-1/2}`. The conclusion is elementary here, since `Xₙ(t)` takes only
the two values `± Sₙ`. -/
theorem partitionCondition_signSin :
    PartitionCondition (fun n => Measure.pi fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1))
      (signSinSum (volume.restrict (Icc (0 : ℝ) 1))) atTop := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
  set P : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hsame : ∀ n (i : Fin n) y (s t : ℕ), s % 2 = t % 2 →
      signSinArray n i y s = signSinArray n i y t := fun n i y s t h => by
    rw [signSinArray, signSinArray, neg_one_pow_eq_pow_mod_two (n := s),
      neg_one_pow_eq_pow_mod_two (n := t), h]
  refine partitionCondition_of_uniformPartitions (𝒳 := fun _ => ℝ) (m := fun n => n)
    (P := fun _ _ => P) (Z := signSinArray) (fun n i t => measurable_signSinArray n i t)
    (Eventually.of_forall fun n i t =>
      MemLp.of_bound (measurable_signSinArray n i t).aestronglyMeasurable _
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_signSinArray_le n i y t))
    (fun _ _ _ => rfl) (fun n _ _ => (Real.sqrt n)⁻¹) (fun _ _ => measurable_const)
    (Eventually.of_forall fun _ _ => integrable_const _)
    (fun n i y t => abs_signSinArray_le n i y t) (fun η hη => ?_) (fun _ => 2)
    (fun _ t => ⟨t % 2, Nat.mod_lt _ two_pos⟩) (Eventually.of_forall fun n ε _ j => ?_)
    (fun δ _ _ hδ0 => ?_)
  · -- Lindeberg: the envelope `n^{-1/2}` is eventually below `η`
    refine tendsto_const_nhds.congr' ?_
    have hdec : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hdec.eventually (ge_mem_nhds hη)] with n hn
    have h0 : {x : ℝ | η < x}.indicator id (Real.sqrt n)⁻¹ = 0 :=
      indicator_of_notMem (by simpa using hn) _
    simp only [h0, ENNReal.ofReal_zero, lintegral_zero, Finset.sum_const_zero]
  · -- the oscillation on each parity class is `0`
    refine le_trans (Finset.sum_le_sum (g := fun _ => (0 : ℝ≥0∞)) fun i _ => ?_) (by simp)
    refine (outerLIntegral_mono (T := fun _ => (0 : ℝ≥0∞)) fun y => ?_).trans ?_
    · refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
      have hst : s % 2 = t % 2 := by
        have h1 := congrArg Fin.val (hs.trans ht.symm)
        simpa using h1
      rw [hsame n i y s t hst, sub_self]
      simp
    · rw [outerLIntegral_of_measurable measurable_const, lintegral_zero]
  · -- the entropy integral `∫₀^{δₙ} √(log 2) dε → 0`
    have h1 : Tendsto (fun n => ENNReal.ofReal (δ n : ℝ)) atTop (𝓝 0) := by
      simp_rw [ENNReal.ofReal_coe_nnreal]
      simpa using ENNReal.tendsto_coe.2 hδ0
    have h2 := ENNReal.Tendsto.const_mul h1 (a := sqrtLogIntegrand 2)
      (Or.inr (by simp [sqrtLogIntegrand]))
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    simp

end Example

end EmpiricalProcess
