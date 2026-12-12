/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.StrassenCoupling
import EmpiricalProcess.Literature.StrassenFinite
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.ConditionalProbability

/-!
# Strassen's theorem

Source: [Str65] V. Strassen (1965), The existence of probability measures with given marginals,
*Ann. Math. Statist.* 36(2), 423–439, Theorem 11; see also R. M. Dudley, *Real Analysis and
Probability* (2002), Section 11.6.

For a metric space `X` and probability measures `μ`, `ν` on `X`, `StrassenCondition μ ν δ ε`
is `μ(A) ≤ ν(A^δ) + ε` for every Borel `A`, `A^δ` the closed `δ`-enlargement.

## Main results

1. **Gluing a sub-coupling into a coupling** (`exists_coupling_of_map_le`): a finite measure
   `π₀` on `X × Y` whose marginals are bounded by the probability measures `μ` and `ν` extends
   to a coupling `π` of `μ` and `ν` with `π(s) ≤ π₀(s) + (1 − π₀(X × Y))` for every `s`.
2. **Approximate Strassen theorem** (`exists_coupling_of_strassenCondition_approx`): for every
   separable pseudometric space with its Borel σ-algebra (no completeness), `δ ≥ 0` and
   `η > 0`, `StrassenCondition μ ν δ ε` gives a coupling `π` with
   `π(d(x, y) > δ + 5η) ≤ ε + 3η`.
3. **Strassen's theorem** (`strassenTheorem`): `StrassenTheorem X` for every Polish metric space
   `X` (complete, separable, Borel σ-algebra); in particular `strassenTheorem_real`.

## Proof

Item 2: partition `X` into countably many Borel cells of diameter less than `2η` (disjointed
balls around a dense sequence) and keep finitely many cells carrying mass at least `1 − η` under
both `μ` and `ν`. Strassen's condition gives the marriage condition, with defect `ε + η`, for
the relation "cells `i` and `j` contain points at distance less than `δ + η`", so the
fractional marriage theorem (`exists_subflow_of_hall`) gives weights `g i j` supported on that
relation with total mass at least `1 − ε − 3η`. The measure
`∑ g i j · μ(· | Cᵢ) ⊗ ν(· | Cⱼ)` is a sub-coupling carried by `{d < δ + 5η}`, and item 1
completes it.

Item 3: apply item 2 with `η = 1/(k + 1)`. The couplings of `μ` and `ν` form a tight, hence
(Prokhorov) relatively compact, and closed set of probability measures on `X × X`; a cluster
point `π` of the sequence is a coupling, and since `{d > δ + 5ηₖ}` is open the portmanteau
theorem gives `π(d > δ + 5ηₖ) ≤ ε + 3ηₘ` for `m ≥ k`; let `m → ∞`, then `k → ∞`.

## Deviations

[Str65], Theorem 11, is stated for Polish spaces and closed sets; the hypothesis here ranges over
Borel sets, which is equivalent (see `StrassenCoupling.StrassenTheorem`). The proof given here
is a discretization argument via the marriage theorem. Item 3 needs completeness only for the
tightness of `μ` and `ν`; the approximate item 2 holds in every separable pseudometric space.
Non-vacuity: `exists_coupling_dirac_halfDiracs` (`μ = δ₀`, `ν = (δ₀ + δ₁)/2`, `δ = ε = 1/2`).
-/

namespace EmpiricalProcess
namespace StrassenProof

open MeasureTheory ProbabilityTheory Metric Set Filter Topology Function
open scoped ENNReal
open StrassenCoupling

/-! ### Completing a sub-coupling -/

section Glue

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Completing a sub-coupling.** Let `μ`, `ν` be probability measures and `π₀` a finite
measure on `X × Y` with `π₀ ∘ fst⁻¹ ≤ μ` and `π₀ ∘ snd⁻¹ ≤ ν`. Then
`π = π₀ + m⁻¹ (μ − π₀ ∘ fst⁻¹) ⊗ (ν − π₀ ∘ snd⁻¹)`, `m = 1 − π₀(X × Y)`, is a coupling of
`μ` and `ν` with `π(s) ≤ π₀(s) + m` for every set `s`. -/
theorem exists_coupling_of_map_le {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {π₀ : Measure (X × Y)} [IsFiniteMeasure π₀]
    (h1 : π₀.map Prod.fst ≤ μ) (h2 : π₀.map Prod.snd ≤ ν) :
    ∃ π : Measure (X × Y), IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧
      π.map Prod.snd = ν ∧ ∀ s, π s ≤ π₀ s + (1 - π₀ univ) := by
  set α := μ - π₀.map Prod.fst with hαdef
  set β := ν - π₀.map Prod.snd with hβdef
  set m := 1 - π₀ univ with hmdef
  have : IsFiniteMeasure α := isFiniteMeasure_of_le μ Measure.sub_le
  have : IsFiniteMeasure β := isFiniteMeasure_of_le ν Measure.sub_le
  have hα : α univ = m := by
    rw [hαdef, Measure.sub_apply MeasurableSet.univ h1, measure_univ,
      Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  have hβ : β univ = m := by
    rw [hβdef, Measure.sub_apply MeasurableSet.univ h2, measure_univ,
      Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
  have hm1 : m ≤ 1 := tsub_le_self
  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hm1
  have keyα : m⁻¹ • (m • α) = α := by
    rcases eq_or_ne m 0 with h0 | h0
    · have : α = 0 := Measure.measure_univ_eq_zero.mp (hα.trans h0)
      simp [this]
    · rw [smul_smul, ENNReal.inv_mul_cancel h0 hmtop, one_smul]
  have keyβ : m⁻¹ • (m • β) = β := by
    rcases eq_or_ne m 0 with h0 | h0
    · have : β = 0 := Measure.measure_univ_eq_zero.mp (hβ.trans h0)
      simp [this]
    · rw [smul_smul, ENNReal.inv_mul_cancel h0 hmtop, one_smul]
  have hfst : (π₀ + m⁻¹ • α.prod β).map Prod.fst = μ := by
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_fst_prod, hβ, keyα,
      add_comm]
    · exact Measure.sub_add_cancel_of_le h1
    · exact measurable_fst.aemeasurable
  have hsnd : (π₀ + m⁻¹ • α.prod β).map Prod.snd = ν := by
    rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_snd_prod, hα, keyβ,
      add_comm]
    · exact Measure.sub_add_cancel_of_le h2
    · exact measurable_snd.aemeasurable
  refine ⟨π₀ + m⁻¹ • α.prod β, ⟨?_⟩, hfst, hsnd, fun s => ?_⟩
  · have := congrArg (fun ρ : Measure X => ρ univ) hfst
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using this
  · rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    gcongr
    rcases eq_or_ne m 0 with h0 | h0
    · have : α = 0 := Measure.measure_univ_eq_zero.mp (hα.trans h0)
      simp [this, h0]
    · calc m⁻¹ * α.prod β s ≤ m⁻¹ * α.prod β univ := by gcongr; exact subset_univ _
        _ = m⁻¹ * (m * m) := by
            rw [← univ_prod_univ, Measure.prod_prod, hα, hβ]
        _ = m := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 hmtop, one_mul]

end Glue

/-! ### Partitions into small cells -/

section Partition

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A separable nonempty pseudometric space is the disjoint union of countably many Borel cells
of diameter less than `2η` (disjointed open balls of radius `η` around a dense sequence). -/
theorem exists_partition_dist_lt [TopologicalSpace.SeparableSpace X] [Nonempty X] {η : ℝ}
    (hη : 0 < η) :
    ∃ C : ℕ → Set X, (∀ k, MeasurableSet (C k)) ∧ Pairwise (Disjoint on C) ∧
      (⋃ k, C k) = univ ∧ ∀ k, ∀ x ∈ C k, ∀ y ∈ C k, dist x y < 2 * η := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  refine ⟨disjointed fun k => ball (u k) η,
    MeasurableSet.disjointed fun _ => measurableSet_ball, disjoint_disjointed _, ?_, ?_⟩
  · rw [iUnion_disjointed]
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 hu x η hη
    exact ⟨k, mem_ball.2 hk⟩
  · intro k x hx y hy
    have hx' := mem_ball.1 (disjointed_subset _ k hx)
    have hy' := mem_ball.1 (disjointed_subset _ k hy)
    calc dist x y ≤ dist x (u k) + dist y (u k) := dist_triangle_right _ _ _
      _ < η + η := add_lt_add hx' hy'
      _ = 2 * η := by ring

end Partition

/-! ### The approximate Strassen theorem -/

section Approx

variable {X : Type*} [MeasurableSpace X]

/-- A weighted sum of conditional measures on disjoint cells, with weights at most the masses
of the cells, is bounded by the measure itself. -/
lemma sum_mul_cond_le {n : ℕ} (μ : Measure X) [IsFiniteMeasure μ] {C : Fin n → Set X}
    (hC : ∀ i, MeasurableSet (C i)) (hdisj : Pairwise (Disjoint on C)) {w : Fin n → ℝ≥0∞}
    (hw : ∀ i, w i ≤ μ (C i)) {s : Set X} (hs : MeasurableSet s) :
    ∑ i, w i * μ[s | C i] ≤ μ s := by
  calc ∑ i, w i * μ[s | C i] ≤ ∑ i, μ (C i) * μ[s | C i] := by gcongr with i; exact hw i
    _ = ∑ i, μ (C i ∩ s) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, cond_mul_eq_inter (hC i)]
    _ ≤ μ s := by
        have hd : Pairwise (Disjoint on fun i => C i ∩ s) := fun i j hij =>
          (hdisj hij).mono inter_subset_left inter_subset_left
        calc ∑ i, μ (C i ∩ s) = μ (⋃ i, C i ∩ s) := by
              rw [measure_iUnion hd fun i => (hC i).inter hs, tsum_fintype]
          _ ≤ μ s := measure_mono (iUnion_subset fun i => inter_subset_right)

end Approx

section ApproxMain

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- **Approximate Strassen theorem** (cf. [Str65], Theorem 11; Dudley (2002), Section 11.6).
Let `X` be a separable pseudometric space with its Borel σ-algebra (no completeness), `μ`, `ν`
probability measures on `X`, `δ ≥ 0` and `η > 0`. If `μ(A) ≤ ν(A^δ) + ε` for every Borel `A`
(`StrassenCondition μ ν δ ε`), there is a coupling `π` of `μ` and `ν` with
`π(d(x, y) > δ + 5η) ≤ ε + 3η`. Strassen's theorem (`strassenTheorem`) is the limit
`η → 0`, which needs compactness of the set of couplings. -/
theorem exists_coupling_of_strassenCondition_approx {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {δ ε η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (hcond : StrassenCondition μ ν δ ε) :
    ∃ π : Measure (X × X), IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧
      π.map Prod.snd = ν ∧ π {z | δ + 5 * η < dist z.1 z.2} ≤ ENNReal.ofReal (ε + 3 * η) := by
  classical
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := measure_univ (μ := μ)
    rw [univ_eq_empty_iff.mpr h, measure_empty] at this
    exact zero_ne_one this
  obtain ⟨C, hCm, hCd, hCU, hCdist⟩ := exists_partition_dist_lt (X := X) hη
  -- finitely many cells carry mass at least `1 - η` under `μ` and `ν`
  let s : ℕ → Set X := fun n => ⋃ k ∈ Iio n, C k
  have hsmono : Monotone s := fun m n hmn => biUnion_subset_biUnion_left (Iio_subset_Iio hmn)
  have hsU : ⋃ n, s n = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hCU.symm ▸ mem_univ x : x ∈ ⋃ k, C k)
    exact mem_iUnion.2 ⟨k + 1, mem_iUnion₂.2 ⟨k, by simp, hk⟩⟩
  have hμt := tendsto_measure_iUnion_atTop (μ := μ) hsmono
  have hνt := tendsto_measure_iUnion_atTop (μ := ν) hsmono
  rw [hsU, measure_univ] at hμt hνt
  have hlt : ENNReal.ofReal (1 - η) < 1 := by
    rw [ENNReal.ofReal_lt_one]; linarith
  obtain ⟨n, hμn, hνn⟩ :=
    (((tendsto_order.1 hμt).1 _ hlt).and ((tendsto_order.1 hνt).1 _ hlt)).exists
  let c : Fin n → Set X := fun i => C i
  have hcm : ∀ i, MeasurableSet (c i) := fun i => hCm i
  have hcd : Pairwise (Disjoint on c) := fun i j hij => hCd (Fin.val_injective.ne hij)
  have hsn : s n = ⋃ i ∈ (Finset.univ : Finset (Fin n)), c i := by
    ext x
    simp only [s, c, mem_iUnion, mem_Iio, Finset.mem_univ, exists_true_left]
    constructor
    · rintro ⟨k, hk, hx⟩; exact ⟨⟨k, hk⟩, hx⟩
    · rintro ⟨i, hx⟩; exact ⟨i, i.2, hx⟩
  have hreal : ∀ (ρ : Measure X) [IsFiniteMeasure ρ] (I : Finset (Fin n)),
      ρ.real (⋃ i ∈ I, c i) = ∑ i ∈ I, ρ.real (c i) := fun ρ _ I =>
    measureReal_biUnion_finset (fun i _ j _ hij => hcd hij) fun i _ => hcm i
  have hGm : MeasurableSet (s n) := by
    rw [hsn]; exact Finset.measurableSet_biUnion _ fun i _ => hcm i
  have hμG : 1 - η ≤ ∑ i, μ.real (c i) := by
    rw [← hreal μ, ← hsn, measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hμn.le
  have hνGc : ν.real (s n)ᶜ ≤ η := by
    rw [measureReal_compl hGm, probReal_univ]
    have : 1 - η ≤ ν.real (s n) := by
      rw [measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hνn.le
    linarith
  -- the finite marriage problem
  let R : Fin n → Fin n → Prop := fun i j => ∃ x ∈ c i, ∃ y ∈ c j, dist x y < δ + η
  have hall : ∀ I : Finset (Fin n), ∑ i ∈ I, μ.real (c i) ≤
      ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ I, R i j), ν.real (c j) + (ε + η) := by
    intro I
    set N := Finset.univ.filter (fun j => ∃ i ∈ I, R i j)
    have hAm : MeasurableSet (⋃ i ∈ I, c i) := Finset.measurableSet_biUnion _ fun i _ => hcm i
    have hsub : cthickening δ (⋃ i ∈ I, c i) ⊆ (⋃ j ∈ N, c j) ∪ (s n)ᶜ := by
      intro y hy
      by_cases hyG : y ∈ s n
      · left
        rw [hsn] at hyG
        obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hyG
        refine mem_iUnion₂.2 ⟨j, ?_, hj⟩
        have hlt' : infEDist y (⋃ i ∈ I, c i) < ENNReal.ofReal (δ + η) :=
          lt_of_le_of_lt (mem_cthickening_iff.1 hy)
            ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
        obtain ⟨x, hxA, hxy⟩ := infEDist_lt_iff.1 hlt'
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hxA
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hi, x, hxi, y, hj, by rw [dist_comm]; exact edist_lt_ofReal.1 hxy⟩
      · exact Or.inr hyG
    calc ∑ i ∈ I, μ.real (c i) = μ.real (⋃ i ∈ I, c i) := (hreal μ I).symm
      _ ≤ ν.real (cthickening δ (⋃ i ∈ I, c i)) + ε := hcond _ hAm
      _ ≤ ν.real ((⋃ j ∈ N, c j) ∪ (s n)ᶜ) + ε := by
          linarith [measureReal_mono hsub (measure_ne_top ν ((⋃ j ∈ N, c j) ∪ (s n)ᶜ))]
      _ ≤ ν.real (⋃ j ∈ N, c j) + ν.real (s n)ᶜ + ε := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ ∑ j ∈ N, ν.real (c j) + (ε + η) := by rw [hreal ν N]; linarith
  obtain ⟨g, hg0, hgR, hgrow, hgcol, hgtot⟩ :=
    exists_subflow_of_hall R (a := fun i => μ.real (c i)) (b := fun j => ν.real (c j))
      (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg) (fun I => by convert hall I) hη
  -- gluing
  let π₀ : Measure (X × X) :=
    ∑ i, ∑ j, ENNReal.ofReal (g i j) • (μ[|c i]).prod (ν[|c j])
  have hπ₀ : ∀ t, π₀ t = ∑ i, ∑ j, ENNReal.ofReal (g i j) * (μ[|c i]).prod (ν[|c j]) t := by
    intro t
    simp only [π₀, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  have hrow : ∀ i, ∑ j, ENNReal.ofReal (g i j) ≤ μ (c i) := by
    intro i
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hg0 i j, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hgrow i)
  have hcol : ∀ j, ∑ i, ENNReal.ofReal (g i j) ≤ ν (c j) := by
    intro j
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hg0 i j, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hgcol j)
  have h1 : π₀.map Prod.fst ≤ μ := by
    refine Measure.le_iff.2 fun t ht => ?_
    rw [Measure.map_apply measurable_fst ht, ← prod_univ, hπ₀]
    simp_rw [Measure.prod_prod]
    calc ∑ i, ∑ j, ENNReal.ofReal (g i j) * (μ[t | c i] * ν[|c j] univ)
        ≤ ∑ i, ∑ j, ENNReal.ofReal (g i j) * μ[t | c i] := by
          gcongr with i _ j _
          exact mul_le_of_le_one_right' prob_le_one
      _ = ∑ i, (∑ j, ENNReal.ofReal (g i j)) * μ[t | c i] := by
          simp_rw [Finset.sum_mul]
      _ ≤ μ t := sum_mul_cond_le μ hcm hcd hrow ht
  have h2 : π₀.map Prod.snd ≤ ν := by
    refine Measure.le_iff.2 fun t ht => ?_
    rw [Measure.map_apply measurable_snd ht, ← univ_prod, hπ₀]
    simp_rw [Measure.prod_prod]
    calc ∑ i, ∑ j, ENNReal.ofReal (g i j) * (μ[|c i] univ * ν[t | c j])
        ≤ ∑ i, ∑ j, ENNReal.ofReal (g i j) * ν[t | c j] := by
          gcongr with i _ j _
          exact mul_le_of_le_one_left' prob_le_one
      _ = ∑ j, (∑ i, ENNReal.ofReal (g i j)) * ν[t | c j] := by
          rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ ≤ ν t := sum_mul_cond_le ν hcm hcd hcol ht
  have hbad : π₀ {z : X × X | δ + 5 * η < dist z.1 z.2} = 0 := by
    rw [hπ₀]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hgij : g i j = 0
    · simp [hgij]
    obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := hgR i j hgij
    have hsub : {z : X × X | δ + 5 * η < dist z.1 z.2} ⊆
        (c i)ᶜ ×ˢ univ ∪ univ ×ˢ (c j)ᶜ := by
      rintro ⟨x, y⟩ hz
      by_contra hnot
      simp only [mem_union, mem_prod, mem_compl_iff, mem_univ, and_true, true_and, not_or,
        not_not] at hnot
      have hx := hCdist i x hnot.1 x0 hx0
      have hy := hCdist j y0 hy0 y hnot.2
      have : dist x y < δ + 5 * η := by
        calc dist x y ≤ dist x x0 + dist x0 y := dist_triangle _ _ _
          _ ≤ dist x x0 + (dist x0 y0 + dist y0 y) := by gcongr; exact dist_triangle _ _ _
          _ < 2 * η + (δ + η + 2 * η) := by gcongr
          _ = δ + 5 * η := by ring
      exact absurd hz (not_lt.2 this.le)
    have hzero : (μ[|c i]).prod (ν[|c j]) ((c i)ᶜ ×ˢ univ ∪ univ ×ˢ (c j)ᶜ) = 0 := by
      apply measure_union_null
      · rw [Measure.prod_prod, cond_apply (hcm i), inter_compl_self, measure_empty, mul_zero,
          zero_mul]
      · rw [Measure.prod_prod, cond_apply (hcm j), inter_compl_self, measure_empty, mul_zero,
          mul_zero]
    rw [measure_mono_null hsub hzero, mul_zero]
  have htot : π₀ univ = ENNReal.ofReal (∑ i, ∑ j, g i j) := by
    rw [hπ₀, ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hg0 i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hg0 i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hgij : g i j = 0
    · simp [hgij]
    have hμc : μ (c i) ≠ 0 := by
      intro h0
      have : μ.real (c i) = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
      have hle : g i j ≤ ∑ j', g i j' :=
        Finset.single_le_sum (fun j' _ => hg0 i j') (Finset.mem_univ j)
      have := hgrow i
      have := hg0 i j
      have : g i j = 0 := by linarith
      exact hgij this
    have hνc : ν (c j) ≠ 0 := by
      intro h0
      have : ν.real (c j) = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
      have hle : g i j ≤ ∑ i', g i' j :=
        Finset.single_le_sum (f := fun i' => g i' j) (fun i' _ => hg0 i' j) (Finset.mem_univ i)
      have := hgcol j
      have := hg0 i j
      have : g i j = 0 := by linarith
      exact hgij this
    have := cond_isProbabilityMeasure (μ := μ) hμc
    have := cond_isProbabilityMeasure (μ := ν) hνc
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one]
  have : IsFiniteMeasure π₀ := ⟨by rw [htot]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨π, hπP, hπ1, hπ2, hπs⟩ := exists_coupling_of_map_le h1 h2
  refine ⟨π, hπP, hπ1, hπ2, ?_⟩
  have hS0 : 0 ≤ ∑ i, ∑ j, g i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hg0 i j
  calc π {z : X × X | δ + 5 * η < dist z.1 z.2}
      ≤ π₀ {z : X × X | δ + 5 * η < dist z.1 z.2} + (1 - π₀ univ) := hπs _
    _ = ENNReal.ofReal (1 - ∑ i, ∑ j, g i j) := by
        rw [hbad, zero_add, htot, ENNReal.ofReal_sub _ hS0, ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal (ε + 3 * η) := ENNReal.ofReal_le_ofReal (by linarith)

end ApproxMain

/-! ### Strassen's theorem -/

section Limit

/-- For an open set `G`, the probability measures giving `G` mass at most `c` form a closed set
in the topology of convergence in distribution (portmanteau theorem). -/
lemma isClosed_setOf_measure_open_le {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] {G : Set Ω} (hG : IsOpen G) (c : ℝ≥0∞) :
    IsClosed {ρ : ProbabilityMeasure Ω | (ρ : Measure Ω) G ≤ c} := by
  rw [isClosed_iff_frequently]
  intro ρ hρ
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto (L := 𝓝 ρ) (μs := id)
    tendsto_id hG).trans (liminf_le_of_frequently_le' hρ)

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Strassen's theorem** ([Str65], Theorem 11; see also Dudley (2002), Section 11.6) for every
Polish metric space `X` with its Borel σ-algebra: for probability measures `μ`, `ν` on `X`,
`δ ≥ 0` and `ε`, if `μ(A) ≤ ν(A^δ) + ε` for every Borel `A` (`A^δ` the closed
`δ`-enlargement), there is a coupling `π` of `μ` and `ν` with `π(d(x, y) > δ) ≤ ε`.
This discharges the hypothesis `StrassenCoupling.StrassenTheorem X`.

[Str65] states the theorem for closed sets `A`, which is equivalent: `μ(A) ≤ μ(closure A)` and
`(closure A)^δ = A^δ`, since the distance to a set equals the distance to its closure.
Completeness is used only through the tightness of `μ` and `ν` (Prokhorov's theorem for the set
of couplings); the approximate version `exists_coupling_of_strassenCondition_approx` needs no
completeness. -/
theorem strassenTheorem : StrassenTheorem X := by
  intro μ ν hμ hν δ ε hδ hcond
  have hε : 0 ≤ ε := by simpa using hcond ∅ MeasurableSet.empty
  let η : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hηpos : ∀ k, 0 < η k := fun k => by positivity
  have hηanti : ∀ {k m : ℕ}, k ≤ m → η m ≤ η k := by
    intro k m hkm
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkm 1)
  choose π hπP hπ1 hπ2 hπbad using fun k =>
    exists_coupling_of_strassenCondition_approx (μ := μ) (ν := ν) hδ (hηpos k) hcond
  let P : ℕ → ProbabilityMeasure (X × X) := fun k => ⟨π k, hπP k⟩
  let μ' : ProbabilityMeasure X := ⟨μ, hμ⟩
  let ν' : ProbabilityMeasure X := ⟨ν, hν⟩
  let S : Set (ProbabilityMeasure (X × X)) :=
    {ρ | ρ.map Prod.fst = μ'} ∩ {ρ | ρ.map Prod.snd = ν'}
  have hSclosed : IsClosed S :=
    (isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_fst)).inter
      (isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_snd))
  have hPS : ∀ k, P k ∈ S := fun k => ⟨Subtype.ext (hπ1 k), Subtype.ext (hπ2 k)⟩
  have htight : IsTightMeasureSet
      {x | ∃ ρ ∈ S, ((ρ : ProbabilityMeasure (X × X)) : Measure (X × X)) = x} := by
    apply IsTightMeasureSet.prodMk
    · refine (isTightMeasureSet_singleton (μ := μ)).subset ?_
      rintro _ ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
      exact congrArg (fun r : ProbabilityMeasure X => (r : Measure X)) hρ.1
    · refine (isTightMeasureSet_singleton (μ := ν)).subset ?_
      rintro _ ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
      exact congrArg (fun r : ProbabilityMeasure X => (r : Measure X)) hρ.2
  have hcomp : IsCompact S :=
    (isCompact_closure_of_isTightMeasureSet htight).of_isClosed_subset hSclosed subset_closure
  obtain ⟨ρ, hρS, hρclus⟩ := hcomp.exists_mapClusterPt (f := atTop) (u := P)
    (le_principal_iff.2 (mem_map.2 (univ_mem' hPS)))
  let U : ℕ → Set (X × X) := fun k => {z | δ + 5 * η k < dist z.1 z.2}
  have hUopen : ∀ k, IsOpen (U k) := fun k => isOpen_lt continuous_const continuous_dist
  have hUmono : Monotone U := fun k m hkm z hz => by
    have := hηanti hkm
    show δ + 5 * η m < dist z.1 z.2
    exact lt_of_le_of_lt (b := δ + 5 * η k) (by linarith) hz
  have hρU : ∀ k m, k ≤ m → (ρ : Measure (X × X)) (U k) ≤ ENNReal.ofReal (ε + 3 * η m) := by
    intro k m hkm
    have hcl := isClosed_setOf_measure_open_le (hUopen k) (ENNReal.ofReal (ε + 3 * η m))
    have hev : ∀ᶠ l in atTop, P l ∈ {ρ : ProbabilityMeasure (X × X) |
        (ρ : Measure (X × X)) (U k) ≤ ENNReal.ofReal (ε + 3 * η m)} := by
      filter_upwards [eventually_ge_atTop m] with l hl
      show π l (U k) ≤ _
      calc π l (U k) ≤ π l (U l) := measure_mono (hUmono (hkm.trans hl))
        _ ≤ ENNReal.ofReal (ε + 3 * η l) := hπbad l
        _ ≤ ENNReal.ofReal (ε + 3 * η m) :=
            ENNReal.ofReal_le_ofReal (by linarith [hηanti hl])
    have := hρclus.mem_closure_of_mem _ (mem_map.2 hev)
    rwa [hcl.closure_eq] at this
  have hρU' : ∀ k, (ρ : Measure (X × X)) (U k) ≤ ENNReal.ofReal ε := by
    intro k
    have hη0 : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (ε + 3 * η m)) atTop
        (𝓝 (ENNReal.ofReal ε)) := by
      apply ENNReal.tendsto_ofReal
      simpa using (tendsto_const_nhds (x := ε)).add (hη0.const_mul 3)
    exact ge_of_tendsto ht (eventually_atTop.2 ⟨k, fun m hm => hρU k m hm⟩)
  have hUnion : {z : X × X | δ < dist z.1 z.2} = ⋃ k, U k := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, U]
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (dist z.1 z.2 - δ) / 5 by
        linarith)
      exact ⟨k, by simp only [η]; linarith⟩
    · rintro ⟨k, hk⟩
      linarith [hηpos k]
  refine ⟨ρ, inferInstance, congrArg (fun r : ProbabilityMeasure X => (r : Measure X)) hρS.1,
    congrArg (fun r : ProbabilityMeasure X => (r : Measure X)) hρS.2, ?_⟩
  rw [hUnion, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hε
    (le_of_tendsto' (tendsto_measure_iUnion_atTop hUmono) hρU')

/-- **Strassen's theorem on `ℝ`**, the case used by the Gaussian coupling results
(`StrassenCoupling.StrassenTheorem ℝ`). -/
theorem strassenTheorem_real : StrassenTheorem ℝ := strassenTheorem

/-- **Non-vacuity of `strassenTheorem` and `exists_coupling_of_strassenCondition_approx`.**
For `μ = δ₀` and `ν = (δ₀ + δ₁)/2` on `ℝ` (so `μ ≠ ν`), Strassen's condition holds with
`δ = ε = 1/2`, and Strassen's theorem gives a coupling `π` with `π(|x − y| > 1/2) ≤ 1/2`. -/
theorem exists_coupling_dirac_halfDiracs :
    StrassenCondition (Measure.dirac (0 : ℝ)) halfDiracs (1 / 2) (1 / 2) ∧
      ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧ π.map Prod.fst = Measure.dirac 0 ∧
        π.map Prod.snd = halfDiracs ∧ π.real {z | 1 / 2 < dist z.1 z.2} ≤ 1 / 2 := by
  have hcond : StrassenCondition (Measure.dirac (0 : ℝ)) halfDiracs (1 / 2) (1 / 2) := by
    have h := strassen_without_randomization_counterexample.1
    rwa [Measure.map_dirac' measurable_from_top ()] at h
  exact ⟨hcond, strassenTheorem_real _ _ inferInstance inferInstance _ _ (by norm_num) hcond⟩

end Limit

end StrassenProof
end EmpiricalProcess
