/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.UlamTight
import EmpiricalProcess.Weak.BoundedLipschitzTotallyBounded

/-!
# Separable Borel laws on a complete metric space (Problems 1.12.1–1.12.2, Theorem 1.12.4)

van der Vaart and Wellner (2023), Problems 1.12.1 and 1.12.2 (pp. 74–75) and Theorem 1.12.4,
completeness (p. 72), for **separable** Borel probability measures on a complete metric space
that need not be separable. Ulam's theorem (`isTightMeasureSet_singleton_of_isSeparable`) turns
the book's separability into the tightness used in `Weak.BoundedLipschitzComplete` and
`Weak.BoundedLipschitzTotallyBounded`.

A Borel probability measure `μ` is *separable* if `μ(Tᶜ) = 0` for a separable set `T` (outer
measure; `T` need not be measurable), as elsewhere in the library.

## Main declarations

* `setOf_dBL_lt_mem_nhds`: at a separable law `ν`, the `d_BL`-balls around `ν` are
  neighborhoods of `ν` in the weak topology (from the metrization theorem).
* `isTightMeasureSet_closure`: the weak closure of a uniformly tight set of Borel probability
  measures is uniformly tight (with the same compact sets).
* `isTightMeasureSet_of_totallyBoundedDBL_of_isSeparable`: **Problem 1.12.1, (i) ⇒ (ii)** for
  separable laws on a complete metric space.
* `totallyBoundedDBL_of_isCompact_closure_of_isSeparable`: **Problem 1.12.1, (iii) ⇒ (i)** on
  an arbitrary metric space, when the points of the closure are separable laws.
* `tfae_totallyBoundedDBL_of_isSeparable`: **Problem 1.12.1** in full for separable laws on a
  complete metric space: (i) total boundedness for `d_BL`, (ii) uniform tightness, (iii) relative
  compactness for nets (compact closure consisting of separable laws) and (iii') relative
  compactness for sequences (every sequence has a subsequence converging weakly to a separable
  law) are equivalent.
* `isCompact_iff_isTightMeasureSet_and_isSeqClosed_of_isSeparable`: **Problem 1.12.2** for
  separable laws on a complete metric space.
* `exists_tendsto_dBL_of_cauchy_of_isSeparable`: **Theorem 1.12.4, completeness, "if"**, in the
  book's form: a `d_BL`-Cauchy sequence of separable laws converges in `d_BL` to a separable
  law.

## Deviations

* Relative compactness (iii) is stated in Mathlib's weak topology on `ProbabilityMeasure D`
  (all Borel probability measures), together with the requirement that the limit points be
  separable; the book works inside the set of separable laws, where this requirement is
  implicit. Under (ii) every limit point is automatically separable (it is tight), so the
  requirement only matters in (iii) ⇒ (i). It is kept there because the proof uses that
  `d_BL`-balls around the limit points are weak neighborhoods, which is known only at separable
  laws. Whether it can be dropped on a nonseparable `D` depends on whether every Borel
  probability measure on `D` is separable (the Marczewski–Sikorski theorem gives this unless the
  density of `D` is at least a real-valued measurable cardinal); this is not settled here.
* Total boundedness is stated with centers in the set (`TotallyBoundedDBL`), as in
  `Weak.BoundedLipschitzTotallyBounded`.
* The book does not say whether the limits in Problem 1.12.2 ("contains the limit of every
  converging sequence") are taken among separable laws; here the limit may be any Borel
  probability measure (`IsSeqClosed` in `ProbabilityMeasure D`). Under uniform tightness the
  two readings agree: a weak sequential limit of members of the set lies in its weak closure,
  which is uniformly tight (`isTightMeasureSet_closure`) and so consists of separable laws.
  The theorem therefore matches the book under either reading.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric TopologicalSpace
open scoped ENNReal

variable {D : Type*} [MetricSpace D] [MeasurableSpace D]

section Nhds

variable [OpensMeasurableSpace D]

/-- At a Borel probability measure `ν` concentrated on a separable set, the `d_BL`-ball
`{ρ : d_BL(ρ, ν) < ε}` is a neighborhood of `ν` in the weak topology (Theorem 1.12.4,
metrization, p. 72, through `tendsto_iff_tendsto_dBL_of_isSeparable`). -/
theorem setOf_dBL_lt_mem_nhds {ν : ProbabilityMeasure D} {T : Set D} (hT : IsSeparable T)
    (hνT : (ν : Measure D) Tᶜ = 0) {ε : ℝ} (hε : 0 < ε) :
    {ρ : ProbabilityMeasure D | dBL (ρ : Measure D) ν < ε} ∈ 𝓝 ν :=
  ((tendsto_iff_tendsto_dBL_of_isSeparable (μs := id) hT hνT).1 tendsto_id).eventually
    (gt_mem_nhds hε)

/-- The weak closure of a uniformly tight set of Borel probability measures is uniformly tight,
with the same compact sets: if `μ(Kᶜ) ≤ ε` for all `μ ∈ S`, then also for all `μ` in the weak
closure of `S` (portmanteau for the closed set `K`). -/
theorem isTightMeasureSet_closure {S : Set (ProbabilityMeasure D)}
    (hS : IsTightMeasureSet {((μ : ProbabilityMeasure D) : Measure D) | μ ∈ S}) :
    IsTightMeasureSet {((μ : ProbabilityMeasure D) : Measure D) | μ ∈ closure S} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hS ⊢
  intro ε hε
  obtain ⟨K, hK, hKS⟩ := hS ε hε
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  have : (𝓝[S] ν).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hν
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (L := 𝓝[S] ν)
    (μs := id) (tendsto_id.mono_left nhdsWithin_le_nhds) hK.isClosed
  have hev : ∀ᶠ ρ in 𝓝[S] ν, 1 - ε ≤ ((id ρ : ProbabilityMeasure D) : Measure D) K := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have h1 : ((ρ : ProbabilityMeasure D) : Measure D) Kᶜ ≤ ε := hKS _ ⟨ρ, hρ, rfl⟩
    rw [prob_compl_eq_one_sub hK.isClosed.measurableSet] at h1
    calc 1 - ε ≤ 1 - (1 - ((ρ : ProbabilityMeasure D) : Measure D) K) := tsub_le_tsub_left h1 1
      _ = _ := ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one
  have hνK : 1 - ε ≤ (ν : Measure D) K := (le_limsup_of_frequently_le hev.frequently).trans hlim
  rw [prob_compl_eq_one_sub hK.isClosed.measurableSet]
  calc 1 - (ν : Measure D) K ≤ 1 - (1 - ε) := tsub_le_tsub_left hνK 1
    _ ≤ ε := by rw [tsub_le_iff_right]; exact le_add_tsub

/-- **Problem 1.12.1, (iii) ⇒ (i)** (p. 74) on an arbitrary metric space: a set of Borel
probability measures whose weak closure is compact and consists of separable laws is totally
bounded for `d_BL`. The `d_BL`-balls around the points of the closure are neighborhoods
(`setOf_dBL_lt_mem_nhds`), so finitely many of radius `ε/2` cover the closure; each center is
within `ε/2` of a member of `S`. Compare `totallyBoundedDBL_of_isCompact_closure` (separable
`D`, no condition on the closure). -/
theorem totallyBoundedDBL_of_isCompact_closure_of_isSeparable {S : Set (ProbabilityMeasure D)}
    (hS : IsCompact (closure S))
    (hsep : ∀ ν ∈ closure S, ∃ T : Set D, IsSeparable T ∧ (ν : Measure D) Tᶜ = 0) :
    TotallyBoundedDBL S := by
  classical
  intro ε hε
  have hU : ∀ ν (hν : ν ∈ closure S),
      {ρ : ProbabilityMeasure D | dBL (ρ : Measure D) ν < ε / 2} ∈ 𝓝 ν := fun ν hν =>
    setOf_dBL_lt_mem_nhds (hsep ν hν).choose_spec.1 (hsep ν hν).choose_spec.2 (half_pos hε)
  obtain ⟨c, hcov⟩ := hS.elim_nhds_subcover'
    (fun ν _ => {ρ : ProbabilityMeasure D | dBL (ρ : Measure D) ν < ε / 2}) hU
  have hnear : ∀ ν : closure S, ∃ s ∈ S, dBL (s : Measure D) (ν : Measure D) < ε / 2 := by
    intro ν
    obtain ⟨s, hs1, hs2⟩ := mem_closure_iff_nhds.1 ν.2 _ (hU ν ν.2)
    exact ⟨s, hs2, hs1⟩
  choose s hsS hs using hnear
  refine ⟨c.image s, fun x hx => ?_, fun μ hμ => ?_⟩
  · obtain ⟨ν, -, rfl⟩ := Finset.mem_image.1 hx
    exact hsS ν
  · obtain ⟨ν, hνc, hν⟩ := mem_iUnion₂.1 (hcov (subset_closure hμ))
    refine ⟨s ν, Finset.mem_image_of_mem _ hνc, ?_⟩
    have := dBL_triangle (s ν : Measure D) (ν : Measure D) (μ : Measure D)
    have h2 : dBL (μ : Measure D) ν < ε / 2 := hν
    rw [dBL_comm] at h2
    linarith [hs ν]

/-- Every member of the weak closure of a uniformly tight set of Borel probability measures on a
metric space is a separable law. -/
theorem exists_isSeparable_measure_compl_eq_zero_of_mem_closure {S : Set (ProbabilityMeasure D)}
    (hS : IsTightMeasureSet {((μ : ProbabilityMeasure D) : Measure D) | μ ∈ S})
    {ν : ProbabilityMeasure D} (hν : ν ∈ closure S) :
    ∃ T : Set D, IsSeparable T ∧ (ν : Measure D) Tᶜ = 0 := by
  obtain ⟨T, -, hT, hνT⟩ := exists_isSeparable_measure_compl_eq_zero_of_isTightMeasureSet
    ((isTightMeasureSet_closure hS).subset (singleton_subset_iff.2 ⟨ν, hν, rfl⟩))
  exact ⟨T, hT, hνT⟩

end Nhds

section Complete

variable [BorelSpace D] [CompleteSpace D]

/-- **Problem 1.12.1, (i) ⇒ (ii)** (p. 74), in the book's form: on a complete metric space, a set
of separable Borel probability measures that is totally bounded for `d_BL` is uniformly tight.
From `isTightMeasureSet_of_totallyBoundedDBL` and Ulam's theorem. -/
theorem isTightMeasureSet_of_totallyBoundedDBL_of_isSeparable {S : Set (ProbabilityMeasure D)}
    (hsep : ∀ μ ∈ S, ∃ T : Set D, IsSeparable T ∧ (μ : Measure D) Tᶜ = 0)
    (htb : TotallyBoundedDBL S) :
    IsTightMeasureSet {((μ : ProbabilityMeasure D) : Measure D) | μ ∈ S} :=
  isTightMeasureSet_of_totallyBoundedDBL (fun μ hμ =>
    isTightMeasureSet_singleton_of_isSeparable (hsep μ hμ).choose_spec.1
      (hsep μ hμ).choose_spec.2) htb

/-- **Problem 1.12.1** (p. 74) for separable Borel probability measures on a complete metric
space: for a set `S` of separable laws, the following are equivalent:
(i) `S` is totally bounded for `d_BL`;
(ii) `S` is uniformly tight;
(iii) `S` is relatively compact for nets: its weak closure is compact and consists of separable
laws;
(iii') `S` is relatively compact for sequences: every sequence in `S` has a subsequence that
converges weakly to a separable law. -/
theorem tfae_totallyBoundedDBL_of_isSeparable {S : Set (ProbabilityMeasure D)}
    (hsep : ∀ μ ∈ S, ∃ T : Set D, IsSeparable T ∧ (μ : Measure D) Tᶜ = 0) :
    [TotallyBoundedDBL S,
      IsTightMeasureSet {((μ : ProbabilityMeasure D) : Measure D) | μ ∈ S},
      IsCompact (closure S) ∧
        ∀ ν ∈ closure S, ∃ T : Set D, IsSeparable T ∧ (ν : Measure D) Tᶜ = 0,
      ∀ μs : ℕ → ProbabilityMeasure D, (∀ n, μs n ∈ S) → ∃ ν : ProbabilityMeasure D,
        (∃ T : Set D, IsSeparable T ∧ (ν : Measure D) Tᶜ = 0) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 ν)].TFAE := by
  tfae_have 1 → 2 := isTightMeasureSet_of_totallyBoundedDBL_of_isSeparable hsep
  tfae_have 2 → 3 := fun h =>
    ⟨isCompact_closure_of_isTightMeasureSet h, fun ν hν =>
      exists_isSeparable_measure_compl_eq_zero_of_mem_closure h hν⟩
  tfae_have 3 → 1 := fun h => totallyBoundedDBL_of_isCompact_closure_of_isSeparable h.1 h.2
  tfae_have 3 → 4 := by
    rintro ⟨hc, hcl⟩ μs hμs
    obtain ⟨ν, hν, hcl'⟩ := hc.exists_mapClusterPt (f := atTop) (u := μs)
      (tendsto_principal.2 (Eventually.of_forall fun n => subset_closure (hμs n)))
    obtain ⟨T, hT, hνT⟩ := hcl ν hν
    have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, dBL (μs n : Measure D) ν < 1 / ((k : ℝ) + 1) :=
      fun k => hcl'.frequently (setOf_dBL_lt_mem_nhds hT hνT Nat.one_div_pos_of_nat)
    obtain ⟨φ, hφ, hφk⟩ := extraction_forall_of_frequently hfreq
    refine ⟨ν, ⟨T, hT, hνT⟩, φ, hφ, (tendsto_iff_tendsto_dBL_of_isSeparable hT hνT).2 ?_⟩
    refine squeeze_zero (fun k => dBL_nonneg _ _) (fun k => (hφk k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  tfae_have 4 → 1 := by
    intro h
    by_contra hnot
    simp only [TotallyBoundedDBL, not_forall, not_exists, not_and, not_lt] at hnot
    obtain ⟨ε, hε, hfar⟩ := hnot
    obtain ⟨μs, hμS, hsep'⟩ := exists_seq_of_forall_finset_exists (· ∈ S)
      (fun ν μ => ε ≤ dBL (ν : Measure D) μ) fun t ht => by
        obtain ⟨μ, hμ, hμt⟩ := hfar t ht
        exact ⟨μ, hμ, hμt⟩
    obtain ⟨ν, ⟨T, hT, hνT⟩, φ, hφ, hlim⟩ := h μs hμS
    have hd := (tendsto_iff_tendsto_dBL_of_isSeparable hT hνT).1 hlim
    obtain ⟨N, hN⟩ := (hd.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
    have h1 := hN N le_rfl
    have h2 := hN (N + 1) (Nat.le_succ N)
    have h3 := hsep' (φ N) (φ (N + 1)) (hφ (Nat.lt_succ_self N))
    have h4 := dBL_triangle (μs (φ N) : Measure D) (ν : Measure D) (μs (φ (N + 1)) : Measure D)
    rw [dBL_comm (ν : Measure D)] at h4
    simp only [Function.comp_apply] at h1 h2
    linarith
  tfae_finish

/-- **Problem 1.12.2** (p. 75) for separable Borel probability measures on a complete metric
space: a set of separable laws is compact for the weak topology if and only if it is uniformly
tight and contains the limit of every weakly converging sequence in it. For "if", a point `ν` of
the weak closure is tight (`isTightMeasureSet_closure`), hence separable, so its `d_BL`-balls are
neighborhoods and `ν` is the limit of a sequence in the set. Compare
`isCompact_iff_isTightMeasureSet_and_isSeqClosed` (separable complete `D`, all laws). -/
theorem isCompact_iff_isTightMeasureSet_and_isSeqClosed_of_isSeparable
    {S : Set (ProbabilityMeasure D)}
    (hsep : ∀ μ ∈ S, ∃ T : Set D, IsSeparable T ∧ (μ : Measure D) Tᶜ = 0) :
    IsCompact S ↔
      IsTightMeasureSet {((μ : ProbabilityMeasure D) : Measure D) | μ ∈ S} ∧ IsSeqClosed S := by
  constructor
  · intro hS
    have hcl : closure S = S := hS.isClosed.closure_eq
    have h3 : IsCompact (closure S) ∧
        ∀ ν ∈ closure S, ∃ T : Set D, IsSeparable T ∧ (ν : Measure D) Tᶜ = 0 :=
      ⟨by rwa [hcl], by rw [hcl]; exact hsep⟩
    exact ⟨((tfae_totallyBoundedDBL_of_isSeparable hsep).out 3 2).1 h3, hS.isClosed.isSeqClosed⟩
  · rintro ⟨ht, hseq⟩
    suffices hcl : closure S ⊆ S by
      have h := isCompact_closure_of_isTightMeasureSet ht
      rwa [(subset_closure.antisymm hcl).symm] at h
    intro ν hν
    obtain ⟨T, hT, hνT⟩ := exists_isSeparable_measure_compl_eq_zero_of_mem_closure ht hν
    have hex : ∀ n : ℕ, ∃ μ ∈ S, dBL (μ : Measure D) ν < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨μ, h1, h2⟩ := mem_closure_iff_nhds.1 hν _
        (setOf_dBL_lt_mem_nhds hT hνT Nat.one_div_pos_of_nat)
      exact ⟨μ, h2, h1⟩
    choose μs hμS hμd using hex
    refine hseq hμS ((tendsto_iff_tendsto_dBL_of_isSeparable hT hνT).2 ?_)
    exact squeeze_zero (fun n => dBL_nonneg _ _) (fun n => (hμd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Theorem 1.12.4, completeness, "if"** (p. 72), in the book's form: on a complete metric
space every `d_BL`-Cauchy sequence of separable Borel probability measures converges in `d_BL`
to a separable Borel probability measure. From `exists_tendsto_dBL_of_cauchy` (tight laws) and
Ulam's theorem in both directions. -/
theorem exists_tendsto_dBL_of_cauchy_of_isSeparable (P : ℕ → Measure D)
    [∀ n, IsProbabilityMeasure (P n)]
    (hsep : ∀ n, ∃ T : Set D, IsSeparable T ∧ P n Tᶜ = 0)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, dBL (P m) (P n) < ε) :
    ∃ Q : Measure D, IsProbabilityMeasure Q ∧ (∃ T : Set D, IsSeparable T ∧ Q Tᶜ = 0) ∧
      Tendsto (fun n => dBL (P n) Q) atTop (𝓝 0) := by
  obtain ⟨Q, hQ, hQt, hlim⟩ := exists_tendsto_dBL_of_cauchy P
    (fun n => isTightMeasureSet_singleton_of_isSeparable (hsep n).choose_spec.1
      (hsep n).choose_spec.2) hc
  obtain ⟨T, -, hT, hQT⟩ := exists_isSeparable_measure_compl_eq_zero_of_isTightMeasureSet hQt
  exact ⟨Q, hQ, ⟨T, hT, hQT⟩, hlim⟩

/-- Non-vacuity of `exists_tendsto_dBL_of_cauchy_of_isSeparable`: the constant sequence of a
Dirac law on an arbitrary complete metric space. -/
example (a : D) : ∃ Q : Measure D, IsProbabilityMeasure Q ∧
    (∃ T : Set D, IsSeparable T ∧ Q Tᶜ = 0) ∧
      Tendsto (fun _ : ℕ => dBL (Measure.dirac a) Q) atTop (𝓝 0) :=
  exists_tendsto_dBL_of_cauchy_of_isSeparable (fun _ => Measure.dirac a)
    (fun _ => ⟨{a}, (countable_singleton a).isSeparable, by simp⟩) fun ε hε =>
      ⟨0, fun _ _ _ _ => by rw [(dBL_eq_zero_iff _ _).2 rfl]; exact hε⟩

/-- Non-vacuity of `tfae_totallyBoundedDBL_of_isSeparable` and
`isCompact_iff_isTightMeasureSet_and_isSeqClosed_of_isSeparable`: on any complete metric space
(not necessarily separable), the singleton of a Dirac law is a compact set of separable laws, so
it is uniformly tight and totally bounded for `d_BL`. -/
example (a : D) :
    TotallyBoundedDBL ({⟨Measure.dirac a, inferInstance⟩} : Set (ProbabilityMeasure D)) ∧
      IsTightMeasureSet {((μ : ProbabilityMeasure D) : Measure D) |
        μ ∈ ({⟨Measure.dirac a, inferInstance⟩} : Set (ProbabilityMeasure D))} := by
  have hsep : ∀ μ ∈ ({⟨Measure.dirac a, inferInstance⟩} : Set (ProbabilityMeasure D)),
      ∃ T : Set D, IsSeparable T ∧ (μ : Measure D) Tᶜ = 0 := by
    intro μ hμ
    rw [mem_singleton_iff.1 hμ]
    exact ⟨{a}, (countable_singleton a).isSeparable, by simp⟩
  have h := (isCompact_iff_isTightMeasureSet_and_isSeqClosed_of_isSeparable hsep).1
    isCompact_singleton
  exact ⟨((tfae_totallyBoundedDBL_of_isSeparable hsep).out 2 1).1 h.1, h.1⟩

end Complete

end EmpiricalProcess
