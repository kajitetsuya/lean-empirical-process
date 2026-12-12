/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.BoundedLipschitzComplete
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Uniform tightness and weak compactness (Problems 1.12.1–1.12.2)

van der Vaart and Wellner (2023), Problems 1.12.1 and 1.12.2 (pp. 74–75), for sets of Borel
probability measures on a separable complete metric space, with the topology of weak
convergence (Mathlib's `ProbabilityMeasure`).

## Main declarations

* `isTightMeasureSet_iff_isCompact_closure`: **Problem 1.12.1, (ii) ⇔ (iii)**, relative
  compactness in the sense of nets (compact closure), from Mathlib's Prokhorov theorem and its
  converse.
* `exists_subseq_tendsto_of_isTightMeasureSet`: **Problem 1.12.1, (ii) ⇒ (iii)** in the sense of
  sequences.
* `isCompact_iff_isTightMeasureSet_and_isSeqClosed`: **Problem 1.12.2**.

## Deviations

The book assumes the measures separable on a complete metric space; here the space itself is
separable (second countable). The implication (i) ⇒ (ii) of Problem 1.12.1 is
`exists_isCompact_forall_measure_compl_le_of_cauchy` (for `d_BL`-Cauchy sequences) in
`Weak.BoundedLipschitzComplete`; for `d_BL`-totally bounded sets it is
`isTightMeasureSet_of_totallyBoundedDBL` (`Weak.BoundedLipschitzTotallyBounded`). The book's
form of Problems 1.12.1 and 1.12.2, for separable laws on a complete metric space, is in
`Weak.BoundedLipschitzSeparableLaws`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {S : Set (ProbabilityMeasure X)}

/-- **Problem 1.12.1, (ii) ⇔ (iii)** (p. 74): a set of Borel probability measures on a separable
complete metric space is uniformly tight if and only if it is relatively compact for the weak
topology (every net in it has a weakly convergent subnet, i.e. its closure is compact). -/
theorem isTightMeasureSet_iff_isCompact_closure :
    IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ S} ↔
      IsCompact (closure S) :=
  ⟨isCompact_closure_of_isTightMeasureSet, isTightMeasureSet_of_isCompact_closure⟩

omit [CompleteSpace X] in
/-- **Problem 1.12.1, (ii) ⇒ (iii)** for sequences (p. 74): every sequence in a uniformly tight
set has a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_of_isTightMeasureSet
    (h : IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ S})
    {μ : ℕ → ProbabilityMeasure X} (hμ : ∀ n, μ n ∈ S) :
    ∃ ν ∈ closure S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) :=
  (isCompact_closure_of_isTightMeasureSet h).tendsto_subseq fun n => subset_closure (hμ n)

/-- **Problem 1.12.2** (p. 75): a set of Borel probability measures on a separable complete
metric space is compact for the weak topology if and only if it is uniformly tight and contains
the limit of every weakly converging sequence in it. -/
theorem isCompact_iff_isTightMeasureSet_and_isSeqClosed :
    IsCompact S ↔
      IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ S} ∧ IsSeqClosed S := by
  constructor
  · intro hS
    refine ⟨isTightMeasureSet_of_isCompact_closure (by rwa [hS.isClosed.closure_eq]), ?_⟩
    exact hS.isClosed.isSeqClosed
  · rintro ⟨ht, hc⟩
    have hcl : IsClosed S := hc.isClosed
    simpa [hcl.closure_eq] using isCompact_closure_of_isTightMeasureSet ht

/-- Non-vacuity of `isTightMeasureSet_iff_isCompact_closure`: a singleton has compact closure,
hence is uniformly tight. -/
example (μ : ProbabilityMeasure X) :
    IsTightMeasureSet {((ν : ProbabilityMeasure X) : Measure X) | ν ∈ ({μ} : Set _)} :=
  isTightMeasureSet_iff_isCompact_closure.2 (by rw [closure_singleton]; exact isCompact_singleton)

/-- Non-vacuity: a singleton is compact, hence uniformly tight and sequentially closed. -/
example (μ : ProbabilityMeasure X) :
    IsTightMeasureSet {((ν : ProbabilityMeasure X) : Measure X) | ν ∈ ({μ} : Set _)} ∧
      IsSeqClosed ({μ} : Set (ProbabilityMeasure X)) :=
  isCompact_iff_isTightMeasureSet_and_isSeqClosed.1 isCompact_singleton

end EmpiricalProcess
