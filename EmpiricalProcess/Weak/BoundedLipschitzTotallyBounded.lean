/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.TightCompact

/-!
# Total boundedness for the bounded Lipschitz metric (Problem 1.12.1)

van der Vaart and Wellner (2023), Problem 1.12.1 (p. 74): for a collection `L` of separable
Borel probability measures on a complete metric space, (i) `L` is totally bounded for the
bounded Lipschitz metric `d_BL`; (ii) `L` is uniformly tight; (iii) `L` is relatively compact.

## Main declarations

* `TotallyBoundedDBL S`: for every `ε > 0` there is a finite subset `t ⊆ S` with every member of
  `S` within `d_BL`-distance `ε` of some member of `t`.
* `isTightMeasureSet_of_totallyBoundedDBL`: **Problem 1.12.1, (i) ⇒ (ii)**: on a complete metric
  space a `d_BL`-totally bounded set of tight Borel probability measures is uniformly tight. No
  separability of the space is needed. The proof follows the book's hint.
* `totallyBoundedDBL_of_isCompact_closure`: **Problem 1.12.1, (iii) ⇒ (i)** on a separable
  space ("relative compactness implies total boundedness for any semimetric space"), through
  the metrization of weak convergence by `d_BL` (`tendsto_iff_tendsto_dBL_of_isSeparable`).
* `tfae_totallyBoundedDBL_isTightMeasureSet_isCompact_closure`: **Problem 1.12.1**,
  (i) ⇔ (ii) ⇔ (iii) on a separable complete
  metric space, with (ii) ⇔ (iii) from `isTightMeasureSet_iff_isCompact_closure`.

## Deviations

* Total boundedness is stated with centers in `S`. This is equivalent to total boundedness in
  the ambient (pseudo)metric `d_BL`, up to doubling `ε`; the centers must be tight measures for
  the hint's argument, and members of `S` are.
* The book's "separable Borel measures" are replaced by tight Borel probability measures in
  (i) ⇒ (ii), and by a second countable `D` in the equivalence. On a complete metric space
  separable and tight agree (Ulam's theorem, `Weak.UlamTight`); the book's form, for separable
  laws on a complete metric space that need not be separable, is
  `tfae_totallyBoundedDBL_of_isSeparable` in `Weak.BoundedLipschitzSeparableLaws`.
* Relative compactness (iii) is compactness of the closure in Mathlib's topology of weak
  convergence on `ProbabilityMeasure D` (nets have convergent subnets); the sequential form is
  `exists_subseq_tendsto_of_isTightMeasureSet` (`Weak.TightCompact`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

variable {D : Type*} [MetricSpace D] [MeasurableSpace D]

/-- A set of probability measures is **totally bounded for `d_BL`**: for every `ε > 0` there is
a finite subset `t ⊆ S` such that every member of `S` is within `d_BL`-distance `ε` of a member
of `t` (Problem 1.12.1 (i), p. 74; centers taken in `S`). -/
def TotallyBoundedDBL (S : Set (ProbabilityMeasure D)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : Finset (ProbabilityMeasure D), (↑t : Set _) ⊆ S ∧
    ∀ μ ∈ S, ∃ ν ∈ t, dBL (ν : Measure D) μ < ε

/-- **Problem 1.12.1, (i) ⇒ (ii)** (p. 74): on a complete metric space, a set of tight Borel
probability measures that is totally bounded for `d_BL` is uniformly tight: for every `ε > 0`
there is a compact `K` with `μ(D − K) ≤ ε` for all `μ ∈ S`. The proof follows the book's hint:
compacts for the finitely many centers, finite `δ`-nets `G_m` of their union, and
`K = closure (⋂_m G_m^{2δ_m})`. -/
theorem exists_isCompact_forall_measure_compl_le_of_totallyBoundedDBL [OpensMeasurableSpace D]
    [CompleteSpace D] {S : Set (ProbabilityMeasure D)}
    (htight : ∀ μ ∈ S, IsTightMeasureSet {(μ : Measure D)}) (htb : TotallyBoundedDBL S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set D, IsCompact K ∧ ∀ μ ∈ S, (μ : Measure D) Kᶜ ≤ ENNReal.ofReal ε := by
  classical
  set e : ℕ → ℝ := fun m => min 1 (ε / 2 / 2 ^ m / 2) with hedef
  have he0 : ∀ m, 0 < e m := fun m => lt_min one_pos (by positivity)
  have he1 : ∀ m, e m ≤ 1 := fun m => min_le_left _ _
  have he2 : ∀ m, 2 * e m ≤ ε / 2 / 2 ^ m := fun m => by
    have := min_le_right 1 (ε / 2 / 2 ^ m / 2); simp only [hedef]; linarith
  choose t htS htnet using fun m => htb (e m ^ 2) (by have := he0 m; positivity)
  have hK : ∀ (m : ℕ) (ν : ProbabilityMeasure D), ∃ K : Set D, IsCompact K ∧
      (ν ∈ S → (ν : Measure D) Kᶜ ≤ ENNReal.ofReal (e m)) := fun m ν => by
    by_cases hν : ν ∈ S
    · obtain ⟨K, hK, hle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
        (htight ν hν) (ENNReal.ofReal (e m)) (ENNReal.ofReal_pos.2 (he0 m))
      exact ⟨K, hK, fun _ => hle _ rfl⟩
    · exact ⟨∅, isCompact_empty, fun h => absurd h hν⟩
  choose Kc hKc hKle using hK
  set F : ℕ → Set D := fun m => ⋃ ν ∈ t m, Kc m ν with hFdef
  have hF : ∀ m, IsCompact (F m) := fun m => (t m).isCompact_biUnion fun ν _ => hKc m ν
  choose G hGfin hGcov using fun m => Metric.totallyBounded_iff.1 (hF m).totallyBounded (e m)
    (he0 m)
  set A : ℕ → Set D := fun m => thickening (2 * e m) (G m) with hAdef
  have hFG : ∀ m, F m ⊆ thickening (e m) (G m) := fun m x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hGcov m hx)
    exact mem_thickening_iff.2 ⟨y, hy, hxy⟩
  have hPF : ∀ m, ∀ ν ∈ t m, 1 - e m ≤ (ν : Measure D).real (thickening (e m) (G m)) :=
    fun m ν hν => (one_sub_le_measureReal (hKc m ν).isClosed.measurableSet (he0 m).le
      (hKle m ν (htS m hν))).trans (measureReal_mono ((subset_biUnion_of_mem hν).trans (hFG m)))
  have hPA : ∀ m, ∀ μ ∈ S, 1 - 2 * e m ≤ (μ : Measure D).real (A m) := by
    intro m μ hμ
    obtain ⟨ν, hν, hd⟩ := htnet m μ hμ
    have hA := measureReal_le_thickening_add_dBL (ν : Measure D) (μ : Measure D)
      (isOpen_thickening (δ := e m) (E := G m)).measurableSet (he0 m) (he1 m)
    have hd' : dBL (ν : Measure D) μ / e m < e m := by
      rw [div_lt_iff₀ (he0 m)]
      nlinarith
    have hsub : thickening (e m) (thickening (e m) (G m)) ⊆ A m := by
      refine (thickening_thickening_subset _ _ _).trans ?_
      simp only [hAdef, two_mul]; exact subset_rfl
    have := hPF m ν hν
    linarith [measureReal_mono (μ := (μ : Measure D)) hsub]
  set K : Set D := closure (⋂ m, A m) with hKdef
  have htbK : TotallyBounded (⋂ m, A m) := by
    refine Metric.totallyBounded_iff.2 fun r hr => ?_
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (ε / 2 / r) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨G m, hGfin m, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 (mem_iInter.1 hx m)
    refine mem_iUnion₂.2 ⟨y, hy, mem_ball.2 (hxy.trans_le ?_)⟩
    have h1 := he2 m
    have h2 : ε / 2 / 2 ^ m ≤ r := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hr] at hm
      linarith
    linarith
  refine ⟨K, htbK.closure.isCompact_of_isClosed isClosed_closure, fun μ hμ => ?_⟩
  calc (μ : Measure D) Kᶜ ≤ (μ : Measure D) (⋂ m, A m)ᶜ :=
        measure_mono (compl_subset_compl.2 subset_closure)
    _ = (μ : Measure D) (⋃ m, (A m)ᶜ) := by rw [compl_iInter]
    _ ≤ ∑' m, (μ : Measure D) (A m)ᶜ := measure_iUnion_le _
    _ ≤ ∑' m, ENNReal.ofReal (ε / 2 / 2 ^ m) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        exact (measure_compl_le_ofReal isOpen_thickening.measurableSet (hPA m μ hμ)).trans
          (ENNReal.ofReal_le_ofReal (he2 m))
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (summable_geometric_two' ε),
          tsum_geometric_two']

/-- **Problem 1.12.1, (i) ⇒ (ii)** (p. 74), in Mathlib's form of uniform tightness. -/
theorem isTightMeasureSet_of_totallyBoundedDBL [OpensMeasurableSpace D] [CompleteSpace D]
    {S : Set (ProbabilityMeasure D)} (htight : ∀ μ ∈ S, IsTightMeasureSet {(μ : Measure D)})
    (htb : TotallyBoundedDBL S) :
    IsTightMeasureSet {((μ : ProbabilityMeasure D) : Measure D) | μ ∈ S} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨∅, isCompact_empty, fun _ _ => by rw [htop]; exact le_top⟩
  obtain ⟨K, hK, hle⟩ := exists_isCompact_forall_measure_compl_le_of_totallyBoundedDBL htight htb
    (ENNReal.toReal_pos hε.ne' htop)
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (hle μ hμ).trans (ENNReal.ofReal_toReal htop).le

section Separable

variable [SecondCountableTopology D] [BorelSpace D]

/-- On a separable metric space `ν ↦ d_BL(μ, ν)` is continuous for the weak topology. -/
theorem continuous_dBL_left (μ : ProbabilityMeasure D) :
    Continuous fun ν : ProbabilityMeasure D => dBL (μ : Measure D) ν := by
  rw [continuous_iff_continuousAt]
  intro ν
  have h : Tendsto (fun ρ : ProbabilityMeasure D => dBL (ρ : Measure D) ν) (𝓝 ν) (𝓝 0) :=
    (tendsto_iff_tendsto_dBL_of_isSeparable (S := univ) (TopologicalSpace.isSeparable_univ_iff.2
      inferInstance) (by simp)).1 tendsto_id
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun ρ => ?_) h
  rw [Real.dist_eq, abs_le]
  have h1 := dBL_triangle (μ : Measure D) (ρ : Measure D) (ν : Measure D)
  have h2 := dBL_triangle (μ : Measure D) (ν : Measure D) (ρ : Measure D)
  rw [dBL_comm (ν : Measure D) (ρ : Measure D)] at h2
  constructor <;> linarith

/-- **Problem 1.12.1, (iii) ⇒ (i)** (p. 74) on a separable metric space: a set of Borel
probability measures with compact closure in the weak topology is totally bounded for `d_BL`.
The `d_BL`-balls are open (`continuous_dBL_left`), so finitely many balls of radius `ε/2`
centered in the closure cover it; each center is within `ε/2` of a member of `S`. -/
theorem totallyBoundedDBL_of_isCompact_closure {S : Set (ProbabilityMeasure D)}
    (hS : IsCompact (closure S)) : TotallyBoundedDBL S := by
  classical
  intro ε hε
  obtain ⟨c, hcov⟩ := hS.elim_finite_subcover
    (fun ν : closure S => {ρ : ProbabilityMeasure D | dBL (ν : Measure D) ρ < ε / 2})
    (fun ν => isOpen_lt (continuous_dBL_left (ν : ProbabilityMeasure D)) continuous_const)
    (fun ρ hρ => mem_iUnion.2 ⟨⟨ρ, hρ⟩, by
      have := dBL_eq_zero_iff (ρ : Measure D) (ρ : Measure D)
      simp only [mem_ofPred_eq, this.2 rfl]
      exact half_pos hε⟩)
  have hnear : ∀ ν : closure S, ∃ s ∈ S, dBL (s : Measure D) (ν : Measure D) < ε / 2 := by
    intro ν
    have hopen : IsOpen {ρ : ProbabilityMeasure D | dBL (ν : Measure D) ρ < ε / 2} :=
      isOpen_lt (continuous_dBL_left _) continuous_const
    have hmem : (ν : ProbabilityMeasure D) ∈
        {ρ : ProbabilityMeasure D | dBL (ν : Measure D) ρ < ε / 2} := by
      simp only [mem_ofPred_eq, (dBL_eq_zero_iff (ν : Measure D) (ν : Measure D)).2 rfl]
      exact half_pos hε
    obtain ⟨s, hs1, hs2⟩ := mem_closure_iff.1 ν.2 _ hopen hmem
    exact ⟨s, hs2, by rw [dBL_comm]; exact hs1⟩
  choose s hsS hs using hnear
  refine ⟨c.image s, fun x hx => ?_, fun μ hμ => ?_⟩
  · obtain ⟨ν, -, rfl⟩ := Finset.mem_image.1 hx
    exact hsS ν
  · obtain ⟨ν, hνc, hν⟩ := mem_iUnion₂.1 (hcov (subset_closure hμ))
    refine ⟨s ν, Finset.mem_image_of_mem _ hνc, ?_⟩
    have := dBL_triangle (s ν : Measure D) (ν : Measure D) (μ : Measure D)
    have h2 : dBL (ν : Measure D) μ < ε / 2 := hν
    linarith [hs ν]

/-- **Problem 1.12.1** (p. 74) on a separable complete metric space: for a set `S` of Borel
probability measures, (i) total boundedness for `d_BL`, (ii) uniform tightness and
(iii) relative compactness for the weak topology are equivalent. -/
theorem tfae_totallyBoundedDBL_isTightMeasureSet_isCompact_closure [CompleteSpace D]
    (S : Set (ProbabilityMeasure D)) :
    [TotallyBoundedDBL S,
      IsTightMeasureSet {((μ : ProbabilityMeasure D) : Measure D) | μ ∈ S},
      IsCompact (closure S)].TFAE := by
  tfae_have 1 → 2 := isTightMeasureSet_of_totallyBoundedDBL fun μ _ => isTightMeasureSet_singleton
  tfae_have 2 ↔ 3 := isTightMeasureSet_iff_isCompact_closure
  tfae_have 3 → 1 := totallyBoundedDBL_of_isCompact_closure
  tfae_finish

end Separable

/-- Non-vacuity of `isTightMeasureSet_of_totallyBoundedDBL`: a singleton `{μ}` of a tight
measure is totally bounded for `d_BL`. -/
example [OpensMeasurableSpace D] [CompleteSpace D] [BorelSpace D] (μ : ProbabilityMeasure D)
    (hμ : IsTightMeasureSet {(μ : Measure D)}) :
    IsTightMeasureSet {((ν : ProbabilityMeasure D) : Measure D) | ν ∈ ({μ} : Set _)} := by
  refine isTightMeasureSet_of_totallyBoundedDBL (fun ν hν => by rwa [mem_singleton_iff.1 hν])
    fun ε hε => ⟨{μ}, by simp, fun ν hν => ⟨μ, Finset.mem_singleton_self μ, ?_⟩⟩
  rw [mem_singleton_iff.1 hν, (dBL_eq_zero_iff (μ : Measure D) (μ : Measure D)).2 rfl]
  exact hε

end EmpiricalProcess
