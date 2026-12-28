/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Empirical
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.HasLaw
import Mathlib.Probability.StrongLaw

/-!
# Almost sure weak convergence of empirical measures

V. S. Varadarajan, *On the convergence of sample probability distributions*, Sankhyā 19 (1958),
23–26: the empirical measures of an i.i.d. sample in a metric space converge weakly to the common
law with probability one if and only if the observations are strongly measurable (Theorem 3, p. 25).
Otherwise they converge with probability zero. Strong measurability means that the common law has a
separable support (Theorem 2, p. 24), which is Mathlib's
`aestronglyMeasurable_iff_aemeasurable_separable`.

## Main declarations

* `ae_tendsto_empiricalMeasure_of_isSeparable` — the "if" part of Theorem 3 (p. 25), when the
  common law `P` is carried by a separable set.
* `ae_tendsto_empiricalMeasure` — the case of a separable space.
* `ae_forall_tendsto_average` — the same conclusion in terms of averages: almost surely,
  `n⁻¹ ∑_{i < n} g(Xᵢ) → ∫ g dP` for all bounded continuous `g` simultaneously.
* `measure_closure_range_eq_one_of_tendsto` — for a single sequence `x`, weak convergence of its
  empirical measures to `P` forces `P` to be carried by the closure of the range of `x`.
* `ae_tendsto_empiricalMeasure_iff_aestronglyMeasurable` — Theorem 3, the equivalence.
* `ae_tendsto_empiricalMeasure_or_forall_not_tendsto` — Theorem 3, the zero-one statement.

## Proof

The paper applies the strong law to a countable family of bounded continuous functions that
determines weak convergence. Here the strong law is applied to the finite unions `U` of balls with
rational radii centered at a countable set `D` whose closure carries `P`. Up to a `P`-null set, an
open set `G` is the union of the balls of this family that it contains, so `P(G)` is the supremum
of `P(U)` over the `U ⊆ G`, and `P(U) = lim Pₙ(U) ≤ liminf Pₙ(G)`. The portmanteau theorem
concludes. No restriction to a subspace (Lemma 2 of the paper) is needed.

## Deviations

* Pairwise independence suffices, by Etemadi's form of the strong law. The paper assumes
  independence. The converse uses no independence.
* The space is pseudo-metrizable, and the observations need only be a.e. measurable (part of
  `HasLaw`).
* The carrier `S` of `P` is separable but need not be measurable. The paper takes a Borel set.
* Strong measurability, which the paper defines up to a null set (p. 23), is Mathlib's
  `AEStronglyMeasurable`.
* The convergence event is not assumed or shown to be measurable. "Almost surely" means outside a
  null set.
* The empirical measure of an empty sample is zero, so the sequence starts at sample size one.
* In the zero-one statement, convergence fails at every sample point, not only almost surely.
  The paper's proof gives this as well (p. 26).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Function
open scoped ENNReal Topology BoundedContinuousFunction

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace E]

/-- The strong law for the empirical measure of one measurable set. -/
private theorem ae_tendsto_empiricalMeasure_apply {X : ℕ → Ω → E} {P : Measure E}
    [IsProbabilityMeasure P] (hlaw : ∀ i, HasLaw (X i) P μ)
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ) {A : Set E} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => empiricalMeasure (fun i : Fin (n + 1) => X i ω) A) atTop
      (𝓝 (P A)) := by
  have hXm : ∀ i, AEMeasurable (X i) μ := fun i => (hlaw i).aemeasurable
  have : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [← preimage_univ (f := X 0), ← Measure.map_apply_of_aemeasurable (hXm 0) .univ,
      (hlaw 0).map_eq, measure_univ]
  have hg : Measurable (A.indicator (1 : E → ℝ)) := measurable_one.indicator hA
  have hid : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i =>
    ⟨hXm i, hXm 0, by rw [(hlaw i).map_eq, (hlaw 0).map_eq]⟩
  have hgi : Integrable (A.indicator (1 : E → ℝ)) (μ.map (X 0)) := by
    rw [(hlaw 0).map_eq]; exact (integrable_const (1 : ℝ)).indicator hA
  have h := strong_law_ae_real (fun i ω => A.indicator (1 : E → ℝ) (X i ω))
    (hgi.comp_aemeasurable (hXm 0)) (fun i j hij => (hind hij).comp hg hg)
    fun i => (hid i).comp hg
  have hlim : μ[fun ω => A.indicator (1 : E → ℝ) (X 0 ω)] = P.real A := by
    rw [← integral_map (hXm 0) hg.aestronglyMeasurable, (hlaw 0).map_eq, integral_indicator_one hA]
  filter_upwards [h] with ω hω
  rw [hlim] at hω
  have hω' := hω.comp (tendsto_add_atTop_nat 1)
  have hpr : ∀ n : ℕ, IsProbabilityMeasure (empiricalMeasure fun i : Fin (n + 1) => X i ω) :=
    fun n => isProbabilityMeasure_empiricalMeasure _ n.succ_pos
  rw [← ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _) (measure_ne_top _ _)]
  refine hω'.congr fun n => ?_
  change _ = (empiricalMeasure fun i : Fin (n + 1) => X i ω).real A
  rw [← integral_indicator_one hA, integral_empiricalMeasure _ hg,
    Fin.sum_univ_eq_sum_range (fun i => A.indicator (1 : E → ℝ) (X i ω)) (n + 1)]
  simp only [Function.comp_apply]
  rw [div_eq_inv_mul]

variable [TopologicalSpace E] [PseudoMetrizableSpace E] [BorelSpace E]

/-- **Varadarajan (1958), Theorem 3 (p. 25), the "if" part.** Let `X₀, X₁, …` be pairwise
independent with common law `P` on a pseudo-metrizable space, and let `P` be carried by a separable
set. Then almost surely the empirical measures converge weakly to `P`. -/
theorem ae_tendsto_empiricalMeasure_of_isSeparable {X : ℕ → Ω → E} {P : ProbabilityMeasure E}
    (hlaw : ∀ i, HasLaw (X i) P μ) (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {S : Set E} (hS : IsSeparable S) (hPS : ∀ᵐ x ∂(P : Measure E), x ∈ S) :
    ∀ᵐ ω ∂μ, Tendsto (β := ProbabilityMeasure E)
      (fun n : ℕ => ⟨empiricalMeasure (fun i : Fin (n + 1) => X i ω),
        isProbabilityMeasure_empiricalMeasure _ n.succ_pos⟩) atTop (𝓝 P) := by
  let _ : PseudoMetricSpace E := pseudoMetrizableSpacePseudoMetric E
  obtain ⟨D, hDc, hSD⟩ := hS
  have : Countable D := hDc.to_subtype
  let b : D × ℚ → Set E := fun p => Metric.ball (p.1 : E) (p.2 : ℝ)
  let U : Finset (D × ℚ) → Set E := fun s => ⋃ p ∈ s, b p
  have hUo : ∀ s, IsOpen (U s) := fun s => isOpen_biUnion fun p _ => Metric.isOpen_ball
  have hall : ∀ᵐ ω ∂μ, ∀ s, Tendsto (fun n : ℕ =>
      empiricalMeasure (fun i : Fin (n + 1) => X i ω) (U s)) atTop (𝓝 ((P : Measure E) (U s))) :=
    ae_all_iff.2 fun s => ae_tendsto_empiricalMeasure_apply hlaw hind (hUo s).measurableSet
  filter_upwards [hall] with ω hω
  refine tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
  -- the balls of the family contained in `G` cover `G` up to a null set
  let I : Set (D × ℚ) := {p | b p ⊆ G}
  have hcover : (P : Measure E) G ≤ (P : Measure E) (⋃ p ∈ I, b p) := by
    refine measure_mono_ae ?_
    filter_upwards [hPS] with x hxS hxG
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG x hxG
    obtain ⟨d, hdD, hd⟩ := Metric.mem_closure_iff.1 (hSD hxS) (ε / 2) (half_pos hε)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hd
    refine mem_biUnion (x := ((⟨d, hdD⟩ : D), q)) (fun y hy => hball ?_) hq1
    have hy' : dist y d < q := hy
    rw [Metric.mem_ball]
    linarith [dist_triangle y d x, dist_comm x d]
  have hsup : (P : Measure E) (⋃ p ∈ I, b p)
      ≤ ⨆ (s : Finset (D × ℚ)) (_ : (s : Set (D × ℚ)) ⊆ I), (P : Measure E) (U s) := by
    have hdir : DirectedOn ((· ⊆ ·) on U) {s : Finset (D × ℚ) | (s : Set (D × ℚ)) ⊆ I} := by
      classical
      intro s hs t ht
      refine ⟨s ∪ t, by simpa using ⟨hs, ht⟩, ?_, ?_⟩
      · exact biUnion_subset_biUnion_left fun p hp => Finset.mem_union_left _ hp
      · exact biUnion_subset_biUnion_left fun p hp => Finset.mem_union_right _ hp
    refine le_trans (measure_mono ?_) (measure_biUnion_eq_iSup (Set.to_countable _) hdir).le
    refine iUnion₂_subset fun p hp => ?_
    refine subset_trans ?_ (subset_biUnion_of_mem (u := U) (x := {p}) (by simpa using hp))
    simp [U]
  refine (hcover.trans hsup).trans (iSup₂_le fun s hs => ?_)
  rw [← (hω s).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => measure_mono (iUnion₂_subset hs))

/-- **Varadarajan (1958), Theorem 3 (p. 25) on a separable space**, where every observation is
strongly measurable (Theorem 1, p. 24). For pairwise independent observations with
common law `P` on a separable pseudo-metrizable space, almost surely the empirical measures
converge weakly to `P`. -/
theorem ae_tendsto_empiricalMeasure [SeparableSpace E] {X : ℕ → Ω → E} {P : ProbabilityMeasure E}
    (hlaw : ∀ i, HasLaw (X i) P μ) (hind : Pairwise fun i j => IndepFun (X i) (X j) μ) :
    ∀ᵐ ω ∂μ, Tendsto (β := ProbabilityMeasure E)
      (fun n : ℕ => ⟨empiricalMeasure (fun i : Fin (n + 1) => X i ω),
        isProbabilityMeasure_empiricalMeasure _ n.succ_pos⟩) atTop (𝓝 P) :=
  ae_tendsto_empiricalMeasure_of_isSeparable hlaw hind (.of_separableSpace univ)
    (ae_of_all _ mem_univ)

/-- Varadarajan's theorem for averages (1958, proof of Theorem 3, p. 26). Let `X₀, X₁, …` be
pairwise independent with common law `P` carried by a separable set. Then, outside one null set,
`n⁻¹ ∑_{i < n} g(Xᵢ) → ∫ g dP` for every bounded continuous `g`. -/
theorem ae_forall_tendsto_average {X : ℕ → Ω → E} {P : ProbabilityMeasure E}
    (hlaw : ∀ i, HasLaw (X i) P μ) (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {S : Set E} (hS : IsSeparable S) (hPS : ∀ᵐ x ∂(P : Measure E), x ∈ S) :
    ∀ᵐ ω ∂μ, ∀ g : E →ᵇ ℝ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω))
      atTop (𝓝 (∫ x, g x ∂(P : Measure E))) := by
  filter_upwards [ae_tendsto_empiricalMeasure_of_isSeparable hlaw hind hS hPS] with ω hω g
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hω g).congr fun n => ?_
  change ∫ x, g x ∂(empiricalMeasure fun i : Fin (n + 1) => X i ω) = _
  rw [integral_empiricalMeasure _ g.continuous.measurable,
    Fin.sum_univ_eq_sum_range (fun i => g (X i ω)) (n + 1)]

/-- If the empirical measures of a sequence `x` converge weakly to `P`, then `P` is carried by the
closure of the range of `x` (Varadarajan 1958, proof of Theorem 3, p. 25). -/
theorem measure_closure_range_eq_one_of_tendsto {x : ℕ → E} {P : ProbabilityMeasure E}
    (h : Tendsto (β := ProbabilityMeasure E)
      (fun n : ℕ => ⟨empiricalMeasure (fun i : Fin (n + 1) => x i),
        isProbabilityMeasure_empiricalMeasure _ n.succ_pos⟩) atTop (𝓝 P)) :
    (P : Measure E) (closure (range x)) = 1 := by
  let _ : PseudoMetricSpace E := pseudoMetrizableSpacePseudoMetric E
  have hc : IsClosed (closure (range x)) := isClosed_closure
  refine le_antisymm prob_le_one ?_
  have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hc
  refine le_trans (le_of_eq ?_) hle
  have hone : ∀ n : ℕ, empiricalMeasure (fun i : Fin (n + 1) => x i) (closure (range x)) = 1 := by
    intro n
    have := isProbabilityMeasure_empiricalMeasure (fun i : Fin (n + 1) => x i) n.succ_pos
    rw [← lintegral_indicator_one hc.measurableSet,
      lintegral_empiricalMeasure _ (measurable_one.indicator hc.measurableSet)]
    have hmem : ∀ i : Fin (n + 1), x i ∈ closure (range x) := fun i =>
      subset_closure (mem_range_self _)
    simp only [indicator_of_mem (hmem _), Pi.one_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)
  symm
  simpa only [ProbabilityMeasure.coe_mk, hone] using
    limsup_const (1 : ℝ≥0∞) (f := (atTop : Filter ℕ))

/-- **Varadarajan (1958), Theorem 3 (p. 25).** For pairwise independent observations with common
law `P` on a pseudo-metrizable space, the empirical measures converge weakly to `P` almost surely
if and only if the observations are almost everywhere strongly measurable. -/
theorem ae_tendsto_empiricalMeasure_iff_aestronglyMeasurable {X : ℕ → Ω → E}
    {P : ProbabilityMeasure E} (hlaw : ∀ i, HasLaw (X i) P μ)
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ) :
    (∀ᵐ ω ∂μ, Tendsto (β := ProbabilityMeasure E)
      (fun n : ℕ => ⟨empiricalMeasure (fun i : Fin (n + 1) => X i ω),
        isProbabilityMeasure_empiricalMeasure _ n.succ_pos⟩) atTop (𝓝 P)) ↔
      ∀ i, AEStronglyMeasurable (X i) μ := by
  have hXm : ∀ i, AEMeasurable (X i) μ := fun i => (hlaw i).aemeasurable
  constructor
  · intro h i
    have : NeZero μ := ⟨fun h0 => IsProbabilityMeasure.ne_zero (P : Measure E) (by
      rw [← (hlaw 0).map_eq, h0, Measure.map_zero])⟩
    obtain ⟨ω, hω⟩ := h.exists
    have hcl := measure_closure_range_eq_one_of_tendsto (x := fun j => X j ω) hω
    refine aestronglyMeasurable_iff_aemeasurable_separable.2 ⟨hXm i, _,
      (countable_range fun j => X j ω).isSeparable.closure, ?_⟩
    refine ae_of_ae_map (hXm i) (p := (· ∈ closure (range fun j => X j ω))) ?_
    rw [(hlaw i).map_eq]
    exact (prob_compl_eq_zero_iff isClosed_closure.measurableSet).2 hcl
  · intro h
    obtain ⟨S, hS, hXS⟩ := (h 0).isSeparable_ae_range
    refine ae_tendsto_empiricalMeasure_of_isSeparable hlaw hind hS.closure ?_
    rw [← (hlaw 0).map_eq]
    refine (ae_map_iff (hXm 0) isClosed_closure.measurableSet).2 ?_
    filter_upwards [hXS] with ω hω using subset_closure hω

/-- **Varadarajan (1958), Theorem 3 (p. 25), the zero-one statement.** For pairwise independent
observations with common law `P`, the empirical measures converge weakly to `P` either at almost
every sample point or at no sample point (p. 26). -/
theorem ae_tendsto_empiricalMeasure_or_forall_not_tendsto {X : ℕ → Ω → E}
    {P : ProbabilityMeasure E} (hlaw : ∀ i, HasLaw (X i) P μ)
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ) :
    (∀ᵐ ω ∂μ, Tendsto (β := ProbabilityMeasure E)
      (fun n : ℕ => ⟨empiricalMeasure (fun i : Fin (n + 1) => X i ω),
        isProbabilityMeasure_empiricalMeasure _ n.succ_pos⟩) atTop (𝓝 P)) ∨
      ∀ ω, ¬ Tendsto (β := ProbabilityMeasure E)
        (fun n : ℕ => ⟨empiricalMeasure (fun i : Fin (n + 1) => X i ω),
          isProbabilityMeasure_empiricalMeasure _ n.succ_pos⟩) atTop (𝓝 P) := by
  by_cases h : ∃ ω, Tendsto (β := ProbabilityMeasure E)
      (fun n : ℕ => ⟨empiricalMeasure (fun i : Fin (n + 1) => X i ω),
        isProbabilityMeasure_empiricalMeasure _ n.succ_pos⟩) atTop (𝓝 P)
  · obtain ⟨ω, hω⟩ := h
    exact .inl (ae_tendsto_empiricalMeasure_of_isSeparable hlaw hind
      (countable_range fun j => X j ω).isSeparable.closure
      ((prob_compl_eq_zero_iff isClosed_closure.measurableSet).2
        (measure_closure_range_eq_one_of_tendsto (x := fun j => X j ω) hω)))
  · exact .inr (not_exists.1 h)

end EmpiricalProcess
