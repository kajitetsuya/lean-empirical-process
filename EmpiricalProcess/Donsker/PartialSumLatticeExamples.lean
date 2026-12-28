/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.PartialSumExamples

/-!
# More on partial-sum processes on lattices

van der Vaart and Wellner (2023), §2.12.2 (pp. 319–322): Example 2.12.9 and the sufficient
conditions for (2.12.7) on p. 321 with Problems 2.12.1–2.12.2, completing the examples of
Theorem 2.12.6 (`exists_weakConv_partialSumLInf` in `EmpiricalProcess.Donsker.PartialSum`; the
other examples are in `EmpiricalProcess.Donsker.PartialSumExamples`).

## Main results

* `HasFiniteSetBrackets`: covering a class of sets by finitely many brackets `[l, u]` with
  endpoints in a given class `G` and `μ(u \ l) < ε`.
* **Problem 2.12.2**: `HasFiniteSetBrackets.image2_inter`, `HasFiniteSetBrackets.image2_symmDiff`
  (brackets of `{C ∩ D}` and `{C △ D}`, for two possibly different classes).
* **Problem 2.12.1**: `tendstoUniformlyOn_of_hasFiniteSetBrackets` (monotone set functions
  converging on `G` converge uniformly on a class with finite brackets in `G`),
  `tendstoUniformlyOn_symmDiff_inter_of_hasFiniteSetBrackets` (uniform convergence on
  `{C △ D}` and `{C ∩ D}` with `G` the continuity sets), and
  `tendstoUniformlyOn_measureReal_of_tendsto` (for weakly convergent probability measures).
* **The p. 321 sufficient conditions for (2.12.7)**:
  `tendsto_iSup_sum_sq_sub_of_tendstoUniformlyOn` (uniform convergence of
  `Qₙ = ∑ᵢ E Y_{ni}² Q_{ni}` on symmetric differences) and
  `tendsto_iSup_sum_sq_sub_of_hasFiniteSetBrackets` (convergence on continuity sets plus
  bracketing).
* **Example 2.12.9**, general form: `exists_weakConv_partialSumLInf_of_partition`, the smoothed
  partial-sum process over finite partitions with mesh tending to zero, for a regular Borel
  probability measure on a weakly locally compact pseudometric space. Its key step is
  `tendsto_sum_measureReal_inter_mul_div` (`E[E(1_C|𝒜ₙ) E(1_D|𝒜ₙ)] → μ(C ∩ D)` for non-nested
  partitions), from `tendsto_sum_setIntegral_abs_sub_setAverage` (`E|f − E(f|𝒜ₙ)| → 0` for
  `f ∈ L₁`, by approximation with continuous functions).
* **Example 2.12.9**, the book's case: `exists_weakConv_partialSumLInf_cube` (VC-class on
  `[0, 1]^d`, cubes of side `1/n`, `Y_{ni} = n^{-d/2} Yᵢ`, index set carrying the semimetric
  `λ(C △ D)`), with every hypothesis of Theorem 2.12.6 discharged, including total boundedness
  (`totallyBounded_of_dist_le_measureReal_symmDiff`); non-vacuity:
  `exists_weakConv_partialSumLInf_cube_lowerOrthant`.
* `SymmDiffIndex μ c`: a copy of the index set with the pseudometric `μ(c s △ c t)`.

## Deviations from the book

* Problem 2.12.1 is stated for monotone set functions converging on the continuity sets of the
  limit; the book's finite Borel measures `Qₙ` converging weakly reduce to it by the portmanteau
  theorem, which is applied here for probability measures only
  (`tendstoUniformlyOn_measureReal_of_tendsto`). Problem 2.12.2 allows two classes.
* Example 2.12.9: the book only asks that each `Y_{ni}` have variance `n^{-d}`. The general form
  (`exists_weakConv_partialSumLInf_of_partition`) takes variances `σ² μ(A_{ni})` together with
  the Lindeberg condition, which Theorem 2.12.6 needs and the book leaves implicit. The cube
  theorem specialises to `Y_{ni} = n^{-d/2} Yᵢ` with i.i.d. `Yᵢ` of any finite variance `σ²`
  (the scaling of Example 2.12.8), for which the Lindeberg condition holds. The book does not fix
  the boundary convention of the cubes; here they are half-open and cover `[0, 1]^d` up to a
  null set. The index set is any semimetric space with `ρ(s, t) = λ(c s △ c t)` (the book's
  `T = 𝒞` is `SymmDiffIndex λ Subtype.val`), and `d ≥ 1`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal symmDiff BoundedContinuousFunction

/-! ### Brackets of sets (Problems 2.12.1–2.12.2) -/

section Brackets

variable {α : Type*} [MeasurableSpace α]

/-- `𝒞` has **finite brackets in `G` for `μ`**: for every `ε > 0` there are finitely many pairs
`[l, u]` with `l, u ∈ G` and `μ(u \ l) < ε` such that every `C ∈ 𝒞` satisfies `l ⊆ C ⊆ u` for one
of them (the bracketing property of Problem 2.12.1, p. 322, with `G` the `μ`-continuity
sets). -/
def HasFiniteSetBrackets (μ : Measure α) (G 𝒞 : Set (Set α)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ B : Set (Set α × Set α), B.Finite ∧
    (∀ b ∈ B, b.1 ∈ G ∧ b.2 ∈ G ∧ μ (b.2 \ b.1) < ε) ∧ ∀ C ∈ 𝒞, ∃ b ∈ B, b.1 ⊆ C ∧ C ⊆ b.2

private theorem measure_union_lt_of_lt_half {μ : Measure α} {A B : Set α} {ε : ℝ≥0∞}
    (hA : μ A < ε / 2) (hB : μ B < ε / 2) : μ (A ∪ B) < ε :=
  (measure_union_le A B).trans_lt ((ENNReal.add_lt_add hA hB).trans_le
    (ENNReal.add_halves ε).le)

/-- Brackets of a binary set operation from brackets of the two arguments, when the operation
is monotone in the endpoint sense required by `hop`. -/
theorem HasFiniteSetBrackets.image2 {μ : Measure α} {G 𝒞 𝒟 : Set (Set α)}
    (h𝒞 : HasFiniteSetBrackets μ G 𝒞) (h𝒟 : HasFiniteSetBrackets μ G 𝒟)
    (op : Set α → Set α → Set α) (lo hi : Set α × Set α → Set α × Set α → Set α)
    (hlo : ∀ b ∈ G ×ˢ G, ∀ b' ∈ G ×ˢ G, lo b b' ∈ G) (hhi : ∀ b ∈ G ×ˢ G, ∀ b' ∈ G ×ˢ G,
      hi b b' ∈ G)
    (hsub : ∀ b b', hi b b' \ lo b b' ⊆ (b.2 \ b.1) ∪ (b'.2 \ b'.1))
    (hop : ∀ b b' C D, b.1 ⊆ C → C ⊆ b.2 → b'.1 ⊆ D → D ⊆ b'.2 →
      lo b b' ⊆ op C D ∧ op C D ⊆ hi b b') :
    HasFiniteSetBrackets μ G (Set.image2 op 𝒞 𝒟) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨B, hBf, hB, hBc⟩ := h𝒞 _ hε2
  obtain ⟨B', hB'f, hB', hB'c⟩ := h𝒟 _ hε2
  refine ⟨Set.image2 (fun b b' => (lo b b', hi b b')) B B', hBf.image2 _ hB'f, ?_, ?_⟩
  · rintro _ ⟨b, hb, b', hb', rfl⟩
    obtain ⟨h1, h2, h3⟩ := hB b hb
    obtain ⟨h1', h2', h3'⟩ := hB' b' hb'
    exact ⟨hlo b ⟨h1, h2⟩ b' ⟨h1', h2'⟩, hhi b ⟨h1, h2⟩ b' ⟨h1', h2'⟩,
      (measure_mono (hsub b b')).trans_lt (measure_union_lt_of_lt_half h3 h3')⟩
  · rintro _ ⟨C, hC, D, hD, rfl⟩
    obtain ⟨b, hb, hb1, hb2⟩ := hBc C hC
    obtain ⟨b', hb', hb1', hb2'⟩ := hB'c D hD
    exact ⟨_, ⟨b, hb, b', hb', rfl⟩, hop b b' C D hb1 hb2 hb1' hb2'⟩

/-- **Problem 2.12.2** (p. 322), intersections: if `𝒞` and `𝒟` have finite brackets in a
class `G` closed under intersections, so does `{C ∩ D : C ∈ 𝒞, D ∈ 𝒟}` (bracket
`[l ∩ l', u ∩ u']`). The book's case is `𝒟 = 𝒞`. -/
theorem HasFiniteSetBrackets.image2_inter {μ : Measure α} {G 𝒞 𝒟 : Set (Set α)}
    (hG : ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) (h𝒞 : HasFiniteSetBrackets μ G 𝒞)
    (h𝒟 : HasFiniteSetBrackets μ G 𝒟) :
    HasFiniteSetBrackets μ G (Set.image2 (· ∩ ·) 𝒞 𝒟) :=
  h𝒞.image2 h𝒟 _ (fun b b' => b.1 ∩ b'.1) (fun b b' => b.2 ∩ b'.2)
    (fun b hb b' hb' => hG _ hb.1 _ hb'.1) (fun b hb b' hb' => hG _ hb.2 _ hb'.2)
    (fun b b' x hx => by
      simp only [Set.mem_sdiff, mem_inter_iff, not_and, mem_union] at hx ⊢
      tauto)
    (fun b b' C D h1 h2 h1' h2' => ⟨inter_subset_inter h1 h1', inter_subset_inter h2 h2'⟩)

/-- **Problem 2.12.2** (p. 322), symmetric differences: if `𝒞` and `𝒟` have finite brackets in
a class `G` closed under unions and differences, so does `{C △ D : C ∈ 𝒞, D ∈ 𝒟}` (bracket
`[(l \ u') ∪ (l' \ u), (u \ l') ∪ (u' \ l)]`). The book's case is `𝒟 = 𝒞`. -/
theorem HasFiniteSetBrackets.image2_symmDiff {μ : Measure α} {G 𝒞 𝒟 : Set (Set α)}
    (hGu : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) (hGd : ∀ A ∈ G, ∀ B ∈ G, A \ B ∈ G)
    (h𝒞 : HasFiniteSetBrackets μ G 𝒞) (h𝒟 : HasFiniteSetBrackets μ G 𝒟) :
    HasFiniteSetBrackets μ G (Set.image2 (· ∆ ·) 𝒞 𝒟) :=
  h𝒞.image2 h𝒟 _ (fun b b' => (b.1 \ b'.2) ∪ (b'.1 \ b.2))
    (fun b b' => (b.2 \ b'.1) ∪ (b'.2 \ b.1))
    (fun b hb b' hb' => hGu _ (hGd _ hb.1 _ hb'.2) _ (hGd _ hb'.1 _ hb.2))
    (fun b hb b' hb' => hGu _ (hGd _ hb.2 _ hb'.1) _ (hGd _ hb'.2 _ hb.1))
    (fun b b' x hx => by
      simp only [Set.mem_sdiff, mem_union, not_or, not_and, not_not] at hx ⊢
      tauto)
    (fun b b' C D h1 h2 h1' h2' => by
      constructor
      · intro x hx
        simp only [mem_union, Set.mem_sdiff, Set.mem_symmDiff] at hx ⊢
        rcases hx with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨h1 ha, fun h => hb (h2' h)⟩
        · exact Or.inr ⟨h1' ha, fun h => hb (h2 h)⟩
      · intro x hx
        simp only [mem_union, Set.mem_sdiff, Set.mem_symmDiff] at hx ⊢
        rcases hx with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨h2 ha, fun h => hb (h1' h)⟩
        · exact Or.inr ⟨h2' ha, fun h => hb (h1 h)⟩)

/-- **The core of Problem 2.12.1** (p. 322): uniform convergence over a bracketed class. Let
`Fᵢ` be monotone set functions (for instance finite measures, or `∑ⱼ w_{ij} Q_{ij}` with
`w_{ij} ≥ 0`) with `Fᵢ(A) → μ(A)` for every `A ∈ G`, along any filter. If `𝒞` has finite
brackets in `G` for the finite measure `μ`, then `Fᵢ → μ` uniformly on `𝒞`: for `l ⊆ C ⊆ u`,
`Fᵢ(l) ≤ Fᵢ(C) ≤ Fᵢ(u)` and `μ(u) − μ(l) ≤ μ(u \ l)`.

**Relation to the book.** The book takes Borel measures `Qₙ` converging weakly to a probability
measure `Q` and `G` the `Q`-continuity sets; convergence on `G` is then the portmanteau theorem
(`tendstoUniformlyOn_measureReal_of_tendsto` for probability measures). Here the set functions
need only be monotone and the convergence on `G` is the hypothesis. -/
theorem tendstoUniformlyOn_of_hasFiniteSetBrackets {ι : Type*} {l : Filter ι}
    {F : ι → Set α → ℝ} (hF : ∀ i, Monotone (F i)) {μ : Measure α} [IsFiniteMeasure μ]
    {G 𝒞 : Set (Set α)} (hG : ∀ A ∈ G, Tendsto (fun i => F i A) l (𝓝 (μ.real A)))
    (h𝒞 : HasFiniteSetBrackets μ G 𝒞) :
    TendstoUniformlyOn F (fun C => μ.real C) l 𝒞 := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := half_pos hε
  obtain ⟨B, hBf, hB, hBc⟩ := h𝒞 (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 hε2)
  have hev : ∀ A ∈ G, ∀ᶠ i in l, |F i A - μ.real A| < ε / 2 := fun A hA =>
    (Metric.tendsto_nhds.1 (hG A hA) _ hε2).mono fun i hi => by rwa [Real.dist_eq] at hi
  have hall : ∀ᶠ i in l, ∀ b ∈ B, |F i b.1 - μ.real b.1| < ε / 2 ∧
      |F i b.2 - μ.real b.2| < ε / 2 :=
    (hBf.eventually_all).2 fun b hb => (hev _ (hB b hb).1).and (hev _ (hB b hb).2.1)
  filter_upwards [hall] with i hi C hC
  obtain ⟨b, hb, hb1, hb2⟩ := hBc C hC
  obtain ⟨h1, h2⟩ := hi b hb
  have hsz : μ.real (b.2 \ b.1) < ε / 2 :=
    ENNReal.toReal_lt_of_lt_ofReal (hB b hb).2.2
  have hu : μ.real b.2 ≤ μ.real b.1 + μ.real (b.2 \ b.1) :=
    (measureReal_mono (by intro x hx; by_cases h : x ∈ b.1 <;> simp [h, hx])).trans
      (measureReal_union_le _ _)
  have hCl : μ.real b.1 ≤ μ.real C := measureReal_mono hb1
  have hCu : μ.real C ≤ μ.real b.2 := measureReal_mono hb2
  have hFl : F i b.1 ≤ F i C := hF i hb1
  have hFu : F i C ≤ F i b.2 := hF i hb2
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at h1 h2
  constructor <;> linarith

/-- `G`-membership closure for the `μ`-continuity sets: the boundary of `A ∩ B` lies in the union
of the boundaries. -/
theorem measure_frontier_inter_eq_zero [TopologicalSpace α] {μ : Measure α} {A B : Set α}
    (hA : μ (frontier A) = 0) (hB : μ (frontier B) = 0) : μ (frontier (A ∩ B)) = 0 :=
  measure_mono_null ((frontier_inter_subset A B).trans (union_subset_union
    inter_subset_left inter_subset_right)) (measure_union_null hA hB)

theorem measure_frontier_union_eq_zero [TopologicalSpace α] {μ : Measure α} {A B : Set α}
    (hA : μ (frontier A) = 0) (hB : μ (frontier B) = 0) : μ (frontier (A ∪ B)) = 0 :=
  measure_mono_null ((frontier_union_subset A B).trans (union_subset_union
    inter_subset_left inter_subset_right)) (measure_union_null hA hB)

theorem measure_frontier_diff_eq_zero [TopologicalSpace α] {μ : Measure α} {A B : Set α}
    (hA : μ (frontier A) = 0) (hB : μ (frontier B) = 0) : μ (frontier (A \ B)) = 0 := by
  rw [sdiff_eq]
  exact measure_frontier_inter_eq_zero hA (by rwa [frontier_compl])

/-- **Problem 2.12.1** (p. 322) for monotone set functions converging on continuity sets. If
`Fₙ(A) → Q(A)` for every `Q`-continuity set `A` (`Q(∂A) = 0`), `Fₙ` monotone and `Q` finite,
and `𝒞` can be covered for every `ε > 0` by finitely many brackets `[l, u]` of `Q`-continuity
sets with `Q(u \ l) < ε`, then `Fₙ → Q` uniformly on `{C △ D : C, D ∈ 𝒞}` and on
`{C ∩ D : C, D ∈ 𝒞}` (Problem 2.12.2 gives the brackets of these classes). -/
theorem tendstoUniformlyOn_symmDiff_inter_of_hasFiniteSetBrackets [TopologicalSpace α]
    {ι : Type*} {l : Filter ι} {F : ι → Set α → ℝ} (hF : ∀ i, Monotone (F i))
    {Q : Measure α} [IsFiniteMeasure Q]
    (hG : ∀ A, Q (frontier A) = 0 → Tendsto (fun i => F i A) l (𝓝 (Q.real A)))
    {𝒞 : Set (Set α)} (h𝒞 : HasFiniteSetBrackets Q {A | Q (frontier A) = 0} 𝒞) :
    TendstoUniformlyOn F (fun C => Q.real C) l (Set.image2 (· ∆ ·) 𝒞 𝒞) ∧
      TendstoUniformlyOn F (fun C => Q.real C) l (Set.image2 (· ∩ ·) 𝒞 𝒞) :=
  ⟨tendstoUniformlyOn_of_hasFiniteSetBrackets hF hG
      (h𝒞.image2_symmDiff (fun _ hA _ hB => measure_frontier_union_eq_zero hA hB)
        (fun _ hA _ hB => measure_frontier_diff_eq_zero hA hB) h𝒞),
    tendstoUniformlyOn_of_hasFiniteSetBrackets hF hG
      (h𝒞.image2_inter (fun _ hA _ hB => measure_frontier_inter_eq_zero hA hB) h𝒞)⟩

/-- **Problem 2.12.1** (p. 322) for weakly convergent probability measures: if `Qᵢ → Q` weakly
(along any filter) and `𝒞` has finite brackets of `Q`-continuity sets, then `Qᵢ → Q`
uniformly on `{C △ D}` and `{C ∩ D}` (`C, D ∈ 𝒞`), by the portmanteau theorem. The book allows
the `Qₙ` to be finite Borel measures; see
`tendstoUniformlyOn_symmDiff_inter_of_hasFiniteSetBrackets` for the version with any monotone set
functions converging on continuity sets. -/
theorem tendstoUniformlyOn_measureReal_of_tendsto [TopologicalSpace α] [OpensMeasurableSpace α]
    [HasOuterApproxClosed α] {ι : Type*} {l : Filter ι} {Qs : ι → ProbabilityMeasure α}
    {Q : ProbabilityMeasure α} (hlim : Tendsto Qs l (𝓝 Q)) {𝒞 : Set (Set α)}
    (h𝒞 : HasFiniteSetBrackets (Q : Measure α) {A | (Q : Measure α) (frontier A) = 0} 𝒞) :
    TendstoUniformlyOn (fun i C => (Qs i : Measure α).real C) (fun C => (Q : Measure α).real C)
        l (Set.image2 (· ∆ ·) 𝒞 𝒞) ∧
      TendstoUniformlyOn (fun i C => (Qs i : Measure α).real C)
        (fun C => (Q : Measure α).real C) l (Set.image2 (· ∩ ·) 𝒞 𝒞) :=
  tendstoUniformlyOn_symmDiff_inter_of_hasFiniteSetBrackets
    (F := fun i C => (Qs i : Measure α).real C)
    (fun _ _ _ h => measureReal_mono h (measure_ne_top _ _))
    (fun A hA => (ENNReal.tendsto_toReal (measure_ne_top _ A)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hA)) h𝒞

end Brackets

/-! ### Sufficient conditions for (2.12.7) through `Qₙ = ∑ᵢ E Y_{ni}² Q_{ni}` -/

section Sufficient

variable {α : Type*} [MeasurableSpace α] {T : Type*} [PseudoMetricSpace T] {m : ℕ → ℕ}

/-- `(Q(C) − Q(D))² ≤ Q(C △ D)` for a probability measure `Q`. -/
theorem sq_toReal_measure_sub_le_symmDiff (Q : Measure α) [IsProbabilityMeasure Q]
    (C D : Set α) : ((Q C).toReal - (Q D).toReal) ^ 2 ≤ (Q (C ∆ D)).toReal := by
  have h1 := abs_toReal_measure_sub_le_symmDiff Q C D
  have h2 := toReal_measure_mem_Icc Q C
  have h3 := toReal_measure_mem_Icc Q D
  have h4 : |(Q C).toReal - (Q D).toReal| ≤ 1 :=
    abs_le.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
  rw [← sq_abs]
  nlinarith [abs_nonneg ((Q C).toReal - (Q D).toReal)]

/-- **(2.12.7) from uniform convergence of `Qₙ`** (p. 321: "a simple sufficient condition for
(2.12.7) is that `Qₙ` converges uniformly to `Q` on `{C △ D : C, D ∈ 𝒞}`"). Let
`Qₙ(E) = ∑ᵢ w_{ni} Q_{ni}(E)` with `w_{ni} ≥ 0` (in Theorem 2.12.6, `w_{ni} = E Y_{ni}²`) and
let `Q₀` be a measure with `Q₀(c s △ c t) ≤ L ρ(s, t)` (in the book `ρ(s, t) = Q₀(c s △ c t)`,
`L = 1`). If `Qₙ → Q₀` uniformly on the sets `c s △ c t`, then
`sup_{ρ(s,t) < δₙ} ∑ᵢ w_{ni} (Q_{ni}(c s) − Q_{ni}(c t))² → 0` for every `δₙ → 0`. -/
theorem tendsto_iSup_sum_sq_sub_of_tendstoUniformlyOn (Q : ∀ n, Fin (m n) → Measure α)
    [∀ n i, IsProbabilityMeasure (Q n i)] (c : T → Set α) (w : ∀ n, Fin (m n) → ℝ)
    (hw : ∀ n i, 0 ≤ w n i) {Q₀ : Measure α} {L : ℝ}
    (hQ₀ : ∀ s t, Q₀.real (c s ∆ c t) ≤ L * dist s t)
    (hU : TendstoUniformlyOn (fun n E => ∑ i, w n i * (Q n i E).toReal) (fun E => Q₀.real E)
      atTop (range fun p : T × T => c p.1 ∆ c p.2))
    (δ : ℕ → ℝ≥0) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n), ENNReal.ofReal
      (∑ i, w n i * ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  have h1 := Metric.tendstoUniformlyOn_iff.1 hU (ε.toReal / 2) (half_pos he)
  have hLδ : Tendsto (fun n => |L| * (δ n : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (NNReal.tendsto_coe.2 hδ)
  have h2 : ∀ᶠ n in atTop, |L| * (δ n : ℝ) < ε.toReal / 2 :=
    (tendsto_order.1 hLδ).2 _ (half_pos he)
  filter_upwards [h1, h2] with n hn hδn
  refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ?_
  rw [← ENNReal.ofReal_toReal hεt]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd := hn _ ⟨(s, t), rfl⟩
  rw [Real.dist_eq, abs_lt] at hd
  have hsq : ∑ i, w n i * ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2 ≤
      ∑ i, w n i * (Q n i (c s ∆ c t)).toReal :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sq_toReal_measure_sub_le_symmDiff _ _ _) (hw n i)
  have hL : L * dist s t ≤ |L| * δ n :=
    mul_le_mul (le_abs_self L) hst.le dist_nonneg (abs_nonneg L)
  have := hQ₀ s t
  simp only at hd
  linarith

/-- **(2.12.7) from weak convergence and bracketing** (p. 321 and Problem 2.12.1). Let
`Qₙ(E) = ∑ᵢ w_{ni} Q_{ni}(E)` with `w_{ni} ≥ 0`, converging to a finite measure `Q₀` on every
`Q₀`-continuity set (for probability measures this is weak convergence, by the portmanteau
theorem). If the class `{c t}` can be covered for every `ε > 0` by finitely many brackets of
`Q₀`-continuity sets of `Q₀`-size `< ε`, and `Q₀(c s △ c t) ≤ L ρ(s, t)` (in the book
`ρ = Q₀(· △ ·)`), then (2.12.7) holds. -/
theorem tendsto_iSup_sum_sq_sub_of_hasFiniteSetBrackets [TopologicalSpace α]
    (Q : ∀ n, Fin (m n) → Measure α) [∀ n i, IsProbabilityMeasure (Q n i)] (c : T → Set α)
    (w : ∀ n, Fin (m n) → ℝ) (hw : ∀ n i, 0 ≤ w n i) {Q₀ : Measure α} [IsFiniteMeasure Q₀]
    (hconv : ∀ A, Q₀ (frontier A) = 0 →
      Tendsto (fun n => ∑ i, w n i * (Q n i A).toReal) atTop (𝓝 (Q₀.real A)))
    (hbr : HasFiniteSetBrackets Q₀ {A | Q₀ (frontier A) = 0} (range c)) {L : ℝ}
    (hQ₀ : ∀ s t, Q₀.real (c s ∆ c t) ≤ L * dist s t)
    (δ : ℕ → ℝ≥0) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n), ENNReal.ofReal
      (∑ i, w n i * ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2)) atTop (𝓝 0) := by
  have hmono : ∀ n, Monotone fun E => ∑ i, w n i * (Q n i E).toReal := fun n E E' h =>
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)) (hw n i)
  have hU := (tendstoUniformlyOn_symmDiff_inter_of_hasFiniteSetBrackets hmono hconv hbr).1
  refine tendsto_iSup_sum_sq_sub_of_tendstoUniformlyOn Q c w hw hQ₀ (hU.mono ?_) δ hδ
  rintro _ ⟨⟨s, t⟩, rfl⟩
  exact ⟨c s, ⟨s, rfl⟩, c t, ⟨t, rfl⟩, rfl⟩

end Sufficient

/-! ### Averages over the cells of a partition -/

section CellAverage

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `μ(A) |⨍_A h dμ| = |∫_A h dμ|` for `μ(A) < ∞`. -/
theorem measureReal_mul_abs_setAverage {A : Set α} (hA : μ A ≠ ∞) (h : α → ℝ) :
    μ.real A * |⨍ x in A, h x ∂μ| = |∫ x in A, h x ∂μ| := by
  rw [setAverage_eq, smul_eq_mul, abs_mul, ← mul_assoc]
  rcases eq_or_ne (μ.real A) 0 with h0 | h0
  · have : μ A = 0 := (measureReal_eq_zero_iff hA).1 h0
    simp [Measure.restrict_eq_zero.2 this]
  · rw [abs_of_nonneg (inv_nonneg.2 measureReal_nonneg), mul_inv_cancel₀ h0, one_mul]

/-- If `g` oscillates by at most `ε` on `A`, then `∫_A |g − ⨍_A g| dμ ≤ ε μ(A)`. -/
theorem setIntegral_abs_sub_setAverage_le_of_oscillation {A : Set α} (hA : μ A ≠ ∞)
    {g : α → ℝ} (hg : IntegrableOn g A μ) {ε : ℝ}
    (hosc : ∀ x ∈ A, ∀ y ∈ A, |g x - g y| ≤ ε) :
    ∫ x in A, |g x - ⨍ y in A, g y ∂μ| ∂μ ≤ ε * μ.real A := by
  rcases eq_or_ne (μ.real A) 0 with h0 | h0
  · have : μ A = 0 := (measureReal_eq_zero_iff hA).1 h0
    simp [Measure.restrict_eq_zero.2 this, h0]
  have hpos : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
  have hpt : ∀ x ∈ A, ‖|g x - ⨍ y in A, g y ∂μ|‖ ≤ ε := by
    intro x hx
    rw [Real.norm_eq_abs, abs_abs]
    have hint : ∫ y in A, (g x - g y) ∂μ = μ.real A * (g x - ⨍ y in A, g y ∂μ) := by
      rw [integral_sub (integrableOn_const hA) hg, setIntegral_const, smul_eq_mul, setAverage_eq,
        smul_eq_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    have hb := norm_setIntegral_le_of_norm_le_const hA.lt_top
      (f := fun y => g x - g y) (fun y hy => by rw [Real.norm_eq_abs]; exact hosc x hx y hy)
    rw [hint, Real.norm_eq_abs, abs_mul, abs_of_pos hpos, mul_comm] at hb
    exact le_of_mul_le_mul_right hb hpos
  have := norm_setIntegral_le_of_norm_le_const hA.lt_top hpt
  exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at this)

/-- Replacing `f` by `g` in the defect `∫_A |f − ⨍_A f|`:
`∫_A |f − ⨍_A f| ≤ 2 ∫_A |f − g| + ∫_A |g − ⨍_A g|`. -/
theorem setIntegral_abs_sub_setAverage_le {A : Set α} (hA : μ A ≠ ∞) {f g : α → ℝ}
    (hf : IntegrableOn f A μ) (hg : IntegrableOn g A μ) :
    ∫ x in A, |f x - ⨍ y in A, f y ∂μ| ∂μ ≤
      2 * ∫ x in A, |f x - g x| ∂μ + ∫ x in A, |g x - ⨍ y in A, g y ∂μ| ∂μ := by
  set a := ⨍ y in A, f y ∂μ
  set b := ⨍ y in A, g y ∂μ
  have hfg : IntegrableOn (fun x => |f x - g x|) A μ := (hf.sub hg).abs
  have hgb : IntegrableOn (fun x => |g x - b|) A μ := (hg.sub (integrableOn_const hA)).abs
  have hc : IntegrableOn (fun _ => |b - a|) A μ := integrableOn_const hA
  have hab : μ.real A * |b - a| ≤ ∫ x in A, |f x - g x| ∂μ := by
    have hsub : b - a = ⨍ y in A, (g y - f y) ∂μ := by
      simp only [a, b, setAverage_eq, integral_sub hg hf, smul_sub]
    rw [hsub, measureReal_mul_abs_setAverage hA]
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    exact integral_congr_ae (ae_of_all _ fun x => abs_sub_comm _ _)
  calc ∫ x in A, |f x - a| ∂μ ≤ ∫ x in A, (|f x - g x| + |g x - b| + |b - a|) ∂μ := by
        refine integral_mono ((hf.sub (integrableOn_const hA)).abs) ((hfg.add hgb).add hc)
          fun x => ?_
        calc |f x - a| = |(f x - g x) + (g x - b) + (b - a)| := by ring_nf
          _ ≤ |(f x - g x) + (g x - b)| + |b - a| := abs_add_le _ _
          _ ≤ |f x - g x| + |g x - b| + |b - a| := by
            gcongr; exact abs_add_le _ _
    _ = ∫ x in A, |f x - g x| ∂μ + ∫ x in A, |g x - b| ∂μ + μ.real A * |b - a| := by
        have e1 := integral_add (μ := μ.restrict A) (f := fun x => |f x - g x| + |g x - b|)
          (g := fun _ => |b - a|) (hfg.add hgb) hc
        have e2 := integral_add (μ := μ.restrict A) (f := fun x => |f x - g x|)
          (g := fun x => |g x - b|) hfg hgb
        rw [e1, e2, setIntegral_const, smul_eq_mul]
    _ ≤ _ := by linarith

/-- `∑ᵢ ∫_{Aᵢ} h ≤ ∫ h` for `h ≥ 0` integrable and disjoint measurable `Aᵢ`. -/
private theorem sum_setIntegral_le_integral {ι : Type*} [Fintype ι] {A : ι → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) {h : α → ℝ}
    (hi : Integrable h μ) (h0 : 0 ≤ h) : ∑ i, ∫ x in A i, h x ∂μ ≤ ∫ x, h x ∂μ := by
  rw [← integral_iUnion_fintype hA hd fun i => hi.integrableOn]
  exact setIntegral_le_integral hi (ae_of_all _ h0)

/-- **Cell averages converge in `L₁`** (the "direct argument" of Example 2.12.9, p. 321). Let
`μ` be a finite regular Borel measure on a weakly locally compact pseudometric space, and for
each `k` let `(A_{ki})ᵢ` be finitely many disjoint measurable sets whose diameters tend to zero
uniformly in `i` along a filter. Then for every `f ∈ L₁(μ)`,
`∑ᵢ ∫_{A_{ki}} |f − ⨍_{A_{ki}} f| dμ → 0`: this is `E|f − E(f | 𝒜ₖ)| → 0` on `⋃ᵢ A_{ki}`, for the
`σ`-field `𝒜ₖ` generated by the partition. The partitions need not be nested. As in the book,
`f` is approximated in `L₁` by a continuous function `g` (here of compact support, hence
uniformly continuous), for which the averages converge uniformly. -/
theorem tendsto_sum_setIntegral_abs_sub_setAverage [PseudoMetricSpace α] [BorelSpace α]
    [WeaklyLocallyCompactSpace α] [IsFiniteMeasure μ] [μ.Regular] {κ : Type*}
    {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)] {A : ∀ k, ι k → Set α}
    (hA : ∀ k i, MeasurableSet (A k i)) (hd : ∀ k, Pairwise (Disjoint on A k))
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in l, ∀ i, ∀ x ∈ A k i, ∀ y ∈ A k i, dist x y < ε)
    {f : α → ℝ} (hf : Integrable f μ) :
    Tendsto (fun k => ∑ i, ∫ x in A k i, |f x - ⨍ y in A k i, f y ∂μ| ∂μ) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M := μ.real univ + 1 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨g, hgc, hfg, hgcont, hgi⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le (ε := ε / 4) (by positivity)
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hgcont) (ε / (4 * M)) (by positivity)
  filter_upwards [hmesh δ hδ] with k hk
  have hnn : 0 ≤ ∑ i, ∫ x in A k i, |f x - ⨍ y in A k i, f y ∂μ| ∂μ :=
    Finset.sum_nonneg fun i _ => setIntegral_nonneg (hA k i) fun x _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hfg' : ∑ i, ∫ x in A k i, |f x - g x| ∂μ ≤ ε / 4 :=
    (sum_setIntegral_le_integral (h := fun x => |f x - g x|) (hA k) (hd k) (hf.sub hgi).abs
      fun x => abs_nonneg _).trans
      (by simpa only [Real.norm_eq_abs] using hfg)
  have hvol : ∑ i, μ.real (A k i) ≤ M := by
    have := sum_setIntegral_le_integral (μ := μ) (hA k) (hd k) (integrable_const (1 : ℝ))
      (fun _ => zero_le_one)
    simp only [smul_eq_mul, mul_one, integral_const, measureReal_restrict_apply_univ] at this
    rw [hM]
    linarith
  calc ∑ i, ∫ x in A k i, |f x - ⨍ y in A k i, f y ∂μ| ∂μ
      ≤ ∑ i, (2 * ∫ x in A k i, |f x - g x| ∂μ + ε / (4 * M) * μ.real (A k i)) := by
        refine Finset.sum_le_sum fun i _ => (setIntegral_abs_sub_setAverage_le
          (measure_ne_top μ _) hf.integrableOn hgi.integrableOn).trans (add_le_add le_rfl ?_)
        refine setIntegral_abs_sub_setAverage_le_of_oscillation (measure_ne_top μ _)
          hgi.integrableOn fun x hx y hy => ?_
        have := hδg (hk i x hx y hy)
        rw [Real.dist_eq] at this
        exact this.le
    _ = 2 * ∑ i, ∫ x in A k i, |f x - g x| ∂μ + ε / (4 * M) * ∑ i, μ.real (A k i) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (ε / 4) + ε / (4 * M) * M := by gcongr
    _ < ε := by field_simp; linarith

/-- **The covariance of the smoothed partial-sum process** (Example 2.12.9, p. 321). For a
finite measure `μ` and a finite measurable partition `(Aᵢ)` of a `μ`-conull set,
`|∑ᵢ μ(Aᵢ ∩ C) μ(Aᵢ ∩ D) / μ(Aᵢ) − μ(C ∩ D)| ≤ ∑ᵢ ∫_{Aᵢ} |1_C − ⨍_{Aᵢ} 1_C| dμ`. The sum is
`E[E(1_C | 𝒜) E(1_D | 𝒜)]` for the `σ`-field `𝒜` generated by the partition. -/
theorem abs_sum_measureReal_inter_mul_div_sub_le [IsFiniteMeasure μ] {ι : Type*} [Fintype ι]
    {A : ι → Set α} (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A))
    (hfull : μ (⋃ i, A i)ᶜ = 0) {C D : Set α} (hC : MeasurableSet C) (hD : MeasurableSet D) :
    |∑ i, μ.real (A i ∩ C) * μ.real (A i ∩ D) / μ.real (A i) - μ.real (C ∩ D)| ≤
      ∑ i, ∫ x in A i, |C.indicator 1 x - ⨍ y in A i, C.indicator (1 : α → ℝ) y ∂μ| ∂μ := by
  have hind : ∀ {E : Set α}, MeasurableSet E → Integrable (E.indicator (1 : α → ℝ)) μ :=
    fun hE => (integrable_const (1 : ℝ)).indicator hE
  have hav : ∀ i, ⨍ y in A i, C.indicator (1 : α → ℝ) y ∂μ = μ.real (A i ∩ C) / μ.real (A i) :=
    fun i => by
      rw [setAverage_eq, integral_indicator_one hC, measureReal_restrict_apply hC, smul_eq_mul,
        inter_comm, inv_mul_eq_div]
  have hCD : μ.real (C ∩ D) = ∑ i, μ.real (A i ∩ (C ∩ D)) := by
    have h1 : μ.real (C ∩ D) = μ.real ((C ∩ D) ∩ ⋃ i, A i) := by
      simp only [measureReal_def, measure_inter_conull hfull]
    rw [h1, inter_iUnion, measureReal_iUnion_fintype
      (fun i j hij => ((hd hij).mono inter_subset_right inter_subset_right))
      (fun i => (hC.inter hD).inter (hA i))]
    exact Finset.sum_congr rfl fun i _ => by rw [inter_comm]
  have hterm : ∀ i, μ.real (A i ∩ C) * μ.real (A i ∩ D) / μ.real (A i) -
      μ.real (A i ∩ (C ∩ D)) = ∫ x in A i, ((⨍ y in A i, C.indicator (1 : α → ℝ) y ∂μ) -
        C.indicator 1 x) * D.indicator 1 x ∂μ := by
    intro i
    have hcd : ∀ x, ((⨍ y in A i, C.indicator (1 : α → ℝ) y ∂μ) - C.indicator 1 x) *
        D.indicator 1 x = (⨍ y in A i, C.indicator (1 : α → ℝ) y ∂μ) * D.indicator 1 x -
          (C ∩ D).indicator 1 x := fun x => by
      rw [inter_indicator_one, sub_mul]; rfl
    simp_rw [hcd]
    have hiD : Integrable (D.indicator (1 : α → ℝ)) (μ.restrict (A i)) :=
      (hind hD).integrableOn
    have hiCD : Integrable ((C ∩ D).indicator (1 : α → ℝ)) (μ.restrict (A i)) :=
      (hind (hC.inter hD)).integrableOn
    rw [integral_sub (hiD.const_mul _) hiCD,
      integral_const_mul, integral_indicator_one hD, integral_indicator_one (hC.inter hD),
      measureReal_restrict_apply hD, measureReal_restrict_apply (hC.inter hD), hav i,
      inter_comm D, inter_comm (C ∩ D)]
    ring
  rw [hCD, ← Finset.sum_sub_distrib]
  simp_rw [hterm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun x => ?_)
  · exact ((hind hC).integrableOn.sub
      (integrableOn_const (measure_ne_top _ _))).abs
  · rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    by_cases h : x ∈ D <;> simp [h]

end CellAverage

/-! ### Smoothed partial-sum processes over a partition (Example 2.12.9, general form) -/

section Partition

section Helpers

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `μ(·|A)(C) = μ(A ∩ C) / μ(A)` in real form (both sides vanish if `μ(A) = 0`). -/
private theorem cond_toReal_eq_div {A : Set α} (hA : MeasurableSet A) (C : Set α) :
    (ProbabilityTheory.cond μ A C).toReal = μ.real (A ∩ C) / μ.real A := by
  rw [ProbabilityTheory.cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- `μ(A) · (μ(A ∩ E) / μ(A)) = μ(A ∩ E)` for a finite measure. -/
private theorem measureReal_mul_inter_div_self [IsFiniteMeasure μ] (A E : Set α) :
    μ.real A * (μ.real (A ∩ E) / μ.real A) = μ.real (A ∩ E) := by
  rcases eq_or_ne (μ.real A) 0 with h | h
  · have : μ.real (A ∩ E) = 0 :=
      le_antisymm (h ▸ measureReal_mono inter_subset_left) measureReal_nonneg
    simp [h, this]
  · field_simp

/-- `∑ᵢ μ(Aᵢ ∩ E) ≤ μ(E)` for disjoint measurable `Aᵢ`. -/
private theorem sum_measureReal_inter_le [IsFiniteMeasure μ] {ι : Type*} [Fintype ι] {A : ι → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) {E : Set α}
    (hE : MeasurableSet E) : ∑ i, μ.real (A i ∩ E) ≤ μ.real E := by
  rw [← measureReal_iUnion_fintype (fun i j h => (hd h).mono inter_subset_left inter_subset_left)
    (fun i => (hA i).inter hE)]
  exact measureReal_mono (iUnion_subset fun i => inter_subset_right)

end Helpers

/-- **Convergence of the covariances of the smoothed partial-sum process** (Example 2.12.9,
p. 321): under the partition hypotheses of `exists_weakConv_partialSumLInf_of_partition`,
`∑ᵢ μ(A_{ki} ∩ C) μ(A_{ki} ∩ D) / μ(A_{ki}) → μ(C ∩ D)` for measurable `C, D`. -/
theorem tendsto_sum_measureReal_inter_mul_div {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [BorelSpace α] [WeaklyLocallyCompactSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [μ.Regular] {κ : Type*} {l : Filter κ} {ι : κ → Type*}
    [∀ k, Fintype (ι k)] {A : ∀ k, ι k → Set α} (hA : ∀ k i, MeasurableSet (A k i))
    (hd : ∀ k, Pairwise (Disjoint on A k)) (hfull : ∀ᶠ k in l, μ (⋃ i, A k i)ᶜ = 0)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in l, ∀ i, ∀ x ∈ A k i, ∀ y ∈ A k i, dist x y < ε)
    {C D : Set α} (hC : MeasurableSet C) (hD : MeasurableSet D) :
    Tendsto (fun k => ∑ i, μ.real (A k i ∩ C) * μ.real (A k i ∩ D) / μ.real (A k i)) l
      (𝓝 (μ.real (C ∩ D))) := by
  have hE := tendsto_sum_setIntegral_abs_sub_setAverage (μ := μ) hA hd hmesh
    (f := C.indicator 1) ((integrable_const (1 : ℝ)).indicator hC)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hE
  filter_upwards [hfull] with n hn
  rw [Real.norm_eq_abs]
  exact abs_sum_measureReal_inter_mul_div_sub_le (hA n) (hd n) hn hC hD

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [WeaklyLocallyCompactSpace α] {T : Type*} [PseudoMetricSpace T]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)] {m : ℕ → ℕ}

/-- **Example 2.12.9** (van der Vaart and Wellner (2023), p. 321), in a general form: the
smoothed partial-sum process over a partition. Let `μ` be a regular Borel probability measure on
a weakly locally compact pseudometric space `α` (in the book, Lebesgue measure on `[0, 1]^d`),
and for each `n` let `A_{n1}, …, A_{n m_n}` be disjoint measurable cells of positive `μ`-measure
(forced by `Q_{ni} = μ(· | A_{ni})` being a probability measure) which eventually cover `α` up
to a `μ`-null set and whose diameters tend to zero uniformly. Let `Q_{ni} = μ(· | A_{ni})`
be the conditional (in the book: uniform) laws on the cells, and let `Y_{ni}` be independent
with mean zero, `E Y_{ni}² = σ² μ(A_{ni})` (the book: `σ² = 1`, `μ(A_{ni}) = n^{-d}`), and the
Lindeberg condition. Let `(T, ρ)` be a totally bounded semimetric space indexing measurable sets
`c t` with `μ(c s △ c t) ≤ L ρ(s, t)`, satisfying the uniform entropy condition. Then
`Sₙ(t) = ∑ᵢ Y_{ni} Q_{ni}(c t)` converges weakly in `ℓ^∞(T)` to a tight centered Gaussian law with
covariance `σ² μ(c s ∩ c t)` and almost all paths uniformly `ρ`-continuous.

Total boundedness, the uniform entropy condition and the Lindeberg condition are assumed. The
remaining hypotheses of Theorem 2.12.6 (`exists_weakConv_partialSumLInf`) are derived: the bound
`∑ᵢ E Y_{ni}² = O(1)`, (2.12.7) from `Qₙ = ∑ᵢ E Y_{ni}² Q_{ni} = σ² μ` on the covered set (the
remark on p. 321), and the convergence of the covariances: the covariances
`σ² ∑ᵢ μ(A_{ni} ∩ C) μ(A_{ni} ∩ D) / μ(A_{ni}) = σ² E[E(1_C|𝒜ₙ) E(1_D|𝒜ₙ)]`
converge to `σ² μ(C ∩ D)` because `E|1_C − E(1_C | 𝒜ₙ)| → 0`
(`tendsto_sum_setIntegral_abs_sub_setAverage`, by approximation with continuous functions; the
partitions need not be nested).

**Relation to the book.** The book's case is `α = [0, 1]^d`, `μ` Lebesgue measure, the `n^d`
cubes of side `1/n`, a VC-class `𝒞` indexed by itself with `ρ(C, D) = λ(C △ D)`, and `Y_{ni}`
of variance `n^{-d}`; the case `Y_{ni} = n^{-d/2} Yᵢ` with i.i.d. `Yᵢ`, with total boundedness,
uniform entropy and Lindeberg derived, is `exists_weakConv_partialSumLInf_cube`. Here the variances
`σ² μ(A_{ni})` and the Lindeberg condition are hypotheses, the index set is any totally bounded
`(T, ρ)` with `μ(c s △ c t) ≤ L ρ(s, t)`, and the entropy condition is the uniform entropy
condition of Theorem 2.12.6. -/
theorem exists_weakConv_partialSumLInf_of_partition [Nonempty T] (μ : Measure α)
    [IsProbabilityMeasure μ] [μ.Regular] {A : ∀ n, Fin (m n) → Set α}
    (hA : ∀ n i, MeasurableSet (A n i)) (hd : ∀ n, Pairwise (Disjoint on A n))
    (hfull : ∀ᶠ n in atTop, μ (⋃ i, A n i)ᶜ = 0)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, ∀ x ∈ A n i, ∀ y ∈ A n i, dist x y < ε)
    (Q : ∀ n, Fin (m n) → Measure α) [∀ n i, IsProbabilityMeasure (Q n i)]
    (hQ : ∀ n i, Q n i = ProbabilityTheory.cond μ (A n i))
    {c : T → Set α} (hc : ∀ t, MeasurableSet (c t)) (hT : TotallyBounded (univ : Set T))
    {L : ℝ≥0} (hL : ∀ s t, μ.real (c s ∆ c t) ≤ L * dist s t)
    {N : ℝ → ℝ≥0∞}
    (hN : ∀ ν : Measure α, IsProbabilityMeasure ν → ∀ ε : ℝ, 0 < ε →
      (setPackingNumber 2 ν (ENNReal.ofReal ε) (range c) : ℝ≥0∞) ≤ N ε)
    (hJ : ∫⁻ u in Ioc (0 : ℝ) 1, youngInv (psiExp 2) (N u) ≠ ⊤)
    (P : ∀ n, Fin (m n) → Measure (𝒳 n)) [∀ n i, IsProbabilityMeasure (P n i)]
    (Y : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hYm : ∀ n i, Measurable (Y n i))
    (hY2 : ∀ n i, MemLp (Y n i) 2 (P n i)) (hY0 : ∀ n i, ∫ y, Y n i y ∂P n i = 0) {σ2 : ℝ}
    (hvar : ∀ n i, ∫ y, Y n i y ^ 2 ∂P n i = σ2 * μ.real (A n i))
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i,
      ∫ y, {z : ℝ | η < |z|}.indicator (fun z => z ^ 2) (Y n i y) ∂P n i) atTop (𝓝 0)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) (partialSumLInf Q c Y) atTop ν ∧
      (∀ k (u : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec u z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => σ2 * μ.real (c (u j) ∩ c (u l))))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have hQr : ∀ n i E, (Q n i E).toReal = μ.real (A n i ∩ E) / μ.real (A n i) :=
    fun n i E => by rw [hQ n i, cond_toReal_eq_div (hA n i)]
  -- `∑ᵢ E Y_{ni}² Q_{ni}(E) = σ² ∑ᵢ μ(A_{ni} ∩ E)`
  have hQn : ∀ n E, ∑ i, (∫ y, Y n i y ^ 2 ∂P n i) * (Q n i E).toReal =
      σ2 * ∑ i, μ.real (A n i ∩ E) := fun n E => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hvar, hQr, mul_assoc, measureReal_mul_inter_div_self]
  have hB : ∀ n, ∑ i, ∫ y, Y n i y ^ 2 ∂P n i ≤ |σ2| := fun n => by
    have h := hQn n univ
    simp only [measure_univ, ENNReal.toReal_one, mul_one, inter_univ] at h
    rw [h]
    calc σ2 * ∑ i, μ.real (A n i) ≤ |σ2| * ∑ i, μ.real (A n i) :=
          mul_le_mul_of_nonneg_right (le_abs_self _)
            (Finset.sum_nonneg fun i _ => measureReal_nonneg)
      _ ≤ |σ2| * 1 := by
          gcongr
          simpa using sum_measureReal_inter_le (μ := μ) (hA n) (hd n) MeasurableSet.univ
      _ = |σ2| := mul_one _
  have h2127 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n), ENNReal.ofReal
        (∑ i, (∫ y, Y n i y ^ 2 ∂P n i) * ((Q n i (c s)).toReal - (Q n i (c t)).toReal) ^ 2))
        atTop (𝓝 0) := fun δ _ _ hδ =>
    tendsto_iSup_sum_sq_sub_of_symmDiff_le Q c _ (fun n i => integral_nonneg fun y => sq_nonneg _)
      (L := |σ2| * L) (by positivity) (r := fun _ => 0) tendsto_const_nhds
      (fun n s t => by
        rw [hQn, add_zero, mul_assoc]
        have h1 := sum_measureReal_inter_le (μ := μ) (hA n) (hd n) ((hc s).symmDiff (hc t))
        have h0 : 0 ≤ ∑ i, μ.real (A n i ∩ (c s ∆ c t)) :=
          Finset.sum_nonneg fun i _ => measureReal_nonneg
        calc σ2 * ∑ i, μ.real (A n i ∩ (c s ∆ c t))
            ≤ |σ2| * ∑ i, μ.real (A n i ∩ (c s ∆ c t)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) h0
          _ ≤ |σ2| * (L * dist s t) := by gcongr; exact h1.trans (hL s t))
      δ hδ
  have hK : ∀ s t, Tendsto (fun n => ∑ i, (∫ y, Y n i y ^ 2 ∂P n i) *
      (Q n i (c s)).toReal * (Q n i (c t)).toReal) atTop
      (𝓝 (σ2 * μ.real (c s ∩ c t))) := by
    intro s t
    have hexp : ∀ n, ∑ i, (∫ y, Y n i y ^ 2 ∂P n i) * (Q n i (c s)).toReal *
        (Q n i (c t)).toReal = σ2 * ∑ i, μ.real (A n i ∩ c s) * μ.real (A n i ∩ c t) /
          μ.real (A n i) := fun n => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hvar, hQr, hQr, mul_assoc σ2, measureReal_mul_inter_div_self]
      ring
    simp_rw [hexp]
    exact (tendsto_sum_measureReal_inter_mul_div hA hd hfull hmesh (hc s) (hc t)).const_mul _
  obtain ⟨ν, hν, htight, hw, hmarg, hcont⟩ := exists_weakConv_partialSumLInf P Q hc Y hYm hY2 hT
    hY0 (B := |σ2|) hB hLind hN hJ h2127 (K := fun s t => σ2 * μ.real (c s ∩ c t)) hK
  exact ⟨ν, hν, htight, hw, fun k u g => hmarg k u g, hcont⟩

end Partition

/-! ### Index sets carrying the `L₁(μ)` distance of sets -/

section SymmDiffIndex

variable {α : Type*} [MeasurableSpace α] {T : Type*}

/-- **Total boundedness from finite packing numbers.** If the class `{c t}` of measurable sets
has finite `L₂(μ)`-packing numbers at every scale (as under the uniform entropy condition, for
instance for a VC-class) and `ρ(s, t) ≤ μ(c s △ c t)`, then `(T, ρ)` is totally bounded (p. 320:
"since `𝒞` satisfies the uniform entropy condition, it is totally bounded under the
`L₁(Q)`-semimetric"). -/
theorem totallyBounded_of_dist_le_measureReal_symmDiff [PseudoMetricSpace T] (μ : Measure α)
    [IsFiniteMeasure μ] {c : T → Set α} (hc : ∀ t, MeasurableSet (c t))
    (hfin : ∀ ε : ℝ≥0, 0 < ε → setPackingNumber 2 μ ε (range c) ≠ ⊤)
    (hdist : ∀ s t, dist s t ≤ μ.real (c s ∆ c t)) : TotallyBounded (univ : Set T) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set r : ℝ≥0 := (√ε / 2).toNNReal with hr
  have hr0 : 0 < r := Real.toNNReal_pos.2 (by positivity)
  have hD : Metric.packingNumber r (range fun t => indicatorToLp μ (hc t)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin r hr0) (packingNumber_range_indicatorToLp_le μ hc r)
  obtain ⟨M, hM⟩ : ∃ M, M = Metric.maximalSeparatedSet r
      (range fun t => indicatorToLp μ (hc t)) := ⟨_, rfl⟩
  have hMf : M.Finite := by
    have := Metric.encard_maximalSeparatedSet hD
    rw [← hM] at this
    exact Set.finite_of_encard_eq_coe (this.trans (ENat.natCast_toNat hD).symm)
  have hMS : ∀ y : M, ∃ t, indicatorToLp μ (hc t) = y := fun y => by
    subst hM
    exact (Metric.maximalSeparatedSet_subset y.2 :
      (y : Lp ℝ 2 μ) ∈ range fun t => indicatorToLp μ (hc t))
  choose idx hidx using hMS
  have : Finite M := hMf.to_subtype
  refine ⟨range idx, finite_range idx, fun s _ => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Metric.isCover_maximalSeparatedSet hD (mem_range_self s)
  rw [← hM] at hy
  refine mem_iUnion₂.2 ⟨idx ⟨y, hy⟩, mem_range_self _, ?_⟩
  rw [Metric.mem_ball]
  have hxy' : edist (indicatorToLp μ (hc s)) y ≤ r := hxy
  have e : indicatorToLp μ (hc (idx ⟨y, hy⟩)) = y := hidx ⟨y, hy⟩
  have hr' : (r : ℝ≥0∞) = ENNReal.ofReal (√ε / 2) := rfl
  rw [← e, edist_indicatorToLp, hr', ENNReal.ofReal_le_ofReal_iff (by positivity)] at hxy'
  refine (hdist s _).trans_lt ?_
  have h0 : 0 ≤ μ.real (c s ∆ c (idx ⟨y, hy⟩)) := measureReal_nonneg
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hxy' 2
  rw [← measureReal_def, Real.sq_sqrt h0, div_pow, Real.sq_sqrt hε.le] at hsq
  change μ.real (c s ∆ c (idx ⟨y, hy⟩)) < ε
  linarith

/-- A copy of `T` carrying the pseudometric `ρ(s, t) = μ(c s △ c t)`, the `L₁(μ)` distance of the
indicators (the book's semimetric on a class of sets, p. 320, for `c` the inclusion of the
class). -/
def SymmDiffIndex (_μ : Measure α) (_c : T → Set α) : Type _ := T

noncomputable instance (μ : Measure α) [IsFiniteMeasure μ] (c : T → Set α) :
    PseudoMetricSpace (SymmDiffIndex μ c) where
  dist s t := μ.real (c s ∆ c t)
  dist_self s := by simp
  dist_comm s t := by simp only [symmDiff_comm]
  dist_triangle s t u := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (by finiteness)
      ((measure_mono (symmDiff_triangle _ _ _)).trans (measure_union_le _ _))

instance (μ : Measure α) (c : T → Set α) [h : Nonempty T] : Nonempty (SymmDiffIndex μ c) := h

theorem SymmDiffIndex.dist_eq (μ : Measure α) [IsFiniteMeasure μ] (c : T → Set α)
    (s t : SymmDiffIndex μ c) : dist s t = μ.real (c s ∆ c t) := rfl

end SymmDiffIndex

/-! ### Example 2.12.9: the smoothed partial-sum process on `[0, 1]^d` -/

section Cube

/-- The cube `∏ₖ [eₖ/n, (eₖ + 1)/n)` of side `1/n`, where `e = finFunctionFinEquiv.symm i`
(`i < n^d`): the cells of the partition of `[0, 1)^d` in Example 2.12.9 (p. 321). -/
noncomputable def cubeCell (d n : ℕ) (i : Fin (n ^ d)) : Set (Fin d → ℝ) :=
  Set.pi univ fun k => Ico (((finFunctionFinEquiv.symm i k : ℕ) : ℝ) / n)
    ((((finFunctionFinEquiv.symm i k : ℕ) : ℝ) + 1) / n)

/-- The uniform law on the cube `cubeCell d n i`. -/
noncomputable def uniformCubeCell (d n : ℕ) (i : Fin (n ^ d)) : Measure (Fin d → ℝ) :=
  ProbabilityTheory.cond volume (cubeCell d n i)

theorem measurableSet_cubeCell (d n : ℕ) (i : Fin (n ^ d)) : MeasurableSet (cubeCell d n i) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_cubeCell (d n : ℕ) (i : Fin (n ^ d)) :
    volume (cubeCell d n i) = ENNReal.ofReal ((n : ℝ)⁻¹) ^ d := by
  rw [cubeCell, Real.volume_pi_Ico]
  simp only [add_div, add_sub_cancel_left, one_div, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- A cell index exists only if `n > 0` (for `d > 0`). -/
private theorem pos_of_fin_pow {d n : ℕ} (hd : 0 < d) (i : Fin (n ^ d)) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact absurd i.2 (by simp [zero_pow hd.ne'])
  · exact h

theorem volume_cubeCell_ne_zero (d n : ℕ) (i : Fin (n ^ d)) : volume (cubeCell d n i) ≠ 0 := by
  rw [volume_cubeCell]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hn : (0 : ℝ) < n := by exact_mod_cast pos_of_fin_pow hd i
    exact pow_ne_zero _ (ENNReal.ofReal_pos.2 (inv_pos.2 hn)).ne'

instance isProbabilityMeasure_uniformCubeCell (d n : ℕ) (i : Fin (n ^ d)) :
    IsProbabilityMeasure (uniformCubeCell d n i) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (volume_cubeCell_ne_zero d n i)
    (by rw [volume_cubeCell]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

/-- `e/n ≤ x < (e + 1)/n` iff `⌊n x⌋ = e`, for `n > 0`. -/
private theorem mem_Ico_div_iff_natFloor {n e : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    x ∈ Ico ((e : ℝ) / n) (((e : ℝ) + 1) / n) ↔ ⌊(n : ℝ) * x⌋₊ = e := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.floor_eq_iff (by positivity), mem_Ico, div_le_iff₀ hn', lt_div_iff₀ hn', mul_comm x]

theorem cubeCell_subset_Icc {d n : ℕ} (i : Fin (n ^ d)) :
    cubeCell d n i ⊆ Icc (0 : Fin d → ℝ) 1 := by
  intro x hx
  rw [← pi_univ_Icc]
  intro k _
  have hn : (0 : ℝ) < n := by exact_mod_cast pos_of_fin_pow (Fin.pos k) i
  have hk := hx k (mem_univ k)
  have he : ((finFunctionFinEquiv.symm i k : ℕ) : ℝ) + 1 ≤ n := by
    exact_mod_cast (finFunctionFinEquiv.symm i k).2
  refine ⟨(div_nonneg (Nat.cast_nonneg _) hn.le).trans hk.1, hk.2.le.trans ?_⟩
  simp only [Pi.one_apply]
  rwa [div_le_one hn]

theorem pairwise_disjoint_cubeCell (d n : ℕ) : Pairwise (Disjoint on cubeCell d n) := by
  intro i j hij
  have hne : finFunctionFinEquiv.symm i ≠ finFunctionFinEquiv.symm j :=
    fun h => hij (finFunctionFinEquiv.symm.injective h)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  refine Set.disjoint_left.2 fun x hxi hxj => hk (Fin.ext ?_)
  have hn := pos_of_fin_pow (Fin.pos k) i
  have hi := hxi k (mem_univ k)
  have hj := hxj k (mem_univ k)
  have hx0 : 0 ≤ x k := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hi.1
  rw [← (mem_Ico_div_iff_natFloor hn hx0).1 hi, (mem_Ico_div_iff_natFloor hn hx0).1 hj]

theorem pi_Ico_subset_iUnion_cubeCell {d n : ℕ} (hn : 0 < n) :
    (Set.pi univ fun _ : Fin d => Ico (0 : ℝ) 1) ⊆ ⋃ i, cubeCell d n i := by
  intro x hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : ∀ k, ⌊(n : ℝ) * x k⌋₊ < n := fun k => by
    have := (hx k (mem_univ k)).2
    rw [Nat.floor_lt (by have := (hx k (mem_univ k)).1; positivity)]
    nlinarith
  refine mem_iUnion.2 ⟨finFunctionFinEquiv fun k => ⟨⌊(n : ℝ) * x k⌋₊, hlt k⟩, fun k _ => ?_⟩
  rw [Equiv.symm_apply_apply]
  exact (mem_Ico_div_iff_natFloor hn (hx k (mem_univ k)).1).2 rfl

/-- The cubes cover `[0, 1]^d` up to a Lebesgue-null set. -/
theorem volume_restrict_Icc_compl_iUnion_cubeCell {d n : ℕ} (hn : 0 < n) :
    volume.restrict (Icc (0 : Fin d → ℝ) 1) (⋃ i, cubeCell d n i)ᶜ = 0 := by
  rw [Measure.restrict_apply (MeasurableSet.iUnion fun i => measurableSet_cubeCell d n i).compl]
  refine measure_mono_null (t := Icc (0 : Fin d → ℝ) 1 \ Set.pi univ fun _ => Ico (0 : ℝ) 1)
    (fun x hx => ⟨hx.2, fun h => hx.1 (pi_Ico_subset_iUnion_cubeCell hn h)⟩)
    (ae_eq_set.1 (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := 0) (g := 1))).2

/-- The uniform law on a cube is Lebesgue measure on `[0, 1]^d` conditioned on the cube. -/
theorem uniformCubeCell_eq_cond {d n : ℕ} (i : Fin (n ^ d)) :
    uniformCubeCell d n i =
      ProbabilityTheory.cond (volume.restrict (Icc (0 : Fin d → ℝ) 1)) (cubeCell d n i) := by
  have hsub := cubeCell_subset_Icc i
  have hm := measurableSet_cubeCell d n i
  simp only [uniformCubeCell, ProbabilityTheory.cond, Measure.restrict_restrict hm,
    Measure.restrict_apply hm, inter_eq_left.2 hsub]

/-- The cubes have diameter at most `1/n` in the sup metric. -/
theorem eventually_dist_lt_of_mem_cubeCell (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i, ∀ x ∈ cubeCell d n i, ∀ y ∈ cubeCell d n i, dist x y < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn i x hx y hy
  have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_pos N).trans_le hn
  have h1n : 1 / (n : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
  rw [dist_pi_lt_iff hε]
  intro k
  have hxk := hx k (mem_univ k)
  have hyk := hy k (mem_univ k)
  rw [Real.dist_eq, abs_lt]
  have hw : ((((finFunctionFinEquiv.symm i k : ℕ) : ℝ) + 1) / n) -
      (((finFunctionFinEquiv.symm i k : ℕ) : ℝ) / n) = 1 / n := by ring
  constructor <;> linarith [hxk.1, hxk.2, hyk.1, hyk.2]

/-- **Example 2.12.9** (van der Vaart and Wellner (2023), p. 321): the smoothed partial-sum
process in higher dimensions. Partition `[0, 1)^d` (`d ≥ 1`) into the `n^d` cubes of side `1/n`
(`cubeCell`), let `Q_{ni}` be the uniform laws on the cubes (`uniformCubeCell`) and
`Y_{ni} = n^{-d/2} Yᵢ` for i.i.d. `Yᵢ ~ μ` with mean zero and variance `σ²`. Let `c : T → 𝒜`
index a VC-class of Borel sets (no set of more than `V` points shattered) by a semimetric space
with `ρ(s, t) = λ(c s △ c t)` for Lebesgue measure `λ` on `[0, 1]^d` (the book: `T = 𝒞` itself,
which is `SymmDiffIndex λ Subtype.val`). Then
`Sₙ(t) = ∑ᵢ Y_{ni} Q_{ni}(c t)` converges weakly in `ℓ^∞(T)` to a tight centered Gaussian law
with covariance `σ² λ(c s ∩ c t)` (`λ` restricted to `[0, 1]^d`) and almost all paths uniformly
`ρ`-continuous.

Every hypothesis of Theorem 2.12.6 is discharged, through
`exists_weakConv_partialSumLInf_of_partition`: the uniform entropy condition by Theorem 2.6.4
(`setPackingNumber_le_of_shatters_card_le`); total boundedness of `(T, ρ)` from the finite
packing numbers (`totallyBounded_of_dist_le_measureReal_symmDiff`); (2.12.7) from
`Qₙ = ∑ᵢ n^{-d} σ² Q_{ni} = σ² λ`; the Lindeberg condition from the finite variance; and the
convergence of the covariances `E[E(1_C|𝒜ₙ) E(1_D|𝒜ₙ)] → λ(C ∩ D)` by approximating indicators
in `L₁` by continuous functions (`tendsto_sum_measureReal_inter_mul_div`).

**Relation to the book.** The book only asks that each `Y_{ni}` have variance `n^{-d}`; this
theorem specialises to `Y_{ni} = n^{-d/2} Yᵢ` with i.i.d. `Yᵢ` (the scaling of Example 2.12.8),
of any finite variance `σ²` (the book: `1`). The general form, with variances `σ² μ(A_{ni})` and
the Lindeberg condition (which Theorem 2.12.6 needs and the book leaves implicit), is
`exists_weakConv_partialSumLInf_of_partition`. The book does not fix the boundary convention;
here the half-open cubes `∏ₖ [eₖ/n, (eₖ + 1)/n)` are used, which cover `[0, 1]^d` up to a null
set. The index set is any space carrying the book's semimetric (the book: `𝒞`). -/
theorem exists_weakConv_partialSumLInf_cube {d : ℕ} (hd : 0 < d) {T : Type*}
    [PseudoMetricSpace T] [Nonempty T] {c : T → Set (Fin d → ℝ)} (hc : ∀ t, MeasurableSet (c t))
    {V : ℕ} (hV : ∀ s : Finset (Fin d → ℝ), Shatters (range c) s → s.card ≤ V)
    (hdist : ∀ s t, dist s t = (volume.restrict (Icc (0 : Fin d → ℝ) 1)).real (c s ∆ c t))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h2 : MemLp (fun y : ℝ => y) 2 μ)
    (h0 : ∫ y, y ∂μ = 0) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin (n ^ d) => μ)
        (partialSumLInf (m := fun n => n ^ d) (uniformCubeCell d) c
          (fun n _ y => (√((n ^ d : ℕ) : ℝ))⁻¹ * y)) atTop ν ∧
      (∀ k (u : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec u z) ∂ν = ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
          (Matrix.of fun j l => (∫ y, y ^ 2 ∂μ) *
            (volume.restrict (Icc (0 : Fin d → ℝ) 1)).real (c (u j) ∩ c (u l))))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  set lam := volume.restrict (Icc (0 : Fin d → ℝ) 1) with hlam
  have : IsProbabilityMeasure lam := ⟨by
    rw [hlam, Measure.restrict_apply_univ, Real.volume_Icc_pi]
    simp⟩
  set σ2 := ∫ y, y ^ 2 ∂μ with hσ2
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun y => sq_nonneg y
  have hint : ∀ n : ℕ, ∫ y, ((√((n ^ d : ℕ) : ℝ))⁻¹ * y) ^ 2 ∂μ = σ2 / ((n ^ d : ℕ) : ℝ) :=
    fun n => by
      simp_rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [integral_const_mul, div_eq_inv_mul]
  have hcell : ∀ (n : ℕ) (i : Fin (n ^ d)), lam.real (cubeCell d n i) = ((n : ℝ)⁻¹) ^ d :=
    fun n i => by
      rw [hlam, measureReal_def, Measure.restrict_apply (measurableSet_cubeCell d n i),
        inter_eq_left.2 (cubeCell_subset_Icc i), volume_cubeCell, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (inv_nonneg.2 (Nat.cast_nonneg n))]
  have hfin : ∀ ε : ℝ≥0, 0 < ε → setPackingNumber 2 lam ε (range c) ≠ ⊤ := fun ε hε h => by
    have := setPackingNumber_le_of_shatters_card_le lam (𝒞 := range c)
      (by rintro _ ⟨t, rfl⟩; exact hc t) hV subset_rfl (ε := (ε : ℝ)) (by exact_mod_cast hε)
    rw [ENNReal.ofReal_coe_nnreal, h] at this
    simp at this
  obtain ⟨ν, hν, htight, hw, hmarg, hcont⟩ :=
    exists_weakConv_partialSumLInf_of_partition (T := T) (m := fun n => n ^ d) lam
      (A := cubeCell d) (fun n i => measurableSet_cubeCell d n i)
      (fun n => pairwise_disjoint_cubeCell d n)
      ((eventually_gt_atTop 0).mono fun n hn => volume_restrict_Icc_compl_iUnion_cubeCell hn)
      (fun ε hε => eventually_dist_lt_of_mem_cubeCell d hε)
      (uniformCubeCell d) (fun n i => uniformCubeCell_eq_cond i) hc
      (totallyBounded_of_dist_le_measureReal_symmDiff lam hc hfin fun s t => (hdist s t).le)
      (L := 1) (fun s t => by rw [hdist, NNReal.coe_one, one_mul])
      (N := fun u => ENNReal.ofReal (2 * (4 * Real.exp 1) ^ V * (2 + 1 / u) ^ ((2 : ℝ) * V)))
      (fun ν _ ε hε => setPackingNumber_le_of_shatters_card_le ν (𝒞 := range c)
        (by rintro _ ⟨t, rfl⟩; exact hc t) hV subset_rfl hε)
      (setEntropyIntegral_mul_rpow_ne_top (by positivity) (by positivity))
      (fun _ _ => μ) (fun n _ y => (√((n ^ d : ℕ) : ℝ))⁻¹ * y)
      (fun n i => measurable_id.const_mul _) (fun n i => h2.const_mul _)
      (fun n i => by rw [integral_const_mul, h0, mul_zero]) (σ2 := σ2)
      (fun n i => by rw [hint, hcell, Nat.cast_pow, inv_pow, div_eq_mul_inv])
      (fun η hη => by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact (tendsto_natCast_mul_integral_indicator_inv_sqrt_mul h2 hη).comp
          (tendsto_pow_atTop hd.ne'))
  exact ⟨ν, hν, htight, hw, fun k u g => hmarg k u g, hcont⟩

/-- The lower orthant `[−∞, (1, …, 1)]` contains `[0, 1]^d`, so its Lebesgue measure within the
unit cube is `1`: the limit of the lower-orthant example has variance `σ²` at `t = (1, …, 1)`. -/
theorem measureReal_lowerOrthant_one_inter_Icc (d : ℕ) :
    (volume.restrict (Icc (0 : Fin d → ℝ) 1)).real
      (lowerOrthant (1 : Fin d → ℝ) ∩ lowerOrthant 1) = 1 := by
  rw [inter_self, measureReal_def, Measure.restrict_apply (measurableSet_lowerOrthant _),
    inter_eq_right.2 (show Icc (0 : Fin d → ℝ) 1 ⊆ lowerOrthant 1 from fun x hx k => hx.2 k),
    Real.volume_Icc_pi]
  simp

/-- **Non-vacuity of Example 2.12.9**: the class of lower orthants `[−∞, t]`, `t ∈ ℝ^d`, indexed
by itself with the book's semimetric `λ([−∞, s] △ [−∞, t])` (`SymmDiffIndex`), is a VC-class
(`card_le_of_shatters_lowerOrthant`), so `exists_weakConv_partialSumLInf_cube` applies; the
limit has covariance `σ² λ([−∞, s] ∩ [−∞, t] ∩ [0, 1]^d)`, which at `s = t = (1, …, 1)` is `σ²`
(`measureReal_lowerOrthant_one_inter_Icc`), so the limit is non-degenerate when `σ² > 0`. -/
theorem exists_weakConv_partialSumLInf_cube_lowerOrthant {d : ℕ} (hd : 0 < d) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (h2 : MemLp (fun y : ℝ => y) 2 μ) (h0 : ∫ y, y ∂μ = 0) :
    ∃ ν : Measure (LInf (SymmDiffIndex (volume.restrict (Icc (0 : Fin d → ℝ) 1))
        (lowerOrthant : (Fin d → ℝ) → Set (Fin d → ℝ)))), IsProbabilityMeasure ν ∧
      WeakConv (fun n => Measure.pi fun _ : Fin (n ^ d) => μ)
        (partialSumLInf (m := fun n => n ^ d) (uniformCubeCell d)
          (T := SymmDiffIndex (volume.restrict (Icc (0 : Fin d → ℝ) 1))
            (lowerOrthant : (Fin d → ℝ) → Set (Fin d → ℝ)))
          (fun t => lowerOrthant (show Fin d → ℝ from t))
          (fun n _ y => (√((n ^ d : ℕ) : ℝ))⁻¹ * y)) atTop ν ∧
      ∀ k (u : Fin k → Fin d → ℝ) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec (T := SymmDiffIndex (volume.restrict (Icc (0 : Fin d → ℝ) 1))
          (lowerOrthant : (Fin d → ℝ) → Set (Fin d → ℝ))) u z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => (∫ y, y ^ 2 ∂μ) *
              (volume.restrict (Icc (0 : Fin d → ℝ) 1)).real
                (lowerOrthant (u j) ∩ lowerOrthant (u l)))) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : Fin d → ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc_pi]
    simp⟩
  have : Nonempty (SymmDiffIndex (volume.restrict (Icc (0 : Fin d → ℝ) 1))
      (lowerOrthant : (Fin d → ℝ) → Set (Fin d → ℝ))) := ⟨(0 : Fin d → ℝ)⟩
  obtain ⟨ν, hν, -, hw, hmarg, -⟩ := exists_weakConv_partialSumLInf_cube hd
    (T := SymmDiffIndex (volume.restrict (Icc (0 : Fin d → ℝ) 1))
      (lowerOrthant : (Fin d → ℝ) → Set (Fin d → ℝ)))
    (c := fun t => lowerOrthant (show Fin d → ℝ from t))
    (fun t => measurableSet_lowerOrthant _) (V := d)
    (fun s hs => by simpa using card_le_of_shatters_lowerOrthant hs)
    (fun s t => SymmDiffIndex.dist_eq _ _ s t) μ h2 h0
  exact ⟨ν, hν, hw, fun k u g => hmarg k u g⟩

end Cube

end EmpiricalProcess
