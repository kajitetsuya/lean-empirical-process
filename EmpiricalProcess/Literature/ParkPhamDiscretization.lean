/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ParkPhamInfiniteClasses
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Park and Pham (2024): Theorem 1.3 for infinite classes from Theorem 3.1, with no loss

J. Park and H. T. Pham, *On a conjecture of Talagrand on selector processes and a consequence on
positive empirical processes*, Ann. of Math. (2) 199 (2024), 1293–1321. Notation and the
predicates `MultisetSelectorCoverBound` (Theorem 3.1), `PositiveEmpiricalCoverBound`
(Theorem 1.3), `EmpiricalEventCover`, `FiniteClassCoverBound`, `HasUniformNets` and `HasEssNets`
are those of the companion modules `EmpiricalProcess.Literature.ParkPham`,
`EmpiricalProcess.Literature.ParkPhamCover`, `EmpiricalProcess.Literature.ParkPhamFullFamily`,
`EmpiricalProcess.Literature.ParkPhamInfinite` and
`EmpiricalProcess.Literature.ParkPhamInfiniteClasses`.

Theorem 1.3 (p. 1295) is proved in Section 3.2 (pp. 1309–1311) from Theorem 3.1 by
discretizing the functions at a small scale; the paper obtains the event
`{sup_f Z_f ≥ 2 L E sup_f Z_f}` from Theorem 3.1 with constant `L` (p. 1311). The remark on
p. 1295 extends Theorem 1.3 to infinite classes, for example totally bounded subsets of
`L^∞(T)`. This file runs the discretization directly on infinite classes, so that the constants
obtained for infinite classes are exactly those obtained for finite ones.

## Main results

* `HasFiniteSupApprox ν N S`: a sample functional `S` is, off the samples meeting a `ν`-null set,
  uniformly approximable by suprema `sup_{f ∈ F'} Z_f` over finite classes `F'` of bounded
  measurable functions.
* `empiricalEventCover_of_hasFiniteSupApprox`: if Theorem 3.1 holds with constant `L ≥ 0`
  (`MultisetSelectorCoverBound L`), then for every `L' > L` and every such `S` with
  `E S > 0`, the event `{S ≥ L' E S}` is covered by events `{Z_g ≥ t}` of total probability at
  most `1/2`. This is the most general form here: the class itself never appears.
* Finite classes: `finiteClassCoverBound_of_multisetSelectorCoverBound_of_lt` (every `L' > L`
  from Theorem 3.1 with `L`, on any measurable space); `finiteClassCoverBound_of_1392_lt` and
  `positiveEmpiricalCoverBound_of_1392_lt` (Theorem 1.3 with every `L > 1392`).
* Infinite classes, with the same constants as finite ones:
  `positiveEmpiricalCover_hasUniformNets_of_multisetSelectorCoverBound` and
  `positiveEmpiricalCover_hasUniformNets_of_1392_lt` (classes totally bounded for the
  everywhere-sup distance); `positiveEmpiricalCover_hasEssNets_of_multisetSelectorCoverBound` and
  `positiveEmpiricalCover_hasEssNets_of_1392_lt` (countable classes totally bounded in the
  `ν`-essential-sup norm, the paper's `L^∞(T)`).
* The witness-event step of Section 3.2 (displays (40)–(45), in the form of
  Bednorz–Martynek–Meller) as a standalone statement: `empiricalEventCover_of_multisetCover`.
* Non-vacuity on `[0, 1]` with Lebesgue measure, at `L = 1393`: the infinite class
  `exStepClass` of steps `(1 + n / (n + 1)) 1_{[0, 1/2000]}` with `N = 1`, whose large event has
  probability at least `1/2000` (`exStepClass_cover_example`, `exStepClass_essCover_example`,
  `exStepClass_event_measure`, `exStepClass_infinite`); and the infinite class `exRampClass` of
  ramps `x ↦ 1 + n x / (n + 1)` for every `N ≥ 1` (`exRampClass_cover_example`,
  `exRampClass_essCover_example`), which discharges the hypotheses but has an empty large event.

## Method

For `δ > 0` small compared with `E = E S`, take a finite class `F'` with
`|S - sup_{F'} Z| ≤ δ` off the null samples, and discretize `F'` at scale `δ`
(`exists_discretization`): cells of a finite set `Ω` and weights `Λ` with
`N⁻¹ sup_λ ∑_j λ(φ(y_j))` within `2δ` of `S(y)` from below and `δ` from above. Theorem 3.1 on
`Ω` gives a multiset cover, and each multiset gives one event `{Z_g ≥ t}`. On
`{S ≥ L' E}` the discretized supremum is at least `N (L' E - 2δ) ≥ L N (E + δ)`, which is
`L` times the discretized mean, once `(L + 2) δ ≤ (L' - L) E`.

## Findings on the source

* Section 3.2 gives `2L` (p. 1311, "assuming that `sup Z_f ≥ 2LE sup Z_f`"); with the
  discretization scale chosen relative to `E`, every `L' > L` suffices. This sharpens a constant
  and is not an error: the paper only claims Theorem 1.3 "upon modifying the value of the
  constant `L`". With Theorem 3.1 for every `L > 1392` this gives Theorem 1.3 for every
  `L > 1392`, for finite and for infinite classes alike.

## Not formalized

Whether Theorem 3.1 with constant `L` gives Theorem 1.3 with `L` itself (rather than every
`L' > L`) is not settled: the discretization loses an arbitrarily small amount. Whether a
finite-class constant `L₀` of Theorem 1.3 on a fixed space transfers to infinite classes with
`L₀` itself is not settled either. The exact transfer through one finite class `F'` uses
`sup_{F'} Z ≥ sup_F Z` together with `E sup_{F'} Z ≤ E sup_F Z`, which forces the two suprema to
agree almost surely; it applies when the supremum is almost surely that of a finite class
(`positiveEmpiricalCover_of_factorsThrough` and `positiveEmpiricalCover_of_aeBounded` in the
companion file). In general, covers obtained for different finite classes would have to be
combined. For the constants proved in the library the question does not arise: every
`L > 1392` is obtained both for finite and for infinite classes. Exact transfers in special
cases (classes through a finite partition off a null set, and sample size `N = 1`), and the
general question, are treated in `EmpiricalProcess.Literature.ParkPhamExactTransfer`.
-/

open Finset

namespace EmpiricalProcess.ParkPham

open scoped NNReal ENNReal

section Discretization

open MeasureTheory Filter

variable {T : Type} [MeasurableSpace T]

/-- **The witness events of Section 3.2** (Park–Pham 2024, pp. 1310–1311, displays (40)–(45), in
the form of Bednorz–Martynek–Meller, Theorem 5.10). Let `φ : T → Ω` be measurable into a finite
set, `μ(k) = ν(φ⁻¹{k})` and `G` a finite family of multisets on `Ω` with
`∑_{g ∈ G} ∏_k (e N μ(k))^{g(k)} / g(k)! ≤ 1/2`. Then the samples `y` whose image multiset
`(φ(y_1), …, φ(y_N))` contains a member of `G` are covered by events `{Z_g ≥ t}` (`g ≥ 0`
measurable, `t > 0`) of total probability at most `1/2`.

Multisets meeting a cell of `μ`-measure zero are covered by the single pair `(1_{T₀}, 1/N)`,
`T₀` the union of the null cells, of probability `0`. -/
theorem empiricalEventCover_of_multisetCover {ν : Measure T} [IsProbabilityMeasure ν]
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {φ : T → Ω} (hφ : Measurable φ) {N : ℕ} (hN : 0 < N) {G : Finset (Ω → ℕ)}
    (hG : ∑ g ∈ G, multisetCost (Real.exp 1 * N) (fun k => (ν (φ ⁻¹' {k})).toReal) g ≤ 1 / 2) :
    EmpiricalEventCover ν N {y | ∃ g ∈ G, ∀ x, g x ≤ sampleCount (fun j => φ (y j)) x} := by
  classical
  set ν' := Measure.pi fun _ : Fin N => ν with hν'
  set μ : Ω → ℝ := fun k => (ν (φ ⁻¹' {k})).toReal with hμ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hμ0 : ∀ k, 0 ≤ μ k := fun k => ENNReal.toReal_nonneg
  have hμ1 : ∑ k, μ k = 1 := by
    simp only [hμ]
    rw [← ENNReal.toReal_sum fun k _ => measure_ne_top _ _,
      sum_measure_preimage_singleton _ fun k _ => hφ (measurableSet_singleton _)]
    simp
  have hcost0 : ∀ g, 0 ≤ multisetCost (Real.exp 1 * N) μ g :=
    multisetCost_nonneg (by positivity) hμ0
  have hG0 : ∀ g ∈ G, g ≠ 0 := by
    rintro g hg rfl
    have := single_le_sum (fun g _ => hcost0 g) hg
    rw [multisetCost_zero] at this
    linarith
  set G' := G.filter fun g => ∀ x, 0 < g x → 0 < μ x with hG'
  set gfun : Option {g // g ∈ G'} → T → ℝ≥0 := fun k => k.elim
    (fun y => if μ (φ y) = 0 then 1 else 0)
    (fun g y => (witnessFunction μ N g.1 (φ y)).toNNReal) with hgfun
  set tfun : Option {g // g ∈ G'} → ℝ := fun k => k.elim (1 / N)
    (fun g => witnessLevel μ N g.1 / N) with htfun
  have hevnone : ∀ y : Fin N → T, tfun none ≤ empZ N (gfun none) y ↔
      ∃ j, μ (φ (y j)) = 0 := by
    intro y
    simp only [htfun, hgfun, Option.elim, empZ]
    rw [show (1 : ℝ) / N = (N : ℝ)⁻¹ * 1 by ring, mul_le_mul_iff_of_pos_left (inv_pos.2 hN')]
    constructor
    · intro hs
      by_contra hne
      push Not at hne
      have : ∑ i, (((if μ (φ (y i)) = 0 then (1 : ℝ≥0) else 0) : ℝ≥0) : ℝ) = 0 :=
        sum_eq_zero fun i _ => by simp [hne i]
      linarith
    · rintro ⟨j, hj⟩
      have := single_le_sum (f := fun i => (((if μ (φ (y i)) = 0 then (1 : ℝ≥0) else 0) :
        ℝ≥0) : ℝ)) (fun i _ => by positivity) (mem_univ j)
      simpa [hj] using this
  have hevsome : ∀ (g : {g // g ∈ G'}) (y : Fin N → T),
      tfun (some g) ≤ empZ N (gfun (some g)) y ↔
        witnessLevel μ N g.1 ≤ ∑ j, witnessFunction μ N g.1 (φ (y j)) := by
    intro g y
    simp only [htfun, hgfun, Option.elim, empZ]
    rw [sum_congr rfl fun j _ => Real.coe_toNNReal _ (witnessFunction_nonneg hμ0 N g.1 _),
      div_eq_inv_mul]
    exact mul_le_mul_iff_of_pos_left (inv_pos.2 hN')
  refine ⟨Option {g // g ∈ G'}, inferInstance, gfun, tfun, fun k => ?_, fun k => ?_, ?_, ?_⟩
  · cases k with
    | none => exact (measurable_of_countable (fun k : Ω =>
        if μ k = 0 then (1 : ℝ≥0) else 0)).comp hφ
    | some g => exact (measurable_of_countable (fun k : Ω =>
        (witnessFunction μ N g.1 k).toNNReal)).comp hφ
  · cases k with
    | none => simp only [htfun, Option.elim]; positivity
    | some g =>
      simp only [htfun, Option.elim]
      refine div_pos ?_ hN'
      obtain ⟨x, hx⟩ : ∃ x, g.1 x ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hG0 g.1 (mem_filter.1 g.2).1 (funext hall)
      have hgx : 0 < g.1 x := Nat.pos_of_ne_zero hx
      have hμx : 0 < μ x := (mem_filter.1 g.2).2 x hgx
      have hwx : 0 < witnessFunction μ N g.1 x := by
        unfold witnessFunction
        refine Real.log_pos ?_
        have : 0 < (g.1 x : ℝ) / (N * μ x) := by
          have : (0 : ℝ) < g.1 x := by exact_mod_cast hgx
          positivity
        linarith
      unfold witnessLevel
      calc (0 : ℝ) < (g.1 x : ℝ) * witnessFunction μ N g.1 x := by
            have : (0 : ℝ) < g.1 x := by exact_mod_cast hgx
            positivity
        _ ≤ ∑ x, (g.1 x : ℝ) * witnessFunction μ N g.1 x :=
            single_le_sum (f := fun x => (g.1 x : ℝ) * witnessFunction μ N g.1 x)
              (fun x _ => mul_nonneg (Nat.cast_nonneg _) (witnessFunction_nonneg hμ0 N g.1 x))
              (mem_univ x)
  · intro y hy
    obtain ⟨g, hg, hgle⟩ := hy
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_cases hgG : ∀ x, 0 < g x → 0 < μ x
    · refine ⟨some ⟨g, mem_filter.2 ⟨hg, hgG⟩⟩, ?_⟩
      rw [hevsome]
      exact witnessLevel_le_of_le_sampleCount hμ0 hgle
    · refine ⟨none, ?_⟩
      rw [hevnone]
      push Not at hgG
      obtain ⟨x₀, hgx₀, hμx₀⟩ := hgG
      have hμ0' : μ x₀ = 0 := le_antisymm hμx₀ (hμ0 x₀)
      have hc := (hgx₀.trans_le (hgle x₀))
      unfold sampleCount at hc
      obtain ⟨j, hj⟩ := card_pos.1 hc
      have hj' := (mem_filter.1 hj).2
      simp only at hj'
      exact ⟨j, by rw [hj']; exact hμ0'⟩
  · have hπ : ∀ x : Fin N → Ω, ∏ j, (ν (φ ⁻¹' {x j})).toReal = ∏ j, μ (x j) := fun x => rfl
    have hnone : ν' {y | tfun none ≤ empZ N (gfun none) y} = 0 := by
      have hset : {y | tfun none ≤ empZ N (gfun none) y} =
          {y : Fin N → T | (fun j => φ (y j)) ∈ {x : Fin N → Ω | ∃ j, μ (x j) = 0}} := by
        ext y; simp only [Set.mem_ofPred_eq]; exact hevnone y
      rw [hset, hν', measure_pi_comp_mem ν hφ]
      rw [ENNReal.ofReal_eq_zero]
      refine (sum_eq_zero fun x _ => ?_).le
      split_ifs with hx
      · obtain ⟨j, hj⟩ := hx
        rw [hπ, prod_eq_zero (mem_univ j) hj, zero_mul]
      · rw [mul_zero]
    have hsome : ∀ g : {g // g ∈ G'}, ν' {y | tfun (some g) ≤ empZ N (gfun (some g)) y} ≤
        ENNReal.ofReal (multisetCost (Real.exp 1 * N) μ g.1) := by
      intro g
      have hset : {y | tfun (some g) ≤ empZ N (gfun (some g)) y} =
          {y : Fin N → T | (fun j => φ (y j)) ∈ {x : Fin N → Ω |
            witnessLevel μ N g.1 ≤ ∑ j, witnessFunction μ N g.1 (x j)}} := by
        ext y; simp only [Set.mem_ofPred_eq]; exact hevsome g y
      rw [hset, hν', measure_pi_comp_mem ν hφ]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hπ, Set.mem_ofPred_eq]
      exact sum_prod_witnessEvent_le hμ0 hμ1 hN (mem_filter.1 g.2).2
    rw [tsum_fintype, Fintype.sum_option, hnone, zero_add]
    calc ∑ g : {g // g ∈ G'}, ν' {y | tfun (some g) ≤ empZ N (gfun (some g)) y}
        ≤ ∑ g : {g // g ∈ G'}, ENNReal.ofReal (multisetCost (Real.exp 1 * N) μ g.1) :=
          sum_le_sum fun g _ => hsome g
      _ = ENNReal.ofReal (∑ g ∈ G', multisetCost (Real.exp 1 * N) μ g) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun g _ => hcost0 g]
          exact sum_coe_sort G' fun g => ENNReal.ofReal (multisetCost (Real.exp 1 * N) μ g)
      _ ≤ ENNReal.ofReal (1 / 2) := by
          refine ENNReal.ofReal_le_ofReal ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun g _ _ => hcost0 g).trans hG)
      _ = 1 / 2 := by
          rw [ENNReal.ofReal_div_of_pos two_pos]
          simp

/-- A sample functional `S : T^N → ℝ` is **uniformly approximable by finite-class suprema** off
null samples: for every `δ > 0` there are a finite class `F'` of bounded measurable functions
`T → ℝ≥0` and a measurable `ν`-null set `D ⊆ T` with `|S(y) - sup_{f ∈ F'} Z_f(y)| ≤ δ` for every
sample `y` with no coordinate in `D`. -/
def HasFiniteSupApprox (ν : Measure T) (N : ℕ) (S : (Fin N → T) → ℝ) : Prop :=
  ∀ δ > 0, ∃ F' : Finset (T → ℝ≥0), (∀ f ∈ F', Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) ∧
    ∃ D : Set T, MeasurableSet D ∧ ν D = 0 ∧ ∀ y : Fin N → T, (∀ i, y i ∉ D) →
      S y ≤ empSup N F' y + δ ∧ empSup N F' y ≤ S y + δ

/-- **Theorem 3.1 gives Theorem 1.3 with every larger constant, for any functional approximable
by finite-class suprema** (Park–Pham 2024, Section 3.2, pp. 1309–1311, run on infinite classes;
remark on p. 1295). Let `ν` be a probability on a measurable space `T`, `N ≥ 1`, and `S` a sample
functional with `HasFiniteSupApprox ν N S` and `E S > 0` (`S` is then integrable). If Theorem 3.1
holds with constant `L ≥ 0` (`MultisetSelectorCoverBound L`), then for every `L' > L` the event
`{S ≥ L' E S}` is covered by events `{Z_g ≥ t}` (`g ≥ 0` measurable, `t > 0`) of total
`ν^{⊗N}`-probability at most `1/2`.

The paper's Section 3.2 gives `2L` in place of `L'` (p. 1311). Here the approximation and the
discretization are both at scale `δ = min((L' - L) E / (L + 2), E / 4)`: off the null samples the
discretized supremum `D(y) = sup_λ ∑_j λ(φ(y_j))` satisfies `N (S - 2δ) ≤ D ≤ N (S + δ)`, hence
`N (E - 2δ) ≤ E D ≤ N (E + δ)`, and `S ≥ L' E` gives `D ≥ L E D`. -/
theorem empiricalEventCover_of_hasFiniteSupApprox {L L' : ℝ} (hL : 0 ≤ L) (hLL' : L < L')
    (h : MultisetSelectorCoverBound L) {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ}
    (hN : 0 < N) {S : (Fin N → T) → ℝ} (happ : HasFiniteSupApprox ν N S)
    (hE : 0 < ∫ y, S y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N {y | L' * ∫ y, S y ∂(Measure.pi fun _ : Fin N => ν) ≤ S y} := by
  classical
  set ν' := Measure.pi fun _ : Fin N => ν with hν'
  set E := ∫ y, S y ∂ν' with hEdef
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hS : Integrable S ν' := Integrable.of_integral_ne_zero hE.ne'
  set δ := min ((L' - L) * E / (L + 2)) (E / 4) with hδ
  have hδ0 : 0 < δ := lt_min (div_pos (mul_pos (by linarith) hE) (by linarith)) (by linarith)
  have hδ1 : (L + 2) * δ ≤ (L' - L) * E := by
    have := min_le_left ((L' - L) * E / (L + 2)) (E / 4)
    rw [← hδ, le_div_iff₀ (by linarith)] at this
    linarith
  have hδ2 : δ ≤ E / 4 := min_le_right _ _
  obtain ⟨F', hF', D, hDm, hD0, hgood⟩ := happ δ hδ0
  obtain ⟨Ω, _, _, _, _, φ, Λ, hφ, hR⟩ := exists_discretization N hN F' hF' hδ0
  set μ : Ω → ℝ := fun k => (ν (φ ⁻¹' {k})).toReal with hμ
  have hμ0 : ∀ k, 0 ≤ μ k := fun k => ENNReal.toReal_nonneg
  have hμ1 : ∑ k, μ k = 1 := by
    simp only [hμ]
    rw [← ENNReal.toReal_sum fun k _ => measure_ne_top _ _,
      sum_measure_preimage_singleton _ fun k _ => hφ (measurableSet_singleton _)]
    simp
  obtain ⟨hDint, hDeq⟩ := integrable_integral_pi_comp ν hφ (N := N)
    (fun x => (sampleSup Λ x : ℝ))
  set Ed := sampleSupMean μ N Λ with hEd
  have hEd_eq : Ed = ∫ y, (sampleSup Λ (fun j => φ (y j)) : ℝ) ∂ν' := by
    rw [hDeq, hEd, sampleSupMean]
  have hae : ∀ᵐ y ∂ν', ∀ i, y i ∉ D := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) (measure_pi_exists_mem_null (N := N) hD0)
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hy ⊢
    exact hy
  have hup : ∀ y : Fin N → T, (∀ i, y i ∉ D) →
      (sampleSup Λ (fun j => φ (y j)) : ℝ) ≤ N * (S y + δ) := fun y hy =>
    (hR y).1.trans (mul_le_mul_of_nonneg_left (hgood y hy).2 hN'.le)
  have hlow : ∀ y : Fin N → T, (∀ i, y i ∉ D) →
      N * S y - N * (2 * δ) ≤ (sampleSup Λ (fun j => φ (y j)) : ℝ) := by
    intro y hy
    have h1 := (hgood y hy).1
    have h2 := (hR y).2
    have h3 : (N : ℝ) * ((sampleSup Λ (fun j => φ (y j)) : ℝ) / N) =
        sampleSup Λ (fun j => φ (y j)) := by field_simp
    have h4 : (N : ℝ) * S y ≤ N * ((sampleSup Λ (fun j => φ (y j)) : ℝ) / N + 2 * δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hN'.le
    nlinarith
  have hEd_le : Ed ≤ N * (E + δ) := by
    have hint1 : Integrable (fun y => (N : ℝ) * (S y + δ)) ν' :=
      (hS.add (integrable_const δ)).const_mul _
    have := integral_mono_ae hDint hint1 (hae.mono fun y hy => hup y hy)
    rw [integral_const_mul, integral_add hS (integrable_const δ), integral_const] at this
    simp only [probReal_univ, one_smul] at this
    rw [hEd_eq]
    exact this
  have hEd_ge : N * (E - 2 * δ) ≤ Ed := by
    have hint2 : Integrable (fun y => (N : ℝ) * S y - N * (2 * δ)) ν' :=
      (hS.const_mul _).sub (integrable_const _)
    have := integral_mono_ae hint2 hDint (hae.mono fun y hy => hlow y hy)
    rw [integral_sub (hS.const_mul _) (integrable_const _), integral_const_mul,
      integral_const] at this
    simp only [probReal_univ, one_smul] at this
    rw [hEd_eq]
    linarith
  have hEdpos : 0 < Ed := by
    have : 0 < (N : ℝ) * (E - 2 * δ) := mul_pos hN' (by linarith)
    linarith
  obtain ⟨G, hGcov, hGcost⟩ := h Ω μ hμ0 hμ1 N hN Λ hEdpos
  refine (empiricalEventCover_of_multisetCover hφ hN hGcost).of_subset_union_null hN hDm hD0
    fun y hy hyD => ?_
  have hy' : L' * E ≤ S y := hy
  have h1 := hlow y hyD
  have h2 : L * Ed ≤ L * (N * (E + δ)) := mul_le_mul_of_nonneg_left hEd_le hL
  have h3 : (N : ℝ) * (L' * E) ≤ N * S y := mul_le_mul_of_nonneg_left hy' hN'.le
  have h4 : (N : ℝ) * ((L + 2) * δ) ≤ N * ((L' - L) * E) := mul_le_mul_of_nonneg_left hδ1 hN'.le
  exact hGcov (fun j => φ (y j)) (by linarith)

/-- A finite class of bounded measurable functions approximates its own supremum. -/
lemma hasFiniteSupApprox_empSup {ν : Measure T} {N : ℕ} {F : Finset (T → ℝ≥0)}
    (hF : ∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) :
    HasFiniteSupApprox ν N (empSup N F) :=
  fun δ hδ => ⟨F, hF, ∅, MeasurableSet.empty, measure_empty, fun _ _ =>
    ⟨by linarith, by linarith⟩⟩

/-- **Theorem 3.1 gives Theorem 1.3 with every larger constant** (Park–Pham 2024, Section 3.2,
pp. 1309–1311, where `2L` is obtained): if Theorem 3.1 holds with constant `L ≥ 0`, then for
every `L' > L`, every probability `ν` on a measurable space and every `N ≥ 1`, Theorem 1.3 holds
for finite classes with constant `L'`. -/
theorem finiteClassCoverBound_of_multisetSelectorCoverBound_of_lt {L L' : ℝ} (hL : 0 ≤ L)
    (hLL' : L < L') (h : MultisetSelectorCoverBound L) (ν : Measure T) [IsProbabilityMeasure ν]
    {N : ℕ} (hN : 0 < N) : FiniteClassCoverBound ν N L' :=
  fun _ hF hE => empiricalEventCover_of_hasFiniteSupApprox hL hLL' h hN
    (hasFiniteSupApprox_empSup hF) hE

/-- **Theorem 1.3** (Park–Pham 2024, p. 1295) for finite classes with every constant `L > 1392`,
on any measurable space (Theorem 3.1 holds with every constant above `1392`). -/
theorem finiteClassCoverBound_of_1392_lt {L : ℝ} (hL : 1392 < L) (ν : Measure T)
    [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) : FiniteClassCoverBound ν N L :=
  finiteClassCoverBound_of_multisetSelectorCoverBound_of_lt (L := (1392 + L) / 2) (by linarith)
    (by linarith) (multisetSelectorCoverBound_of_multisetFamilyCoverBound
      (multisetFamilyCoverBound_of_lt (by linarith))) ν hN

/-- **Theorem 1.3** of Park–Pham (2024, p. 1295) with every constant `L > 1392`, in the form
`PositiveEmpiricalCoverBound` (Polish sample spaces). -/
theorem positiveEmpiricalCoverBound_of_1392_lt {L : ℝ} (hL : 1392 < L) :
    PositiveEmpiricalCoverBound L :=
  fun _ _ _ _ _ ν _ _ hN F hF hE => finiteClassCoverBound_of_1392_lt hL ν hN F hF hE

/-- A class with uniform nets approximates its supremum by the suprema over its nets. -/
lemma hasFiniteSupApprox_of_hasUniformNets {ν : Measure T} {N : ℕ} (hN : 0 < N)
    {F : Set (T → ℝ≥0)} (hF : ∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C)
    (hnet : HasUniformNets F) : HasFiniteSupApprox ν N (empSupSet N F) := by
  obtain ⟨C, hC⟩ := hnet.exists_bound fun f hf => (hF f hf).2
  intro δ hδ
  obtain ⟨F', hsub, hF'⟩ := hnet δ hδ
  refine ⟨F', fun f hf => hF f (hsub hf), ∅, MeasurableSet.empty, measure_empty,
    fun y _ => ?_⟩
  have hb := empSup_le_empSupSet_le hN hC hsub hδ.le hF' y
  exact ⟨hb.2, by linarith [hb.1]⟩

/-- **Theorem 1.3 for totally bounded classes with the finite-class constants** (Park–Pham 2024,
remark on p. 1295, with Section 3.2 run on the infinite class). Let `ν` be a probability on a
measurable space `T`, `N ≥ 1`, and `F` a class of bounded measurable functions `T → ℝ≥0`,
totally bounded for the everywhere-sup distance (`HasUniformNets F`), with
`E = E sup_{f ∈ F} Z_f > 0`. If Theorem 3.1 holds with constant `L ≥ 0`, then for every `L' > L`
the event `{sup_{f ∈ F} Z_f ≥ L' E}` is covered by events `{Z_g ≥ t}` of total probability at
most `1/2`: the same constants as for finite classes
(`finiteClassCoverBound_of_multisetSelectorCoverBound_of_lt`). -/
theorem positiveEmpiricalCover_hasUniformNets_of_multisetSelectorCoverBound {L L' : ℝ}
    (hL : 0 ≤ L) (hLL' : L < L') (h : MultisetSelectorCoverBound L) {ν : Measure T}
    [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) {F : Set (T → ℝ≥0)}
    (hF : ∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) (hnet : HasUniformNets F)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N
      {y | L' * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y} :=
  empiricalEventCover_of_hasFiniteSupApprox hL hLL' h hN
    (hasFiniteSupApprox_of_hasUniformNets hN hF hnet) hE

/-- **Theorem 1.3** (Park–Pham 2024, p. 1295 and the remark there) for classes totally bounded
for the everywhere-sup distance, with every constant `L > 1392`, on any measurable space. -/
theorem positiveEmpiricalCover_hasUniformNets_of_1392_lt {L : ℝ} (hL : 1392 < L)
    {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) {F : Set (T → ℝ≥0)}
    (hF : ∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) (hnet : HasUniformNets F)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N
      {y | L * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y} :=
  positiveEmpiricalCover_hasUniformNets_of_multisetSelectorCoverBound (L := (1392 + L) / 2)
    (by linarith) (by linarith) (multisetSelectorCoverBound_of_multisetFamilyCoverBound
      (multisetFamilyCoverBound_of_lt (by linarith))) hN hF hnet hE

/-- A countable class of measurable functions with essential-sup nets approximates its supremum
off the samples meeting a null set: the countably many exceptional null sets of the net
inequalities have a null union. -/
lemma hasFiniteSupApprox_of_hasEssNets {ν : Measure T} {N : ℕ} (hN : 0 < N)
    {F : Set (T → ℝ≥0)} (hFc : F.Countable) (hFm : ∀ f ∈ F, Measurable f)
    (hnet : HasEssNets ν F) : HasFiniteSupApprox ν N (empSupSet N F) := by
  classical
  intro δ hδ0
  obtain ⟨F', hF'b, hup, hdown⟩ := hnet δ hδ0
  have : Countable F := hFc.to_subtype
  choose fu hfuF' hfuae using fun f : F => hup f.1 f.2
  choose fd hfdF hfdae using fun f' : F' => hdown f'.1 f'.2
  set D : Set T := (⋃ f : F, {x | (fu f x : ℝ) + δ < f.1 x}) ∪
    ⋃ f' : F', {x | (fd f' x : ℝ) + δ < f'.1 x} with hD
  have hDm : MeasurableSet D := by
    refine (MeasurableSet.iUnion fun f => ?_).union (MeasurableSet.iUnion fun f' => ?_)
    · exact measurableSet_lt
        ((measurable_coe_nnreal_real.comp (hF'b _ (hfuF' f)).1).add_const δ)
        (measurable_coe_nnreal_real.comp (hFm f.1 f.2))
    · exact measurableSet_lt
        ((measurable_coe_nnreal_real.comp (hFm _ (hfdF f'))).add_const δ)
        (measurable_coe_nnreal_real.comp (hF'b f'.1 f'.2).1)
  have hD0 : ν D = 0 := by
    refine measure_union_null (measure_iUnion_null fun f => ?_) (measure_iUnion_null fun f' => ?_)
    · exact measure_mono_null (fun x hx => not_le.2 hx) (ae_iff.1 (hfuae f))
    · exact measure_mono_null (fun x hx => not_le.2 hx) (ae_iff.1 (hfdae f'))
  refine ⟨F', hF'b, D, hDm, hD0, fun y hy => ?_⟩
  have hu : ∀ f : F, empZ N f.1 y ≤ empSup N F' y + δ := by
    intro f
    refine (empZ_le_empZ_add_of_forall hN (f' := fu f) (δ := δ) fun i => ?_).trans ?_
    · have : y i ∉ {x | (fu f x : ℝ) + δ < f.1 x} := fun h =>
        hy i (Or.inl (Set.mem_iUnion.2 ⟨f, h⟩))
      exact not_lt.1 this
    · gcongr; exact empZ_le_empSup (hfuF' f) y
  have hbdd : BddAbove (Set.range fun f : F => empZ N f.1 y) :=
    ⟨empSup N F' y + δ, by rintro _ ⟨f, rfl⟩; exact hu f⟩
  refine ⟨Real.iSup_le hu ?_, ?_⟩
  · have : 0 ≤ empSup N F' y := by unfold empSup; exact NNReal.coe_nonneg _
    linarith
  · refine empSup_le_of_forall (by linarith [empSupSet_nonneg N F y]) fun f' hf' => ?_
    refine (empZ_le_empZ_add_of_forall hN (f' := fd ⟨f', hf'⟩) (δ := δ) fun i => ?_).trans ?_
    · have : y i ∉ {x | (fd ⟨f', hf'⟩ x : ℝ) + δ < f' x} := fun h =>
        hy i (Or.inr (Set.mem_iUnion.2 ⟨⟨f', hf'⟩, h⟩))
      exact not_lt.1 this
    · gcongr
      exact le_ciSup (f := fun f : F => empZ N f.1 y) hbdd ⟨_, hfdF ⟨f', hf'⟩⟩

/-- **Theorem 1.3 for countable classes totally bounded in `L^∞(ν)`, with the finite-class
constants** (Park–Pham 2024, remark on p. 1295, with the paper's essential-sup norm). Let `ν` be
a probability on a measurable space `T`, `N ≥ 1`, and `F` a countable class of measurable
functions `T → ℝ≥0` with finite essential-sup nets (`HasEssNets ν F`) and
`E = E sup_{f ∈ F} Z_f > 0`. If Theorem 3.1 holds with constant `L ≥ 0`, then for every `L' > L`
the event `{sup_{f ∈ F} Z_f ≥ L' E}` is covered by events `{Z_g ≥ t}` of total probability at
most `1/2`. `sup_F Z_f` is the real supremum `empSupSet` (`0` where the family is unbounded,
which happens only on samples meeting a null set, all of which the cover contains). -/
theorem positiveEmpiricalCover_hasEssNets_of_multisetSelectorCoverBound {L L' : ℝ}
    (hL : 0 ≤ L) (hLL' : L < L') (h : MultisetSelectorCoverBound L) {ν : Measure T}
    [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) {F : Set (T → ℝ≥0)} (hFc : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) (hnet : HasEssNets ν F)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N
      {y | L' * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y} :=
  empiricalEventCover_of_hasFiniteSupApprox hL hLL' h hN
    (hasFiniteSupApprox_of_hasEssNets hN hFc hFm hnet) hE

/-- **Theorem 1.3** (Park–Pham 2024, p. 1295 and the remark there) for countable classes totally
bounded in the `ν`-essential-sup norm, with every constant `L > 1392`. -/
theorem positiveEmpiricalCover_hasEssNets_of_1392_lt {L : ℝ} (hL : 1392 < L)
    {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) {F : Set (T → ℝ≥0)}
    (hFc : F.Countable) (hFm : ∀ f ∈ F, Measurable f) (hnet : HasEssNets ν F)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N
      {y | L * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y} :=
  positiveEmpiricalCover_hasEssNets_of_multisetSelectorCoverBound (L := (1392 + L) / 2)
    (by linarith) (by linarith) (multisetSelectorCoverBound_of_multisetFamilyCoverBound
      (multisetFamilyCoverBound_of_lt (by linarith))) hN hFc hFm hnet hE

end Discretization

/-! ### Non-vacuity: an infinite class on `[0, 1]` -/

section Examples

open MeasureTheory Filter

/-- The ramp functions `f_n(x) = 1 + n x / (n + 1)` on `[0, 1]`. -/
noncomputable def exRampFn (n : ℕ) : unitInterval → ℝ≥0 :=
  fun x => 1 + ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) * Real.toNNReal (x : ℝ)

/-- The countably infinite class `{f_n : n ∈ ℕ}`; its supremum `1 + x` is not attained at
any `x > 0`. -/
noncomputable def exRampClass : Set (unitInterval → ℝ≥0) := Set.range exRampFn

lemma coe_exRampFn (n : ℕ) (x : unitInterval) :
    (exRampFn n x : ℝ) = 1 + (n : ℝ) / ((n : ℝ) + 1) * x := by
  simp [exRampFn, Real.coe_toNNReal _ x.2.1]

private lemma natCast_div_succ (n : ℕ) : (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by
  field_simp
  ring

lemma measurable_exRampFn (n : ℕ) : Measurable (exRampFn n) :=
  measurable_const.add (measurable_const.mul measurable_subtypeVal.real_toNNReal)

lemma exRampFn_le_two (n : ℕ) (x : unitInterval) : exRampFn n x ≤ 2 := by
  rw [← NNReal.coe_le_coe, coe_exRampFn, natCast_div_succ]
  have h1 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hx0 : (0 : ℝ) ≤ x := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  push_cast
  nlinarith

lemma exRampClass_infinite : exRampClass.Infinite := by
  refine Set.infinite_range_of_injective fun n m hnm => ?_
  have h := congrArg (fun f => ((f 1 : ℝ≥0) : ℝ)) hnm
  simp only [coe_exRampFn, Set.Icc.coe_one, mul_one, add_right_inj] at h
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hm : (0 : ℝ) < m + 1 := by positivity
  rw [div_eq_div_iff hn.ne' hm.ne'] at h
  have : (n : ℝ) = m := by linarith
  exact_mod_cast this

lemma hasUniformNets_exRampClass : HasUniformNets exRampClass := by
  classical
  intro δ hδ
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  refine ⟨(range (M + 1)).image exRampFn, ?_, ?_⟩
  · intro f hf
    obtain ⟨n, -, rfl⟩ := mem_image.1 hf
    exact ⟨n, rfl⟩
  · rintro _ ⟨n, rfl⟩
    by_cases hn : n ≤ M
    · exact ⟨exRampFn n, mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_of_le hn)),
        fun x => by simp [hδ.le]⟩
    · refine ⟨exRampFn M, mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_self M)), fun x => ?_⟩
      push Not at hn
      rw [coe_exRampFn, coe_exRampFn, natCast_div_succ, natCast_div_succ]
      have hnM : (M : ℝ) + 1 ≤ n + 1 := by
        have : (M : ℝ) ≤ n := by exact_mod_cast hn.le
        linarith
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hnM
      have h2 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      have hx0 : (0 : ℝ) ≤ x := x.2.1
      have hx1 : (x : ℝ) ≤ 1 := x.2.2
      rw [abs_le]
      constructor <;> nlinarith

lemma exRampClass_bounded : ∀ f ∈ exRampClass, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C := by
  rintro _ ⟨n, rfl⟩
  exact ⟨measurable_exRampFn n, 2, exRampFn_le_two n⟩

lemma one_le_empSupSet_exRampClass {N : ℕ} (hN : 0 < N) (y : Fin N → unitInterval) :
    1 ≤ empSupSet N exRampClass y := by
  have h0 : exRampFn 0 = 1 := by
    funext x
    simp [exRampFn]
  have hbdd : BddAbove (Set.range fun f : exRampClass => empZ N f.1 y) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨⟨f, n, rfl⟩, rfl⟩
    exact_mod_cast empZ_le_of_le (exRampFn_le_two n) y
  have h1 : empZ N (exRampFn 0) y = 1 := by
    rw [h0]
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp [empZ, hN']
  calc (1 : ℝ) = empZ N (exRampFn 0) y := h1.symm
    _ ≤ empSupSet N exRampClass y :=
        le_ciSup (f := fun f : exRampClass => empZ N f.1 y) hbdd ⟨exRampFn 0, 0, rfl⟩

lemma one_le_integral_empSupSet_exRampClass {N : ℕ} (hN : 0 < N) :
    1 ≤ ∫ y, empSupSet N exRampClass y
      ∂(Measure.pi fun _ : Fin N => (volume : Measure unitInterval)) := by
  have hint := integrable_empSupSet (ν := (volume : Measure unitInterval)) hN
    (fun f hf => (exRampClass_bounded f hf).1) (C := 2)
    (by rintro _ ⟨n, rfl⟩ x; exact exRampFn_le_two n x) hasUniformNets_exRampClass
  have := integral_mono (integrable_const (1 : ℝ)) hint (one_le_empSupSet_exRampClass hN)
  simpa using this

/-- **Non-vacuity, uniform nets**: for the infinite class `{x ↦ 1 + n x / (n + 1)}` on `[0, 1]`
with Lebesgue measure and every `N ≥ 1`, the conclusion of Theorem 1.3 with `L = 1393`. This only
discharges the hypotheses: `sup Z ≤ 2 < 1393 ≤ 1393 E`, so the large event is empty
(`exStepClass_cover_example` has a large event of positive probability). -/
theorem exRampClass_cover_example {N : ℕ} (hN : 0 < N) :
    EmpiricalEventCover (volume : Measure unitInterval) N
      {y | 1393 * ∫ y, empSupSet N exRampClass y
          ∂(Measure.pi fun _ : Fin N => (volume : Measure unitInterval)) ≤
        empSupSet N exRampClass y} :=
  positiveEmpiricalCover_hasUniformNets_of_1392_lt (by norm_num) hN exRampClass_bounded
    hasUniformNets_exRampClass
    (lt_of_lt_of_le one_pos (one_le_integral_empSupSet_exRampClass hN))

/-- **Non-vacuity, essential-sup nets of a countable class**: the same infinite class through
`positiveEmpiricalCover_hasEssNets_of_1392_lt`, with `L = 1393` (again with an empty large
event). -/
theorem exRampClass_essCover_example {N : ℕ} (hN : 0 < N) :
    EmpiricalEventCover (volume : Measure unitInterval) N
      {y | 1393 * ∫ y, empSupSet N exRampClass y
          ∂(Measure.pi fun _ : Fin N => (volume : Measure unitInterval)) ≤
        empSupSet N exRampClass y} :=
  positiveEmpiricalCover_hasEssNets_of_1392_lt (by norm_num) hN (Set.countable_range _)
    (fun f hf => (exRampClass_bounded f hf).1)
    (hasUniformNets_exRampClass.hasEssNets exRampClass_bounded _)
    (lt_of_lt_of_le one_pos (one_le_integral_empSupSet_exRampClass hN))

/-! ### Non-vacuity with a non-empty large event: steps on `[0, 1/2000]`, `N = 1` -/

/-- The point `1/2000` of `[0, 1]`. -/
noncomputable def exStepPt : unitInterval := ⟨1 / 2000, by norm_num, by norm_num⟩

lemma coe_exStepPt : (exStepPt : ℝ) = 1 / 2000 := rfl

/-- The steps `f_n = (1 + n / (n + 1)) 1_{[0, 1/2000]}` on `[0, 1]`. -/
noncomputable def exStepFn (n : ℕ) : unitInterval → ℝ≥0 :=
  (Set.Iic exStepPt).indicator fun _ => 1 + (n : ℝ≥0) / ((n : ℝ≥0) + 1)

/-- The countably infinite class `{f_n : n ∈ ℕ}`; its supremum `2 · 1_{[0, 1/2000]}` is not
attained on `[0, 1/2000]`. -/
noncomputable def exStepClass : Set (unitInterval → ℝ≥0) := Set.range exStepFn

lemma coe_exStepFn_of_mem (n : ℕ) {x : unitInterval} (hx : x ∈ Set.Iic exStepPt) :
    (exStepFn n x : ℝ) = 1 + (n : ℝ) / ((n : ℝ) + 1) := by
  simp [exStepFn, Set.indicator_of_mem hx]

lemma exStepFn_of_notMem (n : ℕ) {x : unitInterval} (hx : x ∉ Set.Iic exStepPt) :
    exStepFn n x = 0 := by
  simp [exStepFn, Set.indicator_of_notMem hx]

lemma exStepFn_le_two (n : ℕ) (x : unitInterval) : exStepFn n x ≤ 2 := by
  by_cases hx : x ∈ Set.Iic exStepPt
  · rw [← NNReal.coe_le_coe, coe_exStepFn_of_mem n hx, natCast_div_succ]
    have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    push_cast
    linarith
  · rw [exStepFn_of_notMem n hx]
    exact zero_le

lemma exStepClass_bounded : ∀ f ∈ exStepClass, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C := by
  rintro _ ⟨n, rfl⟩
  exact ⟨measurable_const.indicator measurableSet_Iic, 2, exStepFn_le_two n⟩

lemma exStepClass_infinite : exStepClass.Infinite := by
  refine Set.infinite_range_of_injective fun n m hnm => ?_
  have h := congrArg (fun f => ((f exStepPt : ℝ≥0) : ℝ)) hnm
  have hmem : exStepPt ∈ Set.Iic exStepPt := Set.mem_Iic.2 le_rfl
  simp only [coe_exStepFn_of_mem _ hmem, add_right_inj] at h
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hm : (0 : ℝ) < m + 1 := by positivity
  rw [div_eq_div_iff hn.ne' hm.ne'] at h
  have : (n : ℝ) = m := by linarith
  exact_mod_cast this

lemma hasUniformNets_exStepClass : HasUniformNets exStepClass := by
  classical
  intro δ hδ
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  refine ⟨(range (M + 1)).image exStepFn, ?_, ?_⟩
  · intro f hf
    obtain ⟨n, -, rfl⟩ := mem_image.1 hf
    exact ⟨n, rfl⟩
  · rintro _ ⟨n, rfl⟩
    by_cases hn : n ≤ M
    · exact ⟨exStepFn n, mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_of_le hn)),
        fun x => by simp [hδ.le]⟩
    · refine ⟨exStepFn M, mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_self M)), fun x => ?_⟩
      push Not at hn
      by_cases hx : x ∈ Set.Iic exStepPt
      · rw [coe_exStepFn_of_mem n hx, coe_exStepFn_of_mem M hx, natCast_div_succ,
          natCast_div_succ]
        have hnM : (M : ℝ) + 1 ≤ n + 1 := by
          have : (M : ℝ) ≤ n := by exact_mod_cast hn.le
          linarith
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hnM
        have h2 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
        rw [abs_le]
        constructor <;> linarith
      · simp [exStepFn_of_notMem _ hx, hδ.le]

private lemma empZ_one_eq {T : Type*} (g : T → ℝ≥0) (y : Fin 1 → T) :
    empZ 1 g y = g (y 0) := by
  simp [empZ]

lemma empSupSet_exStepClass_le (y : Fin 1 → unitInterval) :
    empSupSet 1 exStepClass y ≤ (Set.Iic exStepPt).indicator (fun _ => (2 : ℝ)) (y 0) := by
  refine Real.iSup_le (fun f => ?_) (Set.indicator_nonneg (fun _ _ => by norm_num) _)
  obtain ⟨_, n, rfl⟩ := f
  show empZ 1 (exStepFn n) y ≤ _
  rw [empZ_one_eq]
  by_cases hx : y 0 ∈ Set.Iic exStepPt
  · rw [Set.indicator_of_mem hx]
    exact_mod_cast exStepFn_le_two n (y 0)
  · rw [Set.indicator_of_notMem hx, exStepFn_of_notMem n hx]
    simp

lemma indicator_le_empSupSet_exStepClass (y : Fin 1 → unitInterval) :
    (Set.Iic exStepPt).indicator (fun _ => (3 / 2 : ℝ)) (y 0) ≤ empSupSet 1 exStepClass y := by
  by_cases hx : y 0 ∈ Set.Iic exStepPt
  · rw [Set.indicator_of_mem hx]
    have hbdd : BddAbove (Set.range fun f : exStepClass => empZ 1 f.1 y) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨⟨f, n, rfl⟩, rfl⟩
      exact_mod_cast empZ_le_of_le (exStepFn_le_two n) y
    have h1 : empZ 1 (exStepFn 1) y = 3 / 2 := by
      rw [empZ_one_eq, coe_exStepFn_of_mem 1 hx]
      norm_num
    calc (3 / 2 : ℝ) = empZ 1 (exStepFn 1) y := h1.symm
      _ ≤ empSupSet 1 exStepClass y :=
          le_ciSup (f := fun f : exStepClass => empZ 1 f.1 y) hbdd ⟨exStepFn 1, 1, rfl⟩
  · rw [Set.indicator_of_notMem hx]
    exact empSupSet_nonneg 1 exStepClass y

lemma integral_indicator_exStepPt (c : ℝ) :
    ∫ y, (Set.Iic exStepPt).indicator (fun _ => c) (y 0)
        ∂(Measure.pi fun _ : Fin 1 => (volume : Measure unitInterval)) = c / 2000 := by
  rw [integral_comp_eval (μ := fun _ : Fin 1 => (volume : Measure unitInterval))
    ((stronglyMeasurable_const.indicator measurableSet_Iic).aestronglyMeasurable),
    integral_indicator_const _ measurableSet_Iic, measureReal_def, unitInterval.volume_Iic,
    coe_exStepPt, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  ring

lemma integral_empSupSet_exStepClass_bounds :
    3 / 4000 ≤ ∫ y, empSupSet 1 exStepClass y
        ∂(Measure.pi fun _ : Fin 1 => (volume : Measure unitInterval)) ∧
      ∫ y, empSupSet 1 exStepClass y
        ∂(Measure.pi fun _ : Fin 1 => (volume : Measure unitInterval)) ≤ 1 / 1000 := by
  have hint := integrable_empSupSet (ν := (volume : Measure unitInterval)) one_pos
    (fun f hf => (exStepClass_bounded f hf).1) (C := 2)
    (by rintro _ ⟨n, rfl⟩ x; exact exStepFn_le_two n x) hasUniformNets_exStepClass
  have hI : ∀ c : ℝ, c ≠ 0 → Integrable (fun y : Fin 1 → unitInterval =>
      (Set.Iic exStepPt).indicator (fun _ => c) (y 0))
      (Measure.pi fun _ : Fin 1 => (volume : Measure unitInterval)) := fun c hc =>
    Integrable.of_integral_ne_zero (by
      rw [integral_indicator_exStepPt]; exact div_ne_zero hc (by norm_num))
  constructor
  · have := integral_mono (hI _ (by norm_num)) hint indicator_le_empSupSet_exStepClass
    rw [integral_indicator_exStepPt] at this
    linarith
  · have := integral_mono hint (hI _ (by norm_num)) empSupSet_exStepClass_le
    rw [integral_indicator_exStepPt] at this
    linarith

/-- The samples with `Y_1 ≤ 1/2000` lie in the large event `{sup Z ≥ 1393 E}`. -/
lemma subset_largeEvent_exStepClass :
    {y : Fin 1 → unitInterval | y 0 ∈ Set.Iic exStepPt} ⊆
      {y | 1393 * ∫ y, empSupSet 1 exStepClass y
          ∂(Measure.pi fun _ : Fin 1 => (volume : Measure unitInterval)) ≤
        empSupSet 1 exStepClass y} := by
  intro y hy
  have h1 := indicator_le_empSupSet_exStepClass y
  rw [Set.indicator_of_mem (show y 0 ∈ Set.Iic exStepPt from hy)] at h1
  have h2 := integral_empSupSet_exStepClass_bounds.2
  rw [Set.mem_ofPred_eq]
  linarith

/-- **The large event of the step example has positive probability**: at least `1/2000`. -/
theorem exStepClass_event_measure :
    ENNReal.ofReal (1 / 2000) ≤ (Measure.pi fun _ : Fin 1 => (volume : Measure unitInterval))
      {y | 1393 * ∫ y, empSupSet 1 exStepClass y
          ∂(Measure.pi fun _ : Fin 1 => (volume : Measure unitInterval)) ≤
        empSupSet 1 exStepClass y} := by
  refine le_trans (le_of_eq ?_) (measure_mono subset_largeEvent_exStepClass)
  have h := (measurePreserving_eval (fun _ : Fin 1 => (volume : Measure unitInterval)) 0)
    |>.measure_preimage (s := Set.Iic exStepPt) measurableSet_Iic.nullMeasurableSet
  rw [show {y : Fin 1 → unitInterval | y 0 ∈ Set.Iic exStepPt} =
    Function.eval 0 ⁻¹' Set.Iic exStepPt from rfl, h, unitInterval.volume_Iic, coe_exStepPt]

/-- **Non-vacuity with a non-empty large event, uniform nets**: for the infinite class of steps
`(1 + n / (n + 1)) 1_{[0, 1/2000]}` on `[0, 1]` with Lebesgue measure and `N = 1`, Theorem 1.3
holds with `L = 1393`. Here `3/4000 ≤ E ≤ 1/1000` and the large event contains
`{Y_1 ≤ 1/2000}`, of probability `1/2000` (`exStepClass_event_measure`). -/
theorem exStepClass_cover_example :
    EmpiricalEventCover (volume : Measure unitInterval) 1
      {y | 1393 * ∫ y, empSupSet 1 exStepClass y
          ∂(Measure.pi fun _ : Fin 1 => (volume : Measure unitInterval)) ≤
        empSupSet 1 exStepClass y} :=
  positiveEmpiricalCover_hasUniformNets_of_1392_lt (by norm_num) one_pos exStepClass_bounded
    hasUniformNets_exStepClass
    (lt_of_lt_of_le (by norm_num) integral_empSupSet_exStepClass_bounds.1)

/-- **Non-vacuity with a non-empty large event, essential-sup nets**: the step class through
`positiveEmpiricalCover_hasEssNets_of_1392_lt`, with `L = 1393` and `N = 1`. -/
theorem exStepClass_essCover_example :
    EmpiricalEventCover (volume : Measure unitInterval) 1
      {y | 1393 * ∫ y, empSupSet 1 exStepClass y
          ∂(Measure.pi fun _ : Fin 1 => (volume : Measure unitInterval)) ≤
        empSupSet 1 exStepClass y} :=
  positiveEmpiricalCover_hasEssNets_of_1392_lt (by norm_num) one_pos (Set.countable_range _)
    (fun f hf => (exStepClass_bounded f hf).1)
    (hasUniformNets_exStepClass.hasEssNets exStepClass_bounded _)
    (lt_of_lt_of_le (by norm_num) integral_empSupSet_exStepClass_bounds.1)

end Examples

end EmpiricalProcess.ParkPham
