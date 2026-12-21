/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ParkPhamDiscretization
import Mathlib.Analysis.Real.Cardinality

/-!
# Park and Pham (2024): Theorem 1.3 with exact constants, and classes with null-set nets

J. Park and H. T. Pham, *On a conjecture of Talagrand on selector processes and a consequence on
positive empirical processes*, Ann. of Math. (2) 199 (2024), 1293–1321. Notation and the
predicates `MultisetSelectorCoverBound` (Theorem 3.1, p. 1308), `EmpiricalEventCover` and
`FiniteClassCoverBound` (the conclusion of Theorem 1.3, p. 1295, on a fixed space),
`HasUniformNets`, `HasEssNets` and `HasFiniteSupApprox` are those of the companion modules
`EmpiricalProcess.Literature.ParkPhamCover`, `EmpiricalProcess.Literature.ParkPhamInfinite`,
`EmpiricalProcess.Literature.ParkPhamInfiniteClasses` and
`EmpiricalProcess.Literature.ParkPhamDiscretization`.

The remark after Theorem 1.3 (p. 1295) extends the theorem to infinite classes, for example
totally bounded subsets of `L^∞(T)`. Theorem 1.3 is deduced from Theorem 3.1 in Section 3.2
(pp. 1309–1311) by discretization. This file asks when the constant is transferred *exactly*:
from Theorem 3.1 with constant `L` to Theorem 1.3 with the same `L`, and from Theorem 1.3 for
finite classes on a fixed space `(T, ν, N)` with constant `L₀` to infinite classes with the same
`L₀`.

## Main results

Exact constants.

* `positiveEmpiricalCover_of_aeFactorsThrough_of_multisetSelectorCoverBound`: if Theorem 3.1
  holds with constant `L`, then Theorem 1.3 holds with the same `L` for every class (of any
  cardinality, members not individually assumed measurable) whose members are, off one `ν`-null
  set, functions of a measurable map `π : T → Ω` into a finite set and bounded by a common
  constant. No discretization is needed.
* `positiveEmpiricalCover_of_aeFactorsThrough`: the same with a fixed-space finite-class
  constant `L₀`; this extends the everywhere-factorization case to factorization off a null set.
* Sample size `N = 1`: `two_mul_exp_one_le_of_multisetSelectorCoverBound` (every constant of
  Theorem 3.1 is at least `2e`), `empiricalEventCover_one_of_two_le` (Markov: for `N = 1` the
  event `{S ≥ L E S}` has a cover for every `L ≥ 2` and every nonnegative `S` with
  `0 < E S`), hence `empiricalEventCover_one_of_multisetSelectorCoverBound` (Theorem 3.1 with
  `L` gives Theorem 1.3 with `L` itself, for every class, at `N = 1`); and
  `empiricalEventCover_one_of_finiteClassCoverBound` (a fixed-space finite-class constant `L₀`
  transfers with `L₀` itself to every functional approximable by finite-class suprema, at
  `N = 1`; for `N = 1` such a functional is itself the supremum of one bounded measurable
  function off a null set). At `N = 1` Markov's inequality already gives every `L ≥ 2`, so these
  `N = 1` results add content only for constants `L < 2`; in particular the `N = 1` exact
  transfer from Theorem 3.1 is a consequence of Markov's inequality and `L_{3.1} ≥ 2e`.

Infinite classes with every larger constant, under weaker hypotheses.

* `HasNullNets ν F`: for every `δ > 0` a finite class `F'` of bounded measurable functions and
  one `ν`-null set off which every member of `F` is below some member of `F'` up to `δ` and every
  member of `F'` is below some member of `F` up to `δ` (two-way `δ`-domination). This is weaker
  than total boundedness in the supremum distance off one null set, which implies it. It follows,
  for classes of bounded measurable functions, from everywhere-sup nets
  (`HasUniformNets.hasNullNets`) and, for countable classes, from essential-sup nets
  (`HasEssNets.hasNullNets`). The members of `F` need not be measurable and `F` may be
  uncountable (`HasNullNets.hasFiniteSupApprox`).
* `empiricalEventCover_of_hasFiniteSupApprox_of_finiteClassCoverBound`: a fixed-space
  finite-class constant `L₀ ≥ 0` gives every `L > L₀` for every functional approximable by
  finite-class suprema (generalizing `positiveEmpiricalCover_of_hasEssNets` of the companion
  module, which needs a countable class of measurable functions); hence
  `forall_lt_finiteClassCoverBound_iff`: for `L ≥ 0`, Theorem 1.3 holds on `(T, ν, N)` with
  every constant above `L` for finite classes if and only if it does for all approximable
  functionals (the valid constants above any `L ≥ 0` have the same infimum).
* `positiveEmpiricalCover_hasNullNets_of_finiteClassCoverBound`,
  `positiveEmpiricalCover_hasNullNets_of_multisetSelectorCoverBound` and
  `positiveEmpiricalCover_hasNullNets_of_1392_lt` (Theorem 1.3 for classes with null-set nets,
  every `L > 1392`).
* `not_finiteClassCoverBound_of_nonpos`: no constant `L ≤ 0` is valid for finite classes (a
  countable cover of the whole sample space has total probability at least `1`). The cover
  predicate indexes the pairs by a countable type; the covers constructed here from Theorem 3.1
  are indexed by finite types.
* Non-vacuity on `Fin 3` with masses `1/4096`, `4095/4096`, `0`, `N = 1` and `N = 2`, for the
  uncountable class `{1_{0} + e^r 1_{2} : r ∈ ℝ}`, which has neither uniform nets nor (being
  uncountable) the countable essential-sup hypothesis, and whose large events contain a sample of
  positive probability: `exExpNullClass_example`, `exExpNullClass_example_two`,
  `exExpNullClass_example_pair` (`N = 2`); and
  `hasNullNets_examples` for the two sufficient conditions.

## Conventions

* `E S > 0` is a Bochner integral, so it forces `S` to be integrable, in particular a.e. strongly
  measurable: a supremum that is not a.e. measurable has integral `0` and fails the hypothesis.
  "Members not assumed measurable" refers to the individual functions; the reading of
  Theorem 1.3 with outer expectations for non-measurable suprema is not covered.
* `empSupSet N F y` is the real supremum `⨆`, which is `0` where the family is unbounded (for
  example at the null sample `(2)` of the examples below). This is harmless: every such sample
  has a coordinate in the exceptional null set, all such samples are covered by one pair of
  probability `0`, and so the results should also hold for the `[0, ∞]`-valued supremum (not
  formalized).

## Not formalized: the exact constant for general infinite classes

For `N ≥ 2` and a general class (finite or infinite, with nets), whether Theorem 3.1 with
constant `L` gives Theorem 1.3 with `L` itself, and whether a fixed-space finite-class constant
`L₀` transfers to infinite classes with `L₀` itself, is not settled here. What is settled is
that nothing is lost at the level of infima: every `L > L₀` is obtained for infinite classes, so
the infimum of the constants valid on `(T, ν, N)` for approximable functionals equals that for
finite classes, and every `L' > L` is obtained from Theorem 3.1 with `L`; the open question
concerns only attainment at the infimum. Collections of pairs are countable, as in the
predicate `EmpiricalEventCover` (with uncountable collections the question would be trivial on
spaces with measurable `ν`-null singletons, covered by the null events `{some Y_i = x}`).

The obstruction is the following. Each finite approximation `F'` at scale `δ` (a net, or a
discretization) satisfies `sup_{F'} Z ≥ sup_F Z - δ` and `E sup_{F'} Z ≤ E sup_F Z`; these
bounds give the inclusion of the large event of `F` in that of `F'` with the same constant only
when the pointwise loss on the large event is at most `L₀` times the mean loss. Samples with
`sup_F Z ∈ [L₀ E, L₀ E + δ)` are not controlled, and covers obtained for different
approximations are not known to combine within the total probability `1/2`. The exact transfer holds
when one finite class has the same supremum off a null set (`empiricalEventCover_of_eq_off_null`
in the companion module), in particular for classes through a finite partition (as above), and
at `N = 1`.
-/

open Finset

namespace EmpiricalProcess.ParkPham

open scoped NNReal ENNReal

section General

open MeasureTheory Filter Topology

variable {T : Type} [MeasurableSpace T]

/-- Samples with no coordinate in a `ν`-null set have full `ν^{⊗N}`-measure. -/
private lemma ae_forall_notMem {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ} {D : Set T}
    (hD0 : ν D = 0) : ∀ᵐ y ∂(Measure.pi fun _ : Fin N => ν), ∀ i, y i ∉ D := by
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) (measure_pi_exists_mem_null (N := N) hD0)
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at hy ⊢
  exact hy

/-- **A fixed-space finite-class constant gives every larger constant for every functional
approximable by finite-class suprema** (Park–Pham 2024, Theorem 1.3, p. 1295, and the remark
there). Let `ν` be a probability on a measurable space `T`, `N ≥ 1`, and suppose Theorem 1.3
holds on `(T, ν, N)` for finite classes with constant `L₀ ≥ 0` (`FiniteClassCoverBound`). Then
for every sample functional `S` with `HasFiniteSupApprox ν N S` and `E S > 0`, and every
`L > L₀`, the event `{S ≥ L E S}` is covered by events `{Z_g ≥ t}` of total probability at most
`1/2`.

No countability, measurability of a class, or measurability of `S` is assumed (`E S > 0` makes
`S` integrable). Proof: an approximation `F'` at scale `δ = min((L - L₀) E / (L₀ + 1), E / 2)`
off a null set `D`; then `E sup_{F'} Z ∈ [E - δ, E + δ]`, the large event of `S` lies in that of
`F'` with `L₀` off the samples meeting `D`, and those samples are covered by one pair of
probability `0`. -/
theorem empiricalEventCover_of_hasFiniteSupApprox_of_finiteClassCoverBound {L₀ L : ℝ}
    (hL₀ : 0 ≤ L₀) (hL : L₀ < L) {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N)
    (hfin : FiniteClassCoverBound ν N L₀) {S : (Fin N → T) → ℝ}
    (happ : HasFiniteSupApprox ν N S) (hE : 0 < ∫ y, S y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N {y | L * ∫ y, S y ∂(Measure.pi fun _ : Fin N => ν) ≤ S y} := by
  classical
  set ν' := Measure.pi fun _ : Fin N => ν with hν'
  set E := ∫ y, S y ∂ν' with hEdef
  have hS : Integrable S ν' := Integrable.of_integral_ne_zero hE.ne'
  set δ := min ((L - L₀) * E / (L₀ + 1)) (E / 2) with hδ
  have hδ0 : 0 < δ := lt_min (div_pos (mul_pos (by linarith) hE) (by linarith)) (by linarith)
  have hδ1 : (L₀ + 1) * δ ≤ (L - L₀) * E := by
    have := min_le_left ((L - L₀) * E / (L₀ + 1)) (E / 2)
    rw [← hδ, le_div_iff₀ (by linarith)] at this
    linarith
  have hδ2 : δ ≤ E / 2 := min_le_right _ _
  obtain ⟨F', hF'b, D, hDm, hD0, hgood⟩ := happ δ hδ0
  have hae : ∀ᵐ y ∂ν', ∀ i, y i ∉ D := ae_forall_notMem hD0
  choose! Cf hCf using fun f' (hf' : f' ∈ F') => (hF'b f' hf').2
  set C' : ℝ≥0 := F'.sup Cf with hC'
  have hF'le : ∀ y, empSup N F' y ≤ C' := fun y =>
    empSup_le_of_forall C'.2 fun f hf =>
      empZ_le_of_le (fun x => (hCf f hf x).trans (le_sup hf)) y
  have hint' : Integrable (empSup N F') ν' :=
    Integrable.of_bound (measurable_empSup fun f hf => (hF'b f hf).1).aestronglyMeasurable C'
      (Eventually.of_forall fun y => by
        have h0 : 0 ≤ empSup N F' y := by unfold empSup; exact NNReal.coe_nonneg _
        rw [Real.norm_of_nonneg h0]
        exact hF'le y)
  set E' := ∫ y, empSup N F' y ∂ν' with hE'def
  have hE'le : E' ≤ E + δ := by
    have := integral_mono_ae (g := fun y => S y + δ) hint'
      (hS.add (integrable_const δ)) (hae.mono fun y hy => (hgood y hy).2)
    rw [integral_add hS (integrable_const δ), integral_const] at this
    simp only [probReal_univ, one_smul] at this
    exact this
  have hE'ge : E - δ ≤ E' := by
    have := integral_mono_ae (f := fun y => S y - δ)
      (hS.sub (integrable_const δ)) hint'
      (hae.mono fun y hy => by have := (hgood y hy).1; simp only; linarith)
    rw [integral_sub hS (integrable_const δ), integral_const] at this
    simp only [probReal_univ, one_smul] at this
    exact this
  have hE'pos : 0 < E' := by linarith
  refine (hfin F' hF'b hE'pos).of_subset_union_null hN hDm hD0 fun y hy hyD => ?_
  simp only [Set.mem_ofPred_eq] at hy ⊢
  have h1 := (hgood y hyD).1
  have h3 : L₀ * E' ≤ L₀ * (E + δ) := mul_le_mul_of_nonneg_left hE'le hL₀
  linarith

/-- **The valid constants above any `L ≥ 0` agree for finite classes and for approximable
functionals.** On a probability space `(T, ν)` with `N ≥ 1` and `L ≥ 0`: Theorem 1.3 holds for
finite classes with every constant `L' > L` if and only if, for every `L' > L`, the event
`{S ≥ L' E S}` has a cover for every functional `S` approximable by finite-class suprema with
`E S > 0`. Forward: `empiricalEventCover_of_hasFiniteSupApprox_of_finiteClassCoverBound` with
`L₀ = (L + L') / 2`; backward: a finite class approximates its own supremum
(`hasFiniteSupApprox_empSup`). The condition `L ≥ 0` loses nothing: no `L ≤ 0` is a valid
finite-class constant (`not_finiteClassCoverBound_of_nonpos`). -/
theorem forall_lt_finiteClassCoverBound_iff {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ}
    (hN : 0 < N) {L : ℝ} (hL : 0 ≤ L) :
    (∀ L' > L, FiniteClassCoverBound ν N L') ↔
      ∀ L' > L, ∀ S : (Fin N → T) → ℝ, HasFiniteSupApprox ν N S →
        0 < ∫ y, S y ∂(Measure.pi fun _ : Fin N => ν) →
        EmpiricalEventCover ν N {y | L' * ∫ y, S y ∂(Measure.pi fun _ : Fin N => ν) ≤ S y} := by
  constructor
  · intro h L' hL' S happ hE
    exact empiricalEventCover_of_hasFiniteSupApprox_of_finiteClassCoverBound
      (L₀ := (L + L') / 2) (by linarith) (by linarith) hN (h _ (by linarith)) happ hE
  · intro h L' hL' F hF hE
    exact h L' hL' _ (hasFiniteSupApprox_empSup hF) hE

/-- **No nonpositive constant is valid.** For a probability `ν`, `N ≥ 1` and `L ≤ 0`, the
finite-class bound `FiniteClassCoverBound ν N L` fails: for the constant class `{1}`, `E = 1` and
the large event `{1 ≥ L}` is every sample, while a countable cover of the whole sample space has
total probability at least `1 > 1/2`. Countability of the collection is essential here. -/
theorem not_finiteClassCoverBound_of_nonpos {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ}
    (hN : 0 < N) {L : ℝ} (hL : L ≤ 0) : ¬ FiniteClassCoverBound ν N L := by
  intro h
  set one : T → ℝ≥0 := fun _ => 1 with hone_def
  have hone : ∀ y : Fin N → T, empSup N {one} y = 1 := fun y => by
    simp [empSup, hone_def, Nat.cast_ne_zero.2 hN.ne']
  have hE : ∫ y, empSup N {one} y ∂(Measure.pi fun _ : Fin N => ν) = 1 := by simp [hone]
  obtain ⟨κ, hκ, g, t, -, -, hcov, hsum⟩ := h {one}
    (fun f hf => by rw [mem_singleton.1 hf]; exact ⟨measurable_const, 1, fun _ => le_rfl⟩)
    (by rw [hE]; exact one_pos)
  have huniv : Set.univ ⊆ ⋃ k, {y | t k ≤ empZ N (g k) y} := fun y _ => hcov (by
    show L * ∫ y, empSup N {one} y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSup N {one} y
    rw [hE, hone]; linarith)
  have h1 : (1 : ℝ≥0∞) ≤ 1 / 2 :=
    calc (1 : ℝ≥0∞) = (Measure.pi fun _ : Fin N => ν) Set.univ := measure_univ.symm
      _ ≤ _ := measure_mono huniv
      _ ≤ _ := measure_iUnion_le _
      _ ≤ 1 / 2 := hsum
  exact absurd h1 (not_le.2 (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top))

/-! ### Nets off a single null set -/

/-- **Two-sided nets off a single null set.** For every `δ > 0` there are a finite class `F'` of
bounded measurable functions `T → ℝ≥0` and a measurable `ν`-null set `D` such that every
`f ∈ F` lies below some `f' ∈ F'` up to `δ`, and every `f' ∈ F'` below some `f ∈ F` up to `δ`,
at every point outside `D`.

This two-way `δ`-domination is weaker than total boundedness of `F` in the supremum distance off
one null set, which implies it (with Lebesgue measure on `[0, 1]`, the class `{1} ∪ {1_{x}}` has
the net `{1}` but is not totally bounded off any null set). It is implied, for classes of bounded
measurable functions, by total boundedness in the everywhere-sup distance
(`HasUniformNets.hasNullNets`) and, for countable classes, by total boundedness in `L^∞(ν)`
(`HasEssNets.hasNullNets`). The members of `F` need not be measurable and `F` may be
uncountable. Whether total boundedness in `L^∞(ν)` alone suffices for uncountable classes is not
formalized here (the supremum need not be measurable then). -/
def HasNullNets (ν : Measure T) (F : Set (T → ℝ≥0)) : Prop :=
  ∀ δ > 0, ∃ F' : Finset (T → ℝ≥0), (∀ f' ∈ F', Measurable f' ∧ ∃ C : ℝ≥0, ∀ x, f' x ≤ C) ∧
    ∃ D : Set T, MeasurableSet D ∧ ν D = 0 ∧
      (∀ f ∈ F, ∃ f' ∈ F', ∀ x ∉ D, (f x : ℝ) ≤ f' x + δ) ∧
      (∀ f' ∈ F', ∃ f ∈ F, ∀ x ∉ D, (f' x : ℝ) ≤ f x + δ)

/-- Uniform nets inside a class of bounded measurable functions are null-set nets (`D = ∅`). -/
lemma HasUniformNets.hasNullNets {F : Set (T → ℝ≥0)} (hnet : HasUniformNets F)
    (hF : ∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) (ν : Measure T) :
    HasNullNets ν F := by
  intro δ hδ
  obtain ⟨F', hsub, hF'⟩ := hnet δ hδ
  refine ⟨F', fun f' hf' => hF f' (hsub hf'), ∅, MeasurableSet.empty, measure_empty,
    fun f hf => ?_, fun f' hf' => ⟨f', hsub hf', fun x _ => by linarith⟩⟩
  obtain ⟨f', hf', h⟩ := hF' f hf
  exact ⟨f', hf', fun x _ => by linarith [(abs_le.1 (h x)).2]⟩

/-- For a countable class, essential-sup nets are null-set nets: the countably many exceptional
null sets have a null union. Measurability of the members is not needed. -/
lemma HasEssNets.hasNullNets {ν : Measure T} {F : Set (T → ℝ≥0)} (hnet : HasEssNets ν F)
    (hFc : F.Countable) : HasNullNets ν F := by
  classical
  intro δ hδ
  obtain ⟨F', hF'b, hup, hdown⟩ := hnet δ hδ
  have : Countable F := hFc.to_subtype
  choose fu hfuF' hfuae using fun f : F => hup f.1 f.2
  choose fd hfdF hfdae using fun f' : F' => hdown f'.1 f'.2
  have hall : ∀ᵐ x ∂ν, (∀ f : F, (f.1 x : ℝ) ≤ fu f x + δ) ∧
      ∀ f' : F', (f'.1 x : ℝ) ≤ fd f' x + δ :=
    (ae_all_iff.2 hfuae).and (ae_all_iff.2 hfdae)
  set B := {x | ¬ ((∀ f : F, (f.1 x : ℝ) ≤ fu f x + δ) ∧
      ∀ f' : F', (f'.1 x : ℝ) ≤ fd f' x + δ)} with hB
  have hgood : ∀ x ∉ toMeasurable ν B, (∀ f : F, (f.1 x : ℝ) ≤ fu f x + δ) ∧
      ∀ f' : F', (f'.1 x : ℝ) ≤ fd f' x + δ := fun x hx => by
    by_contra hP
    exact hx (subset_toMeasurable ν B hP)
  refine ⟨F', hF'b, toMeasurable ν B, measurableSet_toMeasurable _ _,
    by rw [measure_toMeasurable]; exact ae_iff.1 hall, fun f hf => ⟨fu ⟨f, hf⟩, hfuF' _,
      fun x hx => (hgood x hx).1 ⟨f, hf⟩⟩, fun f' hf' => ⟨fd ⟨f', hf'⟩, hfdF _,
      fun x hx => (hgood x hx).2 ⟨f', hf'⟩⟩⟩

/-- A class with null-set nets approximates its supremum by finite-class suprema. -/
lemma HasNullNets.hasFiniteSupApprox {ν : Measure T} {F : Set (T → ℝ≥0)}
    (hnet : HasNullNets ν F) {N : ℕ} (hN : 0 < N) : HasFiniteSupApprox ν N (empSupSet N F) := by
  intro δ hδ0
  obtain ⟨F', hF'b, D, hDm, hD0, hup, hdown⟩ := hnet δ hδ0
  refine ⟨F', hF'b, D, hDm, hD0, fun y hy => ?_⟩
  have hu : ∀ f : F, empZ N f.1 y ≤ empSup N F' y + δ := by
    intro f
    obtain ⟨f', hf', hle⟩ := hup f.1 f.2
    exact (empZ_le_empZ_add_of_forall hN (f' := f') (δ := δ) fun i => hle _ (hy i)).trans
      (by gcongr; exact empZ_le_empSup hf' y)
  have hbdd : BddAbove (Set.range fun f : F => empZ N f.1 y) :=
    ⟨empSup N F' y + δ, by rintro _ ⟨f, rfl⟩; exact hu f⟩
  refine ⟨Real.iSup_le hu ?_, ?_⟩
  · have : 0 ≤ empSup N F' y := by unfold empSup; exact NNReal.coe_nonneg _
    linarith
  · refine empSup_le_of_forall (by linarith [empSupSet_nonneg N F y]) fun f' hf' => ?_
    obtain ⟨f, hf, hle⟩ := hdown f' hf'
    refine (empZ_le_empZ_add_of_forall hN (f' := f) (δ := δ) fun i => hle _ (hy i)).trans ?_
    gcongr
    exact le_ciSup (f := fun f : F => empZ N f.1 y) hbdd ⟨f, hf⟩

/-- **Theorem 1.3 for classes with null-set nets, from a fixed-space finite-class constant**
(Park–Pham 2024, p. 1295 and the remark there). On a probability space `(T, ν)` with `N ≥ 1`,
if Theorem 1.3 holds for finite classes with constant `L₀ ≥ 0`, then for every class `F` with
`HasNullNets ν F` and `E sup_F Z > 0`, and every `L > L₀`, the event `{sup_F Z ≥ L E sup_F Z}`
has a cover. `F` may be uncountable and its members need not be measurable (`E > 0` still
forces the supremum to be integrable). -/
theorem positiveEmpiricalCover_hasNullNets_of_finiteClassCoverBound {L₀ L : ℝ} (hL₀ : 0 ≤ L₀)
    (hL : L₀ < L) {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N)
    (hfin : FiniteClassCoverBound ν N L₀) {F : Set (T → ℝ≥0)} (hnet : HasNullNets ν F)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N
      {y | L * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y} :=
  empiricalEventCover_of_hasFiniteSupApprox_of_finiteClassCoverBound hL₀ hL hN hfin
    (hnet.hasFiniteSupApprox hN) hE

/-- **Theorem 1.3 for classes with null-set nets, from Theorem 3.1** (Park–Pham 2024, p. 1295,
and Section 3.2, pp. 1309–1311, run on the infinite class): if Theorem 3.1 holds with constant
`L ≥ 0`, then for every `L' > L` the large-supremum event of any class with null-set nets and
`E sup_F Z > 0` has a cover, on any probability space. -/
theorem positiveEmpiricalCover_hasNullNets_of_multisetSelectorCoverBound {L L' : ℝ}
    (hL : 0 ≤ L) (hLL' : L < L') (h : MultisetSelectorCoverBound L) {ν : Measure T}
    [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) {F : Set (T → ℝ≥0)} (hnet : HasNullNets ν F)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N
      {y | L' * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y} :=
  empiricalEventCover_of_hasFiniteSupApprox hL hLL' h hN (hnet.hasFiniteSupApprox hN) hE

/-- **Theorem 1.3** (Park–Pham 2024, p. 1295 and the remark there) for classes with null-set
nets, with every constant `L > 1392`, on any probability space. -/
theorem positiveEmpiricalCover_hasNullNets_of_1392_lt {L : ℝ} (hL : 1392 < L) {ν : Measure T}
    [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) {F : Set (T → ℝ≥0)} (hnet : HasNullNets ν F)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N
      {y | L * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y} :=
  positiveEmpiricalCover_hasNullNets_of_multisetSelectorCoverBound (L := (1392 + L) / 2)
    (by linarith) (by linarith) (multisetSelectorCoverBound_of_multisetFamilyCoverBound
      (multisetFamilyCoverBound_of_lt (by linarith))) hN hnet hE

end General

/-! ### Exact constants for classes through a finite partition off a null set -/

section Partition

open MeasureTheory Filter

variable {T : Type} [MeasurableSpace T]

omit [MeasurableSpace T] in
/-- `sup_{λ ∈ Λ} N⁻¹ ∑_j λ(w_j) = N⁻¹ sup_{λ ∈ Λ} ∑_j λ(w_j)`. -/
private lemma empSup_eq_inv_mul_sampleSup {Ω : Type} [Fintype Ω] [DecidableEq Ω] (N : ℕ)
    (Λ : Finset (Ω → ℝ≥0)) (w : Fin N → Ω) :
    empSup N Λ w = (N : ℝ)⁻¹ * sampleSup Λ w := by
  unfold empSup sampleSup
  rw [← NNReal.mul_finset_sup]
  push_cast
  rfl

omit [MeasurableSpace T] in
/-- **Exact finite reduction off a null set.** Let `π : T → Ω` with `Ω` finite, `D ⊆ T`, and `F`
a nonempty class whose members agree, outside `D`, with functions `k ∘ π`, and are bounded by
`C` outside `D`. Then there is a finite family `Λ` of weights on `Ω`, bounded by `C`, with
`sup_{f ∈ F} Z_f(y) = N⁻¹ sup_{λ ∈ Λ} ∑_j λ(π(y_j))` at every sample `y` with no coordinate in
`D`. The members of `F` need not be measurable. -/
theorem exists_finset_sampleSup_eq_empSupSet {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {π : T → Ω} {F : Set (T → ℝ≥0)}
    {D : Set T} (hF : ∀ f ∈ F, ∃ k : Ω → ℝ≥0, ∀ x ∉ D, f x = k (π x)) {C : ℝ≥0}
    (hC : ∀ f ∈ F, ∀ x ∉ D, f x ≤ C) (hne : F.Nonempty) (N : ℕ) :
    ∃ Λ : Finset (Ω → ℝ≥0), (∀ k ∈ Λ, ∀ ω, k ω ≤ C) ∧
      ∀ y : Fin N → T, (∀ i, y i ∉ D) →
        empSupSet N F y = (N : ℝ)⁻¹ * sampleSup Λ (fun j => π (y j)) := by
  classical
  set H : Set (Ω → ℝ≥0) := {k | (∃ f ∈ F, ∀ x ∉ D, f x = k (π x)) ∧ ∀ ω, k ω ≤ C} with hH
  have hfromF : ∀ f ∈ F, ∃ k ∈ H, ∀ x ∉ D, f x = k (π x) := by
    intro f hf
    obtain ⟨k, hk⟩ := hF f hf
    have hmin : ∀ x ∉ D, f x = min (k (π x)) C := fun x hx => by
      rw [← hk x hx]; exact (min_eq_left (hC f hf x hx)).symm
    exact ⟨fun ω => min (k ω) C, ⟨⟨f, hf, hmin⟩, fun ω => min_le_right _ _⟩, hmin⟩
  obtain ⟨f₀, hf₀⟩ := hne
  obtain ⟨k₀, hk₀, -⟩ := hfromF f₀ hf₀
  obtain ⟨Λ, hΛ, heq⟩ := exists_finset_empSup_eq_empSupSet (T := Ω) (Ω := Ω) measurable_id
    (F := H) (fun k _ => ⟨k, rfl⟩) (C := C) (fun k hk ω => hk.2 ω) ⟨k₀, hk₀⟩ N
  refine ⟨Λ, fun k hk => (hΛ k hk).2, fun y hy => ?_⟩
  rw [← empSup_eq_inv_mul_sampleSup, heq]
  have hZ : ∀ f ∈ F, ∀ k : Ω → ℝ≥0, (∀ x ∉ D, f x = k (π x)) →
      empZ N f y = empZ N k (fun j => π (y j)) := by
    intro f _ k hk
    unfold empZ
    congr 1
    exact sum_congr rfl fun i _ => by rw [hk _ (hy i)]
  have hHb : ∀ k ∈ H, ∀ ω, k ω ≤ C := fun k hk ω => hk.2 ω
  have hbddF : BddAbove (Set.range fun f : F => empZ N f.1 y) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨f, rfl⟩
    obtain ⟨k, hk, hfk⟩ := hfromF f.1 f.2
    show empZ N f.1 y ≤ C
    rw [hZ f.1 f.2 k hfk]
    exact empZ_le_of_le (hk.2) _
  refine le_antisymm (Real.iSup_le (fun f => ?_) (empSupSet_nonneg _ _ _))
    (Real.iSup_le (fun k => ?_) (empSupSet_nonneg _ _ _))
  · obtain ⟨k, hk, hfk⟩ := hfromF f.1 f.2
    rw [hZ f.1 f.2 k hfk]
    exact le_ciSup (f := fun k : H => empZ N k.1 (fun j => π (y j))) (bddAbove_empZ hHb _)
      ⟨k, hk⟩
  · obtain ⟨f, hf, hfk⟩ := k.2.1
    rw [← hZ f hf k.1 hfk]
    exact le_ciSup (f := fun f : F => empZ N f.1 y) hbddF ⟨f, hf⟩

/-- **Theorem 3.1 gives Theorem 1.3 with the same constant for classes through a finite partition
off a null set** (Park–Pham 2024, Theorem 3.1, p. 1308, and Theorem 1.3, p. 1295, with the
remark there; the reduction of Section 3.2, pp. 1309–1311, without discretization). Let `ν` be a
probability on a measurable space `T`, `N ≥ 1`, `π : T → Ω` measurable into a finite set, `D` a
measurable `ν`-null set, and `F` any class (of any cardinality; members not assumed measurable)
whose members agree outside `D` with functions `k ∘ π` and are bounded by a common `C` outside
`D`, with `E sup_F Z > 0`. If Theorem 3.1 holds with constant `L`
(`MultisetSelectorCoverBound L`), then the event `{sup_F Z ≥ L E sup_F Z}` is covered by events
`{Z_g ≥ t}` of total probability at most `1/2`, with `L` itself.

Proof: by `exists_finset_sampleSup_eq_empSupSet`, off the samples meeting `D` the supremum is
exactly `N⁻¹ sup_{λ ∈ Λ} ∑_j λ(π(Y_j))` for a finite `Λ`, and the image sample is i.i.d. from
`μ = π_* ν`; Theorem 3.1 on `(Ω, μ, Λ)` and the witness events of Section 3.2
(`empiricalEventCover_of_multisetCover`) give the cover, and the samples meeting `D` are
covered by one pair of probability `0`. -/
theorem positiveEmpiricalCover_of_aeFactorsThrough_of_multisetSelectorCoverBound {L : ℝ}
    (h : MultisetSelectorCoverBound L) {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ}
    (hN : 0 < N) {Ω : Type} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {π : T → Ω} (hπ : Measurable π) {F : Set (T → ℝ≥0)}
    {D : Set T} (hDm : MeasurableSet D) (hD0 : ν D = 0)
    (hF : ∀ f ∈ F, ∃ k : Ω → ℝ≥0, ∀ x ∉ D, f x = k (π x)) {C : ℝ≥0}
    (hC : ∀ f ∈ F, ∀ x ∉ D, f x ≤ C)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N
      {y | L * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y} := by
  classical
  set ν' := Measure.pi fun _ : Fin N => ν with hν'
  set E := ∫ y, empSupSet N F y ∂ν' with hEdef
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨Λ, -, heq⟩ := exists_finset_sampleSup_eq_empSupSet hF hC
    (nonempty_of_integral_empSupSet_pos hE) N
  set μ : Ω → ℝ := fun k => (ν (π ⁻¹' {k})).toReal with hμ
  have hμ0 : ∀ k, 0 ≤ μ k := fun k => ENNReal.toReal_nonneg
  have hμ1 : ∑ k, μ k = 1 := by
    simp only [hμ]
    rw [← ENNReal.toReal_sum fun k _ => measure_ne_top _ _,
      sum_measure_preimage_singleton _ fun k _ => hπ (measurableSet_singleton _)]
    simp
  have hae : ∀ᵐ y ∂ν', ∀ i, y i ∉ D := ae_forall_notMem hD0
  obtain ⟨-, hDeq⟩ := integrable_integral_pi_comp ν hπ (N := N)
    (fun x => (N : ℝ)⁻¹ * (sampleSup Λ x : ℝ))
  have hEeq : E = (N : ℝ)⁻¹ * sampleSupMean μ N Λ := by
    rw [hEdef, integral_congr_ae (hae.mono fun y hy => heq y hy), hDeq, sampleSupMean, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hEd : 0 < sampleSupMean μ N Λ := by
    have : sampleSupMean μ N Λ = N * E := by rw [hEeq]; field_simp
    rw [this]; positivity
  obtain ⟨G, hGcov, hGcost⟩ := h Ω μ hμ0 hμ1 N hN Λ hEd
  refine (empiricalEventCover_of_multisetCover hπ hN hGcost).of_subset_union_null hN hDm hD0
    fun y hy hyD => ?_
  have hy' : L * E ≤ empSupSet N F y := hy
  rw [heq y hyD, hEeq] at hy'
  refine hGcov (fun j => π (y j)) ?_
  have h1 : L * sampleSupMean μ N Λ = N * (L * ((N : ℝ)⁻¹ * sampleSupMean μ N Λ)) := by
    field_simp
  have h2 : (sampleSup Λ (fun j => π (y j)) : ℝ) =
      N * ((N : ℝ)⁻¹ * sampleSup Λ (fun j => π (y j))) := by field_simp
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left hy' hN'.le

/-- **Theorem 1.3 with the fixed-space finite-class constant for classes through a finite
partition off a null set** (Park–Pham 2024, p. 1295 and the remark there). As
`positiveEmpiricalCover_of_factorsThrough` in the companion module, with the factorization and
the bound required only outside a measurable `ν`-null set, and members not assumed measurable:
if Theorem 1.3 holds on `(T, ν, N)` for finite classes with constant `L`, the large-supremum
event of such a class has a cover with the same `L`. -/
theorem positiveEmpiricalCover_of_aeFactorsThrough {L : ℝ} {ν : Measure T}
    [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) (hfin : FiniteClassCoverBound ν N L)
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {π : T → Ω} (hπ : Measurable π) {F : Set (T → ℝ≥0)} {D : Set T} (hDm : MeasurableSet D)
    (hD0 : ν D = 0) (hF : ∀ f ∈ F, ∃ k : Ω → ℝ≥0, ∀ x ∉ D, f x = k (π x)) {C : ℝ≥0}
    (hC : ∀ f ∈ F, ∀ x ∉ D, f x ≤ C)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N
      {y | L * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y} := by
  classical
  obtain ⟨Λ, hΛC, heq⟩ := exists_finset_sampleSup_eq_empSupSet hF hC
    (nonempty_of_integral_empSupSet_pos hE) N
  refine empiricalEventCover_of_eq_off_null hN hfin (F' := Λ.image fun k => k ∘ π)
    (fun f hf => ?_) hDm hD0 (fun y hy => ?_) hE
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hf
    exact ⟨(measurable_of_finite k).comp hπ, C, fun x => hΛC k hk (π x)⟩
  · rw [heq y hy, ← empSup_eq_inv_mul_sampleSup]
    unfold empSup
    rw [Finset.sup_image]
    rfl

end Partition

/-! ### Sample size one -/

section One

open MeasureTheory Filter Topology

variable {T : Type} [MeasurableSpace T]

/-- **Every constant of Theorem 3.1 is at least `2e`.** If `MultisetSelectorCoverBound L` holds
then `2e ≤ L`. The bound holds a fortiori for the full family (34)–(35) and is not claimed to
be sharp. Test case: `Ω = {0, 1}` with `μ(1) = p`, `N = 1`, `Λ = {1_{1}}`, so
`E sup = p`; when `L p ≤ 1` the sample `(1)` is in the large family, a cover must contain the
multiset `{1}` (the empty multiset alone costs `1`), and its cost `e p` is at most `1/2`; taking
`p = 1/2` (if `L ≤ 2`) or `p = 1/L` (if `2 < L < 2e`) gives `e p > 1/2`. -/
theorem two_mul_exp_one_le_of_multisetSelectorCoverBound {L : ℝ}
    (h : MultisetSelectorCoverBound L) : 2 * Real.exp 1 ≤ L := by
  classical
  by_contra hlt
  push Not at hlt
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  set p : ℝ := if L ≤ 2 then 1 / 2 else 1 / L with hp
  have hp0 : 0 < p := by
    rw [hp]; split_ifs with hL2
    · norm_num
    · push Not at hL2; positivity
  have hp1 : p ≤ 1 / 2 := by
    rw [hp]; split_ifs with hL2
    · exact le_rfl
    · push Not at hL2
      exact one_div_le_one_div_of_le two_pos hL2.le
  have hLp : L * p ≤ 1 := by
    rw [hp]; split_ifs with hL2
    · linarith
    · push Not at hL2
      rw [mul_one_div_cancel (by linarith)]
  have hep : 1 / 2 < Real.exp 1 * p := by
    rw [hp]; split_ifs with hL2
    · linarith
    · push Not at hL2
      rw [mul_one_div, lt_div_iff₀ (by linarith)]
      linarith
  set μ : Bool → ℝ := fun b => if b then p else 1 - p with hμ
  have hμ0 : ∀ b, 0 ≤ μ b := fun b => by
    cases b
    · show 0 ≤ 1 - p; linarith
    · exact hp0.le
  have hμ1 : ∑ b, μ b = 1 := by simp [hμ]
  set Λ : Finset (Bool → ℝ≥0) := {fun b => if b then 1 else 0} with hΛ
  have hsup : ∀ y : Fin 1 → Bool, (sampleSup Λ y : ℝ) = if y 0 then 1 else 0 := fun y => by
    cases h0 : y 0 <;> simp [sampleSup, hΛ, h0]
  have hmean : sampleSupMean μ 1 Λ = p := by
    unfold sampleSupMean
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
    simp only [Equiv.funUnique_symm_apply, Fin.prod_univ_one, hsup]
    simp [hμ]
  obtain ⟨G, hGcov, hGcost⟩ := h Bool μ hμ0 hμ1 1 one_pos Λ (hmean ▸ hp0)
  obtain ⟨g, hg, hgle⟩ := hGcov (fun _ => true) (by rw [hmean, hsup]; simpa using hLp)
  have hcount : ∀ b, sampleCount (fun _ : Fin 1 => true) b = if b then 1 else 0 := fun b => by
    cases b <;> simp [sampleCount]
  have hgt : g true ≤ 1 := by simpa [hcount] using hgle true
  have hgf : g false = 0 := by simpa [hcount] using hgle false
  have hcost0 : ∀ g, 0 ≤ multisetCost (Real.exp 1 * (1 : ℕ)) μ g :=
    multisetCost_nonneg (by positivity) hμ0
  have hle := (single_le_sum (fun g _ => hcost0 g) hg).trans hGcost
  unfold multisetCost at hle
  rw [Fintype.prod_bool, hgf] at hle
  interval_cases hgv : g true
  · simp at hle; linarith
  · simp [hμ] at hle; linarith

/-- **Theorem 1.3 at `N = 1` with every constant `L ≥ 2`, for any nonnegative functional**
(Markov's inequality). For a probability `ν` on a measurable space `T` and any `S : T^1 → ℝ`,
nonnegative almost surely, with `E S > 0` (so `S` is integrable), and every `L ≥ 2`, the event
`{S ≥ L E S}` is covered by one event `{Z_g ≥ 1}`, `g` a measurable indicator, of probability
at most `1/L ≤ 1/2`. In particular this holds for `S = sup_F Z` for every class `F` with
`E sup_F Z > 0` (which, as a Bochner integral, makes the supremum a.e. strongly measurable). -/
theorem empiricalEventCover_one_of_two_le {L : ℝ} (hL : 2 ≤ L) {ν : Measure T}
    [IsProbabilityMeasure ν] {S : (Fin 1 → T) → ℝ}
    (hS0 : 0 ≤ᵐ[Measure.pi fun _ : Fin 1 => ν] S)
    (hE : 0 < ∫ y, S y ∂(Measure.pi fun _ : Fin 1 => ν)) :
    EmpiricalEventCover ν 1 {y | L * ∫ y, S y ∂(Measure.pi fun _ : Fin 1 => ν) ≤ S y} := by
  classical
  set ν' := Measure.pi fun _ : Fin 1 => ν with hν'
  set E := ∫ y, S y ∂ν' with hEdef
  have hS : Integrable S ν' := Integrable.of_integral_ne_zero hE.ne'
  set A := {y | L * E ≤ S y} with hA
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hS0 hS (L * E)
  have hLE : 0 < L * E := mul_pos (by linarith) hE
  have hAle : ν' A ≤ 1 / 2 := by
    have h1 : ν'.real A ≤ 1 / 2 := by
      have h2 : ν'.real A ≤ E / (L * E) := by rw [le_div_iff₀ hLE]; linarith
      calc ν'.real A ≤ E / (L * E) := h2
        _ = 1 / L := by field_simp
        _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL
    rw [measureReal_def] at h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν' A)]
    calc ENNReal.ofReal (ν' A).toReal ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal h1
      _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  set B := toMeasurable ν' A with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  set c : T → (Fin 1 → T) := fun x _ => x with hc
  have hcm : Measurable c := measurable_pi_iff.2 fun _ => measurable_id
  have hcy : ∀ y : Fin 1 → T, c (y 0) = y := fun y => funext fun i => by
    rw [Subsingleton.elim i 0]
  have hev : ∀ y : Fin 1 → T, (1 : ℝ) ≤ empZ 1 ((c ⁻¹' B).indicator 1) y ↔ y ∈ B := by
    intro y
    simp only [empZ, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
    by_cases hy : y 0 ∈ c ⁻¹' B
    · rw [Set.indicator_of_mem hy]
      simp only [Pi.one_apply, NNReal.coe_one, le_refl, true_iff]
      rw [← hcy y]; exact hy
    · rw [Set.indicator_of_notMem hy]
      simp only [NNReal.coe_zero]
      constructor
      · intro h0; linarith
      · intro hyB; exact absurd (show c (y 0) ∈ B by rw [hcy y]; exact hyB) hy
  refine ⟨Unit, inferInstance, fun _ => (c ⁻¹' B).indicator 1, fun _ => 1,
    fun _ => measurable_one.indicator (hcm hBm), fun _ => one_pos, fun y hy => ?_, ?_⟩
  · exact Set.mem_iUnion.2 ⟨(), (hev y).2 (subset_toMeasurable ν' A hy)⟩
  · have hset : {y | (1 : ℝ) ≤ empZ 1 ((c ⁻¹' B).indicator 1) y} = B := Set.ext hev
    rw [tsum_fintype, Finset.univ_unique, sum_singleton, hset, measure_toMeasurable]
    exact hAle

/-- **Theorem 3.1 with constant `L` gives Theorem 1.3 with `L` itself at `N = 1`, for any
class.** Since `L ≥ 2e ≥ 2` (`two_mul_exp_one_le_of_multisetSelectorCoverBound`), Markov's
inequality (`empiricalEventCover_one_of_two_le`) covers `{S ≥ L E S}` for every nonnegative `S`
with `E S > 0`; in particular for `S = sup_F Z` and every class `F` (no nets or countability
needed; `E > 0` forces the supremum to be integrable). This is a consequence of Markov's
inequality alone and carries no information on Theorem 1.3 beyond it. -/
theorem empiricalEventCover_one_of_multisetSelectorCoverBound {L : ℝ}
    (h : MultisetSelectorCoverBound L) {ν : Measure T} [IsProbabilityMeasure ν]
    {S : (Fin 1 → T) → ℝ} (hS0 : 0 ≤ᵐ[Measure.pi fun _ : Fin 1 => ν] S)
    (hE : 0 < ∫ y, S y ∂(Measure.pi fun _ : Fin 1 => ν)) :
    EmpiricalEventCover ν 1 {y | L * ∫ y, S y ∂(Measure.pi fun _ : Fin 1 => ν) ≤ S y} :=
  empiricalEventCover_one_of_two_le ((by linarith [Real.add_one_le_exp (1 : ℝ)] :
    (2 : ℝ) ≤ 2 * Real.exp 1).trans (two_mul_exp_one_le_of_multisetSelectorCoverBound h)) hS0 hE

/-- A functional approximable by finite-class suprema agrees, off the samples meeting a
measurable null set, with a measurable functional with values in `[0, C]`. -/
theorem HasFiniteSupApprox.exists_measurable_eq {ν : Measure T} {N : ℕ}
    {S : (Fin N → T) → ℝ} (happ : HasFiniteSupApprox ν N S) :
    ∃ (S' : (Fin N → T) → ℝ) (C : ℝ) (D : Set T), Measurable S' ∧ MeasurableSet D ∧ ν D = 0 ∧
      (∀ y, 0 ≤ S' y ∧ S' y ≤ C) ∧ ∀ y, (∀ i, y i ∉ D) → S y = S' y := by
  classical
  choose F' hF'b D hDm hD0 hgood using fun n : ℕ => happ (1 / ((n : ℝ) + 1)) (by positivity)
  set Dall := ⋃ n, D n with hDall
  have hDallm : MeasurableSet Dall := MeasurableSet.iUnion hDm
  have hDall0 : ν Dall = 0 := measure_iUnion_null hD0
  set Good : Set (Fin N → T) := {y | ∀ i, y i ∉ Dall} with hGood
  have hGoodm : MeasurableSet Good := by
    have : Good = ⋂ i, (fun y : Fin N → T => y i) ⁻¹' Dallᶜ := by
      ext y; simp [hGood]
    rw [this]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i hDallm.compl
  have hgoodn : ∀ y ∈ Good, ∀ n, S y ≤ empSup N (F' n) y + 1 / ((n : ℝ) + 1) ∧
      empSup N (F' n) y ≤ S y + 1 / ((n : ℝ) + 1) := fun y hy n =>
    hgood n y fun i hi => hy i (Set.mem_iUnion.2 ⟨n, hi⟩)
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hS0 : ∀ y ∈ Good, 0 ≤ S y := by
    intro y hy
    have h := hlim.neg
    rw [neg_zero] at h
    refine le_of_tendsto' h fun n => ?_
    have h1 := (hgoodn y hy n).2
    have h2 : 0 ≤ empSup N (F' n) y := by unfold empSup; exact NNReal.coe_nonneg _
    linarith
  choose! Cf hCf using fun f' (hf' : f' ∈ F' 0) => (hF'b 0 f' hf').2
  set C0 : ℝ≥0 := (F' 0).sup Cf with hC0
  have hF'le : ∀ y, empSup N (F' 0) y ≤ C0 := fun y =>
    empSup_le_of_forall C0.2 fun f hf =>
      empZ_le_of_le (fun x => (hCf f hf x).trans (le_sup hf)) y
  refine ⟨Good.indicator S, C0 + 1, Dall, ?_, hDallm, hDall0, fun y => ?_, fun y hy => ?_⟩
  · refine measurable_of_tendsto_metrizable (f := fun n => Good.indicator (empSup N (F' n)))
      (fun n => (measurable_empSup fun f hf => (hF'b n f hf).1).indicator hGoodm)
      (tendsto_pi_nhds.2 fun y => ?_)
    by_cases hy : y ∈ Good
    · simp only [Set.indicator_of_mem hy]
      have hlo : Tendsto (fun n : ℕ => S y - 1 / ((n : ℝ) + 1)) atTop (𝓝 (S y)) := by
        simpa using (tendsto_const_nhds (x := S y)).sub hlim
      have hhi : Tendsto (fun n : ℕ => S y + 1 / ((n : ℝ) + 1)) atTop (𝓝 (S y)) := by
        simpa using (tendsto_const_nhds (x := S y)).add hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_)
      · have := (hgoodn y hy n).1; simp only; linarith
      · exact (hgoodn y hy n).2
    · simp only [Set.indicator_of_notMem hy]
      exact tendsto_const_nhds
  · by_cases hy : y ∈ Good
    · rw [Set.indicator_of_mem hy]
      have h1 := (hgoodn y hy 0).1
      have h2 := hF'le y
      norm_num at h1
      exact ⟨hS0 y hy, by linarith⟩
    · rw [Set.indicator_of_notMem hy]
      exact ⟨le_rfl, by positivity⟩
  · have hyG : y ∈ Good := hy
    rw [Set.indicator_of_mem hyG]

/-- **A fixed-space finite-class constant transfers with the same constant at `N = 1`.** For a
probability `ν` on a measurable space `T`, if Theorem 1.3 holds on `(T, ν, 1)` for finite
classes with constant `L` (`FiniteClassCoverBound ν 1 L`), then for every functional `S` with
`HasFiniteSupApprox ν 1 S` and `E S > 0` (for example `S = sup_F Z` for a class `F` with
null-set nets, uniform nets, or countable with essential-sup nets), the event `{S ≥ L E S}` has
a cover, with `L` itself. For one draw the empirical supremum of a finite class is a single
bounded measurable function, and `S` is such a function off a null set
(`HasFiniteSupApprox.exists_measurable_eq`). Since Markov's inequality gives every `L ≥ 2` at
`N = 1` (`empiricalEventCover_one_of_two_le`), this adds content only when `L < 2`. -/
theorem empiricalEventCover_one_of_finiteClassCoverBound {L : ℝ} {ν : Measure T}
    [IsProbabilityMeasure ν] (hfin : FiniteClassCoverBound ν 1 L) {S : (Fin 1 → T) → ℝ}
    (happ : HasFiniteSupApprox ν 1 S) (hE : 0 < ∫ y, S y ∂(Measure.pi fun _ : Fin 1 => ν)) :
    EmpiricalEventCover ν 1 {y | L * ∫ y, S y ∂(Measure.pi fun _ : Fin 1 => ν) ≤ S y} := by
  classical
  obtain ⟨S', C, D, hS'm, hDm, hD0, hS'b, hSS'⟩ := happ.exists_measurable_eq
  set c : T → (Fin 1 → T) := fun x _ => x with hc
  have hcm : Measurable c := measurable_pi_iff.2 fun _ => measurable_id
  have hcy : ∀ y : Fin 1 → T, c (y 0) = y := fun y => funext fun i => by
    rw [Subsingleton.elim i 0]
  set g : T → ℝ≥0 := fun x => Real.toNNReal (S' (c x)) with hg
  refine empiricalEventCover_of_eq_off_null one_pos hfin (F' := {g}) (fun f hf => ?_) hDm hD0
    (fun y hy => ?_) hE
  · rw [mem_singleton.1 hf]
    exact ⟨(hS'm.comp hcm).real_toNNReal, Real.toNNReal C,
      fun x => Real.toNNReal_le_toNNReal (hS'b (c x)).2⟩
  · rw [hSS' y hy, ← hcy y]
    simp only [empSup, sup_singleton, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, hg]
    rw [Real.coe_toNNReal _ (hS'b _).1]

/-- At `N = 1`, classes with null-set nets inherit a fixed-space finite-class constant `L`
exactly (content beyond Markov's inequality only for `L < 2`). -/
theorem positiveEmpiricalCover_one_hasNullNets_of_finiteClassCoverBound {L : ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hfin : FiniteClassCoverBound ν 1 L)
    {F : Set (T → ℝ≥0)} (hnet : HasNullNets ν F)
    (hE : 0 < ∫ y, empSupSet 1 F y ∂(Measure.pi fun _ : Fin 1 => ν)) :
    EmpiricalEventCover ν 1
      {y | L * ∫ y, empSupSet 1 F y ∂(Measure.pi fun _ : Fin 1 => ν) ≤ empSupSet 1 F y} :=
  empiricalEventCover_one_of_finiteClassCoverBound hfin (hnet.hasFiniteSupApprox one_pos) hE

end One

/-! ### Non-vacuity: an uncountable class on `Fin 3` -/

section Examples

open MeasureTheory Filter

/-- The member `1_{0} + e^r 1_{2}` on `Fin 3`. -/
noncomputable def exExpNullFn (r : ℝ) : Fin 3 → ℝ≥0 :=
  ![1, 0, ⟨Real.exp r, (Real.exp_pos r).le⟩]

/-- The uncountable class `{1_{0} + e^r 1_{2} : r ∈ ℝ}` on `Fin 3`. -/
noncomputable def exExpNullClass : Set (Fin 3 → ℝ≥0) := Set.range exExpNullFn

lemma exExpNullFn_injective : Function.Injective exExpNullFn := by
  intro r s h
  have h2 := congrFun h 2
  simp only [exExpNullFn, Matrix.cons_val] at h2
  exact Real.exp_injective (congrArg (fun q : ℝ≥0 => (q : ℝ)) h2)

lemma not_countable_exExpNullClass : ¬ exExpNullClass.Countable := by
  intro hc
  have := hc.preimage exExpNullFn_injective
  rw [show exExpNullFn ⁻¹' exExpNullClass = Set.univ from
    Set.eq_univ_of_forall fun r => ⟨r, rfl⟩] at this
  exact Cardinal.not_countable_real this

lemma not_hasUniformNets_exExpNullClass : ¬ HasUniformNets exExpNullClass := by
  intro hnet
  obtain ⟨C, hC⟩ := hnet.exists_bound fun f hf => by
    obtain ⟨r, rfl⟩ := hf
    refine ⟨1 + ⟨Real.exp r, (Real.exp_pos r).le⟩, fun x => ?_⟩
    fin_cases x
    · simpa [exExpNullFn] using le_self_add
    · simp [exExpNullFn]
    · simpa [exExpNullFn] using le_add_self
  have h := hC _ ⟨C, rfl⟩ 2
  simp only [exExpNullFn, Matrix.cons_val] at h
  have h' : Real.exp C ≤ C := by exact_mod_cast h
  linarith [Real.add_one_le_exp (C : ℝ)]

lemma exExpNullFn_eq_of_ne_two (r : ℝ) {x : Fin 3} (hx : x ∉ ({2} : Set (Fin 3))) :
    exExpNullFn r x = exIndZero x := by
  fin_cases x
  · simp [exExpNullFn, exIndZero]
  · simp [exExpNullFn, exIndZero]
  · exact absurd rfl hx

lemma hasNullNets_exExpNullClass : HasNullNets exNullMeasure exExpNullClass := by
  intro δ hδ
  refine ⟨{exIndZero}, fun f hf => ?_, {2}, measurableSet_singleton _, exNullMeasure_two, ?_, ?_⟩
  · rw [mem_singleton.1 hf]
    exact ⟨measurable_of_countable _, 1, fun x => by fin_cases x <;> simp [exIndZero]⟩
  · rintro _ ⟨r, rfl⟩
    exact ⟨exIndZero, mem_singleton_self _, fun x hx => by
      rw [exExpNullFn_eq_of_ne_two r hx]; linarith⟩
  · intro f' hf'
    rw [mem_singleton.1 hf']
    exact ⟨exExpNullFn 0, ⟨0, rfl⟩, fun x hx => by
      rw [exExpNullFn_eq_of_ne_two 0 hx]; linarith⟩

lemma empSupSet_exExpNullClass_const (b : Fin 3) (hb : b ≠ 2) :
    empSupSet 1 exExpNullClass (fun _ => b) = exIndZero b := by
  have : Nonempty exExpNullClass := ⟨⟨_, 0, rfl⟩⟩
  have hv : ∀ f : exExpNullClass, empZ 1 f.1 (fun _ => b) = exIndZero b := by
    rintro ⟨_, r, rfl⟩
    simp only [empZ, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
    rw [exExpNullFn_eq_of_ne_two r (by simpa using hb)]
  unfold empSupSet
  simp only [hv, ciSup_const]

lemma integral_empSupSet_exExpNullClass :
    ∫ y, empSupSet 1 exExpNullClass y ∂(Measure.pi fun _ : Fin 1 => exNullMeasure) =
      1 / 4096 := by
  rw [integral_exNullMeasure, empSupSet_exExpNullClass_const 0 (by decide),
    empSupSet_exExpNullClass_const 1 (by decide)]
  simp [exIndZero]

private lemma exExpNullClass_hyps :
    (0 < ∫ y, empSupSet 1 exExpNullClass y ∂(Measure.pi fun _ : Fin 1 => exNullMeasure)) ∧
      (∀ f ∈ exExpNullClass, ∃ k : Bool → ℝ≥0, ∀ x ∉ ({2} : Set (Fin 3)),
        f x = k (decide (x = 0))) ∧
      ∀ f ∈ exExpNullClass, ∀ x ∉ ({2} : Set (Fin 3)), f x ≤ 1 := by
  refine ⟨by rw [integral_empSupSet_exExpNullClass]; norm_num, ?_, ?_⟩
  · rintro _ ⟨r, rfl⟩
    refine ⟨fun b => if b then 1 else 0, fun x hx => ?_⟩
    rw [exExpNullFn_eq_of_ne_two r hx]
    fin_cases x <;> simp [exIndZero]
  · rintro _ ⟨r, rfl⟩ x hx
    rw [exExpNullFn_eq_of_ne_two r hx]
    fin_cases x <;> simp [exIndZero]

/-- **Non-vacuity** for the main results of this file. On `T = Fin 3` with masses `1/4096`,
`4095/4096`, `0` (the point `2` is null) and `N = 1`, the class `{1_{0} + e^r 1_{2} : r ∈ ℝ}` is
uncountable (so the countable essential-sup result does not apply), has no uniform nets (it is
not uniformly bounded), has null-set nets, and factors through `x ↦ (x = 0)` off the null set
`{2}`, with bound `1` there. `E sup Z = 1/4096 > 0`; the sample `(0)`, of probability `1/4096`,
lies in the large-supremum event for every constant up to `4096`. The large events have covers:
with `L = 2048` by the exact transfer from Theorem 3.1 with `L = 2048` through the finite
partition, with `L = 1393` by null-set nets, with `L = 2049` by the exact transfer at `N = 1` of
the fixed-space finite-class constant `2049`, and with `L = 2050` from that constant by null-set
nets. At `N = 1` all these covers also follow from Markov's inequality
(`empiricalEventCover_one_of_two_le`); the example checks that the hypotheses are discharged.
`exExpNullClass_example_pair` treats `N = 2`. -/
theorem exExpNullClass_example :
    ¬ exExpNullClass.Countable ∧ ¬ HasUniformNets exExpNullClass ∧
      HasNullNets exNullMeasure exExpNullClass ∧
      (exNullMeasure (id ⁻¹' {0})).toReal = 1 / 4096 ∧
      ∫ y, empSupSet 1 exExpNullClass y ∂(Measure.pi fun _ : Fin 1 => exNullMeasure) =
        1 / 4096 ∧
      4096 * ∫ y, empSupSet 1 exExpNullClass y ∂(Measure.pi fun _ : Fin 1 => exNullMeasure) ≤
        empSupSet 1 exExpNullClass (fun _ => 0) ∧
      EmpiricalEventCover exNullMeasure 1 {y | 2048 * ∫ y, empSupSet 1 exExpNullClass y
        ∂(Measure.pi fun _ : Fin 1 => exNullMeasure) ≤ empSupSet 1 exExpNullClass y} ∧
      EmpiricalEventCover exNullMeasure 1 {y | 1393 * ∫ y, empSupSet 1 exExpNullClass y
        ∂(Measure.pi fun _ : Fin 1 => exNullMeasure) ≤ empSupSet 1 exExpNullClass y} ∧
      EmpiricalEventCover exNullMeasure 1 {y | 2049 * ∫ y, empSupSet 1 exExpNullClass y
        ∂(Measure.pi fun _ : Fin 1 => exNullMeasure) ≤ empSupSet 1 exExpNullClass y} ∧
      EmpiricalEventCover exNullMeasure 1 {y | 2050 * ∫ y, empSupSet 1 exExpNullClass y
        ∂(Measure.pi fun _ : Fin 1 => exNullMeasure) ≤ empSupSet 1 exExpNullClass y} := by
  obtain ⟨hpos, hfac, hbd⟩ := exExpNullClass_hyps
  have hE := integral_empSupSet_exExpNullClass
  refine ⟨not_countable_exExpNullClass, not_hasUniformNets_exExpNullClass,
    hasNullNets_exExpNullClass, by rw [exNullMeasure_singleton]; simp [exNullWeight], hE, ?_,
    positiveEmpiricalCover_of_aeFactorsThrough_of_multisetSelectorCoverBound
      multisetSelectorCoverBound_2048 one_pos (π := fun x : Fin 3 => decide (x = 0))
      (measurable_of_countable _) (measurableSet_singleton 2) exNullMeasure_two hfac hbd hpos,
    positiveEmpiricalCover_hasNullNets_of_1392_lt (by norm_num) one_pos
      hasNullNets_exExpNullClass hpos,
    positiveEmpiricalCover_one_hasNullNets_of_finiteClassCoverBound
      (finiteClassCoverBound_2049 exNullMeasure one_pos) hasNullNets_exExpNullClass hpos,
    positiveEmpiricalCover_hasNullNets_of_finiteClassCoverBound (by norm_num) (by norm_num)
      one_pos (finiteClassCoverBound_2049 exNullMeasure one_pos) hasNullNets_exExpNullClass hpos⟩
  rw [hE, empSupSet_exExpNullClass_const 0 (by decide)]
  simp [exIndZero]

/-- **Non-vacuity**, continued: for the same class, `L = 2048` from Theorem 3.1 with `L = 2048`
at `N = 1` (a consequence of Markov's inequality; no structure of the class is used), and
`L = 2049` from the fixed-space finite-class constant `2049` through the finite partition off the
null set `{2}` (at `N = 1` also a consequence of Markov's inequality). -/
theorem exExpNullClass_example_two :
    EmpiricalEventCover exNullMeasure 1 {y | 2048 * ∫ y, empSupSet 1 exExpNullClass y
        ∂(Measure.pi fun _ : Fin 1 => exNullMeasure) ≤ empSupSet 1 exExpNullClass y} ∧
      EmpiricalEventCover exNullMeasure 1 {y | 2049 * ∫ y, empSupSet 1 exExpNullClass y
        ∂(Measure.pi fun _ : Fin 1 => exNullMeasure) ≤ empSupSet 1 exExpNullClass y} := by
  obtain ⟨hpos, hfac, hbd⟩ := exExpNullClass_hyps
  exact ⟨empiricalEventCover_one_of_multisetSelectorCoverBound multisetSelectorCoverBound_2048
      (Eventually.of_forall fun y => empSupSet_nonneg 1 exExpNullClass y) hpos,
    positiveEmpiricalCover_of_aeFactorsThrough one_pos
      (finiteClassCoverBound_2049 exNullMeasure one_pos) (π := fun x : Fin 3 => decide (x = 0))
      (measurable_of_countable _) (measurableSet_singleton 2) exNullMeasure_two hfac hbd hpos⟩

/-- Non-vacuity of the two sufficient conditions for null-set nets: the countable class
`nullClass` with essential-sup nets on `Fin 3`, and the step class `exStepClass` with uniform
nets on `[0, 1]` with Lebesgue measure. -/
theorem hasNullNets_examples :
    HasNullNets exNullMeasure nullClass ∧ HasNullNets volume exStepClass :=
  ⟨hasEssNets_nullClass.hasNullNets (Set.countable_range _),
    hasUniformNets_exStepClass.hasNullNets exStepClass_bounded volume⟩

/-- Non-vacuity of `not_finiteClassCoverBound_of_nonpos`: on `[0, 1]` with Lebesgue measure and
`N = 1`, the constant `-1` is not a valid finite-class constant. -/
theorem not_finiteClassCoverBound_unitInterval_neg_one :
    ¬ FiniteClassCoverBound (volume : Measure unitInterval) 1 (-1) :=
  not_finiteClassCoverBound_of_nonpos one_pos (by norm_num)

/-- Expectations of functions of two draws from `exNullMeasure`. -/
lemma integral_exNullMeasure_pair (h : (Fin 2 → Fin 3) → ℝ) :
    ∫ y, h y ∂(Measure.pi fun _ : Fin 2 => exNullMeasure) =
      ∑ a : Fin 3, ∑ b : Fin 3, exNullWeight a * exNullWeight b * h ![a, b] := by
  have h' := integrable_integral_pi_comp exNullMeasure measurable_id (N := 2) h
  simp only [id] at h'
  rw [h'.2, ← (piFinTwoEquiv fun _ => Fin 3).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [Fin.prod_univ_two, piFinTwoEquiv_symm_apply, exNullMeasure_singleton]
  rfl

/-- Off the null point, the supremum of `exExpNullClass` is the empirical frequency of `0`. -/
lemma empSupSet_exExpNullClass_eq {N : ℕ} (y : Fin N → Fin 3) (hy : ∀ i, y i ≠ 2) :
    empSupSet N exExpNullClass y = empZ N exIndZero y := by
  have : Nonempty exExpNullClass := ⟨⟨_, 0, rfl⟩⟩
  have hv : ∀ f : exExpNullClass, empZ N f.1 y = empZ N exIndZero y := by
    rintro ⟨_, r, rfl⟩
    show empZ N (exExpNullFn r) y = _
    unfold empZ
    congr 1
    exact sum_congr rfl fun i _ => by rw [exExpNullFn_eq_of_ne_two r (by simpa using hy i)]
  unfold empSupSet
  simp only [hv, ciSup_const]

lemma integral_empSupSet_exExpNullClass_pair :
    ∫ y, empSupSet 2 exExpNullClass y ∂(Measure.pi fun _ : Fin 2 => exNullMeasure) =
      1 / 4096 := by
  have hval : ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 →
      empSupSet 2 exExpNullClass ![a, b] = ((exIndZero a : ℝ) + exIndZero b) / 2 := by
    intro a b ha hb
    rw [empSupSet_exExpNullClass_eq _ fun i => by fin_cases i <;> simpa]
    simp [empZ, Fin.sum_univ_two]
    ring
  rw [integral_exNullMeasure_pair]
  simp only [Fin.sum_univ_three]
  rw [hval 0 0 (by decide) (by decide), hval 0 1 (by decide) (by decide),
    hval 1 0 (by decide) (by decide), hval 1 1 (by decide) (by decide)]
  simp [exNullWeight, exIndZero]
  norm_num

/-- **Non-vacuity at `N = 2`** of the exact transfers through a finite partition
(`positiveEmpiricalCover_of_aeFactorsThrough_of_multisetSelectorCoverBound` with `L = 2048`, and
`positiveEmpiricalCover_of_aeFactorsThrough` with the fixed-space constant `2049`), for the
uncountable class `exExpNullClass` on `Fin 3` with masses `1/4096`, `4095/4096`, `0`:
`E sup Z = 1/4096`, and the sample `(0, 1)`, of probability `4095/4096²`, lies in the
large-supremum event with `L = 2048`. Here the large event is, off the null samples, the single
event `{Z_{1_{0}} ≥ 1/2}` of probability below `1/2`, so the cover is also elementary; the
example shows that the hypotheses are discharged at `N = 2`, not that the theorem is needed. -/
theorem exExpNullClass_example_pair :
    ∫ y, empSupSet 2 exExpNullClass y ∂(Measure.pi fun _ : Fin 2 => exNullMeasure) =
        1 / 4096 ∧
      2048 * ∫ y, empSupSet 2 exExpNullClass y ∂(Measure.pi fun _ : Fin 2 => exNullMeasure) ≤
        empSupSet 2 exExpNullClass ![0, 1] ∧
      EmpiricalEventCover exNullMeasure 2 {y | 2048 * ∫ y, empSupSet 2 exExpNullClass y
        ∂(Measure.pi fun _ : Fin 2 => exNullMeasure) ≤ empSupSet 2 exExpNullClass y} ∧
      EmpiricalEventCover exNullMeasure 2 {y | 2049 * ∫ y, empSupSet 2 exExpNullClass y
        ∂(Measure.pi fun _ : Fin 2 => exNullMeasure) ≤ empSupSet 2 exExpNullClass y} := by
  obtain ⟨-, hfac, hbd⟩ := exExpNullClass_hyps
  have hE := integral_empSupSet_exExpNullClass_pair
  have hpos : 0 < ∫ y, empSupSet 2 exExpNullClass y
      ∂(Measure.pi fun _ : Fin 2 => exNullMeasure) := by rw [hE]; norm_num
  refine ⟨hE, ?_,
    positiveEmpiricalCover_of_aeFactorsThrough_of_multisetSelectorCoverBound
      multisetSelectorCoverBound_2048 two_pos (π := fun x : Fin 3 => decide (x = 0))
      (measurable_of_countable _) (measurableSet_singleton 2) exNullMeasure_two hfac hbd hpos,
    positiveEmpiricalCover_of_aeFactorsThrough two_pos
      (finiteClassCoverBound_2049 exNullMeasure two_pos) (π := fun x : Fin 3 => decide (x = 0))
      (measurable_of_countable _) (measurableSet_singleton 2) exNullMeasure_two hfac hbd hpos⟩
  rw [hE, empSupSet_exExpNullClass_eq _ fun i => by fin_cases i <;> decide]
  simp [empZ, Fin.sum_univ_two, exIndZero]
  norm_num

end Examples

end EmpiricalProcess.ParkPham
