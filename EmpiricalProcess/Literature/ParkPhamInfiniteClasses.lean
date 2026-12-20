/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ParkPhamInfinite

/-!
# Park and Pham (2024): infinite classes with the finite-class constants

J. Park and H. T. Pham, *On a conjecture of Talagrand on selector processes and a consequence on
positive empirical processes*, Ann. of Math. (2) 199 (2024), 1293–1321. Notation and the
predicates `SelectorConjectureBound`, `PositiveEmpiricalCoverBound` and
`MultisetSelectorCoverBound` are those of the companion files on this paper; `supSumSet`,
`expSupSet`, `largeSupFamilySet`, `empSupSet` and `HasUniformNets` are the infinite-class
notions of `EmpiricalProcess.Literature.ParkPhamInfinite`.

Theorems 1.2 and 1.3 (pp. 1294–1295) are stated for arbitrary collections `Λ` and, by the remark
on p. 1295, for infinite classes `F` such as totally bounded subsets of `L^∞(T)`. This file
transfers the finite-class constants to infinite classes with no loss, wherever a compactness
argument allows it (the net and near-maximizer reductions lose an arbitrarily small amount), and
gives Theorem 1.3 for countable classes totally bounded in the paper's essential-sup norm.

## Main results

* Theorem 1.2: `isPSmall_largeSupFamilySet_of_selectorConjectureBound`. If Theorem 1.2 holds with
  constant `L` for finite `Λ`, it holds with the same `L` for every collection `Λ` with
  `0 < E sup < ∞`; `selectorConjectureBound_iff_set` (the two forms have the same constants);
  `isPSmall_largeSupFamilySet_2048` (`L = 2048`).
* Theorem 1.3 on a fixed space `(T, ν, N)`: the predicates `EmpiricalEventCover` (the conclusion
  of Theorem 1.3 for an event) and `FiniteClassCoverBound` (Theorem 1.3 for finite classes);
  `finiteClassCoverBound_2049` and `finiteClassCoverBound_of_lt` (every `L > 1393`) on any
  measurable space; every `L > 1392` is `finiteClassCoverBound_of_1392_lt` in the module
  `EmpiricalProcess.Literature.ParkPhamDiscretization`.
* Theorem 1.3 with the finite-class constant for classes through a finite partition:
  `positiveEmpiricalCover_of_factorsThrough` (any uniformly bounded class, finite or not, of
  functions `h ∘ π` with `π : T → Ω` measurable and `Ω` finite), `positiveEmpiricalCover_of_finite`
  (finite `T`), via `exists_finset_empSup_eq_empSupSet` (a finite class with the same supremum at
  every sample).
* Theorem 1.3 for finite classes of `ν`-essentially bounded functions with the same constant:
  `positiveEmpiricalCover_of_aeBounded` (the reading of `F ⊆ L^∞(T)` with the essential-sup
  norm), via `EmpiricalEventCover.of_subset_union_null` and `empiricalEventCover_of_eq_off_null`.
* Theorem 1.3 for countable classes totally bounded in `L^∞(ν)`:
  `positiveEmpiricalCover_of_hasEssNets` (every `L > L₀`), with the essential-sup nets
  `HasEssNets`; uniform nets are a special case (`HasUniformNets.hasEssNets`).
* Non-vacuity: `selectorSet_exact_example` (open unit box, supremum not attained),
  `positiveEmpiricalCover_finite_example`, `positiveEmpiricalCover_aeBounded_example` (an
  unbounded, essentially bounded function) and `positiveEmpiricalCover_hasEssNets_example` (a
  countable class without uniform nets).

## Method

For Theorem 1.2, `E < ∞` bounds `Λ` in `ℝ≥0^X`, so its closure is compact and each partial sum
`∑_{i ∈ S} λ_i` attains `sup_Λ` on the closure; the finite collection of these maximizers
(one per `S ⊆ X`) has the same suprema as `Λ` at every set, hence the same expectation and the
same family. This supplies the maximizer `τ^S` that the paper's display (9) (p. 1299) takes in
`Λ` itself. For Theorem 1.3 through a finite partition the same argument runs in `ℝ≥0^Ω`, one
maximizer per cell pattern of the sample. The essential-sup forms add one pair `(1_D, 1/N)` for a
`ν`-null set `D`; its event `{some Y_j ∈ D}` has probability `0`.

## Findings on the source

* The remark on p. 1295 (extension of Theorem 1.3 to totally bounded subsets of `L^∞(T)`) needs
  a measurability condition when `F` is uncountable and the norm is the essential sup:
  `sup_{f ∈ F} Z_f` need not be measurable, so `E sup_f Z_f` is undefined (a reading issue, not
  formalized: for `ν` Lebesgue on `[0, 1]`, `N = 1` and `F = {1_{{x}} : x ∈ A}` with `A`
  non-measurable, `F` is a single point of `L^∞` but `sup_F Z = 1_A`). Countability
  (`positiveEmpiricalCover_of_hasEssNets`) or total boundedness for the everywhere-sup distance
  (`positiveEmpiricalCover_of_hasUniformNets` in the companion file) suffices.

## Not formalized

Whether the finite-class constant of Theorem 1.3 carries over without loss to general totally
bounded classes is not settled: the net argument loses an arbitrarily small amount, and the
compactness argument needs the class to factor through a finite partition (up to a null set).
Classes with a countable subclass having the same supremum at every sample (pointwise separable
classes) reduce to the countable case, but that reduction is not stated separately. Relative to
Theorem 3.1 there is no loss: the module `EmpiricalProcess.Literature.ParkPhamDiscretization` gives
Theorem 1.3 with every `L' > L` from Theorem 3.1 with `L`, for finite classes and for the
infinite classes above alike (every `L > 1392`).
-/

open Finset

namespace EmpiricalProcess.ParkPham

open scoped NNReal ENNReal
open Topology

section SelectorExact

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- `p`-smallness passes to subfamilies. -/
lemma IsPSmall.mono {p : ℝ} {F F' : Finset (Finset X)} (h : IsPSmall p F') (hF : F ⊆ F') :
    IsPSmall p F := by
  obtain ⟨G, hG, hc⟩ := h
  exact ⟨G, fun S hS => hG S (hF hS), hc⟩

omit [Fintype X] [DecidableEq X] in
/-- The partial sum `l ↦ ∑_{i ∈ A} l_i` is continuous on `X → ℝ≥0`. -/
lemma continuous_sum_apply (A : Finset X) :
    Continuous fun l : X → ℝ≥0 => ∑ i ∈ A, l i :=
  continuous_finsetSum _ fun i _ => continuous_apply i

omit [Fintype X] [DecidableEq X] in
/-- The supremum over a collection bounds the partial sums over its closure. -/
lemma coe_sum_le_supSumSet_of_mem_closure {Λ : Set (X → ℝ≥0)} {l : X → ℝ≥0}
    (hl : l ∈ closure Λ) (A : Finset X) :
    ((∑ i ∈ A, l i : ℝ≥0) : ℝ≥0∞) ≤ supSumSet Λ A := by
  have hcl : IsClosed {l : X → ℝ≥0 | ((∑ i ∈ A, l i : ℝ≥0) : ℝ≥0∞) ≤ supSumSet Λ A} :=
    isClosed_le (ENNReal.continuous_coe.comp (continuous_sum_apply A)) continuous_const
  exact closure_minimal (fun l' hl' => coe_sum_le_supSumSet hl' A) hcl hl

/-- If `E sup < ∞`, every partial sum on the closure of `Λ` attains `supSumSet Λ A`, and the
closure is bounded coordinatewise by `C = sup_{λ ∈ Λ} ∑_{i ∈ X} λ_i`. -/
lemma exists_mem_closure_supSumSet_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Λ : Set (X → ℝ≥0)}
    (hne : Λ.Nonempty) (hEtop : expSupSet p Λ ≠ ⊤) (A : Finset X) :
    ∃ l ∈ closure Λ, supSumSet Λ A ≤ ((∑ i ∈ A, l i : ℝ≥0) : ℝ≥0∞) := by
  set C : ℝ≥0 := (supSumSet Λ univ).toNNReal with hC
  set box : Set (X → ℝ≥0) := Set.univ.pi fun _ => Set.Icc 0 C with hbox
  have hΛbox : Λ ⊆ box := by
    intro l hl i _
    refine ⟨zero_le, ?_⟩
    have h1 : l i ≤ ∑ j ∈ univ, l j := single_le_sum (fun j _ => zero_le) (mem_univ i)
    have h2 := coe_sum_le_supSumSet hl univ
    rw [← ENNReal.coe_le_coe, hC, ENNReal.coe_toNNReal (supSumSet_ne_top hp0 hp1 hEtop univ)]
    exact (ENNReal.coe_le_coe.2 h1).trans h2
  have hcpt : IsCompact (closure Λ) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_minimal hΛbox (isClosed_set_pi fun _ _ => isClosed_Icc))
  obtain ⟨l, hl, hmax⟩ := hcpt.exists_isMaxOn (closure_nonempty_iff.2 hne)
    (continuous_sum_apply A).continuousOn
  refine ⟨l, hl, iSup₂_le fun l' hl' => ?_⟩
  exact ENNReal.coe_le_coe.2 (hmax (subset_closure hl'))

/-- **Theorem 1.2 for arbitrary collections `Λ` with the finite-collection constant**
(Park–Pham 2024, p. 1294). If Theorem 1.2 holds with constant `L` for all finite collections
(`SelectorConjectureBound L`), then for `0 < p < 1`, every finite `X` and every collection `Λ`
of nonnegative weight sequences with `0 < E sup_{λ ∈ Λ} ∑_{i ∈ X_p} λ_i < ∞`, the family
`{S : sup_{λ ∈ Λ} ∑_{i ∈ S} λ_i ≥ L E sup_{λ ∈ Λ} ∑_{i ∈ X_p} λ_i}` is `p`-small, with the same
`L`. No condition on `Λ` beyond `0 < E < ∞` is used.

Proof: `E < ∞` bounds `Λ` in `ℝ≥0^X`, so its closure is compact and the partial sum over each
`S` attains `sup_Λ` at some `τ^S` in the closure (the paper's maximizer in (9)). The finite
collection `Λ'` of the `τ^S` (over all `S ⊆ X`) has the same suprema as `Λ` at every `A ⊆ X`,
hence the same expectation and the same family. -/
theorem isPSmall_largeSupFamilySet_of_selectorConjectureBound {L : ℝ}
    (h : SelectorConjectureBound L) {X : Type} [Fintype X] [DecidableEq X] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {Λ : Set (X → ℝ≥0)} (hE0 : 0 < expSupSet p Λ)
    (hEtop : expSupSet p Λ ≠ ⊤) : IsPSmall p (largeSupFamilySet p L Λ) := by
  classical
  have hne : Λ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : expSupSet p Λ = 0 := by
      simp [expSupSet, supSumSet, hemp]
    rw [this] at hE0
    exact lt_irrefl _ hE0
  have hwit := fun A => exists_mem_closure_supSumSet_le hp0 hp1 hne hEtop A
  choose τ hτcl hτge using hwit
  set Λ' : Finset (X → ℝ≥0) := univ.image τ with hΛ'
  have hsup : ∀ A : Finset X, supSumSet (Λ' : Set (X → ℝ≥0)) A = supSumSet Λ A := by
    intro A
    refine le_antisymm (iSup₂_le fun l hl => ?_) ?_
    · obtain ⟨B, -, rfl⟩ := mem_image.1 (mem_coe.1 hl)
      exact coe_sum_le_supSumSet_of_mem_closure (hτcl B) A
    · exact (hτge A).trans (coe_sum_le_supSumSet (mem_coe.2 (mem_image_of_mem τ (mem_univ A))) A)
  have hexp : expSupSet p (Λ' : Set (X → ℝ≥0)) = expSupSet p Λ := by
    simp only [expSupSet, hsup]
  have hfam : largeSupFamilySet p L Λ = largeSupFamilySet p L (Λ' : Set (X → ℝ≥0)) := by
    ext S
    simp only [largeSupFamilySet, mem_filter, hexp, hsup]
  have hEs : expSupSet p (Λ' : Set (X → ℝ≥0)) = ENNReal.ofReal (expSup p Λ') :=
    expSupSet_coe hp0.le hp1.le Λ'
  have hpos : 0 < expSup p Λ' := by
    rw [← hexp, hEs] at hE0
    exact ENNReal.ofReal_pos.1 hE0
  have hfin : largeSupFamily p L Λ' = largeSupFamilySet p L (Λ' : Set (X → ℝ≥0)) := by
    ext S
    simp only [largeSupFamily, largeSupFamilySet, mem_filter, mem_univ, true_and, hEs,
      supSumSet_coe]
    rw [← ENNReal.ofReal_coe_nnreal]
    by_cases hL0 : 0 ≤ L
    · rw [← ENNReal.ofReal_mul hL0]
      by_cases hL1 : 0 ≤ L * expSup p Λ'
      · exact (ENNReal.ofReal_le_ofReal_iff (supSum Λ' S).2).symm
      · constructor
        · intro _; exact ENNReal.ofReal_le_ofReal (by linarith [(supSum Λ' S).2])
        · intro _; exact (le_of_lt (not_le.1 hL1)).trans (supSum Λ' S).2
    · rw [ENNReal.ofReal_of_nonpos (le_of_lt (not_le.1 hL0)), zero_mul]
      simp only [zero_le, iff_true]
      exact (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 hL0)) hpos.le).trans
        (supSum Λ' S).2
  rw [hfam, ← hfin]
  exact h X p hp0 hp1 Λ' hpos

/-- **Theorem 1.2: the finite and the arbitrary-collection forms have the same constants**
(Park–Pham 2024, p. 1294). `SelectorConjectureBound L` (finite `Λ`, `E > 0`) holds if and only
if the conclusion of Theorem 1.2 holds with the same `L` for every collection `Λ` with
`0 < E < ∞`. -/
theorem selectorConjectureBound_iff_set (L : ℝ) :
    SelectorConjectureBound L ↔
      ∀ (X : Type) [Fintype X] [DecidableEq X] (p : ℝ), 0 < p → p < 1 →
        ∀ Λ : Set (X → ℝ≥0), 0 < expSupSet p Λ → expSupSet p Λ ≠ ⊤ →
          IsPSmall p (largeSupFamilySet p L Λ) := by
  constructor
  · intro h X _ _ p hp0 hp1 Λ hE0 hEtop
    exact isPSmall_largeSupFamilySet_of_selectorConjectureBound h hp0 hp1 hE0 hEtop
  · intro h X _ _ p hp0 hp1 Λ hE
    have hEs : expSupSet p (Λ : Set (X → ℝ≥0)) = ENNReal.ofReal (expSup p Λ) :=
      expSupSet_coe hp0.le hp1.le Λ
    have hsmall := h X p hp0 hp1 (Λ : Set (X → ℝ≥0)) (by rw [hEs]; exact ENNReal.ofReal_pos.2 hE)
      (by rw [hEs]; exact ENNReal.ofReal_ne_top)
    refine hsmall.mono fun S hS => ?_
    simp only [largeSupFamily, largeSupFamilySet, mem_filter, mem_univ, true_and, hEs,
      supSumSet_coe] at hS ⊢
    rw [← ENNReal.ofReal_coe_nnreal]
    by_cases hL0 : 0 ≤ L
    · rw [← ENNReal.ofReal_mul hL0]
      exact ENNReal.ofReal_le_ofReal hS
    · rw [ENNReal.ofReal_of_nonpos (le_of_lt (not_le.1 hL0)), zero_mul]
      exact zero_le

/-- **Theorem 1.2** of Park–Pham (2024, p. 1294) for arbitrary collections `Λ` with `L = 2048`
exactly (from `selectorConjectureBound_2048`); the companion `isPSmall_largeSupFamilySet` gives
every `L > 1024` by another route. -/
theorem isPSmall_largeSupFamilySet_2048 {X : Type} [Fintype X] [DecidableEq X] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {Λ : Set (X → ℝ≥0)} (hE0 : 0 < expSupSet p Λ)
    (hEtop : expSupSet p Λ ≠ ⊤) : IsPSmall p (largeSupFamilySet p 2048 Λ) :=
  isPSmall_largeSupFamilySet_of_selectorConjectureBound selectorConjectureBound_2048 hp0 hp1 hE0
    hEtop

end SelectorExact

/-! ### Theorem 1.3: covers of events and the finite-class bound on a fixed space -/

section Empirical

open MeasureTheory Filter

variable {T : Type}

/-- The conclusion of Theorem 1.3 (Park–Pham 2024, p. 1295) for an event `A` of samples: `A` is
covered by events `{Z_g ≥ t}` (`g ≥ 0` measurable, `t > 0`) of total `ν^{⊗N}`-probability at most
`1/2`. The collection of pairs is indexed by a countable type `κ` (the paper leaves this
implicit; its construction is countable; uncountable collections would make the statement
trivial on atomless spaces with measurable singletons). -/
def EmpiricalEventCover [MeasurableSpace T] (ν : Measure T) (N : ℕ) (A : Set (Fin N → T)) :
    Prop :=
  ∃ (κ : Type) (_ : Countable κ) (g : κ → T → ℝ≥0) (t : κ → ℝ),
    (∀ k, Measurable (g k)) ∧ (∀ k, 0 < t k) ∧ A ⊆ ⋃ k, {y | t k ≤ empZ N (g k) y} ∧
    ∑' k, (Measure.pi fun _ : Fin N => ν) {y | t k ≤ empZ N (g k) y} ≤ 1 / 2

/-- Theorem 1.3 (Park–Pham 2024, p. 1295) with constant `L` on a fixed sample space `(T, ν)` and
sample size `N`, for every finite class of bounded measurable functions `T → ℝ≥0` with
`E sup_f Z_f > 0`. -/
def FiniteClassCoverBound [MeasurableSpace T] (ν : Measure T) (N : ℕ) (L : ℝ) : Prop :=
  ∀ F : Finset (T → ℝ≥0), (∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) →
    0 < ∫ y, empSup N F y ∂(Measure.pi fun _ : Fin N => ν) →
    EmpiricalEventCover ν N
      {y | L * ∫ y, empSup N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSup N F y}

/-- `PositiveEmpiricalCoverBound L` gives the finite-class bound on every Polish space. -/
theorem finiteClassCoverBound_of_positiveEmpiricalCoverBound {L : ℝ}
    (h : PositiveEmpiricalCoverBound L) [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T]
    [BorelSpace T] (ν : Measure T) [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) :
    FiniteClassCoverBound ν N L :=
  fun F hF hE => h T ν N hN F hF hE

/-- Theorem 3.1 in the form `MultisetSelectorCoverBound L` gives the finite-class bound with
`L + 1` on every measurable space (the Section 3.2 reduction, no topology). -/
theorem finiteClassCoverBound_of_multisetSelectorCoverBound {L : ℝ} (hL : 0 ≤ L)
    (h : MultisetSelectorCoverBound L) [MeasurableSpace T] (ν : Measure T)
    [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) : FiniteClassCoverBound ν N (L + 1) :=
  fun F hF hE => positiveEmpiricalCover_of_multisetSelectorCoverBound hL h ν N hN F hF hE

/-- The finite-class bound with `L = 2049` on every measurable space. -/
theorem finiteClassCoverBound_2049 [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
    {N : ℕ} (hN : 0 < N) : FiniteClassCoverBound ν N 2049 := by
  have h := finiteClassCoverBound_of_multisetSelectorCoverBound (by norm_num)
    multisetSelectorCoverBound_2048 ν hN
  norm_num at h
  exact h

/-- The finite-class bound with every `L > 1393` on every measurable space (every `L > 1392`
is `finiteClassCoverBound_of_1392_lt` in the module
`EmpiricalProcess.Literature.ParkPhamDiscretization`). -/
theorem finiteClassCoverBound_of_lt {L : ℝ} (hL : 1393 < L) [MeasurableSpace T] (ν : Measure T)
    [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) : FiniteClassCoverBound ν N L := by
  have h := finiteClassCoverBound_of_multisetSelectorCoverBound (L := L - 1) (by linarith)
    (multisetSelectorCoverBound_of_multisetFamilyCoverBound
      (multisetFamilyCoverBound_of_lt (by linarith))) ν hN
  rwa [sub_add_cancel] at h

/-- An empty class has supremum `0`. -/
lemma empSupSet_empty (N : ℕ) (y : Fin N → T) : empSupSet N (∅ : Set (T → ℝ≥0)) y = 0 := by
  unfold empSupSet
  exact Real.iSup_of_isEmpty _

/-- A class with `E sup_f Z_f > 0` is nonempty. -/
lemma nonempty_of_integral_empSupSet_pos [MeasurableSpace T] {ν : Measure T} {N : ℕ}
    {F : Set (T → ℝ≥0)} (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    F.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  simp only [empSupSet_empty, integral_zero, lt_irrefl] at hE

end Empirical

/-! ### Theorem 1.3 with the finite-class constant for classes through a finite partition -/

section FiniteDimensional

open MeasureTheory

variable {T : Type} {Ω : Type} [Fintype Ω]

omit [Fintype Ω] in
/-- The empirical sum `h ↦ N⁻¹ ∑_{i ≤ N} h(w_i)` is continuous on `Ω → ℝ≥0`. -/
lemma continuous_empSum {N : ℕ} (w : Fin N → Ω) :
    Continuous fun h : Ω → ℝ≥0 => (N : ℝ)⁻¹ * ∑ i, (h (w i) : ℝ) :=
  continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
    NNReal.continuous_coe.comp (continuous_apply (w i)))

/-- **Exact finite reduction for a class through a finite partition.** Let `π : T → Ω` be
measurable with `Ω` finite, and let `F` be a nonempty class of functions `f = h ∘ π`, uniformly
bounded by `C`. Then there is a finite class `F'` of measurable functions of the form `h ∘ π`,
bounded by `C`, with `sup_{f ∈ F'} Z_f = sup_{f ∈ F} Z_f` at every sample. The members of `F'`
need not lie in `F`: they are maximizers over the closure of `{h : h ∘ π ∈ F}` in `ℝ≥0^Ω`, one
for each cell pattern `w ∈ Ω^N`. -/
theorem exists_finset_empSup_eq_empSupSet [MeasurableSpace T] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {π : T → Ω} (hπ : Measurable π) {F : Set (T → ℝ≥0)}
    (hF : ∀ f ∈ F, ∃ h : Ω → ℝ≥0, f = h ∘ π) {C : ℝ≥0} (hC : ∀ f ∈ F, ∀ x, f x ≤ C)
    (hne : F.Nonempty) (N : ℕ) :
    ∃ F' : Finset (T → ℝ≥0), (∀ f ∈ F', Measurable f ∧ ∀ x, f x ≤ C) ∧
      ∀ y, empSup N F' y = empSupSet N F y := by
  classical
  set H : Set (Ω → ℝ≥0) := {h | h ∘ π ∈ F ∧ ∀ ω, h ω ≤ C} with hH
  -- every member of `F` comes from some `h ∈ H`
  have hfromH : ∀ f ∈ F, ∃ h ∈ H, f = h ∘ π := by
    intro f hf
    obtain ⟨h, rfl⟩ := hF f hf
    refine ⟨fun ω => min (h ω) C, ?_, ?_⟩
    · have heq : (fun ω => min (h ω) C) ∘ π = h ∘ π :=
        funext fun x => min_eq_left (hC _ hf x)
      exact ⟨heq ▸ hf, fun ω => min_le_right _ _⟩
    · exact funext fun x => (min_eq_left (hC _ hf x)).symm
  obtain ⟨f₀, hf₀⟩ := hne
  have hHne : H.Nonempty := by
    obtain ⟨h, hh, -⟩ := hfromH f₀ hf₀
    exact ⟨h, hh⟩
  set box : Set (Ω → ℝ≥0) := Set.univ.pi fun _ => Set.Icc 0 C with hbox
  have hHbox : closure H ⊆ box :=
    closure_minimal (fun h hh ω _ => ⟨zero_le, hh.2 ω⟩) (isClosed_set_pi fun _ _ => isClosed_Icc)
  have hcpt : IsCompact (closure H) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closure hHbox
  have hmax : ∀ w : Fin N → Ω, ∃ h ∈ closure H,
      IsMaxOn (fun h : Ω → ℝ≥0 => (N : ℝ)⁻¹ * ∑ i, (h (w i) : ℝ)) (closure H) h := fun w =>
    hcpt.exists_isMaxOn (closure_nonempty_iff.2 hHne) (continuous_empSum w).continuousOn
  choose τ hτcl hτmax using hmax
  refine ⟨univ.image fun w => τ w ∘ π, fun f hf => ?_, fun y => ?_⟩
  · obtain ⟨w, -, rfl⟩ := mem_image.1 hf
    exact ⟨(measurable_of_finite (τ w)).comp hπ, fun x => ((hHbox (hτcl w)) (π x) trivial).2⟩
  · set s := empSupSet N F y with hs
    have hbdd := bddAbove_empZ hC y
    have hsH : ∀ h ∈ closure H, (N : ℝ)⁻¹ * ∑ i, (h (π (y i)) : ℝ) ≤ s := by
      intro h hh
      have hcl : IsClosed {h : Ω → ℝ≥0 | (N : ℝ)⁻¹ * ∑ i, (h (π (y i)) : ℝ) ≤ s} :=
        isClosed_le (continuous_empSum fun i => π (y i)) continuous_const
      refine closure_minimal (fun h' hh' => ?_) hcl hh
      exact le_ciSup (f := fun f : F => empZ N f.1 y) hbdd ⟨h' ∘ π, hh'.1⟩
    refine le_antisymm (empSup_le_of_forall (empSupSet_nonneg N F y) fun f hf => ?_) ?_
    · obtain ⟨w, -, rfl⟩ := mem_image.1 hf
      exact hsH (τ w) (hτcl w)
    · refine Real.iSup_le (fun f => ?_) (by unfold empSup; exact NNReal.coe_nonneg _)
      obtain ⟨h, hh, hfh⟩ := hfromH f.1 f.2
      set w : Fin N → Ω := fun i => π (y i)
      have h1 : empZ N f.1 y = (N : ℝ)⁻¹ * ∑ i, (h (w i) : ℝ) := by rw [hfh]; rfl
      have h2 := hτmax w (subset_closure hh)
      have h3 : empZ N (τ w ∘ π) y ≤ empSup N (univ.image fun w => τ w ∘ π) y :=
        empZ_le_empSup (mem_image_of_mem (fun w => τ w ∘ π) (mem_univ w)) y
      rw [h1]
      exact h2.trans h3

/-- **Theorem 1.3 with the finite-class constant, for classes through a finite partition**
(Park–Pham 2024, p. 1295 and the remark there). Let `ν` be a measure on a measurable space
`T`, `N : ℕ`, `π : T → Ω` measurable with `Ω` finite (a finite measurable partition of `T`),
and `F` any class (finite or not) of functions `f = h ∘ π` that is uniformly bounded, with
`E sup_{f ∈ F} Z_f > 0`. If Theorem 1.3 holds on `(T, ν, N)` with constant `L` for finite
classes, then the event `{sup_{f ∈ F} Z_f ≥ L E sup_{f ∈ F} Z_f}` has a cover by events
`{Z_g ≥ t}` of total probability at most `1/2`, with the same `L`. No probability or `N ≥ 1`
hypothesis is needed here: such conditions enter only through `hfin` (as in
`finiteClassCoverBound_2049`).

Suprema need not be attained; the class can be uncountable (every bounded class here is totally
bounded, but no loss in `L` occurs, unlike the general net argument). The proof replaces `F` by
the finite class of `exists_finset_empSup_eq_empSupSet`, which has the same supremum at every
sample. -/
theorem positiveEmpiricalCover_of_factorsThrough [MeasurableSpace T] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ν : Measure T} {N : ℕ} {L : ℝ}
    (hfin : FiniteClassCoverBound ν N L) {π : T → Ω} (hπ : Measurable π) {F : Set (T → ℝ≥0)}
    (hF : ∀ f ∈ F, ∃ h : Ω → ℝ≥0, f = h ∘ π) {C : ℝ≥0} (hC : ∀ f ∈ F, ∀ x, f x ≤ C)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N
      {y | L * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y} := by
  obtain ⟨F', hF', heq⟩ := exists_finset_empSup_eq_empSupSet hπ hF hC
    (nonempty_of_integral_empSupSet_pos hE) N
  have hfun : empSup N F' = empSupSet N F := funext heq
  rw [← hfun] at hE ⊢
  exact hfin F' (fun f hf => ⟨(hF' f hf).1, C, (hF' f hf).2⟩) hE

/-- Theorem 1.3 on a finite sample space with the finite-class constant: for `T` finite with
measurable singletons, any uniformly bounded class `F` (finite or not) with `E sup Z > 0`
inherits the finite-class constant `L` (the case `π = id`). -/
theorem positiveEmpiricalCover_of_finite [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T] {ν : Measure T} {N : ℕ} {L : ℝ}
    (hfin : FiniteClassCoverBound ν N L) {F : Set (T → ℝ≥0)} {C : ℝ≥0}
    (hC : ∀ f ∈ F, ∀ x, f x ≤ C)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N
      {y | L * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y} :=
  positiveEmpiricalCover_of_factorsThrough (Ω := T) hfin measurable_id
    (fun f _ => ⟨f, rfl⟩) hC hE

end FiniteDimensional

/-! ### Theorem 1.3 for countable classes totally bounded in `L^∞(ν)` -/

section EssNets

open MeasureTheory Filter

variable {T : Type} [MeasurableSpace T]

/-- Finite nets of a class `F` for the `ν`-essential-sup distance, with net elements bounded
measurable functions that need not lie in `F`: for every `δ > 0` a finite class `F'` such that
every `f ∈ F` lies below some `f' ∈ F'` up to `δ`, and every `f' ∈ F'` below some `f ∈ F` up to
`δ`, both `ν`-almost everywhere.

If `F` is a class of measurable, `ν`-essentially bounded functions that is totally bounded in
`L^∞(ν)` (the paper's space `L^∞(T)`, p. 1295), it has such nets: a `δ`-net `f_1, …, f_m ∈ F`
in the essential-sup norm, truncated as `min(f_j, ‖f_j‖_∞)` (bounded everywhere, equal to `f_j`
a.e.), is one. Uniform nets inside a class of bounded measurable functions are such nets
(`HasUniformNets.hasEssNets`). -/
def HasEssNets (ν : Measure T) (F : Set (T → ℝ≥0)) : Prop :=
  ∀ δ > 0, ∃ F' : Finset (T → ℝ≥0), (∀ f' ∈ F', Measurable f' ∧ ∃ C : ℝ≥0, ∀ x, f' x ≤ C) ∧
    (∀ f ∈ F, ∃ f' ∈ F', ∀ᵐ x ∂ν, (f x : ℝ) ≤ f' x + δ) ∧
    (∀ f' ∈ F', ∃ f ∈ F, ∀ᵐ x ∂ν, (f' x : ℝ) ≤ f x + δ)

/-- Uniform nets inside a class of bounded measurable functions are essential-sup nets. -/
lemma HasUniformNets.hasEssNets {F : Set (T → ℝ≥0)} (hnet : HasUniformNets F)
    (hF : ∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) (ν : Measure T) : HasEssNets ν F := by
  intro δ hδ
  obtain ⟨F', hsub, hF'⟩ := hnet δ hδ
  refine ⟨F', fun f' hf' => hF f' (hsub hf'), fun f hf => ?_, fun f' hf' =>
    ⟨f', hsub hf', Eventually.of_forall fun x => by linarith⟩⟩
  obtain ⟨f', hf', h⟩ := hF' f hf
  exact ⟨f', hf', Eventually.of_forall fun x => by linarith [(abs_le.1 (h x)).2]⟩

/-- Samples with some coordinate in a `ν`-null set form a `ν^{⊗N}`-null set. -/
lemma measure_pi_exists_mem_null {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ} {D : Set T}
    (hD : ν D = 0) : (Measure.pi fun _ : Fin N => ν) {y | ∃ i, y i ∈ D} = 0 := by
  have h : {y : Fin N → T | ∃ i, y i ∈ D} = ⋃ i, Function.eval i ⁻¹' D := by
    ext y; simp
  rw [h]
  exact measure_iUnion_null fun i => Measure.pi_eval_preimage_null _ hD

omit [MeasurableSpace T] in
/-- The event of the pair `(1_D, 1/N)` is `{some y_i ∈ D}`. -/
lemma one_div_le_empZ_indicator_iff {N : ℕ} (hN : 0 < N) {D : Set T} (y : Fin N → T) :
    1 / (N : ℝ) ≤ empZ N (D.indicator 1) y ↔ ∃ i, y i ∈ D := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · intro h
    by_contra hy
    push Not at hy
    have h0 : empZ N (D.indicator 1) y = 0 := by
      unfold empZ
      rw [sum_eq_zero fun i _ => by rw [Set.indicator_of_notMem (hy i)]; rfl, mul_zero]
    rw [h0] at h
    have : (0 : ℝ) < 1 / N := by positivity
    linarith
  · rintro ⟨i, hi⟩
    unfold empZ
    have h1 : (1 : ℝ) ≤ ∑ j, ((D.indicator 1 (y j) : ℝ≥0) : ℝ) := by
      have := single_le_sum (f := fun j => ((D.indicator 1 (y j) : ℝ≥0) : ℝ))
        (fun j _ => NNReal.coe_nonneg _) (mem_univ i)
      simp only [Set.indicator_of_mem hi, Pi.one_apply, NNReal.coe_one] at this
      exact this
    rw [one_div]
    calc (N : ℝ)⁻¹ = (N : ℝ)⁻¹ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

omit [MeasurableSpace T] in
lemma empZ_le_empZ_add_of_forall {N : ℕ} (hN : 0 < N) {f f' : T → ℝ≥0} {δ : ℝ}
    {y : Fin N → T} (h : ∀ i, (f (y i) : ℝ) ≤ f' (y i) + δ) :
    empZ N f y ≤ empZ N f' y + δ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold empZ
  calc (N : ℝ)⁻¹ * ∑ i, (f (y i) : ℝ) ≤ (N : ℝ)⁻¹ * ∑ i, ((f' (y i) : ℝ) + δ) := by
        gcongr with i
        exact h i
    _ = (N : ℝ)⁻¹ * ∑ i, (f' (y i) : ℝ) + δ := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
        field_simp

/-- **Null samples can be added to a cover.** If `B` has a cover, `D` is a measurable `ν`-null
set and every `y ∈ A` with no coordinate in `D` lies in `B`, then `A` has a cover: the samples
meeting `D` are covered by the pair `(1_D, 1/N)`, whose event has probability `0`. -/
theorem EmpiricalEventCover.of_subset_union_null {ν : Measure T} [IsProbabilityMeasure ν]
    {N : ℕ} {A B : Set (Fin N → T)} (hB : EmpiricalEventCover ν N B) (hN : 0 < N) {D : Set T}
    (hDm : MeasurableSet D) (hD0 : ν D = 0) (hA : ∀ y ∈ A, (∀ i, y i ∉ D) → y ∈ B) :
    EmpiricalEventCover ν N A := by
  classical
  obtain ⟨κ, hκ, g, t, hg, ht, hcov, hsum⟩ := hB
  set ν' := Measure.pi fun _ : Fin N => ν with hν'
  set g' : Option κ → T → ℝ≥0 := fun o => o.elim (D.indicator 1) g with hg'
  set t' : Option κ → ℝ := fun o => o.elim (1 / (N : ℝ)) t with ht'
  have hnone : ν' {y | t' none ≤ empZ N (g' none) y} = 0 := by
    refine measure_mono_null (fun y hy => ?_) (measure_pi_exists_mem_null (N := N) hD0)
    exact (one_div_le_empZ_indicator_iff hN y).1 hy
  refine ⟨Option κ, inferInstance, g', t', fun o => ?_, fun o => ?_, fun y hy => ?_, ?_⟩
  · cases o with
    | none => exact measurable_one.indicator hDm
    | some k => exact hg k
  · cases o with
    | none => show (0 : ℝ) < 1 / (N : ℝ); positivity
    | some k => exact ht k
  · by_cases hyD : ∀ i, y i ∉ D
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcov (hA y hy hyD))
      exact Set.mem_iUnion.2 ⟨some k, hk⟩
    · push Not at hyD
      exact Set.mem_iUnion.2 ⟨none, (one_div_le_empZ_indicator_iff hN y).2 hyD⟩
  · have hsupp : Function.support (fun o : Option κ => ν' {y | t' o ≤ empZ N (g' o) y}) ⊆
        Set.range some := by
      intro o ho
      cases o with
      | none => exact absurd hnone ho
      | some k => exact ⟨k, rfl⟩
    rw [← (Option.some_injective κ).tsum_eq hsupp]
    exact hsum

/-- **Exact transfer through an almost-sure finite reduction.** If a finite class `F'` of bounded
measurable functions has `sup_{F'} Z = S` at every sample avoiding a measurable `ν`-null set `D`,
and `E S > 0`, then the finite-class bound with constant `L` covers `{S ≥ L E S}` with the same
`L`. -/
theorem empiricalEventCover_of_eq_off_null {L : ℝ} {ν : Measure T} [IsProbabilityMeasure ν]
    {N : ℕ} (hN : 0 < N) (hfin : FiniteClassCoverBound ν N L) {S : (Fin N → T) → ℝ}
    {F' : Finset (T → ℝ≥0)} (hF' : ∀ f ∈ F', Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C)
    {D : Set T} (hDm : MeasurableSet D) (hD0 : ν D = 0)
    (heq : ∀ y : Fin N → T, (∀ i, y i ∉ D) → empSup N F' y = S y)
    (hE : 0 < ∫ y, S y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N {y | L * ∫ y, S y ∂(Measure.pi fun _ : Fin N => ν) ≤ S y} := by
  have hae : ∀ᵐ y ∂(Measure.pi fun _ : Fin N => ν), ∀ i, y i ∉ D := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) (measure_pi_exists_mem_null (N := N) hD0)
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hy ⊢
    exact hy
  have hint : ∫ y, empSup N F' y ∂(Measure.pi fun _ : Fin N => ν) =
      ∫ y, S y ∂(Measure.pi fun _ : Fin N => ν) :=
    integral_congr_ae (hae.mono fun y hy => heq y hy)
  refine (hfin F' hF' (hint ▸ hE)).of_subset_union_null hN hDm hD0 fun y hy hyD => ?_
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [hint, heq y hyD]
  exact hy

/-- **Theorem 1.3 for finite classes of essentially bounded functions, with the same constant**
(Park–Pham 2024, p. 1295, reading `F ⊆ L^∞(T)` as `ν`-essentially bounded). For a finite class
`F` of measurable functions `T → ℝ≥0`, each bounded `ν`-a.e. (not necessarily everywhere), with
`E sup_f Z_f > 0`, the finite-class bound with constant `L` (for everywhere bounded classes)
covers `{sup_f Z_f ≥ L E sup_f Z_f}` with the same `L`. The truncations `min(f, C)` agree with
`f` off a null set. -/
theorem positiveEmpiricalCover_of_aeBounded {L : ℝ} {ν : Measure T} [IsProbabilityMeasure ν]
    {N : ℕ} (hN : 0 < N) (hfin : FiniteClassCoverBound ν N L) {F : Finset (T → ℝ≥0)}
    (hF : ∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ᵐ x ∂ν, f x ≤ C)
    (hE : 0 < ∫ y, empSup N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N
      {y | L * ∫ y, empSup N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSup N F y} := by
  classical
  choose! Cf hCf using fun f (hf : f ∈ F) => (hF f hf).2
  set C : ℝ≥0 := F.sup Cf with hC
  set D : Set T := ⋃ f : F, {x | C < f.1 x} with hD
  have hDm : MeasurableSet D :=
    MeasurableSet.iUnion fun f => measurableSet_lt measurable_const (hF f.1 f.2).1
  have hD0 : ν D = 0 := by
    refine measure_iUnion_null fun f => measure_mono_null (fun x hx => ?_) (ae_iff.1 (hCf f.1 f.2))
    exact fun h => not_le.2 hx (h.trans (le_sup f.2))
  set tr : (T → ℝ≥0) → T → ℝ≥0 := fun f x => min (f x) C with htr
  refine empiricalEventCover_of_eq_off_null hN hfin (F' := F.image tr) (fun f hf => ?_) hDm hD0
    (fun y hy => ?_) hE
  · obtain ⟨f, hf', rfl⟩ := mem_image.1 hf
    exact ⟨(hF f hf').1.min measurable_const, C, fun x => min_le_right _ _⟩
  · have hyf : ∀ f ∈ F, ∀ i, tr f (y i) = f (y i) := fun f hf i => by
      have : ¬ C < f (y i) := fun h => hy i (Set.mem_iUnion.2 ⟨⟨f, hf⟩, h⟩)
      exact min_eq_left (not_lt.1 this)
    unfold empSup
    rw [Finset.sup_image]
    congr 1
    refine Finset.sup_congr rfl fun f hf => ?_
    simp only [Function.comp_apply]
    rw [sum_congr rfl fun i _ => hyf f hf i]

/-- **Theorem 1.3 for countable classes totally bounded in `L^∞(ν)`** (Park–Pham 2024, remark on
p. 1295, with the paper's essential-sup norm). Let `ν` be a probability on a measurable space
`T`, `N ≥ 1`, and `F` a countable class of measurable functions `T → ℝ≥0` with finite
essential-sup nets (`HasEssNets ν F`) and `E = E sup_{f ∈ F} Z_f > 0`. If Theorem 1.3 holds on
`(T, ν, N)` with constant `L₀ ≥ 0` for finite classes, then for every `L > L₀` the event
`{sup_{f ∈ F} Z_f ≥ L E}` is covered by events `{Z_g ≥ t}` of total probability at most `1/2`.

The members of `F`, and the class, need only be bounded off a `ν`-null set; the nets force
this. `sup_F Z_f` is the real supremum `empSupSet` (`0` where the family is unbounded); it is
measurable because `F` is countable, and integrable. Every sample at which the family is
unbounded has a coordinate in the null set `D` below, so the constructed cover contains it as
well: the cover also covers the event defined with the `[0, ∞]`-valued supremum.

Proof: a net `F'` for `δ = min((L - L₀) E / (L₀ + 1), E / 2)`; the countably many exceptional
null sets of the net inequalities have a null union `D`; off the samples meeting `D`,
`|sup_F Z - sup_{F'} Z| ≤ δ`, so `E sup_{F'} Z ∈ [E - δ, E + δ]` and the large event of `F` lies
in that of `F'` with `L₀`; the samples meeting `D` are covered by the single pair `(1_D, 1/N)`,
of probability `0`. Countability is used for the null union and for measurability. -/
theorem positiveEmpiricalCover_of_hasEssNets {L₀ L : ℝ} (hL₀ : 0 ≤ L₀) (hL : L₀ < L)
    {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N)
    (hfin : FiniteClassCoverBound ν N L₀) {F : Set (T → ℝ≥0)} (hFc : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) (hnet : HasEssNets ν F)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    EmpiricalEventCover ν N
      {y | L * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y} := by
  classical
  set ν' := Measure.pi fun _ : Fin N => ν with hν'
  set E := ∫ y, empSupSet N F y ∂ν' with hEdef
  set δ := min ((L - L₀) * E / (L₀ + 1)) (E / 2) with hδ
  have hδ0 : 0 < δ := lt_min (div_pos (mul_pos (by linarith) hE) (by linarith)) (by linarith)
  have hδ1 : (L₀ + 1) * δ ≤ (L - L₀) * E := by
    have := min_le_left ((L - L₀) * E / (L₀ + 1)) (E / 2)
    rw [← hδ, le_div_iff₀ (by linarith)] at this
    linarith
  have hδ2 : δ ≤ E / 2 := min_le_right _ _
  obtain ⟨F', hF'b, hup, hdown⟩ := hnet δ hδ0
  have : Countable F := hFc.to_subtype
  choose fu hfuF' hfuae using fun f : F => hup f.1 f.2
  choose fd hfdF hfdae using fun f' : F' => hdown f'.1 f'.2
  choose! Cf hCf using fun f' (hf' : f' ∈ F') => (hF'b f' hf').2
  set C' : ℝ≥0 := F'.sup Cf with hC'
  have hC'b : ∀ f' ∈ F', ∀ x, f' x ≤ C' := fun f' hf' x => (hCf f' hf' x).trans (le_sup hf')
  -- the exceptional null set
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
  -- the brackets off the samples meeting `D`
  have hgood : ∀ y : Fin N → T, (∀ i, y i ∉ D) →
      empSupSet N F y ≤ empSup N F' y + δ ∧ empSup N F' y ≤ empSupSet N F y + δ := by
    intro y hy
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
  have hae : ∀ᵐ y ∂ν', ∀ i, y i ∉ D := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) (measure_pi_exists_mem_null (N := N) hD0)
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hy ⊢
    exact hy
  -- integrability and the bracket for the expectations
  have hF'le : ∀ y, empSup N F' y ≤ C' := fun y =>
    empSup_le_of_forall C'.2 fun f hf => empZ_le_of_le (hC'b f hf) y
  have hmeas : Measurable (empSupSet N F) := by
    show Measurable fun y => ⨆ f : F, empZ N f.1 y
    exact Measurable.iSup fun f => measurable_empZ (hFm f.1 f.2)
  have hint : Integrable (empSupSet N F) ν' :=
    Integrable.of_bound hmeas.aestronglyMeasurable (C' + δ) (hae.mono fun y hy => by
      rw [Real.norm_of_nonneg (empSupSet_nonneg N F y)]
      linarith [(hgood y hy).1, hF'le y])
  have hint' : Integrable (empSup N F') ν' :=
    Integrable.of_bound (measurable_empSup fun f hf => (hF'b f hf).1).aestronglyMeasurable C'
      (Eventually.of_forall fun y => by
        have h0 : 0 ≤ empSup N F' y := by unfold empSup; exact NNReal.coe_nonneg _
        rw [Real.norm_of_nonneg h0]
        exact hF'le y)
  set E' := ∫ y, empSup N F' y ∂ν' with hE'def
  have hadd : ∫ y, (empSupSet N F y + δ) ∂ν' = E + δ := by
    rw [integral_add hint (integrable_const δ), integral_const]
    simp [hEdef]
  have hsub : ∫ y, (empSupSet N F y - δ) ∂ν' = E - δ := by
    rw [integral_sub hint (integrable_const δ), integral_const]
    simp [hEdef]
  have hE'le : E' ≤ E + δ := by
    have := integral_mono_ae (g := fun y => empSupSet N F y + δ) hint'
      (hint.add (integrable_const δ)) (hae.mono fun y hy => (hgood y hy).2)
    linarith
  have hE'ge : E - δ ≤ E' := by
    have := integral_mono_ae (f := fun y => empSupSet N F y - δ)
      (hint.sub (integrable_const δ)) hint'
      (hae.mono fun y hy => by have := (hgood y hy).1; simp only; linarith)
    linarith
  have hE'pos : 0 < E' := by linarith
  refine (hfin F' (fun f hf => hF'b f hf) hE'pos).of_subset_union_null hN hDm hD0
    fun y hy hyD => ?_
  simp only [Set.mem_ofPred_eq] at hy ⊢
  have h1 := (hgood y hyD).1
  have h3 : L₀ * E' ≤ L₀ * (E + δ) := mul_le_mul_of_nonneg_left hE'le hL₀
  nlinarith

end EssNets

/-! ### Non-vacuity -/

section Examples

open MeasureTheory Filter

/-- The suprema of a collection and of its closure agree. -/
lemma supSumSet_closure {X : Type*} {Λ : Set (X → ℝ≥0)} (A : Finset X) :
    supSumSet (closure Λ) A = supSumSet Λ A :=
  le_antisymm (iSup₂_le fun _ hl => coe_sum_le_supSumSet_of_mem_closure hl A)
    (iSup₂_le fun _ hl => coe_sum_le_supSumSet (subset_closure hl) A)

/-- The open unit box `{λ : λ_i < 1 for all i}` on `Fin 1`: an infinite collection whose
suprema are not attained. -/
def openUnitBoxWeights : Set (Fin 1 → ℝ≥0) := {l | ∀ i, l i < 1}

lemma closure_openUnitBoxWeights : closure openUnitBoxWeights = unitBoxWeights := by
  have h : openUnitBoxWeights = Set.univ.pi fun _ => Set.Iio (1 : ℝ≥0) := by
    ext l; simp [openUnitBoxWeights]
  rw [h, closure_pi_set]
  rw [closure_Iio' (a := (1 : ℝ≥0)) ⟨0, zero_lt_one⟩]
  ext l
  exact ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

lemma supSumSet_openUnitBoxWeights (A : Finset (Fin 1)) :
    supSumSet openUnitBoxWeights A = (A.card : ℝ≥0∞) := by
  rw [← supSumSet_closure, closure_openUnitBoxWeights, supSumSet_unitBoxWeights]

/-- Non-vacuity of `isPSmall_largeSupFamilySet_2048` (Theorem 1.2 for arbitrary `Λ` with the
finite-collection constant `L = 2048`): for `X = Fin 1`, `p = 1/4096` and the open unit box `Λ`,
no `λ ∈ Λ` attains `sup_Λ ∑_{i ∈ X} λ_i = 1`, the expectation is `1/4096` (positive and
finite), the family of Theorem 1.2 contains `X`, and it is `p`-small. -/
theorem selectorSet_exact_example :
    (∀ l ∈ openUnitBoxWeights, ((∑ i, l i : ℝ≥0) : ℝ≥0∞) < supSumSet openUnitBoxWeights univ) ∧
      0 < expSupSet (1 / 4096 : ℝ) openUnitBoxWeights ∧
      expSupSet (1 / 4096 : ℝ) openUnitBoxWeights ≠ ⊤ ∧
      univ ∈ largeSupFamilySet (1 / 4096 : ℝ) 2048 openUnitBoxWeights ∧
      IsPSmall (1 / 4096 : ℝ) (largeSupFamilySet (1 / 4096 : ℝ) 2048 openUnitBoxWeights) := by
  have hsup : ∀ A, supSumSet openUnitBoxWeights A = supSumSet unitBoxWeights A := fun A => by
    rw [← supSumSet_closure, closure_openUnitBoxWeights]
  have hexp : expSupSet (1 / 4096 : ℝ) openUnitBoxWeights =
      expSupSet (1 / 4096 : ℝ) unitBoxWeights := by
    simp only [expSupSet, hsup]
  have hfam : largeSupFamilySet (1 / 4096 : ℝ) 2048 openUnitBoxWeights =
      largeSupFamilySet (1 / 4096 : ℝ) 2048 unitBoxWeights := by
    ext S; simp only [largeSupFamilySet, mem_filter, hexp, hsup]
  obtain ⟨hpos, htop, hmem, -⟩ := selectorSet_example
  refine ⟨fun l hl => ?_, hexp ▸ hpos, hexp ▸ htop, hfam ▸ hmem,
    isPSmall_largeSupFamilySet_2048 (by norm_num) (by norm_num) (hexp ▸ hpos) (hexp ▸ htop)⟩
  rw [supSumSet_openUnitBoxWeights, card_univ, Fintype.card_fin, Fin.sum_univ_one, Nat.cast_one]
  exact_mod_cast hl 0

/-- Non-vacuity of `positiveEmpiricalCover_of_finite` (Theorem 1.3 with the finite-class constant
`L = 2049` for an infinite class on a finite space): for `T = Bool`, `ν = Bernoulli(1/4096)`,
`N = 1` and the infinite class `{(n / (n + 1)) 1_{true} : n ∈ ℕ}` (supremum not attained), the
expectation is positive, the sample `(true)` lies in the large-supremum event with `L = 2049`,
and the event has a cover with the same `L`. -/
theorem positiveEmpiricalCover_finite_example :
    0 < ∫ y, empSupSet 1 ratioClass y ∂(Measure.pi fun _ : Fin 1 => exBernMeasure) ∧
      2049 * ∫ y, empSupSet 1 ratioClass y ∂(Measure.pi fun _ : Fin 1 => exBernMeasure) ≤
        empSupSet 1 ratioClass (fun _ => true) ∧
      EmpiricalEventCover exBernMeasure 1
        {y | 2049 * ∫ y, empSupSet 1 ratioClass y ∂(Measure.pi fun _ : Fin 1 => exBernMeasure) ≤
          empSupSet 1 ratioClass y} := by
  have hC : ∀ f ∈ ratioClass, ∀ x, f x ≤ 1 := fun f hf b =>
    (ratioClass_le hf b).trans (by cases b <;> simp [exIndTrue])
  have hfalse : empSupSet 1 ratioClass (fun _ => false) = 0 := by
    refine le_antisymm (Real.iSup_le (fun f => ?_) le_rfl) (empSupSet_nonneg _ _ _)
    have := ratioClass_le f.2 false
    simp only [exIndTrue, Bool.false_eq_true, ite_false, nonpos_iff_eq_zero] at this
    simp [empZ, this]
  have htrue : (1 : ℝ) / 2 ≤ empSupSet 1 ratioClass (fun _ => true) := by
    have h := le_ciSup (f := fun f : ratioClass => empZ 1 f.1 (fun _ => true))
      (bddAbove_empZ hC _) ⟨_, ⟨1, rfl⟩⟩
    have hv : empZ 1 (fun b : Bool => if b then ((1 : ℕ) : ℝ≥0) / ((1 : ℕ) + 1) else 0)
        (fun _ => true) = 1 / 2 := by
      simp [empZ]; norm_num
    rw [hv] at h
    exact h
  have hE := (integral_exBernMeasure (empSupSet 1 ratioClass)).2
  rw [hfalse] at hE
  have hpos : 0 < ∫ y, empSupSet 1 ratioClass y ∂(Measure.pi fun _ : Fin 1 => exBernMeasure) := by
    rw [hE]; linarith
  refine ⟨hpos, by rw [hE]; linarith, ?_⟩
  exact positiveEmpiricalCover_of_finite (finiteClassCoverBound_2049 exBernMeasure one_pos) hC hpos

/-- Weights `1/4096`, `4095/4096`, `0` on `Fin 3`. -/
noncomputable def exNullWeight : Fin 3 → ℝ := ![1 / 4096, 4095 / 4096, 0]

lemma exNullWeight_nonneg (x : Fin 3) : 0 ≤ exNullWeight x := by
  fin_cases x <;> norm_num [exNullWeight]

lemma sum_exNullWeight : ∑ x, exNullWeight x = 1 := by
  simp [exNullWeight, Fin.sum_univ_three]; norm_num

/-- The probability on `Fin 3` with masses `exNullWeight`; the point `2` is `ν`-null. -/
noncomputable def exNullMeasure : Measure (Fin 3) :=
  (PMF.ofFintype (fun x => ENNReal.ofReal (exNullWeight x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => exNullWeight_nonneg x, sum_exNullWeight,
      ENNReal.ofReal_one])).toMeasure

instance : IsProbabilityMeasure exNullMeasure := by
  unfold exNullMeasure; infer_instance

lemma exNullMeasure_singleton (x : Fin 3) :
    (exNullMeasure (id ⁻¹' {x})).toReal = exNullWeight x := by
  unfold exNullMeasure
  rw [Set.preimage_id, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (exNullWeight_nonneg x)]

lemma exNullMeasure_two : exNullMeasure {2} = 0 := by
  unfold exNullMeasure
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 2), PMF.ofFintype_apply]
  simp [exNullWeight]

/-- Expectations of functions of one draw from `exNullMeasure`. -/
lemma integral_exNullMeasure (h : (Fin 1 → Fin 3) → ℝ) :
    ∫ y, h y ∂(Measure.pi fun _ : Fin 1 => exNullMeasure) =
      1 / 4096 * h (fun _ => 0) + 4095 / 4096 * h (fun _ => 1) := by
  have h' := integrable_integral_pi_comp exNullMeasure measurable_id (N := 1) h
  simp only [id] at h'
  rw [h'.2, ← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  simp only [Fin.sum_univ_three, Equiv.funUnique_symm_apply, Fin.prod_univ_one,
    exNullMeasure_singleton]
  have hu : ∀ b : Fin 3, (uniqueElim b : Fin 1 → Fin 3) = fun _ => b := fun b =>
    funext fun i => by rw [Subsingleton.elim i default, uniqueElim_default]
  simp [exNullWeight, hu]

/-- The countable class `f_n = (n / (n + 1)) 1_{0} + n 1_{2}` on `Fin 3`: each member is bounded,
the class is not uniformly bounded (so it has no uniform nets), and it has essential-sup nets for
`exNullMeasure`, which gives the point `2` mass `0`. -/
noncomputable def nullClassFn (n : ℕ) : Fin 3 → ℝ≥0 :=
  ![(n : ℝ≥0) / (n + 1), 0, (n : ℝ≥0)]

/-- The class `{nullClassFn n : n ∈ ℕ}`. -/
noncomputable def nullClass : Set (Fin 3 → ℝ≥0) := Set.range nullClassFn

/-- The indicator of the point `0` of `Fin 3`. -/
noncomputable def exIndZero : Fin 3 → ℝ≥0 := ![1, 0, 0]

lemma ae_exNullMeasure {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) : ∀ᵐ x ∂exNullMeasure, P x := by
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) exNullMeasure_two
  fin_cases x
  · exact absurd h0 hx
  · exact absurd h1 hx
  · rfl

lemma hasEssNets_nullClass : HasEssNets exNullMeasure nullClass := by
  intro δ hδ
  refine ⟨{exIndZero}, fun f hf => ?_, ?_, ?_⟩
  · rw [mem_singleton.1 hf]
    exact ⟨measurable_of_countable _, 1, fun x => by fin_cases x <;> simp [exIndZero]⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨exIndZero, mem_singleton_self _, ae_exNullMeasure ?_ ?_⟩
    · have : (n : ℝ≥0) / (n + 1) ≤ 1 := ratio_le_one n
      simp only [nullClassFn, exIndZero, Matrix.cons_val_zero]
      have : ((n : ℝ≥0) / (n + 1) : ℝ) ≤ 1 := by exact_mod_cast this
      push_cast at this ⊢
      linarith
    · simp [nullClassFn, exIndZero, hδ.le]
  · intro f' hf'
    rw [mem_singleton.1 hf']
    set M := ⌈1 / δ⌉₊
    refine ⟨nullClassFn M, ⟨M, rfl⟩, ae_exNullMeasure ?_ ?_⟩
    · simp only [nullClassFn, exIndZero, Matrix.cons_val_zero, NNReal.coe_one, NNReal.coe_div,
        NNReal.coe_natCast, NNReal.coe_add]
      have hM : (1 : ℝ) / δ ≤ M := Nat.le_ceil _
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      have h1 : 1 - (M : ℝ) / (M + 1) = 1 / (M + 1) := by field_simp; ring
      have h3 : (1 : ℝ) / (M + 1) ≤ δ := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hδ] at hM
        nlinarith
      linarith
    · simp [nullClassFn, exIndZero, hδ.le]

lemma nullClassFn_le (n : ℕ) (x : Fin 3) : nullClassFn n x ≤ n + 1 := by
  fin_cases x
  · exact (ratio_le_one n).trans (by simp)
  · simp [nullClassFn]
  · simp [nullClassFn]

lemma not_hasUniformNets_nullClass : ¬ HasUniformNets nullClass := by
  intro hnet
  obtain ⟨C, hC⟩ := hnet.exists_bound fun f hf => by
    obtain ⟨n, rfl⟩ := hf
    exact ⟨n + 1, nullClassFn_le n⟩
  have h := hC _ ⟨⌈C⌉₊ + 1, rfl⟩ 2
  simp only [nullClassFn] at h
  have h1 : (C : ℝ≥0) ≤ ⌈C⌉₊ := Nat.le_ceil C
  have h2 : ((⌈C⌉₊ + 1 : ℕ) : ℝ≥0) ≤ C := by simpa using h
  push_cast at h2
  have := h1.trans_lt (lt_add_one (⌈C⌉₊ : ℝ≥0))
  exact absurd h2 (not_le.2 this)

/-- Non-vacuity of `positiveEmpiricalCover_of_hasEssNets` (Theorem 1.3 for countable classes
totally bounded in `L^∞(ν)`, `L = 1394`): for `T = Fin 3`, `ν` with masses `1/4096`, `4095/4096`,
`0`, `N = 1` and the countable class `{(n / (n + 1)) 1_{0} + n 1_{2} : n ∈ ℕ}` (members bounded,
class not uniformly bounded, so without uniform nets, and supremum at the sample `(0)` not
attained), every hypothesis holds, the sample `(0)` lies in the large-supremum event, and the
event has a cover. `positiveEmpiricalCover_of_hasUniformNets` does not apply to this class. -/
theorem positiveEmpiricalCover_hasEssNets_example :
    nullClass.Countable ∧ (∀ f ∈ nullClass, Measurable f) ∧
      HasEssNets exNullMeasure nullClass ∧ ¬ HasUniformNets nullClass ∧
      0 < ∫ y, empSupSet 1 nullClass y ∂(Measure.pi fun _ : Fin 1 => exNullMeasure) ∧
      1394 * ∫ y, empSupSet 1 nullClass y ∂(Measure.pi fun _ : Fin 1 => exNullMeasure) ≤
        empSupSet 1 nullClass (fun _ => 0) ∧
      EmpiricalEventCover exNullMeasure 1
        {y | 1394 * ∫ y, empSupSet 1 nullClass y ∂(Measure.pi fun _ : Fin 1 => exNullMeasure) ≤
          empSupSet 1 nullClass y} := by
  have hm : ∀ f ∈ nullClass, Measurable f := fun f _ => measurable_of_countable _
  have hone : empSupSet 1 nullClass (fun _ => 1) = 0 := by
    refine le_antisymm (Real.iSup_le (fun f => ?_) le_rfl) (empSupSet_nonneg _ _ _)
    obtain ⟨n, hn⟩ := f.2
    rw [← hn]
    simp [empZ, nullClassFn]
  have hzero : (1 : ℝ) / 2 ≤ empSupSet 1 nullClass (fun _ => 0) := by
    have hb : BddAbove (Set.range fun f : nullClass => empZ 1 f.1 (fun _ => 0)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨⟨f, n, rfl⟩, rfl⟩
      have : ((n : ℝ≥0) / (n + 1) : ℝ) ≤ 1 := by exact_mod_cast ratio_le_one n
      simp only [empZ, nullClassFn, Matrix.cons_val_zero]
      push_cast at this ⊢
      simpa using this
    have h := le_ciSup hb ⟨nullClassFn 1, ⟨1, rfl⟩⟩
    have hv : empZ 1 (nullClassFn 1) (fun _ => 0) = 1 / 2 := by
      simp [empZ, nullClassFn]; norm_num
    rw [hv] at h
    exact h
  have hE := integral_exNullMeasure (empSupSet 1 nullClass)
  rw [hone] at hE
  have hpos : 0 < ∫ y, empSupSet 1 nullClass y ∂(Measure.pi fun _ : Fin 1 => exNullMeasure) := by
    rw [hE]; linarith
  refine ⟨Set.countable_range _, hm, hasEssNets_nullClass, not_hasUniformNets_nullClass, hpos,
    by rw [hE]; linarith, ?_⟩
  exact positiveEmpiricalCover_of_hasEssNets (L₀ := 2787 / 2) (by norm_num) (by norm_num) one_pos
    (finiteClassCoverBound_of_lt (by norm_num) exNullMeasure one_pos) (Set.countable_range _) hm
    hasEssNets_nullClass hpos

/-- A product of Dirac masses is the Dirac mass at the product point. -/
lemma measure_pi_dirac {ι α : Type*} [Fintype ι] [MeasurableSpace α] (a : ι → α) :
    Measure.pi (fun i => Measure.dirac (a i)) = Measure.dirac a := by
  classical
  refine (Measure.pi_eq (μ := fun i => Measure.dirac (a i)) fun s hs => ?_)
  rw [Measure.dirac_apply' a (MeasurableSet.univ_pi hs)]
  simp only [Measure.dirac_apply' _ (hs _)]
  by_cases h : ∀ i, a i ∈ s i
  · rw [Set.indicator_of_mem (show a ∈ Set.univ.pi s from fun i _ => h i)]
    simp [Set.indicator_of_mem (h _)]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have ha : a ∉ Set.univ.pi s := fun hmem => hi (hmem i (Set.mem_univ i))
    rw [Set.indicator_of_notMem ha, Finset.prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)]

/-- The unbounded function `n ↦ n + 1` on `ℕ`. -/
def exSucc : ℕ → ℝ≥0 := fun n => n + 1

/-- Non-vacuity of `positiveEmpiricalCover_of_aeBounded` (Theorem 1.3, `F ⊆ L^∞(ν)` read as
`ν`-essentially bounded, with the finite-class constant `L = 2049`): for `T = ℕ`, `ν = δ_0`,
`N = 1` and `F = {n ↦ n + 1}`, the function is unbounded but `ν`-essentially bounded,
`E sup Z = 1`, the large-supremum event contains the sample `(2048)`, and it has a cover. -/
theorem positiveEmpiricalCover_aeBounded_example :
    (¬ ∃ C : ℝ≥0, ∀ n, exSucc n ≤ C) ∧ (∀ᵐ n ∂(Measure.dirac 0), exSucc n ≤ 1) ∧
      ∫ y, empSup 1 {exSucc} y ∂(Measure.pi fun _ : Fin 1 => Measure.dirac 0) = 1 ∧
      (fun _ => 2048) ∈ {y : Fin 1 → ℕ | 2049 * ∫ y, empSup 1 {exSucc} y
          ∂(Measure.pi fun _ : Fin 1 => Measure.dirac 0) ≤ empSup 1 {exSucc} y} ∧
      EmpiricalEventCover (Measure.dirac 0) 1
        {y | 2049 * ∫ y, empSup 1 {exSucc} y ∂(Measure.pi fun _ : Fin 1 => Measure.dirac 0) ≤
          empSup 1 {exSucc} y} := by
  have hval : ∀ y : Fin 1 → ℕ, empSup 1 {exSucc} y = (y 0 : ℝ) + 1 := fun y => by
    simp [empSup, exSucc]
  have hE : ∫ y, empSup 1 {exSucc} y ∂(Measure.pi fun _ : Fin 1 => Measure.dirac 0) = 1 := by
    rw [measure_pi_dirac (fun _ : Fin 1 => (0 : ℕ)), integral_dirac, hval]
    simp
  have hae : ∀ᵐ n ∂(Measure.dirac (0 : ℕ)), exSucc n ≤ 1 :=
    (ae_dirac_iff (MeasurableSet.of_discrete)).2 (by simp [exSucc])
  refine ⟨fun ⟨C, hC⟩ => ?_, hae, hE, ?_, ?_⟩
  · have h := hC ⌈C⌉₊
    have h1 : (C : ℝ≥0) ≤ ⌈C⌉₊ := Nat.le_ceil C
    simp only [exSucc] at h
    have := h1.trans_lt (lt_add_one (⌈C⌉₊ : ℝ≥0))
    exact absurd h (not_le.2 (this.trans_le' le_rfl))
  · simp only [Set.mem_ofPred_eq]
    rw [hE, hval]
    norm_num
  · refine positiveEmpiricalCover_of_aeBounded one_pos
      (finiteClassCoverBound_2049 (Measure.dirac 0) one_pos) (fun f hf => ?_) (by rw [hE]; norm_num)
    rw [mem_singleton.1 hf]
    exact ⟨measurable_of_countable _, 1, hae⟩

end Examples

end EmpiricalProcess.ParkPham
