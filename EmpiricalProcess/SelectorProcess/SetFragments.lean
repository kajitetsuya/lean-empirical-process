/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SelectorProcess.Fragments

/-!
# Park and Pham (2024): the paper's proof of Theorem 1.5 (Section 2.2, sets)

J. Park and H. T. Pham, *On a conjecture of Talagrand on selector processes and a consequence on
positive empirical processes*, Ann. of Math. (2) 199 (2024), 1293–1321, Section 2,
pp. 1299–1307. The predicates `SelectorConjectureBound` (Theorem 1.2), `SelectorMeanBound`
(Theorem 1.4) and `SelectorRandomSubsetBound` (Theorem 1.5), the set-case Definitions 2.3 and 2.5
(`IsFragment`, `IsFeasible`, `IsMinFragment`, in the level encoding `λ_S(x) = 100^{-lev S x}`)
and the multiset machinery of Section 3.3 (`IsMinMultisetFragment` and Propositions 3.6–3.9) are
those of the companion files on this paper.

## Setting

`X` is a finite set with `n = |X|`, `p ≥ 0`, and `W` ranges over the `w`-element subsets of `X`.
A set `A ⊆ X` is identified with its indicator multiset `1_A` (`setIndicator`). For indicator
multisets, Definitions 3.4–3.5 of the paper (multisets) reduce to Definitions 2.3 and 2.5 (sets):
`isFeasible_iff_isMultisetFeasible`, `isFragment_iff_isMultisetFragment` and
`isMinFragment_iff_isMinMultisetFragment` (every multiset fragment of an indicator multiset is an
indicator multiset). The arguments of Propositions 2.6–2.8 are therefore those of Propositions
3.6–3.8 specialized to multiplicities `0` and `1`; the counting of Lemma 2.9 (uniform `W`, cost
`p^{|U|}`) is proved directly here (not via Lemma 3.10). After the processing steps the family
is indexed by the original sets
(`Sf S ⊆ S`, levels `lev S x`), since two members may be processed to the same set with
different levels; Lemma 2.9 is stated for such indexed families and, as a corollary, for a family
of distinct sets with `IsMinFragment`.

## Main results

* Minimum fragments, set form: `exists_isMinFragment` (existence, index at most any bound on the
  levels, p. 1303), **Proposition 2.7** (`IsMinFragment.nine_tenths_le`, `|T| ≥ .9 n_b`),
  `IsMinFragment.card_le_lowCount` (`|T| ≤ n_b`) and `IsMinFragment.level_nonempty` (the level
  `b_T` of `S` is nonempty, used tacitly in Lemma 2.9). Propositions 2.6 and 2.8 are
  `minFragment_eq` and `not_isFragment_neg_one` of the companion file.
* **Observations 2.1–2.2**, set form: `exists_setLevelReduction`.
* **Lemma 2.9** with explicit constants: `sum_bad_setMinFragmentCover_le` (indexed family) and
  `sum_bad_isMinFragmentCover_le` (distinct sets): for `96 √(n p / w) ≤ 1`,
  `∑_{W bad} ∑_{U ∈ U(W)} p^{|U|} ≤ 96 √(n p / w) C(n, w)`, i.e. `J^{-c} C(n, w)` with `c = 1/2`
  and the factor `96` for `w = J n p`. The core estimate for one class of fragments (Steps 1–2,
  p. 1306) is `sum_setMinFragmentClass_le`; Step 1 is `choose_add_mul_pow_le_choose_mul`.
* **Theorem 1.5** by the paper's route: `selectorRandomSubsetAvg_ge_of_minFragments` (average at
  least `1/40000` for every `K ≥ 10^6 + 2`) and `selectorRandomSubsetBound_of_minFragments`
  (`SelectorRandomSubsetBound K` for `K ≥ 10^6 + 2`).
* **Theorem 1.5 implies Theorem 1.4** (p. 1300): `mul_card_mul_le_sum_muP_famSup` (averaged
  form), `div_two_mul_le_sum_muP_famSup`, `selectorMeanBound_of_selectorRandomSubsetBound`
  (`L' = 2 · 10^{11} K` for `K ≥ 3`; the paper: `L' = 4 · 10^{11} K`).
* **Theorem 1.4** by the paper's route: `selectorMeanBound_of_minFragments`,
  `L' = 80000 (10^6 + 2) ≈ 8.0 · 10^{10}`; **Theorem 1.2** by the paper's route:
  `selectorConjectureBound_of_minFragments`, every `L > 80000 (10^6 + 2)`.

Comparison of constants: the route through the Key Lemma of Bednorz, Martynek and Meller in the
companion files gives `K = 64` (Theorem 1.5, average `≥ 1/4`), `L' = 1024` (Theorem 1.4) and every
`L > 1024` (Theorem 1.2), far better than the paper's route.

## Deviations

* "Bad" is taken for the processed weights with threshold `θ = 1/20000`
  (`∑_{x ∈ S' ∩ W} 100^{-lev S x} < θ` for every member), weights at least `100 θ = 1/200`; the
  paper uses `max_S ∑_{i ∈ S ∩ W} λ_S(i) < 10^{-10}` with weights at least `100^{-4}`. A `W` that
  is not bad has `max_S ∑_{i ∈ S ∩ W} λ_S(i) ≥ θ`.
* Processing: as in the companion multiset processing, weights are capped and rounded to
  `100^{-j}` (Observation 2.1) and every level `j` with fewer than `j` elements is removed, in
  place of the conditions (17)–(18) and (20)–(21); the sum over partial profiles is then bounded by
  geometric sums (`sum_pow_profileSum_le`) instead of a count of legal profiles.
* In Lemma 2.9 the class bound `C(n, w) (n p / w)^t 2^{n_b}` is relaxed to
  `C(n, w) (n p / w)^t 4^{n_b}`,
  and `t ≥ n_b / 2` is used in place of `t ≥ .9 n_b` (`sum_pow_mul_four_pow_le`).
* Harmless generalizations inherited from the companion definitions: fragment indices `b` are
  not bounded above by `τ` in `IsFragment`, and `IsFeasible` is used also for `b = -1`.
* Theorem 1.5: `p < 1` is not needed; the size of `W` is `min(⌊K n p⌋, n)` (the convention of
  `SelectorRandomSubsetBound`; the capped case is immediate).
* Theorem 1.4 from Theorem 1.5: the paper conditions on `|X_p| ≥ max(⌊n p⌋, 1)` and cites the
  median bound `P(|X_p| ≥ ⌊n p⌋) ≥ 1/2` (Lord 2010). Here the slice comparison
  `min_mul_choose_mul_sum_le` (the paper's "picking a `γ`-fraction" of a uniform set) and the
  bound `E min(|X_p|, w) ≥ n p / 2` (from `min(k, w) ≥ k - k² / (4w)` and the second moment) are
  used instead: no median bound is needed and the cases `n p ≥ 1`, `n p < 1` are not separated.

## Findings on the source (Section 2)

* The last display of the proof of Lemma 2.9 (p. 1307) bounds
  `∑_{b ≥ 0} ∑_{s_b legal} (J/4)^{-.9 n_b}` by `∏_{j ∈ [τ]} (1 + a_j) - 1`. Zero entries are
  legal, so the sum includes the all-zero partial profile (contribution `1` for every `b`, so the
  left side is at least `τ + 1`), and a profile ending in zero entries is counted again for every
  larger `b`. The classes with zero level-`b` entry are empty (`IsMinFragment.level_nonempty`,
  `IsMinMultisetFragment.levelCount_ne_zero`), and restricting to `s_b ≠ 0` makes the bound
  correct. This is the same gap as in Lemma 3.10 (p. 1319).
* The count "the number of possibilities for legal `s_b` is at most
  `∏_{j ≤ b} log_100(2 · 100^4 (j+1)^2)`" (p. 1307) fails. The per-level count already fails at
  `j = 4`: the nonzero legal values are `1, 100, …, 100^4` (five), against
  `log_100(2 · 100^4 · 25) ≈ 4.85`. The product of the counts (zero entries included) first
  exceeds the product of the logarithms at `b = 9`; for `b ≤ 8` the product bound still holds.
* The inequality `n_b ≥ ∑_{j ≤ b} max{1, 100^j / (100^4 (j+1)^2)}` (p. 1307, "using the lower
  bound on `s_j` in (20)") fails for profiles with zero entries: for `b = 1`, `s_0 = 0`,
  `s_1 = 1` (legal), `n_b = 1` while the right side is `2`. Only the nonzero levels satisfy (20);
  the product form `∏_j (1 + a_j)` accounts for this, so only the stated inequality is wrong.
* Observation 2.2 (p. 1302): rounding `s_j` down to a power of `100` after removing the levels with
  `s_j < 100^j / (100^4 (j+1)^2)` can break that lower bound (`j = 10`, `s_j = 9 · 10^9 ≥
  10^{12} / 121`, rounded to `10^8`); it holds only with an extra factor `1/100`.
* All four affect constants or presentation only; the steps here avoid them.
-/

open Finset

namespace EmpiricalProcess.SelectorProcess

open scoped NNReal

/-! ### Indicator multisets -/

section Indicator

variable {X : Type*} [DecidableEq X]

/-- The indicator multiset `1_A` of a set `A` (multiplicity `1` on `A`, `0` off `A`). -/
def setIndicator (A : Finset X) (x : X) : ℕ := if x ∈ A then 1 else 0

lemma setIndicator_le_one (A : Finset X) (x : X) : setIndicator A x ≤ 1 := by
  unfold setIndicator
  split_ifs <;> omega

lemma setIndicator_pos_iff {A : Finset X} {x : X} : 0 < setIndicator A x ↔ x ∈ A := by
  unfold setIndicator
  split_ifs with h <;> simp [h]

lemma setIndicator_union {A B : Finset X} (h : Disjoint A B) :
    setIndicator (A ∪ B) = setIndicator A + setIndicator B := by
  funext x
  simp only [setIndicator, Pi.add_apply, mem_union]
  by_cases hA : x ∈ A
  · have hB : x ∉ B := disjoint_left.1 h hA
    simp [hA, hB]
  · by_cases hB : x ∈ B <;> simp [hA, hB]

lemma min_setIndicator (A B : Finset X) (x : X) :
    min (setIndicator A x) (setIndicator B x) = setIndicator (A ∩ B) x := by
  simp only [setIndicator, mem_inter]
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

/-- `U ⊆ S \ W` in indicator form: `1_U ≤ 1_S - 1_W` pointwise (truncated subtraction). -/
lemma subset_sdiff_iff_setIndicator_le {U S W : Finset X} :
    U ⊆ S \ W ↔ ∀ x, setIndicator U x ≤ setIndicator S x - setIndicator W x := by
  constructor
  · intro h x
    by_cases hx : x ∈ U
    · have := mem_sdiff.1 (h hx)
      simp [setIndicator, hx, this.1, this.2]
    · simp [setIndicator, hx]
  · intro h x hx
    have := h x
    rw [mem_sdiff]
    by_cases hS : x ∈ S <;> by_cases hW : x ∈ W <;> simp_all [setIndicator]

variable [Fintype X]

lemma sum_setIndicator (A : Finset X) : ∑ x, setIndicator A x = A.card := by
  simp only [setIndicator]
  rw [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]

lemma sum_setIndicator_mul {R : Type*} [Semiring R] (A : Finset X) (f : X → R) :
    ∑ x, (setIndicator A x : R) * f x = ∑ x ∈ A, f x := by
  rw [← univ_inter A, ← sum_ite_mem]
  refine sum_congr rfl fun x _ => ?_
  simp only [setIndicator]
  split_ifs <;> simp_all

/-- A multiset below `1_S - 1_W` is the indicator of a subset of `S \ W`. -/
lemma eq_setIndicator_of_le_sub {U : X → ℕ} {S W : Finset X}
    (h : ∀ x, U x ≤ setIndicator S x - setIndicator W x) :
    U = setIndicator (univ.filter fun x => 0 < U x) ∧
      (univ.filter fun x => 0 < U x) ⊆ S \ W := by
  have h1 : ∀ x, U x ≤ 1 := fun x => (h x).trans ((Nat.sub_le _ _).trans (setIndicator_le_one S x))
  refine ⟨funext fun x => ?_, ?_⟩
  · have := h1 x
    simp only [setIndicator, mem_filter, mem_univ, true_and]
    split_ifs <;> omega
  · rw [subset_sdiff_iff_setIndicator_le]
    intro x
    have hx := h x
    simp only [setIndicator, mem_filter, mem_univ, true_and] at hx ⊢
    split_ifs at hx ⊢ <;> omega

end Indicator

/-! ### Levels of indicator families -/

section Levels

variable {ι X : Type*} [Fintype X] [DecidableEq X]

/-- For an indexed family of sets `S_i`, the level counts of the indicator multisets are the
sizes `s_j = |S_j| = |{x ∈ S_i : lev i x = j}|` (Park–Pham 2024, p. 1302). -/
lemma multisetLevelCount_setIndicator (Sf : ι → Finset X) (lev : ι → X → ℕ) (i : ι) (j : ℕ) :
    multisetLevelCount (fun i => setIndicator (Sf i)) lev i j =
      ((Sf i).filter fun x => lev i x = j).card := by
  rw [← sum_setIndicator]
  unfold multisetLevelCount
  refine sum_congr rfl fun x _ => ?_
  simp only [setIndicator, mem_filter]
  split_ifs <;> simp_all

omit [Fintype X] in
lemma lowLevelPart_setIndicator (Sf : ι → Finset X) (lev : ι → X → ℕ) (i : ι) (b : ℤ) :
    lowLevelPart (fun i => setIndicator (Sf i)) lev i b =
      setIndicator ((Sf i).filter fun x => (lev i x : ℤ) ≤ b) := by
  funext x
  simp only [lowLevelPart, setIndicator, mem_filter]
  split_ifs <;> simp_all

/-- `n_b = ∑_{j ≤ b} s_j = |{x ∈ S_i : lev i x ≤ b}|` for an indicator family. -/
lemma profileSum_setIndicator (Sf : ι → Finset X) (lev : ι → X → ℕ) (i : ι) (b : ℤ) :
    profileSum (multisetLevelCount (fun i => setIndicator (Sf i)) lev i) b =
      ((Sf i).filter fun x => (lev i x : ℤ) ≤ b).card := by
  rw [← sum_lowLevelPart, lowLevelPart_setIndicator, sum_setIndicator]

/-- The mass `∑_{j ≥ b+1} λ_{S'}(S'_j ∩ Z)` of displays (23) and (25) for an indicator family. -/
lemma multisetLevelMass_setIndicator (Sf : ι → Finset X) (lev : ι → X → ℕ) (i : ι)
    (Z : Finset X) (b : ℤ) :
    multisetLevelMass (fun i => setIndicator (Sf i)) lev i (setIndicator Z) b =
      ∑ x ∈ (Sf i ∩ Z).filter (fun x => b < (lev i x : ℤ)), lw (lev i x) := by
  unfold multisetLevelMass
  simp only [min_setIndicator]
  rw [← sum_setIndicator_mul ((Sf i ∩ Z).filter fun x => b < (lev i x : ℤ))]
  refine sum_congr rfl fun x _ => ?_
  simp only [setIndicator, mem_filter]
  split_ifs <;> simp_all

lemma sum_min_setIndicator_mul (A W : Finset X) (f : X → ℝ) :
    ∑ x, ((min (setIndicator A x) (setIndicator W x) : ℕ) : ℝ) * f x = ∑ x ∈ A ∩ W, f x := by
  simp only [min_setIndicator]
  exact sum_setIndicator_mul _ _

end Levels

/-! ### Definitions 2.3 and 2.5 as the indicator case of Definitions 3.4 and 3.5 -/

section Bridge

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma multisetLevelCount_setIndicator_self (lev : Finset X → X → ℕ) (S : Finset X) (j : ℕ) :
    multisetLevelCount setIndicator lev S j = (S.filter fun x => lev S x = j).card :=
  multisetLevelCount_setIndicator id lev S j

lemma profileSum_setIndicator_self (lev : Finset X → X → ℕ) (S : Finset X) (b : ℤ) :
    profileSum (multisetLevelCount setIndicator lev S) b = lowCount lev S b :=
  profileSum_setIndicator id lev S b

lemma multisetLevelMass_setIndicator_self (lev : Finset X → X → ℕ) (S' Z : Finset X) (b : ℤ) :
    multisetLevelMass setIndicator lev S' (setIndicator Z) b = hiMass lev S' Z b :=
  multisetLevelMass_setIndicator id lev S' Z b

/-- Definition 2.5 (`IsFeasible`) is Definition 3.5 for indicator multisets. -/
lemma isFeasible_iff_isMultisetFeasible {lev : Finset X → X → ℕ} {S Z S' : Finset X} {b : ℤ}
    {t : ℕ} :
    IsFeasible lev S Z b t S' ↔
      IsMultisetFeasible setIndicator lev (multisetLevelCount setIndicator lev S)
        (setIndicator Z) b t S' := by
  have hself : multisetLevelMass setIndicator lev S' (setIndicator S') b =
      hiMass lev S' univ b := by
    rw [multisetLevelMass_setIndicator_self]
    unfold hiMass
    rw [inter_self, inter_univ]
  unfold IsFeasible IsMultisetFeasible
  rw [hself, multisetLevelMass_setIndicator_self, profileSum_setIndicator_self]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · unfold SameProfileUpTo HasProfileUpTo
    simp only [multisetLevelCount_setIndicator_self]
    exact forall_congr' fun j => imp_congr_right fun _ => eq_comm
  · constructor
    · intro h x hx
      by_cases h1 : x ∈ S'
      · simp [setIndicator, h1, h x h1 hx]
      · simp [setIndicator, h1]
    · intro h i hi hib
      have := h i hib
      by_contra hZ
      simp [setIndicator, hi, hZ] at this

/-- Definition 2.3 (`IsFragment`) is Definition 3.4 for indicator multisets. -/
lemma isFragment_iff_isMultisetFragment {lev : Finset X → X → ℕ} {F : Finset (Finset X)}
    {S W U : Finset X} {b : ℤ} :
    IsFragment lev F S W U b ↔
      IsMultisetFragment setIndicator lev F S (setIndicator W) (setIndicator U) b := by
  unfold IsFragment IsMultisetFragment
  constructor
  · rintro ⟨hU, S', hS', hf⟩
    refine ⟨subset_sdiff_iff_setIndicator_le.1 hU, S', hS', ?_⟩
    have hd : Disjoint W U := disjoint_of_subset_right hU disjoint_sdiff
    rw [← setIndicator_union hd, sum_setIndicator]
    exact isFeasible_iff_isMultisetFeasible.1 hf
  · rintro ⟨hU, S', hS', hf⟩
    have hU' := subset_sdiff_iff_setIndicator_le.2 hU
    refine ⟨hU', S', hS', ?_⟩
    have hd : Disjoint W U := disjoint_of_subset_right hU' disjoint_sdiff
    rw [← setIndicator_union hd, sum_setIndicator] at hf
    exact isFeasible_iff_isMultisetFeasible.2 hf

/-- The minimum `(S, W)`-fragment of Definition 2.3 (`IsMinFragment`) is the minimum fragment
of Definition 3.4 for indicator multisets: every multiset fragment of an indicator multiset is
itself an indicator multiset. -/
lemma isMinFragment_iff_isMinMultisetFragment {lev : Finset X → X → ℕ}
    {F : Finset (Finset X)} {S W T : Finset X} {b : ℤ} :
    IsMinFragment lev F S W T b ↔
      IsMinMultisetFragment setIndicator lev F S (setIndicator W) (setIndicator T) b := by
  have key : ∀ (U : X → ℕ) (b' : ℤ),
      IsMultisetFragment setIndicator lev F S (setIndicator W) U b' →
        ∃ U' : Finset X, U = setIndicator U' := fun U _ h =>
    ⟨_, (eq_setIndicator_of_le_sub h.1).1⟩
  unfold IsMinFragment IsMinMultisetFragment
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, isFragment_iff_isMultisetFragment.1 h2, fun b' hb' hbb U hU => ?_,
      fun U hU => ?_⟩
    · obtain ⟨U', rfl⟩ := key U b' hU
      exact h3 b' hb' hbb U' (isFragment_iff_isMultisetFragment.2 hU)
    · obtain ⟨U', rfl⟩ := key U b hU
      rw [sum_setIndicator, sum_setIndicator]
      exact h4 U' (isFragment_iff_isMultisetFragment.2 hU)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, isFragment_iff_isMultisetFragment.2 h2, fun b' hb' hbb U hU =>
      h3 b' hb' hbb _ (isFragment_iff_isMultisetFragment.1 hU), fun U hU => ?_⟩
    have := h4 _ (isFragment_iff_isMultisetFragment.1 hU)
    rwa [sum_setIndicator, sum_setIndicator] at this

end Bridge

/-! ### Propositions 2.6–2.8 and the minimum fragment, set form -/

section SetFragments

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A minimum `(S, W)`-fragment exists for every `S ∈ F` and every `W ⊆ X`, with index at most any
bound `τ` on the levels of `S`: `S \ W` is a fragment with index `τ` (Park–Pham 2024, p. 1303,
after Definition 2.3). -/
theorem exists_isMinFragment {lev : Finset X → X → ℕ} {F : Finset (Finset X)} {S : Finset X}
    (hS : S ∈ F) (W : Finset X) {τ : ℕ} (hτ : ∀ x ∈ S, lev S x ≤ τ) :
    ∃ T : Finset X, ∃ b : ℤ, IsMinFragment lev F S W T b ∧ b ≤ τ := by
  obtain ⟨T, b, hT, hb⟩ := exists_isMinMultisetFragment (m := setIndicator) (lev := lev) hS
    (setIndicator W) (τ := τ) (fun x hx => hτ x (setIndicator_pos_iff.1 hx))
  have hTeq := (eq_setIndicator_of_le_sub hT.2.1.1).1
  rw [hTeq] at hT
  exact ⟨_, b, isMinFragment_iff_isMinMultisetFragment.2 hT, hb⟩

lemma IsMinFragment.disjoint {lev : Finset X → X → ℕ} {F : Finset (Finset X)}
    {S W T : Finset X} {b : ℤ} (hT : IsMinFragment lev F S W T b) : Disjoint W T :=
  disjoint_of_subset_right hT.2.1.1 disjoint_sdiff

lemma IsFeasible.toMultiset {lev : Finset X → X → ℕ} {S W T S' : Finset X} {b : ℤ}
    (hd : Disjoint W T) (hf : IsFeasible lev S (W ∪ T) b T.card S') :
    IsMultisetFeasible setIndicator lev (multisetLevelCount setIndicator lev S)
      (setIndicator W + setIndicator T) b (∑ x, setIndicator T x) S' := by
  rw [← setIndicator_union hd, sum_setIndicator]
  exact isFeasible_iff_isMultisetFeasible.1 hf

/-- **Proposition 2.7** of Park–Pham (2024, p. 1304, display (28)): if `T` is the minimum
`(S, W)`-fragment with index `b` and `S' ∈ F` is `(W ∪ T, b, s_b, |T|)`-feasible, then
`|T| ≥ .9 ∑_{j ≤ b} s_j = .9 n_b`. The proof is the paper's (Abel summation (29), then the
fragment `T' = ⋃_{j ≤ b' - 1} T_j` with index `b' - 1` of (31)), carried out for indicator
multisets in `IsMinMultisetFragment.nine_tenths_le`. -/
theorem IsMinFragment.nine_tenths_le {lev : Finset X → X → ℕ} {F : Finset (Finset X)}
    {S W T S' : Finset X} {b : ℤ} (hT : IsMinFragment lev F S W T b) (hS' : S' ∈ F)
    (hf : IsFeasible lev S (W ∪ T) b T.card S') :
    9 / 10 * (lowCount lev S b : ℝ) ≤ T.card := by
  have h := (isMinFragment_iff_isMinMultisetFragment.1 hT).nine_tenths_le hS'
    (hf.toMultiset hT.disjoint)
  rwa [sum_setIndicator, profileSum_setIndicator_self] at h

/-- Under the hypotheses of Proposition 2.7, `|T| ≤ n_b` (Park–Pham 2024, p. 1306, the range of
`t` in (32), from Proposition 2.6). -/
theorem IsMinFragment.card_le_lowCount {lev : Finset X → X → ℕ} {F : Finset (Finset X)}
    {S W T S' : Finset X} {b : ℤ} (hT : IsMinFragment lev F S W T b) (hS' : S' ∈ F)
    (hf : IsFeasible lev S (W ∪ T) b T.card S') : T.card ≤ lowCount lev S b := by
  have h := (isMinFragment_iff_isMinMultisetFragment.1 hT).sum_le_profileSum hS'
    (hf.toMultiset hT.disjoint)
  rwa [sum_setIndicator, profileSum_setIndicator_self] at h

/-- The level of the index of a minimum fragment is nonempty: if `T` is the minimum
`(S, W)`-fragment with index `b ≥ 0`, then `S_b ≠ ∅`. Otherwise `T` is also a fragment with
index `b - 1`, by the same feasible `S'`. The paper uses this tacitly in the last display of the
proof of Lemma 2.9 (p. 1307), which is false without it. -/
theorem IsMinFragment.level_nonempty {lev : Finset X → X → ℕ} {F : Finset (Finset X)}
    {S W T : Finset X} {b : ℤ} (hT : IsMinFragment lev F S W T b) (hb : 0 ≤ b) :
    (S.filter fun x => lev S x = b.toNat).Nonempty := by
  have h := (isMinFragment_iff_isMinMultisetFragment.1 hT).levelCount_ne_zero hb
  rw [multisetLevelCount_setIndicator_self] at h
  exact card_ne_zero.1 h

end SetFragments

/-! ### Lemma 2.9: the cost of the fragment covers over bad `W` -/

section Lemma29

variable {ι X : Type*} [Fintype X] [DecidableEq X]

/-- **The core estimate of Lemma 2.9** (Park–Pham 2024, p. 1306, Steps 1 and 2), for one class of
minimum fragments, for an indexed family of sets `S_i` (given by their indicator multisets).
For each member `i ∈ F` and `W ⊆ X` let `T(i, W)` be a minimum `(S_i, W)`-fragment with index
`b(i, W)`. Fix `b`, a partial profile `s_b` and `t`, and for each `W` in a set `Ws` of `w`-element
sets a set `G(W)` of members `i` with `b(i, W) = b`, partial profile `s_b` and `|T(i, W)| = t` (the
paper's `G_W(s_b, t)`). Then
`∑_{W ∈ Ws} ∑_{U ∈ U_W} p^{|U|} ≤ C(n, w + t) 2^{n_b} p^t`, where `U_W = {T(i, W) : i ∈ G(W)}`.

Step 1: `Z = W ∪ T` has `w + t` elements. Step 2: for each `Z` some `Ŝ` is
`(Z, b, s_b, t)`-feasible, and by Proposition 2.6 every pair `(W, T)` with `W ∪ T = Z` has
`T ⊆ ⋃_{j ≤ b} Ŝ_j` (a set of size `n_b`) and `W = Z \ T`. The badness of `W` is not used. -/
theorem sum_setMinFragmentClass_le {Sf : ι → Finset X} {lev : ι → X → ℕ} {F : Finset ι}
    {p : ℝ} (hp : 0 ≤ p) (Tf : ι → Finset X → Finset X) (bf : ι → Finset X → ℤ)
    (hT : ∀ i ∈ F, ∀ W, IsMinMultisetFragment (fun i => setIndicator (Sf i)) lev F i
      (setIndicator W) (setIndicator (Tf i W)) (bf i W))
    {w : ℕ} (Ws : Finset (Finset X)) (hWs : ∀ W ∈ Ws, W.card = w) (b : ℤ) (s : ℕ → ℕ)
    (t : ℕ) (G : Finset X → Finset ι)
    (hG : ∀ W i, i ∈ G W → i ∈ F ∧ bf i W = b ∧
      (∀ j : ℕ, (j : ℤ) ≤ b →
        multisetLevelCount (fun i => setIndicator (Sf i)) lev i j = s j) ∧
      (Tf i W).card = t) :
    ∑ W ∈ Ws, ∑ U ∈ (G W).image (fun i => Tf i W), p ^ U.card ≤
      ((Fintype.card X).choose (w + t) : ℝ) * 2 ^ profileSum s b * p ^ t := by
  classical
  set UW : Finset X → Finset (Finset X) := fun W => (G W).image (fun i => Tf i W) with hUW
  set r : Finset (Finset X × Finset X) :=
    (Ws ×ˢ Ws.biUnion UW).filter (fun q => q.2 ∈ UW q.1) with hr
  have hrmem : ∀ q, q ∈ r ↔ q.1 ∈ Ws ∧ q.2 ∈ UW q.1 := by
    intro q
    simp only [hr, mem_filter, mem_product, mem_biUnion]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, q.1, h1, h2⟩, h2⟩
  have hpair : ∀ q ∈ r, ∃ i ∈ F, IsMinMultisetFragment (fun i => setIndicator (Sf i)) lev F i
      (setIndicator q.1) (setIndicator q.2) b ∧
      (∀ j : ℕ, (j : ℤ) ≤ b →
        multisetLevelCount (fun i => setIndicator (Sf i)) lev i j = s j) ∧ q.2.card = t := by
    intro q hq
    obtain ⟨_, hU⟩ := (hrmem q).1 hq
    obtain ⟨i, hi, hiU⟩ := mem_image.1 hU
    obtain ⟨hiF, hb, hs, ht⟩ := hG q.1 i hi
    refine ⟨i, hiF, ?_, hs, ?_⟩
    · rw [← hiU, ← hb]
      exact hT i hiF q.1
    · rw [← hiU]
      exact ht
  have hdisj : ∀ q ∈ r, Disjoint q.1 q.2 := by
    intro q hq
    obtain ⟨i, _, hmin, -, -⟩ := hpair q hq
    exact disjoint_of_subset_right (subset_sdiff_iff_setIndicator_le.2 hmin.2.1.1)
      disjoint_sdiff
  have hLHS : ∑ W ∈ Ws, ∑ U ∈ UW W, p ^ U.card = ∑ q ∈ r, p ^ q.2.card := by
    rw [sum_finset_product r Ws UW hrmem]
  have hconst : ∑ q ∈ r, p ^ q.2.card = r.card * p ^ t := by
    have : ∀ q ∈ r, p ^ q.2.card = p ^ t := fun q hq => by
      obtain ⟨_, _, _, _, ht⟩ := hpair q hq
      rw [ht]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  set Zs := r.image (fun q => q.1 ∪ q.2) with hZs
  have hZfeas : ∀ Z ∈ Zs, ∃ i' ∈ F, IsMultisetFeasible (fun i => setIndicator (Sf i)) lev s
      (setIndicator Z) b t i' := by
    intro Z hZ
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hZ
    obtain ⟨i, _, hmin, hs, ht⟩ := hpair q hq
    obtain ⟨_, i', hi', hf⟩ := hmin.2.1
    refine ⟨i', hi', ?_⟩
    rw [setIndicator_union (hdisj q hq), ← ht, ← sum_setIndicator q.2]
    exact hf.of_profile_eq hs
  rcases r.eq_empty_or_nonempty with hre | ⟨q₀, hq₀⟩
  · rw [hLHS, hre, sum_empty]
    positivity
  obtain ⟨i₀, -⟩ := hpair q₀ hq₀
  have : Nonempty ι := ⟨i₀⟩
  choose! Sh hShF hSh using hZfeas
  have hLcard : ∀ Z ∈ Zs,
      ((Sf (Sh Z)).filter fun x => (lev (Sh Z) x : ℤ) ≤ b).card = profileSum s b := by
    intro Z hZ
    have h := (hSh Z hZ).1.profileSum_eq
    rw [lowLevelPart_setIndicator, sum_setIndicator] at h
    exact h.symm
  have hstruct : ∀ q ∈ r,
      q.2 ⊆ (Sf (Sh (q.1 ∪ q.2))).filter fun x => (lev (Sh (q.1 ∪ q.2)) x : ℤ) ≤ b := by
    intro q hq x hx
    obtain ⟨i, _, hmin, hs, ht⟩ := hpair q hq
    have hZ : q.1 ∪ q.2 ∈ Zs := mem_image_of_mem _ hq
    have hf := (hSh _ hZ).of_profile_eq (fun j hj => (hs j hj).symm)
    rw [setIndicator_union (hdisj q hq), ← ht, ← sum_setIndicator q.2] at hf
    have h := hmin.eq_lowLevelPart_sub (hShF _ hZ) hf x
    rw [lowLevelPart_setIndicator] at h
    have h1 : setIndicator q.2 x = 1 := by simp [setIndicator, hx]
    rw [h1] at h
    have h2 : 0 < setIndicator ((Sf (Sh (q.1 ∪ q.2))).filter
        fun x => (lev (Sh (q.1 ∪ q.2)) x : ℤ) ≤ b) x := by omega
    exact setIndicator_pos_iff.1 h2
  have hfiber : ∀ Z ∈ Zs, (r.filter fun q => q.1 ∪ q.2 = Z).card ≤ 2 ^ profileSum s b := by
    intro Z hZ
    have hinj : Set.InjOn (fun q : Finset X × Finset X => q.2)
        (r.filter fun q => q.1 ∪ q.2 = Z : Finset _) := by
      intro q hq q' hq' hqq
      rw [mem_coe, mem_filter] at hq hq'
      have e : q.2 = q'.2 := hqq
      have h1 : q.1 = q'.1 :=
        calc q.1 = (q.1 ∪ q.2) \ q.2 := (union_sdiff_cancel_right (hdisj q hq.1)).symm
          _ = Z \ q'.2 := by rw [hq.2, e]
          _ = (q'.1 ∪ q'.2) \ q'.2 := by rw [hq'.2]
          _ = q'.1 := union_sdiff_cancel_right (hdisj q' hq'.1)
      exact Prod.ext h1 e
    have hmaps : Set.MapsTo (fun q : Finset X × Finset X => q.2)
        (r.filter fun q => q.1 ∪ q.2 = Z : Finset _)
        (((Sf (Sh Z)).filter fun x => (lev (Sh Z) x : ℤ) ≤ b).powerset : Finset _) := by
      intro q hq
      rw [mem_coe, mem_filter] at hq
      rw [mem_coe, mem_powerset]
      have := hstruct q hq.1
      rwa [hq.2] at this
    calc (r.filter fun q => q.1 ∪ q.2 = Z).card
        ≤ (((Sf (Sh Z)).filter fun x => (lev (Sh Z) x : ℤ) ≤ b).powerset).card :=
          card_le_card_of_injOn _ hmaps hinj
      _ = 2 ^ profileSum s b := by rw [card_powerset, hLcard Z hZ]
  have hZsub : Zs ⊆ powersetCard (w + t) univ := by
    intro Z hZ
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hZ
    obtain ⟨_, _, _, _, ht⟩ := hpair q hq
    rw [mem_powersetCard, card_union_of_disjoint (hdisj q hq), hWs q.1 ((hrmem q).1 hq).1, ht]
    exact ⟨subset_univ _, rfl⟩
  have hrcard : (r.card : ℝ) ≤ 2 ^ profileSum s b * (Fintype.card X).choose (w + t) := by
    have h1 := card_le_mul_card_image r (2 ^ profileSum s b) hfiber
    have h2 : Zs.card ≤ (Fintype.card X).choose (w + t) := by
      have := card_le_card hZsub
      rwa [card_powersetCard, card_univ] at this
    have : r.card ≤ 2 ^ profileSum s b * (Fintype.card X).choose (w + t) :=
      h1.trans (Nat.mul_le_mul_left _ h2)
    exact_mod_cast this
  calc ∑ W ∈ Ws, ∑ U ∈ UW W, p ^ U.card = r.card * p ^ t := hLHS.trans hconst
    _ ≤ (2 ^ profileSum s b * (Fintype.card X).choose (w + t)) * p ^ t :=
        mul_le_mul_of_nonneg_right hrcard (pow_nonneg hp t)
    _ = _ := by ring

/-- Step 1 of Lemma 2.9 with the probability factored in (Park–Pham 2024, p. 1306):
`C(n, w + t) p^t ≤ C(n, w) (n p / w)^t` for `w ≥ 1` (the paper: `≤ C(n, w) (J p)^{-t}`, with
`w = J n p`). -/
lemma choose_add_mul_pow_le_choose_mul {p : ℝ} (hp : 0 ≤ p) (n : ℕ) {w : ℕ} (hw : 0 < w)
    (t : ℕ) :
    ((n.choose (w + t) : ℕ) : ℝ) * p ^ t ≤ ((n.choose w : ℕ) : ℝ) * ((n : ℝ) * p / w) ^ t := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hc := choose_add_mul_pow_le n w t
  have hpw : 0 ≤ (p / w) ^ t := by positivity
  have := mul_le_mul_of_nonneg_right hc hpw
  calc ((n.choose (w + t) : ℕ) : ℝ) * p ^ t
      = ((n.choose (w + t) : ℕ) : ℝ) * (w : ℝ) ^ t * (p / w) ^ t := by
        rw [mul_assoc, ← mul_pow]
        congr 2
        field_simp
    _ ≤ ((n.choose w : ℕ) : ℝ) * (n : ℝ) ^ t * (p / w) ^ t := this
    _ = ((n.choose w : ℕ) : ℝ) * ((n : ℝ) * p / w) ^ t := by
        rw [mul_assoc, ← mul_pow, mul_div_assoc]

/-- **Lemma 2.9** of Park–Pham (2024, p. 1306), with explicit constants, for an indexed family of
sets. Setting: a finite family `F` of members `i`, the `i`-th member the set `S_i = Sf i ⊆ X`
with weights `λ_i(x) = 100^{-lev i x}` (`lw`), weight
`∑_{x ∈ S_i} λ_i(x) ≥ 100 θ`, and nonempty levels of size at least their index (`s_j = 0` or
`s_j ≥ j`, the role of (20)). For each member `i` and `W ⊆ X` let `T(i, W)` be a minimum
`(S_i, W)`-fragment (Definition 2.3, in the indicator form of Definition 3.4) with
minimum-fragment index `b(i, W) ≤ τ`, and `U(W) = {T(i, W) : i ∈ F}`. Call `W` *bad* if
`∑_{x ∈ S_i ∩ W} λ_i(x) < θ` for every member. For `p ≥ 0`, `w ≥ 1` and
`96 √(n p / w) ≤ 1` (`n = |X|`),
`∑_{W bad, |W| = w} ∑_{U ∈ U(W)} p^{|U|} ≤ 96 √(n p / w) C(n, w)`.

With `w = J n p` this is the paper's bound `J^{-c} C(n, w)`, with `c = 1/2` and the factor `96`.
The proof follows the paper: Propositions 2.6–2.8 restrict the classes `(b, s_b, t)` in (32) to
`b ≥ 0`, `.9 n_b ≤ t ≤ n_b`; `sum_setMinFragmentClass_le` and Step 1
(`choose_add_mul_pow_le_choose_mul`) bound each class by `C(n, w) (n p / w)^t 2^{n_b}`; the classes
are summed by `sum_pow_mul_four_pow_le` and `sum_pow_profileSum_le`. The last step needs a
nonzero level-`b` entry `s_b ≠ 0` (`IsMinMultisetFragment.levelCount_ne_zero`), which the paper
uses tacitly.

Indexing the family lets distinct members share a set while carrying different levels, which is
what the processing steps (Observations 2.1–2.2) produce; `sum_bad_isMinFragmentCover_le` is the
form for a family of distinct sets. All hypotheses are instantiated in the proof of
`selectorRandomSubsetAvg_ge_of_minFragments`; see `sum_bad_isMinFragmentCover_example`. -/
theorem sum_bad_setMinFragmentCover_le {Sf : ι → Finset X} {lev : ι → X → ℕ} {F : Finset ι}
    {θ : ℝ} (hwt : ∀ i ∈ F, 100 * θ ≤ ∑ x ∈ Sf i, lw (lev i x))
    (hleg : ∀ i ∈ F, ∀ j, ((Sf i).filter fun x => lev i x = j).card = 0 ∨
      j ≤ ((Sf i).filter fun x => lev i x = j).card)
    {τ : ℕ} {p : ℝ} (hp : 0 ≤ p) {w : ℕ} (hw : 0 < w)
    (hq : 96 * √(Fintype.card X * p / w) ≤ 1)
    (Tf : ι → Finset X → Finset X) (bf : ι → Finset X → ℤ)
    (hT : ∀ i ∈ F, ∀ W, IsMinMultisetFragment (fun i => setIndicator (Sf i)) lev F i
      (setIndicator W) (setIndicator (Tf i W)) (bf i W))
    (hbτ : ∀ i ∈ F, ∀ W, bf i W ≤ τ) :
    ∑ W ∈ (powersetCard w (univ : Finset X)).filter
        (fun W => ∀ i ∈ F, ∑ x ∈ Sf i ∩ W, lw (lev i x) < θ),
      ∑ U ∈ F.image (fun i => Tf i W), p ^ U.card ≤
        96 * √(Fintype.card X * p / w) * (Fintype.card X).choose w := by
  classical
  set n := Fintype.card X with hn
  set Wb := (powersetCard w (univ : Finset X)).filter
    (fun W => ∀ i ∈ F, ∑ x ∈ Sf i ∩ W, lw (lev i x) < θ) with hWb
  set q : ℝ := (n : ℝ) * p / w with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hz0 : 0 ≤ √q := Real.sqrt_nonneg _
  have hq1 : q ≤ 1 := Real.sqrt_le_one.mp (by linarith)
  have hwt' : ∀ i ∈ F, 100 * θ ≤ ∑ x, (setIndicator (Sf i) x : ℝ) * lw (lev i x) :=
    fun i hi => by rw [sum_setIndicator_mul]; exact hwt i hi
  have hleg' : ∀ i ∈ F, ∀ j, multisetLevelCount (fun i => setIndicator (Sf i)) lev i j = 0 ∨
      j ≤ multisetLevelCount (fun i => setIndicator (Sf i)) lev i j := by
    intro i hi j
    rw [multisetLevelCount_setIndicator]
    exact hleg i hi j
  have hbadW : ∀ W ∈ Wb, ∀ i' ∈ F, ∑ x, ((min (setIndicator (Sf i') x) (setIndicator W x) : ℕ) :
      ℝ) * lw (lev i' x) < θ := by
    intro W hW i' hi'
    rw [sum_min_setIndicator_mul]
    exact (mem_filter.1 hW).2 i' hi'
  set key : ι → Finset X → ℤ × (ℕ → ℕ) × ℕ := fun i W =>
    (bf i W, truncProfile (multisetLevelCount (fun i => setIndicator (Sf i)) lev i) (bf i W),
      (Tf i W).card) with hkey
  set Bsz := ∑ i ∈ F, (Sf i).card with hBsz
  set KeySet : Finset (ℤ × (ℕ → ℕ) × ℕ) := ((F ×ˢ range (τ + 1)) ×ˢ range (Bsz + 1)).image
    (fun k => ((k.1.2 : ℤ),
      truncProfile (multisetLevelCount (fun i => setIndicator (Sf i)) lev k.1.1) k.1.2, k.2))
    with hKS
  have hbadfacts : ∀ W ∈ Wb, ∀ i ∈ F, 0 ≤ bf i W ∧ ∃ i' ∈ F,
      IsMultisetFeasible (fun i => setIndicator (Sf i)) lev
        (multisetLevelCount (fun i => setIndicator (Sf i)) lev i)
        (setIndicator W + setIndicator (Tf i W)) (bf i W) (∑ x, setIndicator (Tf i W) x) i' := by
    intro W hW i hi
    exact ⟨(hT i hi W).nonneg_of_bad hwt' (hbadW W hW), (hT i hi W).2.1.2⟩
  have hlev_le : ∀ i ∈ F, ∀ j,
      multisetLevelCount (fun i => setIndicator (Sf i)) lev i j ≤ Bsz := by
    intro i hi j
    rw [multisetLevelCount_setIndicator]
    exact (card_filter_le _ _).trans
      (single_le_sum (f := fun i => (Sf i).card) (fun _ _ => Nat.zero_le _) hi)
  have hps_le : ∀ i ∈ F, ∀ b,
      profileSum (multisetLevelCount (fun i => setIndicator (Sf i)) lev i) b ≤ Bsz := by
    intro i hi b
    rw [profileSum_setIndicator]
    exact (card_filter_le _ _).trans
      (single_le_sum (f := fun i => (Sf i).card) (fun _ _ => Nat.zero_le _) hi)
  have hkeymem : ∀ W ∈ Wb, ∀ i ∈ F, key i W ∈ KeySet := by
    intro W hW i hi
    obtain ⟨hb0, i', hi', hf⟩ := hbadfacts W hW i hi
    have ht := (hT i hi W).sum_le_profileSum hi' hf
    rw [sum_setIndicator] at ht
    refine mem_image.2 ⟨((i, (bf i W).toNat), (Tf i W).card), ?_, ?_⟩
    · simp only [mem_product, mem_range]
      refine ⟨⟨hi, ?_⟩, ?_⟩
      · have := hbτ i hi W
        omega
      · have := hps_le i hi (bf i W)
        omega
    · simp only [hkey, Int.toNat_of_nonneg hb0]
  set UWk : ℤ × (ℕ → ℕ) × ℕ → Finset X → Finset (Finset X) :=
    fun k W => (F.filter fun i => key i W = k).image fun i => Tf i W with hUWk
  have hstep1 : ∀ W ∈ Wb, ∑ U ∈ F.image (fun i => Tf i W), p ^ U.card ≤
      ∑ k ∈ KeySet, ∑ U ∈ UWk k W, p ^ U.card := by
    intro W hW
    have hsub : F.image (fun i => Tf i W) ⊆ KeySet.biUnion fun k => UWk k W := by
      intro U hU
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hU
      exact mem_biUnion.2 ⟨key i W, hkeymem W hW i hi,
        mem_image.2 ⟨i, mem_filter.2 ⟨hi, rfl⟩, rfl⟩⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub fun U _ _ => pow_nonneg hp _).trans
      (sum_biUnion_le_sum_sum _ _ fun U => pow_nonneg hp _)
  set realized : ℤ × (ℕ → ℕ) × ℕ → Prop := fun k => ∃ W ∈ Wb, ∃ i ∈ F, key i W = k
    with hrealized
  have hclass : ∀ (t N : ℕ), ((n.choose (w + t) : ℕ) : ℝ) * 2 ^ N * p ^ t ≤
      (n.choose w : ℝ) * (q ^ t * 4 ^ N) := by
    intro t N
    have h1 := choose_add_mul_pow_le_choose_mul hp n hw t
    have h2 : (2 : ℝ) ^ N ≤ 4 ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
    calc ((n.choose (w + t) : ℕ) : ℝ) * 2 ^ N * p ^ t
        = (((n.choose (w + t) : ℕ) : ℝ) * p ^ t) * 2 ^ N := by ring
      _ ≤ ((n.choose w : ℝ) * q ^ t) * 4 ^ N := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (n.choose w : ℝ) * (q ^ t * 4 ^ N) := by ring
  have hstep3 : ∀ k ∈ KeySet, ∑ W ∈ Wb, ∑ U ∈ UWk k W, p ^ U.card ≤
      if realized k then (n.choose w : ℝ) * (q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1) else 0 := by
    intro k _
    split_ifs with hk
    · refine (sum_setMinFragmentClass_le hp Tf bf hT Wb
        (fun W hW => (mem_powersetCard.1 (mem_filter.1 hW).1).2) k.1 k.2.1 k.2.2
        (fun W => F.filter fun i => key i W = k) ?_).trans (hclass _ _)
      intro W i hi
      obtain ⟨hiF, hik⟩ := mem_filter.1 hi
      rw [← hik]
      refine ⟨hiF, rfl, fun j hj => ?_, rfl⟩
      have hj' : (j : ℤ) ≤ bf i W := hj
      simp only [hkey, truncProfile, hj', ↓reduceIte]
    · refine le_of_eq (sum_eq_zero fun W hW => ?_)
      have : UWk k W = ∅ := by
        rw [hUWk, image_eq_empty, filter_eq_empty_iff]
        intro i hi hik
        exact hk ⟨W, hW, i, hi, hik⟩
      rw [this, sum_empty]
  set Kr := KeySet.filter realized with hKr
  have hmain : ∑ W ∈ Wb, ∑ U ∈ F.image (fun i => Tf i W), p ^ U.card ≤
      ∑ k ∈ Kr, (n.choose w : ℝ) * (q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1) := by
    calc ∑ W ∈ Wb, ∑ U ∈ F.image (fun i => Tf i W), p ^ U.card
        ≤ ∑ W ∈ Wb, ∑ k ∈ KeySet, ∑ U ∈ UWk k W, p ^ U.card := sum_le_sum hstep1
      _ = ∑ k ∈ KeySet, ∑ W ∈ Wb, ∑ U ∈ UWk k W, p ^ U.card := sum_comm
      _ ≤ ∑ k ∈ KeySet, if realized k then
            (n.choose w : ℝ) * (q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1) else 0 :=
          sum_le_sum hstep3
      _ = _ := by rw [hKr, sum_filter]
  -- the realized classes
  have hreal : ∀ k ∈ Kr, 0 ≤ k.1 ∧ k.1.toNat ≤ τ ∧ k.2.1 k.1.toNat ≠ 0 ∧
      (∀ j, k.1.toNat < j → k.2.1 j = 0) ∧ (∀ j, k.2.1 j = 0 ∨ j ≤ k.2.1 j) ∧
      (∀ j, k.2.1 j ≤ Bsz) ∧ k.2.2 ≤ profileSum k.2.1 k.1 ∧ profileSum k.2.1 k.1 ≤ 2 * k.2.2 := by
    intro k hk
    obtain ⟨W, hW, i, hi, rfl⟩ := (mem_filter.1 hk).2
    obtain ⟨hb0, i', hi', hf⟩ := hbadfacts W hW i hi
    have hps : profileSum (truncProfile (multisetLevelCount (fun i => setIndicator (Sf i)) lev i)
        (bf i W)) (bf i W) =
        profileSum (multisetLevelCount (fun i => setIndicator (Sf i)) lev i) (bf i W) :=
      profileSum_congr fun j hj => by simp [truncProfile, hj]
    have ht := (hT i hi W).sum_le_profileSum hi' hf
    rw [sum_setIndicator] at ht
    have h9 := (hT i hi W).nine_tenths_le hi' hf
    rw [sum_setIndicator] at h9
    simp only [hkey]
    refine ⟨hb0, by have := hbτ i hi W; omega, ?_, fun j hj => ?_, fun j => ?_, fun j => ?_,
      by rw [hps]; exact ht, ?_⟩
    · have h1 : (((bf i W).toNat : ℕ) : ℤ) ≤ bf i W := by omega
      simp only [truncProfile, h1, ↓reduceIte]
      exact (hT i hi W).levelCount_ne_zero hb0
    · have h1 : ¬ ((j : ℤ) ≤ bf i W) := by omega
      simp only [truncProfile, h1, ↓reduceIte]
    · unfold truncProfile
      split_ifs
      · exact hleg' i hi j
      · exact Or.inl rfl
    · unfold truncProfile
      split_ifs
      · exact hlev_le i hi j
      · exact Nat.zero_le _
    · rw [hps]
      have hn0 : (0 : ℝ) ≤
          (profileSum (multisetLevelCount (fun i => setIndicator (Sf i)) lev i) (bf i W) : ℝ) :=
        Nat.cast_nonneg _
      have : (profileSum (multisetLevelCount (fun i => setIndicator (Sf i)) lev i) (bf i W) : ℝ)
          ≤ 2 * ((Tf i W).card : ℝ) := by nlinarith
      exact_mod_cast this
  set π : ℤ × (ℕ → ℕ) × ℕ → ℕ × (ℕ → ℕ) := fun k => (k.1.toNat, k.2.1) with hπ
  set D := Kr.image π with hD
  have hfib : ∀ d ∈ D, ∑ k ∈ Kr with π k = d, q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1 ≤
      (8 * √q) ^ profileSum d.2 d.1 := by
    intro d _
    have hfk : ∀ k ∈ Kr.filter (fun k => π k = d), k.1 = (d.1 : ℤ) ∧ k.2.1 = d.2 := by
      intro k hk
      obtain ⟨hkr, hkp⟩ := mem_filter.1 hk
      have h0 := (hreal k hkr).1
      rw [← hkp]
      exact ⟨(Int.toNat_of_nonneg h0).symm, rfl⟩
    have hcongr : ∑ k ∈ Kr with π k = d, q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1 =
        ∑ k ∈ Kr with π k = d, q ^ k.2.2 * 4 ^ profileSum d.2 d.1 :=
      sum_congr rfl fun k hk => by rw [(hfk k hk).1, (hfk k hk).2]
    have hinj : Set.InjOn (fun k : ℤ × (ℕ → ℕ) × ℕ => k.2.2)
        (Kr.filter (fun k => π k = d) : Finset _) := by
      intro k hk k' hk' hkk'
      have e := hfk k hk
      have e' := hfk k' hk'
      exact Prod.ext (e.1.trans e'.1.symm) (Prod.ext (e.2.trans e'.2.symm) hkk')
    rw [hcongr, ← sum_image (f := fun t => q ^ t * 4 ^ profileSum d.2 d.1) hinj]
    refine sum_pow_mul_four_pow_le hq0 hq1 _ _ fun t ht => ?_
    obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
    have hr := hreal k (mem_filter.1 hk).1
    have e := hfk k hk
    rw [e.1, e.2] at hr
    exact ⟨hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩
  have hDprop : ∀ d ∈ D, d.1 ≤ τ ∧ d.2 d.1 ≠ 0 ∧ (∀ j, d.1 < j → d.2 j = 0) ∧
      (∀ j, d.2 j = 0 ∨ j ≤ d.2 j) ∧ ∀ j, d.2 j ≤ Bsz := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hd
    obtain ⟨_, h1, h2, h3, h4, h5, -, -⟩ := hreal k hk
    exact ⟨h1, h2, h3, h4, h5⟩
  have hx0 : 0 ≤ 8 * √q := by positivity
  have hx : 12 * (8 * √q) ≤ 1 := by linarith
  have hC : (0 : ℝ) ≤ n.choose w := Nat.cast_nonneg _
  calc ∑ W ∈ Wb, ∑ U ∈ F.image (fun i => Tf i W), p ^ U.card
      ≤ ∑ k ∈ Kr, (n.choose w : ℝ) * (q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1) := hmain
    _ = (n.choose w : ℝ) * ∑ k ∈ Kr, q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1 := by rw [mul_sum]
    _ = (n.choose w : ℝ) * ∑ d ∈ D, ∑ k ∈ Kr with π k = d,
          q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1 := by
        rw [sum_fiberwise_of_maps_to (fun k hk => mem_image_of_mem π hk)]
    _ ≤ (n.choose w : ℝ) * ∑ d ∈ D, (8 * √q) ^ profileSum d.2 d.1 :=
        mul_le_mul_of_nonneg_left (sum_le_sum hfib) hC
    _ ≤ (n.choose w : ℝ) * (12 * (8 * √q)) :=
        mul_le_mul_of_nonneg_left (sum_pow_profileSum_le hx0 hx τ Bsz D hDprop) hC
    _ = 96 * √((n : ℝ) * p / w) * n.choose w := by rw [hqdef]; ring

/-- **Lemma 2.9** of Park–Pham (2024, p. 1306) for a family `F ⊆ 2^X` of distinct sets with
levels `lev S x` and minimum fragments `T(S, W)` in the sense of Definition 2.3 (`IsMinFragment`):
under the hypotheses of `sum_bad_setMinFragmentCover_le`,
`∑_{W bad, |W| = w} ∑_{U ∈ U(W)} p^{|U|} ≤ 96 √(n p / w) C(n, w)`. -/
theorem sum_bad_isMinFragmentCover_le {lev : Finset X → X → ℕ} {F : Finset (Finset X)}
    {θ : ℝ} (hwt : ∀ S ∈ F, 100 * θ ≤ ∑ x ∈ S, lw (lev S x))
    (hleg : ∀ S ∈ F, ∀ j, (S.filter fun x => lev S x = j).card = 0 ∨
      j ≤ (S.filter fun x => lev S x = j).card)
    {τ : ℕ} {p : ℝ} (hp : 0 ≤ p) {w : ℕ} (hw : 0 < w)
    (hq : 96 * √(Fintype.card X * p / w) ≤ 1)
    (Tf : Finset X → Finset X → Finset X) (bf : Finset X → Finset X → ℤ)
    (hT : ∀ S ∈ F, ∀ W, IsMinFragment lev F S W (Tf S W) (bf S W))
    (hbτ : ∀ S ∈ F, ∀ W, bf S W ≤ τ) :
    ∑ W ∈ (powersetCard w (univ : Finset X)).filter
        (fun W => ∀ S ∈ F, ∑ x ∈ S ∩ W, lw (lev S x) < θ),
      ∑ U ∈ F.image (fun S => Tf S W), p ^ U.card ≤
        96 * √(Fintype.card X * p / w) * (Fintype.card X).choose w := by
  have h := sum_bad_setMinFragmentCover_le (Sf := id) hwt hleg hp hw hq Tf bf
    (fun S hS W => isMinFragment_iff_isMinMultisetFragment.1 (hT S hS W)) hbτ
  simpa only [id_eq] using h

end Lemma29

/-! ### The processing steps (Observations 2.1–2.2, sets) -/

section SetProcessing

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma filter_pos_setIndicator (A : Finset X) :
    (univ.filter fun x => 0 < setIndicator A x) = A := by
  ext x
  simp [setIndicator_pos_iff]

lemma setIndicator_filter_pos {U : X → ℕ} (h : ∀ x, U x ≤ 1) :
    setIndicator (univ.filter fun x => 0 < U x) = U := by
  funext x
  have := h x
  simp only [setIndicator, mem_filter, mem_univ, true_and]
  split_ifs <;> omega

/-- **The processing steps** of the proof of Theorem 1.5 (Observations 2.1 and 2.2 of Park–Pham
2024, pp. 1301–1302), in the form used here. For a finite family `F` of sets with weights
`λ_S ≥ 0` and `∑_{i ∈ S} λ_S(i) ≥ 1` (display (7)), there are subsets `S' = Sf S ⊆ S` and
levels `lev S x` with
* `100^{-lev S x} ≤ λ_S(x)` on `S'` (the weights only decrease);
* `∑_{x ∈ S'} 100^{-lev S x} ≥ 1/200` (the paper's (19): `≥ 100^{-4}`);
* every level `S'_j = {x ∈ S' : lev S x = j}` is empty or has at least `j` elements (in place of
  (17)–(18) and (20)–(21));
* a common bound `τ` on the levels.

The family `S ↦ S'` is indexed by the original sets: two members of `F` may be processed to the
same set with different levels (the paper's (16) treats the processed family as a list in the
same way). Construction: the multiset processing `exists_levelReduction` applied to the indicator
multisets (caps at `1`, rounds down to powers of `100`, removes every level `j` with fewer than
`j` elements). The paper's further steps (greedy removal to `λ_S(S) < 2`, the lower bound
`100^j / (100^4 (j+1)^2)` and rounding the `s_j` to powers of `100`) serve its count of partial
profiles, which the geometric sums of `sum_pow_profileSum_le` replace. -/
theorem exists_setLevelReduction (F : Finset (Finset X)) (lam : Finset X → X → ℝ≥0)
    (hlam : ∀ S ∈ F, 1 ≤ ∑ i ∈ S, lam S i) :
    ∃ (Sf : Finset X → Finset X) (lev : Finset X → X → ℕ) (τ : ℕ),
      (∀ S ∈ F, Sf S ⊆ S) ∧
      (∀ S ∈ F, ∀ x ∈ Sf S, lw (lev S x) ≤ lam S x) ∧
      (∀ S ∈ F, 1 / 200 ≤ ∑ x ∈ Sf S, lw (lev S x)) ∧
      (∀ S ∈ F, ∀ j, ((Sf S).filter fun x => lev S x = j).card = 0 ∨
        j ≤ ((Sf S).filter fun x => lev S x = j).card) ∧
      (∀ S ∈ F, ∀ x ∈ Sf S, lev S x ≤ τ) := by
  classical
  obtain ⟨m, lev, τ, hm, hmlam, hwt, hleg, hτ⟩ := exists_levelReduction (F.image setIndicator)
    (fun s => lam (univ.filter fun x => 0 < s x)) (by
      intro s hs
      obtain ⟨S, hS, rfl⟩ := mem_image.1 hs
      rw [filter_pos_setIndicator, sum_setIndicator_mul]
      exact hlam S hS)
  set Sf : Finset X → Finset X := fun S => univ.filter fun x => 0 < m (setIndicator S) x
    with hSf
  have hmem : ∀ S ∈ F, setIndicator S ∈ F.image setIndicator := fun S hS => mem_image_of_mem _ hS
  have hmS : ∀ S ∈ F, m (setIndicator S) = setIndicator (Sf S) := fun S hS =>
    (setIndicator_filter_pos fun x => (hm _ (hmem S hS) x).trans (setIndicator_le_one S x)).symm
  have hpos : ∀ S ∈ F, ∀ x ∈ Sf S, 0 < m (setIndicator S) x := fun S _ x hx => by
    simpa [hSf] using hx
  refine ⟨Sf, fun S x => lev (setIndicator S) x, τ, fun S hS x hx => ?_, fun S hS x hx => ?_,
    fun S hS => ?_, fun S hS j => ?_, fun S hS x hx => hτ _ (hmem S hS) x (hpos S hS x hx)⟩
  · have h1 := (hpos S hS x hx).trans_le (hm _ (hmem S hS) x)
    exact setIndicator_pos_iff.1 h1
  · have := hmlam _ (hmem S hS) x (hpos S hS x hx)
    simpa only [filter_pos_setIndicator] using this
  · have := hwt _ (hmem S hS)
    rw [hmS S hS, sum_setIndicator_mul] at this
    exact this
  · have h := hleg _ (hmem S hS) j
    have e : multisetLevelCount m lev (setIndicator S) j =
        ((Sf S).filter fun x => lev (setIndicator S) x = j).card := by
      have h2 := multisetLevelCount_setIndicator (fun _ : Unit => Sf S)
        (fun _ => lev (setIndicator S)) () j
      unfold multisetLevelCount at h2 ⊢
      rw [hmS S hS]
      exact h2
    rw [e] at h
    exact h

end SetProcessing

/-! ### Theorem 1.5 by the paper's route -/

section Theorem15

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Theorem 1.5** of Park–Pham (2024, p. 1298) **by the paper's own route** (Section 2.2,
pp. 1300–1307): the processing steps (`exists_setLevelReduction`, Observations 2.1–2.2), minimum
fragments (Definitions 2.3 and 2.5), Propositions 2.6–2.8 and Lemma 2.9
(`sum_bad_setMinFragmentCover_le`). For every `K ≥ 10^6 + 2`, `p > 0`, a family `F ⊆ 2^X` that
is not `p`-small and weights `λ_S ≥ 0` with `∑_{i ∈ S} λ_S(i) ≥ 1` (display (7)), the uniform
random set `W` of size `min(⌊K |X| p⌋, |X|)` has
`E max_{S ∈ F} ∑_{i ∈ S ∩ W} λ_S(i) ≥ 1/40000`, which is display (8) with `1/40000` in place of
`10^{-11}`.

Proof: if `W` is bad (`∑_{x ∈ S' ∩ W} 100^{-lev S x} < 1/20000` for every processed member `S'`),
the minimum fragments `U(W) = {T(S, W) : S ∈ F}` cover `F` (since `T(S, W) ⊆ S' ⊆ S`), so cost
more than `1/2`; Lemma 2.9 bounds the total cost over bad `W` by
`96 √(|X| p / w) C(|X|, w) ≤ 0.096 C(|X|, w)` (here `w > (K - 2)|X| p ≥ 10^6 |X| p`, since
`|X| p > 1/2`), so at most a `0.192`-fraction of the `W` are bad, and a good `W` has
`max_S ∑_{i ∈ S ∩ W} λ_S(i) ≥ 1/20000`. The paper's `p < 1` is not needed. The size cap is the
convention of `SelectorRandomSubsetBound`; in the capped case `W = X` and the bound is immediate.
The companion `selectorRandomSubsetBound_64` (Key Lemma route) has the smaller `K = 64` and the
larger constant `1/4`. -/
theorem selectorRandomSubsetAvg_ge_of_minFragments {K p : ℝ} (hK : 10 ^ 6 + 2 ≤ K)
    (hp0 : 0 < p) {F : Finset (Finset X)} {lam : Finset X → X → ℝ≥0}
    (hlam : ∀ S ∈ F, 1 ≤ ∑ i ∈ S, lam S i) (hF : ¬ IsPSmall p F) :
    (1 / 40000 : ℝ) ≤
      (∑ W ∈ powersetCard (capSize K p (Fintype.card X)) (univ : Finset X),
          ((F.sup fun S => ∑ i ∈ S ∩ W, lam S i : ℝ≥0) : ℝ)) /
        (Fintype.card X).choose (capSize K p (Fintype.card X)) := by
  obtain ⟨hFne, hnp⟩ := nonempty_and_card_mul_gt hlam hF
  have hfge : ∀ S ∈ F, ∀ W : Finset X, ∑ i ∈ S ∩ W, (lam S i : ℝ) ≤
      ((F.sup fun S => ∑ i ∈ S ∩ W, lam S i : ℝ≥0) : ℝ) := by
    intro S hS W
    have := Finset.le_sup (f := fun S => ∑ i ∈ S ∩ W, lam S i) hS
    exact_mod_cast this
  by_cases hcap : Fintype.card X ≤ ⌊K * Fintype.card X * p⌋₊
  · have hw : capSize K p (Fintype.card X) = Fintype.card X := min_eq_right hcap
    rw [hw, Nat.choose_self, Nat.cast_one, div_one, ← card_univ, powersetCard_self,
      sum_singleton]
    obtain ⟨S, hS⟩ := hFne
    have h1 := hfge S hS univ
    rw [inter_univ] at h1
    have h2 : (1 : ℝ) ≤ ∑ i ∈ S, (lam S i : ℝ) := by exact_mod_cast hlam S hS
    linarith
  push Not at hcap
  set n := Fintype.card X with hn
  have hw : capSize K p n = ⌊K * n * p⌋₊ := min_eq_left hcap.le
  rw [hw]
  set w := ⌊K * n * p⌋₊ with hwdef
  have hw1 : K * n * p < w + 1 := Nat.lt_floor_add_one _
  have hnp0 : (0 : ℝ) ≤ n * p := by positivity
  have hwbig : 10 ^ 6 * ((n : ℝ) * p) < w := by nlinarith
  have hwpos : 0 < w := by
    have : (0 : ℝ) < w := by nlinarith
    exact_mod_cast this
  have hw' : (0 : ℝ) < w := by exact_mod_cast hwpos
  have hqw : (n : ℝ) * p / w ≤ 1 / 10 ^ 6 := by
    rw [div_le_div_iff₀ hw' (by norm_num)]
    linarith
  have hsq : √((n : ℝ) * p / w) ≤ 1 / 1000 := by
    rw [show (1 / 1000 : ℝ) = √(1 / 10 ^ 6) by
      rw [show (1 / 10 ^ 6 : ℝ) = (1 / 1000) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hqw
  have hq : 96 * √((n : ℝ) * p / w) ≤ 1 := by linarith
  -- processing (Observations 2.1–2.2)
  obtain ⟨Sf, lev, τ, hSf, hlw, hwt, hleg, hτ⟩ := exists_setLevelReduction F lam hlam
  set θ : ℝ := 1 / 20000 with hθ
  have hwt' : ∀ S ∈ F, 100 * θ ≤ ∑ x ∈ Sf S, lw (lev S x) := fun S hS => by
    have := hwt S hS
    rw [hθ]
    linarith
  -- minimum fragments
  have hex : ∀ S W : Finset X, ∃ T : Finset X, ∃ b : ℤ, S ∈ F →
      IsMinMultisetFragment (fun i => setIndicator (Sf i)) lev F S (setIndicator W)
        (setIndicator T) b ∧ b ≤ τ := by
    intro S W
    by_cases hS : S ∈ F
    · obtain ⟨T, b, hT, hb⟩ := exists_isMinMultisetFragment
        (m := fun i => setIndicator (Sf i)) (lev := lev) hS (setIndicator W) (τ := τ)
        (fun x hx => hτ S hS x (setIndicator_pos_iff.1 hx))
      have hTeq := (eq_setIndicator_of_le_sub hT.2.1.1).1
      rw [hTeq] at hT
      exact ⟨_, b, fun _ => ⟨hT, hb⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hS⟩
  choose Tf bf hTf using hex
  have h29 : ∑ W ∈ (powersetCard w (univ : Finset X)).filter
        (fun W => ∀ S ∈ F, ∑ x ∈ Sf S ∩ W, lw (lev S x) < θ),
        ∑ U ∈ F.image (fun S => Tf S W), p ^ U.card ≤
      96 * √((n : ℝ) * p / w) * n.choose w := by
    have h := sum_bad_setMinFragmentCover_le (Sf := Sf) (lev := lev) (F := F) (θ := θ) (τ := τ)
      (w := w) hwt' hleg hp0.le hwpos hq Tf bf
      (fun S hS W => (hTf S W hS).1) (fun S hS W => (hTf S W hS).2)
    convert h using 3
  -- the fragment covers
  have hTsub : ∀ S ∈ F, ∀ W, Tf S W ⊆ S := by
    intro S hS W
    have h2 := subset_sdiff_iff_setIndicator_le.2 (hTf S W hS).1.2.1.1
    exact (h2.trans sdiff_subset).trans (hSf S hS)
  have hcost : ∀ W : Finset X, 1 / 2 < ∑ U ∈ F.image (fun S => Tf S W), p ^ U.card := by
    intro W
    by_contra hle
    push Not at hle
    exact hF ⟨_, fun T hT => ⟨Tf T W, mem_image_of_mem _ hT, hTsub T hT W⟩, hle⟩
  have hC0 : (0 : ℝ) ≤ n.choose w := Nat.cast_nonneg _
  have hbadcard : (((powersetCard w (univ : Finset X)).filter
      (fun W => ∀ S ∈ F, ∑ x ∈ Sf S ∩ W, lw (lev S x) < θ)).card : ℝ) ≤
        192 / 1000 * n.choose w := by
    have h1 : ∑ _W ∈ (powersetCard w (univ : Finset X)).filter
        (fun W => ∀ S ∈ F, ∑ x ∈ Sf S ∩ W, lw (lev S x) < θ), (1 / 2 : ℝ) ≤
        ∑ W ∈ (powersetCard w (univ : Finset X)).filter
          (fun W => ∀ S ∈ F, ∑ x ∈ Sf S ∩ W, lw (lev S x) < θ),
          ∑ U ∈ F.image (fun S => Tf S W), p ^ U.card :=
      sum_le_sum fun W _ => (hcost W).le
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 := h1.trans h29
    have h3 : 96 * √((n : ℝ) * p / w) * n.choose w ≤ 96 / 1000 * n.choose w :=
      mul_le_mul_of_nonneg_right (by linarith) hC0
    linarith
  have hgood : ∀ W : Finset X, ¬ (∀ S ∈ F, ∑ x ∈ Sf S ∩ W, lw (lev S x) < θ) →
      θ ≤ ((F.sup fun S => ∑ i ∈ S ∩ W, lam S i : ℝ≥0) : ℝ) := by
    intro W hW
    simp only [not_forall, not_lt, exists_prop] at hW
    obtain ⟨S, hS, hθS⟩ := hW
    refine hθS.trans (le_trans ?_ (hfge S hS W))
    calc ∑ x ∈ Sf S ∩ W, lw (lev S x) ≤ ∑ x ∈ Sf S ∩ W, (lam S x : ℝ) :=
          sum_le_sum fun x hx => hlw S hS x (mem_inter.1 hx).1
      _ ≤ ∑ x ∈ S ∩ W, (lam S x : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (inter_subset_inter (hSf S hS) (subset_refl W))
            fun _ _ _ => NNReal.coe_nonneg _
  have hchoose : (0 : ℝ) < n.choose w := by exact_mod_cast Nat.choose_pos hcap.le
  have hsplit := card_filter_add_card_filter_not (s := powersetCard w (univ : Finset X))
    (fun W => ∀ S ∈ F, ∑ x ∈ Sf S ∩ W, lw (lev S x) < θ)
  rw [card_powersetCard, card_univ, ← hn] at hsplit
  have hsplit' : (((powersetCard w (univ : Finset X)).filter
      (fun W => ∀ S ∈ F, ∑ x ∈ Sf S ∩ W, lw (lev S x) < θ)).card : ℝ) +
      (((powersetCard w (univ : Finset X)).filter
        (fun W => ¬ ∀ S ∈ F, ∑ x ∈ Sf S ∩ W, lw (lev S x) < θ)).card : ℝ) =
      n.choose w := by exact_mod_cast hsplit
  have hsum : θ * (((powersetCard w (univ : Finset X)).filter
      (fun W => ¬ ∀ S ∈ F, ∑ x ∈ Sf S ∩ W, lw (lev S x) < θ)).card : ℝ) ≤
      ∑ W ∈ powersetCard w (univ : Finset X),
        ((F.sup fun S => ∑ i ∈ S ∩ W, lam S i : ℝ≥0) : ℝ) := by
    calc _ = ∑ _W ∈ (powersetCard w (univ : Finset X)).filter
          (fun W => ¬ ∀ S ∈ F, ∑ x ∈ Sf S ∩ W, lw (lev S x) < θ), θ := by
          rw [sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ W ∈ (powersetCard w (univ : Finset X)).filter
          (fun W => ¬ ∀ S ∈ F, ∑ x ∈ Sf S ∩ W, lw (lev S x) < θ),
            ((F.sup fun S => ∑ i ∈ S ∩ W, lam S i : ℝ≥0) : ℝ) :=
          sum_le_sum fun W hW => hgood W (mem_filter.1 hW).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun W _ _ =>
          NNReal.coe_nonneg _
  rw [le_div_iff₀ hchoose]
  rw [hθ] at hsum
  nlinarith

/-- **Theorem 1.5** of Park–Pham (2024, p. 1298) by the paper's own route, for every
`K ≥ 10^6 + 2` (`selectorRandomSubsetAvg_ge_of_minFragments`; the paper takes `K` sufficiently
large). The Key Lemma route gives `K = 64` (`selectorRandomSubsetBound_64`). -/
theorem selectorRandomSubsetBound_of_minFragments {K : ℝ} (hK : 10 ^ 6 + 2 ≤ K) :
    SelectorRandomSubsetBound K := by
  intro X _ _ p hp0 _ F lam hlam hF
  have h := selectorRandomSubsetAvg_ge_of_minFragments hK hp0 hlam hF
  have h11 : (10 : ℝ) ^ (-11 : ℤ) ≤ 1 / 40000 := by norm_num
  exact h11.trans h

end Theorem15

/-! ### Theorem 1.4 from Theorem 1.5 (Section 2.1, p. 1300) -/

section Reduction

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `max_{S ∈ F} ∑_{i ∈ S ∩ W} λ_S(i)`, the quantity averaged in display (8) of Theorem 1.5
(Park–Pham 2024, p. 1298). The empty maximum is `0`. -/
noncomputable def famSupInter (F : Finset (Finset X)) (lam : Finset X → X → ℝ≥0)
    (W : Finset X) : ℝ≥0 :=
  F.sup fun S => ∑ i ∈ S ∩ W, lam S i

omit [Fintype X] in
lemma famSupInter_mono (F : Finset (Finset X)) (lam : Finset X → X → ℝ≥0) {A B : Finset X}
    (h : A ⊆ B) : famSupInter F lam A ≤ famSupInter F lam B :=
  Finset.sup_mono_fun fun S _ => sum_le_sum_of_subset (inter_subset_inter (subset_refl S) h)

omit [Fintype X] in
lemma famSupInter_le_famSup (F : Finset (Finset X)) (lam : Finset X → X → ℝ≥0) (A : Finset X) :
    famSupInter F lam A ≤ famSup F lam A :=
  Finset.sup_mono_fun fun _ _ => sum_le_sum_of_subset inter_subset_right

omit [Fintype X] in
/-- Double counting: for `a ≤ b`,
`∑_{B ⊆ U, |B| = b} ∑_{A ⊆ B, |A| = a} φ(A) = C(|U| - a, b - a) ∑_{A ⊆ U, |A| = a} φ(A)`. -/
lemma sum_powersetCard_sum_powersetCard (U : Finset X) {a b : ℕ} (hab : a ≤ b)
    (φ : Finset X → ℝ) :
    ∑ B ∈ powersetCard b U, ∑ A ∈ powersetCard a B, φ A =
      ((U.card - a).choose (b - a) : ℝ) * ∑ A ∈ powersetCard a U, φ A := by
  have h1 : ∀ B ∈ powersetCard b U, ∑ A ∈ powersetCard a B, φ A =
      ∑ A ∈ powersetCard a U, if A ⊆ B then φ A else 0 := by
    intro B hB
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext A
    simp only [mem_powersetCard, mem_filter]
    have hBU := (mem_powersetCard.1 hB).1
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.trans hBU, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, h2⟩
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  refine sum_congr rfl fun A hA => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  obtain ⟨hAU, hAc⟩ := mem_powersetCard.1 hA
  have himg : (powersetCard b U).filter (fun B => A ⊆ B) =
      (powersetCard (b - a) (U \ A)).image (fun C => A ∪ C) := by
    ext B
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨hBU, hBc⟩, hAB⟩
      refine ⟨B \ A, ⟨sdiff_subset_sdiff hBU le_rfl, ?_⟩, union_sdiff_of_subset hAB⟩
      rw [card_sdiff_of_subset hAB, hBc, hAc]
    · rintro ⟨C, ⟨hCU, hCc⟩, rfl⟩
      have hd : Disjoint A C := disjoint_of_subset_right hCU disjoint_sdiff
      refine ⟨⟨union_subset hAU (hCU.trans sdiff_subset), ?_⟩, subset_union_left⟩
      rw [card_union_of_disjoint hd, hAc, hCc]
      omega
  have hinj : Set.InjOn (fun C => A ∪ C) (powersetCard (b - a) (U \ A) : Set (Finset X)) := by
    intro C hC C' hC' h
    have hd : Disjoint A C :=
      disjoint_of_subset_right (mem_powersetCard.1 hC).1 disjoint_sdiff
    have hd' : Disjoint A C' :=
      disjoint_of_subset_right (mem_powersetCard.1 hC').1 disjoint_sdiff
    have h' : A ∪ C = A ∪ C' := h
    rw [← union_sdiff_cancel_left hd, h', union_sdiff_cancel_left hd']
  have hcard : ((powersetCard b U).filter (fun B => A ⊆ B)).card = (U.card - a).choose (b - a) := by
    rw [himg, card_image_of_injOn hinj, card_powersetCard, card_sdiff_of_subset hAU, hAc]
  rw [hcard]

omit [Fintype X] in
/-- `∑_{A ⊆ W, |A| = m} ∑_{i ∈ A} c_i = C(|W| - 1, m - 1) ∑_{i ∈ W} c_i` for `m ≥ 1`: a uniform
`m`-subset of `W` is an `m / |W|`-fraction of `W` on average. -/
lemma sum_powersetCard_sum (W : Finset X) {m : ℕ} (hm : 1 ≤ m) (c : X → ℝ) :
    ∑ A ∈ powersetCard m W, ∑ i ∈ A, c i = ((W.card - 1).choose (m - 1) : ℝ) * ∑ i ∈ W, c i := by
  have h := sum_powersetCard_sum_powersetCard W hm (fun A => ∑ i ∈ A, c i)
  have h1 : ∀ B : Finset X, ∑ A ∈ powersetCard 1 B, ∑ i ∈ A, c i = ∑ i ∈ B, c i := by
    intro B
    rw [powersetCard_one, sum_map]
    simp
  simp only [h1] at h
  exact h

/-- The slice comparison behind the reduction of Theorem 1.4 to Theorem 1.5 (Park–Pham 2024,
p. 1300: "choosing `W'` as choosing `W` first and then picking a `γ`-fraction of it"). For
`1 ≤ w ≤ n = |X|` and every `m`, with `g = famSupInter F λ`,
`min(m, w) C(n, m) ∑_{|W| = w} g(W) ≤ w C(n, w) ∑_{|A| = m} g(A)`: the average of `g` over
`m`-sets is at least `min(m, w) / w` times its average over `w`-sets. For `m ≥ w` this is the
monotonicity of `g`; for `m < w` it uses that `g` is a maximum of linear functionals. -/
lemma min_mul_choose_mul_sum_le (F : Finset (Finset X)) (lam : Finset X → X → ℝ≥0) {w : ℕ}
    (hwn : w ≤ Fintype.card X) (m : ℕ) :
    (min m w : ℕ) * ((Fintype.card X).choose m : ℝ) *
        ∑ W ∈ powersetCard w (univ : Finset X), (famSupInter F lam W : ℝ) ≤
      (w : ℝ) * (Fintype.card X).choose w *
        ∑ A ∈ powersetCard m (univ : Finset X), (famSupInter F lam A : ℝ) := by
  set n := Fintype.card X with hn
  set g : Finset X → ℝ := fun W => (famSupInter F lam W : ℝ) with hg
  have hg0 : ∀ W, 0 ≤ g W := fun W => NNReal.coe_nonneg _
  have hSW : 0 ≤ ∑ W ∈ powersetCard w (univ : Finset X), g W := sum_nonneg fun W _ => hg0 W
  have hSA : 0 ≤ ∑ A ∈ powersetCard m (univ : Finset X), g A := sum_nonneg fun A _ => hg0 A
  rcases le_or_gt w m with hwm | hmw
  · -- `m ≥ w`: monotonicity
    rw [min_eq_right hwm]
    have hDC := sum_powersetCard_sum_powersetCard (univ : Finset X) hwm g
    rw [card_univ, ← hn] at hDC
    have hmono : ∀ B ∈ powersetCard m (univ : Finset X),
        ∑ A ∈ powersetCard w B, g A ≤ (m.choose w : ℝ) * g B := by
      intro B hB
      have hBc := (mem_powersetCard.1 hB).2
      calc ∑ A ∈ powersetCard w B, g A ≤ ∑ _A ∈ powersetCard w B, g B :=
            sum_le_sum fun A hA => by
              simp only [hg]
              exact_mod_cast famSupInter_mono F lam (mem_powersetCard.1 hA).1
        _ = (m.choose w : ℝ) * g B := by rw [sum_const, card_powersetCard, hBc, nsmul_eq_mul]
    have h1 : ((n - w).choose (m - w) : ℝ) * ∑ W ∈ powersetCard w (univ : Finset X), g W ≤
        (m.choose w : ℝ) * ∑ B ∈ powersetCard m (univ : Finset X), g B := by
      rw [← hDC, mul_sum]
      exact sum_le_sum hmono
    have hid : (n.choose m : ℝ) * m.choose w = n.choose w * (n - w).choose (m - w) := by
      exact_mod_cast Nat.choose_mul hwm
    have hmw0 : (0 : ℝ) < m.choose w := by exact_mod_cast Nat.choose_pos hwm
    have hCw : (0 : ℝ) ≤ n.choose w := Nat.cast_nonneg _
    have h2 : (m.choose w : ℝ) * ((n.choose m : ℝ) * ∑ W ∈ powersetCard w (univ : Finset X), g W)
        ≤ (m.choose w : ℝ) * ((n.choose w : ℝ) *
          ∑ A ∈ powersetCard m (univ : Finset X), g A) := by
      calc (m.choose w : ℝ) * ((n.choose m : ℝ) * ∑ W ∈ powersetCard w (univ : Finset X), g W)
          = (n.choose w : ℝ) * (((n - w).choose (m - w) : ℝ) *
              ∑ W ∈ powersetCard w (univ : Finset X), g W) := by
            rw [← mul_assoc, mul_comm (m.choose w : ℝ), hid]
            ring
        _ ≤ (n.choose w : ℝ) * ((m.choose w : ℝ) *
              ∑ B ∈ powersetCard m (univ : Finset X), g B) :=
            mul_le_mul_of_nonneg_left h1 hCw
        _ = _ := by ring
    have h3 := le_of_mul_le_mul_left h2 hmw0
    have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
    calc (w : ℝ) * (n.choose m : ℝ) * ∑ W ∈ powersetCard w (univ : Finset X), g W
        = (w : ℝ) * ((n.choose m : ℝ) * ∑ W ∈ powersetCard w (univ : Finset X), g W) := by ring
      _ ≤ (w : ℝ) * ((n.choose w : ℝ) * ∑ A ∈ powersetCard m (univ : Finset X), g A) :=
          mul_le_mul_of_nonneg_left h3 hw0
      _ = _ := by ring
  · -- `m < w`: averaging a linear functional
    rw [min_eq_left hmw.le]
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · rw [hm0]
      simp only [Nat.cast_zero, zero_mul]
      positivity
    have hDC := sum_powersetCard_sum_powersetCard (univ : Finset X) hmw.le g
    rw [card_univ, ← hn] at hDC
    have hlow : ∀ W ∈ powersetCard w (univ : Finset X),
        ((w - 1).choose (m - 1) : ℝ) * g W ≤ ∑ A ∈ powersetCard m W, g A := by
      intro W hW
      have hWc := (mem_powersetCard.1 hW).2
      rcases F.eq_empty_or_nonempty with hF0 | hFne
      · have : g W = 0 := by simp [hg, famSupInter, hF0]
        rw [this, mul_zero]
        exact sum_nonneg fun A _ => hg0 A
      obtain ⟨S, hS, hSeq⟩ := exists_mem_eq_sup F hFne (fun S => ∑ i ∈ S ∩ W, lam S i)
      set c : X → ℝ := fun i => if i ∈ S then (lam S i : ℝ) else 0 with hc
      have hcA : ∀ A : Finset X, ∑ i ∈ A, c i = ∑ i ∈ S ∩ A, (lam S i : ℝ) := by
        intro A
        rw [hc, sum_ite_mem, inter_comm]
      have hgW : g W = ∑ i ∈ W, c i := by
        rw [hcA]
        simp only [hg, famSupInter, hSeq, NNReal.coe_sum]
      have hlin := sum_powersetCard_sum W (Nat.one_le_iff_ne_zero.2 hm0.ne') c
      rw [hWc, ← hgW] at hlin
      rw [← hlin]
      refine sum_le_sum fun A _ => ?_
      rw [hcA]
      have := Finset.le_sup (f := fun S => ∑ i ∈ S ∩ A, lam S i) hS
      simp only [hg, famSupInter]
      exact_mod_cast this
    have h1 : ((w - 1).choose (m - 1) : ℝ) * ∑ W ∈ powersetCard w (univ : Finset X), g W ≤
        ((n - m).choose (w - m) : ℝ) * ∑ A ∈ powersetCard m (univ : Finset X), g A := by
      rw [← hDC, mul_sum]
      exact sum_le_sum hlow
    have hid1 : (n.choose w : ℝ) * w.choose m = n.choose m * (n - m).choose (w - m) := by
      exact_mod_cast Nat.choose_mul hmw.le
    have hid2 : (w : ℝ) * (w - 1).choose (m - 1) = w.choose m * m := by
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      exact_mod_cast Nat.add_one_mul_choose_eq w' m'
    have hpos : (0 : ℝ) < (n - m).choose (w - m) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hCw : (0 : ℝ) ≤ n.choose w := Nat.cast_nonneg _
    have h2 : ((n - m).choose (w - m) : ℝ) *
          ((m : ℝ) * (n.choose m : ℝ) * ∑ W ∈ powersetCard w (univ : Finset X), g W) ≤
        ((n - m).choose (w - m) : ℝ) *
          ((w : ℝ) * (n.choose w : ℝ) * ∑ A ∈ powersetCard m (univ : Finset X), g A) := by
      calc ((n - m).choose (w - m) : ℝ) *
            ((m : ℝ) * (n.choose m : ℝ) * ∑ W ∈ powersetCard w (univ : Finset X), g W)
          = (n.choose w : ℝ) * (((w : ℝ) * (w - 1).choose (m - 1)) *
              ∑ W ∈ powersetCard w (univ : Finset X), g W) := by
            rw [hid2]
            linear_combination (-(m : ℝ) * (∑ W ∈ powersetCard w (univ : Finset X), g W)) * hid1
        _ = (n.choose w : ℝ) * (w : ℝ) * (((w - 1).choose (m - 1) : ℝ) *
              ∑ W ∈ powersetCard w (univ : Finset X), g W) := by ring
        _ ≤ (n.choose w : ℝ) * (w : ℝ) * (((n - m).choose (w - m) : ℝ) *
              ∑ A ∈ powersetCard m (univ : Finset X), g A) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h2 hpos

/-- `E φ(X_p) = ∑_m p^m (1-p)^{n-m} ∑_{|A| = m} φ(A)`: the law of `X_p` is uniform on each slice
`{|A| = m}`. -/
lemma sum_muP_mul_eq_sum_slices (p : ℝ) (φ : Finset X → ℝ) :
    ∑ A : Finset X, muP p A * φ A = ∑ m ∈ range (Fintype.card X + 1),
      p ^ m * (1 - p) ^ (Fintype.card X - m) * ∑ A ∈ powersetCard m (univ : Finset X), φ A := by
  rw [← sum_fiberwise_of_maps_to (g := fun A : Finset X => A.card)
    (t := range (Fintype.card X + 1))
    (fun A _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ A)))]
  refine sum_congr rfl fun m _ => ?_
  have hfib : (univ : Finset (Finset X)).filter (fun A => A.card = m) =
      powersetCard m (univ : Finset X) := by
    rw [powersetCard_eq_filter, powerset_univ]
  rw [hfib, mul_sum]
  refine sum_congr rfl fun A hA => ?_
  rw [muP, card_compl, (mem_powersetCard.1 hA).2]

/-- **The reduction of Theorem 1.4 to Theorem 1.5** (Park–Pham 2024, p. 1300), in averaged form:
for `0 ≤ p ≤ 1`, `1 ≤ w ≤ |X|` and `|X| p ≤ w`, if the average of
`max_{S ∈ F} ∑_{i ∈ S ∩ W} λ_S(i)` over the `w`-element sets `W` is at least `c`, then
`E max_{S ∈ F} ∑_{i ∈ X_p} λ_S(i) ≥ c |X| p / (2 w)`.

The paper conditions on `|X_p| ≥ N` with `N = max(⌊|X| p⌋, 1)` and uses the cited bound
`P(|X_p| ≥ ⌊|X| p⌋) ≥ 1/2` on the median of the binomial law (Lord 2010) when `|X| p ≥ 1`. Here
the slice comparison `min_mul_choose_mul_sum_le` gives
`E g(X_p) ≥ (c / w) E min(|X_p|, w)`, and `min(k, w) ≥ k - k² / (4 w)` with
`E |X_p|² ≤ |X| p + (|X| p)²` gives `E min(|X_p|, w) ≥ |X| p / 2`; no bound on the median is
needed and the two cases of the paper are not separated. -/
theorem mul_card_mul_le_sum_muP_famSup {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset (Finset X)) (lam : Finset X → X → ℝ≥0) {w : ℕ} (hw1 : 1 ≤ w)
    (hwn : w ≤ Fintype.card X) (hnpw : (Fintype.card X : ℝ) * p ≤ w) {c : ℝ}
    (havg : c ≤ (∑ W ∈ powersetCard w (univ : Finset X), (famSupInter F lam W : ℝ)) /
      (Fintype.card X).choose w) :
    c * (Fintype.card X * p) / (2 * w) ≤ ∑ A : Finset X, muP p A * (famSup F lam A : ℝ) := by
  set n := Fintype.card X with hn
  set g : Finset X → ℝ := fun W => (famSupInter F lam W : ℝ) with hg
  set a := (∑ W ∈ powersetCard w (univ : Finset X), g W) / n.choose w with ha
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw1
  have hCw : (0 : ℝ) < n.choose w := by exact_mod_cast Nat.choose_pos hwn
  have hg0 : ∀ W, 0 ≤ g W := fun W => NNReal.coe_nonneg _
  have ha0 : 0 ≤ a := div_nonneg (sum_nonneg fun W _ => hg0 W) hCw.le
  have hsumW : ∑ W ∈ powersetCard w (univ : Finset X), g W = a * n.choose w := by
    rw [ha, div_mul_cancel₀ _ hCw.ne']
  have hmu0 : ∀ A : Finset X, 0 ≤ muP p A := fun A => muP_nonneg hp0 hp1 A
  -- slice by slice: `E g ≥ (a / w) E min(|X_p|, w)`
  have hslice : ∀ m, ∑ A ∈ powersetCard m (univ : Finset X), (min A.card w : ℕ) * a / w ≤
      ∑ A ∈ powersetCard m (univ : Finset X), g A := by
    intro m
    have h := min_mul_choose_mul_sum_le F lam hwn m
    rw [← hn] at h
    have hl : ∑ A ∈ powersetCard m (univ : Finset X), ((min A.card w : ℕ) : ℝ) * a / w =
        (min m w : ℕ) * (n.choose m : ℝ) * a / w := by
      rw [sum_congr rfl fun A hA => by rw [(mem_powersetCard.1 hA).2], sum_const,
        card_powersetCard, card_univ, nsmul_eq_mul]
      ring
    rw [hl, div_le_iff₀ hw']
    have h' : (min m w : ℕ) * (n.choose m : ℝ) * a * n.choose w ≤
        (∑ A ∈ powersetCard m (univ : Finset X), g A) * w * n.choose w := by
      have := h
      rw [hsumW] at this
      linarith
    exact le_of_mul_le_mul_right h' hCw
  have hstepA : ∑ A : Finset X, muP p A * ((min A.card w : ℕ) * a / w) ≤
      ∑ A : Finset X, muP p A * g A := by
    rw [sum_muP_mul_eq_sum_slices p (fun A => ((min A.card w : ℕ) : ℝ) * a / w),
      sum_muP_mul_eq_sum_slices p g]
    refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hslice m) ?_
    have : 0 ≤ 1 - p := by linarith
    positivity
  -- `E min(|X_p|, w) ≥ n p / 2`
  have hmin : ∀ A : Finset X,
      (A.card : ℝ) - (A.card : ℝ) ^ 2 / (4 * w) ≤ ((min A.card w : ℕ) : ℝ) := by
    intro A
    have hk : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    rcases le_total A.card w with h | h
    · rw [min_eq_left h]
      have : 0 ≤ (A.card : ℝ) ^ 2 / (4 * w) :=
        div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hw'.le)
      linarith
    · rw [min_eq_right h]
      have h' : (w : ℝ) ≤ A.card := by exact_mod_cast h
      have : (A.card : ℝ) - w ≤ (A.card : ℝ) ^ 2 / (4 * w) := by
        rw [le_div_iff₀ (mul_pos (by norm_num) hw')]
        nlinarith [sq_nonneg ((A.card : ℝ) - 2 * w)]
      linarith
  have hE1 := sum_muP_mul_card (α := X) p
  have hE2 := sum_muP_mul_card_sq_le (α := X) p
  rw [← hn] at hE1 hE2
  have hEmin : (n : ℝ) * p / 2 ≤ ∑ A : Finset X, muP p A * ((min A.card w : ℕ) : ℝ) := by
    have h1 : ∑ A : Finset X, muP p A * ((A.card : ℝ) - (A.card : ℝ) ^ 2 / (4 * w)) ≤
        ∑ A : Finset X, muP p A * ((min A.card w : ℕ) : ℝ) :=
      sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hmin A) (hmu0 A)
    have h2 : ∑ A : Finset X, muP p A * ((A.card : ℝ) - (A.card : ℝ) ^ 2 / (4 * w)) =
        (n : ℝ) * p - (∑ A : Finset X, muP p A * (A.card : ℝ) ^ 2) / (4 * w) := by
      rw [← hE1, sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun A _ => ?_
      ring
    have hnp0 : (0 : ℝ) ≤ n * p := by positivity
    have h3 : (∑ A : Finset X, muP p A * (A.card : ℝ) ^ 2) / (4 * w) ≤ (n : ℝ) * p / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hw1' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
      nlinarith
    linarith
  -- assembling
  have hfam : ∑ A : Finset X, muP p A * g A ≤ ∑ A : Finset X, muP p A * (famSup F lam A : ℝ) :=
    sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
      (by simp only [hg]; exact_mod_cast famSupInter_le_famSup F lam A) (hmu0 A)
  have hlin : ∑ A : Finset X, muP p A * ((min A.card w : ℕ) * a / w) =
      a / w * ∑ A : Finset X, muP p A * ((min A.card w : ℕ) : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun A _ => ?_
    ring
  have hca : c * (n * p) / (2 * w) ≤ a * (n * p) / (2 * w) := by
    have : (0 : ℝ) ≤ n * p := by positivity
    rw [div_le_div_iff_of_pos_right (by positivity)]
    exact mul_le_mul_of_nonneg_right havg this
  calc c * (n * p) / (2 * w) ≤ a * (n * p) / (2 * w) := hca
    _ = a / w * ((n : ℝ) * p / 2) := by field_simp
    _ ≤ a / w * ∑ A : Finset X, muP p A * ((min A.card w : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hEmin (div_nonneg ha0 hw'.le)
    _ = ∑ A : Finset X, muP p A * ((min A.card w : ℕ) * a / w) := hlin.symm
    _ ≤ ∑ A : Finset X, muP p A * g A := hstepA
    _ ≤ _ := hfam

/-- **Theorem 1.4 from Theorem 1.5** for the sizes of `SelectorRandomSubsetBound`
(Park–Pham 2024, p. 1300): for `K ≥ 3`, `0 < p < 1`, `F` not `p`-small with weights as in (5),
if the average in (8) over `W` of size `min(⌊K |X| p⌋, |X|)` is at least `c ≥ 0`, then
`E sup_{S ∈ F} ∑_{i ∈ X_p} λ_S(i) ≥ c / (2K)`. The paper obtains `c / (4K)` (its
`L = 4 · 10^{11} K`). -/
theorem div_two_mul_le_sum_muP_famSup {K p : ℝ} (hK : 3 ≤ K) (hp0 : 0 < p) (hp1 : p < 1)
    {F : Finset (Finset X)} {lam : Finset X → X → ℝ≥0} (hlam : ∀ S ∈ F, 1 ≤ ∑ i ∈ S, lam S i)
    (hF : ¬ IsPSmall p F) {c : ℝ} (hc : 0 ≤ c)
    (havg : c ≤ (∑ W ∈ powersetCard (capSize K p (Fintype.card X)) (univ : Finset X),
          ((F.sup fun S => ∑ i ∈ S ∩ W, lam S i : ℝ≥0) : ℝ)) /
        (Fintype.card X).choose (capSize K p (Fintype.card X))) :
    c / (2 * K) ≤ ∑ A : Finset X, muP p A * (famSup F lam A : ℝ) := by
  obtain ⟨_, hnp⟩ := nonempty_and_card_mul_gt hlam hF
  set n := Fintype.card X with hn
  set w := capSize K p n with hw
  have hn1 : 1 ≤ n := by
    by_contra h
    push Not at h
    have : n = 0 := by omega
    rw [this] at hnp
    simp at hnp
    linarith
  have hfl1 : (K * n * p : ℝ) - 1 < ⌊K * n * p⌋₊ := by
    have := Nat.lt_floor_add_one (K * n * p)
    linarith
  have hKnp : (0 : ℝ) ≤ K * n * p := by positivity
  have hw1 : 1 ≤ w := by
    rw [hw, capSize]
    refine le_min ?_ hn1
    have : (1 : ℝ) < ⌊K * n * p⌋₊ + 1 := by nlinarith
    have : (0 : ℝ) < ⌊K * n * p⌋₊ := by linarith
    exact_mod_cast this
  have hwn : w ≤ n := min_le_right _ _
  have hnpw : (n : ℝ) * p ≤ w := by
    rw [hw, capSize, Nat.cast_min]
    refine le_min ?_ ?_
    · nlinarith
    · have : (n : ℝ) * p ≤ n * 1 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        nlinarith
      linarith
  have hwK : (w : ℝ) ≤ K * n * p := by
    have h1 : (w : ℝ) ≤ ⌊K * n * p⌋₊ := by exact_mod_cast min_le_left _ _
    exact h1.trans (Nat.floor_le hKnp)
  have h := mul_card_mul_le_sum_muP_famSup hp0.le hp1.le F lam hw1 hwn hnpw (c := c) havg
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw1
  have hKpos : (0 : ℝ) < K := by linarith
  refine le_trans ?_ h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : c * w ≤ c * (K * (n * p)) := mul_le_mul_of_nonneg_left (by linarith) hc
  nlinarith

/-- **Theorem 1.5 implies Theorem 1.4** (Park–Pham 2024, Section 2.1, p. 1300), with
`L' = 2 · 10^{11} K` for every `K ≥ 3` (the paper: `L' = 4 · 10^{11} K`), through
`div_two_mul_le_sum_muP_famSup`. The hypothesis is witnessed by
`selectorRandomSubsetBound_of_minFragments` (`K ≥ 10^6 + 2`) and by `selectorRandomSubsetBound_64`
(`K = 64`). -/
theorem selectorMeanBound_of_selectorRandomSubsetBound {K : ℝ} (hK : 3 ≤ K)
    (h : SelectorRandomSubsetBound K) : SelectorMeanBound (2 * 10 ^ 11 * K) := by
  intro X _ _ p hp0 hp1 F lam hlam hF
  have h4 := div_two_mul_le_sum_muP_famSup hK hp0 hp1 hlam hF (by positivity)
    (h X p hp0 hp1 F lam hlam hF)
  refine le_trans (le_of_eq ?_) h4
  have h10 : (10 : ℝ) ^ (-11 : ℤ) = 1 / 100000000000 := by norm_num
  rw [h10]
  ring

/-- **Theorem 1.4** of Park–Pham (2024, pp. 1297–1298) by the paper's own route: Theorem 1.5 via
minimum fragments (`selectorRandomSubsetAvg_ge_of_minFragments` with `K = 10^6 + 2` and constant
`1/40000`), then the reduction of p. 1300 (`div_two_mul_le_sum_muP_famSup`):
`L' = 80000 (10^6 + 2) ≈ 8.0 · 10^{10}`. The Key Lemma route gives `L' = 1024`
(`selectorMeanBound_1024`). -/
theorem selectorMeanBound_of_minFragments : SelectorMeanBound (80000 * (10 ^ 6 + 2)) := by
  intro X _ _ p hp0 hp1 F lam hlam hF
  have h5 := selectorRandomSubsetAvg_ge_of_minFragments (K := 10 ^ 6 + 2) le_rfl hp0 hlam hF
  have h4 := div_two_mul_le_sum_muP_famSup (K := 10 ^ 6 + 2) (by norm_num) hp0 hp1 hlam hF
    (by norm_num) h5
  refine le_trans (le_of_eq ?_) h4
  norm_num

/-- **Theorem 1.2** of Park–Pham (2024, p. 1294) by the paper's own route (Theorem 1.5 via
minimum fragments, then Theorem 1.4, then Section 2.1), for every `L > 80000 (10^6 + 2)`
(finite `Λ`, `E sup > 0`, as in `SelectorConjectureBound`). The Key Lemma route gives every
`L > 1024` (`selectorConjectureBound_of_lt`). -/
theorem selectorConjectureBound_of_minFragments {L : ℝ} (hL : 80000 * (10 ^ 6 + 2) < L) :
    SelectorConjectureBound L :=
  selectorConjectureBound_of_selectorMeanBound_of_lt (by norm_num) hL
    selectorMeanBound_of_minFragments

end Reduction

/-! ### Non-vacuity -/

section Examples

/-- Non-vacuity of Proposition 2.7 (`IsMinFragment.nine_tenths_le`) and of the existence of
minimum fragments: for `X = Fin 2`, `F = {X}` with all levels `0` (weights `1`) and `W = ∅`
(bad: its overlap with `X` has weight `0 < 10^{-10}`), a minimum `(X, ∅)`-fragment exists, its
index is `b ≥ 0` (Proposition 2.8), and Proposition 2.7 forces `|T| ≥ .9 · 2`, so `T = X`. -/
theorem isMinFragment_nine_tenths_example :
    ∃ T : Finset (Fin 2), ∃ b : ℤ,
      IsMinFragment (fun _ _ => 0) {univ} univ ∅ T b ∧ 0 ≤ b ∧ T = univ := by
  obtain ⟨T, b, hT, hbτ⟩ := exists_isMinFragment (lev := fun (_ : Finset (Fin 2)) _ => 0)
    (F := {univ}) (mem_singleton_self univ) ∅ (τ := 0) (fun _ _ => le_rfl)
  have hb : 0 ≤ b := by
    rcases eq_or_lt_of_le hT.1 with h | h
    · refine absurd (h ▸ hT.2.1) (not_isFragment_neg_one ?_ ?_ _ _)
      · intro S' hS'
        rw [mem_singleton.1 hS']
        simp [lw]
        norm_num
      · intro S' _
        simp
    · omega
  have hb0 : b = 0 := by omega
  subst hb0
  obtain ⟨_, S', hS', hf⟩ := hT.2.1
  have h9 := hT.nine_tenths_le hS' hf
  have hlow : lowCount (fun (_ : Finset (Fin 2)) _ => 0) univ 0 = 2 := by simp [lowCount]
  rw [hlow] at h9
  have hcard : T.card = 2 := by
    have h1 : T.card ≤ 2 := by simpa using card_le_univ T
    have h2 : (9 / 5 : ℝ) ≤ T.card := by norm_num at h9; linarith
    have h3 : 1 < T.card := by
      have : (1 : ℝ) < T.card := by linarith
      exact_mod_cast this
    omega
  refine ⟨T, 0, hT, le_rfl, eq_univ_of_card T ?_⟩
  simpa using hcard

/-- Non-vacuity of Lemma 2.9 (`sum_bad_isMinFragmentCover_le`) with bad sets present: for
`X = Fin 200`, `F = {X}` with all levels `0` (weight `200 = 100 θ` for `θ = 2`), `w = 1` and
`p = 10^{-7}` (`96 √(200 p) ≈ 0.43 ≤ 1`), every one-element `W` is bad (overlap weight
`1 < 2`), and the bound applies to the minimum fragments. -/
theorem sum_bad_isMinFragmentCover_example :
    ∃ (Tf : Finset (Fin 200) → Finset (Fin 200) → Finset (Fin 200))
      (bf : Finset (Fin 200) → Finset (Fin 200) → ℤ),
      (∀ S ∈ ({univ} : Finset (Finset (Fin 200))), ∀ W,
        IsMinFragment (fun _ _ => 0) {univ} S W (Tf S W) (bf S W)) ∧
      ({0} : Finset (Fin 200)) ∈ (powersetCard 1 (univ : Finset (Fin 200))).filter
        (fun W => ∀ S ∈ ({univ} : Finset (Finset (Fin 200))), ∑ _x ∈ S ∩ W, lw 0 < 2) ∧
      ∑ W ∈ (powersetCard 1 (univ : Finset (Fin 200))).filter
          (fun W => ∀ S ∈ ({univ} : Finset (Finset (Fin 200))), ∑ _x ∈ S ∩ W, lw 0 < 2),
        ∑ U ∈ ({univ} : Finset (Finset (Fin 200))).image (fun S => Tf S W),
          (1 / 10 ^ 7 : ℝ) ^ U.card ≤
        96 * √((Fintype.card (Fin 200) : ℝ) * (1 / 10 ^ 7) / ((1 : ℕ) : ℝ)) *
          (Fintype.card (Fin 200)).choose 1 := by
  have hex : ∀ S W : Finset (Fin 200), ∃ T : Finset (Fin 200), ∃ b : ℤ,
      S ∈ ({univ} : Finset (Finset (Fin 200))) →
        IsMinFragment (fun _ _ => 0) {univ} S W T b ∧ b ≤ 0 := by
    intro S W
    by_cases hS : S ∈ ({univ} : Finset (Finset (Fin 200)))
    · obtain ⟨T, b, hT, hb⟩ := exists_isMinFragment (lev := fun (_ : Finset (Fin 200)) _ => 0)
        hS W (τ := 0) (fun _ _ => le_rfl)
      exact ⟨T, b, fun _ => ⟨hT, hb⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hS⟩
  choose Tf bf hTf using hex
  refine ⟨Tf, bf, fun S hS W => (hTf S W hS).1, ?_, ?_⟩
  · simp [lw]
  · have hq : 96 * √((Fintype.card (Fin 200) : ℝ) * (1 / 10 ^ 7) / ((1 : ℕ) : ℝ)) ≤ 1 := by
      have e : (Fintype.card (Fin 200) : ℝ) * (1 / 10 ^ 7) / ((1 : ℕ) : ℝ) = 1 / 50000 := by
        simp only [Fintype.card_fin, Nat.cast_one, div_one]
        norm_num
      have hs : √(1 / 50000 : ℝ) ≤ 1 / 96 := by
        rw [show (1 / 96 : ℝ) = √((1 / 96) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
        exact Real.sqrt_le_sqrt (by norm_num)
      rw [e]
      linarith
    have h := sum_bad_isMinFragmentCover_le (θ := 2) (τ := 0) (p := 1 / 10 ^ 7) (w := 1)
      (lev := fun _ _ => 0) (F := {univ}) (fun S hS => by
        rw [mem_singleton.1 hS]
        simp [lw]
        norm_num)
      (fun S _ j => by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact Or.inr (Nat.zero_le _)
        · left
          simp [eq_comm, hj.ne'])
      (by norm_num) one_pos hq Tf bf (fun S hS W => (hTf S W hS).1)
      (fun S hS W => (hTf S W hS).2)
    convert h using 3

/-- The singletons of `X` are not `p`-small when `|X| p > 1/2`: a cover contains `∅` (cost `1`)
or every singleton (cost `|X| p`). -/
theorem not_isPSmall_image_singleton {X : Type*} [Fintype X] [DecidableEq X] {p : ℝ}
    (hp : 0 ≤ p) (h : 1 / 2 < (Fintype.card X : ℝ) * p) :
    ¬ IsPSmall p (univ.image fun x : X => ({x} : Finset X)) := by
  rintro ⟨G, hG, hc⟩
  have hnn : ∀ S ∈ G, (0 : ℝ) ≤ p ^ S.card := fun _ _ => pow_nonneg hp _
  by_cases h0 : (∅ : Finset X) ∈ G
  · have := single_le_sum (f := fun S : Finset X => p ^ S.card) hnn h0
    simp only [card_empty, pow_zero] at this
    unfold coverCost at hc
    linarith
  · have hsub : (univ.image fun x : X => ({x} : Finset X)) ⊆ G := by
      intro T hT
      obtain ⟨x, -, rfl⟩ := mem_image.1 hT
      obtain ⟨S, hS, hSx⟩ := hG {x} hT
      rcases subset_singleton_iff.1 hSx with rfl | rfl
      · exact absurd hS h0
      · exact hS
    have := sum_le_sum_of_subset_of_nonneg hsub fun S hS _ => hnn S hS
    rw [sum_image fun x _ y _ h => singleton_injective h] at this
    simp only [card_singleton, pow_one, sum_const, card_univ, nsmul_eq_mul] at this
    unfold coverCost at hc
    linarith

lemma one_le_sum_indicator_image_singleton (X : Type*) [Fintype X] [DecidableEq X] :
    ∀ S ∈ (univ.image fun x : X => ({x} : Finset X)),
      1 ≤ ∑ i ∈ S, (fun S i => if i ∈ S then (1 : ℝ≥0) else 0) S i := by
  intro S hS
  obtain ⟨x, -, rfl⟩ := mem_image.1 hS
  simp

/-- Non-vacuity of Theorem 1.5 by the paper's route (`selectorRandomSubsetAvg_ge_of_minFragments`)
outside the capped case: `X = Fin 10^7`, `F` the singletons, `λ_S = 1_S`, `p = 10^{-7}`
(`|X| p = 1`, so `F` is not `p`-small) and `K = 10^6 + 2`, so that `|W| = 10^6 + 2 < |X|` and the
proof goes through Lemma 2.9. -/
theorem selectorRandomSubsetAvg_ge_of_minFragments_example :
    capSize (10 ^ 6 + 2) (1 / 10 ^ 7) (Fintype.card (Fin (10 ^ 7))) = 10 ^ 6 + 2 ∧
    (1 / 40000 : ℝ) ≤
      (∑ W ∈ powersetCard (capSize (10 ^ 6 + 2) (1 / 10 ^ 7) (Fintype.card (Fin (10 ^ 7))))
          (univ : Finset (Fin (10 ^ 7))),
          (((univ.image fun x : Fin (10 ^ 7) => ({x} : Finset (Fin (10 ^ 7)))).sup fun S =>
            ∑ i ∈ S ∩ W, (fun S i => if i ∈ S then (1 : ℝ≥0) else 0) S i : ℝ≥0) : ℝ)) /
        (Fintype.card (Fin (10 ^ 7))).choose
          (capSize (10 ^ 6 + 2) (1 / 10 ^ 7) (Fintype.card (Fin (10 ^ 7)))) := by
  refine ⟨?_, selectorRandomSubsetAvg_ge_of_minFragments le_rfl (by norm_num)
    (one_le_sum_indicator_image_singleton _) (not_isPSmall_image_singleton (by norm_num) ?_)⟩
  · unfold capSize
    rw [Fintype.card_fin]
    norm_num
  · rw [Fintype.card_fin]
    norm_num

/-- Non-vacuity of Theorem 1.4 by the paper's route (`selectorMeanBound_of_minFragments`):
`X = Fin 100`, `F` the singletons, `λ_S = 1_S`, `p = 1/150` (`|X| p = 2/3`). -/
theorem selectorMeanBound_of_minFragments_example :
    (1 : ℝ) / (80000 * (10 ^ 6 + 2)) ≤ ∑ A : Finset (Fin 100), muP (1 / 150) A *
      (famSup (univ.image fun x : Fin 100 => ({x} : Finset (Fin 100)))
        (fun S i => if i ∈ S then (1 : ℝ≥0) else 0) A : ℝ) :=
  selectorMeanBound_of_minFragments (Fin 100) (1 / 150) (by norm_num) (by norm_num) _ _
    (one_le_sum_indicator_image_singleton _) (not_isPSmall_image_singleton (by norm_num)
      (by rw [Fintype.card_fin]; norm_num))

end Examples

end EmpiricalProcess.SelectorProcess
