/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Polish

/-!
# Park and Pham (2024): Talagrand's selector-process conjecture

J. Park and H. T. Pham, *On a conjecture of Talagrand on selector processes and a consequence on
positive empirical processes*, Ann. of Math. (2) 199 (2024), 1293–1321.

## Setting (p. 1294)

`X` is a finite set, `μ_p(A) = p^{|A|} (1 - p)^{|X \ A|}` is the product Bernoulli(`p`) measure on
`2^X` (`muP`), and `X_p` is a random subset with law `μ_p`. A family `F ⊆ 2^X` is *`p`-small* if
there is `G ⊆ 2^X` with `F ⊆ ⟨G⟩ = ⋃_{S ∈ G} {T : T ⊇ S}` (display (1), `G` is a *cover*) and
`∑_{S ∈ G} p^{|S|} ≤ 1/2` (display (2)) (`IsPSmall`). Expectations over `X_p` are the explicit
finite sums `∑_A μ_p(A) · (⋯)` (the library's encoding; no measure space is used).

## Main statements

* Theorem 1.2 (p. 1294): there is `L > 0` such that for `0 < p < 1`, finite `X` and a
  collection `Λ` of nonnegative sequences,
  `{S ⊆ X : sup_{λ ∈ Λ} ∑_{i ∈ S} λ_i ≥ L E sup_{λ ∈ Λ} ∑_{i ∈ X_p} λ_i}` is `p`-small.
  Recorded as the predicate `SelectorConjectureBound L`.
* Theorem 1.3 (p. 1295): the positive empirical process analogue, recorded as the predicate
  `PositiveEmpiricalCoverBound L`.
* Theorems 1.4 and 1.5 (pp. 1297–1298), the reformulations through which the paper proves
  Theorem 1.2, recorded as `SelectorMeanBound L'` and `SelectorRandomSubsetBound K`.

None of these predicates is asserted in this file; see "What is proved" below. The companion
files prove all four: Theorems 1.2, 1.4 and 1.5 (`selectorConjectureBound_2048`,
`selectorMeanBound_1024`, `selectorRandomSubsetBound_64`) by the route of Bednorz, Martynek and
Meller rather than the paper's Section 2.2; Theorem 1.3 (`positiveEmpiricalCoverBound_2049`) by
the paper's Section 3.2 reduction, with Theorem 3.1 proved by Bednorz, Martynek and Meller's
Section 5 route rather than the paper's Section 3.3. The paper's own routes are also formalized,
with larger constants: Section 2.2 (Theorems 1.5, 1.4 and 1.2) in the companion module
`EmpiricalProcess.Literature.ParkPhamSetFragments`, Section 3.3 in
`EmpiricalProcess.Literature.ParkPhamFragments`.

## What is proved

* `sum_muP`, `sum_muP_superset`: `μ_p` is a probability on `2^X` and `μ_p(⟨S⟩) = p^{|S|}`
  (p. 1294, used implicitly in display (2)).
* The easy direction, implicit in the definition (pp. 1294, 1297):
  `muP_family_le_of_isPSmall` — a `p`-small family has `μ_p`-mass at most `1/2` (union bound
  over the cover); and `muP_largeSup_le` — Markov's inequality, the `μ_p`-mass of the family in
  Theorem 1.2 is at most `1/L` (the analogue for Theorem 1.2 of the Markov remark on p. 1297,
  which is made about Theorem 1.1).
* `selectorConjectureBound_of_selectorMeanBound`: Theorem 1.4 implies Theorem 1.2, with `L = 2L'`
  (Section 2.1, proof of Theorem 1.2 from Theorem 1.4, pp. 1299–1300). The paper only asks
  `L > L'`; `2L'` is the library's choice here, and the companion module
  `EmpiricalProcess.Literature.ParkPhamInfinite` gives every `L > L'`
  (`selectorConjectureBound_of_selectorMeanBound_of_lt`).
* `not_isPSmall_of_empty_mem`, `selector_bound_fails_of_expSup_zero`: Theorem 1.2 as literally
  stated fails when `E sup_λ ∑_{i ∈ X_p} λ_i = 0` (e.g. `Λ = {0}`: the family is all of `2^X`,
  which contains `∅` and is not `p`-small). As literally stated, Theorem 1.2 fails in the
  degenerate case `E sup = 0`, which occurs only when every `λ ∈ Λ` vanishes. The proof on
  pp. 1299–1300 tacitly uses `E > 0`: (9) yields (5) only after dividing by `L·E`, and the
  closing contradiction needs `E > 0`. `SelectorConjectureBound` therefore carries the
  hypothesis `0 < E sup …` (a deviation, forced by this counterexample). Theorem 1.3 states
  the analogous hypothesis `0 < E[sup_f Z_f]` explicitly.
* `isPSmall_singletons`: if `∅ ∉ F` and `F` is not `p`-small then `|X| p > 1/2` (strict form
  of the observation `|X| p ≥ 1/2` in the proof of Theorem 1.4 from Theorem 1.5, p. 1300).
  `∅ ∉ F` follows from (7), so the paper's claim holds under its hypotheses.
* `selectorRandomSubsetBound_of_card_le_floor`: in `SelectorRandomSubsetBound` (Theorem 1.5)
  the size of `W` is capped at `|X|`; in the capped case `W = X` and (8) is immediate from (7).
* `choose_add_mul_pow_le`: the bound `C(n, w + t) ≤ C(n, w) (n / w)^t` of Step 1 in the proof of
  Lemma 2.9 (p. 1306), in the form `C(n, w + t) w^t ≤ C(n, w) n^t`.

## Conventions and deviations (the library's own)

* The index collection `Λ` is a `Finset` of weight functions `X → ℝ≥0` (the paper allows any
  collection). Finiteness loses nothing when `0 < E sup < ∞`: the closure of `Λ` is compact,
  each of the at most `2^{|X|}` sets `S` attains its supremum on it, and the finite collection
  of these maximizers has the same suprema, so the general case holds with the same `L`
  (`isPSmall_largeSupFamilySet_of_selectorConjectureBound` and `selectorConjectureBound_iff_set`
  in the companion module `EmpiricalProcess.Literature.ParkPhamInfiniteClasses`; the module
  `EmpiricalProcess.Literature.ParkPhamInfinite` gives every `L > 1024` by near-maximizers). The
  paper's `τ^S` in (9) itself assumes the supremum is attained, which is automatic for finite
  `Λ`. The empty supremum is `0`.
* In Theorem 1.5 the size `⌊K |X| p⌋` of `W` is capped at `|X|` (`capSize`). The paper tacitly
  takes `⌊K|X|p⌋ ≤ |X|` (also in the reduction on p. 1300); without the cap, `binom(X, w)` is
  empty for `w > |X|`, the average is `0/0 = 0`, and the predicate would be false for every
  `K ≥ 4` (`|X| = 1`, `F = {X}`, `p ∈ (1/2, 1)`).
* The ground set lives in `Type` (universe `0`).
* In Theorem 1.3 the cover `C` is indexed by a countable type `κ` (the paper leaves this
  implicit; its construction is countable; uncountable `C` would make the statement trivial on
  atomless spaces with measurable singletons, a reading issue, not an error), the functions `g`
  are required to be measurable (a stronger conclusion; the paper's construction produces
  measurable `g`), and the probabilities are summed with `tsum` in `ℝ≥0∞`. `F` is a `Finset` of
  measurable functions `T → ℝ≥0`; "`F ⊆ L^∞(T)`" is read as everywhere bounded (a weaker theorem
  than `ν`-essentially bounded, consistent with `U = max_i sup f_i` on p. 1309). Finiteness of
  `E sup_f Z_f` is then automatic.

* `avg_ge_of_bad_cover_cost`: the top-level logic of the proof of Theorem 1.5 (pp. 1301 and
  1306): covers `U(W)` of `F` for the bad `W ∈ binom(X, w)` with total cost at most
  `(9/20) binom(n, w)` (what Lemma 2.9 supplies, as `J^{-c} binom(n, w)`) and `F` not `p`-small
  give display (8). Helpers: `isPSmall_of_sum_coverCost_le`, `mul_mul_card_le_sum_of_frac`.
* Definitions 2.3 and 2.5 (`IsFragment`, `IsFeasible`, `IsMinFragment`) in the level encoding
  of Observation 2.1; Proposition 2.6 (`minFragment_eq`, display (26)); Proposition 2.8
  (`not_isFragment_neg_one`); the Abel-summation step (29) of Proposition 2.7
  (`exists_tail_neg_of_sum_neg`, via `mul_sum_Icc_le_sum_mul`).

## Not in this file

The paper's own proof of Theorem 1.5 is not in this file: Observations 2.1–2.2, the remainder
of Proposition 2.7 (displays (30)–(31)), Lemma 2.9, the construction of
`U(W) = {T(S, W) : S ∈ F}` with a chosen minimum fragment, Theorem 1.5 itself and the reduction
of Theorem 1.4 to Theorem 1.5 (p. 1300; there the cited median bound
`P(|X_p| ≥ ⌊|X| p⌋) ≥ 1/2` of Lord (2010) is replaced by a second-moment bound) are in the
companion module `EmpiricalProcess.Literature.ParkPhamSetFragments`. In
Section 3, Propositions 3.6–3.9 and Lemma 3.10 (pp. 1313–1319) are not in this file: their
multiset versions, with the paper's proof of Theorem 3.3, are in the companion module
`EmpiricalProcess.Literature.ParkPhamFragments`, and Remark 3.2 for totally bounded classes is
in `EmpiricalProcess.Literature.ParkPhamSubsampleNets`. Theorem 3.1 and the
derivation of Theorem 1.3 (Section 3.2) are proved in a companion file by another route;
Theorem 3.3 and the paper's derivation of Theorem 3.1 from it are in the companion module
`EmpiricalProcess.Literature.ParkPhamInfinite` (Theorem 3.3 by another route).

A remark on the source (Lemma 2.9, p. 1307): the final estimate requires restricting to
partial profiles with `s_b ≠ 0` (otherwise each pattern of nonzero levels is counted once per
`b` above its top level, and the sum is not bounded uniformly in `n`). The restriction is
justified: if `s_b = 0`, the minimum fragment is also a fragment of index `b - 1` via the same
`S'`, by (26), contradicting minimality. It also uses that the `t`-range has at most
`.1 n_b + 1` points. The paper leaves both implicit.
-/

open Finset

namespace EmpiricalProcess.ParkPham

open scoped NNReal ENNReal

section Defs

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The product Bernoulli(`p`) weight `μ_p(A) = p^{|A|} (1 - p)^{|X \ A|}` of a subset `A` of
the finite set `X` (Park–Pham 2024, p. 1294). -/
noncomputable def muP (p : ℝ) (A : Finset X) : ℝ := p ^ A.card * (1 - p) ^ Aᶜ.card

/-- `G` is a cover of `F`: every member of `F` contains a member of `G`, i.e. `F ⊆ ⟨G⟩`
(Park–Pham 2024, display (1), p. 1294). -/
def IsCover (G F : Finset (Finset X)) : Prop := ∀ T ∈ F, ∃ S ∈ G, S ⊆ T

/-- The cost `∑_{S ∈ G} p^{|S|}` of a cover (Park–Pham 2024, display (2), p. 1294). -/
noncomputable def coverCost (p : ℝ) (G : Finset (Finset X)) : ℝ := ∑ S ∈ G, p ^ S.card

/-- `F` is `p`-small: it has a cover `G` with `∑_{S ∈ G} p^{|S|} ≤ 1/2`
(Park–Pham 2024, p. 1294, following Talagrand 2010). -/
def IsPSmall (p : ℝ) (F : Finset (Finset X)) : Prop :=
  ∃ G : Finset (Finset X), IsCover G F ∧ coverCost p G ≤ 1 / 2

/-- `sup_{λ ∈ Λ} ∑_{i ∈ A} λ_i`, the selector process evaluated at the selected set `A`
(Park–Pham 2024, display (3), p. 1296). The supremum over an empty `Λ` is `0`. -/
noncomputable def supSum (Λ : Finset (X → ℝ≥0)) (A : Finset X) : ℝ≥0 :=
  Λ.sup fun l => ∑ i ∈ A, l i

/-- `E sup_{λ ∈ Λ} ∑_{i ∈ X_p} λ_i`, as the finite sum `∑_A μ_p(A) supSum Λ A`. -/
noncomputable def expSup (p : ℝ) (Λ : Finset (X → ℝ≥0)) : ℝ :=
  ∑ A : Finset X, muP p A * (supSum Λ A : ℝ)

/-- The family `{S ⊆ X : sup_{λ ∈ Λ} ∑_{i ∈ S} λ_i ≥ L E sup_{λ ∈ Λ} ∑_{i ∈ X_p} λ_i}` of
Theorem 1.2 (Park–Pham 2024, p. 1294). -/
noncomputable def largeSupFamily (p L : ℝ) (Λ : Finset (X → ℝ≥0)) : Finset (Finset X) :=
  univ.filter fun S => L * expSup p Λ ≤ (supSum Λ S : ℝ)

/-- `sup_{S ∈ F} ∑_{i ∈ A} λ_S(i)` for a family `F` with weights `λ_S` attached to its members
(Park–Pham 2024, displays (6) and (8), p. 1298). -/
noncomputable def famSup (F : Finset (Finset X)) (lam : Finset X → X → ℝ≥0) (A : Finset X) :
    ℝ≥0 :=
  F.sup fun S => ∑ i ∈ A, lam S i

/-- The size `min ⌊K n p⌋ n` of the uniform random set `W` in Theorem 1.5 (`n = |X|`). The
paper tacitly takes `⌊K|X|p⌋ ≤ |X|`; the size is capped at `|X|` here, where (8) is immediate
from (7) (`selectorRandomSubsetBound_of_card_le_floor`). -/
noncomputable def capSize (K p : ℝ) (n : ℕ) : ℕ := min ⌊K * n * p⌋₊ n

end Defs

/-- **Theorem 1.2** of Park–Pham (2024, p. 1294), with constant `L`, as a predicate (not
asserted). For `0 < p < 1`, every finite `X` and every finite collection `Λ` of nonnegative
weight sequences with `E sup_{λ ∈ Λ} ∑_{i ∈ X_p} λ_i > 0`, the family
`{S : sup_λ ∑_{i ∈ S} λ_i ≥ L E sup_λ ∑_{i ∈ X_p} λ_i}` is `p`-small.

Deviations (the library's own): `Λ` is finite (when `E sup < ∞` this loses nothing, with the
same `L`: each `S` attains its supremum on the compact closure of `Λ`, see
`isPSmall_largeSupFamilySet_of_selectorConjectureBound` in the companion module
`EmpiricalProcess.Literature.ParkPhamInfiniteClasses`; the paper's `τ^S` in (9) assumes the
supremum is attained in `Λ`), and the positivity
hypothesis is added; without it the statement is false
(`selector_bound_fails_of_expSup_zero`). -/
def SelectorConjectureBound (L : ℝ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (p : ℝ), 0 < p → p < 1 →
    ∀ Λ : Finset (X → ℝ≥0), 0 < expSup p Λ → IsPSmall p (largeSupFamily p L Λ)

/-- **Theorem 1.4** of Park–Pham (2024, pp. 1297–1298), with constant `L'`, as a predicate (not
asserted): if `F ⊆ 2^X` is not `p`-small and each `S ∈ F` carries nonnegative weights `λ_S`
with `∑_{i ∈ S} λ_S(i) ≥ 1` (display (5)), then `E sup_{S ∈ F} ∑_{i ∈ X_p} λ_S(i) ≥ 1/L'`
(display (6)). -/
def SelectorMeanBound (L' : ℝ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (p : ℝ), 0 < p → p < 1 →
    ∀ (F : Finset (Finset X)) (lam : Finset X → X → ℝ≥0),
      (∀ S ∈ F, 1 ≤ ∑ i ∈ S, lam S i) → ¬ IsPSmall p F →
        1 / L' ≤ ∑ A : Finset X, muP p A * (famSup F lam A : ℝ)

/-- **Theorem 1.5** of Park–Pham (2024, p. 1298), with constant `K`, as a predicate (not
asserted): under the hypotheses of Theorem 1.4 (weights `λ_S` on `S`, display (7)), for `W`
uniform among subsets of `X` of size `⌊K |X| p⌋`,
`E sup_{S ∈ F} ∑_{i ∈ S ∩ W} λ_S(i) ≥ 10^{-11}` (display (8)). The expectation is the average
over `powersetCard (capSize K p |X|) univ`.

The paper tacitly takes `⌊K|X|p⌋ ≤ |X|`; the size is capped at `|X|` here, where (8) is
immediate from (7) (`selectorRandomSubsetBound_of_card_le_floor`). Without the cap the
predicate would be false for every `K ≥ 4`. -/
def SelectorRandomSubsetBound (K : ℝ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (p : ℝ), 0 < p → p < 1 →
    ∀ (F : Finset (Finset X)) (lam : Finset X → X → ℝ≥0),
      (∀ S ∈ F, 1 ≤ ∑ i ∈ S, lam S i) → ¬ IsPSmall p F →
        (10 : ℝ) ^ (-11 : ℤ) ≤
          (∑ W ∈ powersetCard (capSize K p (Fintype.card X)) (univ : Finset X),
              ((F.sup fun S => ∑ i ∈ S ∩ W, lam S i : ℝ≥0) : ℝ)) /
            (Fintype.card X).choose (capSize K p (Fintype.card X))

section Basic

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma muP_eq_prod (p : ℝ) (A : Finset X) :
    muP p A = (∏ _i ∈ A, p) * ∏ _i ∈ univ \ A, (1 - p) := by
  rw [muP, prod_const, prod_const, compl_eq_univ_sdiff]

lemma muP_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (A : Finset X) : 0 ≤ muP p A := by
  have : 0 ≤ 1 - p := by linarith
  unfold muP; positivity

lemma muP_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (A : Finset X) : 0 < muP p A := by
  have : 0 < 1 - p := by linarith
  unfold muP; positivity

/-- `μ_p` is a probability on `2^X` (Park–Pham 2024, p. 1294). -/
theorem sum_muP (p : ℝ) : ∑ A : Finset X, muP p A = 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow p (1 - p) (univ : Finset X)
  rw [powerset_univ, card_univ, show p + (1 - p) = 1 by ring, one_pow] at h
  simpa only [muP, card_compl] using h

/-- `μ_p(⟨S⟩) = P(X_p ⊇ S) = p^{|S|}` (Park–Pham 2024, p. 1294). -/
theorem sum_muP_superset (p : ℝ) (S : Finset X) :
    ∑ A ∈ univ.filter (fun A => S ⊆ A), muP p A = p ^ S.card := by
  set g : X → ℝ := fun i => if i ∈ S then 0 else 1 - p with hg
  have key := Finset.prod_add (fun _ => p) g (univ : Finset X)
  rw [powerset_univ] at key
  have hl : ∏ i, (p + g i) = p ^ S.card := by
    have : ∀ i, p + g i = if i ∈ S then p else 1 := by
      intro i; simp only [hg]; split_ifs <;> ring
    simp_rw [this]
    rw [prod_ite_mem univ S, univ_inter, prod_const]
  rw [hl] at key
  rw [key, sum_filter]
  refine sum_congr rfl fun A _ => ?_
  split_ifs with hSA
  · rw [muP_eq_prod]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have : i ∉ S := fun h => (mem_sdiff.1 hi).2 (hSA h)
    simp [hg, this]
  · obtain ⟨i, hiS, hiA⟩ := not_subset.1 hSA
    have : ∏ i ∈ univ \ A, g i = 0 :=
      prod_eq_zero (i := i) (by simp [hiA]) (by simp [hg, hiS])
    rw [this, mul_zero]

/-- Union bound: the `μ_p`-mass of a family is at most the cost of any cover of it. -/
theorem sum_muP_le_coverCost {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {G F : Finset (Finset X)}
    (hG : IsCover G F) : ∑ A ∈ F, muP p A ≤ coverCost p G := by
  have hnn : ∀ A S : Finset X, 0 ≤ (if S ⊆ A then muP p A else 0) := by
    intro A S; split_ifs
    · exact muP_nonneg h0 h1 A
    · exact le_rfl
  calc ∑ A ∈ F, muP p A ≤ ∑ A ∈ F, ∑ S ∈ G, (if S ⊆ A then muP p A else 0) := by
        refine sum_le_sum fun A hA => ?_
        obtain ⟨S, hS, hSA⟩ := hG A hA
        calc muP p A = (if S ⊆ A then muP p A else 0) := by simp [hSA]
          _ ≤ _ := single_le_sum (f := fun S => if S ⊆ A then muP p A else 0)
                (fun S _ => hnn A S) hS
    _ ≤ ∑ A : Finset X, ∑ S ∈ G, (if S ⊆ A then muP p A else 0) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ F)
          (fun A _ _ => sum_nonneg fun S _ => hnn A S)
    _ = ∑ S ∈ G, ∑ A : Finset X, (if S ⊆ A then muP p A else 0) := sum_comm
    _ = coverCost p G := by
        unfold coverCost
        refine sum_congr rfl fun S _ => ?_
        rw [← sum_muP_superset p S, sum_filter]

/-- The easy direction, implicit in the definition (Park–Pham 2024, pp. 1294, 1297):
a `p`-small family has `μ_p`-mass at most `1/2`. -/
theorem muP_family_le_of_isPSmall {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {F : Finset (Finset X)}
    (hF : IsPSmall p F) : ∑ A ∈ F, muP p A ≤ 1 / 2 := by
  obtain ⟨G, hG, hc⟩ := hF
  exact (sum_muP_le_coverCost h0 h1 hG).trans hc

/-- Markov's inequality for the family of Theorem 1.2: its `μ_p`-mass is at most `1/L` (the
analogue for Theorem 1.2 of the Markov remark on p. 1297 of Park–Pham 2024, which is made about
Theorem 1.1). -/
theorem muP_largeSup_le {p L : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hL : 0 < L)
    (Λ : Finset (X → ℝ≥0)) (hE : 0 < expSup p Λ) :
    ∑ A ∈ largeSupFamily p L Λ, muP p A ≤ 1 / L := by
  have hLE : 0 < L * expSup p Λ := mul_pos hL hE
  calc ∑ A ∈ largeSupFamily p L Λ, muP p A
      ≤ ∑ A ∈ largeSupFamily p L Λ, muP p A * (supSum Λ A : ℝ) / (L * expSup p Λ) := by
        refine sum_le_sum fun A hA => ?_
        have hA' : L * expSup p Λ ≤ (supSum Λ A : ℝ) := (mem_filter.1 hA).2
        rw [le_div_iff₀ hLE]
        exact mul_le_mul_of_nonneg_left hA' (muP_nonneg h0 h1 A)
    _ ≤ ∑ A : Finset X, muP p A * (supSum Λ A : ℝ) / (L * expSup p Λ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun A _ _ =>
          div_nonneg (mul_nonneg (muP_nonneg h0 h1 A) (supSum Λ A).2) hLE.le
    _ = expSup p Λ / (L * expSup p Λ) := by rw [← sum_div]; rfl
    _ = 1 / L := by field_simp

omit [Fintype X] [DecidableEq X] in
/-- A family containing `∅` is not `p`-small: any cover must contain `∅`, of cost `p^0 = 1`. -/
theorem not_isPSmall_of_empty_mem {p : ℝ} (hp : 0 ≤ p) {F : Finset (Finset X)} (hF : ∅ ∈ F) :
    ¬ IsPSmall p F := by
  rintro ⟨G, hG, hc⟩
  obtain ⟨S, hS, hSe⟩ := hG ∅ hF
  rw [subset_empty] at hSe
  subst hSe
  have : (1 : ℝ) ≤ coverCost p G := by
    unfold coverCost
    calc (1 : ℝ) = p ^ (∅ : Finset X).card := by simp
      _ ≤ ∑ S ∈ G, p ^ S.card := single_le_sum (f := fun S : Finset X => p ^ S.card)
            (fun S _ => pow_nonneg hp _) hS
  linarith

/-- Theorem 1.2 needs `E sup_λ ∑_{i ∈ X_p} λ_i > 0`: if the expectation vanishes, the family of
Theorem 1.2 contains `∅` and is not `p`-small, for every `L`. -/
theorem not_isPSmall_largeSupFamily_of_expSup_eq_zero {p : ℝ} (hp : 0 ≤ p) (L : ℝ)
    (Λ : Finset (X → ℝ≥0)) (hE : expSup p Λ = 0) : ¬ IsPSmall p (largeSupFamily p L Λ) := by
  refine not_isPSmall_of_empty_mem hp ?_
  simp [largeSupFamily, hE, supSum]

/-- The hypothesis `0 < expSup p Λ` in `SelectorConjectureBound` cannot be dropped: for
`Λ = {0}` the expectation is `0` and the family of Theorem 1.2 is not `p`-small, whatever `L`,
`X` and `p ∈ [0, 1]`. -/
theorem selector_bound_fails_of_expSup_zero (p L : ℝ) (hp : 0 ≤ p) :
    expSup p ({0} : Finset (X → ℝ≥0)) = 0 ∧
      ¬ IsPSmall p (largeSupFamily p L ({0} : Finset (X → ℝ≥0))) := by
  have hE : expSup p ({0} : Finset (X → ℝ≥0)) = 0 := by simp [expSup, supSum]
  exact ⟨hE, not_isPSmall_largeSupFamily_of_expSup_eq_zero hp L _ hE⟩

/-- If `∅ ∉ F` and `|X| p ≤ 1/2`, the singletons cover `F` cheaply, so `F` is `p`-small. Hence a
family of nonempty sets that is not `p`-small has `|X| p > 1/2` (Park–Pham 2024, p. 1300).
`∅ ∉ F` follows from (7), so the paper's claim holds under its hypotheses. -/
theorem isPSmall_singletons {p : ℝ} {F : Finset (Finset X)} (hF : ∅ ∉ F)
    (h : (Fintype.card X : ℝ) * p ≤ 1 / 2) : IsPSmall p F := by
  refine ⟨univ.image fun x => ({x} : Finset X), ?_, ?_⟩
  · intro T hT
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.1 fun h => hF (h ▸ hT)
    exact ⟨{x}, mem_image_of_mem _ (mem_univ x), singleton_subset_iff.2 hx⟩
  · unfold coverCost
    rw [sum_image fun x _ y _ hxy => singleton_injective hxy]
    simpa [card_univ, nsmul_eq_mul] using h

/-- Step 1 of the proof of Lemma 2.9 (Park–Pham 2024, p. 1306): `C(n, w + t) ≤ C(n, w) (n/w)^t`,
in the division-free form `C(n, w + t) w^t ≤ C(n, w) n^t`. -/
theorem choose_add_mul_pow_le (n w t : ℕ) :
    ((n.choose (w + t) : ℕ) : ℝ) * (w : ℝ) ^ t ≤ ((n.choose w : ℕ) : ℝ) * (n : ℝ) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hk : ((n.choose (w + t + 1) : ℕ) : ℝ) * ((w + t + 1 : ℕ) : ℝ) =
        ((n.choose (w + t) : ℕ) : ℝ) * ((n - (w + t) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n (w + t)
    have hsub : ((n - (w + t) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (w + t)
    have hw : (w : ℝ) ≤ ((w + t + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : w ≤ w + t + 1)
    have h1 : ((n.choose (w + t + 1) : ℕ) : ℝ) * w ≤ ((n.choose (w + t) : ℕ) : ℝ) * n := by
      calc ((n.choose (w + t + 1) : ℕ) : ℝ) * w
          ≤ ((n.choose (w + t + 1) : ℕ) : ℝ) * ((w + t + 1 : ℕ) : ℝ) := by gcongr
        _ = _ := hk
        _ ≤ _ := by gcongr
    rw [← add_assoc, pow_succ, pow_succ]
    calc ((n.choose (w + t + 1) : ℕ) : ℝ) * ((w : ℝ) ^ t * w)
        = (((n.choose (w + t + 1) : ℕ) : ℝ) * w) * (w : ℝ) ^ t := by ring
      _ ≤ (((n.choose (w + t) : ℕ) : ℝ) * n) * (w : ℝ) ^ t := by gcongr
      _ = (((n.choose (w + t) : ℕ) : ℝ) * (w : ℝ) ^ t) * n := by ring
      _ ≤ (((n.choose w : ℕ) : ℝ) * (n : ℝ) ^ t) * n := by gcongr
      _ = _ := by ring

/-- The capped case of `SelectorRandomSubsetBound` (Theorem 1.5) is harmless: if
`|X| ≤ ⌊K |X| p⌋`, then `W = X` and display (8) follows from (7) for any `F` that is not
`p`-small (such `F` is nonempty, since the empty family is covered by the empty cover). In
particular the counterexample to the uncapped reading (`|X| = 1`, `F = {X}`, `p ∈ (1/2, 1)`,
`K ≥ 4`) does not refute `SelectorRandomSubsetBound K`. -/
theorem selectorRandomSubsetBound_of_card_le_floor {K p : ℝ} {F : Finset (Finset X)}
    {lam : Finset X → X → ℝ≥0} (hlam : ∀ S ∈ F, 1 ≤ ∑ i ∈ S, lam S i)
    (hF : ¬ IsPSmall p F) (hcap : Fintype.card X ≤ ⌊K * Fintype.card X * p⌋₊) :
    (10 : ℝ) ^ (-11 : ℤ) ≤
      (∑ W ∈ powersetCard (capSize K p (Fintype.card X)) (univ : Finset X),
          ((F.sup fun S => ∑ i ∈ S ∩ W, lam S i : ℝ≥0) : ℝ)) /
        (Fintype.card X).choose (capSize K p (Fintype.card X)) := by
  have hw : capSize K p (Fintype.card X) = Fintype.card X := min_eq_right hcap
  rw [hw, Nat.choose_self, Nat.cast_one, div_one, ← card_univ, powersetCard_self,
    sum_singleton]
  obtain ⟨S, hS⟩ : F.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    exact hF ⟨∅, fun T hT => absurd hT (notMem_empty T), by simp [coverCost]⟩
  have h1 : (1 : ℝ≥0) ≤ F.sup fun S => ∑ i ∈ S ∩ univ, lam S i := by
    refine (hlam S hS).trans ?_
    have := Finset.le_sup (f := fun S => ∑ i ∈ S ∩ univ, lam S i) hS
    simpa only [inter_univ] using this
  have h1' : (1 : ℝ) ≤ ((F.sup fun S => ∑ i ∈ S ∩ univ, lam S i : ℝ≥0) : ℝ) := by
    exact_mod_cast h1
  have h10 : (10 : ℝ) ^ (-11 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  linarith

end Basic

/-- **Theorem 1.4 implies Theorem 1.2** (Park–Pham 2024, Section 2.1, pp. 1299–1300), with
`L = 2 L'` (the paper takes any `L > L'`; the factor `2` is the library's choice). -/
theorem selectorConjectureBound_of_selectorMeanBound {L' : ℝ} (hL' : 0 < L')
    (h : SelectorMeanBound L') : SelectorConjectureBound (2 * L') := by
  intro X _ _ p hp0 hp1 Λ hE
  by_contra hns
  have hΛ : Λ.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    simp [expSup, supSum] at hE
  have hτ : ∀ S : Finset X, ∃ l ∈ Λ, supSum Λ S = ∑ i ∈ S, l i :=
    fun S => exists_mem_eq_sup Λ hΛ _
  choose τ hτmem hτeq using hτ
  have hcpos : 0 < 2 * L' * expSup p Λ := by positivity
  set c : ℝ≥0 := ⟨2 * L' * expSup p Λ, hcpos.le⟩ with hc
  have hc' : (c : ℝ) = 2 * L' * expSup p Λ := rfl
  have hcne : c ≠ 0 := by
    intro h0
    have : (c : ℝ) = 0 := by rw [h0]; rfl
    linarith
  set lam : Finset X → X → ℝ≥0 := fun S i => if i ∈ S then τ S i * c⁻¹ else 0 with hlam
  set G := largeSupFamily p (2 * L') Λ
  have hsumS : ∀ S, ∑ i ∈ S, lam S i = supSum Λ S * c⁻¹ := by
    intro S
    rw [hτeq S, sum_mul]
    exact sum_congr rfl fun i hi => by simp [hlam, hi]
  have hlamG : ∀ S ∈ G, 1 ≤ ∑ i ∈ S, lam S i := by
    intro S hS
    have hS' : 2 * L' * expSup p Λ ≤ (supSum Λ S : ℝ) := (mem_filter.1 hS).2
    rw [hsumS, ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_inv, hc', NNReal.coe_one,
      ← div_eq_mul_inv, le_div_iff₀ hcpos, one_mul]
    exact hS'
  have hpt : ∀ A : Finset X, (famSup G lam A : ℝ) ≤ (supSum Λ A : ℝ) * (c : ℝ)⁻¹ := by
    intro A
    have : famSup G lam A ≤ supSum Λ A * c⁻¹ := by
      refine Finset.sup_le fun S _ => ?_
      calc ∑ i ∈ A, lam S i ≤ ∑ i ∈ A, τ S i * c⁻¹ := by
            refine sum_le_sum fun i _ => ?_
            simp only [hlam]
            split_ifs
            · exact le_rfl
            · positivity
        _ = (∑ i ∈ A, τ S i) * c⁻¹ := (sum_mul ..).symm
        _ ≤ supSum Λ A * c⁻¹ := by
            gcongr
            exact Finset.le_sup (f := fun l : X → ℝ≥0 => ∑ i ∈ A, l i) (hτmem S)
    exact_mod_cast this
  have h14 := h X p hp0 hp1 G lam hlamG hns
  have hle : ∑ A : Finset X, muP p A * (famSup G lam A : ℝ) ≤ expSup p Λ * (c : ℝ)⁻¹ := by
    calc ∑ A : Finset X, muP p A * (famSup G lam A : ℝ)
        ≤ ∑ A : Finset X, muP p A * ((supSum Λ A : ℝ) * (c : ℝ)⁻¹) :=
          sum_le_sum fun A _ =>
            mul_le_mul_of_nonneg_left (hpt A) (muP_nonneg hp0.le hp1.le A)
      _ = expSup p Λ * (c : ℝ)⁻¹ := by
          rw [expSup, sum_mul]
          exact sum_congr rfl fun A _ => by ring
  have hfin : expSup p Λ * (c : ℝ)⁻¹ = 1 / (2 * L') := by
    rw [hc']; field_simp
  have : 1 / L' ≤ 1 / (2 * L') := (h14.trans hle).trans_eq hfin
  rw [div_le_div_iff₀ hL' (by positivity)] at this
  linarith

/-! ### The top-level logic of the proof of Theorem 1.5 (Section 2.2, pp. 1301 and 1306) -/

section Frame

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- Averaging over covers (Park–Pham 2024, p. 1306, after Lemma 2.9): if every `W` in a nonempty
finite collection `Ws` carries a cover `U W` of `F` and the average cost is at most `1/2`, then
`F` is `p`-small. -/
theorem isPSmall_of_sum_coverCost_le {ι : Type*} {p : ℝ} {F : Finset (Finset X)}
    {Ws : Finset ι} (hne : Ws.Nonempty) (U : ι → Finset (Finset X))
    (hU : ∀ W ∈ Ws, IsCover (U W) F)
    (hcost : ∑ W ∈ Ws, coverCost p (U W) ≤ 1 / 2 * Ws.card) : IsPSmall p F := by
  have hcost' : ∑ W ∈ Ws, coverCost p (U W) ≤ ∑ _W ∈ Ws, (1 / 2 : ℝ) := by
    rw [sum_const, nsmul_eq_mul]; linarith
  obtain ⟨W, hW, hWc⟩ := exists_le_of_sum_le hne hcost'
  exact ⟨U W, hU W hW, hWc⟩

/-- If at least a `θ`-fraction of a finite collection has `f ≥ a ≥ 0` and `f ≥ 0` throughout,
the average of `f` is at least `θ a` (Park–Pham 2024, p. 1301: "(8) follows if a
(1/10)-fraction of `binom(X, w)` is good"). -/
theorem mul_mul_card_le_sum_of_frac {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {θ a : ℝ} (ha : 0 ≤ a)
    (hfrac : θ * s.card ≤ (s.filter fun i => a ≤ f i).card) :
    θ * a * s.card ≤ ∑ i ∈ s, f i := by
  calc θ * a * s.card = a * (θ * s.card) := by ring
    _ ≤ a * (s.filter fun i => a ≤ f i).card := mul_le_mul_of_nonneg_left hfrac ha
    _ = ∑ _i ∈ s.filter (fun i => a ≤ f i), a := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ i ∈ s.filter (fun i => a ≤ f i), f i := sum_le_sum fun i hi => (mem_filter.1 hi).2
    _ ≤ ∑ i ∈ s, f i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun i hi _ => hf i hi

omit [Fintype X] in
/-- The skeleton of the proof of Theorem 1.5 (Park–Pham 2024, p. 1301 and p. 1306). Let
`f W = max_{S ∈ F} ∑_{i ∈ S ∩ W} λ_S(i)` on `Ws = binom(X, w)`, and call `W` bad if
`f W < 10^{-10}`. If the bad `W` carry covers `U(W)` of `F` whose total cost is at most
`(9/20) |Ws|` (Lemma 2.9 gives `J^{-c} |Ws|`, and `J^{-c} ≤ 9/20` for large `J`), and `F` is not
`p`-small, then the average of `f` over `Ws` is at least `10^{-11}`, which is display (8). -/
theorem avg_ge_of_bad_cover_cost {p : ℝ} {F : Finset (Finset X)} (Ws : Finset (Finset X))
    (hne : Ws.Nonempty) (f : Finset X → ℝ) (hf : ∀ W ∈ Ws, 0 ≤ f W)
    (U : Finset X → Finset (Finset X))
    (hU : ∀ W ∈ Ws, f W < (10 : ℝ) ^ (-10 : ℤ) → IsCover (U W) F)
    (hcost : ∑ W ∈ Ws.filter (fun W => f W < (10 : ℝ) ^ (-10 : ℤ)), coverCost p (U W) ≤
      9 / 20 * Ws.card)
    (hF : ¬ IsPSmall p F) :
    (10 : ℝ) ^ (-11 : ℤ) ≤ (∑ W ∈ Ws, f W) / Ws.card := by
  set bad := Ws.filter fun W => f W < (10 : ℝ) ^ (-10 : ℤ) with hbad
  have hcardpos : (0 : ℝ) < Ws.card := by exact_mod_cast hne.card_pos
  -- fewer than 9/10 of the `W` are bad
  have hbad_lt : (bad.card : ℝ) < 9 / 10 * Ws.card := by
    by_contra hge
    push Not at hge
    have hbne : bad.Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < bad.card := by linarith
      exact_mod_cast this
    refine hF (isPSmall_of_sum_coverCost_le hbne U (fun W hW => ?_) ?_)
    · exact hU W (mem_filter.1 hW).1 (mem_filter.1 hW).2
    · linarith
  have hgood : 1 / 10 * (Ws.card : ℝ) ≤
      (Ws.filter fun W => (10 : ℝ) ^ (-10 : ℤ) ≤ f W).card := by
    have hcov : Ws ⊆ bad ∪ Ws.filter fun W => (10 : ℝ) ^ (-10 : ℤ) ≤ f W := by
      intro W hW
      rcases lt_or_ge (f W) ((10 : ℝ) ^ (-10 : ℤ)) with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hW, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hW, h⟩)
    have h1 := (card_le_card hcov).trans (card_union_le _ _)
    have h' : (Ws.card : ℝ) ≤ (bad.card : ℝ) +
        ((Ws.filter fun W => (10 : ℝ) ^ (-10 : ℤ) ≤ f W).card : ℝ) := by
      exact_mod_cast h1
    by_contra hlt
    push Not at hlt
    have h2 := add_lt_add hbad_lt hlt
    have h3 : (9 / 10 : ℝ) * Ws.card + 1 / 10 * Ws.card = Ws.card := by ring
    exact absurd (lt_of_le_of_lt h' (h2.trans_eq h3)) (lt_irrefl _)
  have := mul_mul_card_le_sum_of_frac Ws f hf (by positivity) hgood
  rw [le_div_iff₀ hcardpos]
  have h10 : (10 : ℝ) ^ (-11 : ℤ) = 1 / 10 * (10 : ℝ) ^ (-10 : ℤ) := by
    rw [show (-11 : ℤ) = -1 + -10 by norm_num, zpow_add₀ (by norm_num), zpow_neg_one]; ring
  rw [h10]
  exact this

end Frame

/-! ### Fragments (Definitions 2.3 and 2.5, Propositions 2.6 and 2.8, pp. 1302–1305)

The setting is that of Section 2.2 after Observation 2.1 (p. 1301): every weight has the form
`λ_S(i) = 100^{-j}`. We encode this by a *level* function `lev : Finset X → X → ℕ`, with
`λ_S(i) = 100^{-lev S i}` for `i ∈ S` (`lw`), and `S_j = {i ∈ S : lev S i = j}`. Indices `b`
range over integers `≥ -1`, as in Definition 2.3. -/

section Fragments

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The level weight `100^{-j}` (Park–Pham 2024, display (13), p. 1301). -/
noncomputable def lw (j : ℕ) : ℝ := (100 : ℝ) ^ (-(j : ℤ))

lemma lw_pos (j : ℕ) : 0 < lw j := by unfold lw; positivity

lemma lw_le_one (j : ℕ) : lw j ≤ 1 := by
  unfold lw
  exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

lemma lw_le_of_lt {b : ℤ} {j : ℕ} (h : b < (j : ℤ)) : lw j ≤ (100 : ℝ) ^ (-(b + 1)) := by
  unfold lw
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- `n_b = ∑_{j ≤ b} s_j`, the number of elements of `S` at levels `≤ b` (p. 1306). -/
def lowCount (lev : Finset X → X → ℕ) (S : Finset X) (b : ℤ) : ℕ :=
  (S.filter fun i => (lev S i : ℤ) ≤ b).card

/-- `S'` has the same partial profile as `S` up to `b`: `|S'_j| = |S_j|` for `j ≤ b`, i.e.
`S' ∈ F_{s_b}` for `s = s(S)` (p. 1302). -/
def SameProfileUpTo (lev : Finset X → X → ℕ) (S S' : Finset X) (b : ℤ) : Prop :=
  ∀ j : ℕ, (j : ℤ) ≤ b →
    (S.filter fun i => lev S i = j).card = (S'.filter fun i => lev S' i = j).card

/-- `∑_{j ≥ b+1} λ_{S'}(S'_j ∩ Z)` (Park–Pham 2024, displays (23) and (25), p. 1303). -/
noncomputable def hiMass (lev : Finset X → X → ℕ) (S' Z : Finset X) (b : ℤ) : ℝ :=
  ∑ i ∈ (S' ∩ Z).filter (fun i => b < (lev S' i : ℤ)), lw (lev S' i)

/-- **Definition 2.5** (Park–Pham 2024, p. 1303): `S'` is `(Z, b, s_b, t)`-feasible, where the
partial profile `s_b` is that of the reference set `S`: `S' ∈ F_{s_b}`, `S'_j ⊆ Z` for `j ≤ b`
(display (24)), and display (25). -/
def IsFeasible (lev : Finset X → X → ℕ) (S Z : Finset X) (b : ℤ) (t : ℕ) (S' : Finset X) :
    Prop :=
  SameProfileUpTo lev S S' b ∧ (∀ i ∈ S', (lev S' i : ℤ) ≤ b → i ∈ Z) ∧
    1 / 100 * (hiMass lev S' univ b - (100 : ℝ) ^ (-b) * ((lowCount lev S b : ℝ) - t)) ≤
      hiMass lev S' Z b

/-- **Definition 2.3** (Park–Pham 2024, p. 1303): `U ⊆ S \ W` is an `(S, W)`-fragment with index
`b` if some `S' ∈ F_{s_b}` satisfies displays (22) and (23), i.e. is
`(W ∪ U, b, s_b, |U|)`-feasible. -/
def IsFragment (lev : Finset X → X → ℕ) (F : Finset (Finset X)) (S W U : Finset X) (b : ℤ) :
    Prop :=
  U ⊆ S \ W ∧ ∃ S' ∈ F, IsFeasible lev S (W ∪ U) b U.card S'

/-- `T` is a minimum `(S, W)`-fragment with index `b` (p. 1303): minimal first in the index
`b ≥ -1`, then in `|T|`. -/
def IsMinFragment (lev : Finset X → X → ℕ) (F : Finset (Finset X)) (S W T : Finset X)
    (b : ℤ) : Prop :=
  -1 ≤ b ∧ IsFragment lev F S W T b ∧
    (∀ b' : ℤ, -1 ≤ b' → b' < b → ∀ U, ¬ IsFragment lev F S W U b') ∧
    ∀ U, IsFragment lev F S W U b → T.card ≤ U.card

/-- Abel summation (used in the proof of Proposition 2.7, p. 1304): if every tail sum
`∑_{k' ≤ j ≤ b} a_j` with `k ≤ k' ≤ b` is nonnegative and `w` is nondecreasing, then
`w_k ∑_{k ≤ j ≤ b} a_j ≤ ∑_{k ≤ j ≤ b} a_j w_j`. -/
theorem mul_sum_Icc_le_sum_mul (a w : ℕ → ℝ) (hw : ∀ j, w j ≤ w (j + 1)) (b : ℕ) :
    ∀ k ≤ b, (∀ k', k ≤ k' → k' ≤ b → 0 ≤ ∑ j ∈ Icc k' b, a j) →
      w k * ∑ j ∈ Icc k b, a j ≤ ∑ j ∈ Icc k b, a j * w j := by
  intro k hk
  induction h : b - k generalizing k with
  | zero =>
    intro _
    have : k = b := by omega
    subst this
    simp [mul_comm]
  | succ d ih =>
    intro htail
    have hkb : k < b := by omega
    have hsplit : ∀ g : ℕ → ℝ, ∑ j ∈ Icc k b, g j = g k + ∑ j ∈ Icc (k + 1) b, g j := by
      intro g
      rw [← insert_Icc_add_one_left_eq_Icc hkb.le, sum_insert (by simp)]
    have hA : 0 ≤ ∑ j ∈ Icc (k + 1) b, a j := htail (k + 1) (by omega) (by omega)
    have ih' := ih (k + 1) (by omega) (by omega) fun k' hk' hk'b => htail k' (by omega) hk'b
    have hm := mul_le_mul_of_nonneg_right (hw k) hA
    rw [hsplit, hsplit]
    linarith

/-- Display (29) in the proof of Proposition 2.7 (Park–Pham 2024, p. 1304): if
`∑_{j ≤ b} c_j < 0` (with `c_j = t_j - .9 s_j`, this is `t < .9 n_b`), then some tail satisfies
`∑_{b' ≤ j ≤ b} c_j 100^{-j} < 0`. The link `c_j = t_j - .9 s_j` with `∑_j t_j = t` (which
uses (26)) is not formalized here; this is the pure summation step. -/
theorem exists_tail_neg_of_sum_neg (c : ℕ → ℝ) (b : ℕ) (h : ∑ j ∈ Icc 0 b, c j < 0) :
    ∃ b' ≤ b, ∑ j ∈ Icc b' b, c j * lw j < 0 := by
  by_contra hcon
  push Not at hcon
  have hmono : ∀ j : ℕ, (100 : ℝ) ^ (j : ℤ) ≤ (100 : ℝ) ^ ((j + 1 : ℕ) : ℤ) := fun j =>
    zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  have key := mul_sum_Icc_le_sum_mul (fun j => c j * lw j) (fun j => (100 : ℝ) ^ (j : ℤ))
    hmono b 0 (Nat.zero_le _) fun k' _ hk' => hcon k' hk'
  have hcw : ∀ j, c j * lw j * (100 : ℝ) ^ (j : ℤ) = c j := by
    intro j
    unfold lw
    rw [zpow_neg, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  simp only [hcw, Nat.cast_zero, zpow_zero, one_mul] at key
  linarith [hcon 0 (Nat.zero_le _)]

omit [Fintype X] in
lemma sum_le_sum_add_of_subset_insert {f : X → ℝ} (hf : ∀ i, 0 ≤ f i) {A A' : Finset X}
    {x : X} (h : A ⊆ insert x A') : ∑ i ∈ A, f i ≤ ∑ i ∈ A', f i + f x := by
  calc ∑ i ∈ A, f i ≤ ∑ i ∈ insert x A', f i :=
        sum_le_sum_of_subset_of_nonneg h fun i _ _ => hf i
    _ ≤ ∑ i ∈ A', f i + f x := by
        by_cases hx : x ∈ A'
        · rw [insert_eq_of_mem hx]; linarith [hf x]
        · rw [sum_insert hx]; linarith

/-- **Proposition 2.6** (Park–Pham 2024, p. 1303): if `T` is the minimum `(S, W)`-fragment with
index `b` and `S'` is `(W ∪ T, b, s_b, |T|)`-feasible, then `(⋃_{j ≤ b} S'_j) \ W = T`
(display (26)). -/
theorem minFragment_eq {lev : Finset X → X → ℕ} {F : Finset (Finset X)} {S W T S' : Finset X}
    {b : ℤ} (hT : IsMinFragment lev F S W T b) (hS' : S' ∈ F)
    (hf : IsFeasible lev S (W ∪ T) b T.card S') :
    (S'.filter fun i => (lev S' i : ℤ) ≤ b) \ W = T := by
  obtain ⟨_, ⟨hTsub, _⟩, _, hmin⟩ := hT
  ext x
  constructor
  · intro hx
    rw [mem_sdiff, mem_filter] at hx
    rcases mem_union.1 (hf.2.1 x hx.1.1 hx.1.2) with h | h
    · exact absurd h hx.2
    · exact h
  · intro hxT
    have hxW : x ∉ W := (mem_sdiff.1 (hTsub hxT)).2
    by_contra hcon
    have hx' : x ∉ S' ∨ b < (lev S' x : ℤ) := by
      by_contra h
      push Not at h
      exact hcon (mem_sdiff.2 ⟨mem_filter.2 ⟨h.1, h.2⟩, hxW⟩)
    have hfrag : IsFragment lev F S W (T.erase x) b := by
      refine ⟨(erase_subset x T).trans hTsub, S', hS', hf.1, ?_, ?_⟩
      · intro i hi hib
        have hix : i ≠ x := by
          rintro rfl
          rcases hx' with h | h
          · exact h hi
          · omega
        rcases mem_union.1 (hf.2.1 i hi hib) with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_erase.2 ⟨hix, h⟩)
      · have hcard : ((T.erase x).card : ℝ) = T.card - 1 := by
          rw [card_erase_of_mem hxT, Nat.cast_sub (card_pos.2 ⟨x, hxT⟩)]
          simp
        have hdrop : hiMass lev S' (W ∪ T) b ≤
            hiMass lev S' (W ∪ T.erase x) b + (100 : ℝ) ^ (-(b + 1)) := by
          unfold hiMass
          by_cases hPx : b < (lev S' x : ℤ)
          · have hsub : (S' ∩ (W ∪ T)).filter (fun i => b < (lev S' i : ℤ)) ⊆
                insert x ((S' ∩ (W ∪ T.erase x)).filter fun i => b < (lev S' i : ℤ)) := by
              intro i hi
              by_cases hix : i = x
              · exact hix ▸ mem_insert_self _ _
              · refine mem_insert_of_mem ?_
                simp only [mem_filter, mem_inter, mem_union, mem_erase] at hi ⊢
                tauto
            have := sum_le_sum_add_of_subset_insert
              (f := fun i => lw (lev S' i)) (fun i => (lw_pos _).le) hsub
            linarith [lw_le_of_lt hPx]
          · have hsub : (S' ∩ (W ∪ T)).filter (fun i => b < (lev S' i : ℤ)) ⊆
                (S' ∩ (W ∪ T.erase x)).filter fun i => b < (lev S' i : ℤ) := by
              intro i hi
              have hix : i ≠ x := by
                rintro rfl
                exact hPx (mem_filter.1 hi).2
              simp only [mem_filter, mem_inter, mem_union, mem_erase] at hi ⊢
              tauto
            have := sum_le_sum_of_subset_of_nonneg hsub
              (f := fun i => lw (lev S' i)) fun i _ _ => (lw_pos _).le
            have : (0 : ℝ) ≤ (100 : ℝ) ^ (-(b + 1)) := by positivity
            linarith
        have h100 : 1 / 100 * (100 : ℝ) ^ (-b) = (100 : ℝ) ^ (-(b + 1)) := by
          rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]
          ring
        have hmass := hf.2.2
        rw [hcard]
        nlinarith [hmass, hdrop, h100]
    have h1 := hmin _ hfrag
    rw [card_erase_of_mem hxT] at h1
    have h2 := card_pos.2 ⟨x, hxT⟩
    omega

/-- **Proposition 2.8** (Park–Pham 2024, p. 1305), in the form used: if every `S' ∈ F` has
weight `∑_{i ∈ S'} λ_{S'}(i) ≥ 100^{-4}` (display (19)) and `W` is bad
(`∑_{i ∈ S' ∩ W} λ_{S'}(i) < 10^{-10}` for all `S' ∈ F`), there is no `(S, W)`-fragment with
index `-1`; hence the minimum fragment has index `b_T ≥ 0`. The proof here bounds
`λ_{S'}(S' ∩ (W ∪ U)) ≤ λ_{S'}(S' ∩ W) + |U|` directly instead of invoking Proposition 2.6. -/
theorem not_isFragment_neg_one {lev : Finset X → X → ℕ} {F : Finset (Finset X)}
    (hwt : ∀ S' ∈ F, (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i ∈ S', lw (lev S' i))
    {W : Finset X} (hbad : ∀ S' ∈ F, ∑ i ∈ S' ∩ W, lw (lev S' i) < (10 : ℝ) ^ (-10 : ℤ))
    (S U : Finset X) : ¬ IsFragment lev F S W U (-1) := by
  rintro ⟨_, S', hS', _, _, hmass⟩
  have hlow : lowCount lev S (-1) = 0 := by
    unfold lowCount
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i _
    omega
  have htrue : ∀ i, (-1 : ℤ) < (lev S' i : ℤ) := fun i => by omega
  have hH : hiMass lev S' univ (-1) = ∑ i ∈ S', lw (lev S' i) := by
    unfold hiMass
    rw [inter_univ, filter_true_of_mem fun i _ => htrue i]
  have hW : hiMass lev S' W (-1) = ∑ i ∈ S' ∩ W, lw (lev S' i) := by
    unfold hiMass
    rw [filter_true_of_mem fun i _ => htrue i]
  have hWU : hiMass lev S' (W ∪ U) (-1) ≤ hiMass lev S' W (-1) + U.card := by
    unfold hiMass
    rw [filter_true_of_mem fun i _ => htrue i, filter_true_of_mem fun i _ => htrue i]
    have hsub : S' ∩ (W ∪ U) ⊆ (S' ∩ W) ∪ U := by
      intro i hi
      simp only [mem_inter, mem_union] at hi ⊢
      tauto
    have hU : ∑ i ∈ U, lw (lev S' i) ≤ U.card := by
      calc ∑ i ∈ U, lw (lev S' i) ≤ ∑ _i ∈ U, (1 : ℝ) := sum_le_sum fun i _ => lw_le_one _
        _ = U.card := by simp
    have hinter := sum_union_inter (s₁ := S' ∩ W) (s₂ := U) (f := fun i => lw (lev S' i))
    have hnn : 0 ≤ ∑ i ∈ (S' ∩ W) ∩ U, lw (lev S' i) := sum_nonneg fun i _ => (lw_pos _).le
    have := sum_le_sum_of_subset_of_nonneg hsub
      (f := fun i => lw (lev S' i)) fun i _ _ => (lw_pos _).le
    linarith
  rw [hlow, hH] at hmass
  rw [hW] at hWU
  have h1 := hwt S' hS'
  have h2 := hbad S' hS'
  have h100 : (100 : ℝ) ^ (-(-1 : ℤ)) = 100 := by norm_num
  rw [h100] at hmass
  have h4 : (100 : ℝ) ^ (-4 : ℤ) = 100 * (10 : ℝ) ^ (-10 : ℤ) := by norm_num
  push_cast at hmass
  nlinarith

end Fragments

/-! ### Theorem 1.3: positive empirical processes (p. 1295) -/

section Empirical

open MeasureTheory

/-- The empirical average `Z_g(y) = N⁻¹ ∑_{i ≤ N} g(y_i)` (Park–Pham 2024, display (4),
p. 1296). -/
noncomputable def empZ {T : Type*} (N : ℕ) (g : T → ℝ≥0) (y : Fin N → T) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, (g (y i) : ℝ)

/-- `sup_{f ∈ F} Z_f(y)` for a finite class `F` of nonnegative functions (empty supremum `0`). -/
noncomputable def empSup {T : Type*} (N : ℕ) (F : Finset (T → ℝ≥0)) (y : Fin N → T) : ℝ :=
  ((F.sup fun f => (N : ℝ≥0)⁻¹ * ∑ i, f (y i) : ℝ≥0) : ℝ)

/-- **Theorem 1.3** of Park–Pham (2024, p. 1295), with constant `L`, as a predicate (not
asserted). For every Borel probability `ν` on a Polish space `T`, every `N > 0` and every finite
class `F` of bounded measurable functions `T → ℝ≥0` with `0 < E sup_{f ∈ F} Z_f`
(finiteness is automatic here), where `Y_1, …, Y_N` are i.i.d. `ν` (the law `ν^{⊗N}` on
`Fin N → T`), there are nonnegative measurable `g_k` and `t_k > 0` with
`{sup_f Z_f ≥ L E sup_f Z_f} ⊆ ⋃_k {Z_{g_k} ≥ t_k}` and `∑_k P(Z_{g_k} ≥ t_k) ≤ 1/2`.

Conventions and deviations (the library's own): the collection `C` of pairs is indexed by a
countable type `κ` (the paper leaves this implicit; its construction is countable; uncountable
`C` would make the statement trivial on atomless spaces with measurable singletons, which are
covered by the null events `{some Y_i = x}`; a reading issue, not an error); `g_k` is required
to be measurable (a stronger conclusion); the sum of probabilities is a `tsum` in `ℝ≥0∞`;
"`F ⊆ L^∞(T)`" is read as everywhere bounded (a weaker theorem than `ν`-essentially bounded,
consistent with `U = max_i sup f_i` on p. 1309); finiteness of `E sup_f Z_f` is then
automatic. -/
def PositiveEmpiricalCoverBound (L : ℝ) : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (N : ℕ), 0 < N →
    ∀ F : Finset (T → ℝ≥0), (∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) →
      0 < ∫ y, empSup N F y ∂(Measure.pi fun _ : Fin N => ν) →
      ∃ (κ : Type) (_ : Countable κ) (g : κ → T → ℝ≥0) (t : κ → ℝ),
        (∀ k, Measurable (g k)) ∧ (∀ k, 0 < t k) ∧
        {y | L * ∫ y, empSup N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSup N F y} ⊆
          ⋃ k, {y | t k ≤ empZ N (g k) y} ∧
        ∑' k, (Measure.pi fun _ : Fin N => ν) {y | t k ≤ empZ N (g k) y} ≤ 1 / 2

end Empirical

end EmpiricalProcess.ParkPham
