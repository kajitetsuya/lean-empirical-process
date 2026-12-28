/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SelectorProcess.Infinite
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Park and Pham (2024): the paper's proof of Theorem 3.3 (fragments, Lemma 3.10)

J. Park and H. T. Pham, *On a conjecture of Talagrand on selector processes and a consequence on
positive empirical processes*, Ann. of Math. (2) 199 (2024), 1293–1321, Section 3.3,
pp. 1312–1319. The predicates `MultisetMeanBound`, `MultisetFamilyCoverCostBound`,
`MultisetFamilyCoverBound` and the multinomial notation are those of the companion files on this
paper.

## Setting

The setting is that of the proof of Theorem 3.3 after the processing steps (p. 1313). `Ω` is a
finite set, multisets over `Ω` are functions `Ω → ℕ`, and the family is indexed: `F` is a finite
set of indices `i`, the `i`-th member is the multiset `m i`, and its weights are
`λ_i(x) = 100^{-lev i x}` (`lw`). The *level-`j` part* `S_j` of `S = m i` is the sub-multiset of
the `x` with `lev i x = j`; its size `s_j = |S_j|` is `multisetLevelCount m lev i j`, and the
*profile* of `S` is `j ↦ s_j`. Indexing the family (instead of using a set of multisets) lets two
members share a multiset while carrying different weights. Indices `b` of fragments range over
the integers `≥ -1`, as in Definition 3.4, without the paper's upper limit `b ≤ τ`; dropping it
is harmless, since `exists_isMinMultisetFragment` gives a minimum fragment with `b ≤ τ`.
`n_b = ∑_{j ≤ b} s_j` is `profileSum s b`. For
multisets, `S ∧ Z` is the pointwise minimum, `S \ W` the truncated difference and `W + U` the
pointwise sum.

## Main results

* Definitions 3.4 and 3.5: `IsMultisetFragment` (an `(S, W)`-fragment with index `b`),
  `IsMultisetFeasible` (`(Z, b, s_b, t)`-feasibility) and `IsMinMultisetFragment` (the minimum
  fragment, minimal first in the index and then in the size).
* `exists_isMinMultisetFragment`: a minimum fragment exists, with index at most any bound on the
  levels of `S` (the paper's remark that `S \ W` is a fragment with index `τ`, p. 1303).
* Proposition 3.6 (`IsMinMultisetFragment.eq_lowLevelPart_sub`): if `T` is the minimum
  fragment with index `b` and `S'` is `(W + T, b, s_b, |T|)`-feasible, then
  `T = (⋁_{j ≤ b} S'_j) \ W`.
* Proposition 3.7 (`IsMinMultisetFragment.nine_tenths_le`): `|T| ≥ .9 n_b`.
* Proposition 3.8 (`not_isMultisetFragment_neg_one`, `IsMinMultisetFragment.nonneg_of_bad`): for
  bad `W` there is no fragment with index `-1`, so the minimum fragment has index `b_T ≥ 0`.
* Proposition 3.9 (`IsMinMultisetFragment.lt_of_pos`): `W(x) < S'(x)` whenever `T(x) > 0`.
* `IsMinMultisetFragment.levelCount_ne_zero`: for `b_T ≥ 0` the level `b_T` of `S` is nonempty.
* Lemma 3.10 (`sum_bad_minFragmentCover_le`), with explicit constants: the expected cost of the
  fragment covers `U(W)` over bad `W` is at most `96 √(a / M)` (cost multiplier `a = A N`,
  `M = K N` draws). Its core estimate for one class of fragments is `sum_minFragmentClass_le`;
  the sums over `t` and over partial profiles are `sum_pow_mul_four_pow_le` and
  `sum_pow_profileSum_le`.
* The processing steps (Observations 2.1–2.2 in the multiset setting, p. 1313):
  `exists_levelReduction`.
* Theorem 3.3 by the paper's route: `multisetMeanBound_of_minFragments` (constant `1/40000`,
  any cost multiplier `A ≥ 0`, any `K > 0` with `K ≥ 10^6 A`) and
  `multisetMeanBound_exp_of_minFragments` (the statement as printed, `A = e`, constant
  `10^{-11}`, `K = 3 · 10^6`).
* Theorem 3.1 by the paper's route ((48)–(51) applied to the above):
  `multisetFamilyCoverCostBound_of_minFragments` (every `L > 40000 (⌈10^6 A⌉ + 1)`) and
  `multisetFamilyCoverBound_of_minFragments` (`A = e`, every `L > 1.2 · 10^{11}`). The companion
  route through the Key Lemma of Bednorz, Martynek and Meller gives the much smaller constants
  `L > 4 (⌈128 A⌉ + 1)` (`multisetFamilyCoverCostBound_of_lt`); the paper's route does not
  improve them.

Supporting results: `IsMinMultisetFragment.sum_le_profileSum` (`|T| ≤ n_b`),
`IsMinMultisetFragment.add_eq_of_pos` (`W(x) + T(x) = S'(x)` when `T(x) > 0`),
`factorial_div_factorial_mul_pow_le` (`M!/(M+t)! ≤ M^{-t}`), `weightLevel`.

## Deviations

* "Bad" is taken in the overlap form `∑_x min(S'(x), W(x)) λ_{S'}(x) < θ` for every member, with a
  general threshold `θ` and the weight hypothesis `∑_x S'(x) λ_{S'}(x) ≥ 100 θ`; the paper's form
  (`max_S ∑_x W(x) λ_S(x) < 10^{-10}` with weights at least `100^{-3}`) implies it. Theorem 3.3
  uses `θ = 1/20000`.
* Proposition 3.8 is proved without Proposition 3.6, from `min(S', W + U) ≤ min(S', W) + U`.
* Processing: weights are capped and rounded to `100^{-j}` as in Observation 2.1, and then every
  level `j` with fewer than `j` elements is removed, in place of the paper's conditions (17)–(18)
  (`100^j / (100^4 (j+1)^2) ≤ s_j < 2 · 100^j`, `s_j` a power of `100`). The sums over partial
  profiles are then bounded by geometric sums instead of a count of profiles.
* In Lemma 3.10 the binomial factors are bounded by `2^{Ŝ(x)}` instead of `2^{2 Ŝ(x)}`
  (Propositions 3.6 and 3.9 give `Z(x) = Ŝ(x)` when `T(x) > 0`), and `t ≥ n_b / 2` is used in
  place of `t ≥ .9 n_b`. The paper's constants `c`, `J_0` of (62)–(63) and `10^{-11}` are
  replaced by explicit ones.

## Findings on the source

* The final chain of the proof of Lemma 3.10 (p. 1319; likewise p. 1307 for Lemma 2.9) bounds
  `∑_{b ≥ 0} ∑_{s_b legal} (e^{-4} J_0)^{-.9 n_b}` by `∏_{j ∈ [τ]} (1 + a_j) - 1`. As written the
  sum includes the partial profiles whose level-`b` entry is zero (zero entries are legal), for
  instance the all-zero partial profile, which contributes `1` for every `b`, so the left side
  is at least `τ + 1`. Excluding only the all-zero profile is not enough: a profile ending in a
  zero entry is counted again for every larger `b`. The classes whose level-`b` entry is zero
  are empty (`IsMinMultisetFragment.levelCount_ne_zero`), and restricting to partial profiles
  whose level-`b` entry is nonzero (`s(b) ≠ 0`) makes the bound correct; this is what
  `sum_pow_profileSum_le` uses.
* The count "the number of possibilities for legal `s_b` is at most
  `∏_{j ≤ b} log_100(2 · 100^4 (j+1)^2)`" (pp. 1307, 1319) fails. The per-level count already
  fails at `j = 4`: the nonzero legal values are `1, 100, …, 100^4` (five), against
  `log_100(2 · 100^4 · 25) ≈ 4.85`. At `j = 10` there are six
  powers of `100` in `[100^6/121, 2 · 100^{10})` (and the zero entry) against
  `log_100(2 · 100^4 · 121) ≈ 5.19`, and the product of the counts (zero entries included)
  already exceeds the product of the logarithms for `b = 9`. The count only enters the
  constants.
* In Observation 2.2 (p. 1302), rounding `s_j` down to a power of `100` after removing the levels
  with `s_j < 100^j / (100^4 (j+1)^2)` can break that lower bound (e.g. `j = 10`,
  `s_j = 9 · 10^9 ≥ 10^{12}/121`, rounded to `10^8`); the lower bound only holds with an extra
  factor `1/100`. This also only affects constants.
-/

open Finset

namespace EmpiricalProcess.SelectorProcess

open scoped NNReal

section MultisetFragments

variable {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The size `s_j = |S_j|` of the level-`j` part of the member `S = m i`: the number of elements
`x` (with multiplicity) with weight `λ_i(x) = 100^{-j}` (Park–Pham 2024, p. 1313). -/
def multisetLevelCount (m lev : ι → Ω → ℕ) (i : ι) (j : ℕ) : ℕ :=
  ∑ x, if lev i x = j then m i x else 0

/-- `n_b = ∑_{j ≤ b} s_j` for a profile `s` and an index `b ≥ -1` (`0` for `b = -1`)
(Park–Pham 2024, p. 1317). -/
def profileSum (s : ℕ → ℕ) (b : ℤ) : ℕ := ∑ j ∈ range (b + 1).toNat, s j

/-- The member `m i'` has partial profile `s_b`: `|S'_j| = s_j` for every `j ≤ b`, i.e.
`S' ∈ F_{s_b}` (Park–Pham 2024, p. 1302). -/
def HasProfileUpTo (m lev : ι → Ω → ℕ) (i' : ι) (s : ℕ → ℕ) (b : ℤ) : Prop :=
  ∀ j : ℕ, (j : ℤ) ≤ b → multisetLevelCount m lev i' j = s j

/-- `∑_{j ≥ b+1} λ_{S'}(S'_j ∧ Z)` for the member `S' = m i'` (Park–Pham 2024, displays (53) and
(55), p. 1314). With `Z = S'` it is the weight `∑_{j ≥ b+1} λ_{S'}(S'_j)` of the levels above
`b`. -/
noncomputable def multisetLevelMass (m lev : ι → Ω → ℕ) (i' : ι) (Z : Ω → ℕ) (b : ℤ) : ℝ :=
  ∑ x, if b < (lev i' x : ℤ) then ((min (m i' x) (Z x) : ℕ) : ℝ) * lw (lev i' x) else 0

/-- **Definition 3.5** (Park–Pham 2024, p. 1314): the member `S' = m i'` is
`(Z, b, s_b, t)`-feasible: `S' ∈ F_{s_b}`, `S'_j ≤ Z` for every `j ≤ b` (display (54)), and
`∑_{j ≥ b+1} λ_{S'}(S'_j ∧ Z) ≥ .01 (∑_{j ≥ b+1} λ_{S'}(S'_j) - 100^{-b} (∑_{j ≤ b} s_j - t))`
(display (55)). The paper restricts `b` to `[τ]`; the definition is used here for every
`b ≥ -1`, as Definition 3.4 requires. -/
def IsMultisetFeasible (m lev : ι → Ω → ℕ) (s : ℕ → ℕ) (Z : Ω → ℕ) (b : ℤ) (t : ℕ) (i' : ι) :
    Prop :=
  HasProfileUpTo m lev i' s b ∧ (∀ x, (lev i' x : ℤ) ≤ b → m i' x ≤ Z x) ∧
    1 / 100 * (multisetLevelMass m lev i' (m i') b - (100 : ℝ) ^ (-b) * ((profileSum s b : ℝ) - t))
      ≤ multisetLevelMass m lev i' Z b

/-- **Definition 3.4** (Park–Pham 2024, p. 1314): `U ≤ S \ W` is an `(S, W)`-fragment with index
`b` for the member `S = m i` if some member `S' ∈ F_{s_b}` (`s` the profile of `S`) satisfies
displays (52) and (53), i.e. is `(W + U, b, s_b, |U|)`-feasible. -/
def IsMultisetFragment (m lev : ι → Ω → ℕ) (F : Finset ι) (i : ι) (W U : Ω → ℕ) (b : ℤ) :
    Prop :=
  (∀ x, U x ≤ m i x - W x) ∧
    ∃ i' ∈ F, IsMultisetFeasible m lev (multisetLevelCount m lev i) (W + U) b (∑ x, U x) i'

/-- `T` is a minimum `(S, W)`-fragment with index `b` (Park–Pham 2024, p. 1314): minimal first in
the index `b ≥ -1`, then in the size `|T|`. -/
def IsMinMultisetFragment (m lev : ι → Ω → ℕ) (F : Finset ι) (i : ι) (W T : Ω → ℕ) (b : ℤ) :
    Prop :=
  -1 ≤ b ∧ IsMultisetFragment m lev F i W T b ∧
    (∀ b' : ℤ, -1 ≤ b' → b' < b → ∀ U, ¬ IsMultisetFragment m lev F i W U b') ∧
    ∀ U, IsMultisetFragment m lev F i W U b → ∑ x, T x ≤ ∑ x, U x

/-- The part `⋁_{j ≤ b} S'_j` of the member `S' = m i'` at levels at most `b`. -/
def lowLevelPart (m lev : ι → Ω → ℕ) (i' : ι) (b : ℤ) (x : Ω) : ℕ :=
  if (lev i' x : ℤ) ≤ b then m i' x else 0

omit [DecidableEq Ω] in
/-- `∑_x (⋁_{j ≤ b} S'_j)(x) = ∑_{j ≤ b} s_j(S')`. -/
lemma sum_lowLevelPart (m lev : ι → Ω → ℕ) (i' : ι) (b : ℤ) :
    ∑ x, lowLevelPart m lev i' b x = profileSum (multisetLevelCount m lev i') b := by
  unfold profileSum multisetLevelCount lowLevelPart
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq]
  simp only [mem_range]
  split_ifs <;> omega

omit [DecidableEq Ω] in
lemma profileSum_congr {s s' : ℕ → ℕ} {b : ℤ} (h : ∀ j : ℕ, (j : ℤ) ≤ b → s j = s' j) :
    profileSum s b = profileSum s' b := by
  unfold profileSum
  refine sum_congr rfl fun j hj => h j ?_
  rw [mem_range] at hj
  omega

omit [DecidableEq Ω] in
/-- For a member with partial profile `s_b`, `n_b = ∑_x (⋁_{j ≤ b} S'_j)(x)`. -/
lemma HasProfileUpTo.profileSum_eq {m lev : ι → Ω → ℕ} {i' : ι} {s : ℕ → ℕ} {b : ℤ}
    (h : HasProfileUpTo m lev i' s b) : profileSum s b = ∑ x, lowLevelPart m lev i' b x := by
  rw [sum_lowLevelPart]
  exact profileSum_congr fun j hj => (h j hj).symm

omit [DecidableEq Ω] in
lemma HasProfileUpTo.mono {m lev : ι → Ω → ℕ} {i' : ι} {s : ℕ → ℕ} {b b' : ℤ}
    (h : HasProfileUpTo m lev i' s b) (hb : b' ≤ b) : HasProfileUpTo m lev i' s b' :=
  fun j hj => h j (hj.trans hb)

lemma one_div_hundred_mul_zpow (b : ℤ) :
    1 / 100 * (100 : ℝ) ^ (-b) = (100 : ℝ) ^ (-(b + 1)) := by
  rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]
  ring

lemma zpow_le_lw_of_le {b : ℤ} {j : ℕ} (h : (j : ℤ) ≤ b) : (100 : ℝ) ^ (-b) ≤ lw j := by
  unfold lw
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- Decreasing `Z` by one at a single point lowers the mass of display (53) by at most
`100^{-(b+1)}`. -/
lemma multisetLevelMass_le_update {m lev : ι → Ω → ℕ} (i' : ι) (Z : Ω → ℕ) (b : ℤ) (x : Ω) :
    multisetLevelMass m lev i' Z b ≤
      multisetLevelMass m lev i' (Function.update Z x (Z x - 1)) b + (100 : ℝ) ^ (-(b + 1)) := by
  unfold multisetLevelMass
  rw [Fintype.sum_eq_add_sum_compl x, Fintype.sum_eq_add_sum_compl x
    (f := fun y => if b < (lev i' y : ℤ) then
      ((min (m i' y) (Function.update Z x (Z x - 1) y) : ℕ) : ℝ) * lw (lev i' y) else 0)]
  have hrest : ∑ y ∈ {x}ᶜ, (if b < (lev i' y : ℤ) then
      ((min (m i' y) (Function.update Z x (Z x - 1) y) : ℕ) : ℝ) * lw (lev i' y) else 0) =
      ∑ y ∈ {x}ᶜ, (if b < (lev i' y : ℤ) then
        ((min (m i' y) (Z y) : ℕ) : ℝ) * lw (lev i' y) else 0) := by
    refine sum_congr rfl fun y hy => ?_
    rw [Function.update_of_ne (by simpa using hy)]
  rw [hrest, Function.update_self]
  have hpow : (0 : ℝ) ≤ (100 : ℝ) ^ (-(b + 1)) := by positivity
  split_ifs with hb
  · have h1 : ((min (m i' x) (Z x) : ℕ) : ℝ) ≤ ((min (m i' x) (Z x - 1) : ℕ) : ℝ) + 1 := by
      have : min (m i' x) (Z x) ≤ min (m i' x) (Z x - 1) + 1 := by omega
      exact_mod_cast this
    have h2 := lw_le_of_lt hb
    have h3 := lw_pos (lev i' x)
    nlinarith
  · linarith

omit [DecidableEq Ω] in
lemma multisetLevelMass_nonneg (m lev : ι → Ω → ℕ) (i' : ι) (Z : Ω → ℕ) (b : ℤ) :
    0 ≤ multisetLevelMass m lev i' Z b :=
  sum_nonneg fun x _ => by
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (lw_pos _).le
    · exact le_rfl

lemma sum_update_sub_one_add_one {f : Ω → ℕ} {x : Ω} (hx : 0 < f x) :
    ∑ y, Function.update f x (f x - 1) y + 1 = ∑ y, f y := by
  rw [Fintype.sum_eq_add_sum_compl x, Fintype.sum_eq_add_sum_compl x (f := f),
    Function.update_self]
  have : ∑ y ∈ {x}ᶜ, Function.update f x (f x - 1) y = ∑ y ∈ {x}ᶜ, f y :=
    sum_congr rfl fun y hy => Function.update_of_ne (by simpa using hy) _ _
  rw [this]
  omega

/-- **Proposition 3.6** (Park–Pham 2024, p. 1314, display (56)): if `T` is the minimum
`(S, W)`-fragment with index `b` and `S' = m i' ∈ F` is `(W + T, b, s_b, |T|)`-feasible, then
`T = (⋁_{j ≤ b} S'_j) \ W`, pointwise `T(x) = (⋁_{j ≤ b} S'_j)(x) - W(x)` (truncated
subtraction). The two steps of the paper (an `x` outside `S' \ W`, and an `x` of `S'` at a level
above `b`) are handled together: in both cases `T - δ_x` is a smaller fragment. -/
theorem IsMinMultisetFragment.eq_lowLevelPart_sub {m lev : ι → Ω → ℕ} {F : Finset ι} {i i' : ι}
    {W T : Ω → ℕ} {b : ℤ} (hT : IsMinMultisetFragment m lev F i W T b) (hi' : i' ∈ F)
    (hf : IsMultisetFeasible m lev (multisetLevelCount m lev i) (W + T) b (∑ x, T x) i')
    (x : Ω) : T x = lowLevelPart m lev i' b x - W x := by
  obtain ⟨_, ⟨hTsub, _⟩, _, hmin⟩ := hT
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hx : 0 < T x := by omega
    set T' := Function.update T x (T x - 1) with hT'
    have hsum := sum_update_sub_one_add_one hx
    rw [← hT'] at hsum
    have hWT' : W + T' = Function.update (W + T) x ((W + T) x - 1) := by
      funext y
      by_cases hy : y = x
      · subst hy; simp only [hT', Pi.add_apply, Function.update_self]; omega
      · simp [hT', Function.update_of_ne hy]
    have hfrag : IsMultisetFragment m lev F i W T' b := by
      refine ⟨fun y => ?_, i', hi', hf.1, fun y hy => ?_, ?_⟩
      · by_cases h : y = x
        · subst h; simp only [hT', Function.update_self]; have := hTsub y; omega
        · rw [hT', Function.update_of_ne h]; exact hTsub y
      · have h1 := hf.2.1 y hy
        by_cases h : y = x
        · subst h
          simp only [lowLevelPart, hy, ↓reduceIte] at hlt
          simp only [Pi.add_apply, hT', Function.update_self]
          omega
        · simpa [hT', Function.update_of_ne h] using h1
      · have hdrop := multisetLevelMass_le_update (m := m) (lev := lev) i' (W + T) b x
        rw [← hWT'] at hdrop
        have hmass := hf.2.2
        have hcast : ((∑ y, T' y : ℕ) : ℝ) = ((∑ y, T y : ℕ) : ℝ) - 1 := by
          rw [← hsum]; push_cast; ring
        rw [hcast]
        have h100 := one_div_hundred_mul_zpow b
        nlinarith
    have := hmin T' hfrag
    omega
  · unfold lowLevelPart
    split_ifs with h
    · have := hf.2.1 x h
      simp only [Pi.add_apply] at this
      omega
    · omega

/-- **Proposition 3.9** (Park–Pham 2024, p. 1316): under the hypotheses of Proposition 3.6,
`W(x) < S'(x)` for every `x` with `T(x) > 0`. Here it is read off Proposition 3.6. -/
theorem IsMinMultisetFragment.lt_of_pos {m lev : ι → Ω → ℕ} {F : Finset ι} {i i' : ι}
    {W T : Ω → ℕ} {b : ℤ} (hT : IsMinMultisetFragment m lev F i W T b) (hi' : i' ∈ F)
    (hf : IsMultisetFeasible m lev (multisetLevelCount m lev i) (W + T) b (∑ x, T x) i')
    {x : Ω} (hx : 0 < T x) : W x < m i' x := by
  have h := hT.eq_lowLevelPart_sub hi' hf x
  unfold lowLevelPart at h
  split_ifs at h <;> omega

/-- Under the hypotheses of Proposition 3.6, `x` with `T(x) > 0` is at a level at most `b` of
`S'` and `W(x) + T(x) = S'(x)`. -/
theorem IsMinMultisetFragment.add_eq_of_pos {m lev : ι → Ω → ℕ} {F : Finset ι} {i i' : ι}
    {W T : Ω → ℕ} {b : ℤ} (hT : IsMinMultisetFragment m lev F i W T b) (hi' : i' ∈ F)
    (hf : IsMultisetFeasible m lev (multisetLevelCount m lev i) (W + T) b (∑ x, T x) i')
    {x : Ω} (hx : 0 < T x) : (lev i' x : ℤ) ≤ b ∧ W x + T x = m i' x := by
  have h := hT.eq_lowLevelPart_sub hi' hf x
  unfold lowLevelPart at h
  split_ifs at h with hb
  · exact ⟨hb, by omega⟩
  · omega

/-- Under the hypotheses of Proposition 3.6, `|T| ≤ n_b = ∑_{j ≤ b} s_j`. -/
theorem IsMinMultisetFragment.sum_le_profileSum {m lev : ι → Ω → ℕ} {F : Finset ι} {i i' : ι}
    {W T : Ω → ℕ} {b : ℤ} (hT : IsMinMultisetFragment m lev F i W T b) (hi' : i' ∈ F)
    (hf : IsMultisetFeasible m lev (multisetLevelCount m lev i) (W + T) b (∑ x, T x) i') :
    ∑ x, T x ≤ profileSum (multisetLevelCount m lev i) b := by
  rw [hf.1.profileSum_eq]
  exact sum_le_sum fun x _ => by rw [hT.eq_lowLevelPart_sub hi' hf x]; exact Nat.sub_le _ _

omit [Fintype Ω] [DecidableEq Ω] in
/-- Summing level parts over the levels `a ≤ j ≤ b` gives the part at those levels. -/
lemma sum_Icc_sum_ite_level [Fintype Ω] (levl : Ω → ℕ) (g : Ω → ℝ) (a b : ℕ) :
    ∑ j ∈ Icc a b, ∑ x, (if levl x = j then g x else 0) =
      ∑ x, if a ≤ levl x ∧ levl x ≤ b then g x else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq]
  simp only [mem_Icc]

omit [Fintype Ω] [DecidableEq Ω] in
lemma sum_Icc_sum_ite_level_mul_lw [Fintype Ω] (levl : Ω → ℕ) (g : Ω → ℝ) (a b : ℕ) :
    ∑ j ∈ Icc a b, (∑ x, (if levl x = j then g x else 0)) * lw j =
      ∑ x, if a ≤ levl x ∧ levl x ≤ b then g x * lw (levl x) else 0 := by
  have : ∀ j, (∑ x, (if levl x = j then g x else 0)) * lw j =
      ∑ x, (if levl x = j then g x * lw (levl x) else 0) := fun j => by
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rw [h]
    · simp
  simp only [this]
  exact sum_Icc_sum_ite_level levl (fun x => g x * lw (levl x)) a b

/-- **Proposition 3.7** (Park–Pham 2024, p. 1315, display (58)): if `T` is the minimum
`(S, W)`-fragment with index `b` and `S' = m i' ∈ F` is `(W + T, b, s_b, |T|)`-feasible, then
`|T| ≥ .9 n_b = .9 ∑_{j ≤ b} s_j`.

The proof is the paper's: if `|T| < .9 n_b`, display (59) gives `b' ≤ b` with
`∑_{b' ≤ j ≤ b} t_j 100^{-j} < .9 ∑_{b' ≤ j ≤ b} s_j 100^{-j}` (`exists_tail_neg_of_sum_neg`),
and `T' = ⋁_{j ≤ b' - 1} T_j` is an `(S, W)`-fragment with index `b' - 1 < b` (display (61)),
contradicting minimality. -/
theorem IsMinMultisetFragment.nine_tenths_le {m lev : ι → Ω → ℕ} {F : Finset ι} {i i' : ι}
    {W T : Ω → ℕ} {b : ℤ} (hT : IsMinMultisetFragment m lev F i W T b) (hi' : i' ∈ F)
    (hf : IsMultisetFeasible m lev (multisetLevelCount m lev i) (W + T) b (∑ x, T x) i') :
    9 / 10 * (profileSum (multisetLevelCount m lev i) b : ℝ) ≤ ((∑ x, T x : ℕ) : ℝ) := by
  by_contra hcon
  push Not at hcon
  have hb0 : 0 ≤ b := by
    by_contra hneg
    push Not at hneg
    have h0 : profileSum (multisetLevelCount m lev i) b = 0 := by
      unfold profileSum
      have : (b + 1).toNat = 0 := by omega
      simp [this]
    rw [h0] at hcon
    simp only [Nat.cast_zero, mul_zero] at hcon
    exact absurd hcon (not_lt.2 (Nat.cast_nonneg _))
  obtain ⟨bn, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
  have heq := hT.eq_lowLevelPart_sub hi' hf
  have hn : (profileSum (multisetLevelCount m lev i) bn : ℝ) =
      ∑ x, (lowLevelPart m lev i' bn x : ℝ) := by
    rw [hf.1.profileSum_eq]; push_cast; rfl
  set c : ℕ → ℝ := fun j => ∑ x, if lev i' x = j then ((T x : ℝ) - 9 / 10 * m i' x) else 0
    with hc
  have hsumc : ∑ j ∈ Icc 0 bn, c j < 0 := by
    rw [hc, sum_Icc_sum_ite_level (lev i')]
    have hpt : ∀ x, (if 0 ≤ lev i' x ∧ lev i' x ≤ bn then ((T x : ℝ) - 9 / 10 * m i' x) else 0)
        = (T x : ℝ) - 9 / 10 * (lowLevelPart m lev i' bn x : ℝ) := by
      intro x
      have hx := heq x
      unfold lowLevelPart at hx ⊢
      by_cases h : lev i' x ≤ bn
      · have h' : ((lev i' x : ℕ) : ℤ) ≤ (bn : ℤ) := by omega
        simp only [h, h', and_true, Nat.zero_le, ↓reduceIte]
      · have h' : ¬ (((lev i' x : ℕ) : ℤ) ≤ (bn : ℤ)) := by omega
        simp only [h', ↓reduceIte] at hx
        have hT0 : T x = 0 := by omega
        simp [h, h', hT0]
    simp only [hpt, sum_sub_distrib, ← mul_sum, ← hn]
    push_cast at hcon ⊢
    linarith
  obtain ⟨b', hb'b, hneg⟩ := exists_tail_neg_of_sum_neg c bn hsumc
  rw [hc, sum_Icc_sum_ite_level_mul_lw (lev i')] at hneg
  set T' : Ω → ℕ := fun x => if lev i' x < b' then T x else 0 with hT'
  have hfrag : IsMultisetFragment m lev F i W T' ((b' : ℤ) - 1) := by
    obtain ⟨hTsub, _⟩ := hT.2.1
    refine ⟨fun x => ?_, i', hi', hf.1.mono (by omega), fun x hx => ?_, ?_⟩
    · simp only [hT']; split_ifs
      · exact hTsub x
      · exact Nat.zero_le _
    · have h1 := hf.2.1 x (by omega)
      have h2 : lev i' x < b' := by omega
      simpa [hT', h2] using h1
    · -- the mass inequality (61), through the region sums below `b'`, in `[b', b]` and above `b`
      set u : ℝ := (100 : ℝ) ^ (-(bn : ℤ)) with hu
      set v : ℝ := (100 : ℝ) ^ (-((b' : ℤ) - 1)) with hv
      have huv : u ≤ v := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hu0 : 0 ≤ u := by positivity
      set HB := ∑ x, if b' ≤ lev i' x ∧ lev i' x ≤ bn then (m i' x : ℝ) * lw (lev i' x) else 0
      set HC := ∑ x, if bn < lev i' x then (m i' x : ℝ) * lw (lev i' x) else 0
      set MC := ∑ x, if bn < lev i' x then
        ((min (m i' x) ((W + T) x) : ℕ) : ℝ) * lw (lev i' x) else 0
      set TB := ∑ x, if b' ≤ lev i' x ∧ lev i' x ≤ bn then (T x : ℝ) * lw (lev i' x) else 0
      set nA := ∑ x, if lev i' x < b' then (m i' x : ℝ) else 0
      set nB := ∑ x, if b' ≤ lev i' x ∧ lev i' x ≤ bn then (m i' x : ℝ) else 0
      set tA := ∑ x, if lev i' x < b' then (T x : ℝ) else 0
      set tB := ∑ x, if b' ≤ lev i' x ∧ lev i' x ≤ bn then (T x : ℝ) else 0
      have hmassb : multisetLevelMass m lev i' (m i') bn = HC := by
        unfold multisetLevelMass
        refine sum_congr rfl fun x _ => ?_
        simp only [min_self, Nat.cast_lt]
      have hmassb' : multisetLevelMass m lev i' (m i') ((b' : ℤ) - 1) = HB + HC := by
        unfold multisetLevelMass
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        simp only [min_self]
        by_cases h1 : lev i' x < b'
        · have h2 : ¬ ((b' : ℤ) - 1 < (lev i' x : ℤ)) := by omega
          have h3 : ¬ (bn < lev i' x) := by omega
          have h4 : ¬ (b' ≤ lev i' x ∧ lev i' x ≤ bn) := by omega
          simp [h2, h3, h4]
        · have h2 : (b' : ℤ) - 1 < (lev i' x : ℤ) := by omega
          by_cases h5 : lev i' x ≤ bn
          · have h3 : ¬ (bn < lev i' x) := by omega
            have h4 : b' ≤ lev i' x ∧ lev i' x ≤ bn := ⟨by omega, h5⟩
            simp [h2, h3, h4]
          · have h3 : bn < lev i' x := by omega
            have h4 : ¬ (b' ≤ lev i' x ∧ lev i' x ≤ bn) := by omega
            simp [h2, h3, h4]
      have hMb : multisetLevelMass m lev i' (W + T) bn = MC := by
        unfold multisetLevelMass
        refine sum_congr rfl fun x _ => ?_
        simp only [Nat.cast_lt]
      have hMb' : multisetLevelMass m lev i' (W + T') ((b' : ℤ) - 1) = MC + (HB - TB) := by
        unfold multisetLevelMass
        simp only [MC, HB, TB, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        have hx := heq x
        simp only [hT', Pi.add_apply]
        unfold lowLevelPart at hx
        by_cases h1 : lev i' x < b'
        · have h2 : ¬ ((b' : ℤ) - 1 < (lev i' x : ℤ)) := by omega
          have h3 : ¬ (bn < lev i' x) := by omega
          have h4 : ¬ (b' ≤ lev i' x ∧ lev i' x ≤ bn) := by omega
          simp [h2, h3, h4]
        · by_cases h5 : lev i' x ≤ bn
          · have h2 : (b' : ℤ) - 1 < (lev i' x : ℤ) := by omega
            have h3 : ¬ (bn < lev i' x) := by omega
            have h4 : b' ≤ lev i' x ∧ lev i' x ≤ bn := ⟨by omega, h5⟩
            have h6 : ((lev i' x : ℕ) : ℤ) ≤ (bn : ℤ) := by omega
            simp only [h6, ↓reduceIte] at hx
            have hmin : min (m i' x) (W x) + T x = m i' x := by omega
            have hminR : ((min (m i' x) (W x) : ℕ) : ℝ) = (m i' x : ℝ) - T x := by
              have : (m i' x : ℝ) = ((min (m i' x) (W x) : ℕ) : ℝ) + T x := by
                exact_mod_cast hmin.symm
              linarith
            simp only [h1, h2, h3, h4, and_self, ↓reduceIte, add_zero, hminR]
            ring
          · have h2 : (b' : ℤ) - 1 < (lev i' x : ℤ) := by omega
            have h3 : bn < lev i' x := by omega
            have h4 : ¬ (b' ≤ lev i' x ∧ lev i' x ≤ bn) := by omega
            have h6 : ¬ (((lev i' x : ℕ) : ℤ) ≤ (bn : ℤ)) := by omega
            simp only [h6, ↓reduceIte] at hx
            have hT0 : T x = 0 := by omega
            simp [h1, h2, h3, h4, hT0]
      have hnb : (profileSum (multisetLevelCount m lev i) bn : ℝ) = nA + nB := by
        rw [hn, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        unfold lowLevelPart
        by_cases h1 : lev i' x < b'
        · have h6 : ((lev i' x : ℕ) : ℤ) ≤ (bn : ℤ) := by omega
          have h4 : ¬ (b' ≤ lev i' x ∧ lev i' x ≤ bn) := by omega
          simp [h1, h4, h6]
        · by_cases h5 : lev i' x ≤ bn
          · have h6 : ((lev i' x : ℕ) : ℤ) ≤ (bn : ℤ) := by omega
            have h4 : b' ≤ lev i' x ∧ lev i' x ≤ bn := ⟨by omega, h5⟩
            simp [h1, h4, h6]
          · have h6 : ¬ (((lev i' x : ℕ) : ℤ) ≤ (bn : ℤ)) := by omega
            have h4 : ¬ (b' ≤ lev i' x ∧ lev i' x ≤ bn) := by omega
            simp [h1, h4, h6]
      have hnb' : (profileSum (multisetLevelCount m lev i) ((b' : ℤ) - 1) : ℝ) = nA := by
        rw [(hf.1.mono (show (b' : ℤ) - 1 ≤ bn by omega)).profileSum_eq]
        push_cast
        refine sum_congr rfl fun x _ => ?_
        unfold lowLevelPart
        by_cases h1 : lev i' x < b'
        · have h6 : ((lev i' x : ℕ) : ℤ) ≤ (b' : ℤ) - 1 := by omega
          simp [h1, h6]
        · have h6 : ¬ (((lev i' x : ℕ) : ℤ) ≤ (b' : ℤ) - 1) := by omega
          simp [h1, h6]
      have htot : ((∑ x, T x : ℕ) : ℝ) = tA + tB := by
        push_cast
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        have hx := heq x
        unfold lowLevelPart at hx
        by_cases h1 : lev i' x < b'
        · have h4 : ¬ (b' ≤ lev i' x ∧ lev i' x ≤ bn) := by omega
          simp [h1, h4]
        · by_cases h5 : lev i' x ≤ bn
          · have h4 : b' ≤ lev i' x ∧ lev i' x ≤ bn := ⟨by omega, h5⟩
            simp [h1, h4]
          · have h6 : ¬ (((lev i' x : ℕ) : ℤ) ≤ (bn : ℤ)) := by omega
            simp only [h6, ↓reduceIte] at hx
            have hT0 : T x = 0 := by omega
            have h4 : ¬ (b' ≤ lev i' x ∧ lev i' x ≤ bn) := by omega
            simp [h1, h4, hT0]
      have htot' : ((∑ x, T' x : ℕ) : ℝ) = tA := by
        push_cast
        refine sum_congr rfl fun x _ => ?_
        simp only [hT']
        split_ifs <;> simp
      have hneg' : TB - 9 / 10 * HB < 0 := by
        have : TB - 9 / 10 * HB = ∑ x, if b' ≤ lev i' x ∧ lev i' x ≤ bn then
            ((T x : ℝ) - 9 / 10 * m i' x) * lw (lev i' x) else 0 := by
          rw [mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
        rw [this]
        exact hneg
      have htA : tA ≤ nA := sum_le_sum fun x _ => by
        have hx := heq x
        unfold lowLevelPart at hx
        by_cases h1 : lev i' x < b'
        · have h6 : ((lev i' x : ℕ) : ℤ) ≤ (bn : ℤ) := by omega
          simp only [h6, ↓reduceIte] at hx
          have : T x ≤ m i' x := by omega
          simp only [h1, ↓reduceIte]
          exact_mod_cast this
        · simp [h1]
      have hnB : u * nB ≤ HB := by
        rw [mul_sum]
        refine sum_le_sum fun x _ => ?_
        split_ifs with h
        · have := zpow_le_lw_of_le (b := (bn : ℤ)) (j := lev i' x) (by omega)
          nlinarith [(Nat.cast_nonneg (m i' x) : (0 : ℝ) ≤ m i' x)]
        · simp
      have htB : 0 ≤ tB := sum_nonneg fun x _ => by split_ifs <;> positivity
      have hHB : 0 ≤ HB := sum_nonneg fun x _ => by
        split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) (lw_pos _).le
        · exact le_rfl
      have hmass := hf.2.2
      rw [hmassb, hMb, hnb, htot] at hmass
      rw [hmassb', hMb', hnb', htot']
      have hprod : u * (nA - tA) ≤ v * (nA - tA) := mul_le_mul_of_nonneg_right huv (by linarith)
      have hutB : 0 ≤ u * tB := mul_nonneg hu0 htB
      nlinarith
  exact hT.2.2.1 ((b' : ℤ) - 1) (by omega) (by omega) T' hfrag

omit [DecidableEq Ω] in
/-- **Proposition 3.8** (Park–Pham 2024, p. 1316), in the overlap form: if every member has weight
`∑_x S'(x) λ_{S'}(x) ≥ 100 θ` and `W` is bad (`∑_x min(S'(x), W(x)) λ_{S'}(x) < θ` for every
member), there is no `(S, W)`-fragment with index `-1`; hence the minimum fragment has index
`b_T ≥ 0`. With the paper's normalization (weights at least `100^{-3}` after the processing
steps, `θ = 10^{-10}`) the hypotheses hold. The proof bounds
`λ_{S'}(S' ∧ (W + U)) ≤ λ_{S'}(S' ∧ W) + |U|` directly instead of invoking Proposition 3.6. -/
theorem not_isMultisetFragment_neg_one {m lev : ι → Ω → ℕ} {F : Finset ι} {θ : ℝ}
    (hwt : ∀ i' ∈ F, 100 * θ ≤ ∑ x, (m i' x : ℝ) * lw (lev i' x)) {W : Ω → ℕ}
    (hbad : ∀ i' ∈ F, ∑ x, ((min (m i' x) (W x) : ℕ) : ℝ) * lw (lev i' x) < θ) (i : ι)
    (U : Ω → ℕ) : ¬ IsMultisetFragment m lev F i W U (-1) := by
  rintro ⟨_, i', hi', _, _, hmass⟩
  have hp : profileSum (multisetLevelCount m lev i) (-1) = 0 := by simp [profileSum]
  have hH : multisetLevelMass m lev i' (m i') (-1) = ∑ x, (m i' x : ℝ) * lw (lev i' x) := by
    unfold multisetLevelMass
    refine sum_congr rfl fun x _ => ?_
    have hc : (-1 : ℤ) < (lev i' x : ℤ) := by omega
    simp only [hc, ↓reduceIte, min_self]
  have hM : multisetLevelMass m lev i' (W + U) (-1) ≤
      ∑ x, ((min (m i' x) (W x) : ℕ) : ℝ) * lw (lev i' x) + ((∑ x, U x : ℕ) : ℝ) := by
    unfold multisetLevelMass
    rw [Nat.cast_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have hc : (-1 : ℤ) < (lev i' x : ℤ) := by omega
    simp only [hc, ↓reduceIte]
    have h1 : ((min (m i' x) ((W + U) x) : ℕ) : ℝ) ≤ ((min (m i' x) (W x) : ℕ) : ℝ) + U x := by
      have : min (m i' x) ((W + U) x) ≤ min (m i' x) (W x) + U x := by
        simp only [Pi.add_apply]; omega
      exact_mod_cast this
    have h2 := lw_le_one (lev i' x)
    have h3 := lw_pos (lev i' x)
    have h4 : (0 : ℝ) ≤ U x := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ ((min (m i' x) (W x) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [hp, hH] at hmass
  have h100 : (100 : ℝ) ^ (-(-1 : ℤ)) = 100 := by norm_num
  rw [h100] at hmass
  have h1 := hwt i' hi'
  have h2 := hbad i' hi'
  push_cast at hmass
  rw [Nat.cast_sum] at hM
  nlinarith

omit [DecidableEq Ω] in
/-- For bad `W` (in the sense of `not_isMultisetFragment_neg_one`) the minimum fragment has
index `b_T ≥ 0` (Park–Pham 2024, Proposition 3.8, p. 1316). -/
theorem IsMinMultisetFragment.nonneg_of_bad {m lev : ι → Ω → ℕ} {F : Finset ι} {θ : ℝ}
    (hwt : ∀ i' ∈ F, 100 * θ ≤ ∑ x, (m i' x : ℝ) * lw (lev i' x)) {W : Ω → ℕ}
    (hbad : ∀ i' ∈ F, ∑ x, ((min (m i' x) (W x) : ℕ) : ℝ) * lw (lev i' x) < θ) {i : ι}
    {T : Ω → ℕ} {b : ℤ} (hT : IsMinMultisetFragment m lev F i W T b) : 0 ≤ b := by
  rcases eq_or_lt_of_le hT.1 with h | h
  · exact absurd (h ▸ hT.2.1) (not_isMultisetFragment_neg_one hwt hbad i T)
  · omega

/-- The level of the index of a minimum fragment is nonempty: if `T` is the minimum
`(S, W)`-fragment with index `b ≥ 0`, then `s_b ≠ 0` (`s` the profile of `S`). Otherwise `T` is
also a fragment with index `b - 1`, by the same feasible `S'`. The paper uses this tacitly in the
sum over partial profiles in the proof of Lemma 3.10 (p. 1319). -/
theorem IsMinMultisetFragment.levelCount_ne_zero {m lev : ι → Ω → ℕ} {F : Finset ι} {i : ι}
    {W T : Ω → ℕ} {b : ℤ} (hT : IsMinMultisetFragment m lev F i W T b) (hb : 0 ≤ b) :
    multisetLevelCount m lev i b.toNat ≠ 0 := by
  intro h0
  obtain ⟨bn, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  simp only [Int.toNat_natCast] at h0
  obtain ⟨hTsub, i', hi', hf⟩ := hT.2.1
  have h0' : multisetLevelCount m lev i' bn = 0 := by rw [hf.1 bn le_rfl, h0]
  have hzero : ∀ x, lev i' x = bn → m i' x = 0 := by
    intro x hx
    unfold multisetLevelCount at h0'
    have := (sum_eq_zero_iff.1 h0') x (mem_univ x)
    simpa [hx] using this
  have ht := hT.sum_le_profileSum hi' hf
  have hfrag : IsMultisetFragment m lev F i W T ((bn : ℤ) - 1) := by
    refine ⟨hTsub, i', hi', hf.1.mono (by omega), fun x hx => hf.2.1 x (by omega), ?_⟩
    have hH : multisetLevelMass m lev i' (m i') ((bn : ℤ) - 1) =
        multisetLevelMass m lev i' (m i') bn := by
      unfold multisetLevelMass
      refine sum_congr rfl fun x _ => ?_
      by_cases h1 : lev i' x = bn
      · simp [hzero x h1]
      · have : ((bn : ℤ) - 1 < (lev i' x : ℤ)) ↔ ((bn : ℤ) < (lev i' x : ℤ)) := by omega
        simp only [this]
    have hP : profileSum (multisetLevelCount m lev i) ((bn : ℤ) - 1) =
        profileSum (multisetLevelCount m lev i) bn := by
      unfold profileSum
      have h1 : ((bn : ℤ) - 1 + 1).toNat = bn := by omega
      have h2 : ((bn : ℤ) + 1).toNat = bn + 1 := by omega
      rw [h1, h2, sum_range_succ, h0, add_zero]
    have hM : multisetLevelMass m lev i' (W + T) bn ≤
        multisetLevelMass m lev i' (W + T) ((bn : ℤ) - 1) := by
      unfold multisetLevelMass
      refine sum_le_sum fun x _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · omega
      · exact mul_nonneg (Nat.cast_nonneg _) (lw_pos _).le
      · exact le_rfl
    have hpow : (100 : ℝ) ^ (-(bn : ℤ)) ≤ (100 : ℝ) ^ (-((bn : ℤ) - 1)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hnt : (0 : ℝ) ≤ (profileSum (multisetLevelCount m lev i) bn : ℝ) - (∑ x, T x : ℕ) := by
      have : ((∑ x, T x : ℕ) : ℝ) ≤ profileSum (multisetLevelCount m lev i) bn := by
        exact_mod_cast ht
      linarith
    have hmass := hf.2.2
    rw [hH, hP]
    have := mul_le_mul_of_nonneg_right hpow hnt
    nlinarith
  exact hT.2.2.1 ((bn : ℤ) - 1) (by omega) (by omega) T hfrag

omit [DecidableEq Ω] in
/-- A minimum `(S, W)`-fragment exists for every member `S = m i ∈ F` and every `W`, with index at
most any bound `τ` on the levels of `S`: `S \ W` is a fragment with index `τ` (Park–Pham 2024,
p. 1303, after Definition 2.3, and p. 1314). -/
theorem exists_isMinMultisetFragment {m lev : ι → Ω → ℕ} {F : Finset ι} {i : ι} (hi : i ∈ F)
    (W : Ω → ℕ) {τ : ℕ} (hτ : ∀ x, 0 < m i x → lev i x ≤ τ) :
    ∃ T : Ω → ℕ, ∃ b : ℤ, IsMinMultisetFragment m lev F i W T b ∧ b ≤ τ := by
  classical
  have hfrag0 : IsMultisetFragment m lev F i W (fun x => m i x - W x) τ := by
    refine ⟨fun x => le_rfl, i, hi, fun j _ => rfl, fun x _ => by simp only [Pi.add_apply]; omega,
      ?_⟩
    have hH : multisetLevelMass m lev i (m i) τ = 0 := by
      unfold multisetLevelMass
      refine sum_eq_zero fun x _ => ?_
      split_ifs with h
      · have : m i x = 0 := by
          by_contra hne
          have := hτ x (Nat.pos_of_ne_zero hne)
          omega
        simp [this]
      · rfl
    have hn : (∑ x, (m i x - W x) : ℕ) ≤ profileSum (multisetLevelCount m lev i) τ := by
      rw [← sum_lowLevelPart]
      refine sum_le_sum fun x _ => ?_
      unfold lowLevelPart
      split_ifs with h
      · exact Nat.sub_le _ _
      · have : m i x = 0 := by
          by_contra hne
          have := hτ x (Nat.pos_of_ne_zero hne)
          omega
        simp [this]
    have hn' : ((∑ x, (m i x - W x) : ℕ) : ℝ) ≤ profileSum (multisetLevelCount m lev i) τ := by
      exact_mod_cast hn
    rw [hH]
    have hpow : (0 : ℝ) ≤ (100 : ℝ) ^ (-(τ : ℤ)) := by positivity
    have := multisetLevelMass_nonneg m lev i (W + fun x => m i x - W x) τ
    have := mul_nonneg hpow (sub_nonneg.2 hn')
    nlinarith
  have hP : ∃ k : ℕ, ∃ U, IsMultisetFragment m lev F i W U ((k : ℤ) - 1) :=
    ⟨τ + 1, _, by simpa using hfrag0⟩
  set k₀ := Nat.find hP with hk₀
  have hk₀spec := Nat.find_spec hP
  have hQ : ∃ n : ℕ, ∃ U, IsMultisetFragment m lev F i W U ((k₀ : ℤ) - 1) ∧ ∑ x, U x = n := by
    obtain ⟨U, hU⟩ := hk₀spec
    exact ⟨_, U, hU, rfl⟩
  obtain ⟨T, hTf, hTn⟩ := Nat.find_spec hQ
  refine ⟨T, (k₀ : ℤ) - 1, ⟨by omega, hTf, fun b' hb'1 hb' U hU => ?_, fun U hU => ?_⟩, ?_⟩
  · have hlt : (b' + 1).toNat < k₀ := by omega
    exact Nat.find_min hP hlt ⟨U, by rwa [show (((b' + 1).toNat : ℕ) : ℤ) - 1 = b' by omega]⟩
  · rw [hTn]
    exact Nat.find_min' hQ ⟨U, hU, rfl⟩
  · have : k₀ ≤ τ + 1 := Nat.find_min' hP ⟨_, by simpa using hfrag0⟩
    omega

end MultisetFragments

/-! ### Lemma 3.10: the cost of the fragment covers over bad `W` -/

section Counting

variable {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω]

omit [Fintype Ω] [DecidableEq Ω] in
/-- Feasibility depends on the partial profile `s_b` only through `s_j`, `j ≤ b`. -/
lemma IsMultisetFeasible.of_profile_eq [Fintype Ω] {m lev : ι → Ω → ℕ} {s s' : ℕ → ℕ}
    {Z : Ω → ℕ} {b : ℤ} {t : ℕ} {i' : ι} (h : IsMultisetFeasible m lev s Z b t i')
    (hs : ∀ j : ℕ, (j : ℤ) ≤ b → s j = s' j) : IsMultisetFeasible m lev s' Z b t i' := by
  refine ⟨fun j hj => (h.1 j hj).trans (hs j hj), h.2.1, ?_⟩
  rw [← profileSum_congr hs]
  exact h.2.2

/-- `M! a^t / (M + t)! ≤ (a / M)^t`, the bound `M!/(M+t)! ≤ M^{-t}` of the proof of Lemma 3.10
(Park–Pham 2024, p. 1318). -/
lemma factorial_div_factorial_mul_pow_le {M : ℕ} (hM : 0 < M) (t : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (M.factorial : ℝ) / ((M + t).factorial : ℝ) * a ^ t ≤ (a / M) ^ t := by
  have h1 : (M.factorial : ℝ) * (M : ℝ) ^ t ≤ ((M + t).factorial : ℝ) := by
    have := Nat.factorial_mul_pow_le_factorial (m := M) (n := t)
    have h2 : M ^ t ≤ (M + 1) ^ t := Nat.pow_le_pow_left (Nat.le_succ M) t
    exact_mod_cast (Nat.mul_le_mul_left _ h2).trans this
  have hMt : (0 : ℝ) < ((M + t).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hMp : (0 : ℝ) < (M : ℝ) ^ t := by positivity
  rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ hMt hMp]
  have hat : 0 ≤ a ^ t := pow_nonneg ha t
  calc (M.factorial : ℝ) * a ^ t * (M : ℝ) ^ t = a ^ t * ((M.factorial : ℝ) * (M : ℝ) ^ t) := by
        ring
    _ ≤ a ^ t * ((M + t).factorial : ℝ) := mul_le_mul_of_nonneg_left h1 hat

/-- **The core estimate of Lemma 3.10** (Park–Pham 2024, pp. 1317–1318, displays (65) and the
two bounds after it), for one class of minimum fragments. Let `μ` be probability weights on `Ω`,
`M ≥ 1`, `a ≥ 0`, and for each member `i ∈ F` and multiset `W` let `T(i, W)` be a minimum
`(S_i, W)`-fragment with index `b(i, W)`. Fix `b`, a partial profile `s_b` and `t`, and for each
`W` in a set `Ws` of multisets of size `M` a set `G(W)` of members `i` with `b(i, W) = b`,
partial profile `s_b` and `|T(i, W)| = t` (the paper's `G_W(s_b, t)`). Then
`∑_{W ∈ Ws} P_M(W) ∑_{U ∈ U_W} ∏_x (a μ(x))^{U(x)} / U(x)! ≤ (a / M)^t 4^{n_b}`, where
`U_W = {T(i, W) : i ∈ G(W)}` and `P_M` is the multinomial law of `M` draws from `μ`.

With `a = e N` and `M = K N` this is the paper's bound `(e/K)^t 2^{3 n_b}`, improved to
`(e/K)^t 4^{n_b}`: for `x` with `T(x) > 0`, Propositions 3.6 and 3.9 give
`W(x) + T(x) = Ŝ(x) = (⋁_{j ≤ b} Ŝ_j)(x)`, so `C(Z(x), T(x)) ≤ 2^{Ŝ(x)}` (the paper bounds
`Z(x) < Ŝ(x) + T(x)` and loses a factor `2^{n_b}`). The badness of `W` is not used here.

All hypotheses are instantiated in the proof of `multisetMeanBound_of_minFragments`; see
`multisetMeanBound_of_minFragments_example` for a concrete instance. -/
theorem sum_minFragmentClass_le {m lev : ι → Ω → ℕ} {F : Finset ι} {μ : Ω → ℝ}
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : 0 ≤ a)
    (Tf : ι → (Ω → ℕ) → Ω → ℕ) (bf : ι → (Ω → ℕ) → ℤ)
    (hT : ∀ i ∈ F, ∀ W, IsMinMultisetFragment m lev F i W (Tf i W) (bf i W))
    (Ws : Finset (Ω → ℕ)) (hWs : ∀ W ∈ Ws, ∑ x, W x = M) (b : ℤ) (s : ℕ → ℕ) (t : ℕ)
    (G : (Ω → ℕ) → Finset ι)
    (hG : ∀ W i, i ∈ G W → i ∈ F ∧ bf i W = b ∧
      (∀ j : ℕ, (j : ℤ) ≤ b → multisetLevelCount m lev i j = s j) ∧ ∑ x, Tf i W x = t) :
    ∑ W ∈ Ws, multinomialWeight μ M W * ∑ U ∈ (G W).image (fun i => Tf i W),
        multisetCost a μ U ≤ (a / M) ^ t * 4 ^ profileSum s b := by
  classical
  set UW : (Ω → ℕ) → Finset (Ω → ℕ) := fun W => (G W).image (fun i => Tf i W) with hUW
  set r : Finset ((Ω → ℕ) × (Ω → ℕ)) :=
    (Ws ×ˢ Ws.biUnion UW).filter (fun p => p.2 ∈ UW p.1) with hr
  have hrmem : ∀ p, p ∈ r ↔ p.1 ∈ Ws ∧ p.2 ∈ UW p.1 := by
    intro p
    simp only [hr, mem_filter, mem_product, mem_biUnion]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, p.1, h1, h2⟩, h2⟩
  have hLHS : ∑ W ∈ Ws, multinomialWeight μ M W * ∑ U ∈ UW W, multisetCost a μ U =
      ∑ p ∈ r, multinomialWeight μ M p.1 * multisetCost a μ p.2 := by
    rw [sum_finset_product r Ws UW hrmem]
    exact sum_congr rfl fun W _ => mul_sum _ _ _
  have hpair : ∀ p ∈ r, ∃ i ∈ F, IsMinMultisetFragment m lev F i p.1 p.2 b ∧
      (∀ j : ℕ, (j : ℤ) ≤ b → multisetLevelCount m lev i j = s j) ∧ ∑ x, p.2 x = t := by
    intro p hp
    obtain ⟨_, hU⟩ := (hrmem p).1 hp
    obtain ⟨i, hi, hiU⟩ := mem_image.1 hU
    obtain ⟨hiF, hb, hs, ht⟩ := hG p.1 i hi
    refine ⟨i, hiF, ?_, hs, ?_⟩
    · rw [← hiU, ← hb]
      exact hT i hiF p.1
    · rw [← hiU]
      exact ht
  set Zs := r.image (fun p => p.1 + p.2) with hZs
  have hZfeas : ∀ Z ∈ Zs, ∃ i' ∈ F, IsMultisetFeasible m lev s Z b t i' := by
    intro Z hZ
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hZ
    obtain ⟨i, _, hmin, hs, ht⟩ := hpair p hp
    obtain ⟨_, i', hi', hf⟩ := hmin.2.1
    refine ⟨i', hi', ?_⟩
    rw [← ht]
    exact hf.of_profile_eq hs
  rcases r.eq_empty_or_nonempty with hre | ⟨p₀, hp₀⟩
  · rw [hLHS, hre, sum_empty]
    positivity
  obtain ⟨i₀, -⟩ := hpair p₀ hp₀
  have : Nonempty ι := ⟨i₀⟩
  choose! Sh hShF hSh using hZfeas
  have hstruct : ∀ p ∈ r, ∀ x, p.2 x = lowLevelPart m lev (Sh (p.1 + p.2)) b x - p.1 x := by
    intro p hp x
    obtain ⟨_, _, hmin, hs, ht⟩ := hpair p hp
    have hZ : p.1 + p.2 ∈ Zs := mem_image_of_mem _ hp
    have hf := (hSh _ hZ).of_profile_eq (fun j hj => (hs j hj).symm)
    rw [← ht] at hf
    exact hmin.eq_lowLevelPart_sub (hShF _ hZ) hf x
  set n := profileSum s b with hn
  have hlow : ∀ Z ∈ Zs, ∑ x, lowLevelPart m lev (Sh Z) b x = n :=
    fun Z hZ => ((hSh Z hZ).1.profileSum_eq).symm
  have hterm : ∀ p ∈ r, multinomialWeight μ M p.1 * multisetCost a μ p.2 ≤
      (a / M) ^ t * 2 ^ n * multinomialWeight μ (M + t) (p.1 + p.2) := by
    intro p hp
    obtain ⟨_, _, _, _, ht⟩ := hpair p hp
    rw [multinomialWeight_mul_multisetCost, ht]
    have hZ : p.1 + p.2 ∈ Zs := mem_image_of_mem _ hp
    have hC : ∏ x, (((p.1 x + p.2 x).choose (p.2 x) : ℕ) : ℝ) ≤ 2 ^ n := by
      rw [← hlow _ hZ, ← prod_pow_eq_pow_sum]
      refine prod_le_prod₀ (fun x _ => Nat.cast_nonneg _) fun x _ => ?_
      have hx := hstruct p hp x
      have hle : (p.1 x + p.2 x).choose (p.2 x) ≤
          2 ^ lowLevelPart m lev (Sh (p.1 + p.2)) b x := by
        rcases Nat.eq_zero_or_pos (p.2 x) with h0 | hpos
        · rw [h0, Nat.choose_zero_right]
          exact Nat.one_le_two_pow
        · have : p.1 x + p.2 x = lowLevelPart m lev (Sh (p.1 + p.2)) b x := by omega
          rw [this]
          exact Nat.choose_le_two_pow _ _
      exact_mod_cast hle
    have hP := multinomialWeight_nonneg hμ0 (M + t) (p.1 + p.2)
    have hfac := factorial_div_factorial_mul_pow_le hM t ha
    have h2 : (0 : ℝ) ≤ (M.factorial : ℝ) / ((M + t).factorial : ℝ) * a ^ t := by positivity
    have hC0 : (0 : ℝ) ≤ ∏ x, (((p.1 x + p.2 x).choose (p.2 x) : ℕ) : ℝ) :=
      prod_nonneg fun x _ => Nat.cast_nonneg _
    calc (M.factorial : ℝ) / ((M + t).factorial : ℝ) * a ^ t *
          multinomialWeight μ (M + t) (p.1 + p.2) *
            ∏ x, (((p.1 x + p.2 x).choose (p.2 x) : ℕ) : ℝ)
        ≤ (a / M) ^ t * multinomialWeight μ (M + t) (p.1 + p.2) * 2 ^ n := by
          have := mul_le_mul_of_nonneg_right hfac hP
          exact mul_le_mul this hC hC0 (mul_nonneg (pow_nonneg (by positivity) _) hP)
      _ = (a / M) ^ t * 2 ^ n * multinomialWeight μ (M + t) (p.1 + p.2) := by ring
  have hfiber : ∀ Z ∈ Zs, (r.filter fun p => p.1 + p.2 = Z).card ≤ 2 ^ n := by
    intro Z hZ
    have hinj : Set.InjOn (fun p : (Ω → ℕ) × (Ω → ℕ) => p.2)
        (r.filter fun p => p.1 + p.2 = Z : Finset _) := by
      intro p hp q hq hpq
      rw [mem_coe, mem_filter] at hp hq
      have hpq' : p.2 = q.2 := hpq
      have h1 : p.1 = q.1 := by
        funext x
        have e1 := congrFun (hp.2.trans hq.2.symm) x
        have e2 := congrFun hpq' x
        simp only [Pi.add_apply] at e1
        omega
      exact Prod.ext h1 hpq'
    have hmaps : Set.MapsTo (fun p : (Ω → ℕ) × (Ω → ℕ) => p.2)
        (r.filter fun p => p.1 + p.2 = Z : Finset _)
        (Fintype.piFinset fun x => range (lowLevelPart m lev (Sh Z) b x + 1) : Finset _) := by
      intro p hp
      rw [mem_coe, mem_filter] at hp
      rw [mem_coe, Fintype.mem_piFinset]
      intro x
      rw [mem_range]
      show p.2 x < lowLevelPart m lev (Sh Z) b x + 1
      have := hstruct p hp.1 x
      rw [hp.2] at this
      omega
    calc (r.filter fun p => p.1 + p.2 = Z).card
        ≤ (Fintype.piFinset fun x => range (lowLevelPart m lev (Sh Z) b x + 1)).card :=
          card_le_card_of_injOn _ hmaps hinj
      _ = ∏ x, (lowLevelPart m lev (Sh Z) b x + 1) := by
          rw [Fintype.card_piFinset]
          simp only [card_range]
      _ ≤ ∏ x, 2 ^ lowLevelPart m lev (Sh Z) b x :=
          prod_le_prod fun x _ => Nat.succ_le_of_lt Nat.lt_two_pow_self
      _ = 2 ^ n := by rw [prod_pow_eq_pow_sum, hlow Z hZ]
  have hZsub : Zs ⊆ piAntidiag univ (M + t) := by
    intro Z hZ
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hZ
    obtain ⟨_, _, _, _, ht⟩ := hpair p hp
    rw [mem_piAntidiag]
    refine ⟨?_, by simp⟩
    simp only [Pi.add_apply, sum_add_distrib, hWs p.1 ((hrmem p).1 hp).1, ht]
  have hsumZ : ∑ p ∈ r, multinomialWeight μ (M + t) (p.1 + p.2) ≤ 2 ^ n := by
    rw [← sum_fiberwise_of_maps_to (g := fun p : (Ω → ℕ) × (Ω → ℕ) => p.1 + p.2) (t := Zs)
      (fun p hp => mem_image_of_mem _ hp)]
    calc ∑ Z ∈ Zs, ∑ p ∈ r with p.1 + p.2 = Z, multinomialWeight μ (M + t) (p.1 + p.2)
        = ∑ Z ∈ Zs, ((r.filter fun p => p.1 + p.2 = Z).card : ℝ) *
            multinomialWeight μ (M + t) Z := by
          refine sum_congr rfl fun Z _ => ?_
          rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, nsmul_eq_mul]
      _ ≤ ∑ Z ∈ Zs, (2 : ℝ) ^ n * multinomialWeight μ (M + t) Z := by
          refine sum_le_sum fun Z hZ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (multinomialWeight_nonneg hμ0 _ Z)
          exact_mod_cast hfiber Z hZ
      _ = 2 ^ n * ∑ Z ∈ Zs, multinomialWeight μ (M + t) Z := by rw [mul_sum]
      _ ≤ 2 ^ n * ∑ Z ∈ piAntidiag univ (M + t), multinomialWeight μ (M + t) Z := by
          exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hZsub
            fun Z _ _ => multinomialWeight_nonneg hμ0 _ Z) (by positivity)
      _ = 2 ^ n := by rw [sum_multinomialWeight μ hμ1, mul_one]
  have hq0 : 0 ≤ (a / M) ^ t := pow_nonneg (div_nonneg ha (Nat.cast_nonneg _)) t
  calc ∑ W ∈ Ws, multinomialWeight μ M W * ∑ U ∈ UW W, multisetCost a μ U
      = ∑ p ∈ r, multinomialWeight μ M p.1 * multisetCost a μ p.2 := hLHS
    _ ≤ ∑ p ∈ r, (a / M) ^ t * 2 ^ n * multinomialWeight μ (M + t) (p.1 + p.2) :=
        sum_le_sum hterm
    _ = (a / M) ^ t * 2 ^ n * ∑ p ∈ r, multinomialWeight μ (M + t) (p.1 + p.2) := by
        rw [mul_sum]
    _ ≤ (a / M) ^ t * 2 ^ n * 2 ^ n :=
        mul_le_mul_of_nonneg_left hsumZ (mul_nonneg hq0 (by positivity))
    _ = (a / M) ^ t * 4 ^ n := by
        rw [mul_assoc, ← mul_pow]
        norm_num

end Counting

/-! ### Lemma 3.10: summing over the classes of minimum fragments -/

section Profiles

lemma sum_biUnion_le_sum_sum {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    {f : β → ℝ} (hf : ∀ y, 0 ≤ f y) : ∑ y ∈ s.biUnion t, f y ≤ ∑ i ∈ s, ∑ y ∈ t i, f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ y ∈ t a ∩ s.biUnion t, f y := sum_nonneg fun y _ => hf y
    linarith

/-- The sum over `t ∈ [n/2, n]` in the proof of Lemma 3.10 (Park–Pham 2024, p. 1319): for
`0 ≤ q ≤ 1` and a set of `t` with `n ≤ 2t ≤ 2n`, `∑_t q^t 4^n ≤ (8 √q)^n`. (The paper uses
`t ≥ .9 n` and a geometric sum; `t ≥ n/2` and the count `n + 1 ≤ 2^n` suffice.) -/
lemma sum_pow_mul_four_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) (Ts : Finset ℕ)
    (hTs : ∀ t ∈ Ts, t ≤ n ∧ n ≤ 2 * t) : ∑ t ∈ Ts, q ^ t * 4 ^ n ≤ (8 * √q) ^ n := by
  have hz0 : 0 ≤ √q := Real.sqrt_nonneg q
  have hz1 : √q ≤ 1 := Real.sqrt_le_one.mpr hq1
  have hterm : ∀ t ∈ Ts, q ^ t * 4 ^ n ≤ √q ^ n * 4 ^ n := by
    intro t ht
    have : q ^ t = √q ^ (2 * t) := by rw [pow_mul, Real.sq_sqrt hq0]
    rw [this]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz0 hz1 (hTs t ht).2) (by positivity)
  have hcard : (Ts.card : ℝ) ≤ 2 ^ n := by
    have h1 : Ts.card ≤ n + 1 :=
      (card_le_card fun t ht => mem_range.2 (Nat.lt_succ_of_le (hTs t ht).1)).trans
        (card_range _).le
    have h2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast h1.trans h2
  calc ∑ t ∈ Ts, q ^ t * 4 ^ n ≤ ∑ t ∈ Ts, √q ^ n * 4 ^ n := sum_le_sum hterm
    _ = Ts.card * (√q ^ n * 4 ^ n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ n * (√q ^ n * 4 ^ n) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (8 * √q) ^ n := by
        rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow, mul_pow]
        ring

/-- **The sum over partial profiles** in the proof of Lemma 3.10 (Park–Pham 2024, p. 1319). Let
`D` be a finite set of pairs `(b, s_b)` of an index `b ≤ τ` and a partial profile `s` vanishing
above `b`, with nonzero level-`b` entry `s(b) ≠ 0`, every nonzero `s_j ≥ j`, and every
`s_j ≤ B`. Then for `0 ≤ x ≤ 1/12`, `∑_{(b, s) ∈ D} x^{n_b} ≤ 12 x`, uniformly in `τ`, `B` and `D`.

The proof is the paper's: the map `(b, s) ↦ (s_0, …, s_τ)` is injective (since `s_b ≠ 0` and
`s` vanishes above `b`), so the sum is at most `∏_{j ≤ τ} (1 + h_j) - 1 ≤ exp(∑_j h_j) - 1` with
`h_j = ∑_{v ≥ max(1, j)} x^v ≤ 2 x^{max(1, j)}`. Here the lower bound `s_j ≥ j` on nonzero
levels replaces the paper's (20): no rounding of the `s_j` to powers of `100` and no upper
bound `s_j < 2 · 100^j` is needed, since the geometric sums `h_j` do the counting. -/
theorem sum_pow_profileSum_le {x : ℝ} (hx0 : 0 ≤ x) (hx : 12 * x ≤ 1) (τ B : ℕ)
    (D : Finset (ℕ × (ℕ → ℕ)))
    (hD : ∀ p ∈ D, p.1 ≤ τ ∧ p.2 p.1 ≠ 0 ∧ (∀ j, p.1 < j → p.2 j = 0) ∧
      (∀ j, p.2 j = 0 ∨ j ≤ p.2 j) ∧ ∀ j, p.2 j ≤ B) :
    ∑ p ∈ D, x ^ profileSum p.2 p.1 ≤ 12 * x := by
  classical
  set σ : ℕ × (ℕ → ℕ) → Fin (τ + 1) → ℕ := fun p j => p.2 j with hσ
  set A : Fin (τ + 1) → Finset ℕ := fun j => insert 0 (Icc (max 1 (j : ℕ)) B) with hA
  have hinj : Set.InjOn σ D := by
    intro p hp q hq hpq
    obtain ⟨_, hp2, hp3, -, -⟩ := hD p hp
    obtain ⟨_, hq2, hq3, -, -⟩ := hD q hq
    have hpq' : ∀ j : Fin (τ + 1), p.2 j = q.2 j := fun j => congrFun hpq j
    have h2 : p.2 = q.2 := by
      funext j
      by_cases hj : j ≤ τ
      · exact hpq' ⟨j, Nat.lt_succ_of_le hj⟩
      · have hjp : p.1 < j := by
          have := (hD p hp).1
          omega
        have hjq : q.1 < j := by
          have := (hD q hq).1
          omega
        rw [hp3 j hjp, hq3 j hjq]
    have h1 : p.1 = q.1 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact hq2 (by rw [← h2]; exact hp3 _ h)
      · exact hp2 (by rw [h2]; exact hq3 _ h)
    exact Prod.ext h1 h2
  have hpow : ∀ p ∈ D, x ^ profileSum p.2 p.1 = ∏ j, x ^ σ p j := by
    intro p hp
    obtain ⟨hp1, -, hp3, -, -⟩ := hD p hp
    rw [prod_pow_eq_pow_sum]
    congr 1
    unfold profileSum
    have h1 : ((p.1 : ℤ) + 1).toNat = p.1 + 1 := by omega
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => p.2 j) (τ + 1),
      ← sum_range_add_sum_Ico _ (show p.1 + 1 ≤ τ + 1 by omega)]
    rw [sum_eq_zero (s := Ico (p.1 + 1) (τ + 1)) (fun j hj => hp3 j (by rw [mem_Ico] at hj; omega)),
      add_zero]
  have hsub : D.image σ ⊆ (Fintype.piFinset A).erase 0 := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    obtain ⟨hp1, hp2, -, hp4, hp5⟩ := hD p hp
    refine mem_erase.2 ⟨fun h => hp2 ?_, Fintype.mem_piFinset.2 fun j => ?_⟩
    · have := congrFun h ⟨p.1, Nat.lt_succ_of_le hp1⟩
      simpa [hσ] using this
    · simp only [hA, hσ, mem_insert, mem_Icc]
      by_cases h0 : p.2 j = 0
      · exact Or.inl h0
      · refine Or.inr ⟨?_, hp5 j⟩
        rcases hp4 j with h | h
        · exact absurd h h0
        · omega
  have hx1 : x < 1 := by linarith
  have hgeom : ∀ a : ℕ, ∑ v ∈ Icc a B, x ^ v ≤ 2 * x ^ a := by
    intro a
    rw [← Ico_add_one_right_eq_Icc]
    have h := geom_sum_Ico_le_of_lt_one (m := a) (n := B + 1) hx0 hx1
    have h2 : x ^ a / (1 - x) ≤ 2 * x ^ a := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ x ^ a := pow_nonneg hx0 a
      nlinarith
    linarith
  have h0mem : (0 : Fin (τ + 1) → ℕ) ∈ Fintype.piFinset A :=
    Fintype.mem_piFinset.2 fun j => mem_insert_self 0 _
  have hnot : ∀ j : Fin (τ + 1), (0 : ℕ) ∉ Icc (max 1 (j : ℕ)) B := fun j h => by
    rw [mem_Icc] at h
    omega
  have hsumexp : ∑ j : Fin (τ + 1), 2 * x ^ max 1 (j : ℕ) ≤ 6 * x := by
    rw [Fin.sum_univ_eq_sum_range (fun j => 2 * x ^ max 1 j) (τ + 1), sum_range_succ']
    have h1 : ∑ i ∈ range τ, 2 * x ^ max 1 (i + 1) = 2 * x * ∑ i ∈ range τ, x ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show max 1 (i + 1) = i + 1 by omega, pow_succ]
      ring
    have h2 : ∑ i ∈ range τ, x ^ i ≤ 2 := by
      rw [range_eq_Ico]
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := τ) hx0 hx1
      rw [pow_zero] at h
      have : 1 / (1 - x) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    rw [h1]
    simp only [max_eq_left (Nat.zero_le 1), pow_one]
    nlinarith
  calc ∑ p ∈ D, x ^ profileSum p.2 p.1 = ∑ p ∈ D, ∏ j, x ^ σ p j := sum_congr rfl hpow
    _ = ∑ y ∈ D.image σ, ∏ j, x ^ y j := (sum_image (f := fun y => ∏ j, x ^ y j) hinj).symm
    _ ≤ ∑ y ∈ (Fintype.piFinset A).erase 0, ∏ j, x ^ y j :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => prod_nonneg fun _ _ => pow_nonneg hx0 _
    _ = ∑ y ∈ Fintype.piFinset A, ∏ j, x ^ y j - 1 := by
        rw [sum_erase_eq_sub h0mem]
        simp
    _ = ∏ j, ∑ v ∈ A j, x ^ v - 1 := by rw [prod_univ_sum]
    _ = ∏ j : Fin (τ + 1), (1 + ∑ v ∈ Icc (max 1 (j : ℕ)) B, x ^ v) - 1 := by
        congr 1
        refine prod_congr rfl fun j _ => ?_
        simp only [hA]
        rw [sum_insert (hnot j), pow_zero]
    _ ≤ ∏ j : Fin (τ + 1), Real.exp (2 * x ^ max 1 (j : ℕ)) - 1 := by
        gcongr with j
        · have := hgeom (max 1 (j : ℕ))
          have := Real.add_one_le_exp (2 * x ^ max 1 (j : ℕ))
          linarith
    _ = Real.exp (∑ j : Fin (τ + 1), 2 * x ^ max 1 (j : ℕ)) - 1 := by rw [Real.exp_sum]
    _ ≤ Real.exp (6 * x) - 1 := by gcongr
    _ ≤ 12 * x := by
        have h := Real.abs_exp_sub_one_le (x := 6 * x)
          (by rw [abs_of_nonneg (by linarith)]; linarith)
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 6 * x)] at h
        linarith [le_abs_self (Real.exp (6 * x) - 1)]

end Profiles

/-- The partial profile `s_b = (s_j)_{j ≤ b}` of a profile `s`, extended by `0` above `b`. -/
def truncProfile (s : ℕ → ℕ) (b : ℤ) (j : ℕ) : ℕ := if (j : ℤ) ≤ b then s j else 0

section Lemma310

variable {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **Lemma 3.10** of Park–Pham (2024, p. 1317), with explicit constants. Setting: a finite indexed
family `F` of multisets `S_i = m i` over `Ω` with weights `λ_i(x) = 100^{-lev i x}`, levels at
most `τ` on the support of each `S_i`, weight `∑_x S_i(x) λ_i(x) ≥ 100 θ` for every member, and
nonempty levels of size at least their index (`s_j = 0` or `s_j ≥ j`, the role of (20)). For each
member `i` and multiset `W` let `T(i, W)` be a minimum `(S_i, W)`-fragment with index
`b(i, W) ≤ τ` (`exists_isMinMultisetFragment`), and `U(W) = {T(i, W) : i ∈ F}`. Call `W` *bad*
if `∑_x min(S_i(x), W(x)) λ_i(x) < θ` for every member. For probability weights `μ`, `M ≥ 1` and
`a ≥ 0` with `96 √(a / M) ≤ 1`,
`∑_{W bad, |W| = M} P_M(W) ∑_{U ∈ U(W)} ∏_x (a μ(x))^{U(x)} / U(x)! ≤ 96 √(a / M)`.

The paper's statement is the case `a = e N`, `M = K N`, with the bound `J_0^{-c}` for `K ≥ J_0`
and unspecified constants (62)–(63); here the bound is `96 √(e/K)`. The proof follows the paper:
Propositions 3.6–3.8 restrict the classes `(b, s_b, t)` to `b ≥ 0`, `.9 n_b ≤ t ≤ n_b`
(display (64)); `sum_minFragmentClass_le` bounds each class by `(a/M)^t 4^{n_b}`; the classes
are summed by `sum_pow_mul_four_pow_le` and `sum_pow_profileSum_le`. The last step needs a
nonzero level-`b` entry `s(b) ≠ 0` (`IsMinMultisetFragment.levelCount_ne_zero`), which the paper
uses tacitly.

All hypotheses are instantiated in the proof of `multisetMeanBound_of_minFragments`; see
`multisetMeanBound_of_minFragments_example` for a concrete instance. -/
theorem sum_bad_minFragmentCover_le {m lev : ι → Ω → ℕ} {F : Finset ι} {θ : ℝ}
    (hwt : ∀ i ∈ F, 100 * θ ≤ ∑ x, (m i x : ℝ) * lw (lev i x))
    (hleg : ∀ i ∈ F, ∀ j, multisetLevelCount m lev i j = 0 ∨ j ≤ multisetLevelCount m lev i j)
    {τ : ℕ} {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) {M : ℕ} (hM : 0 < M)
    {a : ℝ} (ha : 0 ≤ a) (hq : 96 * √(a / M) ≤ 1)
    (Tf : ι → (Ω → ℕ) → Ω → ℕ) (bf : ι → (Ω → ℕ) → ℤ)
    (hT : ∀ i ∈ F, ∀ W, IsMinMultisetFragment m lev F i W (Tf i W) (bf i W))
    (hbτ : ∀ i ∈ F, ∀ W, bf i W ≤ τ) :
    ∑ W ∈ (piAntidiag univ M).filter
        (fun W => ∀ i ∈ F, ∑ x, ((min (m i x) (W x) : ℕ) : ℝ) * lw (lev i x) < θ),
      multinomialWeight μ M W * ∑ U ∈ F.image (fun i => Tf i W), multisetCost a μ U ≤
        96 * √(a / M) := by
  classical
  set Wb := (piAntidiag univ M).filter
    (fun W => ∀ i ∈ F, ∑ x, ((min (m i x) (W x) : ℕ) : ℝ) * lw (lev i x) < θ) with hWb
  set q := a / M with hqdef
  have hq0 : 0 ≤ q := div_nonneg ha (Nat.cast_nonneg _)
  have hz0 : 0 ≤ √q := Real.sqrt_nonneg _
  have hq1 : q ≤ 1 := Real.sqrt_le_one.mp (by linarith)
  set key : ι → (Ω → ℕ) → ℤ × (ℕ → ℕ) × ℕ := fun i W =>
    (bf i W, truncProfile (multisetLevelCount m lev i) (bf i W), ∑ x, Tf i W x) with hkey
  set Bsz := ∑ i ∈ F, ∑ x, m i x with hBsz
  set KeySet : Finset (ℤ × (ℕ → ℕ) × ℕ) := ((F ×ˢ range (τ + 1)) ×ˢ range (Bsz + 1)).image
    (fun p => ((p.1.2 : ℤ), truncProfile (multisetLevelCount m lev p.1.1) p.1.2, p.2)) with hKS
  have hbadfacts : ∀ W ∈ Wb, ∀ i ∈ F, 0 ≤ bf i W ∧ ∃ i' ∈ F, IsMultisetFeasible m lev
      (multisetLevelCount m lev i) (W + Tf i W) (bf i W) (∑ x, Tf i W x) i' := by
    intro W hW i hi
    exact ⟨(hT i hi W).nonneg_of_bad hwt (mem_filter.1 hW).2, (hT i hi W).2.1.2⟩
  have hlev_le : ∀ i ∈ F, ∀ j, multisetLevelCount m lev i j ≤ Bsz := by
    intro i hi j
    refine le_trans ?_ (single_le_sum (f := fun i => ∑ x, m i x) (fun _ _ => Nat.zero_le _) hi)
    unfold multisetLevelCount
    exact sum_le_sum fun x _ => by split_ifs <;> simp
  have hps_le : ∀ i ∈ F, ∀ b, profileSum (multisetLevelCount m lev i) b ≤ Bsz := by
    intro i hi b
    rw [← sum_lowLevelPart]
    refine le_trans (sum_le_sum fun x _ => ?_)
      (single_le_sum (f := fun i => ∑ x, m i x) (fun _ _ => Nat.zero_le _) hi)
    unfold lowLevelPart
    split_ifs <;> simp
  have hkeymem : ∀ W ∈ Wb, ∀ i ∈ F, key i W ∈ KeySet := by
    intro W hW i hi
    obtain ⟨hb0, i', hi', hf⟩ := hbadfacts W hW i hi
    have ht := (hT i hi W).sum_le_profileSum hi' hf
    refine mem_image.2 ⟨((i, (bf i W).toNat), ∑ x, Tf i W x), ?_, ?_⟩
    · simp only [mem_product, mem_range]
      refine ⟨⟨hi, ?_⟩, ?_⟩
      · have := hbτ i hi W
        omega
      · have := hps_le i hi (bf i W)
        omega
    · simp only [hkey, Int.toNat_of_nonneg hb0]
  set UWk : ℤ × (ℕ → ℕ) × ℕ → (Ω → ℕ) → Finset (Ω → ℕ) :=
    fun k W => (F.filter fun i => key i W = k).image fun i => Tf i W with hUWk
  have hstep1 : ∀ W ∈ Wb, ∑ U ∈ F.image (fun i => Tf i W), multisetCost a μ U ≤
      ∑ k ∈ KeySet, ∑ U ∈ UWk k W, multisetCost a μ U := by
    intro W hW
    have hsub : F.image (fun i => Tf i W) ⊆ KeySet.biUnion fun k => UWk k W := by
      intro U hU
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hU
      exact mem_biUnion.2 ⟨key i W, hkeymem W hW i hi,
        mem_image.2 ⟨i, mem_filter.2 ⟨hi, rfl⟩, rfl⟩⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub fun U _ _ => multisetCost_nonneg ha hμ0 U).trans
      (sum_biUnion_le_sum_sum _ _ fun U => multisetCost_nonneg ha hμ0 U)
  set realized : ℤ × (ℕ → ℕ) × ℕ → Prop := fun k => ∃ W ∈ Wb, ∃ i ∈ F, key i W = k
    with hrealized
  have hstep3 : ∀ k ∈ KeySet, ∑ W ∈ Wb, multinomialWeight μ M W *
      ∑ U ∈ UWk k W, multisetCost a μ U ≤
        if realized k then q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1 else 0 := by
    intro k _
    split_ifs with hk
    · refine sum_minFragmentClass_le hμ0 hμ1 hM ha Tf bf hT Wb
        (fun W hW => (mem_piAntidiag.1 (mem_filter.1 hW).1).1) k.1 k.2.1 k.2.2
        (fun W => F.filter fun i => key i W = k) ?_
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
      rw [this, sum_empty, mul_zero]
  set Kr := KeySet.filter realized with hKr
  have hmain : ∑ W ∈ Wb, multinomialWeight μ M W *
      ∑ U ∈ F.image (fun i => Tf i W), multisetCost a μ U ≤
        ∑ k ∈ Kr, q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1 := by
    calc ∑ W ∈ Wb, multinomialWeight μ M W * ∑ U ∈ F.image (fun i => Tf i W), multisetCost a μ U
        ≤ ∑ W ∈ Wb, multinomialWeight μ M W *
            ∑ k ∈ KeySet, ∑ U ∈ UWk k W, multisetCost a μ U :=
          sum_le_sum fun W hW =>
            mul_le_mul_of_nonneg_left (hstep1 W hW) (multinomialWeight_nonneg hμ0 M W)
      _ = ∑ W ∈ Wb, ∑ k ∈ KeySet, multinomialWeight μ M W *
            ∑ U ∈ UWk k W, multisetCost a μ U := sum_congr rfl fun W _ => mul_sum _ _ _
      _ = ∑ k ∈ KeySet, ∑ W ∈ Wb, multinomialWeight μ M W *
            ∑ U ∈ UWk k W, multisetCost a μ U := sum_comm
      _ ≤ ∑ k ∈ KeySet, if realized k then q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1 else 0 :=
          sum_le_sum hstep3
      _ = ∑ k ∈ Kr, q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1 := by rw [hKr, sum_filter]
  -- the realized classes
  have hreal : ∀ k ∈ Kr, 0 ≤ k.1 ∧ k.1.toNat ≤ τ ∧ k.2.1 k.1.toNat ≠ 0 ∧
      (∀ j, k.1.toNat < j → k.2.1 j = 0) ∧ (∀ j, k.2.1 j = 0 ∨ j ≤ k.2.1 j) ∧
      (∀ j, k.2.1 j ≤ Bsz) ∧ k.2.2 ≤ profileSum k.2.1 k.1 ∧ profileSum k.2.1 k.1 ≤ 2 * k.2.2 := by
    intro k hk
    obtain ⟨W, hW, i, hi, rfl⟩ := (mem_filter.1 hk).2
    obtain ⟨hb0, i', hi', hf⟩ := hbadfacts W hW i hi
    have hps : profileSum (truncProfile (multisetLevelCount m lev i) (bf i W)) (bf i W) =
        profileSum (multisetLevelCount m lev i) (bf i W) :=
      profileSum_congr fun j hj => by simp [truncProfile, hj]
    have ht := (hT i hi W).sum_le_profileSum hi' hf
    have h9 := (hT i hi W).nine_tenths_le hi' hf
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
      · exact hleg i hi j
      · exact Or.inl rfl
    · unfold truncProfile
      split_ifs
      · exact hlev_le i hi j
      · exact Nat.zero_le _
    · rw [hps]
      have hn0 : (0 : ℝ) ≤ (profileSum (multisetLevelCount m lev i) (bf i W) : ℝ) :=
        Nat.cast_nonneg _
      have : (profileSum (multisetLevelCount m lev i) (bf i W) : ℝ) ≤
          2 * ((∑ x, Tf i W x : ℕ) : ℝ) := by nlinarith
      exact_mod_cast this
  set π : ℤ × (ℕ → ℕ) × ℕ → ℕ × (ℕ → ℕ) := fun k => (k.1.toNat, k.2.1) with hπ
  set D := Kr.image π with hD
  have hfib : ∀ p ∈ D, ∑ k ∈ Kr with π k = p, q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1 ≤
      (8 * √q) ^ profileSum p.2 p.1 := by
    intro p _
    have hfk : ∀ k ∈ Kr.filter (fun k => π k = p), k.1 = (p.1 : ℤ) ∧ k.2.1 = p.2 := by
      intro k hk
      obtain ⟨hkr, hkp⟩ := mem_filter.1 hk
      have h0 := (hreal k hkr).1
      rw [← hkp]
      exact ⟨(Int.toNat_of_nonneg h0).symm, rfl⟩
    have hcongr : ∑ k ∈ Kr with π k = p, q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1 =
        ∑ k ∈ Kr with π k = p, q ^ k.2.2 * 4 ^ profileSum p.2 p.1 :=
      sum_congr rfl fun k hk => by rw [(hfk k hk).1, (hfk k hk).2]
    have hinj : Set.InjOn (fun k : ℤ × (ℕ → ℕ) × ℕ => k.2.2)
        (Kr.filter (fun k => π k = p) : Finset _) := by
      intro k hk k' hk' hkk'
      have e := hfk k hk
      have e' := hfk k' hk'
      exact Prod.ext (e.1.trans e'.1.symm) (Prod.ext (e.2.trans e'.2.symm) hkk')
    rw [hcongr, ← sum_image (f := fun t => q ^ t * 4 ^ profileSum p.2 p.1) hinj]
    refine sum_pow_mul_four_pow_le hq0 hq1 _ _ fun t ht => ?_
    obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
    have hr := hreal k (mem_filter.1 hk).1
    have e := hfk k hk
    rw [e.1, e.2] at hr
    exact ⟨hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩
  have hDprop : ∀ p ∈ D, p.1 ≤ τ ∧ p.2 p.1 ≠ 0 ∧ (∀ j, p.1 < j → p.2 j = 0) ∧
      (∀ j, p.2 j = 0 ∨ j ≤ p.2 j) ∧ ∀ j, p.2 j ≤ Bsz := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hp
    obtain ⟨_, h1, h2, h3, h4, h5, -, -⟩ := hreal k hk
    exact ⟨h1, h2, h3, h4, h5⟩
  have hx0 : 0 ≤ 8 * √q := by positivity
  have hx : 12 * (8 * √q) ≤ 1 := by linarith
  calc ∑ W ∈ Wb, multinomialWeight μ M W * ∑ U ∈ F.image (fun i => Tf i W), multisetCost a μ U
      ≤ ∑ k ∈ Kr, q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1 := hmain
    _ = ∑ p ∈ D, ∑ k ∈ Kr with π k = p, q ^ k.2.2 * 4 ^ profileSum k.2.1 k.1 :=
        (sum_fiberwise_of_maps_to (fun k hk => mem_image_of_mem π hk) _).symm
    _ ≤ ∑ p ∈ D, (8 * √q) ^ profileSum p.2 p.1 := sum_le_sum hfib
    _ ≤ 12 * (8 * √q) := sum_pow_profileSum_le hx0 hx τ Bsz D hDprop
    _ = 96 * √(a / M) := by rw [hqdef]; ring

end Lemma310

/-! ### The processing steps (Observations 2.1–2.2 for multisets) -/

section Processing

lemma lw_eq_pow (j : ℕ) : lw j = (1 / 100 : ℝ) ^ j := by
  unfold lw
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

lemma lw_succ (j : ℕ) : lw (j + 1) = lw j / 100 := by
  rw [lw_eq_pow, lw_eq_pow, pow_succ]
  ring

lemma exists_lw_le {c : ℝ} (hc : 0 < c) : ∃ j : ℕ, lw j ≤ c := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (1 / 100 : ℝ) < 1)
  exact ⟨j, by rw [lw_eq_pow]; exact hj.le⟩

open Classical in
/-- The level `j` of a weight `c ∈ (0, 1]`: the least `j` with `100^{-j} ≤ c`, so that
`c / 100 < 100^{-j} ≤ c` (Park–Pham 2024, Observation 2.1, p. 1301: the weights in
`[100^{-j}, 100^{-j+1})` are replaced by `100^{-j}`). It is `0` for `c ≤ 0`. -/
noncomputable def weightLevel (c : ℝ) : ℕ :=
  if h : 0 < c then Nat.find (exists_lw_le h) else 0

lemma lw_weightLevel_le {c : ℝ} (hc : 0 < c) : lw (weightLevel c) ≤ c := by
  classical
  unfold weightLevel
  simp only [hc, ↓reduceDIte]
  exact Nat.find_spec (exists_lw_le hc)

lemma div_le_lw_weightLevel {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : c / 100 ≤ lw (weightLevel c) := by
  classical
  unfold weightLevel
  simp only [hc, ↓reduceDIte]
  rcases h : Nat.find (exists_lw_le hc) with _ | j
  · rw [show lw 0 = 1 by simp [lw]]
    linarith
  · have hmin := Nat.find_min (exists_lw_le hc) (show j < Nat.find (exists_lw_le hc) by omega)
    push Not at hmin
    rw [lw_succ]
    linarith

/-- `400 (j - 1) ≤ 50^j`, used for the weight lost when the light levels are removed. -/
lemma four_hundred_mul_sub_one_le_pow (j : ℕ) : 400 * (j - 1) ≤ 50 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    rcases Nat.lt_or_ge j 2 with h | h
    · interval_cases j <;> norm_num
    · have h2 : 400 * j ≤ 400 * (j - 1) * 50 := by omega
      calc 400 * (j + 1 - 1) = 400 * j := by omega
        _ ≤ 400 * (j - 1) * 50 := h2
        _ ≤ 50 ^ j * 50 := Nat.mul_le_mul_right 50 ih

/-- A level `j` holding `c < j` elements carries weight `c 100^{-j} ≤ 2^{-j} / 400`. -/
lemma natCast_mul_lw_le {c j : ℕ} (h : c < j) : (c : ℝ) * lw j ≤ (1 / 2 : ℝ) ^ j / 400 := by
  have h1 : (400 : ℝ) * c ≤ 50 ^ j := by
    have := four_hundred_mul_sub_one_le_pow j
    have h2 : c ≤ j - 1 := by omega
    exact_mod_cast (Nat.mul_le_mul_left 400 h2).trans this
  rw [lw_eq_pow]
  have h3 : (1 / 2 : ℝ) ^ j = 50 ^ j * (1 / 100) ^ j := by
    rw [← mul_pow]
    norm_num
  rw [h3]
  have : (0 : ℝ) ≤ (1 / 100) ^ j := by positivity
  nlinarith

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

omit [DecidableEq Ω] in
lemma sum_eq_sum_range_level (levl : Ω → ℕ) (R : ℕ) (hR : ∀ x, levl x < R) (g : Ω → ℝ) :
    ∑ x, g x = ∑ j ∈ range R, ∑ x, if levl x = j then g x else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq]
  simp [hR x]

omit [DecidableEq Ω] in
/-- **The processing steps** of the proof of Theorem 3.3 (Park–Pham 2024, p. 1313, after
Observations 2.1 and 2.2, pp. 1301–1302), in the form used here. For a finite family `F` of
multisets over `Ω` with weights `λ_S ≥ 0` and `∑_x S(x) λ_S(x) ≥ 1` (display (46)), there are
sub-multisets `S' = m S ≤ S` and levels `lev S x` with
* `100^{-lev S x} ≤ λ_S(x)` whenever `S'(x) > 0` (the weights only decrease);
* `∑_x S'(x) 100^{-lev S x} ≥ 1/200` (the paper: `≥ 100^{-3}`);
* every level `j` of `S'` is empty or holds at least `j` elements (in place of (20)–(21));
* a common bound `τ` on the levels of the supports.

Construction: weights are capped at `1` and rounded down to `100^{-j}` (Observation 2.1), which
keeps a `1/100` fraction of the weight; then each level `j` with fewer than `j` elements is
removed, which costs at most `∑_j 2^{-j} / 400 ≤ 1/200`. The paper's further steps (greedy removal
to `λ_S(S) < 2`, the lower bound `100^j / (100^4 (j+1)^2)` and rounding the `s_j` to powers of
`100`) serve its count of partial profiles, which the geometric sums of
`sum_pow_profileSum_le` replace. (Rounding `s_j` down to a power of `100` after the lower bound
is imposed, as the paper does, can break that lower bound; the steps here avoid the issue.) -/
theorem exists_levelReduction (F : Finset (Ω → ℕ)) (lam : (Ω → ℕ) → Ω → ℝ≥0)
    (hlam : ∀ S ∈ F, 1 ≤ ∑ x, (S x : ℝ≥0) * lam S x) :
    ∃ (m lev : (Ω → ℕ) → Ω → ℕ) (τ : ℕ),
      (∀ S ∈ F, ∀ x, m S x ≤ S x) ∧
      (∀ S ∈ F, ∀ x, 0 < m S x → lw (lev S x) ≤ lam S x) ∧
      (∀ S ∈ F, 1 / 200 ≤ ∑ x, (m S x : ℝ) * lw (lev S x)) ∧
      (∀ S ∈ F, ∀ j, multisetLevelCount m lev S j = 0 ∨ j ≤ multisetLevelCount m lev S j) ∧
      (∀ S ∈ F, ∀ x, 0 < m S x → lev S x ≤ τ) := by
  classical
  set lev : (Ω → ℕ) → Ω → ℕ := fun S x => weightLevel (min (lam S x : ℝ) 1) with hlev
  set m₀ : (Ω → ℕ) → Ω → ℕ := fun S x => if 0 < (lam S x : ℝ) then S x else 0 with hm₀
  set c : (Ω → ℕ) → ℕ → ℕ := fun S j => multisetLevelCount m₀ lev S j with hc
  set m : (Ω → ℕ) → Ω → ℕ := fun S x => if lev S x ≤ c S (lev S x) then m₀ S x else 0 with hm
  refine ⟨m, lev, F.sup fun S => univ.sup (lev S), fun S _ x => ?_, fun S _ x hx => ?_,
    fun S hS => ?_, fun S _ j => ?_, fun S hS x _ => ?_⟩
  · simp only [hm, hm₀]
    split_ifs <;> simp
  · have h1 : 0 < m₀ S x := by
      simp only [hm] at hx
      split_ifs at hx
      · exact hx
      · omega
    have h2 : 0 < (lam S x : ℝ) := by
      simp only [hm₀] at h1
      split_ifs at h1 with h
      · exact h
      · omega
    have := lw_weightLevel_le (lt_min h2 one_pos)
    exact this.trans (min_le_left _ _)
  · -- the weight after rounding
    have hS1 : (1 : ℝ) ≤ ∑ x, (S x : ℝ) * (lam S x : ℝ) := by
      have := hlam S hS
      have h' := NNReal.coe_le_coe.2 this
      push_cast at h'
      exact h'
    have hcap : (1 : ℝ) ≤ ∑ x, (S x : ℝ) * min (lam S x : ℝ) 1 := by
      by_cases hbig : ∃ x, 0 < S x ∧ 1 ≤ (lam S x : ℝ)
      · obtain ⟨x, hx0, hx1⟩ := hbig
        have h1 : (S x : ℝ) * min (lam S x : ℝ) 1 ≤ ∑ y, (S y : ℝ) * min (lam S y : ℝ) 1 :=
          single_le_sum (f := fun y => (S y : ℝ) * min (lam S y : ℝ) 1)
            (fun y _ => mul_nonneg (Nat.cast_nonneg _) (le_min (NNReal.coe_nonneg _) zero_le_one))
            (mem_univ x)
        rw [min_eq_right hx1, mul_one] at h1
        have : (1 : ℝ) ≤ S x := by exact_mod_cast hx0
        linarith
      · push Not at hbig
        refine hS1.trans_eq (sum_congr rfl fun x _ => ?_)
        rcases Nat.eq_zero_or_pos (S x) with h0 | hpos
        · simp [h0]
        · rw [min_eq_left (hbig x hpos).le]
    have hW0 : (1 / 100 : ℝ) ≤ ∑ x, (m₀ S x : ℝ) * lw (lev S x) := by
      have : ∑ x, (S x : ℝ) * min (lam S x : ℝ) 1 / 100 ≤ ∑ x, (m₀ S x : ℝ) * lw (lev S x) := by
        refine sum_le_sum fun x _ => ?_
        simp only [hm₀, hlev]
        by_cases hpos : 0 < (lam S x : ℝ)
        · simp only [hpos, ↓reduceIte]
          have := div_le_lw_weightLevel (lt_min hpos one_pos) (min_le_right _ _)
          have h0 : (0 : ℝ) ≤ S x := Nat.cast_nonneg _
          nlinarith
        · have h0 : (lam S x : ℝ) = 0 := le_antisymm (not_lt.1 hpos) (NNReal.coe_nonneg _)
          simp [h0]
      rw [← sum_div] at this
      linarith
    set R := univ.sup (lev S) + 1 with hR
    have hRlt : ∀ x, lev S x < R := fun x => Nat.lt_succ_of_le (le_sup (mem_univ x))
    have hloss : ∑ x, (m₀ S x : ℝ) * lw (lev S x) - ∑ x, (m S x : ℝ) * lw (lev S x) ≤ 1 / 200 := by
      rw [← sum_sub_distrib, sum_eq_sum_range_level (lev S) R hRlt]
      have hj : ∀ j ∈ range R, ∑ x, (if lev S x = j then
          (m₀ S x : ℝ) * lw (lev S x) - (m S x : ℝ) * lw (lev S x) else 0) =
          if j ≤ c S j then 0 else (c S j : ℝ) * lw j := by
        intro j _
        by_cases hjc : j ≤ c S j
        · simp only [hjc, ↓reduceIte]
          refine sum_eq_zero fun x _ => ?_
          split_ifs with h
          · simp only [hm, h, hjc, ↓reduceIte, sub_self]
          · rfl
        · simp only [hjc, ↓reduceIte]
          simp only [hc, multisetLevelCount]
          push_cast
          rw [sum_mul]
          refine sum_congr rfl fun x _ => ?_
          by_cases h : lev S x = j
          · simp only [hm, h, hjc, ↓reduceIte]
            simp
          · simp [h]
      rw [sum_congr rfl hj]
      calc ∑ j ∈ range R, (if j ≤ c S j then 0 else (c S j : ℝ) * lw j)
          ≤ ∑ j ∈ range R, (1 / 2 : ℝ) ^ j / 400 := by
            refine sum_le_sum fun j _ => ?_
            split_ifs with hjc
            · positivity
            · exact natCast_mul_lw_le (by omega)
        _ = (∑ j ∈ range R, (1 / 2 : ℝ) ^ j) / 400 := by rw [sum_div]
        _ ≤ 2 / 400 := by
            gcongr
            rw [range_eq_Ico]
            have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := R) (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num)
            norm_num at h ⊢
            linarith
        _ = 1 / 200 := by norm_num
    linarith
  · -- the levels: each level is emptied or keeps at least `j` elements
    by_cases hjc : j ≤ c S j
    · right
      have : multisetLevelCount m lev S j = c S j := by
        simp only [hc, multisetLevelCount]
        refine sum_congr rfl fun x _ => ?_
        by_cases h : lev S x = j
        · simp only [hm, h, hjc, ↓reduceIte]
        · simp [h]
      rw [this]
      exact hjc
    · left
      simp only [multisetLevelCount]
      refine sum_eq_zero fun x _ => ?_
      by_cases h : lev S x = j
      · simp only [hm, h, hjc, ↓reduceIte]
      · simp [h]
  · exact (le_sup (f := lev S) (mem_univ x)).trans (le_sup (f := fun S => univ.sup (lev S)) hS)

end Processing

/-! ### Theorem 3.3 by the paper's route -/

section Theorem33

/-- **Theorem 3.3** of Park–Pham (2024, p. 1312) **by the paper's own route** (Section 3.3,
pp. 1313–1319): the processing steps (`exists_levelReduction`), minimum fragments
(Definitions 3.4–3.5), Propositions 3.6–3.9 and Lemma 3.10 (`sum_bad_minFragmentCover_le`). For
every cost multiplier `A ≥ 0` and every `K ≥ 1` with `10^6 A ≤ K`, the conclusion (47) holds with
the constant `1/40000` in place of `10^{-11}`: for probability weights `μ` on a finite set,
`N ≥ 1` and a finite family `F` of multisets with weights `λ_S`, `∑_x S(x) λ_S(x) ≥ 1`, and no
cover of cost `∑_G ∏_x (A N μ(x))^{G(x)} / G(x)! ≤ 1/2`, the multinomial multiset `W̃` of `K N`
draws has `E sup_{S ∈ F} ∑_x W̃(x) λ_S(x) ≥ 1/40000`.

Proof: if `W` is bad (`∑_x min(S'(x), W(x)) λ'_S(x) < 1/20000` for every processed member), the
minimum fragments `U(W) = {T(S, W)}` form a cover, so cost more than `1/2`; Lemma 3.10 bounds
the total over bad `W` by `96 √(A/K) ≤ 0.096`, so `P(W bad) ≤ 0.192`, and a good `W` has
`sup_S ∑_x W(x) λ_S(x) ≥ 1/20000`. The companion `multisetMeanBound_quarter` (another route) has
the better constants `1/4` and `128 A ≤ K`. -/
theorem multisetMeanBound_of_minFragments {A : ℝ} (hA : 0 ≤ A) {K : ℕ} (hK : 0 < K)
    (hAK : 10 ^ 6 * A ≤ K) : MultisetMeanBound A K (1 / 40000) := by
  intro Ω _ _ μ hμ0 hμ1 N hN F lam hlam hns
  classical
  obtain ⟨m, lev, τ, hm, hmlam, hwt, hleg, hτ⟩ := exists_levelReduction F lam hlam
  set θ : ℝ := 1 / 20000 with hθ
  have hwt' : ∀ i ∈ F, 100 * θ ≤ ∑ x, (m i x : ℝ) * lw (lev i x) := fun i hi => by
    have := hwt i hi
    rw [hθ]
    linarith
  have hex : ∀ i : Ω → ℕ, ∀ W : Ω → ℕ, ∃ T : Ω → ℕ, ∃ b : ℤ,
      i ∈ F → IsMinMultisetFragment m lev F i W T b ∧ b ≤ τ := by
    intro i W
    by_cases hi : i ∈ F
    · obtain ⟨T, b, h1, h2⟩ := exists_isMinMultisetFragment hi W (hτ i hi)
      exact ⟨T, b, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose Tf bf hTf using hex
  set M := K * N with hMdef
  have hM : 0 < M := Nat.mul_pos hK hN
  set a := A * N with ha
  have ha0 : 0 ≤ a := mul_nonneg hA (Nat.cast_nonneg _)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have haM : a / M = A / K := by
    rw [ha, hMdef]
    push_cast
    field_simp
  have hAK' : A / K ≤ 1 / 10 ^ 6 := by
    rw [div_le_div_iff₀ hKpos (by norm_num)]
    linarith
  have hsq : √(A / K) ≤ 1 / 1000 := by
    rw [show (1 / 1000 : ℝ) = √(1 / 10 ^ 6) by
      rw [show (1 / 10 ^ 6 : ℝ) = (1 / 1000) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hAK'
  have hq : 96 * √(a / M) ≤ 1 := by
    rw [haM]
    linarith
  have h310 := sum_bad_minFragmentCover_le hwt' hleg hμ0 hμ1 hM ha0 hq Tf bf
    (fun i hi W => (hTf i W hi).1) (fun i hi W => (hTf i W hi).2)
  set bad : (Ω → ℕ) → Prop :=
    fun W => ∀ i ∈ F, ∑ x, ((min (m i x) (W x) : ℕ) : ℝ) * lw (lev i x) < θ with hbad
  -- the fragment covers of bad `W` cost more than `1/2`
  have hcost : ∀ W, 1 / 2 < ∑ U ∈ F.image (fun i => Tf i W), multisetCost a μ U := by
    intro W
    by_contra hle
    push Not at hle
    refine hns ⟨F.image (fun i => Tf i W), fun r hr => ⟨Tf r W, mem_image_of_mem _ hr,
      fun x => ?_⟩, by rw [ha]; exact hle⟩
    show Tf r W x ≤ r x
    have h1 := ((hTf r W hr).1.2.1.1) x
    have h2 := hm r hr x
    omega
  set P : (Ω → ℕ) → ℝ := multinomialWeight μ M with hP
  have hP0 : ∀ W, 0 ≤ P W := multinomialWeight_nonneg hμ0 M
  have hbadP : ∑ W ∈ (piAntidiag univ M).filter bad, P W ≤ 192 / 1000 := by
    have h1 : ∑ W ∈ (piAntidiag univ M).filter bad, P W * (1 / 2) ≤
        ∑ W ∈ (piAntidiag univ M).filter bad,
          P W * ∑ U ∈ F.image (fun i => Tf i W), multisetCost a μ U :=
      sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (hcost W).le (hP0 W)
    rw [← sum_mul] at h1
    have h2 : 96 * √(a / M) ≤ 96 / 1000 := by rw [haM]; linarith
    have := h1.trans (h310.trans h2)
    linarith
  have hgood : ∀ W, ¬ bad W → θ ≤ (multisetFamSup F lam W : ℝ) := by
    intro W hW
    simp only [hbad, not_forall, not_lt, exists_prop] at hW
    obtain ⟨i, hi, hθi⟩ := hW
    refine hθi.trans ?_
    have hle : ∑ x, ((min (m i x) (W x) : ℕ) : ℝ) * lw (lev i x) ≤
        ∑ x, (W x : ℝ) * (lam i x : ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rcases Nat.eq_zero_or_pos (m i x) with h0 | hpos
      · simp only [h0, Nat.zero_min, Nat.cast_zero, zero_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
      · have h1 := hmlam i hi x hpos
        have h2 : ((min (m i x) (W x) : ℕ) : ℝ) ≤ W x := by exact_mod_cast min_le_right _ _
        have h3 := lw_pos (lev i x)
        have h4 : (0 : ℝ) ≤ ((min (m i x) (W x) : ℕ) : ℝ) := Nat.cast_nonneg _
        have h5 : (0 : ℝ) ≤ W x := Nat.cast_nonneg _
        nlinarith
    refine hle.trans ?_
    have := le_sup (f := fun S => ∑ x, (W x : ℝ≥0) * lam S x) hi
    have h' := NNReal.coe_le_coe.2 this
    push_cast at h'
    exact h'
  have htot := sum_multinomialWeight μ hμ1 M
  rw [← sum_filter_add_sum_filter_not (piAntidiag univ M) bad] at htot
  calc (1 / 40000 : ℝ) ≤ θ * (1 - 192 / 1000) := by rw [hθ]; norm_num
    _ ≤ θ * ∑ W ∈ (piAntidiag univ M).filter (fun W => ¬ bad W), P W := by
        gcongr
        rw [hP]
        linarith
    _ = ∑ W ∈ (piAntidiag univ M).filter (fun W => ¬ bad W), P W * θ := by
        rw [mul_sum]
        exact sum_congr rfl fun W _ => mul_comm _ _
    _ ≤ ∑ W ∈ (piAntidiag univ M).filter (fun W => ¬ bad W),
          P W * (multisetFamSup F lam W : ℝ) :=
        sum_le_sum fun W hW => mul_le_mul_of_nonneg_left (hgood W (mem_filter.1 hW).2) (hP0 W)
    _ ≤ ∑ W ∈ piAntidiag univ M, P W * (multisetFamSup F lam W : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun W _ _ =>
          mul_nonneg (hP0 W) (NNReal.coe_nonneg _)

/-- **Theorem 3.3** of Park–Pham (2024, p. 1312) as stated (cost `e N μ`, constant `10^{-11}`),
by the paper's own route, with `K = 3 · 10^6`. -/
theorem multisetMeanBound_exp_of_minFragments :
    MultisetMeanBound (Real.exp 1) 3000000 ((10 : ℝ) ^ (-11 : ℤ)) := by
  refine (multisetMeanBound_of_minFragments (Real.exp_pos 1).le (by norm_num) ?_).mono
    (by norm_num)
  have := Real.exp_one_lt_d9
  push_cast
  linarith

/-- **Theorem 3.1** of Park–Pham (2024, p. 1308) for the full family (34), by the paper's own
route (Theorem 3.3 via Lemma 3.10, then (48)–(51)), for every cost multiplier `A ≥ 0` and every
`L > 40000 (⌈10^6 A⌉ + 1)`. The constant is far larger than that of the companion route
(`multisetFamilyCoverCostBound_of_lt`, `L > 4 (⌈128 A⌉ + 1)`). -/
theorem multisetFamilyCoverCostBound_of_minFragments {A L : ℝ} (hA : 0 ≤ A)
    (hL : 40000 * ((⌈10 ^ 6 * A⌉₊ + 1 : ℕ) : ℝ) < L) : MultisetFamilyCoverCostBound A L := by
  refine multisetFamilyCoverCostBound_of_multisetMeanBound (K := ⌈10 ^ 6 * A⌉₊ + 1)
    (c₀ := 1 / 40000) (Nat.succ_pos _) (by norm_num) ?_
    (multisetMeanBound_of_minFragments hA (Nat.succ_pos _) ?_)
  · rw [div_div_eq_mul_div, div_one]
    linarith
  · push_cast
    linarith [Nat.le_ceil (10 ^ 6 * A)]

/-- **Theorem 3.1** of Park–Pham (2024, p. 1308) as stated (cost `e N μ`), for the full family
(34), by the paper's own route, with every `L > 1.2 · 10^{11}`. -/
theorem multisetFamilyCoverBound_of_minFragments {L : ℝ} (hL : 120000000000 < L) :
    MultisetFamilyCoverBound L := by
  refine multisetFamilyCoverCostBound_of_multisetMeanBound (K := 3000000) (c₀ := 1 / 40000)
    (by norm_num) (by norm_num) ?_
    (multisetMeanBound_of_minFragments (Real.exp_pos 1).le (by norm_num) ?_)
  · norm_num
    linarith
  · have := Real.exp_one_lt_d9
    push_cast
    linarith

end Theorem33

/-! ### Non-vacuity -/

section Examples

/-- Non-vacuity of Propositions 3.6–3.9 (`IsMinMultisetFragment.eq_lowLevelPart_sub`,
`nine_tenths_le`, `nonneg_of_bad`, `lt_of_pos`): for the one-member family `S = δ` on a one-point
set (level `0`, weight `1`) and `W = 0` (bad for `θ = 1/100`), a minimum fragment exists, its
index is `b ≥ 0`, some member is `(W + T, b, s_b, |T|)`-feasible, and `T = S \ W = δ`. -/
theorem minMultisetFragment_example :
    ∃ T : Unit → ℕ, ∃ b : ℤ,
      IsMinMultisetFragment (fun (_ : Unit) (_ : Unit) => 1) (fun _ _ => 0) {()} () 0 T b ∧
      0 ≤ b ∧
      (∃ i' ∈ ({()} : Finset Unit), IsMultisetFeasible (fun (_ : Unit) (_ : Unit) => 1)
        (fun _ _ => 0) (multisetLevelCount (fun (_ : Unit) (_ : Unit) => 1) (fun _ _ => 0) ())
        (0 + T) b (∑ x, T x) i') ∧
      T () = 1 := by
  obtain ⟨T, b, hT, -⟩ := exists_isMinMultisetFragment (m := fun (_ : Unit) (_ : Unit) => 1)
    (lev := fun _ _ => 0) (F := {()}) (mem_singleton_self ()) 0 (τ := 0) (fun _ _ => le_rfl)
  have hb : 0 ≤ b := hT.nonneg_of_bad (θ := 1 / 100)
    (fun i' _ => by simp [lw]) (fun i' _ => by simp)
  obtain ⟨_, i', hi', hf⟩ := hT.2.1
  refine ⟨T, b, hT, hb, ⟨i', hi', hf⟩, ?_⟩
  have h := hT.eq_lowLevelPart_sub hi' hf ()
  simpa [lowLevelPart, hb] using h

/-- Non-vacuity of `multisetMeanBound_of_minFragments` (Theorem 3.3 by the paper's route): on a
one-point set with `μ = 1`, `A = 1`, `N = 1` and `K = 10^6`, the family `{δ}` with `λ ≡ 1`
satisfies (46) and has no cover of cost at most `1/2`, so the conclusion applies. -/
theorem multisetMeanBound_of_minFragments_example :
    (1 : ℝ) / 40000 ≤ ∑ s ∈ piAntidiag univ (1000000 * 1),
      multinomialWeight (fun _ : Unit => (1 : ℝ)) (1000000 * 1) s *
        (multisetFamSup {fun _ => 1} (fun _ _ => 1) s : ℝ) :=
  multisetMeanBound_of_minFragments (A := 1) (by norm_num) (K := 1000000) (by norm_num)
    (by norm_num) Unit (fun _ => 1) (fun _ => zero_le_one) (by simp) 1 one_pos {fun _ => 1}
    (fun _ _ => 1) (fun S hS => by rw [mem_singleton.1 hS]; simp)
    (by simpa using not_isMultisetSmall_single_unit)

end Examples

end EmpiricalProcess.SelectorProcess
