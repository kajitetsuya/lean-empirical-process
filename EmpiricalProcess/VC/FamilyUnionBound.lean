/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.UnionLowerBound

/-!
# Unions and intersections of members of several VC-classes, with explicit constants

Let `C j`, `j ∈ ι`, be `m` classes of subsets of `α` (`ι` finite, `m = |ι|`), with `C j`
shattering no set of more than `V j` points. The classes `familyUnion C` and `familyInter C`
consist of all unions `⋃ j, A j` and all intersections `⋂ j, A j` with `A j ∈ C j`.

## Main results

With `W = ∑ j, V j`, `V̄ = W / m`, natural logarithms and the constants
`c₁ = e / ((e - 1) log 2) ≈ 2.28231` (`vcFamilyConstOne`) and `c₂ = e / log 2 ≈ 3.92165`
(`vcFamilyConstTwo`):

* `card_le_of_shatters_family`: if every member of a class `E` is obtained from members
  `A j ∈ C j` by a fixed pointwise Boolean operation, then every set shattered by `E` has at most
  `c₁ ∑ j, V j log (c₂ W / V j)` points;
* `card_le_of_shatters_family_log`: the same quantity is at most
  `c₁ W log (c₂ m) = c₁ m V̄ log (c₂ m)`;
* `card_le_of_shatters_family_ent`: the refined bound `c₁ m V̄ log (c₂ m) − Ent(V) / V̄`, where
  `Ent(V) = m⁻¹ ∑ j, V j log V j − V̄ log V̄` (`vcFamilyEnt`) is the entropy of `V` under the
  uniform distribution on `ι`;
* `vcDim_familyUnion_le`, `vcDim_familyInter_le`: the VC-dimension forms for unions and
  intersections.

These are the bounds of van der Vaart and Wellner (2023), Problem 2.6.23, p. 221, for unions and
intersections, with the book's constants. The proof is the counting argument: a set of `n` points
shattered by `E` satisfies `2ⁿ ≤ ∏ j, ∑_{i ≤ V j} C(n, i) ≤ ∏ j, (e n / V j)^{V j}` (Sauer's lemma)
when `n > V j` for all `j`, so `n log 2 ≤ W (1 + log (n / W)) + ∑ j, V j log (W / V j)`; the
tangent bound `log x ≤ log c₂ + x / c₂ − 1` at `x = n / W` and `c₂ = e / log 2` give
`n log 2 (1 − 1 / e) ≤ ∑ j, V j log (c₂ W / V j)`, which is the first bound since
`1 / c₁ = log 2 (1 − 1 / e)`. The bound `∑ j, V j log (W / V j) ≤ W log m` follows from
`log x ≤ x − 1`, and the difference `W log m − ∑ j, V j log (W / V j)` equals `m Ent(V)`.

## Deviations from the source

* The book takes `C j` of VC-dimension exactly `V j`; here `V j` is any upper bound, and the
  operation may be any fixed pointwise Boolean combination (e.g. symmetric differences).
* The proof gives the subtracted term `c₁ m Ent(V)`, which is at least the book's `Ent(V) / V̄`
  because `c₁ m V̄ = c₁ W ≥ 1` when `W ≥ 1` (when `W = 0` every shattered set is empty); the
  book's bound is derived from the stronger one.
* The book's statement for Cartesian products `C₁ × ⋯ × C_m` is not formalized.

## References

A. W. van der Vaart and J. A. Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
Springer, Problem 2.6.23, p. 221 (the hint cites van der Vaart and Wellner (2009), *A note on
bounds for VC dimensions*, which is not checked here); the entropy `Ent` is defined in §2.15,
p. 369.
-/

namespace EmpiricalProcess

open Finset Real

variable {α ι : Type*} [Fintype ι]

/-! ### Definitions -/

/-- All unions `⋃ j, A j` with `A j ∈ C j`. -/
def familyUnion (C : ι → Set (Set α)) : Set (Set α) :=
  {u | ∃ A : ι → Set α, (∀ j, A j ∈ C j) ∧ ⋃ j, A j = u}

/-- All intersections `⋂ j, A j` with `A j ∈ C j`. -/
def familyInter (C : ι → Set (Set α)) : Set (Set α) :=
  {u | ∃ A : ι → Set α, (∀ j, A j ∈ C j) ∧ ⋂ j, A j = u}

/-- `c₁ = e / ((e - 1) log 2)`. -/
noncomputable def vcFamilyConstOne : ℝ := exp 1 / ((exp 1 - 1) * log 2)

/-- `c₂ = e / log 2`. -/
noncomputable def vcFamilyConstTwo : ℝ := exp 1 / log 2

/-- The entropy `Ent(V) = m⁻¹ ∑ j, V j log V j − V̄ log V̄` of `V` under the uniform distribution
on `ι`, with `m = |ι|` and `V̄ = m⁻¹ ∑ j, V j`. -/
noncomputable def vcFamilyEnt (V : ι → ℕ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ j, (V j : ℝ) * log (V j) -
    ((∑ j, (V j : ℝ)) / Fintype.card ι) * log ((∑ j, (V j : ℝ)) / Fintype.card ι)

/-! ### The trace -/

/-- If every member of `E` is a fixed pointwise Boolean combination `b` of members `A j ∈ C j`,
then `E` picks out at most `∏ j, |trace (C j) s|` subsets of `s`. -/
theorem card_trace_le_prod_of_mem_iff [DecidableEq ι] {E : Set (Set α)} {s : Finset α}
    (C : ι → Set (Set α)) (b : (ι → Prop) → Prop)
    (hE : ∀ u ∈ E, ∃ A : ι → Set α, (∀ j, A j ∈ C j) ∧ ∀ x, x ∈ u ↔ b fun j => x ∈ A j) :
    (trace E s).card ≤ ∏ j, (trace (C j) s).card := by
  classical
  have hsub : trace E s ⊆ (Fintype.piFinset fun j => trace (C j) s).image
      (fun T => s.filter fun x => b fun j => x ∈ T j) := by
    intro t ht
    obtain ⟨hts, e, he, hst⟩ := mem_trace.1 ht
    obtain ⟨A, hA, hmem⟩ := hE e he
    refine mem_image.2 ⟨fun j => s.filter (· ∈ A j), Fintype.mem_piFinset.2 fun j =>
      filter_mem_trace (hA j), ?_⟩
    ext x
    have hx := Set.ext_iff.1 hst x
    simp only [Set.mem_inter_iff, Finset.mem_coe, hmem] at hx
    rw [mem_filter]
    constructor
    · rintro ⟨hxs, hb⟩
      have hfun : (fun j => x ∈ s.filter (· ∈ A j)) = fun j => x ∈ A j :=
        funext fun j => propext (by simp [hxs])
      rw [hfun] at hb
      exact hx.1 ⟨hxs, hb⟩
    · intro hxt
      have hxs : x ∈ s := hts hxt
      have hfun : (fun j => x ∈ s.filter (· ∈ A j)) = fun j => x ∈ A j :=
        funext fun j => propext (by simp [hxs])
      refine ⟨hxs, ?_⟩
      rw [hfun]
      exact (hx.2 hxt).2
  calc (trace E s).card ≤ (Fintype.piFinset fun j => trace (C j) s).card :=
        (card_le_card hsub).trans card_image_le
    _ = ∏ j, (trace (C j) s).card := Fintype.card_piFinset _

/-! ### The constants -/

private theorem vcFamily_log_two_lt_one : log 2 < 1 := by
  have := Real.log_two_lt_d9; linarith

theorem vcFamilyConstTwo_pos : 0 < vcFamilyConstTwo :=
  div_pos (exp_pos 1) (log_pos one_lt_two)

theorem one_le_log_vcFamilyConstTwo : 1 ≤ log vcFamilyConstTwo := by
  have hl := log_pos (one_lt_two : (1 : ℝ) < 2)
  rw [vcFamilyConstTwo, log_div (exp_pos 1).ne' hl.ne', log_exp]
  have : log (log 2) < 0 := log_neg hl vcFamily_log_two_lt_one
  linarith

theorem one_le_vcFamilyConstOne : 1 ≤ vcFamilyConstOne := by
  have hl := log_pos (one_lt_two : (1 : ℝ) < 2)
  have he : 1 < exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  rw [vcFamilyConstOne, le_div_iff₀ (mul_pos (by linarith) hl), one_mul]
  nlinarith [vcFamily_log_two_lt_one]

/-! ### Solving the counting inequality -/

/-- `V log (c₂ W / V) = V log c₂ + V log (W / V)` (both sides vanish when `V = 0`). -/
theorem mul_log_vcFamilyConstTwo_mul_div {v W : ℝ} (hW : 0 < W) (hv : 0 ≤ v) :
    v * log (vcFamilyConstTwo * W / v) = v * log vcFamilyConstTwo + v * log (W / v) := by
  rcases hv.eq_or_lt with rfl | hv
  · simp
  · rw [mul_div_assoc, log_mul vcFamilyConstTwo_pos.ne' (div_pos hW hv).ne', mul_add]

/-- If `n log 2 ≤ ∑ j, V j log (e n / V j)`, then `n ≤ c₁ ∑ j, V j log (c₂ W / V j)`. -/
theorem le_vcFamilyConstOne_mul_of_mul_log_two_le (V : ι → ℕ) {n : ℝ}
    (h : n * log 2 ≤ ∑ j, (V j : ℝ) * log (exp 1 * n / V j)) :
    n ≤ vcFamilyConstOne *
      ∑ j, (V j : ℝ) * log (vcFamilyConstTwo * (∑ i, (V i : ℝ)) / V j) := by
  set W : ℝ := ∑ i, (V i : ℝ) with hW
  have hl := log_pos (one_lt_two : (1 : ℝ) < 2)
  have he : 1 < exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hW0 : 0 ≤ W := by positivity
  rcases hW0.eq_or_lt with hW0 | hWpos
  · -- `W = 0`: every `V j` vanishes
    have hV : ∀ j, (V j : ℝ) = 0 := fun j => by
      have := (sum_eq_zero_iff_of_nonneg fun i _ => (Nat.cast_nonneg (V i))).1 hW0.symm j
        (mem_univ j)
      exact this
    simp only [hV, zero_mul, sum_const_zero, mul_zero] at h ⊢
    nlinarith
  rcases le_or_gt n 0 with hn | hn
  · refine hn.trans (mul_nonneg (by linarith [one_le_vcFamilyConstOne]) ?_)
    refine sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) ?_
    rcases (Nat.cast_nonneg (V j) : (0 : ℝ) ≤ V j).eq_or_lt with h0 | h0
    · rw [← h0, div_zero, log_zero]
    · refine log_nonneg ?_
      rw [le_div_iff₀ h0, one_mul]
      have hVW : (V j : ℝ) ≤ W := single_le_sum (fun i _ => Nat.cast_nonneg (V i)) (mem_univ j)
      have h2 : 1 ≤ vcFamilyConstTwo := by
        rw [vcFamilyConstTwo, le_div_iff₀ hl, one_mul]
        linarith [vcFamily_log_two_lt_one, add_one_le_exp (1 : ℝ)]
      nlinarith
  -- termwise expansion of `V j log (e n / V j)`
  have hterm : ∀ j, (V j : ℝ) * log (exp 1 * n / V j) =
      (V j : ℝ) * (1 + log (n / W)) + (V j : ℝ) * log (W / V j) := by
    intro j
    rcases (Nat.cast_nonneg (V j) : (0 : ℝ) ≤ V j).eq_or_lt with h0 | h0
    · rw [← h0]; ring
    · rw [mul_div_assoc, log_mul (exp_pos 1).ne' (div_pos hn h0).ne', log_exp,
        log_div hn.ne' h0.ne', log_div hn.ne' hWpos.ne', log_div hWpos.ne' h0.ne']
      ring
  rw [sum_congr rfl fun j _ => hterm j, sum_add_distrib, ← sum_mul, ← hW] at h
  -- the tangent bound at `c₂`
  have htan : log (n / W) ≤ log vcFamilyConstTwo + n / W / vcFamilyConstTwo - 1 := by
    have h1 := log_le_sub_one_of_pos (div_pos (div_pos hn hWpos) vcFamilyConstTwo_pos)
    rw [log_div (div_pos hn hWpos).ne' vcFamilyConstTwo_pos.ne'] at h1
    linarith
  have hc2 : W * (n / W / vcFamilyConstTwo) = n * log 2 / exp 1 := by
    rw [vcFamilyConstTwo]; field_simp
  have hmain : n * log 2 * (1 - 1 / exp 1) ≤
      W * log vcFamilyConstTwo + ∑ j, (V j : ℝ) * log (W / V j) := by
    have := mul_le_mul_of_nonneg_left htan hWpos.le
    have e1 : n * log 2 * (1 - 1 / exp 1) = n * log 2 - n * log 2 / exp 1 := by ring
    rw [e1]
    nlinarith
  have hsplit : ∑ j, (V j : ℝ) * log (vcFamilyConstTwo * W / V j) =
      W * log vcFamilyConstTwo + ∑ j, (V j : ℝ) * log (W / V j) := by
    rw [sum_congr rfl fun j _ => mul_log_vcFamilyConstTwo_mul_div hWpos (Nat.cast_nonneg (V j)),
      sum_add_distrib, ← sum_mul]
  rw [hsplit]
  have hc1 : vcFamilyConstOne * (log 2 * (1 - 1 / exp 1)) = 1 := by
    rw [vcFamilyConstOne]; field_simp
  have hpos : 0 < log 2 * (1 - 1 / exp 1) := by
    refine mul_pos hl ?_
    rw [sub_pos, div_lt_one (by linarith)]; exact he
  calc n = vcFamilyConstOne * (n * log 2 * (1 - 1 / exp 1)) := by
        rw [show n * log 2 * (1 - 1 / exp 1) = n * (log 2 * (1 - 1 / exp 1)) by ring,
          mul_left_comm, hc1, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain (by linarith [one_le_vcFamilyConstOne])

/-- `∑ j, V j log (W / V j) ≤ W log m` (from `log x ≤ x − 1`). -/
private theorem sum_mul_log_sum_div_le (V : ι → ℕ) :
    ∑ j, (V j : ℝ) * log ((∑ i, (V i : ℝ)) / V j) ≤
      (∑ i, (V i : ℝ)) * log (Fintype.card ι) := by
  set W : ℝ := ∑ i, (V i : ℝ) with hW
  set m : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hm
  rcases (show (0 : ℝ) ≤ W by positivity).eq_or_lt with hW0 | hWpos
  · rw [← hW0, zero_mul]
    exact sum_nonpos fun j _ => by simp [div_eq_mul_inv]
  have hmpos : 0 < m := by
    rw [hm]
    have : 0 < Fintype.card ι := by
      rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
      · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h
        rw [hW, Finset.univ_eq_empty, sum_empty] at hWpos
        exact absurd hWpos (lt_irrefl 0)
      · exact h
    exact_mod_cast this
  have hterm : ∀ j, (V j : ℝ) * log (W / V j) ≤ (V j : ℝ) * log m + W / m - V j := by
    intro j
    rcases (Nat.cast_nonneg (V j) : (0 : ℝ) ≤ V j).eq_or_lt with h0 | h0
    · rw [← h0]; simp; positivity
    · have h1 := log_le_sub_one_of_pos (div_pos hWpos (mul_pos hmpos h0))
      rw [log_div hWpos.ne' (mul_pos hmpos h0).ne', log_mul hmpos.ne' h0.ne'] at h1
      rw [log_div hWpos.ne' h0.ne']
      have := mul_le_mul_of_nonneg_left h1 h0.le
      have e : (V j : ℝ) * (W / (m * V j) - 1) = W / m - V j := by field_simp
      nlinarith
  calc ∑ j, (V j : ℝ) * log (W / V j) ≤ ∑ j, ((V j : ℝ) * log m + W / m - V j) :=
        sum_le_sum fun j _ => hterm j
    _ = W * log m + m * (W / m) - W := by
        rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul,
          ← hm, ← hW]
    _ = W * log m := by field_simp; ring

/-! ### The bounds on shattered sets -/

/-- **Van der Vaart and Wellner (2023), Problem 2.6.23, p. 221** (sharp form). If `C j`
shatters no set of more than `V j` points and every member of `E` is a fixed pointwise Boolean
combination of members `A j ∈ C j`, then every set shattered by `E` has at most
`c₁ ∑ j, V j log (c₂ W / V j)` points, `W = ∑ j, V j`. -/
theorem card_le_of_shatters_family [DecidableEq ι] {E : Set (Set α)} {s : Finset α}
    (C : ι → Set (Set α)) (V : ι → ℕ)
    (hd : ∀ j, ∀ u : Finset α, Shatters (C j) u → u.card ≤ V j) (b : (ι → Prop) → Prop)
    (hE : ∀ u ∈ E, ∃ A : ι → Set α, (∀ j, A j ∈ C j) ∧ ∀ x, x ∈ u ↔ b fun j => x ∈ A j)
    (hs : Shatters E s) :
    (s.card : ℝ) ≤ vcFamilyConstOne *
      ∑ j, (V j : ℝ) * log (vcFamilyConstTwo * (∑ i, (V i : ℝ)) / V j) := by
  set n := s.card with hn
  have hpow : 2 ^ n ≤ ∏ j, ∑ i ∈ range (V j + 1), n.choose i := by
    rw [hn, ← hs.card_trace]
    exact (card_trace_le_prod_of_mem_iff C b hE).trans
      (prod_le_prod fun j _ => card_trace_le_sum_choose (hd j))
  have hc1 := one_le_vcFamilyConstOne
  have hlogc2 := one_le_log_vcFamilyConstTwo
  by_cases hbig : ∃ j, n ≤ V j
  · -- then `n ≤ V j ≤ W ≤ c₁ ∑ j, V j log (c₂ W / V j)`
    obtain ⟨j, hj⟩ := hbig
    set W : ℝ := ∑ i, (V i : ℝ) with hW
    have hVW : ∀ i, (V i : ℝ) ≤ W := fun i =>
      single_le_sum (fun i _ => Nat.cast_nonneg (V i)) (mem_univ i)
    have hterm : ∀ i, (V i : ℝ) ≤ (V i : ℝ) * log (vcFamilyConstTwo * W / V i) := by
      intro i
      rcases (Nat.cast_nonneg (V i) : (0 : ℝ) ≤ V i).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · have hWpos : 0 < W := h0.trans_le (hVW i)
        rw [mul_log_vcFamilyConstTwo_mul_div hWpos h0.le]
        have : 0 ≤ (V i : ℝ) * log (W / V i) :=
          mul_nonneg h0.le (log_nonneg (by rw [le_div_iff₀ h0, one_mul]; exact hVW i))
        nlinarith
    have hsum : W ≤ ∑ i, (V i : ℝ) * log (vcFamilyConstTwo * W / V i) := sum_le_sum fun i _ =>
      hterm i
    have hnW : (n : ℝ) ≤ W := (Nat.cast_le.2 hj).trans (hVW j)
    have hW0 : 0 ≤ W := by positivity
    nlinarith
  push Not at hbig
  refine le_vcFamilyConstOne_mul_of_mul_log_two_le V ?_
  rcases Nat.eq_zero_or_pos n with hn00 | hnpos
  · simp [hn00]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hfac : ∀ j, ((∑ i ∈ range (V j + 1), n.choose i : ℕ) : ℝ) ≤
      (exp 1 * n / V j) ^ V j := by
    intro j
    rcases Nat.eq_zero_or_pos (V j) with h0 | h0
    · rw [h0]; simp
    · exact sum_choose_le_exp_mul_div_pow h0 (hbig j).le
  have hfpos : ∀ j, 0 < (exp 1 * n / V j : ℝ) ^ V j := by
    intro j
    rcases Nat.eq_zero_or_pos (V j) with h0 | h0
    · rw [h0]; simp
    · exact pow_pos (div_pos (mul_pos (exp_pos 1) hn0) (by exact_mod_cast h0)) _
  have hprod : (2 : ℝ) ^ n ≤ ∏ j, (exp 1 * n / V j : ℝ) ^ V j := by
    calc (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((∏ j, ∑ i ∈ range (V j + 1), n.choose i : ℕ) : ℝ) := by exact_mod_cast hpow
      _ = ∏ j, ((∑ i ∈ range (V j + 1), n.choose i : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ _ := prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) fun j _ => hfac j
  have hlog := log_le_log (by positivity) hprod
  rw [log_pow, log_prod fun j _ => (hfpos j).ne'] at hlog
  simpa only [log_pow] using hlog

/-! ### The book's forms -/

private theorem card_pos_of_sum_natCast_pos (V : ι → ℕ) (h : 0 < ∑ i, (V i : ℝ)) :
    (0 : ℝ) < Fintype.card ι := by
  have : 0 < Fintype.card ι := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
      rw [Finset.univ_eq_empty, sum_empty] at h
      exact absurd h (lt_irrefl 0)
    · exact h0
  exact_mod_cast this

/-- `∑ j, V j log (c₂ W / V j) ≤ W log (c₂ m)`. -/
theorem sum_mul_log_vcFamilyConstTwo_le (V : ι → ℕ) :
    ∑ j, (V j : ℝ) * log (vcFamilyConstTwo * (∑ i, (V i : ℝ)) / V j) ≤
      (∑ i, (V i : ℝ)) * log (vcFamilyConstTwo * Fintype.card ι) := by
  set W : ℝ := ∑ i, (V i : ℝ) with hW
  rcases (show (0 : ℝ) ≤ W by positivity).eq_or_lt with hW0 | hWpos
  · have hV : ∀ j, (V j : ℝ) = 0 := fun j =>
      (sum_eq_zero_iff_of_nonneg fun i _ => (Nat.cast_nonneg (V i))).1 hW0.symm j (mem_univ j)
    simp [hV, ← hW0]
  have hm := card_pos_of_sum_natCast_pos V hWpos
  rw [sum_congr rfl fun j _ => mul_log_vcFamilyConstTwo_mul_div hWpos (Nat.cast_nonneg (V j)),
    sum_add_distrib, ← sum_mul, ← hW, log_mul vcFamilyConstTwo_pos.ne' hm.ne', mul_add]
  have := sum_mul_log_sum_div_le V
  rw [← hW] at this
  linarith

/-- **Van der Vaart and Wellner (2023), Problem 2.6.23, p. 221**: every set shattered by `E` has
at most `c₁ W log (c₂ m) = c₁ m V̄ log (c₂ m)` points. -/
theorem card_le_of_shatters_family_log [DecidableEq ι] {E : Set (Set α)} {s : Finset α}
    (C : ι → Set (Set α)) (V : ι → ℕ)
    (hd : ∀ j, ∀ u : Finset α, Shatters (C j) u → u.card ≤ V j) (b : (ι → Prop) → Prop)
    (hE : ∀ u ∈ E, ∃ A : ι → Set α, (∀ j, A j ∈ C j) ∧ ∀ x, x ∈ u ↔ b fun j => x ∈ A j)
    (hs : Shatters E s) :
    (s.card : ℝ) ≤ vcFamilyConstOne * (∑ j, (V j : ℝ)) *
      log (vcFamilyConstTwo * Fintype.card ι) := by
  rw [mul_assoc]
  exact (card_le_of_shatters_family C V hd b hE hs).trans
    (mul_le_mul_of_nonneg_left (sum_mul_log_vcFamilyConstTwo_le V)
      (by linarith [one_le_vcFamilyConstOne]))

/-- `m Ent(V) = W log m − ∑ j, V j log (W / V j)`. -/
theorem card_mul_vcFamilyEnt (V : ι → ℕ) (hm : (0 : ℝ) < Fintype.card ι)
    (hW : 0 < ∑ i, (V i : ℝ)) :
    (Fintype.card ι : ℝ) * vcFamilyEnt V = (∑ i, (V i : ℝ)) * log (Fintype.card ι) -
      ∑ j, (V j : ℝ) * log ((∑ i, (V i : ℝ)) / V j) := by
  set W : ℝ := ∑ i, (V i : ℝ) with hWdef
  set m : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hmdef
  have hterm : ∀ j, (V j : ℝ) * log (W / V j) = (V j : ℝ) * log W - (V j : ℝ) * log (V j) := by
    intro j
    rcases (Nat.cast_nonneg (V j) : (0 : ℝ) ≤ V j).eq_or_lt with h0 | h0
    · rw [← h0]; ring
    · rw [log_div hW.ne' h0.ne']; ring
  rw [sum_congr rfl fun j _ => hterm j, sum_sub_distrib, ← sum_mul, ← hWdef, vcFamilyEnt,
    ← hWdef, ← hmdef, log_div hW.ne' hm.ne']
  field_simp
  ring

/-- **Van der Vaart and Wellner (2023), Problem 2.6.23, p. 221** (the form with entropy): every
set shattered by `E` has at most `c₁ m V̄ log (c₂ m) − Ent(V) / V̄` points, where `V̄ = W / m` and
`Ent(V)` is `vcFamilyEnt V`. The proof gives the stronger subtracted term `c₁ m Ent(V)`. -/
theorem card_le_of_shatters_family_ent [DecidableEq ι] {E : Set (Set α)} {s : Finset α}
    (C : ι → Set (Set α)) (V : ι → ℕ)
    (hd : ∀ j, ∀ u : Finset α, Shatters (C j) u → u.card ≤ V j) (b : (ι → Prop) → Prop)
    (hE : ∀ u ∈ E, ∃ A : ι → Set α, (∀ j, A j ∈ C j) ∧ ∀ x, x ∈ u ↔ b fun j => x ∈ A j)
    (hs : Shatters E s) :
    (s.card : ℝ) ≤ vcFamilyConstOne * Fintype.card ι * ((∑ j, (V j : ℝ)) / Fintype.card ι) *
        log (vcFamilyConstTwo * Fintype.card ι) -
      vcFamilyEnt V / ((∑ j, (V j : ℝ)) / Fintype.card ι) := by
  have hmain := card_le_of_shatters_family C V hd b hE hs
  set W : ℝ := ∑ i, (V i : ℝ) with hWdef
  set m : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hmdef
  have hc1 := one_le_vcFamilyConstOne
  rcases (show (0 : ℝ) ≤ W by positivity).eq_or_lt with hW0 | hWpos
  · have hV : ∀ j, (V j : ℝ) = 0 := fun j =>
      (sum_eq_zero_iff_of_nonneg fun i _ => (Nat.cast_nonneg (V i))).1 hW0.symm j (mem_univ j)
    simp only [hV, zero_mul, sum_const_zero, mul_zero] at hmain
    rw [← hW0]
    simpa using hmain
  have hm := card_pos_of_sum_natCast_pos V hWpos
  rw [← hmdef] at hm
  -- `W ≥ 1`
  have hW1 : 1 ≤ W := by
    have h0 : (0 : ℝ) < ((∑ i, V i : ℕ) : ℝ) := by push_cast; exact hWpos
    have : 0 < ∑ i, V i := by exact_mod_cast h0
    have h' : (1 : ℝ) ≤ ((∑ i, V i : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'
  set D : ℝ := W * log m - ∑ j, (V j : ℝ) * log (W / V j) with hD
  have hD0 : 0 ≤ D := by rw [hD, sub_nonneg]; exact sum_mul_log_sum_div_le V
  have hEnt : vcFamilyEnt V = D / m := by
    rw [eq_div_iff hm.ne', mul_comm]
    exact card_mul_vcFamilyEnt V hm hWpos
  have hsplit : ∑ j, (V j : ℝ) * log (vcFamilyConstTwo * W / V j) =
      W * log (vcFamilyConstTwo * m) - D := by
    rw [sum_congr rfl fun j _ => mul_log_vcFamilyConstTwo_mul_div hWpos (Nat.cast_nonneg (V j)),
      sum_add_distrib, ← sum_mul, ← hWdef, hD, log_mul vcFamilyConstTwo_pos.ne' hm.ne']
    ring
  rw [hsplit] at hmain
  have hDW : D / W ≤ vcFamilyConstOne * D := by
    rw [div_le_iff₀ hWpos]
    have h1 : D ≤ D * W := by nlinarith
    have h2 : D * W ≤ vcFamilyConstOne * (D * W) :=
      le_mul_of_one_le_left (mul_nonneg hD0 (by linarith)) hc1
    linarith
  have e1 : vcFamilyConstOne * m * (W / m) = vcFamilyConstOne * W := by field_simp
  have e2 : vcFamilyEnt V / (W / m) = D / W := by rw [hEnt]; field_simp
  rw [e1, e2]
  nlinarith

/-! ### Unions and intersections -/

/-- The k-fold union is the union over the constant family. -/
theorem familyUnion_const (C : Set (Set α)) (k : ℕ) :
    familyUnion (fun _ : Fin k => C) = kUnion C k := rfl

/-- The k-fold intersection is the intersection over the constant family. -/
theorem familyInter_const (C : Set (Set α)) (k : ℕ) :
    familyInter (fun _ : Fin k => C) = kInter C k := rfl

/-- **Van der Vaart and Wellner (2023), Problem 2.6.23, p. 221** (unions):
`vcDim (C j) ≤ V j` for all `j` implies `vcDim (familyUnion C) ≤ ⌊c₁ W log (c₂ m)⌋₊`. -/
theorem vcDim_familyUnion_le [DecidableEq ι] (C : ι → Set (Set α)) (V : ι → ℕ)
    (hC : ∀ j, vcDim (C j) ≤ V j) :
    vcDim (familyUnion C) ≤
      ⌊vcFamilyConstOne * (∑ j, (V j : ℝ)) * log (vcFamilyConstTwo * Fintype.card ι)⌋₊ :=
  vcDim_le_iff.2 fun _ hs => by
    exact_mod_cast Nat.le_floor (card_le_of_shatters_family_log (E := familyUnion C) C V
      (fun j => card_le_of_vcDim_le (hC j)) (fun p => ∃ j, p j)
      (fun _ ⟨A, hA, hu⟩ => ⟨A, hA, fun x => by rw [← hu, Set.mem_iUnion]⟩) hs)

/-- **Van der Vaart and Wellner (2023), Problem 2.6.23, p. 221** (intersections):
`vcDim (C j) ≤ V j` for all `j` implies `vcDim (familyInter C) ≤ ⌊c₁ W log (c₂ m)⌋₊`. -/
theorem vcDim_familyInter_le [DecidableEq ι] (C : ι → Set (Set α)) (V : ι → ℕ)
    (hC : ∀ j, vcDim (C j) ≤ V j) :
    vcDim (familyInter C) ≤
      ⌊vcFamilyConstOne * (∑ j, (V j : ℝ)) * log (vcFamilyConstTwo * Fintype.card ι)⌋₊ :=
  vcDim_le_iff.2 fun _ hs => by
    exact_mod_cast Nat.le_floor (card_le_of_shatters_family_log (E := familyInter C) C V
      (fun j => card_le_of_vcDim_le (hC j)) (fun p => ∀ j, p j)
      (fun _ ⟨A, hA, hu⟩ => ⟨A, hA, fun x => by rw [← hu, Set.mem_iInter]⟩) hs)

/-- The k-fold union with the book's constants: `vcDim C ≤ d` implies
`vcDim (kUnion C k) ≤ ⌊c₁ d k log (c₂ k)⌋₊` (natural logarithm). -/
theorem vcDim_kUnion_le_vcFamily {C : Set (Set α)} {d : ℕ} (hC : vcDim C ≤ d) (k : ℕ) :
    vcDim (kUnion C k) ≤
      ⌊vcFamilyConstOne * (d * k : ℝ) * log (vcFamilyConstTwo * k)⌋₊ := by
  have := vcDim_familyUnion_le (fun _ : Fin k => C) (fun _ => d) (fun _ => hC)
  simpa [familyUnion_const, sum_const, mul_comm] using this

/-! ### Non-vacuity -/

/-- Non-vacuity: two classes of VC-dimension one (the sets of at most one point of `Fin 3`); their
unions shatter the two points `{0, 1}`, and every shattered set has at most
`c₁ · 2 · log (2 c₂)` points. -/
example : Shatters (familyUnion fun _ : Fin 2 => subsingletonClass (Fin 3)) {0, 1} ∧
    ∀ s, Shatters (familyUnion fun _ : Fin 2 => subsingletonClass (Fin 3)) s →
      (s.card : ℝ) ≤ vcFamilyConstOne * (∑ _j : Fin 2, ((1 : ℕ) : ℝ)) *
        log (vcFamilyConstTwo * Fintype.card (Fin 2)) := by
  refine ⟨?_, fun s hs => card_le_of_shatters_family_log
    (E := familyUnion fun _ : Fin 2 => subsingletonClass (Fin 3)) _ (fun _ => 1)
    (fun _ _ hu => card_le_one_of_shatters_subsingletonClass hu) (fun p => ∃ j, p j)
    (fun _ ⟨A, hA, hu⟩ => ⟨A, hA, fun x => by rw [← hu, Set.mem_iUnion]⟩) hs⟩
  rw [familyUnion_const]
  exact shatters_kUnion_subsingletonClass (by decide)

end EmpiricalProcess
