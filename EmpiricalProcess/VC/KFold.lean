/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.Permanence
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The VC-dimension of k-fold unions and intersections

For a class `C` of subsets of `α` and `k : ℕ`, the *k-fold union* of `C` is the class of all
unions `A 0 ∪ ⋯ ∪ A (k - 1)` of `k` members of `C`, and the *k-fold intersection* the class of all
such intersections. The members need not be distinct, so `C ⊆ kUnion C k` for `k ≥ 1`. This is
the definition of Eisenstat and Angluin (2006), §2, p. 1, and of Csikós, Mustafa and Kupavskii
(2019), §1, p. 1 (who phrase the intersection as one of at most `k` members, which is the same
class for `k ≥ 1`). Eisenstat and Angluin define the class for `k ≥ 1`, and Csikós, Mustafa and
Kupavskii for `k ≥ 2` (their theorems take any `k ≥ 1`); here `kUnion C 0 = {∅}` and
`kInter C 0 = {univ}`.

Throughout, the dimension is the *largest* size of a shattered set (`vcDim`), the convention of
both papers and of van der Vaart and Wellner (2023), whose `V(C)` is this dimension (p. 200). The
VC-*index* of the book's first edition is one more (footnote, p. 200).

## Main results

If `C` shatters no set of more than `d` points, then `kUnion C k` and `kInter C k` shatter no set
of more than `2 d k log₂ (3 k)` points:

* `card_le_of_shatters_kUnion`, `card_le_of_shatters_kInter`: the bound on a shattered set;
* `vcDim_kUnion_le`, `vcDim_kInter_le`: `vcDim C ≤ d → vcDim (kUnion C k) ≤ ⌊2 d k log₂ (3 k)⌋₊`;
* `IsVCClass.kUnion`, `IsVCClass.kInter`: the k-fold unions and intersections of a VC-class are
  VC-classes, for every `k`.

All three come from `card_le_of_shatters_of_mem_iff`, which applies to any class whose members are
obtained from `k` members of `C` by a fixed pointwise Boolean operation (for instance the k-fold
symmetric differences; cf. the Remark after Theorem A in Csikós, Mustafa and Kupavskii 2019,
p. 2). Its proof is the classical counting argument: a set `s` of `m` points
shattered by such a class satisfies
`2 ^ m ≤ (trace C s).card ^ k ≤ (∑_{j ≤ d} (m choose j)) ^ k ≤ (e m / d) ^ (d k)`
(`card_trace_le_pow_of_mem_iff`, Sauer's lemma `card_trace_le_sum_choose`, and
`sum_choose_le_exp_mul_div_pow`), and `le_two_mul_logb_of_two_pow_le` solves the last inequality,
the proof giving in fact `m ≤ 2 d k log₂ (2 k / ln 2)`, with `2 / ln 2 < 3`.

## References

Blumer, Ehrenfeucht, Haussler and Warmuth (1989), *Learnability and the Vapnik–Chervonenkis
dimension*, J. ACM 36(4), 929–965, prove that the VC-dimension of the k-fold unions and
intersections of a class of VC-dimension `d` is `O(d k log k)`; this is stated, with that
attribution, in Eisenstat and Angluin (2006), §2, p. 1, and as Theorem A in Csikós, Mustafa and
Kupavskii (2019), p. 2. The explicit constant here is derived directly and is not taken from those
statements.

van der Vaart and Wellner (2023), Problem 2.6.23, p. 221, state (without proof, citing van der
Vaart and Wellner 2009) an explicit bound `c₁ m V̄ log (c₂ m)`, with `c₁ = e / ((e − 1) log 2)` and
`c₂ = e / log 2`, for the unions and intersections of members of `m` possibly different classes of
average VC-dimension `V̄`. The constant proved here is not that one; the book's bound, with its
constants and its entropy refinement, is proved in `EmpiricalProcess.Literature.VCFamilyUnionBound`
(`vcDim_familyUnion_le`, `vcDim_familyInter_le`, and `vcDim_kUnion_le_vcFamily` for k-fold
unions). The qualitative permanence of two-fold unions and intersections is Lemma 2.6.19 (ii)–(iii),
pp. 213–214.

The order `d k log k` cannot be improved in general:

* Eisenstat and Angluin (2006), *The VC dimension of k-fold union*, Technical Report
  YALEU/DCS/TR-1360, Yale University (June 2006, revised October 2006; Inform. Process. Lett.
  101(5) (2007), 181–184), Theorem 1, p. 1: there
  is `c > 0` such that for all `d ≥ 5` and `k ≥ 1` some class of VC-dimension at most `d` has a
  k-fold union of VC-dimension at least `c d k log k`. The paper remarks (§6, p. 5) that by
  complementation the construction also gives the bound for intersections, and for symmetric
  differences.
* Csikós, Mustafa and Kupavskii (2019), *Tight lower bounds on the VC-dimension of geometric set
  systems*, J. Mach. Learn. Res. 20 (2019), 1–8, Theorem 1, p. 3: for `d ≥ 4` and every `k`
  there is a set of points in `ℝ^d` on which the half-spaces induce a class whose k-fold
  unions, intersections and symmetric differences all have VC-dimension `Ω(d k log k)`.

These lower bounds are not proved in this file. The companion module
`EmpiricalProcess.VC.UnionLowerBound` proves the linear lower bound `d k` and its sharpness for
`d = 1` (Eisenstat and Angluin 2006, §6), their Lemmas 2–4, and their Theorem 1 from an explicit
hypothesis on the existence of the designs of their §4. The random construction (§5) is carried
out in `EmpiricalProcess.Literature.EisenstatAngluinDesign`, which proves that hypothesis
(`unionCoveringDesignsExist`) and Theorem 1 without hypotheses
(`exists_shatters_kUnion_ge_mul_logb`, and `exists_shatters_kInter_ge_mul_logb` for
intersections). The half-space bound of Csikós, Mustafa and Kupavskii (Theorem 1 (a)) is proved in
`EmpiricalProcess.Literature.CsikosMustafaKupavskii`, conditional on the hypothesis
`KupavskiiBoxLemma` (their Lemma 3).
-/

namespace EmpiricalProcess

open Finset Real

variable {α : Type*} {C E : Set (Set α)} {s : Finset α}

/-! ### Definitions -/

/-- The k-fold union of `C`: all unions of `k` (not necessarily distinct) members of `C`. For
`k = 0` it is `{∅}`. -/
def kUnion (C : Set (Set α)) (k : ℕ) : Set (Set α) :=
  {u | ∃ A : Fin k → Set α, (∀ i, A i ∈ C) ∧ ⋃ i, A i = u}

/-- The k-fold intersection of `C`: all intersections of `k` (not necessarily distinct) members of
`C`. For `k = 0` it is `{Set.univ}`. -/
def kInter (C : Set (Set α)) (k : ℕ) : Set (Set α) :=
  {u | ∃ A : Fin k → Set α, (∀ i, A i ∈ C) ∧ ⋂ i, A i = u}

theorem mem_kUnion {k : ℕ} {u : Set α} :
    u ∈ kUnion C k ↔ ∃ A : Fin k → Set α, (∀ i, A i ∈ C) ∧ ⋃ i, A i = u := Iff.rfl

theorem mem_kInter {k : ℕ} {u : Set α} :
    u ∈ kInter C k ↔ ∃ A : Fin k → Set α, (∀ i, A i ∈ C) ∧ ⋂ i, A i = u := Iff.rfl

theorem subset_kUnion {k : ℕ} (hk : 1 ≤ k) : C ⊆ kUnion C k := fun c hc => by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact ⟨fun _ => c, fun _ => hc, Set.iUnion_const c⟩

theorem subset_kInter {k : ℕ} (hk : 1 ≤ k) : C ⊆ kInter C k := fun c hc => by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact ⟨fun _ => c, fun _ => hc, Set.iInter_const c⟩

/-! ### The trace of a k-fold pointwise operation -/

/-- If every member of `E` is obtained from `k` members of `C` by a fixed pointwise Boolean
operation `b`, then `E` picks out at most `(trace C s).card ^ k` subsets of `s`. -/
theorem card_trace_le_pow_of_mem_iff {k : ℕ} (b : (Fin k → Prop) → Prop)
    (hE : ∀ u ∈ E, ∃ A : Fin k → Set α, (∀ i, A i ∈ C) ∧ ∀ x, x ∈ u ↔ b fun i => x ∈ A i) :
    (trace E s).card ≤ (trace C s).card ^ k := by
  classical
  have hsub : trace E s ⊆ (Fintype.piFinset fun _ : Fin k => trace C s).image
      (fun T => s.filter fun x => b fun i => x ∈ T i) := by
    intro t ht
    obtain ⟨hts, e, he, hst⟩ := mem_trace.1 ht
    obtain ⟨A, hA, hmem⟩ := hE e he
    refine mem_image.2 ⟨fun i => s.filter (· ∈ A i), Fintype.mem_piFinset.2 fun i =>
      filter_mem_trace (hA i), ?_⟩
    ext x
    have hx := Set.ext_iff.1 hst x
    simp only [Set.mem_inter_iff, Finset.mem_coe, hmem] at hx
    rw [mem_filter]
    constructor
    · rintro ⟨hxs, hb⟩
      have hfun : (fun i => x ∈ s.filter (· ∈ A i)) = fun i => x ∈ A i :=
        funext fun i => propext (by simp [hxs])
      rw [hfun] at hb
      exact hx.1 ⟨hxs, hb⟩
    · intro hxt
      have hxs : x ∈ s := hts hxt
      have hfun : (fun i => x ∈ s.filter (· ∈ A i)) = fun i => x ∈ A i :=
        funext fun i => propext (by simp [hxs])
      refine ⟨hxs, ?_⟩
      rw [hfun]
      exact (hx.2 hxt).2
  calc (trace E s).card ≤ (Fintype.piFinset fun _ : Fin k => trace C s).card :=
        (card_le_card hsub).trans card_image_le
    _ = (trace C s).card ^ k := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

theorem card_trace_kUnion_le {k : ℕ} : (trace (kUnion C k) s).card ≤ (trace C s).card ^ k :=
  card_trace_le_pow_of_mem_iff (fun p => ∃ i, p i) fun _ ⟨A, hA, hu⟩ =>
    ⟨A, hA, fun x => by rw [← hu, Set.mem_iUnion]⟩

theorem card_trace_kInter_le {k : ℕ} : (trace (kInter C k) s).card ≤ (trace C s).card ^ k :=
  card_trace_le_pow_of_mem_iff (fun p => ∀ i, p i) fun _ ⟨A, hA, hu⟩ =>
    ⟨A, hA, fun x => by rw [← hu, Set.mem_iInter]⟩

/-! ### Two numerical inequalities -/

/-- The exponential form of Sauer's bound: `∑_{j ≤ d} (m choose j) ≤ (e m / d) ^ d` for
`1 ≤ d ≤ m`. -/
theorem sum_choose_le_exp_mul_div_pow {m d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    ((∑ j ∈ range (d + 1), m.choose j : ℕ) : ℝ) ≤ (exp 1 * m / d) ^ d := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set r : ℝ := d / m with hr
  have hr0 : 0 < r := div_pos hd' hm
  have hr1 : r ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hdm) hm.le
  have key : r ^ d * ∑ j ∈ range (d + 1), (m.choose j : ℝ) ≤ exp d := by
    calc r ^ d * ∑ j ∈ range (d + 1), (m.choose j : ℝ)
        = ∑ j ∈ range (d + 1), r ^ d * m.choose j := by rw [mul_sum]
      _ ≤ ∑ j ∈ range (d + 1), r ^ j * m.choose j := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact pow_le_pow_of_le_one hr0.le hr1 (Nat.lt_succ_iff.1 (mem_range.1 hj))
      _ ≤ ∑ j ∈ range (m + 1), r ^ j * m.choose j :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
            fun _ _ _ => by positivity
      _ = (r + 1) ^ m := by rw [add_pow]; simp only [one_pow, mul_one]
      _ ≤ exp r ^ m := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp r]) m
      _ = exp d := by rw [← exp_natCast_mul, hr]; congr 1; field_simp
  have heq : (exp 1 * m / d) ^ d = exp d / r ^ d := by
    rw [← exp_one_pow, hr, div_pow, div_pow, mul_pow]
    field_simp
  rw [heq, le_div_iff₀ (pow_pos hr0 d), mul_comm]
  push_cast
  exact key

/-- Solving `2 ^ m ≤ (e m / d) ^ (d k)` for `m`: with `t = 2 k / ln 2 ≤ 3 k`, the tangent bound
`ln x ≤ ln t + x / t - 1` gives `m ≤ 2 d k log₂ t ≤ 2 d k log₂ (3 k)`. -/
theorem le_two_mul_logb_of_two_pow_le {m d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hdm : d ≤ m)
    (h : (2 : ℝ) ^ m ≤ (exp 1 * m / d) ^ (d * k)) :
    (m : ℝ) ≤ 2 * d * k * logb 2 (3 * k) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 2 / 3 < log 2 := by linarith [log_two_gt_d9]
  have hL0 : 0 < log 2 := by linarith
  -- take logarithms
  have h1 : m * log 2 ≤ d * k * (1 + log (m / d)) := by
    have := log_le_log (by positivity) h
    rw [log_pow, log_pow, mul_div_assoc, log_mul (exp_pos 1).ne' (by positivity), log_exp]
      at this
    push_cast at this
    linarith
  set t : ℝ := 2 * k / log 2 with ht
  have ht0 : 0 < t := by positivity
  have h2 : log (m / d) ≤ log t + m / d / t - 1 := by
    have := log_le_sub_one_of_pos (div_pos (div_pos hm hd') ht0)
    rw [log_div (by positivity) ht0.ne'] at this
    linarith
  have h3 : d * k * (m / d / t) = m * log 2 / 2 := by
    rw [ht]; field_simp
  have h4 : m * log 2 ≤ 2 * d * k * log t := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ d * k)
    nlinarith [h1, h3, this]
  have h5 : log t ≤ log (3 * k) := by
    refine log_le_log ht0 ?_
    rw [ht, div_le_iff₀ hL0]
    nlinarith
  have h6 : m * log 2 ≤ 2 * d * k * log (3 * k) :=
    h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  rw [logb, ← mul_div_assoc, le_div_iff₀ hL0]
  exact h6

/-! ### The bound on shattered sets -/

/-- **The `O(d k log k)` bound.** If `C` shatters no set of more than `d` points and every member
of `E` is obtained from `k` members of `C` by a fixed pointwise Boolean operation, then every set
shattered by `E` has at most `2 d k log₂ (3 k)` points. -/
theorem card_le_of_shatters_of_mem_iff {k d : ℕ} (b : (Fin k → Prop) → Prop)
    (hd : ∀ u : Finset α, Shatters C u → u.card ≤ d)
    (hE : ∀ u ∈ E, ∃ A : Fin k → Set α, (∀ i, A i ∈ C) ∧ ∀ x, x ∈ u ↔ b fun i => x ∈ A i)
    (hs : Shatters E s) : (s.card : ℝ) ≤ 2 * d * k * logb 2 (3 * k) := by
  have hpow : 2 ^ s.card ≤ (∑ j ∈ range (d + 1), s.card.choose j) ^ k := by
    rw [← hs.card_trace]
    exact (card_trace_le_pow_of_mem_iff b hE).trans
      (Nat.pow_le_pow_left (card_trace_le_sum_choose hd) k)
  set m := s.card with hm
  -- degenerate cases: `2 ^ m ≤ 1` forces `m = 0`
  have hzero : 2 ^ m ≤ 1 → m = 0 := fun h1 => by
    by_contra hne
    have := Nat.one_lt_two_pow hne
    omega
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hzero (by simpa using hpow)]
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp [hzero (by simpa using hpow)]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 1 ≤ logb 2 (3 * k) := by
    rw [le_logb_iff_rpow_le one_lt_two (by positivity), rpow_one]
    linarith
  by_cases hdm : m ≤ d
  · have hdm' : (m : ℝ) ≤ d := by exact_mod_cast hdm
    have hkl : (1 : ℝ) ≤ k * logb 2 (3 * k) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hkl (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  refine le_two_mul_logb_of_two_pow_le hd0 hk (by omega) ?_
  calc (2 : ℝ) ^ m = ((2 ^ m : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (((∑ j ∈ range (d + 1), m.choose j) ^ k : ℕ) : ℝ) := by exact_mod_cast hpow
    _ = ((∑ j ∈ range (d + 1), m.choose j : ℕ) : ℝ) ^ k := by push_cast; rfl
    _ ≤ ((exp 1 * m / d) ^ d) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (sum_choose_le_exp_mul_div_pow hd0 (by omega)) k
    _ = (exp 1 * m / d) ^ (d * k) := (pow_mul _ _ _).symm

theorem card_le_of_shatters_kUnion {k d : ℕ} (hd : ∀ u : Finset α, Shatters C u → u.card ≤ d)
    (hs : Shatters (kUnion C k) s) : (s.card : ℝ) ≤ 2 * d * k * logb 2 (3 * k) :=
  card_le_of_shatters_of_mem_iff (E := kUnion C k) (fun p => ∃ i, p i) hd
    (fun _ ⟨A, hA, hu⟩ => ⟨A, hA, fun x => by rw [← hu, Set.mem_iUnion]⟩) hs

theorem card_le_of_shatters_kInter {k d : ℕ} (hd : ∀ u : Finset α, Shatters C u → u.card ≤ d)
    (hs : Shatters (kInter C k) s) : (s.card : ℝ) ≤ 2 * d * k * logb 2 (3 * k) :=
  card_le_of_shatters_of_mem_iff (E := kInter C k) (fun p => ∀ i, p i) hd
    (fun _ ⟨A, hA, hu⟩ => ⟨A, hA, fun x => by rw [← hu, Set.mem_iInter]⟩) hs

/-! ### The VC-dimension -/

theorem card_le_of_vcDim_le {d : ℕ} (hC : vcDim C ≤ d) :
    ∀ u : Finset α, Shatters C u → u.card ≤ d := fun _ hu => by
  exact_mod_cast (card_le_vcDim hu).trans hC

/-- **k-fold unions.** `vcDim C ≤ d` implies `vcDim (kUnion C k) ≤ ⌊2 d k log₂ (3 k)⌋₊`. -/
theorem vcDim_kUnion_le {d k : ℕ} (hC : vcDim C ≤ d) :
    vcDim (kUnion C k) ≤ ⌊2 * d * k * logb 2 (3 * k)⌋₊ :=
  vcDim_le_iff.2 fun _ hs => by
    exact_mod_cast Nat.le_floor (card_le_of_shatters_kUnion (card_le_of_vcDim_le hC) hs)

/-- **k-fold intersections.** `vcDim C ≤ d` implies `vcDim (kInter C k) ≤ ⌊2 d k log₂ (3 k)⌋₊`. -/
theorem vcDim_kInter_le {d k : ℕ} (hC : vcDim C ≤ d) :
    vcDim (kInter C k) ≤ ⌊2 * d * k * logb 2 (3 * k)⌋₊ :=
  vcDim_le_iff.2 fun _ hs => by
    exact_mod_cast Nat.le_floor (card_le_of_shatters_kInter (card_le_of_vcDim_le hC) hs)

theorem IsVCClass.kUnion (h : IsVCClass C) (k : ℕ) : IsVCClass (kUnion C k) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨⌊2 * d * k * logb 2 (3 * k)⌋₊, fun _ hs =>
    Nat.le_floor (card_le_of_shatters_kUnion hd hs)⟩

theorem IsVCClass.kInter (h : IsVCClass C) (k : ℕ) : IsVCClass (kInter C k) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨⌊2 * d * k * logb 2 (3 * k)⌋₊, fun _ hs =>
    Nat.le_floor (card_le_of_shatters_kInter hd hs)⟩

end EmpiricalProcess
