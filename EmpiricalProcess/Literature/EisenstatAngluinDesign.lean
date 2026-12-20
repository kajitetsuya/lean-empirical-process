/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.UnionLowerBound
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The random construction of Eisenstat and Angluin

Eisenstat and Angluin (2006, §4, p. 2) reduce their lower bound `Ω(d k log k)` on the
VC-dimension of k-fold unions (Theorem 1, p. 1) to the existence, for all large `n`, of a class
`C` on `X = {1, …, n 2ⁿ}` with three properties (`IsUnionCoveringDesign`):

1. every set of at most one point is in `C`;
2. for `b = 1, …, ⌈log₂ n⌉`, every `S ⊆ X` with `|S| > n 2^{n-b}` contains some `c ∈ C` with
   `|c| ≥ n / b`;
3. no two distinct members of `C` share `5` or more points.

They prove existence by a random construction (§5, pp. 4–5). This file proves it, so that their
Theorem 1 holds without hypotheses.

## Main results

* `EisenstatAngluin.exists_isUnionCoveringDesign_of_lt_one`: for every `n` and `t`, a class with
  Properties 1–3 exists as soon as an explicit first-moment quantity is below `1`. The members are
  the subsingletons together with `t` sets of `⌈n / b⌉` points for each `b ≤ ⌈log₂ n⌉`; the
  quantity bounds the fraction of all such choices that violate Property 2 or 3.
* `EisenstatAngluin.firstMoment_lt_one`: with `t = 4 (n 2ⁿ)²`, the quantity is below `1`
  whenever `n ≥ 3`, `4 n² ≤ 2ⁿ` and `122880 n¹¹ < 2ⁿ`.
* `unionCoveringDesignsExist`: the hypothesis `UnionCoveringDesignsExist` holds.
* `exists_shatters_kUnion_ge_mul_logb` (Eisenstat and Angluin 2006, Theorem 1, p. 1): there is
  `c > 0` such that for all `d ≥ 5` and `k ≥ 1` some class shattering no set of more than `d`
  points has a k-fold union shattering a set of at least `c d k log₂ k` points.
* `exists_shatters_kInter_ge_mul_logb`: the same for k-fold intersections, by complementation
  (Eisenstat and Angluin 2006, §6, p. 5).

## The counting argument

Probabilities are replaced by proportions of the finite sample space `sampleSpace n t` of all
tuples `ω (b, j)`, `b < ⌈log₂ n⌉`, `j < t`, where `ω (b, j)` has `⌈n / (b + 1)⌉` points. With
`N = n 2ⁿ`, `s_b = n 2^{n-b}` and `a_b = ⌈n / b⌉`, a fixed `s_b`-point set `S` contains none of the
`t` members of level `b` for a proportion `(1 - p_b)ᵗ` of the tuples, where
`p_b = C(s_b, a_b) / C(N, a_b)`; a fixed `5`-point set lies in two given members `ω i`, `ω i'`
(`i ≠ i'`) for a proportion at most `(C(n, 5) / C(N, 5))²`. The union bound over the
`C(N, s_b)` sets `S` and the `C(N, 5)` five-point sets gives the quantity
`∑_b C(N, s_b) (1 - p_b)ᵗ + (⌈log₂ n⌉ t)² C(n, 5)² / C(N, 5)`.

For the asymptotics, `p_b ≥ ((s_b - a_b) / N)^{a_b} = (1 - a_b / s_b)^{a_b} / 2^{a_b b}
≥ (1 - a_b² / s_b) / 2^{a_b b} ≥ 1 / (2 N)`, by Bernoulli's inequality, `a_b b ≤ n + b - 1`,
`2^{b-1} < n` and `s_b ≥ 2^{n-1}`; this is the paper's estimate of `p` (p. 4). With
`t = 4 N²` each covering term is at most `2^N e^{-2N} ≤ e^{-N}`.

## Deviations from the source

* The paper bounds the probability of a 5-point intersection by the sum `q` of exact
  hypergeometric terms (p. 5); here the bound is the first moment
  `C(N, 5) (C(n, 5) / C(N, 5))² = C(n, 5)² / C(N, 5)` over five-point sets, which gives
  `O(n¹⁰ / N⁵)` like the paper's `2^{-(5-o(1))n}`.
* The paper takes `t = 2^{(2+o(1))n}` without fixing it; here `t = 4 (n 2ⁿ)²`.
* Pairs of members with distinct indices but equal underlying sets are counted as violations,
  which only strengthens Property 3.
* No least threshold `n₀` is computed: the construction is shown to work for every `n ≥ 3` with
  `122880 n¹¹ < 2ⁿ` and `4 n² ≤ 2ⁿ` (for instance `n = 100`).

## References

D. Eisenstat and D. Angluin (2006), *The VC dimension of k-fold union*, Technical Report
YALEU/DCS/TR-1360, Yale University (June 2006, revised October 2006); Inform. Process. Lett.
101(5) (2007), 181–184. §3 (standard inequalities), §4 (Properties 1–3 and Lemmas 2–4), §5 (the
construction and the proof of Theorem 1), §6 (intersections).
-/

namespace EmpiricalProcess

namespace EisenstatAngluin

open Finset Filter Real

/-! ### Parameters -/

/-- The size `⌈n / (b + 1)⌉` of the random members of level `b + 1`. -/
def memberCard (n b : ℕ) : ℕ := (n + b) / (b + 1)

/-- The covering threshold `n 2^{n - (b + 1)}` of level `b + 1`. -/
def threshold (n b : ℕ) : ℕ := n * 2 ^ (n - (b + 1))

theorem memberCard_le (n b : ℕ) : memberCard n b ≤ n :=
  Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith))

theorem le_mul_memberCard (n b : ℕ) : n ≤ (b + 1) * memberCard n b := by
  unfold memberCard
  have h1 := Nat.div_add_mod (n + b) (b + 1)
  have h2 := Nat.mod_lt (n + b) (show b + 1 > 0 by omega)
  generalize (n + b) / (b + 1) = q at h1 ⊢
  generalize (n + b) % (b + 1) = r at h1 h2
  nlinarith

theorem memberCard_mul_le (n b : ℕ) : memberCard n b * (b + 1) ≤ n + b :=
  Nat.div_mul_le_self _ _

/-! ### The sample space -/

/-- The sample space: tuples `ω (b, j)`, `b < ⌈log₂ n⌉`, `j < t`, of subsets of `Fin (n 2ⁿ)`, with
`ω (b, j)` of `⌈n / (b + 1)⌉` points. -/
def sampleSpace (n t : ℕ) :
    Finset (Fin (Nat.clog 2 n) × Fin t → Finset (Fin (n * 2 ^ n))) :=
  Fintype.piFinset fun i => powersetCard (memberCard n i.1) univ

/-- The class built from a tuple: the subsingletons and the members of the tuple. -/
def designOf {n t : ℕ} (ω : Fin (Nat.clog 2 n) × Fin t → Finset (Fin (n * 2 ^ n))) :
    Set (Set (Fin (n * 2 ^ n))) :=
  {u | u.Subsingleton} ∪ Set.range fun i => (ω i : Set (Fin (n * 2 ^ n)))

/-- The tuples whose members of level `b + 1` all miss being inside `S`. -/
def missEvent (n t : ℕ) (b : Fin (Nat.clog 2 n)) (S : Finset (Fin (n * 2 ^ n))) :
    Finset (Fin (Nat.clog 2 n) × Fin t → Finset (Fin (n * 2 ^ n))) :=
  Fintype.piFinset fun i => if i.1 = b then
    (powersetCard (memberCard n i.1) univ).filter (fun c => ¬ c ⊆ S)
    else powersetCard (memberCard n i.1) univ

/-- The tuples whose members `i₁` and `i₂` both contain `u`. -/
def meetEvent (n t : ℕ) (i₁ i₂ : Fin (Nat.clog 2 n) × Fin t) (u : Finset (Fin (n * 2 ^ n))) :
    Finset (Fin (Nat.clog 2 n) × Fin t → Finset (Fin (n * 2 ^ n))) :=
  Fintype.piFinset fun i => if i = i₁ ∨ i = i₂ then
    (powersetCard (memberCard n i.1) univ).filter (fun c => u ⊆ c)
    else powersetCard (memberCard n i.1) univ

/-- A tuple avoiding every `missEvent` (for `s_b`-point sets) and every `meetEvent` (for distinct
indices and `5`-point sets) gives a class with Properties 1–3. -/
theorem isUnionCoveringDesign_designOf {n t : ℕ}
    {ω : Fin (Nat.clog 2 n) × Fin t → Finset (Fin (n * 2 ^ n))} (hω : ω ∈ sampleSpace n t)
    (h2 : ∀ (b : Fin (Nat.clog 2 n)) (S : Finset (Fin (n * 2 ^ n))), S.card = threshold n b →
      ∃ j, ω (b, j) ⊆ S)
    (h3 : ∀ i i', i ≠ i' → ∀ u : Finset (Fin (n * 2 ^ n)), u.card = 5 → ¬ (u ⊆ ω i ∧ u ⊆ ω i')) :
    IsUnionCoveringDesign n (designOf ω) := by
  have hcard : ∀ i, (ω i).card = memberCard n i.1 := fun i =>
    (mem_powersetCard.1 (Fintype.mem_piFinset.1 hω i)).2
  refine ⟨fun u hu => Or.inl hu, fun b hb hbL S hS => ?_, ?_⟩
  · set b' : Fin (Nat.clog 2 n) := ⟨b - 1, by omega⟩ with hb'
    have hth : threshold n b' = n * 2 ^ (n - b) := by
      simp only [threshold, hb']
      congr 3
      omega
    obtain ⟨S', hS'S, hS'⟩ := exists_subset_card_eq (s := S) (n := threshold n b') (by omega)
    obtain ⟨j, hj⟩ := h2 b' S' hS'
    refine ⟨ω (b', j), Or.inr ⟨(b', j), rfl⟩, hj.trans hS'S, ?_⟩
    rw [hcard]
    have := le_mul_memberCard n (b - 1)
    rwa [show b - 1 + 1 = b by omega] at this
  · intro c₁ hc₁ c₂ hc₂ hne u hu
    by_contra hlt
    push Not at hlt
    have hsub : ∀ c ∈ designOf ω, (u : Set (Fin (n * 2 ^ n))) ⊆ c → ∃ i, c = ω i := by
      rintro c (hc | ⟨i, rfl⟩) huc
      · have := card_le_one.2 fun x hx y hy =>
          Set.Subsingleton.anti hc huc (mem_coe.2 hx) (mem_coe.2 hy)
        omega
      · exact ⟨i, rfl⟩
    obtain ⟨i, rfl⟩ := hsub c₁ hc₁ (hu.trans Set.inter_subset_left)
    obtain ⟨i', rfl⟩ := hsub c₂ hc₂ (hu.trans Set.inter_subset_right)
    have hii : i ≠ i' := fun h => hne (by rw [h])
    obtain ⟨v, hvu, hv⟩ := exists_subset_card_eq (s := u) (n := 5) (by omega)
    refine h3 i i' hii v hv ⟨?_, ?_⟩
    · exact coe_subset.1 ((coe_subset.2 hvu).trans (hu.trans Set.inter_subset_left))
    · exact coe_subset.1 ((coe_subset.2 hvu).trans (hu.trans Set.inter_subset_right))

/-! ### Counting -/

/-- The cardinality of a box `∏ T' i` is at most `∏ r i` times that of `∏ T i` when
`|T' i| ≤ r i |T i|` for every `i`. -/
private theorem card_piFinset_le_prod_mul_card {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (T T' : ι → Finset β) (r : ι → ℝ)
    (h : ∀ i, ((T' i).card : ℝ) ≤ r i * (T i).card) :
    ((Fintype.piFinset T').card : ℝ) ≤ (∏ i, r i) * (Fintype.piFinset T).card := by
  simp only [Fintype.card_piFinset]
  push_cast
  rw [← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => h i

/-- On `N` points, `|{c : |c| = a, u ⊆ c}| ≤ C(a, |u|) / C(N, |u|) · C(N, a)` (with equality
when `|u| ≤ a`). -/
private theorem card_filter_superset_le {N : ℕ} (a : ℕ) (u : Finset (Fin N)) :
    (((powersetCard a (univ : Finset (Fin N))).filter (fun c => u ⊆ c)).card : ℝ) ≤
      ((a.choose u.card : ℝ) / N.choose u.card) * N.choose a := by
  rcases le_or_gt u.card a with hua | hua
  · have hN : u.card ≤ N := by simpa using card_le_univ u
    have hpos : (0 : ℝ) < N.choose u.card := by exact_mod_cast Nat.choose_pos hN
    rw [card_filter_powersetCard_subset u univ a (subset_univ u) hua, card_univ,
      Fintype.card_fin]
    have hmul := Nat.choose_mul (n := N) hua
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    have : ((N.choose a * a.choose u.card : ℕ) : ℝ) =
        ((N.choose u.card * (N - u.card).choose (a - u.card) : ℕ) : ℝ) := by rw [hmul]
    push_cast at this
    linarith
  · have : (powersetCard a (univ : Finset (Fin N))).filter (fun c => u ⊆ c) = ∅ := by
      refine filter_eq_empty_iff.2 fun c hc huc => ?_
      have := card_le_card huc
      rw [(mem_powersetCard.1 hc).2] at this
      omega
    rw [this, card_empty, Nat.cast_zero]
    positivity

theorem card_powersetCard_pos {n : ℕ} (b : ℕ) :
    0 < (powersetCard (memberCard n b) (univ : Finset (Fin (n * 2 ^ n)))).card := by
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  exact Nat.choose_pos ((memberCard_le n b).trans (Nat.le_mul_of_pos_right n (Nat.two_pow_pos n)))

theorem card_sampleSpace_pos (n t : ℕ) : (0 : ℝ) < (sampleSpace n t).card := by
  unfold sampleSpace
  rw [Fintype.card_piFinset]
  push_cast
  exact prod_pos fun i _ => by exact_mod_cast card_powersetCard_pos (n := n) i.1

/-- The proportion of tuples in `missEvent n t b S` is `(1 - p_b)ᵗ`, at most. -/
theorem card_missEvent_le {n t : ℕ} (b : Fin (Nat.clog 2 n)) {S : Finset (Fin (n * 2 ^ n))}
    (hS : S.card = threshold n b) :
    ((missEvent n t b S).card : ℝ) ≤
      (1 - ((threshold n b).choose (memberCard n b) : ℝ) /
        (n * 2 ^ n).choose (memberCard n b)) ^ t * (sampleSpace n t).card := by
  classical
  set a := memberCard n b
  set q : ℝ := 1 - ((threshold n b).choose a : ℝ) / (n * 2 ^ n).choose a with hq
  have hNa : (0 : ℝ) < (n * 2 ^ n).choose a := by
    have := card_powersetCard_pos (n := n) b
    rw [card_powersetCard, card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hsN : threshold n b ≤ n * 2 ^ n :=
    Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hq0 : 0 ≤ q := by
    rw [hq, sub_nonneg, div_le_one hNa]
    exact_mod_cast Nat.choose_le_choose a hsN
  have hfilt : (powersetCard a (univ : Finset (Fin (n * 2 ^ n)))).filter (fun c => c ⊆ S) =
      powersetCard a S := by
    ext c
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  have hrow : (((powersetCard a (univ : Finset (Fin (n * 2 ^ n)))).filter
      (fun c => ¬ c ⊆ S)).card : ℝ) = q * (powersetCard a (univ : Finset (Fin (n * 2 ^ n)))).card
      := by
    have h := card_filter_add_card_filter_not
      (s := powersetCard a (univ : Finset (Fin (n * 2 ^ n)))) (p := fun c => c ⊆ S)
    rw [hfilt, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin, hS] at h
    rw [card_powersetCard, card_univ, Fintype.card_fin, hq, sub_mul, one_mul,
      div_mul_cancel₀ _ hNa.ne']
    have h' : ((((powersetCard a (univ : Finset (Fin (n * 2 ^ n)))).filter
        (fun c => ¬ c ⊆ S)).card : ℕ) : ℝ) =
        (((n * 2 ^ n).choose a - (threshold n b).choose a : ℕ) : ℝ) := by
      congr 1; omega
    rw [h', Nat.cast_sub (Nat.choose_le_choose a hsN)]
  have hmain := card_piFinset_le_prod_mul_card
    (fun i : Fin (Nat.clog 2 n) × Fin t => powersetCard (memberCard n i.1) univ)
    (fun i => if i.1 = b then
      (powersetCard (memberCard n i.1) univ).filter (fun c => ¬ c ⊆ S)
      else powersetCard (memberCard n i.1) univ)
    (fun i => if i.1 = b then q else 1) (fun i => by
      by_cases hi : i.1 = b
      · simp only [hi, ite_true]
        exact hrow.le
      · simp only [hi, ite_false, one_mul, le_refl])
  have hprod : ∏ i : Fin (Nat.clog 2 n) × Fin t, (if i.1 = b then q else 1) = q ^ t := by
    rw [Fintype.prod_prod_type]
    have : ∀ x : Fin (Nat.clog 2 n), ∏ _j : Fin t, (if x = b then q else 1) =
        if x = b then q ^ t else 1 := by
      intro x; split_ifs <;> simp
    simp only [this, Fintype.prod_ite_eq']
  rw [hprod] at hmain
  exact hmain

/-- The proportion of tuples in `meetEvent n t i₁ i₂ u`, for `i₁ ≠ i₂` and `|u| = 5`, is at most
`(C(n, 5) / C(N, 5))²`. -/
theorem card_meetEvent_le {n t : ℕ} {i₁ i₂ : Fin (Nat.clog 2 n) × Fin t} (h12 : i₁ ≠ i₂)
    {u : Finset (Fin (n * 2 ^ n))} (hu : u.card = 5) :
    ((meetEvent n t i₁ i₂ u).card : ℝ) ≤
      ((n.choose 5 : ℝ) / (n * 2 ^ n).choose 5) ^ 2 * (sampleSpace n t).card := by
  classical
  set ρ : ℝ := (n.choose 5 : ℝ) / (n * 2 ^ n).choose 5 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hrow : ∀ i : Fin (Nat.clog 2 n) × Fin t,
      (((powersetCard (memberCard n i.1) (univ : Finset (Fin (n * 2 ^ n)))).filter
        (fun c => u ⊆ c)).card : ℝ) ≤
        ρ * (powersetCard (memberCard n i.1) (univ : Finset (Fin (n * 2 ^ n)))).card := by
    intro i
    refine (card_filter_superset_le _ u).trans ?_
    rw [hu, card_powersetCard, card_univ, Fintype.card_fin, hρ]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hc : ((memberCard n i.1).choose 5 : ℝ) ≤ n.choose 5 := by
      exact_mod_cast Nat.choose_le_choose 5 (memberCard_le n i.1)
    exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)
  have hmain := card_piFinset_le_prod_mul_card
    (fun i : Fin (Nat.clog 2 n) × Fin t => powersetCard (memberCard n i.1) univ)
    (fun i => if i = i₁ ∨ i = i₂ then
      (powersetCard (memberCard n i.1) univ).filter (fun c => u ⊆ c)
      else powersetCard (memberCard n i.1) univ)
    (fun i => (if i = i₁ then ρ else 1) * (if i = i₂ then ρ else 1)) (fun i => by
      by_cases h1 : i = i₁
      · subst h1
        simp only [true_or, ite_true, h12, ite_false, mul_one]
        exact hrow _
      · by_cases h2 : i = i₂
        · subst h2
          simp only [h1, or_true, ite_true, ite_false, one_mul]
          exact hrow _
        · simp only [h1, h2, or_self, ite_false, one_mul, le_refl])
  rw [prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq', ← sq] at hmain
  exact hmain

/-- `x (y / x)² = y² / x`. -/
private theorem mul_div_sq_eq (x y : ℝ) : x * (y / x) ^ 2 = y ^ 2 / x := by
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · field_simp

/-- **Existence from the first moment.** If
`∑_b C(N, s_b) (1 - p_b)ᵗ + (⌈log₂ n⌉ t)² C(n, 5)² / C(N, 5) < 1`, with `N = n 2ⁿ`,
`s_b = n 2^{n-b}`, `a_b = ⌈n / b⌉` and `p_b = C(s_b, a_b) / C(N, a_b)` (here `b` runs over
`Fin ⌈log₂ n⌉` and stands for level `b + 1`), then some class on `Fin (n 2ⁿ)` has Properties 1–3
of Eisenstat and Angluin (2006, §4, p. 2). -/
theorem exists_isUnionCoveringDesign_of_lt_one {n t : ℕ}
    (h : ∑ b : Fin (Nat.clog 2 n), (((n * 2 ^ n).choose (threshold n b) : ℝ) *
        (1 - ((threshold n b).choose (memberCard n b) : ℝ) /
          (n * 2 ^ n).choose (memberCard n b)) ^ t) +
      ((Nat.clog 2 n * t : ℕ) : ℝ) ^ 2 * ((n.choose 5 : ℝ) ^ 2 / (n * 2 ^ n).choose 5) < 1) :
    ∃ C, IsUnionCoveringDesign n C := by
  classical
  set Ω := sampleSpace n t with hΩ
  set B2 := (univ : Finset (Fin (Nat.clog 2 n))).biUnion fun b =>
    (powersetCard (threshold n b) (univ : Finset (Fin (n * 2 ^ n)))).biUnion fun S =>
      missEvent n t b S with hB2
  set B3 := (univ : Finset (Fin (Nat.clog 2 n) × Fin t)).offDiag.biUnion fun p =>
    (powersetCard 5 (univ : Finset (Fin (n * 2 ^ n)))).biUnion fun u =>
      meetEvent n t p.1 p.2 u with hB3
  have hpos := card_sampleSpace_pos n t
  -- some tuple avoids all bad events
  obtain ⟨ω, hω, hω2, hω3⟩ : ∃ ω ∈ Ω, ω ∉ B2 ∧ ω ∉ B3 := by
    by_contra hcon
    push Not at hcon
    have hsub : Ω ⊆ B2 ∪ B3 := fun ω hω => by
      by_cases h2 : ω ∈ B2
      · exact mem_union_left _ h2
      · exact mem_union_right _ (hcon ω hω h2)
    have hcard : (Ω.card : ℝ) ≤ B2.card + B3.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have hB2le : (B2.card : ℝ) ≤ (∑ b : Fin (Nat.clog 2 n),
        ((n * 2 ^ n).choose (threshold n b) : ℝ) * (1 - ((threshold n b).choose
          (memberCard n b) : ℝ) / (n * 2 ^ n).choose (memberCard n b)) ^ t) * Ω.card := by
      rw [sum_mul]
      refine (Nat.cast_le.2 card_biUnion_le).trans ?_
      push_cast
      refine sum_le_sum fun b _ => ?_
      refine (Nat.cast_le.2 card_biUnion_le).trans ?_
      push_cast
      calc ∑ S ∈ powersetCard (threshold n b) (univ : Finset (Fin (n * 2 ^ n))),
            ((missEvent n t b S).card : ℝ)
          ≤ ∑ _S ∈ powersetCard (threshold n b) (univ : Finset (Fin (n * 2 ^ n))),
            (1 - ((threshold n b).choose (memberCard n b) : ℝ) /
              (n * 2 ^ n).choose (memberCard n b)) ^ t * Ω.card :=
            sum_le_sum fun S hS => card_missEvent_le b (mem_powersetCard.1 hS).2
        _ = _ := by
            rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hB3le : (B3.card : ℝ) ≤ ((Nat.clog 2 n * t : ℕ) : ℝ) ^ 2 *
        ((n.choose 5 : ℝ) ^ 2 / (n * 2 ^ n).choose 5) * Ω.card := by
      refine (Nat.cast_le.2 card_biUnion_le).trans ?_
      push_cast
      have hinner : ∀ p ∈ (univ : Finset (Fin (Nat.clog 2 n) × Fin t)).offDiag,
          ((((powersetCard 5 (univ : Finset (Fin (n * 2 ^ n)))).biUnion fun u =>
            meetEvent n t p.1 p.2 u).card : ℕ) : ℝ) ≤
          ((n.choose 5 : ℝ) ^ 2 / (n * 2 ^ n).choose 5) * Ω.card := by
        intro p hp
        have hne : p.1 ≠ p.2 := (mem_offDiag.1 hp).2.2
        refine (Nat.cast_le.2 card_biUnion_le).trans ?_
        push_cast
        refine (sum_le_sum fun u hu => card_meetEvent_le hne (mem_powersetCard.1 hu).2).trans ?_
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, mul_div_sq_eq]
      refine (sum_le_sum hinner).trans ?_
      rw [sum_const, nsmul_eq_mul, offDiag_card, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      have hcnt : ((Nat.clog 2 n * t * (Nat.clog 2 n * t) - Nat.clog 2 n * t : ℕ) : ℝ) ≤
          ((Nat.clog 2 n : ℝ) * t) ^ 2 := by
        have : Nat.clog 2 n * t * (Nat.clog 2 n * t) - Nat.clog 2 n * t ≤
            (Nat.clog 2 n * t) ^ 2 := by rw [sq]; omega
        exact_mod_cast this
      have hb : 0 ≤ (n.choose 5 : ℝ) ^ 2 / (n * 2 ^ n).choose 5 * Ω.card := by positivity
      calc _ ≤ ((Nat.clog 2 n : ℝ) * t) ^ 2 *
            ((n.choose 5 : ℝ) ^ 2 / (n * 2 ^ n).choose 5 * Ω.card) :=
            mul_le_mul_of_nonneg_right hcnt hb
        _ = _ := by ring
    have := hcard.trans (add_le_add hB2le hB3le)
    rw [← add_mul] at this
    nlinarith
  rw [mem_biUnion] at hω2 hω3
  push Not at hω2 hω3
  refine ⟨designOf ω, isUnionCoveringDesign_designOf hω (fun b S hS => ?_) ?_⟩
  · have hS' : S ∈ powersetCard (threshold n b) univ := mem_powersetCard.2 ⟨subset_univ _, hS⟩
    have hnot : ω ∉ missEvent n t b S := by
      intro hm
      exact hω2 b (mem_univ _) (mem_biUnion.2 ⟨S, hS', hm⟩)
    unfold missEvent at hnot
    rw [Fintype.mem_piFinset] at hnot
    push Not at hnot
    obtain ⟨⟨b', j⟩, hi⟩ := hnot
    have hωi := Fintype.mem_piFinset.1 hω (b', j)
    by_cases hb : b' = b
    · subst hb
      refine ⟨j, ?_⟩
      simp only [ite_true, mem_filter, not_and, not_not] at hi
      exact hi hωi
    · simp only [hb, ite_false] at hi
      exact absurd hωi hi
  · intro i i' hii u hu ⟨hui, hui'⟩
    have hp : (i, i') ∈ (univ : Finset (Fin (Nat.clog 2 n) × Fin t)).offDiag :=
      mem_offDiag.2 ⟨mem_univ _, mem_univ _, hii⟩
    refine hω3 (i, i') hp (mem_biUnion.2 ⟨u, mem_powersetCard.2 ⟨subset_univ _, hu⟩, ?_⟩)
    unfold meetEvent
    rw [Fintype.mem_piFinset]
    intro x
    have hωx := Fintype.mem_piFinset.1 hω x
    by_cases hx : x = i ∨ x = i'
    · simp only [hx, ite_true, mem_filter]
      rcases hx with rfl | rfl
      · exact ⟨hωx, hui⟩
      · exact ⟨hωx, hui'⟩
    · simp only [hx, ite_false]
      exact hωx

/-! ### Asymptotics -/

/-- The paper's lower bound on `p` (p. 4): if `N = s 2^b`, `2 a² ≤ s` and `2^{a b} ≤ N`, then
`C(s, a) / C(N, a) ≥ 1 / (2 N)`. -/
theorem inv_two_mul_le_choose_div_choose {s a b N : ℕ} (hN : s * 2 ^ b = N)
    (has : 2 * a ^ 2 ≤ s) (hab : 2 ^ (a * b) ≤ N) :
    1 / (2 * N : ℝ) ≤ (s.choose a : ℝ) / N.choose a := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans Nat.one_le_two_pow hab
  have hs0 : (0 : ℝ) < s := by
    have : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h, zero_mul] at hN
        rw [← hN] at hab
        exact absurd hab (Nat.not_le.2 (Nat.two_pow_pos _))
      · exact h
    exact_mod_cast this
  have has' : (2 * a ^ 2 : ℝ) ≤ s := by exact_mod_cast has
  have ha_s : (a : ℝ) ≤ s := by
    have : a ≤ s := by nlinarith
    exact_mod_cast this
  have hNa : (0 : ℝ) < N.choose a := by
    have : a ≤ N := by
      have h1 : a ≤ s := by nlinarith
      have h2 : s ≤ N := by rw [← hN]; exact Nat.le_mul_of_pos_right s (Nat.two_pow_pos b)
      omega
    exact_mod_cast Nat.choose_pos this
  -- `C(s, a) / C(N, a) ≥ ((s - a) / N) ^ a`
  have h1 : (((s - a : ℝ)) / N) ^ a ≤ (s.choose a : ℝ) / N.choose a := by
    have hlow := Nat.pow_le_choose (α := ℝ) a s
    have hup := Nat.choose_le_pow_div (α := ℝ) a N
    have hfac : (0 : ℝ) < a.factorial := by exact_mod_cast a.factorial_pos
    have has_nat : a ≤ s := by exact_mod_cast ha_s
    have hcast : (s - a : ℝ) ≤ ((s + 1 - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast; linarith
    rw [le_div_iff₀ hNa]
    calc ((s - a : ℝ) / N) ^ a * N.choose a
        ≤ ((s - a : ℝ) / N) ^ a * ((N : ℝ) ^ a / a.factorial) :=
          mul_le_mul_of_nonneg_left hup (by
            exact pow_nonneg (div_nonneg (by linarith) (by linarith)) a)
      _ = (s - a : ℝ) ^ a / a.factorial := by
          rw [div_pow]; field_simp
      _ ≤ ((s + 1 - a : ℕ) : ℝ) ^ a / a.factorial :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hcast a) hfac.le
      _ ≤ s.choose a := hlow
  -- `((s - a) / N) ^ a = (1 - a / s) ^ a / 2 ^ (a b)`
  have h2 : (((s - a : ℝ)) / N) ^ a = (1 - a / s) ^ a / (2 : ℝ) ^ (a * b) := by
    have hNr : (N : ℝ) = s * 2 ^ b := by rw [← hN]; push_cast; ring
    rw [hNr, pow_mul', ← div_pow]
    congr 1
    field_simp
  -- Bernoulli
  have h3 : (1 : ℝ) / 2 ≤ (1 - a / s) ^ a := by
    have hb := one_add_mul_le_pow (a := -(a / s : ℝ)) (by
      have : (a : ℝ) / s ≤ 1 := (div_le_one hs0).2 ha_s
      linarith) a
    have : (a : ℝ) * (a / s) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hs0]; nlinarith
    rw [← sub_eq_add_neg] at hb
    nlinarith
  have h4 : (2 : ℝ) ^ (a * b) ≤ N := by exact_mod_cast hab
  calc 1 / (2 * N : ℝ) = (1 / 2) / N := by ring
    _ ≤ (1 - a / s) ^ a / (2 : ℝ) ^ (a * b) :=
        div_le_div₀ (by linarith) h3 (by positivity) h4
    _ = (((s - a : ℝ)) / N) ^ a := h2.symm
    _ ≤ _ := h1

/-- `L ≤ n` and `2^{L - 1} < n` for `L = ⌈log₂ n⌉`, `n ≥ 2`. -/
private theorem clog_facts {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 n ≤ n ∧ 1 ≤ Nat.clog 2 n ∧ 2 ^ (Nat.clog 2 n - 1) < n :=
  ⟨Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le, Nat.clog_pos (by norm_num) (by omega),
    by simpa using Nat.pow_pred_clog_lt_self (b := 2) (x := n) (by omega)⟩

/-- **The first-moment quantity is small.** With `t = 4 (n 2ⁿ)²`, the quantity of
`exists_isUnionCoveringDesign_of_lt_one` is below `1` whenever `n ≥ 3`, `4 n² ≤ 2ⁿ` and
`122880 n¹¹ < 2ⁿ`. -/
theorem firstMoment_lt_one {n : ℕ} (hn : 3 ≤ n) (h2 : 4 * n ^ 2 ≤ 2 ^ n)
    (h11 : 122880 * n ^ 11 < 2 ^ n) :
    ∑ b : Fin (Nat.clog 2 n), (((n * 2 ^ n).choose (threshold n b) : ℝ) *
        (1 - ((threshold n b).choose (memberCard n b) : ℝ) /
          (n * 2 ^ n).choose (memberCard n b)) ^ (4 * (n * 2 ^ n) ^ 2)) +
      ((Nat.clog 2 n * (4 * (n * 2 ^ n) ^ 2) : ℕ) : ℝ) ^ 2 *
        ((n.choose 5 : ℝ) ^ 2 / (n * 2 ^ n).choose 5) < 1 := by
  obtain ⟨hLn, hL1, hLpow⟩ := clog_facts (n := n) (by omega)
  set L := Nat.clog 2 n with hL
  set N := n * 2 ^ n with hNdef
  have hN : (N : ℝ) = n * 2 ^ n := by rw [hNdef]; push_cast; ring
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hNge : (8 : ℝ) ≤ N := by
    have : 8 ≤ N := by
      rw [hNdef]
      have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      nlinarith
    exact_mod_cast this
  -- the covering terms
  have hterm : ∀ b : Fin L, ((N.choose (threshold n b) : ℝ) *
      (1 - ((threshold n b).choose (memberCard n b) : ℝ) / N.choose (memberCard n b)) ^
        (4 * N ^ 2)) ≤ exp (-(N : ℝ)) := by
    intro b
    set s := threshold n b with hs
    set a := memberCard n b with ha
    have hbL : (b : ℕ) + 1 ≤ L := b.2
    have hsN : s * 2 ^ ((b : ℕ) + 1) = N := by
      rw [hs, threshold, hNdef, mul_assoc, ← pow_add]
      congr 2; omega
    have h2b : 2 ^ ((b : ℕ) + 1) ≤ 2 * n := by
      have : 2 ^ (b : ℕ) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]; omega
    have hs2 : 2 ^ n ≤ 2 * s := by
      have h' : N ≤ s * (2 * n) := hsN ▸ Nat.mul_le_mul_left s h2b
      rw [hNdef] at h'
      have : n * 2 ^ n ≤ n * (2 * s) := by nlinarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have has : 2 * a ^ 2 ≤ s := by
      have : a ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (memberCard_le n b) 2
      omega
    have hab : 2 ^ (a * ((b : ℕ) + 1)) ≤ N := by
      have h1 : a * ((b : ℕ) + 1) ≤ n + b := memberCard_mul_le n b
      have h3 : 2 ^ (b : ℕ) ≤ n := by
        have : 2 ^ (b : ℕ) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      calc 2 ^ (a * ((b : ℕ) + 1)) ≤ 2 ^ (n + b) := Nat.pow_le_pow_right (by norm_num) h1
        _ = 2 ^ n * 2 ^ (b : ℕ) := pow_add _ _ _
        _ ≤ 2 ^ n * n := Nat.mul_le_mul_left _ h3
        _ = N := by rw [hNdef, mul_comm]
    have hp := inv_two_mul_le_choose_div_choose hsN has hab
    set p : ℝ := (s.choose a : ℝ) / N.choose a with hpdef
    have hN0 : (0 : ℝ) < N := by linarith
    have hp1 : p ≤ 1 := by
      have hNa : (0 : ℝ) < N.choose a := by
        have : a ≤ N := (memberCard_le n b).trans (Nat.le_mul_of_pos_right n (Nat.two_pow_pos n))
        exact_mod_cast Nat.choose_pos this
      rw [hpdef, div_le_one hNa]
      have : s ≤ N := by rw [← hsN]; exact Nat.le_mul_of_pos_right s (Nat.two_pow_pos _)
      exact_mod_cast Nat.choose_le_choose a this
    have hq : (1 - p) ^ (4 * N ^ 2) ≤ exp (-(2 * N : ℝ)) := by
      calc (1 - p) ^ (4 * N ^ 2) ≤ exp (-p) ^ (4 * N ^ 2) :=
            pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg p) _
        _ = exp (-p * (4 * N ^ 2 : ℕ)) := by rw [← exp_natCast_mul]; ring_nf
        _ ≤ exp (-(2 * N : ℝ)) := by
            refine exp_le_exp.2 ?_
            have : (2 * N : ℝ) ≤ p * (4 * N ^ 2 : ℕ) := by
              push_cast
              have := mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ 4 * N ^ 2)
              have e : 1 / (2 * N : ℝ) * (4 * N ^ 2) = 2 * N := by field_simp; ring
              linarith
            linarith
    have hc : (N.choose s : ℝ) ≤ exp N := by
      calc (N.choose s : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.choose_le_two_pow N s
        _ ≤ exp 1 ^ N := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) N
        _ = exp N := exp_one_pow N
    calc (N.choose s : ℝ) * (1 - p) ^ (4 * N ^ 2) ≤ exp N * exp (-(2 * N : ℝ)) :=
          mul_le_mul hc hq (by positivity) (by positivity)
      _ = exp (-(N : ℝ)) := by rw [← exp_add]; ring_nf
  have hA : ∑ b : Fin L, ((N.choose (threshold n b) : ℝ) *
      (1 - ((threshold n b).choose (memberCard n b) : ℝ) / N.choose (memberCard n b)) ^
        (4 * N ^ 2)) < 1 / 2 := by
    refine (sum_le_sum fun b _ => hterm b).trans_lt ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hLr : (L : ℝ) ≤ n := by exact_mod_cast hLn
    have hexp : (2 * n : ℝ) < exp N := by
      have : (2 * n : ℝ) < N := by
        rw [hN]
        have : (4 : ℝ) ≤ 2 ^ n := by
          have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        nlinarith
      linarith [add_one_le_exp (N : ℝ)]
    rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    nlinarith
  -- the intersection term
  have hB : ((L * (4 * N ^ 2) : ℕ) : ℝ) ^ 2 * ((n.choose 5 : ℝ) ^ 2 / N.choose 5) < 1 / 2 := by
    have hC5 : ((N - 4 : ℝ)) ^ 5 / 120 ≤ N.choose 5 := by
      have := Nat.pow_le_choose (α := ℝ) 5 N
      have hN4 : ((N + 1 - 5 : ℕ) : ℝ) = N - 4 := by
        have : 5 ≤ N + 1 := by
          have : (5 : ℝ) ≤ N + 1 := by linarith
          exact_mod_cast this
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hN4] at this
      simpa [Nat.factorial] using this
    have hN4 : (N : ℝ) ^ 5 / 32 ≤ (N - 4 : ℝ) ^ 5 := by
      have : (N : ℝ) / 2 ≤ N - 4 := by linarith
      calc (N : ℝ) ^ 5 / 32 = (N / 2) ^ 5 := by ring
        _ ≤ (N - 4 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) this 5
    have hD : (N : ℝ) ^ 5 / 3840 ≤ N.choose 5 := by linarith
    have hDpos : (0 : ℝ) < N.choose 5 := by
      have : (0 : ℝ) < (N : ℝ) ^ 5 / 3840 := by positivity
      linarith
    have hn5 : (n.choose 5 : ℝ) ≤ (n : ℝ) ^ 5 := by exact_mod_cast Nat.choose_le_pow n 5
    have hLt : ((L * (4 * N ^ 2) : ℕ) : ℝ) ≤ n * (4 * N ^ 2) := by
      push_cast
      have hLr : (L : ℝ) ≤ n := by exact_mod_cast hLn
      exact mul_le_mul_of_nonneg_right hLr (by positivity)
    have h11' : (122880 : ℝ) * n ^ 11 < 2 ^ n := by exact_mod_cast h11
    have hnum : ((L * (4 * N ^ 2) : ℕ) : ℝ) ^ 2 * (n.choose 5 : ℝ) ^ 2 ≤
        (n * (4 * N ^ 2)) ^ 2 * ((n : ℝ) ^ 5) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hLt 2)
        (pow_le_pow_left₀ (by positivity) hn5 2) (by positivity) (by positivity)
    rw [← mul_div_assoc, div_lt_iff₀ hDpos]
    refine lt_of_le_of_lt hnum ?_
    -- `(4 n N²)² n¹⁰ < N⁵ / 7680 ≤ C(N, 5) / 2`
    have hkey : (n * (4 * N ^ 2) : ℝ) ^ 2 * ((n : ℝ) ^ 5) ^ 2 * 7680 < (N : ℝ) ^ 5 := by
      have hn0 : (0 : ℝ) < n := by linarith
      have e1 : (n * (4 * N ^ 2) : ℝ) ^ 2 * ((n : ℝ) ^ 5) ^ 2 * 7680 =
          (122880 * n ^ 11) * (n * N ^ 4) := by ring
      have e2 : (N : ℝ) ^ 5 = 2 ^ n * (n * N ^ 4) := by rw [pow_succ, hN]; ring
      rw [e1, e2]
      exact mul_lt_mul_of_pos_right h11' (by positivity)
    linarith
  linarith

/-- **Eisenstat and Angluin (2006), §§4–5, pp. 2–5.** For all large `n`, some class on `n 2ⁿ`
points has Properties 1–3 (`IsUnionCoveringDesign`). -/
theorem unionCoveringDesignsExist_aux : UnionCoveringDesignsExist := by
  have e2 := (tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  have e11 := (tendsto_pow_const_div_const_pow_of_one_lt 11 one_lt_two).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 122880 by norm_num))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (e2.and (e11.and (eventually_ge_atTop 3)))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h2, h11, h3⟩ := hn₀ n hn
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_lt_iff₀ hp] at h2 h11
  have h2' : 4 * n ^ 2 ≤ 2 ^ n := by
    have : (4 * n ^ 2 : ℝ) ≤ 2 ^ n := by linarith
    exact_mod_cast this
  have h11' : 122880 * n ^ 11 < 2 ^ n := by
    have : (122880 * n ^ 11 : ℝ) < 2 ^ n := by linarith
    exact_mod_cast this
  exact exists_isUnionCoveringDesign_of_lt_one (firstMoment_lt_one h3 h2' h11')

end EisenstatAngluin

open Real

variable {α : Type*}

/-- **Eisenstat and Angluin (2006), §§4–5, pp. 2–5**: the designs of §4 exist for all large `n`
(the random construction of §5, carried out by counting). -/
theorem unionCoveringDesignsExist : UnionCoveringDesignsExist :=
  EisenstatAngluin.unionCoveringDesignsExist_aux

/-- **Eisenstat and Angluin (2006), Theorem 1, p. 1**, without hypotheses: there is `c > 0` such
that for all `d ≥ 5` and `k ≥ 1` some class shattering no set of more than `d` points
(VC-dimension at most `d`) has a k-fold union shattering a set of at least `c d k log₂ k`
points. With `vcDim_kUnion_le` this shows that the order `d k log k` is attained. This is
`exists_shatters_kUnion_ge_mul_log` (the same statement, conditional on
`UnionCoveringDesignsExist`) applied to `unionCoveringDesignsExist`. -/
theorem exists_shatters_kUnion_ge_mul_logb :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 5 ≤ d → ∀ k : ℕ, 1 ≤ k →
      ∃ (β : Type) (C : Set (Set β)), (∀ s : Finset β, Shatters C s → s.card ≤ d) ∧
        ∃ s : Finset β, Shatters (kUnion C k) s ∧ c * d * k * logb 2 k ≤ s.card :=
  exists_shatters_kUnion_ge_mul_log unionCoveringDesignsExist

/-- The k-fold intersection of the complements is the class of complements of the k-fold
unions. -/
theorem kInter_compl_image (C : Set (Set α)) (k : ℕ) :
    kInter (compl '' C) k = compl '' kUnion C k := by
  ext u
  constructor
  · rintro ⟨A, hA, rfl⟩
    choose B hB hBA using hA
    refine ⟨⋃ i, B i, ⟨B, hB, rfl⟩, ?_⟩
    rw [Set.compl_iUnion]
    exact Set.iInter_congr hBA
  · rintro ⟨v, ⟨B, hB, rfl⟩, rfl⟩
    exact ⟨fun i => (B i)ᶜ, fun i => ⟨B i, hB i, rfl⟩, (Set.compl_iUnion B).symm⟩

/-- **Eisenstat and Angluin (2006), §6, p. 5** (intersections, by complementation): there is
`c > 0` such that for all `d ≥ 5` and `k ≥ 1` some class shattering no set of more than `d`
points has a k-fold intersection shattering a set of at least `c d k log₂ k` points. -/
theorem exists_shatters_kInter_ge_mul_logb :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 5 ≤ d → ∀ k : ℕ, 1 ≤ k →
      ∃ (β : Type) (C : Set (Set β)), (∀ s : Finset β, Shatters C s → s.card ≤ d) ∧
        ∃ s : Finset β, Shatters (kInter C k) s ∧ c * d * k * logb 2 k ≤ s.card := by
  obtain ⟨c, hc, h⟩ := exists_shatters_kUnion_ge_mul_logb
  refine ⟨c, hc, fun d hd k hk => ?_⟩
  obtain ⟨β, C, hC, s, hs, hcard⟩ := h d hd k hk
  refine ⟨β, compl '' C, fun u hu => hC u (shatters_compl_iff.1 hu), s, ?_, hcard⟩
  rw [kInter_compl_image]
  exact hs.compl

/-! ### Non-vacuity -/

private lemma exists_design_of_numerical_bounds {n : ℕ} (hn : 3 ≤ n)
    (h2 : 4 * n ^ 2 ≤ 2 ^ n) (h11 : 122880 * n ^ 11 < 2 ^ n) :
    ∃ C, IsUnionCoveringDesign n C :=
  EisenstatAngluin.exists_isUnionCoveringDesign_of_lt_one
    (EisenstatAngluin.firstMoment_lt_one hn h2 h11)

/-- Non-vacuity at a fixed size: `n = 100` meets the numerical hypotheses of
`EisenstatAngluin.firstMoment_lt_one`, so a class with Properties 1–3 exists on `100 · 2¹⁰⁰`
points. -/
example : ∃ C, IsUnionCoveringDesign 100 C :=
  exists_design_of_numerical_bounds (n := 100) (by norm_num) (by norm_num) (by norm_num)

end EmpiricalProcess
