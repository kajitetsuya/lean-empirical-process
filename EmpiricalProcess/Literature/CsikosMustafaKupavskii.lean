/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.UnionLowerBound
import EmpiricalProcess.VC.Subgraph

/-!
# Half-spaces: the lower bound of Csikós, Mustafa and Kupavskii

Csikós, Mustafa and Kupavskii (2019, Theorem 1 (a), p. 3) show that for `d ≥ 4` and every `k`
some finite set of points of `ℝ^d` is shattered by the k-fold unions of half-spaces and has
`Ω(d k log k)` points. Their proof (§3, pp. 4–6) has three steps:

1. a family of axis-parallel boxes in `ℝ^{d/2}` (their Lemma 3, p. 4, attributed to Kupavskii et
   al. 2016, Lemma 2, whose published statement is weaker; the paper remarks that the stronger
   form is implicit in that proof);
2. the duality `φ(B) ∈ ψ(q) ↔ q ∈ B` between boxes `B = ∏ [x_i, x_i']` of `ℝ^{d/2}` and points
   `φ(B) = (x_1, 1/x_1', …)` of `ℝ^d`, and between points `q` and anchored boxes
   `ψ(q) = ∏ [0, q_i] × [0, 1/q_i]` (Propositions 4 and 5, p. 5);
3. a rescaling of each coordinate after which every anchored box `∏ [0, b_i]` agrees on the point
   set with the half-space `∑ x_i / b_i ≤ d` (their (3) and (4), pp. 5–6).

Steps 2 and 3 are proved here, in general form; step 1 enters as the hypothesis
`KupavskiiBoxLemma`.

## Main results

* `realizes_halfSpaces_of_lowerOrthants` (step 3): if the k-fold unions of lower orthants
  `{y | y ≤ b}` of `ℝ^ι` pick out every pattern on labelled points `x j`, then the k-fold unions
  of closed half-spaces pick out every pattern on rescaled points (coordinate `i` of `x j` is
  replaced by `(|ι| + 1)^r`, `r` its rank among the values of coordinate `i`). No positivity or
  gap condition is assumed: the rescaling produces both.
* `realizes_lowerOrthants_extend`: the same for orthants after padding coordinates with `0`
  (from `ℝ^{2 ⌊d/2⌋}` to `ℝ^d`).
* `realizes_lowerOrthants_of_boxHitting` (step 2): a family of `M` boxes with positive
  coordinates such that for every set `S` of boxes at most `m ≤ k` points hit every box outside
  `S` and none in `S` (`BoxHitting`) gives `M` points of `ℝ^{d' × 2}` on which the k-fold unions
  of lower orthants pick out every pattern.
* `exists_shatters_kUnion_closedHalfSpaces` (Theorem 1 (a)), from `KupavskiiBoxLemma`: for all
  `d ≥ 4` and `k ≥ 1` some finite `P ⊆ ℝ^d` with `|P| ≥ d k log₂ k / 32` is shattered by the
  k-fold unions of closed half-spaces.

## Hypothesis

`KupavskiiBoxLemma` is the weaker half of Csikós, Mustafa and Kupavskii (2019), Lemma 3, p. 4:
for `n, d' ≥ 2` there are `(d' − 1)(n + 1) 2^{n−2}` boxes in `ℝ^{d'}` such that for every subset
`S` of them some `2^{n−1}` points meet every box outside `S` (the lemma says: exactly once) and no
box in `S`. Positive coordinates are obtained by translation, as in the paper (p. 4). The paper
states that the published lemma (Kupavskii et al. 2016, Lemma 2) is weaker and that the form used
is implicit in its proof. The hypothesis is therefore used as stated by Csikós, Mustafa and
Kupavskii and has not been checked against its original source. `boxHitting_const` shows that
`BoxHitting` is satisfiable (with `m = M`, `d' ≥ 1`). The hypothesis holds for `d' = 2`
(`kupavskiiBoxLemma_two`), and Theorem 1 (a)–(c) holds without it
(`exists_large_shatters_kUnion_closedHalfSpaces` and its companions), by a dyadic family of boxes
with a smaller count for `d' ≥ 3`; both are in
`EmpiricalProcess.Literature.CsikosMustafaKupavskiiBoxes`.

## Deviations from the source

* Half-spaces are closed with nonzero normal. The paper's remark that open half-spaces give the
  same (Remark 2, p. 3) and parts (b)–(c) of Theorem 1 (intersections, symmetric differences) are
  in `EmpiricalProcess.Literature.CsikosMustafaKupavskiiHalfSpaces` and
  `EmpiricalProcess.Literature.CsikosMustafaKupavskiiBoxes`; for symmetric differences the paper
  uses the "exactly once" part of Lemma 3.
* The rescaling is by ranks, `x_i ↦ (|ι| + 1)^{rank}`, which gives the paper's gap condition (3)
  with ratio `|ι| + 1 > d`; the paper rescales without fixing a map.
* The paper's count `(⌊d/2⌋ − 1) log k 2^{log k − 1}` is read with `n = ⌊log₂ k⌋ + 1` (p. 4); the
  constant `1/32` is derived here. The bound is stated with `d`, not with the VC-dimension `d + 1`
  of half-spaces (`vcDim_closedHalfSpaces`).
* For odd `d` the paper uses the even dimension `d − 1` (p. 4); here the points of `ℝ^{2⌊d/2⌋}`
  are padded with zero coordinates.

## References

M. Csikós, N. H. Mustafa and A. Kupavskii (2019), *Tight lower bounds on the VC-dimension of
geometric set systems*, J. Mach. Learn. Res. 20, 1–8: Theorem 1, p. 3; Lemma 3, p. 4;
Propositions 4 and 5, p. 5; the half-space step (3)–(4), pp. 5–6.
-/

namespace EmpiricalProcess

namespace CsikosMustafaKupavskii

open Finset Real

variable {ι ι' J : Type*}

/-! ### Classes and patterns -/

/-- The lower orthants `{y | y ≤ b}` of `ℝ^ι`. -/
def lowerOrthants (ι : Type*) : Set (Set (ι → ℝ)) := {u | ∃ b : ι → ℝ, Set.Iic b = u}

/-- The closed half-spaces `{y | ∑ i, w i y i ≤ c}`, `w ≠ 0`, of `ℝ^ι`. -/
def closedHalfSpaces (ι : Type*) [Fintype ι] : Set (Set (ι → ℝ)) :=
  {u | ∃ w : ι → ℝ, w ≠ 0 ∧ ∃ c : ℝ, {y | ∑ i, w i * y i ≤ c} = u}

/-- `C` picks out every pattern on the labelled points `x j`. -/
def Realizes {β : Type*} (C : Set (Set β)) (x : J → β) : Prop :=
  ∀ T : Finset J, ∃ c ∈ C, ∀ j, x j ∈ c ↔ j ∈ T

theorem Realizes.injective {β : Type*} {C : Set (Set β)} {x : J → β} (h : Realizes C x) :
    Function.Injective x := by
  classical
  intro p q hpq
  obtain ⟨c, -, hc⟩ := h {p}
  have : x p ∈ c := (hc p).2 (mem_singleton_self p)
  rw [hpq] at this
  exact (mem_singleton.1 ((hc q).1 this)).symm

/-- Labelled points on which `C` picks out every pattern form a shattered set of `|J|` points. -/
theorem Realizes.exists_shatters [Fintype J] {β : Type*} {C : Set (Set β)} {x : J → β}
    (h : Realizes C x) :
    ∃ P : Finset β, Shatters C P ∧ P.card = Fintype.card J := by
  classical
  refine ⟨univ.image x, shatters_image_of_forall fun t _ => ?_, ?_⟩
  · obtain ⟨c, hc, h'⟩ := h t
    exact ⟨c, hc, fun p _ => h' p⟩
  · rw [card_image_of_injective _ h.injective, card_univ]

/-- Members of `kUnion C k` are unions `⋃ l, A l` with `A l ∈ C`. -/
theorem kUnion_iUnion_mem {α : Type*} {C : Set (Set α)} {k : ℕ} (A : Fin k → Set α)
    (hA : ∀ l, A l ∈ C) : (⋃ l, A l) ∈ kUnion C k := ⟨A, hA, rfl⟩

/-- For `1 ≤ j ≤ k`, `kUnion C j ⊆ kUnion C k` (repeat a member). -/
theorem kUnion_mono_of_one_le {α : Type*} {C : Set (Set α)} {j k : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ k) : kUnion C j ⊆ kUnion C k := by
  rintro u ⟨A, hA, rfl⟩
  refine mem_kUnion.2 ⟨fun l => if h : (l : ℕ) < j then A ⟨l, h⟩ else A ⟨0, hj⟩,
    fun l => by dsimp only; split_ifs <;> exact hA _, ?_⟩
  ext y
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨l, hl⟩
    split_ifs at hl
    · exact ⟨_, hl⟩
    · exact ⟨_, hl⟩
  · rintro ⟨l, hl⟩
    refine ⟨⟨l, by omega⟩, ?_⟩
    simp only [Fin.is_lt, dite_true]
    exact hl

/-- A union of `|F| ≥ 1` lower orthants is in `kUnion (lowerOrthants ι) |F|`. -/
theorem biUnion_Iic_mem_kUnion (F : Finset (ι → ℝ)) (hF : F.Nonempty) :
    (⋃ b ∈ F, Set.Iic b) ∈ kUnion (lowerOrthants ι) F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => exact absurd hF (by simp)
  | insert a F ha ih =>
    rw [Finset.set_biUnion_insert, card_insert_of_notMem ha]
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simpa using subset_kUnion (C := lowerOrthants ι) le_rfl
        (show Set.Iic a ∈ lowerOrthants ι from ⟨a, rfl⟩)
    · have h1 : Set.Iic a ∈ kUnion (lowerOrthants ι) 1 := subset_kUnion le_rfl ⟨a, rfl⟩
      have := union_mem_kUnion (ih hne) h1
      rwa [Set.union_comm] at this

/-! ### Step 3: from lower orthants to half-spaces -/

section Rescale

variable [Fintype J] (x : J → ι → ℝ)

/-- The rank of `v` among the values of coordinate `i`. -/
noncomputable def coordRank (i : ι) (v : ℝ) : ℕ :=
  ((univ.image fun j => x j i).filter (· < v)).card

/-- The rescaled points: coordinate `i` of `x j` becomes `(|ι| + 1)^{rank}`. -/
noncomputable def rescaled [Fintype ι] (j : J) (i : ι) : ℝ :=
  ((Fintype.card ι : ℝ) + 1) ^ coordRank x i (x j i)

theorem rescaled_pos [Fintype ι] (j : J) (i : ι) : 0 < rescaled x j i := by
  unfold rescaled; positivity

theorem coordRank_lt {j j' : J} {i : ι} (h : x j i < x j' i) :
    coordRank x i (x j i) < coordRank x i (x j' i) := by
  classical
  unfold coordRank
  refine card_lt_card ⟨fun v hv => ?_, fun hsub => ?_⟩
  · rw [mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.trans h⟩
  · have hmem : x j i ∈ (univ.image fun j => x j i).filter (· < x j' i) :=
      mem_filter.2 ⟨mem_image.2 ⟨j, mem_univ _, rfl⟩, h⟩
    exact absurd (mem_filter.1 (hsub hmem)).2 (lt_irrefl _)

/-- The gap: `x j i < x j' i` gives `(|ι| + 1) · rescaled j i ≤ rescaled j' i`. -/
theorem mul_rescaled_le [Fintype ι] {j j' : J} {i : ι} (h : x j i < x j' i) :
    ((Fintype.card ι : ℝ) + 1) * rescaled x j i ≤ rescaled x j' i := by
  unfold rescaled
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)])
    (coordRank_lt x h)

/-- Every lower orthant agrees on the labelled points with a closed half-space on the rescaled
points (Csikós, Mustafa and Kupavskii 2019, (4), p. 6). -/
theorem exists_halfSpace_iff [Fintype ι] [Nonempty ι] (b : ι → ℝ) :
    ∃ H ∈ closedHalfSpaces ι, ∀ j, rescaled x j ∈ H ↔ x j ≤ b := by
  classical
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  set D : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  by_cases hall : ∀ i, ∃ j, x j i ≤ b i
  · have hne : ∀ i, (univ.filter fun j => x j i ≤ b i).Nonempty := fun i => by
      obtain ⟨j, hj⟩ := hall i
      exact ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩
    set β : ι → ℝ := fun i => (univ.filter fun j => x j i ≤ b i).sup' (hne i)
      fun j => rescaled x j i with hβ
    have hβpos : ∀ i, 0 < β i := fun i => by
      obtain ⟨j, hj⟩ := hne i
      exact (rescaled_pos x j i).trans_le (le_sup' (fun j => rescaled x j i) hj)
    refine ⟨{y | ∑ i, (β i)⁻¹ * y i ≤ D}, ⟨fun i => (β i)⁻¹, fun h0 => ?_, D, rfl⟩,
      fun j => ?_⟩
    · have := congrFun h0 i₀
      exact (inv_pos.2 (hβpos i₀)).ne' this
    constructor
    · intro hsum
      by_contra hle
      have : ∃ i, b i < x j i := by
        by_contra hc
        push Not at hc
        exact hle fun i => hc i
      obtain ⟨i, hi⟩ := this
      obtain ⟨j', hj', hβj'⟩ := exists_mem_eq_sup' (hne i) fun j => rescaled x j i
      have hj'b : x j' i ≤ b i := (mem_filter.1 hj').2
      have hgap := mul_rescaled_le x (lt_of_le_of_lt hj'b hi)
      have hterm : D + 1 ≤ (β i)⁻¹ * rescaled x j i := by
        rw [le_inv_mul_iff₀ (hβpos i), show β i = rescaled x j' i from hβj']
        linarith
      have hsingle : (β i)⁻¹ * rescaled x j i ≤ ∑ i, (β i)⁻¹ * rescaled x j i :=
        single_le_sum (f := fun i => (β i)⁻¹ * rescaled x j i)
          (fun i _ => mul_nonneg (inv_pos.2 (hβpos i)).le (rescaled_pos x j i).le) (mem_univ i)
      have : ∑ i, (β i)⁻¹ * rescaled x j i ≤ D := hsum
      linarith
    · intro hle
      show ∑ i, (β i)⁻¹ * rescaled x j i ≤ D
      calc ∑ i, (β i)⁻¹ * rescaled x j i ≤ ∑ _i : ι, (1 : ℝ) := by
            refine sum_le_sum fun i _ => ?_
            rw [inv_mul_le_one₀ (hβpos i)]
            exact le_sup' (fun j => rescaled x j i) (mem_filter.2 ⟨mem_univ _, hle i⟩)
        _ = D := by simp [hD]
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    refine ⟨{y | ∑ i', (Pi.single i (1 : ℝ) : ι → ℝ) i' * y i' ≤ 0},
      ⟨Pi.single i 1, fun h0 => ?_, 0, rfl⟩, fun j => ?_⟩
    · have := congrFun h0 i
      simp at this
    · simp only [Set.mem_ofPred_eq, Pi.single_apply, ite_mul, one_mul, zero_mul,
        sum_ite_eq', mem_univ, ite_true]
      constructor
      · intro h; exact absurd h (not_le.2 (rescaled_pos x j i))
      · intro h; exact absurd (h i) (not_le.2 (hi j))

/-- **Step 3** (Csikós, Mustafa and Kupavskii 2019, pp. 5–6): if the k-fold unions of lower
orthants of `ℝ^ι` pick out every pattern on the points `x j`, the k-fold unions of closed
half-spaces pick out every pattern on the rescaled points. -/
theorem realizes_halfSpaces_of_lowerOrthants [Fintype ι] [Nonempty ι] {k : ℕ}
    (h : Realizes (kUnion (lowerOrthants ι) k) x) :
    Realizes (kUnion (closedHalfSpaces ι) k) (rescaled x) := by
  intro T
  obtain ⟨c, ⟨A, hA, rfl⟩, hc⟩ := h T
  choose b hb using hA
  choose H hH hHb using fun l => exists_halfSpace_iff x (b l)
  refine ⟨⋃ l, H l, kUnion_iUnion_mem H hH, fun j => ?_⟩
  rw [← hc j]
  simp only [Set.mem_iUnion, hHb, ← hb, Set.mem_Iic]

end Rescale

/-! ### Padding coordinates -/

/-- Padding coordinates with `0` along an injection `e : ι → ι'` preserves the patterns of
lower orthants. -/
theorem realizes_lowerOrthants_extend {e : ι → ι'} (he : Function.Injective e) {k : ℕ}
    {x : J → ι → ℝ} (h : Realizes (kUnion (lowerOrthants ι) k) x) :
    Realizes (kUnion (lowerOrthants ι') k) fun j => Function.extend e (x j) 0 := by
  have key : ∀ y b : ι → ℝ, Function.extend e y 0 ≤ Function.extend e b 0 ↔ y ≤ b := by
    intro y b
    constructor
    · intro hle i
      have := hle (e i)
      rwa [he.extend_apply, he.extend_apply] at this
    · intro hle i'
      by_cases hi : ∃ i, e i = i'
      · obtain ⟨i, rfl⟩ := hi
        rw [he.extend_apply, he.extend_apply]
        exact hle i
      · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]
  intro T
  obtain ⟨c, ⟨A, hA, rfl⟩, hc⟩ := h T
  choose b hb using hA
  refine ⟨⋃ l, Set.Iic (Function.extend e (b l) 0),
    kUnion_iUnion_mem _ fun l => ⟨_, rfl⟩, fun j => ?_⟩
  rw [← hc j]
  simp only [Set.mem_iUnion, Set.mem_Iic, key, ← hb]

/-! ### Step 2: boxes and points -/

/-- The point `φ(B) = (lo_1, 1/hi_1, lo_2, 1/hi_2, …)` of a box `B = ∏ [lo_i, hi_i]`
(Csikós, Mustafa and Kupavskii 2019, p. 4). -/
noncomputable def boxPoint {d' : ℕ} (lo hi : Fin d' → ℝ) : Fin d' × Bool → ℝ :=
  fun p => if p.2 then (hi p.1)⁻¹ else lo p.1

/-- The corner `(q_1, 1/q_1, …)` of the anchored box `ψ(q) = ∏ [0, q_i] × [0, 1/q_i]`. -/
noncomputable def boxCorner {d' : ℕ} (q : Fin d' → ℝ) : Fin d' × Bool → ℝ :=
  fun p => if p.2 then (q p.1)⁻¹ else q p.1

/-- **Csikós, Mustafa and Kupavskii (2019), Proposition 4, p. 4**: for a box with positive lower
corner, `φ(B) ∈ ψ(q) ↔ q ∈ B`. -/
theorem boxPoint_le_boxCorner_iff {d' : ℕ} {lo hi q : Fin d' → ℝ} (hlo : ∀ i, 0 < lo i)
    (hlh : lo ≤ hi) : boxPoint lo hi ≤ boxCorner q ↔ lo ≤ q ∧ q ≤ hi := by
  constructor
  · intro h
    have h1 : ∀ i, lo i ≤ q i := fun i => by simpa [boxPoint, boxCorner] using h (i, false)
    refine ⟨h1, fun i => ?_⟩
    have h2 : (hi i)⁻¹ ≤ (q i)⁻¹ := by simpa [boxPoint, boxCorner] using h (i, true)
    have hq : 0 < q i := (hlo i).trans_le (h1 i)
    have hh : 0 < hi i := (hlo i).trans_le (hlh i)
    exact (inv_le_inv₀ hh hq).1 h2
  · rintro ⟨h1, h2⟩ ⟨i, s⟩
    have hq : 0 < q i := (hlo i).trans_le (h1 i)
    cases s
    · simpa [boxPoint, boxCorner] using h1 i
    · simpa [boxPoint, boxCorner] using (inv_le_inv₀ (hq.trans_le (h2 i)) hq).2 (h2 i)

/-- `M` boxes `∏ [lo j, hi j]` of `ℝ^{d'}` with positive lower corners such that for every set `S`
of boxes some `m` points (at most) meet every box outside `S` and no box in `S`. -/
def BoxHitting (M m d' : ℕ) : Prop :=
  ∃ lo hi : Fin M → Fin d' → ℝ, (∀ j i, 0 < lo j i) ∧
    ∀ S : Finset (Fin M), ∃ Q : Finset (Fin d' → ℝ), Q.card ≤ m ∧
      (∀ j, j ∉ S → ∃ q ∈ Q, lo j ≤ q ∧ q ≤ hi j) ∧ ∀ j ∈ S, ∀ q ∈ Q, ¬ (lo j ≤ q ∧ q ≤ hi j)

/-- **Step 2** (Csikós, Mustafa and Kupavskii 2019, Proposition 5, p. 5): `BoxHitting M m d'` with
`m ≤ k` gives `M` points of `ℝ^{d' × 2}` on which the k-fold unions of lower orthants pick out
every pattern. -/
theorem realizes_lowerOrthants_of_boxHitting {M m d' k : ℕ} (hd' : 1 ≤ d') (hk : 1 ≤ k)
    (hmk : m ≤ k) (h : BoxHitting M m d') :
    ∃ x : Fin M → Fin d' × Bool → ℝ, Realizes (kUnion (lowerOrthants (Fin d' × Bool)) k) x := by
  classical
  obtain ⟨lo, hi, hpos, hS⟩ := h
  have hlh : ∀ j, lo j ≤ hi j := fun j => by
    obtain ⟨Q, -, hQ, -⟩ := hS ∅
    obtain ⟨q, -, h1, h2⟩ := hQ j (notMem_empty j)
    exact h1.trans h2
  refine ⟨fun j => boxPoint (lo j) (hi j), fun T => ?_⟩
  obtain ⟨Q, hQm, hin, hout⟩ := hS (univ.filter fun j => j ∉ T)
  set Q' := Q.filter fun q => ∀ i, 0 < q i with hQ'
  have hiff : ∀ j, (∃ q ∈ Q', boxPoint (lo j) (hi j) ≤ boxCorner q) ↔ j ∈ T := by
    intro j
    simp only [boxPoint_le_boxCorner_iff (hpos j) (hlh j)]
    constructor
    · rintro ⟨q, hq, hbox⟩
      by_contra hj
      exact hout j (mem_filter.2 ⟨mem_univ _, hj⟩) q (mem_filter.1 hq).1 hbox
    · intro hj
      obtain ⟨q, hq, hbox⟩ := hin j fun h' => (mem_filter.1 h').2 hj
      exact ⟨q, mem_filter.2 ⟨hq, fun i => (hpos j i).trans_le (hbox.1 i)⟩, hbox⟩
  rcases Q'.eq_empty_or_nonempty with hQe | hQne
  · refine ⟨Set.Iic 0, subset_kUnion hk ⟨0, rfl⟩, fun j => ?_⟩
    rw [← hiff j, hQe]
    simp only [notMem_empty, false_and, exists_false, iff_false, Set.mem_Iic]
    intro hle
    have := hle (⟨0, hd'⟩, false)
    simp only [boxPoint, Bool.false_eq_true, ite_false, Pi.zero_apply] at this
    exact absurd this (not_le.2 (hpos j _))
  · refine ⟨⋃ q ∈ Q', Set.Iic (boxCorner q), ?_, fun j => ?_⟩
    · have hmem := biUnion_Iic_mem_kUnion (Q'.image boxCorner) (hQne.image _)
      rw [Finset.set_biUnion_finset_image] at hmem
      refine kUnion_mono_of_one_le (card_pos.2 (hQne.image _)) ?_ hmem
      exact card_image_le.trans ((card_filter_le _ _).trans (hQm.trans hmk))
    · rw [← hiff j]
      simp only [Set.mem_iUnion, Set.mem_Iic, exists_prop]

/-! ### Theorem 1 (a) -/

/-- **Csikós, Mustafa and Kupavskii (2019), Lemma 3, p. 4** (the half used for unions; attributed
there to Kupavskii et al. 2016, Lemma 2, in a stronger form than published): for `n, d' ≥ 2`
there are `(d' − 1)(n + 1) 2^{n−2}` boxes in `ℝ^{d'}` with positive coordinates such that for every
set `S` of them some `2^{n−1}` points meet every box outside `S` and no box in `S`. Not proved
here; enters only as this hypothesis. -/
def KupavskiiBoxLemma : Prop :=
  ∀ n d' : ℕ, 2 ≤ n → 2 ≤ d' → BoxHitting ((d' - 1) * (n + 1) * 2 ^ (n - 2)) (2 ^ (n - 1)) d'

/-- From `BoxHitting` to half-spaces in `ℝ^d`, `2 d' ≤ d`. -/
theorem exists_shatters_of_boxHitting {M m d' d k : ℕ} (hd' : 1 ≤ d') (hdd : 2 * d' ≤ d)
    (hk : 1 ≤ k) (hmk : m ≤ k) (h : BoxHitting M m d') :
    ∃ P : Finset (Fin d → ℝ), Shatters (kUnion (closedHalfSpaces (Fin d)) k) P ∧ P.card = M := by
  obtain ⟨x, hx⟩ := realizes_lowerOrthants_of_boxHitting hd' hk hmk h
  have hcard : Fintype.card (Fin d' × Bool) ≤ Fintype.card (Fin d) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hx' := realizes_lowerOrthants_extend e.injective hx
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨P, hP, hPc⟩ := (realizes_halfSpaces_of_lowerOrthants _ hx').exists_shatters
  exact ⟨P, hP, by rw [hPc, Fintype.card_fin]⟩

theorem closedHalfSpaces_nonempty {d : ℕ} (hd : 1 ≤ d) : (closedHalfSpaces (Fin d)).Nonempty := by
  classical
  refine ⟨_, Pi.single ⟨0, hd⟩ 1, fun h0 => ?_, 0, rfl⟩
  have := congrFun h0 ⟨0, hd⟩
  simp at this

/-- **Csikós, Mustafa and Kupavskii (2019), Theorem 1 (a), p. 3**, from `KupavskiiBoxLemma`: for
all `d ≥ 4` and `k ≥ 1` some finite set of at least `d k log₂ k / 32` points of `ℝ^d` is
shattered by the k-fold unions of closed half-spaces. With `vcDim_kUnion_le` (half-spaces of
`ℝ^d` have VC-dimension `d + 1`, `vcDim_closedHalfSpaces`) the order `d k log k` is attained. -/
theorem exists_shatters_kUnion_closedHalfSpaces (H : KupavskiiBoxLemma) {d k : ℕ} (hd : 4 ≤ d)
    (hk : 1 ≤ k) :
    ∃ P : Finset (Fin d → ℝ), Shatters (kUnion (closedHalfSpaces (Fin d)) k) P ∧
      (d : ℝ) * k * logb 2 k / 32 ≤ P.card := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨∅, shatters_empty_iff.2 ?_, by simp⟩
    obtain ⟨c, hc⟩ := closedHalfSpaces_nonempty (d := d) (by omega)
    exact ⟨c, subset_kUnion le_rfl hc⟩
  set d' := d / 2 with hd'
  set n := Nat.log 2 k + 1 with hn
  have hlog1 : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk2)
  have hmk : 2 ^ (n - 1) ≤ k := by
    rw [hn, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 (by omega)
  obtain ⟨P, hP, hPc⟩ := exists_shatters_of_boxHitting (d' := d') (d := d) (by omega)
    (by omega) hk hmk (H n d' (by omega) (by omega))
  refine ⟨P, hP, ?_⟩
  rw [hPc]
  -- `(d' - 1) (n + 1) 2^{n-2} ≥ (d / 8) · log₂ k · (k / 4)`
  have h1 : (d : ℝ) / 8 ≤ ((d' - 1 : ℕ) : ℝ) := by
    have : d ≤ 8 * (d' - 1) := by omega
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by linarith : d ≤ (d' - 1) * 8)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2 : logb 2 k ≤ ((n + 1 : ℕ) : ℝ) := by
    have hlt : k < 2 ^ n := Nat.lt_pow_succ_log_self (by norm_num) k
    have : logb 2 k < n := by
      rw [logb_lt_iff_lt_rpow one_lt_two hk', rpow_natCast]
      exact_mod_cast hlt
    push_cast; linarith
  have h3 : (k : ℝ) / 4 ≤ ((2 ^ (n - 2) : ℕ) : ℝ) := by
    have hlt : k < 2 ^ n := Nat.lt_pow_succ_log_self (by norm_num) k
    have he : 2 ^ n = 2 ^ (n - 2) * 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : k ≤ 2 ^ (n - 2) * 4)
  have hlog0 : 0 ≤ logb 2 k := logb_nonneg one_lt_two (by exact_mod_cast hk)
  push_cast
  calc (d : ℝ) * k * logb 2 k / 32 = (d / 8) * logb 2 k * (k / 4) := by ring
    _ ≤ ((d' - 1 : ℕ) : ℝ) * ((n : ℝ) + 1) * 2 ^ (n - 2) := by
        have h2' : logb 2 k ≤ (n : ℝ) + 1 := by exact_mod_cast h2
        have h3' : (k : ℝ) / 4 ≤ (2 : ℝ) ^ (n - 2) := by exact_mod_cast h3
        exact mul_le_mul (mul_le_mul h1 h2' hlog0 (Nat.cast_nonneg _)) h3' (by positivity)
          (by positivity)

/-! ### Non-vacuity -/

/-- `BoxHitting M M d'` holds for the `M` degenerate boxes `{(j + 1, …, j + 1)}`: the points of the
boxes outside `S` meet exactly those boxes. -/
theorem boxHitting_const (M : ℕ) {d' : ℕ} (hd' : 1 ≤ d') : BoxHitting M M d' := by
  classical
  refine ⟨fun j _ => (j : ℝ) + 1, fun j _ => (j : ℝ) + 1, fun j i => by positivity, fun S => ?_⟩
  refine ⟨(univ.filter fun j => j ∉ S).image fun (j : Fin M) (_ : Fin d') => (j : ℝ) + 1,
    card_image_le.trans ((card_filter_le _ _).trans (by simp)), fun j hj => ?_, ?_⟩
  · exact ⟨_, mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩, rfl⟩, le_rfl, le_rfl⟩
  · intro j hj q hq hbox
    obtain ⟨j', hj', rfl⟩ := mem_image.1 hq
    have h1 := hbox.1 ⟨0, hd'⟩
    have h2 := hbox.2 ⟨0, hd'⟩
    simp at h1 h2
    have hjj : j = j' := le_antisymm h1 h2
    exact (mem_filter.1 hj').2 (hjj ▸ hj)

/-- Non-vacuity of the pipeline (steps 2 and 3 and the padding): three degenerate boxes in `ℝ`
give three points of `ℝ²` shattered by the 3-fold unions of closed half-spaces. -/
example : ∃ P : Finset (Fin 2 → ℝ), Shatters (kUnion (closedHalfSpaces (Fin 2)) 3) P ∧
    P.card = 3 :=
  exists_shatters_of_boxHitting (d' := 1) le_rfl le_rfl (by norm_num) le_rfl
    (boxHitting_const 3 le_rfl)

end CsikosMustafaKupavskii

end EmpiricalProcess
