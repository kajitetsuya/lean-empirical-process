/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Entropy.VCSets
import EmpiricalProcess.Entropy.SubgraphReduction
import EmpiricalProcess.VC.KFold

/-!
# Haussler's packing bound for VC-classes of sets

van der Vaart and Wellner (2023), Theorem 2.6.4 (p. 201) with Lemma 2.6.6 (p. 204), and Theorem
2.6.7 (p. 206), with an `r`-dependent constant for `r > 1`. Here `V` is the VC-dimension of the
second edition (the largest size of a shattered set, p. 200; `vcDim`), and the bounds are stated for
packing numbers, which bound covering numbers (p. 147).

## Main results

* `cubeEdgeSum_le`, `sum_condVar_le`: **Lemma 2.6.6**. For a mass function `p` on the subsets
  of `s` whose support shatters no set of more than `V` points,
  `∑_i ∑_{b} min(p(b), p(b ∪ {i})) ≤ V ∑_u p(u)`, the sum over the edges `{b, b ∪ {i}}` of the
  cube; the conditional-variance form of the book follows from `xy/(x + y) ≤ min(x, y)`.
* `card_le_two_mul_sum_choose`, `card_le_two_mul_four_exp_div_pow`: **Theorem 2.6.4 for the
  discrete uniform measure** (pp. 202–203): a family with pairwise normalized Hamming distance
  at least `ε` has at most
  `2 ∑_{k ≤ V} (m choose k) ≤ 2 (4e/ε)^V` members.
* `card_le_of_separated_haussler`: the same bound for `Q(Cᵢ △ Cⱼ) > ε` under an arbitrary
  probability measure `Q`.
* `setPackingNumber_le_haussler`, `setPackingNumber_le_of_vcDim_eq`: **Theorem 2.6.4**,
  `D(ε, 𝒞, L_r(Q)) ≤ 2 (4e)^V (1/ε)^{rV}`, hence the book's `K V (4e)^V (1/ε)^{rV}` with
  `K = 2` when `V ≥ 1`.
* `lpPackingNumber_le_of_vcSubgraph_haussler`, `lpPackingNumber_one_le_of_vcSubgraph`:
  **Theorem 2.6.7**, `D(ε ‖F‖_{Q,r}, 𝓕, L_r(Q)) ≤ 2 (8e)^V (2/ε)^{rV}`; for `r = 1` this implies
  the book's `K V (16e)^V (1/ε)^V` with `K = 2` when `V ≥ 1`; for `r > 1` the book's `r`-free
  constant is not obtained.

## Remarks on the proofs

* Lemma 2.6.6 is proved by induction on the coordinates: splitting off one coordinate `a`, each
  vertical pair `(p(b), p(b ∪ {a}))` is replaced by its maximum on the lower level and its minimum
  on the upper level. This is the downward shift of p. 205 with its redistribution of mass, and the
  edge comparison uses the same inequality
  `a₀ ∧ b₀ + a₁ ∧ b₁ ≤ (a₀ ∨ a₁) ∧ (b₀ ∨ b₁) + (a₀ ∧ a₁) ∧ (b₀ ∧ b₁)`; doing it coordinate by
  coordinate removes the need to iterate the shifts until the class is hereditary.
* In the proof of Theorem 2.6.4 the probability statements are replaced by counting: with
  `Z` uniform on the family, `E var(Z_i | Z_{I - {i}})` is a sum over the edges of the projection
  of the family on `I`, weighted by the numbers of members above each vertex. The inequality
  obtained on p. 203 is used in the form `ε (m + 1) (#Z − S) ≤ 2 V #Z` with
  `S = ∑_{k ≤ V} (m choose k) ≥ #Z_J` (Sauer), the book's average of `#Z_J` replaced by this
  bound. The choice `m + 1 = ⌈4V/ε⌉` then gives `#Z ≤ 2 S ≤ 2 (em/V)^V ≤ 2 (4e/ε)^V`; this
  avoids the factor `V` and the unspecified constant of the book's optimization of `m`.
* The reduction from a general `Q` to an empirical type measure (Problem 2.6.3, p. 218, and
  p. 202) is done without the law of large numbers: finitely many sets generate finitely many
  atoms, and replacing each atom by `⌊n Q(atom)⌋` copies of one of its points, for large `n`,
  keeps the sets separated.
* For `V = 0` the book's right side `K V (4e)^V (1/ε)^{rV}` vanishes, whereas a nonempty class
  has packing number `1`; the form `2 (4e)^V (1/ε)^{rV}` is valid for all `V`.
* For `r > 1` the proof of Theorem 2.6.7 on p. 206 passes through `L_1(R)` at level
  `(ε/2)^r R F`, which produces the factor `2^{rV}`; the constant here depends on `r` through it.
-/

namespace EmpiricalProcess

open Finset
open scoped symmDiff

section Cube

variable {ι : Type*} [DecidableEq ι]

/-- The weighted edge sum `∑_{i ∈ s} ∑_{b ⊆ s - {i}} min(p(b), p(b ∪ {i}))` over the edges of the
cube `{0,1}^s`, the subsets of `s` being identified with its vertices (proof of Lemma 2.6.6,
p. 204). -/
noncomputable def cubeEdgeSum (s : Finset ι) (p : Finset ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ b ∈ (s.erase i).powerset, min (p b) (p (insert i b))

open Classical in
/-- The support of a weight function on the subsets of `s`. -/
noncomputable def cubeSupport (s : Finset ι) (p : Finset ι → ℝ) : Finset (Finset ι) :=
  s.powerset.filter fun u => 0 < p u

omit [DecidableEq ι] in
theorem mem_cubeSupport {s u : Finset ι} {p : Finset ι → ℝ} :
    u ∈ cubeSupport s p ↔ u ⊆ s ∧ 0 < p u := by
  classical
  simp [cubeSupport]

/-- `min a₀ b₀ + min a₁ b₁ ≤ min (a₀ ⊔ a₁) (b₀ ⊔ b₁) + min (a₀ ⊓ a₁) (b₀ ⊓ b₁)`. -/
theorem min_add_min_le_min_max_add_min_min (a₀ a₁ b₀ b₁ : ℝ) :
    min a₀ b₀ + min a₁ b₁ ≤ min (max a₀ a₁) (max b₀ b₁) + min (min a₀ a₁) (min b₀ b₁) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- **The edge bound in the proof of Lemma 2.6.6** (pp. 204–205): if `p ≥ 0` and the support of `p`
on the subsets of `s` shatters no set of more than `V` points, then
`∑_{edges {v, w}} min(p(v), p(w)) ≤ V ∑_u p(u)`. With `p` the indicator of a family this says
that a family of VC-dimension `V` spans at most `V` times as many cube edges as it has members
(cf. the hint to Problem 2.6.5, p. 219). -/
theorem cubeEdgeSum_le (s : Finset ι) : ∀ (V : ℕ) (p : Finset ι → ℝ), (∀ u, 0 ≤ p u) →
    (∀ t, (cubeSupport s p).Shatters t → t.card ≤ V) →
    cubeEdgeSum s p ≤ V * ∑ u ∈ s.powerset, p u := by
  induction s using Finset.induction_on with
  | empty =>
    intro V p hp _
    simp only [cubeEdgeSum, Finset.sum_empty, powerset_empty, sum_singleton]
    exact mul_nonneg (Nat.cast_nonneg _) (hp _)
  | @insert a s₀ ha ih =>
    intro V p hp hV
    set p₁ : Finset ι → ℝ := fun u => max (p u) (p (insert a u)) with hp₁
    set p₂ : Finset ι → ℝ := fun u => min (p u) (p (insert a u)) with hp₂
    have hp₁0 : ∀ u, 0 ≤ p₁ u := fun u => le_max_of_le_left (hp u)
    have hp₂0 : ∀ u, 0 ≤ p₂ u := fun u => le_min (hp u) (hp _)
    -- total mass
    have hmass : ∑ u ∈ (insert a s₀).powerset, p u =
        ∑ u ∈ s₀.powerset, p₁ u + ∑ u ∈ s₀.powerset, p₂ u := by
      rw [sum_powerset_insert ha, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      simp only [hp₁, hp₂]
      rw [add_comm (max _ _), min_add_max]
    -- edge sum
    have hedge : cubeEdgeSum (insert a s₀) p ≤
        ∑ u ∈ s₀.powerset, p₂ u + cubeEdgeSum s₀ p₁ + cubeEdgeSum s₀ p₂ := by
      rw [cubeEdgeSum, sum_insert ha, erase_insert ha, add_assoc]
      refine add_le_add le_rfl ?_
      rw [cubeEdgeSum, cubeEdgeSum, ← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      have hai : a ≠ i := fun h => ha (h ▸ hi)
      have ha' : a ∉ s₀.erase i := fun h => ha (mem_of_mem_erase h)
      rw [erase_insert_of_ne hai, sum_powerset_insert ha', ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun b _ => ?_
      simp only [hp₁, hp₂]
      rw [insert_comm i a b]
      exact min_add_min_le_min_max_add_min_min _ _ _ _
    -- shattering
    have hsh₁ : ∀ t, (cubeSupport s₀ p₁).Shatters t → (cubeSupport (insert a s₀) p).Shatters t := by
      intro t ht t' ht'
      obtain ⟨u, hu, htu⟩ := ht ht'
      obtain ⟨w, hw, htw⟩ := ht.exists_superset
      have hat : a ∉ t := fun h => ha ((mem_cubeSupport.1 hw).1 (htw h))
      rw [mem_cubeSupport] at hu
      rcases lt_max_iff.1 hu.2 with h | h
      · exact ⟨u, mem_cubeSupport.2 ⟨hu.1.trans (subset_insert _ _), h⟩, htu⟩
      · refine ⟨insert a u, mem_cubeSupport.2 ⟨insert_subset_insert _ hu.1, h⟩, ?_⟩
        rw [inter_insert_of_notMem hat, htu]
    have hsh₂ : ∀ t, (cubeSupport s₀ p₂).Shatters t →
        (cubeSupport (insert a s₀) p).Shatters (insert a t) := by
      intro t ht t' ht'
      obtain ⟨u, hu, htu⟩ := ht (subset_insert_iff.1 ht')
      rw [mem_cubeSupport] at hu
      have hau : a ∉ u := fun h => ha (hu.1 h)
      have h0 := lt_min_iff.1 hu.2
      by_cases hat' : a ∈ t'
      · refine ⟨insert a u, mem_cubeSupport.2 ⟨insert_subset_insert _ hu.1, h0.2⟩, ?_⟩
        rw [← insert_inter_distrib, htu, insert_erase hat']
      · refine ⟨u, mem_cubeSupport.2 ⟨hu.1.trans (subset_insert _ _), h0.1⟩, ?_⟩
        rw [insert_inter_of_notMem hau, htu, erase_eq_of_notMem hat']
    have hV₁ : ∀ t, (cubeSupport s₀ p₁).Shatters t → t.card ≤ V := fun t ht => hV t (hsh₁ t ht)
    have hV₂ : ∀ t, (cubeSupport s₀ p₂).Shatters t → t.card + 1 ≤ V := by
      intro t ht
      obtain ⟨w, hw, htw⟩ := ht.exists_superset
      have hat : a ∉ t := fun h => ha ((mem_cubeSupport.1 hw).1 (htw h))
      have := hV _ (hsh₂ t ht)
      rwa [card_insert_of_notMem hat] at this
    have h₁ := ih V p₁ hp₁0 hV₁
    have h₂ : cubeEdgeSum s₀ p₂ + ∑ u ∈ s₀.powerset, p₂ u ≤ V * ∑ u ∈ s₀.powerset, p₂ u := by
      rcases Nat.eq_zero_or_pos V with hV0 | hVpos
      · -- no mass on both levels
        have hz : ∀ u ∈ s₀.powerset, p₂ u = 0 := by
          intro u hu
          by_contra hne
          have hmem : u ∈ cubeSupport s₀ p₂ :=
            mem_cubeSupport.2 ⟨mem_powerset.1 hu, lt_of_le_of_ne (hp₂0 u) (Ne.symm hne)⟩
          have := hV₂ ∅ (shatters_empty.2 ⟨u, hmem⟩)
          omega
        have hE : cubeEdgeSum s₀ p₂ = 0 := by
          refine sum_eq_zero fun i _ => sum_eq_zero fun b hb => ?_
          rw [hz b (mem_powerset.2 ((mem_powerset.1 hb).trans (erase_subset _ _)))]
          exact min_eq_left (hp₂0 _)
        rw [hE, sum_eq_zero hz]
        simp
      · obtain ⟨W, rfl⟩ := Nat.exists_eq_add_of_lt hVpos
        have := ih W p₂ hp₂0 fun t ht => by have := hV₂ t ht; omega
        push_cast
        linarith
    rw [hmass]
    linarith

end Cube

section Packing

variable {ι : Type*} [DecidableEq ι]

/-- The number of members of `𝒵` whose trace on `I` is `u`. -/
noncomputable def traceCount (𝒵 : Finset (Finset ι)) (I u : Finset ι) : ℝ :=
  ((𝒵.filter fun z => z ∩ I = u).card : ℝ)

theorem traceCount_nonneg (𝒵 : Finset (Finset ι)) (I u : Finset ι) : 0 ≤ traceCount 𝒵 I u :=
  Nat.cast_nonneg _

theorem sum_traceCount (𝒵 : Finset (Finset ι)) (I : Finset ι) :
    ∑ u ∈ I.powerset, traceCount 𝒵 I u = 𝒵.card := by
  unfold traceCount
  rw [card_eq_sum_card_fiberwise (f := fun z => z ∩ I) (t := I.powerset)
    (fun z _ => mem_powerset.2 inter_subset_right)]
  push_cast
  rfl

theorem shatters_of_cubeSupport_traceCount {𝒵 : Finset (Finset ι)} {I t : Finset ι}
    (h : (cubeSupport I (traceCount 𝒵 I)).Shatters t) : 𝒵.Shatters t := by
  obtain ⟨w, hw, htw⟩ := h.exists_superset
  have htI : t ⊆ I := htw.trans (mem_cubeSupport.1 hw).1
  intro t' ht'
  obtain ⟨u, hu, htu⟩ := h ht'
  have hpos := (mem_cubeSupport.1 hu).2
  unfold traceCount at hpos
  obtain ⟨z, hz⟩ := card_pos.1 (by exact_mod_cast hpos)
  rw [mem_filter] at hz
  refine ⟨z, hz.1, ?_⟩
  rw [← htu, ← hz.2, inter_comm z I, ← inter_assoc, inter_eq_left.2 htI]

/-- The upper bound in the proof of Theorem 2.6.4, through Lemma 2.6.6. -/
theorem cubeEdgeSum_traceCount_le {𝒵 : Finset (Finset ι)} {V : ℕ}
    (hV : ∀ t, 𝒵.Shatters t → t.card ≤ V) (I : Finset ι) :
    cubeEdgeSum I (traceCount 𝒵 I) ≤ V * 𝒵.card := by
  have := cubeEdgeSum_le I V _ (traceCount_nonneg 𝒵 I)
    (fun t ht => hV t (shatters_of_cubeSupport_traceCount ht))
  rwa [sum_traceCount] at this

/-- Sauer's lemma for the traces of a finite family. -/
theorem card_image_inter_le {𝒵 : Finset (Finset ι)} {V : ℕ}
    (hV : ∀ t, 𝒵.Shatters t → t.card ≤ V) (J : Finset ι) :
    (𝒵.image (· ∩ J)).card ≤ ∑ k ∈ range (V + 1), J.card.choose k := by
  set C : Set (Set ι) := {c | ∃ z ∈ 𝒵, (z : Set ι) = c} with hC
  have hd : ∀ u : Finset ι, EmpiricalProcess.Shatters C u → u.card ≤ V := by
    intro u hu
    refine hV u fun t ht => ?_
    obtain ⟨c, ⟨z, hz, rfl⟩, h⟩ := hu t ht
    exact ⟨z, hz, by exact_mod_cast h⟩
  refine (card_le_card ?_).trans (card_trace_le_sum_choose hd)
  intro b hb
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hb
  refine mem_trace.2 ⟨inter_subset_right, z, ⟨z, hz, rfl⟩, ?_⟩
  push_cast
  exact Set.inter_comm _ _

/-- `a c ≤ min c a · (c + a)` for `a, c ≥ 0`. -/
theorem mul_le_min_mul_add {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) : a * c ≤ min c a * (c + a) := by
  rcases le_total c a with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- The lower bound in the proof of Theorem 2.6.4 for one group of sets with a common trace on
`J`: if the members of a nonempty `G` agree on `J` and are pairwise at Hamming distance at least
`k`, then `k (#G − 1) ≤ 2 ∑_{i ∉ J} min(#{z ∈ G : i ∉ z}, #{z ∈ G : i ∈ z})`. -/
theorem mul_card_sub_one_le [Fintype ι] (G : Finset (Finset ι)) (hG : G.Nonempty) (J b : Finset ι)
    (hGJ : ∀ z ∈ G, z ∩ J = b) {k : ℝ}
    (hsep : ∀ z ∈ G, ∀ z' ∈ G, z ≠ z' → k ≤ (z ∆ z').card) :
    k * ((G.card : ℝ) - 1) ≤
      2 * ∑ i ∈ Jᶜ, min ((G.filter (i ∉ ·)).card : ℝ) ((G.filter (i ∈ ·)).card) := by
  set N : ℝ := (G.card : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast hG.card_pos
  set χ : ι → Finset ι → ℝ := fun i z => if i ∈ z then 1 else 0 with hχ
  set a : ι → ℝ := fun i => ((G.filter (i ∈ ·)).card : ℝ) with ha
  have hsum_a : ∀ i, ∑ z ∈ G, χ i z = a i := by
    intro i
    simp [hχ, ha, sum_boole]
  have hc : ∀ i, ((G.filter (i ∉ ·)).card : ℝ) = N - a i := by
    intro i
    have := card_filter_add_card_filter_not (s := G) (fun z => i ∈ z)
    rw [hN, ha]
    simp only
    rw [← this]
    push_cast
    ring
  -- the Hamming distance within the group
  have hcard : ∀ z ∈ G, ∀ z' ∈ G,
      ((z ∆ z').card : ℝ) = ∑ i ∈ Jᶜ, (χ i z - χ i z') ^ 2 := by
    intro z hz z' hz'
    have h1 : ((z ∆ z').card : ℝ) = ∑ i, (χ i z - χ i z') ^ 2 := by
      rw [← filter_univ_mem (z ∆ z'), ← sum_boole]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ z <;> by_cases h' : i ∈ z' <;> simp [hχ, h, h', mem_symmDiff]
    rw [h1, ← sum_add_sum_compl J, add_eq_right]
    refine sum_eq_zero fun i hi => ?_
    have : i ∈ z ↔ i ∈ z' := by
      have e := (hGJ z hz).trans (hGJ z' hz').symm
      constructor
      · intro h
        have : i ∈ z ∩ J := mem_inter.2 ⟨h, hi⟩
        rw [e] at this
        exact (mem_inter.1 this).1
      · intro h
        have : i ∈ z' ∩ J := mem_inter.2 ⟨h, hi⟩
        rw [← e] at this
        exact (mem_inter.1 this).1
    by_cases h : i ∈ z <;> simp_all
  -- the pair sum in one coordinate
  have hpair : ∀ i, ∑ z ∈ G, ∑ z' ∈ G, (χ i z - χ i z') ^ 2 = 2 * a i * (N - a i) := by
    intro i
    have hx : ∀ z, χ i z ^ 2 = χ i z := by
      intro z; simp only [hχ]; split_ifs <;> norm_num
    calc ∑ z ∈ G, ∑ z' ∈ G, (χ i z - χ i z') ^ 2
        = ∑ z ∈ G, ∑ z' ∈ G, (χ i z + χ i z' - 2 * (χ i z * χ i z')) := by
          refine sum_congr rfl fun z _ => sum_congr rfl fun z' _ => ?_
          rw [sub_sq, hx, hx]; ring
      _ = 2 * a i * (N - a i) := by
          simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, sum_const,
            nsmul_eq_mul, hsum_a]
          rw [← hN]
          ring
  -- separation
  have hsepsum : k * (N * (N - 1)) ≤ ∑ z ∈ G, ∑ z' ∈ G, ((z ∆ z').card : ℝ) := by
    have : ∀ z ∈ G, k * (N - 1) ≤ ∑ z' ∈ G, ((z ∆ z').card : ℝ) := by
      intro z hz
      rw [← add_sum_erase G _ hz, symmDiff_self, bot_eq_empty, card_empty, Nat.cast_zero,
        zero_add]
      calc k * (N - 1) = ∑ _z' ∈ G.erase z, k := by
            rw [sum_const, card_erase_of_mem hz, nsmul_eq_mul, hN,
              Nat.cast_sub (card_pos.2 hG), Nat.cast_one]
            ring
        _ ≤ _ := sum_le_sum fun z' hz' => hsep z hz z' (mem_of_mem_erase hz')
            (ne_of_mem_erase hz').symm
    calc k * (N * (N - 1)) = ∑ _z ∈ G, k * (N - 1) := by
          rw [sum_const, nsmul_eq_mul, ← hN]; ring
      _ ≤ _ := sum_le_sum this
  have hmain : k * (N * (N - 1)) ≤ N * (2 * ∑ i ∈ Jᶜ, min (N - a i) (a i)) := by
    refine hsepsum.trans ?_
    calc ∑ z ∈ G, ∑ z' ∈ G, ((z ∆ z').card : ℝ)
        = ∑ z ∈ G, ∑ z' ∈ G, ∑ i ∈ Jᶜ, (χ i z - χ i z') ^ 2 :=
          sum_congr rfl fun z hz => sum_congr rfl fun z' hz' => hcard z hz z' hz'
      _ = ∑ z ∈ G, ∑ i ∈ Jᶜ, ∑ z' ∈ G, (χ i z - χ i z') ^ 2 :=
          sum_congr rfl fun z _ => sum_comm
      _ = ∑ i ∈ Jᶜ, ∑ z ∈ G, ∑ z' ∈ G, (χ i z - χ i z') ^ 2 := sum_comm
      _ = ∑ i ∈ Jᶜ, 2 * a i * (N - a i) := sum_congr rfl fun i _ => hpair i
      _ ≤ ∑ i ∈ Jᶜ, 2 * (min (N - a i) (a i) * N) := by
          refine sum_le_sum fun i _ => ?_
          have h0 : 0 ≤ a i := Nat.cast_nonneg _
          have h1 : 0 ≤ N - a i := by rw [← hc]; exact Nat.cast_nonneg _
          have := mul_le_min_mul_add h0 h1
          rw [sub_add_cancel] at this
          nlinarith
      _ = N * (2 * ∑ i ∈ Jᶜ, min (N - a i) (a i)) := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun i _ => by ring
  have : k * (N - 1) ≤ 2 * ∑ i ∈ Jᶜ, min (N - a i) (a i) := by
    have h := hmain
    rw [show k * (N * (N - 1)) = N * (k * (N - 1)) by ring] at h
    exact le_of_mul_le_mul_left h hN0
  simpa only [hc, ha] using this

omit [DecidableEq ι] in
theorem traceCount_insert {𝒵 : Finset (Finset ι)} {J b : Finset ι} {i : ι} (hi : i ∉ J)
    (hb : b ⊆ J) [DecidableEq ι] :
    traceCount 𝒵 (insert i J) b = (((𝒵.filter (· ∩ J = b)).filter (i ∉ ·)).card : ℝ) ∧
      traceCount 𝒵 (insert i J) (insert i b) =
        (((𝒵.filter (· ∩ J = b)).filter (i ∈ ·)).card : ℝ) := by
  have hib : i ∉ b := fun h => hi (hb h)
  unfold traceCount
  rw [filter_filter, filter_filter]
  constructor
  · congr 2
    refine filter_congr fun z _ => ?_
    by_cases hz : i ∈ z
    · rw [inter_insert_of_mem hz]
      simp only [hz, not_true_eq_false, and_false, iff_false]
      intro h
      exact hib (h ▸ mem_insert_self i _)
    · rw [inter_insert_of_notMem hz]
      simp [hz]
  · congr 2
    refine filter_congr fun z _ => ?_
    have hiz : i ∉ z ∩ J := fun h => hi (mem_inter.1 h).2
    by_cases hz : i ∈ z
    · rw [inter_insert_of_mem hz]
      simp only [hz, and_true]
      constructor
      · intro h
        have := congrArg (·.erase i) h
        simpa only [erase_insert hiz, erase_insert hib] using this
      · intro h
        rw [h]
    · rw [inter_insert_of_notMem hz]
      simp only [hz, and_false, iff_false]
      intro h
      exact hiz (h ▸ mem_insert_self i _)

/-- The lower bound in the proof of Theorem 2.6.4 for a fixed set `J` of coordinates
(the integrated form of `var(Z_i | Z_J = s) ≥ …`, p. 203). -/
theorem mul_card_sub_card_image_le [Fintype ι] (𝒵 : Finset (Finset ι)) {k : ℝ}
    (hsep : ∀ z ∈ 𝒵, ∀ z' ∈ 𝒵, z ≠ z' → k ≤ (z ∆ z').card) (J : Finset ι) :
    k * ((𝒵.card : ℝ) - (𝒵.image (· ∩ J)).card) ≤
      2 * ∑ i ∈ Jᶜ, ∑ b ∈ J.powerset,
        min (traceCount 𝒵 (insert i J) b) (traceCount 𝒵 (insert i J) (insert i b)) := by
  set G : Finset ι → Finset (Finset ι) := fun b => 𝒵.filter (· ∩ J = b) with hG
  set L : Finset ι → ℝ := fun b => ∑ i ∈ Jᶜ,
    min (((G b).filter (i ∉ ·)).card : ℝ) (((G b).filter (i ∈ ·)).card) with hL
  have hR : ∑ i ∈ Jᶜ, ∑ b ∈ J.powerset,
      min (traceCount 𝒵 (insert i J) b) (traceCount 𝒵 (insert i J) (insert i b)) =
      ∑ b ∈ J.powerset, L b := by
    rw [sum_comm]
    refine sum_congr rfl fun b hb => sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := traceCount_insert (𝒵 := 𝒵) (mem_compl.1 hi) (mem_powerset.1 hb)
    rw [h1, h2]
  rw [hR]
  have hL0 : ∀ b, 0 ≤ L b := fun b =>
    sum_nonneg fun i _ => le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  set T := 𝒵.image (· ∩ J) with hT
  have hTsub : T ⊆ J.powerset := fun b hb => by
    obtain ⟨z, _, rfl⟩ := mem_image.1 hb
    exact mem_powerset.2 inter_subset_right
  have hfib : (𝒵.card : ℝ) = ∑ b ∈ T, ((G b).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := fun z => z ∩ J) (t := T)
      (fun z hz => mem_image_of_mem _ hz)]
    push_cast
    rfl
  calc k * ((𝒵.card : ℝ) - T.card) = ∑ b ∈ T, k * (((G b).card : ℝ) - 1) := by
        rw [hfib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ b ∈ T, 2 * L b := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hb
        refine mul_card_sub_one_le (G (z ∩ J)) ⟨z, mem_filter.2 ⟨hz, rfl⟩⟩ J (z ∩ J)
          (fun w hw => (mem_filter.1 hw).2) fun w hw w' hw' hne =>
            hsep w (mem_filter.1 hw).1 w' (mem_filter.1 hw').1 hne
    _ = 2 * ∑ b ∈ T, L b := by rw [mul_sum]
    _ ≤ 2 * ∑ b ∈ J.powerset, L b := by
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hTsub fun b _ _ => hL0 b) (by norm_num)

/-- The double counting in the proof of Theorem 2.6.4: adding a missing element to every set of
size `m` is the same as leaving out one element of every set of size `m + 1`. -/
theorem sum_powersetCard_sum_compl [Fintype ι] (m : ℕ) (g : Finset ι → ι → ℝ) :
    ∑ J ∈ powersetCard m (univ : Finset ι), ∑ i ∈ Jᶜ, g (insert i J) i =
      ∑ I ∈ powersetCard (m + 1) (univ : Finset ι), ∑ i ∈ I, g I i := by
  rw [sum_comm' (t' := univ) (s' := fun i => (powersetCard m univ).filter (i ∉ ·))
      (fun J i => by simp [mem_compl]),
    sum_comm' (t' := univ) (s' := fun i => (powersetCard (m + 1) univ).filter (i ∈ ·))
      (fun I i => by simp)]
  refine sum_congr rfl fun i _ => ?_
  refine sum_nbij' (insert i) (·.erase i) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro J hJ
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hJ ⊢
    exact ⟨by rw [card_insert_of_notMem hJ.2, hJ.1], mem_insert_self _ _⟩
  · intro I hI
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hI ⊢
    exact ⟨by rw [card_erase_of_mem hI.2, hI.1]; rfl, notMem_erase _ _⟩
  · intro J hJ
    simp only [mem_filter] at hJ
    exact erase_insert hJ.2
  · intro I hI
    simp only [mem_filter] at hI
    exact insert_erase hI.2

/-- **The combinatorial core of Theorem 2.6.4** (pp. 202–203). Let `𝒵` be a family of subsets of
a finite set of `n` points, shattering no set of more than `V` points, whose members are pairwise
at Hamming distance at least `ε n` (in particular, this holds when the family is `ε`-separated
for the discrete uniform measure).
Then `#𝒵 ≤ 2 ∑_{k ≤ V} (m choose k)` for every `m` with `4V ≤ ε (m + 1)`. -/
theorem card_le_two_mul_sum_choose [Fintype ι] (𝒵 : Finset (Finset ι)) {V : ℕ}
    (hV : ∀ t, 𝒵.Shatters t → t.card ≤ V) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ z ∈ 𝒵, ∀ z' ∈ 𝒵, z ≠ z' → ε * Fintype.card ι ≤ (z ∆ z').card) (m : ℕ)
    (hm : 4 * (V : ℝ) ≤ ε * (m + 1)) :
    (𝒵.card : ℝ) ≤ 2 * ∑ k ∈ range (V + 1), (m.choose k : ℝ) := by
  set n := Fintype.card ι with hn
  set N : ℝ := (𝒵.card : ℝ) with hN
  set S : ℝ := ∑ k ∈ range (V + 1), (m.choose k : ℝ) with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hSJ : ∀ J : Finset ι, J.card = m → ((𝒵.image (· ∩ J)).card : ℝ) ≤ S := by
    intro J hJ
    have := card_image_inter_le hV J
    rw [hJ] at this
    rw [hS]
    exact_mod_cast this
  by_cases hmn : n ≤ m
  · have h1 := card_image_inter_le hV (univ : Finset ι)
    simp only [inter_univ, image_id', card_univ] at h1
    have : N ≤ S := by
      rw [hN, hS]
      exact_mod_cast h1.trans (sum_le_sum fun k _ => Nat.choose_le_choose k hmn)
    linarith
  push Not at hmn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le m).trans_lt hmn
  set g : Finset ι → ι → ℝ := fun I i => ∑ b ∈ (I.erase i).powerset,
    min (traceCount 𝒵 I b) (traceCount 𝒵 I (insert i b)) with hg
  have hJ : ∀ J ∈ powersetCard m (univ : Finset ι),
      ε * n * (N - S) ≤ 2 * ∑ i ∈ Jᶜ, g (insert i J) i := by
    intro J hJm
    have hJc : J.card = m := (mem_powersetCard.1 hJm).2
    have h := mul_card_sub_card_image_le 𝒵 hsep J
    have hgJ : ∀ i ∈ Jᶜ, g (insert i J) i = ∑ b ∈ J.powerset,
        min (traceCount 𝒵 (insert i J) b) (traceCount 𝒵 (insert i J) (insert i b)) := by
      intro i hi
      rw [hg]
      simp only
      rw [erase_insert (mem_compl.1 hi)]
    rw [sum_congr rfl hgJ]
    refine le_trans ?_ h
    have := hSJ J hJc
    have : 0 ≤ ε * n := by positivity
    rw [← hN]
    nlinarith
  have hsumJ : (n.choose m : ℝ) * (ε * n * (N - S)) ≤
      2 * ∑ I ∈ powersetCard (m + 1) (univ : Finset ι), ∑ i ∈ I, g I i := by
    rw [← sum_powersetCard_sum_compl, mul_sum]
    calc (n.choose m : ℝ) * (ε * n * (N - S))
        = ∑ _J ∈ powersetCard m (univ : Finset ι), ε * n * (N - S) := by
          rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hJ
  have hup : ∑ I ∈ powersetCard (m + 1) (univ : Finset ι), ∑ i ∈ I, g I i ≤
      (n.choose (m + 1) : ℝ) * (V * N) := by
    calc ∑ I ∈ powersetCard (m + 1) (univ : Finset ι), ∑ i ∈ I, g I i
        ≤ ∑ _I ∈ powersetCard (m + 1) (univ : Finset ι), (V : ℝ) * N :=
          sum_le_sum fun I _ => cubeEdgeSum_traceCount_le hV I
      _ = _ := by rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  have hch : (n.choose (m + 1) : ℝ) * (m + 1) = (n.choose m : ℝ) * (n - m) := by
    have := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n m)
    push_cast [Nat.cast_sub hmn.le] at this
    exact this
  have hcpos : (0 : ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos hmn.le
  -- `ε (m + 1)(N − S) ≤ 2 V N`
  have hkey : ε * (m + 1) * (N - S) ≤ 2 * V * N := by
    have h1 : (n.choose m : ℝ) * (ε * n * (N - S)) * (m + 1) ≤
        2 * ((n.choose m : ℝ) * (n - m)) * (V * N) := by
      have := mul_le_mul_of_nonneg_right (hsumJ.trans (by linarith [hup] :
        2 * ∑ I ∈ powersetCard (m + 1) (univ : Finset ι), ∑ i ∈ I, g I i ≤
          2 * ((n.choose (m + 1) : ℝ) * (V * N)))) (by positivity : (0 : ℝ) ≤ m + 1)
      calc _ ≤ 2 * ((n.choose (m + 1) : ℝ) * (V * N)) * (m + 1) := this
        _ = _ := by rw [← hch]; ring
    have hVN : 0 ≤ (V : ℝ) * N := by positivity
    have h2 : 2 * ((n.choose m : ℝ) * (n - m)) * (V * N) ≤
        2 * ((n.choose m : ℝ) * n) * (V * N) := by
      gcongr
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h3 : ((n.choose m : ℝ) * n) * (ε * (m + 1) * (N - S)) ≤
        ((n.choose m : ℝ) * n) * (2 * V * N) := by
      nlinarith [h1.trans h2]
    exact le_of_mul_le_mul_left h3 (by positivity)
  by_contra hlt
  push Not at hlt
  have hpos : 0 < N - S := by linarith
  have h4 : 4 * (V : ℝ) * (N - S) ≤ 2 * V * N :=
    (mul_le_mul_of_nonneg_right hm hpos.le).trans hkey
  have hV0 : (V : ℝ) ≤ 0 := by
    by_contra hV0
    push Not at hV0
    nlinarith
  have hV0' : (V : ℝ) = 0 := le_antisymm hV0 (Nat.cast_nonneg _)
  rw [hV0'] at hkey
  have : 0 < ε * (m + 1) * (N - S) := by positivity
  linarith

end Packing

section Packing

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **Theorem 2.6.4 for the discrete uniform measure** (pp. 202–203), for packing numbers: a
family `𝒵` of subsets of a finite set of `n` points, shattering no set of more than `V` points,
whose members are pairwise at Hamming distance at least `ε n` with `0 < ε ≤ 1`, has at most
`2 (4e/ε)^V` members. -/
theorem card_le_two_mul_four_exp_div_pow (𝒵 : Finset (Finset ι)) {V : ℕ}
    (hV : ∀ t, 𝒵.Shatters t → t.card ≤ V) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsep : ∀ z ∈ 𝒵, ∀ z' ∈ 𝒵, z ≠ z' → ε * Fintype.card ι ≤ (z ∆ z').card) :
    (𝒵.card : ℝ) ≤ 2 * (4 * Real.exp 1 / ε) ^ V := by
  rcases Nat.eq_zero_or_pos V with rfl | hVpos
  · have := card_le_two_mul_sum_choose 𝒵 hV hε hsep 0 (by simp; linarith)
    simpa using this
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hVpos
  set x : ℝ := 4 * V / ε with hx
  have hx0 : 0 < x := by positivity
  set m := ⌈x⌉₊ - 1 with hm
  have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hx0).ne'
  have hm1 : (m : ℝ) + 1 = ⌈x⌉₊ := by
    rw [hm, Nat.cast_sub hc1, Nat.cast_one]
    ring
  have hxm : x ≤ m + 1 := hm1 ▸ Nat.le_ceil x
  have hmx : (m : ℝ) ≤ x := by
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have h4V : 4 * (V : ℝ) ≤ ε * (m + 1) := by
    rw [hx, div_le_iff₀ hε] at hxm
    linarith
  have hVm : V ≤ m := by
    have h1 : 4 * (V : ℝ) ≤ x := by
      rw [hx, le_div_iff₀ hε]
      nlinarith
    have : (V : ℝ) ≤ m := by
      have : (1 : ℝ) ≤ V := by exact_mod_cast hVpos
      linarith
    exact_mod_cast this
  calc (𝒵.card : ℝ) ≤ 2 * ∑ k ∈ range (V + 1), (m.choose k : ℝ) :=
        card_le_two_mul_sum_choose 𝒵 hV hε hsep m h4V
    _ ≤ 2 * (Real.exp 1 * m / V) ^ V := by
        gcongr
        exact_mod_cast sum_choose_le_exp_mul_div_pow hVpos hVm
    _ ≤ 2 * (4 * Real.exp 1 / ε) ^ V := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ V) (by norm_num)
        rw [div_le_iff₀ hV0]
        calc Real.exp 1 * m ≤ Real.exp 1 * x := by gcongr
          _ = 4 * Real.exp 1 / ε * V := by rw [hx]; ring

end Packing

/-- Counting points of a disjoint union of blocks of sizes `l τ`. -/
theorem card_filter_sigma_fin {β : Type*} (P : Finset β) (l : β → ℕ) (q : β → Prop)
    [DecidablePred q] :
    (univ.filter fun i : (Σ τ : P, Fin (l τ.1)) => q i.1.1).card = ∑ τ ∈ P.filter q, l τ := by
  rw [card_filter, Fintype.sum_sigma, sum_filter, ← sum_coe_sort P]
  refine sum_congr rfl fun τ _ => ?_
  split_ifs <;> simp

theorem card_sigma_fin {β : Type*} (P : Finset β) (l : β → ℕ) :
    Fintype.card (Σ τ : P, Fin (l τ.1)) = ∑ τ ∈ P, l τ := by
  rw [Fintype.card_sigma, ← sum_coe_sort P]
  simp

section General

open MeasureTheory
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α]

/-- **The packing bound of Theorem 2.6.4 for `L_1(Q)`** (pp. 201–203), for an arbitrary
probability measure `Q`: if `C₁, …, C_m` are measurable sets in a class shattering no set of more
than `V` points, with `Q(Cᵢ △ Cⱼ) > η` for `i ≠ j` and `0 < η ≤ 1`, then `m ≤ 2 (4e/η)^V`.

The reduction to the discrete uniform measure follows Problem 2.6.3 (p. 218) and p. 202: the
finitely many sets generate finitely many atoms, and rounding down the atom masses to multiples of
`1/n` for large `n` gives an empirical type measure under which the sets stay separated. -/
theorem card_le_of_separated_haussler (Q : Measure α) [IsProbabilityMeasure Q]
    {𝒞 : Set (Set α)} {V : ℕ} (hV : ∀ s : Finset α, EmpiricalProcess.Shatters 𝒞 s → s.card ≤ V)
    {S : Finset (Set α)} (hS𝒞 : (S : Set (Set α)) ⊆ 𝒞) (hS : ∀ C ∈ S, MeasurableSet C)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hsep : ∀ C ∈ S, ∀ D ∈ S, C ≠ D → ENNReal.ofReal η < Q (C ∆ D)) :
    (S.card : ℝ) ≤ 2 * (4 * Real.exp 1 / η) ^ V := by
  classical
  have hB1 : (2 : ℝ) ≤ 2 * (4 * Real.exp 1 / η) ^ V := by
    have : 1 ≤ 4 * Real.exp 1 / η := by
      rw [le_div_iff₀ hη0]
      have := Real.add_one_le_exp 1
      linarith
    nlinarith [one_le_pow₀ this (n := V)]
  rcases le_or_gt S.card 1 with h1 | h1
  · have : (S.card : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  obtain ⟨C₀, hC₀, D₀, hD₀, hCD₀⟩ := Finset.one_lt_card.1 h1
  have hne : (C₀ ∆ D₀).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro h
    have := hsep C₀ hC₀ D₀ hD₀ hCD₀
    rw [h, measure_empty] at this
    exact not_lt_zero this
  obtain ⟨a₀, -⟩ := hne
  -- signatures and atoms
  set σ : α → Finset (Set α) := fun x => S.filter (x ∈ ·) with hσ
  set P := S.powerset with hP
  have hσP : ∀ x, σ x ∈ P := fun x => mem_powerset.2 (filter_subset _ _)
  set y : Finset (Set α) → α := fun τ => if h : ∃ x, σ x = τ then h.choose else a₀ with hy
  have hyσ : ∀ x, σ (y (σ x)) = σ x := by
    intro x
    have h : ∃ x', σ x' = σ x := ⟨x, rfl⟩
    simp only [hy, h, ↓reduceDIte]
    exact h.choose_spec
  have hymem : ∀ C ∈ S, ∀ x, y (σ x) ∈ C ↔ x ∈ C := by
    intro C hC x
    have := congrArg (C ∈ ·) (hyσ x)
    simpa [hσ, mem_filter, hC] using this
  have hyD : ∀ C ∈ S, ∀ D ∈ S, ∀ x, y (σ x) ∈ C ∆ D ↔ x ∈ C ∆ D := by
    intro C hC D hD x
    simp only [Set.mem_symmDiff, hymem C hC, hymem D hD]
  have hmeasA : ∀ τ, MeasurableSet (σ ⁻¹' {τ}) := by
    intro τ
    by_cases hτ : τ ⊆ S
    · have : σ ⁻¹' {τ} = ⋂ C ∈ S, (if C ∈ τ then C else Cᶜ) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
        constructor
        · rintro hx C hC
          split_ifs with hCτ
          · rw [← hx] at hCτ
            exact (mem_filter.1 hCτ).2
          · intro hxC
            exact hCτ (hx ▸ mem_filter.2 ⟨hC, hxC⟩)
        · intro h
          ext C
          simp only [hσ, mem_filter]
          constructor
          · rintro ⟨hC, hxC⟩
            by_contra hCτ
            have := h C hC
            simp only [hCτ, ↓reduceIte] at this
            exact this hxC
          · intro hCτ
            have hC := hτ hCτ
            have := h C hC
            simp only [hCτ, ↓reduceIte] at this
            exact ⟨hC, this⟩
      rw [this]
      refine Finset.measurableSet_biInter _ fun C hC => ?_
      split_ifs
      · exact hS C hC
      · exact (hS C hC).compl
    · have : σ ⁻¹' {τ} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hx
        exact hτ (hx ▸ filter_subset _ _)
      rw [this]
      exact MeasurableSet.empty
  set w : Finset (Set α) → ℝ := fun τ => (Q (σ ⁻¹' {τ})).toReal with hw
  have hw0 : ∀ τ, 0 ≤ w τ := fun τ => ENNReal.toReal_nonneg
  have hQD : ∀ C ∈ S, ∀ D ∈ S,
      (Q (C ∆ D)).toReal = ∑ τ ∈ P.filter (fun τ => y τ ∈ C ∆ D), w τ := by
    intro C hC D hD
    have hpre : σ ⁻¹' ↑(P.filter (fun τ => y τ ∈ C ∆ D)) = C ∆ D := by
      ext x
      simp only [Set.mem_preimage, coe_filter, Set.mem_ofPred_eq, hσP x, true_and]
      exact hyD C hC D hD x
    rw [hw, ← ENNReal.toReal_sum (fun τ _ => measure_ne_top Q _),
      sum_measure_preimage_singleton _ (fun τ _ => hmeasA τ), hpre]
  have hwsum : ∑ τ ∈ P, w τ ≤ 1 := by
    rw [hw, ← ENNReal.toReal_sum (fun τ _ => measure_ne_top Q _),
      sum_measure_preimage_singleton _ (fun τ _ => hmeasA τ)]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  -- the sample size
  have hδ : ∀ p ∈ S.offDiag, η < (Q (p.1 ∆ p.2)).toReal := by
    intro p hp
    obtain ⟨h1, h2, h12⟩ := mem_offDiag.1 hp
    exact (ENNReal.ofReal_lt_iff_lt_toReal hη0.le (measure_ne_top Q _)).1 (hsep _ h1 _ h2 h12)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ p ∈ S.offDiag,
      (P.card : ℝ) < n * ((Q (p.1 ∆ p.2)).toReal - η) := by
    have : ∀ᶠ n : ℕ in Filter.atTop, ∀ p ∈ S.offDiag,
        (P.card : ℝ) < n * ((Q (p.1 ∆ p.2)).toReal - η) := by
      rw [Filter.eventually_all_finset]
      intro p hp
      exact (tendsto_natCast_atTop_atTop.atTop_mul_const
        (sub_pos.2 (hδ p hp))).eventually_gt_atTop _
    exact this.exists
  -- the empirical type measure: `⌊n w τ⌋` copies of a point of each atom
  set l : Finset (Set α) → ℕ := fun τ => ⌊(n : ℝ) * w τ⌋₊ with hl
  let ι := Σ τ : P, Fin (l τ.1)
  let x : ι → α := fun i => y i.1.1
  let hat : Set α → Finset ι := fun C => univ.filter fun i => x i ∈ C
  have hcardι : (Fintype.card ι : ℝ) ≤ n := by
    rw [card_sigma_fin]
    push_cast
    calc ∑ τ ∈ P, (l τ : ℝ) ≤ ∑ τ ∈ P, (n : ℝ) * w τ :=
          sum_le_sum fun τ _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw0 τ))
      _ = n * ∑ τ ∈ P, w τ := by rw [mul_sum]
      _ ≤ n * 1 := by gcongr
      _ = n := mul_one _
  have hsepι : ∀ C ∈ S, ∀ D ∈ S, C ≠ D →
      η * Fintype.card ι < ((hat C ∆ hat D).card : ℝ) := by
    intro C hC D hD hCD
    have hhat : hat C ∆ hat D = univ.filter fun i : ι => y i.1.1 ∈ C ∆ D := by
      ext i
      simp [hat, x, mem_symmDiff, Set.mem_symmDiff]
    rw [hhat, card_filter_sigma_fin P l (fun τ => y τ ∈ C ∆ D)]
    push_cast
    set T := P.filter (fun τ => y τ ∈ C ∆ D) with hT
    have h1 : ∑ τ ∈ T, ((n : ℝ) * w τ - 1) ≤ ∑ τ ∈ T, (l τ : ℝ) :=
      sum_le_sum fun τ _ => (Nat.sub_one_lt_floor _).le
    have h2 : (T.card : ℝ) ≤ P.card := by exact_mod_cast card_le_card (filter_subset _ _)
    have h3 := hn (C, D) (mem_offDiag.2 ⟨hC, hD, hCD⟩)
    simp only at h3
    rw [hQD C hC D hD] at h3
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at h1
    have h4 : η * Fintype.card ι ≤ η * n := mul_le_mul_of_nonneg_left hcardι hη0.le
    nlinarith
  set 𝒵 := S.image hat with h𝒵
  have hinj : Set.InjOn hat S := by
    intro C hC D hD h
    by_contra hne
    have := hsepι C hC D hD hne
    rw [h, symmDiff_self, bot_eq_empty, card_empty, Nat.cast_zero] at this
    have : (0 : ℝ) ≤ η * Fintype.card ι := by positivity
    linarith
  have h𝒵sep : ∀ z ∈ 𝒵, ∀ z' ∈ 𝒵, z ≠ z' → η * Fintype.card ι ≤ (z ∆ z').card := by
    intro z hz z' hz' hne
    obtain ⟨C, hC, rfl⟩ := mem_image.1 hz
    obtain ⟨D, hD, rfl⟩ := mem_image.1 hz'
    exact (hsepι C hC D hD fun h => hne (h ▸ rfl)).le
  have h𝒵V : ∀ t, 𝒵.Shatters t → t.card ≤ V := by
    intro t ht
    have hinjx : Set.InjOn x t := by
      intro i hi j hj hij
      by_contra hne
      obtain ⟨u, hu, htu⟩ := ht.exists_inter_eq_singleton hi
      obtain ⟨C, hC, rfl⟩ := mem_image.1 hu
      have hiC : x i ∈ C := by
        have : i ∈ t ∩ hat C := htu ▸ mem_singleton_self i
        simpa [hat] using (mem_inter.1 this).2
      have : j ∈ t ∩ hat C := mem_inter.2 ⟨hj, by simpa [hat, ← hij] using hiC⟩
      rw [htu, mem_singleton] at this
      exact hne this.symm
    have hsh : EmpiricalProcess.Shatters 𝒞 (t.image x) := by
      intro u hu
      obtain ⟨v, hv, htv⟩ := ht (filter_subset (fun i => x i ∈ u) t)
      obtain ⟨C, hC, rfl⟩ := mem_image.1 hv
      refine ⟨C, hS𝒞 hC, ?_⟩
      ext a
      simp only [Set.mem_inter_iff, coe_image, Set.mem_image, mem_coe]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, haC⟩
        have : i ∈ t ∩ hat C := mem_inter.2 ⟨hi, by simp [hat, haC]⟩
        rw [htv, mem_filter] at this
        exact this.2
      · intro hau
        obtain ⟨i, hi, rfl⟩ := mem_image.1 (hu hau)
        refine ⟨⟨i, hi, rfl⟩, ?_⟩
        have : i ∈ t ∩ hat C := by rw [htv]; exact mem_filter.2 ⟨hi, hau⟩
        simpa [hat] using (mem_inter.1 this).2
    have := hV _ hsh
    rwa [card_image_of_injOn hinjx] at this
  have hcard : S.card = 𝒵.card := (card_image_of_injOn hinj).symm
  rw [hcard]
  exact card_le_two_mul_four_exp_div_pow 𝒵 h𝒵V hη0 hη1 h𝒵sep

/-- **Theorem 2.6.4** (p. 201), for packing numbers, with `K = 2` and without the factor `V` (for
`V ≥ 1` this is stronger than the book's statement):
for every probability measure `Q`, every class `𝒞` of measurable sets shattering no set of more
than `V` points, every `r ≥ 1` and every `0 < ε < 1`,
`D(ε, 𝒞, L_r(Q)) ≤ 2 (4e)^V (1/ε)^{rV}`. Since covering numbers are at most packing numbers
(p. 147), this bounds `N(ε, 𝒞, L_r(Q))`. -/
theorem setPackingNumber_le_haussler (Q : Measure α) [IsProbabilityMeasure Q]
    (𝒞 : Set (Set α)) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {V : ℕ}
    (hV : ∀ s : Finset α, EmpiricalProcess.Shatters 𝒞 s → s.card ≤ V) {r : ℝ} (hr : 1 ≤ r)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (setPackingNumber (ENNReal.ofReal r) Q (ENNReal.ofReal ε) 𝒞 : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * (4 * Real.exp 1) ^ V * (1 / ε) ^ (r * V)) := by
  classical
  set B : ℝ := 2 * (4 * Real.exp 1) ^ V * (1 / ε) ^ (r * V) with hB
  have hB0 : 0 ≤ B := by positivity
  have hr0 : 0 < r := by linarith
  set η : ℝ := ε ^ r with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hε0 r
  have hη1 : η ≤ 1 := Real.rpow_le_one hε0.le hε1.le hr0.le
  have hBη : 2 * (4 * Real.exp 1 / η) ^ V = B := by
    rw [hB, div_eq_mul_one_div (4 * Real.exp 1), mul_pow, mul_assoc, Real.rpow_mul
      (by positivity), Real.rpow_natCast, hη, Real.div_rpow zero_le_one hε0.le, Real.one_rpow]
  -- the bound for separated families of sets
  have hsets : ∀ S : Finset (Set α), (S : Set (Set α)) ⊆ 𝒞 →
      (∀ C ∈ S, ∀ D ∈ S, C ≠ D → ENNReal.ofReal η < Q (C ∆ D)) → (S.card : ℝ) ≤ B := by
    intro S hS hsep
    rw [← hBη]
    exact card_le_of_separated_haussler Q hV hS (fun C hC => hmeas C (hS hC)) hη0 hη1 hsep
  -- packing number of indicators
  have hpk : setPackingNumber (ENNReal.ofReal r) Q (ENNReal.ofReal ε) 𝒞 ≤ ⌊B⌋₊ := by
    refine lpPackingNumber_le_of_forall_finset fun S hS hsep => ?_
    obtain ⟨S₀, hS₀, rfl⟩ := Finset.subset_set_image_iff.1 hS
    have hinj : Set.InjOn (fun C : Set α => C.indicator (1 : α → ℝ)) S₀ := by
      intro C _ D _ hCD
      ext x
      have := congrFun hCD x
      by_cases hc : x ∈ C <;> by_cases hd : x ∈ D <;> simp_all [Set.indicator]
    rw [Finset.card_image_of_injOn hinj]
    refine Nat.le_floor (hsets S₀ hS₀ fun C hC D hD hCD => ?_)
    have hsepCD := hsep (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hC))
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hD)) (fun h => hCD (hinj hC hD h))
    simp only at hsepCD
    rw [eLpNorm_indicator_sub_indicator (hmeas C (hS₀ hC)) (hmeas D (hS₀ hD))
      (by simpa using hr0) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr0.le] at hsepCD
    have h1 := ENNReal.rpow_lt_rpow hsepCD hr0
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hε0.le hr0.le] at h1
  calc (setPackingNumber (ENNReal.ofReal r) Q (ENNReal.ofReal ε) 𝒞 : ℝ≥0∞)
      ≤ ((⌊B⌋₊ : ℕ∞) : ℝ≥0∞) := by exact_mod_cast hpk
    _ = ENNReal.ofReal (⌊B⌋₊ : ℝ) := by simp
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (Nat.floor_le hB0)

/-- **Theorem 2.6.4** (p. 201) in the form stated in the book, with the universal constant
`K = 2`: if the VC-dimension `V(𝒞)` of a class of measurable sets is `V ≥ 1`, then for every
probability measure `Q`, `r ≥ 1` and `0 < ε < 1`,
`D(ε, 𝒞, L_r(Q)) ≤ K V (4e)^V (1/ε)^{rV}`. (For `V = 0` the right side of the book's display
vanishes, while a nonempty class has packing number `1`; `setPackingNumber_le_haussler` covers
that case.) -/
theorem setPackingNumber_le_of_vcDim_eq (Q : Measure α) [IsProbabilityMeasure Q]
    (𝒞 : Set (Set α)) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {V : ℕ} (hdim : vcDim 𝒞 = V)
    (hV1 : 1 ≤ V) {r : ℝ} (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (setPackingNumber (ENNReal.ofReal r) Q (ENNReal.ofReal ε) 𝒞 : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * V * (4 * Real.exp 1) ^ V * (1 / ε) ^ (r * V)) := by
  have hV : ∀ s : Finset α, EmpiricalProcess.Shatters 𝒞 s → s.card ≤ V := fun s hs => by
    have := card_le_vcDim hs
    rw [hdim] at this
    exact_mod_cast this
  refine (setPackingNumber_le_haussler Q 𝒞 hmeas hV hr hε0 hε1).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 : (1 : ℝ) ≤ V := by exact_mod_cast hV1
  have h0 : 0 ≤ (4 * Real.exp 1) ^ V * (1 / ε) ^ (r * V) := by positivity
  nlinarith

end General

/-! ### Lemma 2.6.6 -/

section Variance

variable {ι : Type*} [DecidableEq ι]

/-- `x y / (x + y) ≤ min x y` for `x, y ≥ 0` (with `0 / 0 = 0`). -/
theorem mul_div_add_le_min {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y / (x + y) ≤ min x y := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h | h
  · rw [← h, div_zero]
    exact le_min hx hy
  · rw [div_le_iff₀ h]
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy]; nlinarith
    · rw [min_eq_right hxy]; nlinarith

/-- **Lemma 2.6.6** (p. 204). Let `p ≥ 0` be a mass function on the subsets of a finite set `s`
(the law of a random vector `Z ∈ {0,1}^s`), whose support shatters no set of more than `V` points.
For `i ∈ s` and `b ⊆ s \ {i}`, the term `p(b) p(b ∪ {i}) / (p(b) + p(b ∪ {i}))` is
`P(Z_j = 1_b(j), j ≠ i) · var(Z_i | Z_j = 1_b(j), j ≠ i)`; summed over `b` it is
`E var(Z_i | Z_j, j ≠ i)`. The lemma: `∑_i E var(Z_i | Z_j, j ≠ i) ≤ V ∑_u p(u)`. The proof bounds
each term by `min(p(b), p(b ∪ {i}))` as in the book and bounds the resulting weighted edge sum
(`cubeEdgeSum_le`) by induction on `s`, splitting each vertical pair into its larger and smaller
mass; this is the downward shift of the book carried out one coordinate at a time. -/
theorem sum_condVar_le (s : Finset ι) (V : ℕ) (p : Finset ι → ℝ) (hp : ∀ u, 0 ≤ p u)
    (hV : ∀ t, (cubeSupport s p).Shatters t → t.card ≤ V) :
    ∑ i ∈ s, ∑ b ∈ (s.erase i).powerset, p b * p (insert i b) / (p b + p (insert i b)) ≤
      V * ∑ u ∈ s.powerset, p u :=
  (sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_div_add_le_min (hp _) (hp _)).trans
    (cubeEdgeSum_le s V p hp hV)

end Variance

/-! ### Theorem 2.6.7 -/

section Functions

open MeasureTheory
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α]

/-- **Theorem 2.6.7** (p. 206), for packing numbers: for
a VC-subgraph class `𝓕` whose subgraphs shatter no set of more than `V` points, with measurable
envelope `F ≥ 0`, every probability measure `Q` with `0 < ‖F‖_{Q,r} < ∞`, `r ≥ 1` and
`0 < ε < 1`, `D(ε ‖F‖_{Q,r}, 𝓕, L_r(Q)) ≤ 2 (8e)^V (2/ε)^{rV}`. For `r = 1` this is
`2 (16e)^V (1/ε)^V`, which implies the book's `K V (16e)^V (1/ε)^V` with `K = 2` when `V ≥ 1`
(`lpPackingNumber_one_le_of_vcSubgraph`). For `r > 1` the constant is the `2 (8e)^V 2^{rV}`
delivered by the proof on p. 206; the book's displayed `r`-free constant `K V (16e)^V` is not
established here. -/
theorem lpPackingNumber_le_of_vcSubgraph_haussler (Q : Measure α) [IsProbabilityMeasure Q]
    (𝓕 : Set (α → ℝ)) (F : α → ℝ) (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓕F : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {V : ℕ}
    (hV : ∀ s : Finset (α × ℝ), EmpiricalProcess.Shatters (subgraph '' 𝓕) s → s.card ≤ V)
    {r : ℝ} (hr : 1 ≤ r) (hFr : Integrable (fun x => F x ^ r) Q) (hpos : 0 < ∫ x, F x ^ r ∂Q)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (lpPackingNumber (ENNReal.ofReal r) Q (ENNReal.ofReal (ε * (∫ x, F x ^ r ∂Q) ^ (1 / r)))
        𝓕 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (8 * Real.exp 1) ^ V * (2 / ε) ^ (r * V)) := by
  have hr0 : 0 < r := by linarith
  set R := envelopeDensityMeasure Q F r with hR
  have : IsProbabilityMeasure R :=
    isProbabilityMeasure_envelopeDensityMeasure Q hF hF0 hr hFr hpos
  have hRF : ∫ x, F x ∂R = (∫ x, F x ^ r ∂Q) / ∫ x, F x ^ (r - 1) ∂Q :=
    integral_envelopeDensityMeasure Q hF hF0 hr
  have hRFpos : 0 < ∫ x, F x ∂R := by
    rw [hRF]
    exact div_pos hpos (integral_rpow_sub_one_pos hF hF0 hr hFr hpos)
  have hFint : Integrable F R := Integrable.of_integral_ne_zero hRFpos.ne'
  have : IsProbabilityMeasure (subgraphMeasure R F) :=
    isProbabilityMeasure_subgraphMeasure R hF hF0 hFint hRFpos
  set η : ℝ := (ε / 2) ^ r with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos (by linarith) r
  have hη1 : η / 2 < 1 := by
    have : η ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hr0.le
    linarith
  have h1 := lpPackingNumber_le_lpPackingNumber_one_envelopeDensityMeasure Q hF hF0 hr hFr hpos
    h𝓕m h𝓕F (ε := ε / 2) (by linarith)
  have h2 := lpPackingNumber_one_le_setPackingNumber_subgraph R hRFpos h𝓕m h𝓕F hη0
  have h3 := setPackingNumber_le_haussler (subgraphMeasure R F) (subgraph '' 𝓕)
    (by rintro _ ⟨f, hf, rfl⟩; exact measurableSet_subgraph (h𝓕m f hf)) hV le_rfl
    (ε := η / 2) (by positivity) hη1
  rw [ENNReal.ofReal_one] at h3
  have he : 2 * (ε / 2) * (∫ x, F x ^ r ∂Q) ^ (1 / r) = ε * (∫ x, F x ^ r ∂Q) ^ (1 / r) := by
    ring
  rw [he] at h1
  have hconst : 2 * (4 * Real.exp 1) ^ V * (1 / (η / 2)) ^ ((1 : ℝ) * V) =
      2 * (8 * Real.exp 1) ^ V * (2 / ε) ^ (r * V) := by
    have hb : 1 / (η / 2) = 2 * (2 / ε) ^ r := by
      rw [hη, Real.div_rpow hε0.le (by norm_num), Real.div_rpow (by norm_num) hε0.le]
      have : 0 < ε ^ r := Real.rpow_pos_of_pos hε0 r
      have : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
      field_simp
    rw [hb, one_mul, Real.mul_rpow (by norm_num) (by positivity), Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    ring_nf
    rw [show (8 : ℝ) ^ V = 2 ^ V * 4 ^ V by rw [← mul_pow]; norm_num]
    ring
  calc (lpPackingNumber (ENNReal.ofReal r) Q
        (ENNReal.ofReal (ε * (∫ x, F x ^ r ∂Q) ^ (1 / r))) 𝓕 : ℝ≥0∞)
      ≤ (setPackingNumber 1 (subgraphMeasure R F) (ENNReal.ofReal (η / 2)) (subgraph '' 𝓕) :
          ℝ≥0∞) := by exact_mod_cast h1.trans h2
    _ ≤ ENNReal.ofReal (2 * (4 * Real.exp 1) ^ V * (1 / (η / 2)) ^ ((1 : ℝ) * V)) := h3
    _ = ENNReal.ofReal (2 * (8 * Real.exp 1) ^ V * (2 / ε) ^ (r * V)) := by rw [hconst]

/-- **Theorem 2.6.7** (p. 206) for `r = 1` in the form stated in the book, with `K = 2`: if the
subgraphs of `𝓕` shatter no set of more than `V ≥ 1` points, then
`D(ε Q F, 𝓕, L_1(Q)) ≤ K V (16e)^V (1/ε)^V`. -/
theorem lpPackingNumber_one_le_of_vcSubgraph (Q : Measure α) [IsProbabilityMeasure Q]
    (𝓕 : Set (α → ℝ)) (F : α → ℝ) (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓕F : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {V : ℕ}
    (hV : ∀ s : Finset (α × ℝ), EmpiricalProcess.Shatters (subgraph '' 𝓕) s → s.card ≤ V)
    (hV1 : 1 ≤ V) (hFi : Integrable F Q) (hpos : 0 < ∫ x, F x ∂Q) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    (lpPackingNumber 1 Q (ENNReal.ofReal (ε * ∫ x, F x ∂Q)) 𝓕 : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * V * (16 * Real.exp 1) ^ V * (1 / ε) ^ V) := by
  have h := lpPackingNumber_le_of_vcSubgraph_haussler Q 𝓕 F hF hF0 h𝓕m h𝓕F hV le_rfl
    (by simpa using hFi) (by simpa using hpos) hε0 hε1
  simp only [Real.rpow_one, ENNReal.ofReal_one, div_one, one_mul, Real.rpow_natCast] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : (1 : ℝ) ≤ V := by exact_mod_cast hV1
  have e : 2 * (8 * Real.exp 1) ^ V * (2 / ε) ^ V = 2 * (16 * Real.exp 1) ^ V * (1 / ε) ^ V := by
    ring_nf
    rw [show (16 : ℝ) ^ V = 2 ^ V * 8 ^ V by rw [← mul_pow]; norm_num]
    ring
  rw [e]
  have h0 : 0 ≤ (16 * Real.exp 1) ^ V * (1 / ε) ^ V := by positivity
  nlinarith

end Functions

end EmpiricalProcess
