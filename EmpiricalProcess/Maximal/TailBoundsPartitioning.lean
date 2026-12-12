/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The partitioning lemma of the proof of Theorem 2.14.32

van der Vaart and Wellner (2023), §2.14.6.2, **Lemma 2.14.49** (Partitioning, printed p. 358),
a step of the book's proof of Theorem 2.14.32. Given a partition `𝒯_q` of a (pseudo)metric space
`(T, ρ)` into sets of diameter at most `4^{−q+1}`, it builds coarser partitions
`𝒯_{q−1}, …, 𝒯_p` such that

* (i) every set of `𝒯_l` has diameter at most `4^{−l+1}`;
* (ii) every set of `𝒯_l` is the union of at most `k_l` sets of `𝒯_{l+1}`;
* (iii) `#𝒯_l ≤ N(4^{−l}, T, ρ) + #𝒯_{l+1}/k_l`;
* (iv) every set `T_{l,j} ∈ 𝒯_l` satisfies `N(4^{−m}, T_{l,j}, ρ) ≤ ∏_{i=l}^{m} k_i` for
  `l ≤ m < q`;

and, if `#𝒯_q ≤ (K 4^q)^V`, `N(4^{−l}, T, ρ) ≤ (K 4^l)^V` and `k_l ≥ 2·4^V`, then
`#𝒯_l ≤ 2 (K 4^l)^V`.

## Main results

* `exists_coarsening_step`: one step of the construction (the book's induction step), for any
  diameter bound `d` of the finer sets and any net radius `ε`: the coarser sets have diameter at
  most `2(d + ε)`.
* `exists_coarseningLabels`: **Lemma 2.14.49 (i)–(iii)**, for all levels `l < q` at once.
* `exists_finset_cover_atom`, `exists_finset_cover_atom_dist`: **Lemma 2.14.49 (iv)**.
* `ncard_range_coarseningLabels_le`, `ncard_range_coarseningLabels_le_rpow`: the **last
  assertion** of Lemma 2.14.49, for a general bound `B l` in place of `(K 4^l)^V`, and in the
  book's form.

## Conventions and deviations

* A partition of `T` is encoded by a labeling `c l : T → ℕ` (as in the library's generic
  chaining files): its sets are the nonempty fibers, and `#𝒯_l` is `(Set.range (c l)).ncard`.
  The finest partition is given at level `q` with finitely many sets.
* Diameters are stated as `c l x = c l y → dist x y ≤ 4 ε_l`, for a general radius sequence `ε`
  with `4 ε_{l+1} ≤ ε_l` (the book: `ε_l = 4^{−l}`). `N(ε_l, T, ρ) ≤ N_l` is the existence of
  `N_l` points `t_i ∈ T` with every point within `ε_l` of one of them. The net points lie in `T`
  (internal covering numbers); when `T` is a subset of a larger space this is slightly stronger
  than the book's `N(ε, T, ρ)` with arbitrary centers (the two differ by at most a factor `2` in
  the radius).
* The construction is carried out for every `l < q` (the book: `p ≤ l < q`, which is the
  restriction).
* (iii) holds with the integer part `⌊#𝒯_{l+1}/k_l⌋` (stronger than the book's quotient).
* (iv) is stated with centers in the set `T_{l,j}` and closed balls of radius `4 ε_{m+1} ≤ ε_m`.
* The last assertion is proved under `#𝒯_q ≤ 2 B_q` (the book: `#𝒯_q ≤ (K 4^q)^V`), for any
  `B` with `N_l ≤ B_l` and `2 B_{l+1} ≤ k_l B_l`; the book's case is `B_l = (K 4^l)^V`,
  `k_l ≥ 2·4^V`, `K ≥ 0`.
-/

namespace EmpiricalProcess

variable {T : Type*} [PseudoMetricSpace T]

/-! ### One coarsening step -/

/-- One step of the construction of **Lemma 2.14.49** (p. 358). Let `c'` label a partition of
`T` into finitely many sets of diameter at most `d`, let `t₁, …, t_N` be an `ε`-net of `T` and let
`k ≥ 1`. Then there is a coarser labeling `c` (every set of `c'` lies in a set of `c`) whose sets
have diameter at most `2(d + ε)`, each of which is the union of at most `k` sets of `c'`, and with
at most `N + ⌊#c'/k⌋` sets. -/
theorem exists_coarsening_step {c' : T → ℕ} (hfin : (Set.range c').Finite) {d ε : ℝ}
    (hdiam : ∀ x y, c' x = c' y → dist x y ≤ d) {N : ℕ} (t : Fin N → T)
    (hnet : ∀ x, ∃ i, dist x (t i) ≤ ε) {k : ℕ} (hk : 0 < k) :
    ∃ c : T → ℕ, (Set.range c).Finite ∧ (∀ x y, c' x = c' y → c x = c y) ∧
      (∀ x y, c x = c y → dist x y ≤ 2 * (d + ε)) ∧
      (∀ x, (c' '' {y | c y = c x}).ncard ≤ k) ∧
      (Set.range c).ncard ≤ N + (Set.range c').ncard / k := by
  classical
  set L : Finset ℕ := hfin.toFinset with hL
  -- the net point attached to each set of `c'` (through a chosen representative)
  let idx : ℕ → ℕ := fun a =>
    if h : ∃ x, c' x = a then ((hnet (Classical.choose h)).choose : ℕ) else 0
  have hidx : ∀ x, ∃ i : Fin N, idx (c' x) = i ∧ ∃ r, c' r = c' x ∧ dist r (t i) ≤ ε := by
    intro x
    have h : ∃ z, c' z = c' x := ⟨x, rfl⟩
    refine ⟨(hnet (Classical.choose h)).choose, ?_, Classical.choose h, Classical.choose_spec h,
      (hnet _).choose_spec⟩
    simp only [idx, h, dite_true]
  -- the sets of `c'` attached to the net point `i`, and the rank of a set among them
  let G : ℕ → Finset ℕ := fun i => L.filter (fun a => idx a = i)
  let rank : ℕ → ℕ := fun a => ((G (idx a)).filter (· < a)).card
  let F : ℕ → ℕ := fun a => Nat.pair (idx a) (rank a / k)
  have hrank_lt : ∀ i, ∀ b ∈ G i, ∀ b' ∈ G i, b < b' →
      ((G i).filter (· < b)).card < ((G i).filter (· < b')).card := by
    intro i b _ b' hb' hbb'
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨b, ?_, ?_⟩)
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hbb'⟩
    · rw [Finset.mem_filter]; exact ⟨‹b ∈ G i›, hbb'⟩
    · rw [Finset.mem_filter]; exact fun h => lt_irrefl _ h.2
  have hmemL : ∀ x, c' x ∈ L := fun x => hfin.mem_toFinset.2 ⟨x, rfl⟩
  have hmemG : ∀ x, c' x ∈ G (idx (c' x)) := fun x => by
    rw [Finset.mem_filter]; exact ⟨hmemL x, rfl⟩
  refine ⟨fun x => F (c' x), ?_, fun x y h => by simp only [h], ?_, ?_, ?_⟩
  · -- finitely many sets
    have : Set.range (fun x => F (c' x)) = F '' Set.range c' := by
      rw [← Set.range_comp]; rfl
    rw [this]; exact hfin.image F
  · -- diameter
    intro x y hxy
    have hp := Nat.pair_eq_pair.1 hxy
    obtain ⟨i, hi, r, hr, hrt⟩ := hidx x
    obtain ⟨j, hj, r', hr', hr't⟩ := hidx y
    have hij : i = j := Fin.ext (by rw [← hi, ← hj]; exact hp.1)
    subst hij
    have h1 := hdiam x r hr.symm
    have h2 := hdiam r' y hr'
    have h3 : dist (t i) r' ≤ ε := by rw [dist_comm]; exact hr't
    have h4 := dist_triangle4 x r (t i) r'
    have h5 := dist_triangle x r' y
    linarith
  · -- each set of `c` is the union of at most `k` sets of `c'`
    intro x
    set i := idx (c' x)
    set j := rank (c' x) / k
    have hsub : c' '' {y | F (c' y) = F (c' x)} ⊆ ↑((G i).filter (fun b => rank b / k = j)) := by
      rintro _ ⟨y, hy, rfl⟩
      have hp := Nat.pair_eq_pair.1 hy
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨?_, hp.2⟩
      have := hmemG y
      rwa [hp.1] at this
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    have hmaps : ∀ b ∈ (G i).filter (fun b => rank b / k = j),
        rank b ∈ Finset.Ico (k * j) (k * j + k) := by
      intro b hb
      rw [Finset.mem_filter] at hb
      have h1 := Nat.div_add_mod (rank b) k
      have h2 := Nat.mod_lt (rank b) hk
      rw [hb.2] at h1
      rw [Finset.mem_Ico]
      constructor <;> linarith [Nat.zero_le (rank b % k)]
    have hinj : Set.InjOn rank ↑((G i).filter (fun b => rank b / k = j)) := by
      intro b hb b' hb' heq
      rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
      have hbi : idx b = i := (Finset.mem_filter.1 hb.1).2
      have hbi' : idx b' = i := (Finset.mem_filter.1 hb'.1).2
      have hrb : rank b = ((G i).filter (· < b)).card := by simp only [rank, hbi]
      have hrb' : rank b' = ((G i).filter (· < b')).card := by simp only [rank, hbi']
      rcases lt_trichotomy b b' with h | h | h
      · have := hrank_lt i b hb.1 b' hb'.1 h; omega
      · exact h
      · have := hrank_lt i b' hb'.1 b hb.1 h; omega
    have := Finset.card_le_card_of_injOn rank hmaps hinj
    simpa using this
  · -- the number of sets
    have hsub : Set.range (fun x => F (c' x)) ⊆
        ↑(Finset.univ.biUnion fun i : Fin N =>
          (Finset.range ((G i).card / k + 1)).image (Nat.pair i)) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨i, hi, -⟩ := hidx x
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨rank (c' x) / k, ?_, ?_⟩⟩
      · rw [Finset.mem_range, Nat.lt_succ_iff]
        refine Nat.div_le_div_right ?_
        calc rank (c' x) ≤ (G (idx (c' x))).card := Finset.card_filter_le _ _
          _ = (G i).card := by rw [hi]
      · show Nat.pair i (rank (c' x) / k) = Nat.pair (idx (c' x)) (rank (c' x) / k)
        rw [hi]
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_biUnion_le.trans ?_
    have h1 : ∀ i : Fin N, ((Finset.range ((G i).card / k + 1)).image (Nat.pair i)).card ≤
        (G i).card / k + 1 := fun i => Finset.card_image_le.trans (by simp)
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, add_comm]
    refine Nat.add_le_add_left ?_ N
    -- `∑ᵢ ⌊gᵢ/k⌋ ≤ ⌊∑ᵢ gᵢ/k⌋ ≤ ⌊#L/k⌋`
    have hsumG : ∑ i : Fin N, (G i).card ≤ L.card := by
      have : ∑ i : Fin N, (G i).card =
          ∑ a ∈ L, (Finset.univ.filter fun i : Fin N => idx a = i).card := by
        show ∑ i : Fin N, (L.filter (fun a => idx a = i)).card = _
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [this]
      refine (Finset.sum_le_sum (g := fun _ => 1) fun a _ => ?_).trans ?_
      · exact Finset.card_le_one.2 fun i hi j hj => Fin.ext (by
          rw [Finset.mem_filter] at hi hj; rw [← hi.2, ← hj.2])
      · simp
    rw [Set.ncard_eq_toFinset_card _ hfin, ← hL]
    rw [Nat.le_div_iff_mul_le hk, Finset.sum_mul]
    exact (Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _).trans hsumG

/-! ### Lemma 2.14.49 (i)–(iii) -/

/-- **Lemma 2.14.49** (Partitioning, p. 358), (i)–(iii). Let `ε` be radii with
`4 ε_{l+1} ≤ ε_l` (the book: `ε_l = 4^{−l}`), let `N(ε_l, T, ρ) ≤ N_l` for every `l`, let
`k_l ≥ 1`, and let `c_q` label a partition of `T` into finitely many sets of diameter at most
`4 ε_q`. Then there are labelings `c l` with `c q = c_q` such that for every `l < q`:
(i) the sets of `c l` have diameter at most `4 ε_l` (and there are finitely many);
the partition `c (l+1)` refines `c l`, and (ii) every set of `c l` is the union of at most `k_l`
sets of `c (l+1)`; (iii) `#c_l ≤ N_l + ⌊#c_{l+1}/k_l⌋`. -/
theorem exists_coarseningLabels {ε : ℕ → ℝ} (hε : ∀ l, 4 * ε (l + 1) ≤ ε l) {N : ℕ → ℕ}
    (hnet : ∀ l, ∃ t : Fin (N l) → T, ∀ x, ∃ i, dist x (t i) ≤ ε l) {k : ℕ → ℕ}
    (hk : ∀ l, 0 < k l) {q : ℕ} {cq : T → ℕ} (hfin : (Set.range cq).Finite)
    (hdiam : ∀ x y, cq x = cq y → dist x y ≤ 4 * ε q) :
    ∃ c : ℕ → T → ℕ, c q = cq ∧ ∀ l ≤ q, (Set.range (c l)).Finite ∧
      (∀ x y, c l x = c l y → dist x y ≤ 4 * ε l) ∧
      (l < q → (∀ x y, c (l + 1) x = c (l + 1) y → c l x = c l y) ∧
        (∀ x, (c (l + 1) '' {y | c l y = c l x}).ncard ≤ k l) ∧
        (Set.range (c l)).ncard ≤ N l + (Set.range (c (l + 1))).ncard / k l) := by
  -- the property of level `l`, in terms of the labelings at levels `l` and `l + 1`
  let Good : (T → ℕ) → (T → ℕ) → ℕ → Prop := fun a b l =>
    (Set.range a).Finite ∧ (∀ x y, a x = a y → dist x y ≤ 4 * ε l) ∧
      (l < q → (∀ x y, b x = b y → a x = a y) ∧ (∀ x, (b '' {y | a y = a x}).ncard ≤ k l) ∧
        (Set.range a).ncard ≤ N l + (Set.range b).ncard / k l)
  suffices key : ∀ j ≤ q, ∃ c : ℕ → T → ℕ, c q = cq ∧
      ∀ l, q - j ≤ l → l ≤ q → Good (c l) (c (l + 1)) l by
    obtain ⟨c, hcq, hc⟩ := key q le_rfl
    exact ⟨c, hcq, fun l hl => hc l (by omega) hl⟩
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ => cq, rfl, fun l hl hlq => ?_⟩
    have : l = q := by omega
    subst this
    exact ⟨hfin, hdiam, fun h => absurd h (lt_irrefl _)⟩
  | succ j ih =>
    intro hj
    obtain ⟨c, hcq, hc⟩ := ih (by omega)
    set l₀ := q - (j + 1) with hl₀
    have hl₀q : l₀ < q := by omega
    have hl₀1 : l₀ + 1 = q - j := by omega
    obtain ⟨hf1, hd1, -⟩ := hc (l₀ + 1) (by omega) (by omega)
    obtain ⟨t, ht⟩ := hnet l₀
    obtain ⟨cn, hcnf, hcnn, hcnd, hcnk, hcnc⟩ :=
      exists_coarsening_step hf1 hd1 t ht (hk l₀)
    refine ⟨Function.update c l₀ cn, ?_, fun l hl hlq => ?_⟩
    · rw [Function.update_of_ne hl₀q.ne', hcq]
    · have hne1 : l + 1 ≠ l₀ := by omega
      rw [Function.update_of_ne hne1]
      by_cases hll : l = l₀
      · rw [hll, Function.update_self]
        refine ⟨hcnf, fun x y h => (hcnd x y h).trans ?_, fun _ => ⟨hcnn, hcnk, hcnc⟩⟩
        have := hε l₀
        linarith
      · rw [Function.update_of_ne hll]
        exact hc l (by omega) hlq

/-! ### Lemma 2.14.49 (iv) -/

omit [PseudoMetricSpace T] in
/-- Refinement along a chain of levels: if `c (i+1)` refines `c i` for `l ≤ i < m`, then
`c m` refines `c l`. -/
theorem eq_of_refines_chain {c : ℕ → T → ℕ} {l m : ℕ}
    (hnest : ∀ i, l ≤ i → i < m → ∀ x y, c (i + 1) x = c (i + 1) y → c i x = c i y)
    (hlm : l ≤ m) {x y : T} (h : c m x = c m y) : c l x = c l y := by
  induction m, hlm using Nat.le_induction with
  | base => exact h
  | succ m hlm ih =>
    exact ih (fun i hi him => hnest i hi (by omega)) (hnest m hlm (by omega) x y h)

omit [PseudoMetricSpace T] in
/-- From a labeling `f` with finitely many values and a set `B` meeting at most `n` of its
classes, a finite subset `R ⊆ B` of at most `n` points meeting every class that `B` meets. -/
theorem exists_finset_labelReps {f : T → ℕ} (hf : (Set.range f).Finite) (B : Set T) {n : ℕ}
    (h : (f '' B).ncard ≤ n) :
    ∃ R : Finset T, R.card ≤ n ∧ (∀ r ∈ R, r ∈ B) ∧ ∀ y ∈ B, ∃ r ∈ R, f r = f y := by
  classical
  have hB : (f '' B).Finite := hf.subset (Set.image_subset_range f B)
  have hg : ∀ a ∈ f '' B, ∃ y, y ∈ B ∧ f y = a := fun a ha => ha
  choose g hgB hgf using hg
  refine ⟨hB.toFinset.attach.image fun a => g a.1 (hB.mem_toFinset.1 a.2), ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rwa [Finset.card_attach, ← Set.ncard_eq_toFinset_card _ hB]
  · intro r hr
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr
    exact hgB _ _
  · intro y hy
    have ha : f y ∈ f '' B := ⟨y, hy, rfl⟩
    exact ⟨g (f y) ha, Finset.mem_image.2 ⟨⟨f y, hB.mem_toFinset.2 ha⟩, Finset.mem_attach _ _,
      rfl⟩, hgf _ ha⟩

omit [PseudoMetricSpace T] in
/-- **Lemma 2.14.49 (iv)** (p. 358), combinatorial form: if `c (i+1)` refines `c i` with every
set of `c i` the union of at most `k_i` sets of `c (i+1)` (`l ≤ i < q`), and the labelings at
levels `l < i ≤ q` take finitely many values, then for `l ≤ m < q` every set of `c l` is the
union of at most `∏_{i=l}^{m} k_i` sets of `c (m+1)`: there are at most that many points of the
set meeting every one of its subsets of level `m + 1`. -/
theorem exists_finset_cover_atom {c : ℕ → T → ℕ} {k : ℕ → ℕ} {q l : ℕ}
    (hfin : ∀ i, l < i → i ≤ q → (Set.range (c i)).Finite)
    (hnest : ∀ i, l ≤ i → i < q → ∀ x y, c (i + 1) x = c (i + 1) y → c i x = c i y)
    (hcount : ∀ i, l ≤ i → i < q → ∀ x, (c (i + 1) '' {y | c i y = c i x}).ncard ≤ k i)
    (x : T) {m : ℕ} (hlm : l ≤ m) (hmq : m < q) :
    ∃ S : Finset T, S.card ≤ ∏ i ∈ Finset.Ico l (m + 1), k i ∧ (∀ s ∈ S, c l s = c l x) ∧
      ∀ y, c l y = c l x → ∃ s ∈ S, c (m + 1) s = c (m + 1) y := by
  classical
  induction m, hlm using Nat.le_induction with
  | base =>
    obtain ⟨R, hR, hRB, hRc⟩ := exists_finset_labelReps (hfin (l + 1) (by omega) (by omega))
      {y | c l y = c l x} (hcount l le_rfl hmq x)
    refine ⟨R, by simpa using hR, fun r hr => hRB r hr, fun y hy => hRc y hy⟩
  | succ m hlm ih =>
    obtain ⟨S, hS, hSx, hSc⟩ := ih (by omega)
    have hR : ∀ s : T, ∃ R : Finset T, R.card ≤ k (m + 1) ∧
        (∀ r ∈ R, c (m + 1) r = c (m + 1) s) ∧
        ∀ y, c (m + 1) y = c (m + 1) s → ∃ r ∈ R, c (m + 1 + 1) r = c (m + 1 + 1) y := fun s =>
      exists_finset_labelReps (hfin (m + 1 + 1) (by omega) (by omega))
        {y | c (m + 1) y = c (m + 1) s}
        (hcount (m + 1) (by omega) hmq s)
    choose R hRk hRs hRc using hR
    refine ⟨S.biUnion R, ?_, ?_, ?_⟩
    · refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun s _ => hRk s).trans ?_
      rw [Finset.sum_const, smul_eq_mul, Finset.prod_Ico_succ_top (by omega)]
      exact Nat.mul_le_mul_right _ hS
    · intro r hr
      obtain ⟨s, hs, hrs⟩ := Finset.mem_biUnion.1 hr
      rw [← hSx s hs]
      exact eq_of_refines_chain (fun i hi him => hnest i hi (by omega)) (by omega)
        (hRs s r hrs)
    · intro y hy
      obtain ⟨s, hs, hsy⟩ := hSc y hy
      obtain ⟨r, hr, hry⟩ := hRc s y hsy.symm
      exact ⟨r, Finset.mem_biUnion.2 ⟨s, hs, hr⟩, hry⟩

/-- **Lemma 2.14.49 (iv)** (p. 358), covering form: in the situation of
`exists_coarseningLabels`, for `l ≤ m < q` every set `T_{l,j}` of `c l` is covered by at most
`∏_{i=l}^{m} k_i` closed balls of radius `4 ε_{m+1} ≤ ε_m` (the book: `4^{−m}`) centered in
`T_{l,j}`, so `N(ε_m, T_{l,j}, ρ) ≤ ∏_{i=l}^{m} k_i`. -/
theorem exists_finset_cover_atom_dist {ε : ℕ → ℝ} {c : ℕ → T → ℕ} {k : ℕ → ℕ} {q l : ℕ}
    (hfin : ∀ i, l < i → i ≤ q → (Set.range (c i)).Finite)
    (hdiam : ∀ i, l < i → i ≤ q → ∀ x y, c i x = c i y → dist x y ≤ 4 * ε i)
    (hnest : ∀ i, l ≤ i → i < q → ∀ x y, c (i + 1) x = c (i + 1) y → c i x = c i y)
    (hcount : ∀ i, l ≤ i → i < q → ∀ x, (c (i + 1) '' {y | c i y = c i x}).ncard ≤ k i)
    (x : T) {m : ℕ} (hlm : l ≤ m) (hmq : m < q) :
    ∃ S : Finset T, S.card ≤ ∏ i ∈ Finset.Ico l (m + 1), k i ∧ (∀ s ∈ S, c l s = c l x) ∧
      ∀ y, c l y = c l x → ∃ s ∈ S, dist y s ≤ 4 * ε (m + 1) := by
  obtain ⟨S, hS, hSx, hSc⟩ := exists_finset_cover_atom hfin hnest hcount x hlm hmq
  refine ⟨S, hS, hSx, fun y hy => ?_⟩
  obtain ⟨s, hs, hsy⟩ := hSc y hy
  exact ⟨s, hs, hdiam (m + 1) (by omega) (by omega) y s hsy.symm⟩

/-! ### The last assertion of Lemma 2.14.49 -/

omit [PseudoMetricSpace T] in
/-- The **last assertion of Lemma 2.14.49** (p. 358), for a general bound: if the labelings
satisfy (iii) for `l < q`, `N_l ≤ B_l`, `2 B_{l+1} ≤ k_l B_l` (`k_l ≥ 1`) and `#c_q ≤ 2 B_q`,
then `#c_l ≤ 2 B_l` for every `l ≤ q`. -/
theorem ncard_range_coarseningLabels_le {c : ℕ → T → ℕ} {N k : ℕ → ℕ} {q : ℕ} {B : ℕ → ℝ}
    (hk : ∀ l, 0 < k l)
    (hcount : ∀ l < q, (Set.range (c l)).ncard ≤ N l + (Set.range (c (l + 1))).ncard / k l)
    (hN : ∀ l, (N l : ℝ) ≤ B l) (hB : ∀ l, 2 * B (l + 1) ≤ k l * B l)
    (hq : ((Set.range (c q)).ncard : ℝ) ≤ 2 * B q) :
    ∀ l ≤ q, ((Set.range (c l)).ncard : ℝ) ≤ 2 * B l := by
  suffices key : ∀ j ≤ q, ((Set.range (c (q - j))).ncard : ℝ) ≤ 2 * B (q - j) by
    intro l hl
    have := key (q - l) (by omega)
    rwa [show q - (q - l) = l by omega] at this
  intro j
  induction j with
  | zero => intro _; simpa using hq
  | succ j ih =>
    intro hj
    set l := q - (j + 1) with hl
    have hl1 : q - j = l + 1 := by omega
    have ih' := ih (by omega)
    rw [hl1] at ih'
    have hkl : (0 : ℝ) < k l := by exact_mod_cast hk l
    have h1 : ((Set.range (c l)).ncard : ℝ) ≤
        N l + ((Set.range (c (l + 1))).ncard / k l : ℕ) := by
      exact_mod_cast hcount l (by omega)
    have h2 : (((Set.range (c (l + 1))).ncard / k l : ℕ) : ℝ) ≤ B l := by
      refine (Nat.cast_div_le).trans ?_
      rw [div_le_iff₀ hkl]
      nlinarith [hB l]
    linarith [hN l]

omit [PseudoMetricSpace T] in
/-- The **last assertion of Lemma 2.14.49** (p. 358) in the book's form: if the labelings
satisfy (iii) for `l < q`, `N(4^{−l}, T, ρ) ≤ N_l ≤ (K 4^l)^V`, `k_l ≥ 2·4^V` and
`#𝒯_q ≤ (K 4^q)^V` (`K ≥ 0`), then `#𝒯_l ≤ 2 (K 4^l)^V` for every `l ≤ q`. -/
theorem ncard_range_coarseningLabels_le_rpow {c : ℕ → T → ℕ} {N k : ℕ → ℕ} {q : ℕ} {K V : ℝ}
    (hK : 0 ≤ K) (hk : ∀ l, 0 < k l)
    (hcount : ∀ l < q, (Set.range (c l)).ncard ≤ N l + (Set.range (c (l + 1))).ncard / k l)
    (hN : ∀ l, (N l : ℝ) ≤ (K * 4 ^ l) ^ V) (hkV : ∀ l, 2 * (4 : ℝ) ^ V ≤ k l)
    (hq : ((Set.range (c q)).ncard : ℝ) ≤ (K * 4 ^ q) ^ V) :
    ∀ l ≤ q, ((Set.range (c l)).ncard : ℝ) ≤ 2 * (K * 4 ^ l) ^ V := by
  refine ncard_range_coarseningLabels_le hk hcount hN (fun l => ?_) ?_
  · have h0 : 0 ≤ (K * 4 ^ l) ^ V := Real.rpow_nonneg (by positivity) _
    rw [pow_succ, ← mul_assoc, Real.mul_rpow (by positivity) (by norm_num)]
    nlinarith [hkV l]
  · have h0 : 0 ≤ (K * 4 ^ q) ^ V := Real.rpow_nonneg (by positivity) _
    linarith

private theorem abs_sub_div_le {z w a : ℝ} (ha : 0 < a) (h : |z * a - w * a| ≤ 1) :
    |z - w| ≤ a⁻¹ := by
  have : z - w = (z * a - w * a) / a := by field_simp
  rw [this, abs_div, abs_of_pos ha, ← one_div]
  exact div_le_div_of_nonneg_right h ha.le

private theorem floor_mul_pow_le (x : Set.Icc (0 : ℝ) 1) (l : ℕ) :
    ⌊(x : ℝ) * 4 ^ l⌋₊ ≤ 4 ^ l := by
  have := Nat.floor_le_floor
    (mul_le_mul_of_nonneg_right x.2.2 (by positivity : (0 : ℝ) ≤ 4 ^ l))
  have h' : ⌊(4 : ℝ) ^ l⌋₊ = 4 ^ l := by simpa using Nat.floor_natCast (R := ℝ) (4 ^ l)
  rw [one_mul, h'] at this
  exact this

/-- The points `j 4^{−l}`, `0 ≤ j ≤ 4^l`, form a `4^{−l}`-net of `[0, 1]`. -/
private theorem unitIcc_net (l : ℕ) : ∃ t : Fin (4 ^ l + 1) → Set.Icc (0 : ℝ) 1,
    ∀ x, ∃ i, dist x (t i) ≤ (4 : ℝ)⁻¹ ^ l := by
  have h4 : (0 : ℝ) < 4 ^ l := by positivity
  refine ⟨fun i => ⟨(i : ℝ) / 4 ^ l, div_nonneg (Nat.cast_nonneg _) h4.le,
    (div_le_one h4).2 (by exact_mod_cast Nat.lt_succ_iff.1 i.2)⟩, fun x => ?_⟩
  have hx0 : 0 ≤ (x : ℝ) * 4 ^ l := mul_nonneg x.2.1 h4.le
  refine ⟨⟨⌊(x : ℝ) * 4 ^ l⌋₊, Nat.lt_succ_iff.2 (floor_mul_pow_le x l)⟩, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, inv_pow]
  refine abs_sub_div_le h4 ?_
  have h1 := Nat.floor_le hx0
  have h2 := Nat.lt_floor_add_one ((x : ℝ) * 4 ^ l)
  rw [div_mul_cancel₀ _ h4.ne', abs_le]
  constructor <;> linarith

private theorem unitIcc_range_subset (q : ℕ) :
    (Set.range fun x : Set.Icc (0 : ℝ) 1 => ⌊(x : ℝ) * 4 ^ q⌋₊) ⊆
      ↑(Finset.range (4 ^ q + 1)) := by
  rintro _ ⟨x, rfl⟩
  rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
  exact floor_mul_pow_le x q

private theorem unitIcc_diam (q : ℕ) (x y : Set.Icc (0 : ℝ) 1)
    (hxy : ⌊(x : ℝ) * 4 ^ q⌋₊ = ⌊(y : ℝ) * 4 ^ q⌋₊) : dist x y ≤ 4 * (4 : ℝ)⁻¹ ^ q := by
  have h4 : (0 : ℝ) < 4 ^ q := by positivity
  have hx := Nat.floor_le (mul_nonneg x.2.1 h4.le)
  have hx' := Nat.lt_floor_add_one ((x : ℝ) * 4 ^ q)
  have hy := Nat.floor_le (mul_nonneg y.2.1 h4.le)
  have hy' := Nat.lt_floor_add_one ((y : ℝ) * 4 ^ q)
  rw [hxy] at hx hx'
  rw [Subtype.dist_eq, Real.dist_eq, inv_pow]
  have := abs_sub_div_le h4 (z := (x : ℝ)) (w := y) (by rw [abs_le]; constructor <;> linarith)
  have h0 : (0 : ℝ) ≤ (4 ^ q)⁻¹ := by positivity
  linarith

/-- **Non-vacuity of Lemma 2.14.49** (i)–(iii): on `T = [0, 1]` with `ε_l = 4^{−l}`, the points
`j 4^{−l}`, `0 ≤ j ≤ 4^l`, give `N(4^{−l}, [0, 1]) ≤ 4^l + 1`, and the labeling `⌊x 4^q⌋` of level
`q` has finitely many sets of diameter at most `4^{−q} ≤ 4 ε_q`. The lemma then provides, for any
`k_l ≥ 1`, nested partitions of `[0, 1]` at every level `l < q` with sets of diameter at most
`4^{−l+1}`, each a union of at most `k_l` sets of the next level, and with at most
`4^l + 1 + ⌊#𝒯_{l+1}/k_l⌋` sets. -/
example (q : ℕ) (k : ℕ → ℕ) (hk : ∀ l, 0 < k l) :
    ∃ c : ℕ → Set.Icc (0 : ℝ) 1 → ℕ, ∀ l < q,
      (∀ x y, c l x = c l y → dist x y ≤ 4 * (4 : ℝ)⁻¹ ^ l) ∧
      (∀ x y, c (l + 1) x = c (l + 1) y → c l x = c l y) ∧
      (∀ x, (c (l + 1) '' {y | c l y = c l x}).ncard ≤ k l) ∧
      (Set.range (c l)).ncard ≤ (4 ^ l + 1) + (Set.range (c (l + 1))).ncard / k l := by
  obtain ⟨c, -, hc⟩ := exists_coarseningLabels (ε := fun l => (4 : ℝ)⁻¹ ^ l)
    (fun l => le_of_eq (by rw [pow_succ]; ring)) unitIcc_net hk
    ((Finset.finite_toSet _).subset (unitIcc_range_subset q)) (unitIcc_diam q)
  exact ⟨c, fun l hl => ⟨(hc l hl.le).2.1, ((hc l hl.le).2.2 hl).1, ((hc l hl.le).2.2 hl).2.1,
    ((hc l hl.le).2.2 hl).2.2⟩⟩

/-- **Non-vacuity of Lemma 2.14.49** (iv) and of its last assertion
(`exists_finset_cover_atom_dist`, `ncard_range_coarseningLabels_le_rpow`): on `T = [0, 1]` with
`ε_l = 4^{−l}`, `k_l = 8 = 2·4^V`, `K = 2`, `V = 1`, we have `N_l = 4^l + 1 ≤ (2·4^l)^1` and
`#𝒯_q ≤ 4^q + 1 ≤ (2·4^q)^1`, so the partitions satisfy `#𝒯_l ≤ 2 (2·4^l)^1` for `l ≤ q`, and
every set of `𝒯_l` is covered by at most `8^{m−l+1}` closed balls of radius `4·4^{−m−1}` centered
in it, for `l ≤ m < q`. -/
example (q : ℕ) :
    ∃ c : ℕ → Set.Icc (0 : ℝ) 1 → ℕ,
      (∀ l ≤ q, ((Set.range (c l)).ncard : ℝ) ≤ 2 * (2 * 4 ^ l) ^ (1 : ℝ)) ∧
      ∀ x l m, l ≤ m → m < q → ∃ S : Finset (Set.Icc (0 : ℝ) 1),
        S.card ≤ ∏ _i ∈ Finset.Ico l (m + 1), 8 ∧ (∀ s ∈ S, c l s = c l x) ∧
        ∀ y, c l y = c l x → ∃ s ∈ S, dist y s ≤ 4 * (4 : ℝ)⁻¹ ^ (m + 1) := by
  obtain ⟨c, hcq, hc⟩ := exists_coarseningLabels (ε := fun l => (4 : ℝ)⁻¹ ^ l)
    (fun l => le_of_eq (by rw [pow_succ]; ring)) unitIcc_net (k := fun _ => 8)
    (fun _ => by norm_num) ((Finset.finite_toSet _).subset (unitIcc_range_subset q))
    (unitIcc_diam q)
  have h4 : ∀ l : ℕ, (1 : ℝ) ≤ 4 ^ l := fun l => one_le_pow₀ (by norm_num)
  refine ⟨c, ncard_range_coarseningLabels_le_rpow (N := fun l => 4 ^ l + 1) (K := 2) (V := 1)
    (by norm_num) (fun _ => by norm_num) (fun l hl => ((hc l hl.le).2.2 hl).2.2)
    (fun l => ?_) (fun _ => by norm_num) ?_, fun x l m hlm hmq => ?_⟩
  · rw [Real.rpow_one]; push_cast; linarith [h4 l]
  · rw [Real.rpow_one, hcq]
    have := Set.ncard_le_ncard (unitIcc_range_subset q) (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Finset.card_range] at this
    have h : ((Set.range fun x : Set.Icc (0 : ℝ) 1 => ⌊(x : ℝ) * 4 ^ q⌋₊).ncard : ℝ) ≤
        4 ^ q + 1 := by exact_mod_cast this
    linarith [h4 q]
  · exact exists_finset_cover_atom_dist (ε := fun l => (4 : ℝ)⁻¹ ^ l) (k := fun _ => 8)
      (fun i _ hi => (hc i hi).1) (fun i _ hi => (hc i hi).2.1)
      (fun i _ hi => ((hc i hi.le).2.2 hi).1) (fun i _ hi => ((hc i hi.le).2.2 hi).2.1) x hlm hmq

end EmpiricalProcess
