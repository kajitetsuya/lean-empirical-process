/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.Subgraph
import EmpiricalProcess.Bracketing.Monotone
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Fat shattering

van der Vaart and Wellner (2023), §2.6.7, pp. 216–217, and Problem 2.6.24 (p. 221).

A finite set of points `(x₁, t₁), …, (xₙ, tₙ)` of `X × ℝ` is *shattered at margin `ε`* by a class
`F` of functions if for every subset `I` of the points some `f ∈ F` has `f(xᵢ) ≥ tᵢ + ε` for the
points in `I` and `f(xᵢ) ≤ tᵢ` for the others. The *fat-shattering dimension* `V(ε, F)` is the
largest number of points shattered at margin `ε` (p. 216).

## Main declarations

* `FatShatters`, `fatDim`: the fat-shattering dimension `V(ε, F)` (p. 216), as a supremum in
  `ℕ∞` (it is `⊤` if arbitrarily large sets are shattered at margin `ε`).
* `fatDim_le_vcDimSubgraph`: `V(ε, F) ≤ V(F)` for every `ε > 0` (p. 216).
* `fatDim_eq_vcDimSubgraph_of_smul`: **Problem 2.6.24** (p. 221). The book assumes that `F` is
  closed under multiplication by all real scalars; closure under positive scalars suffices.
* `FatShatters.card_sub_one_mul_le`: the argument of **Example 2.6.26** (pp. 216–217) for a
  general class on a linearly ordered set whose members have total variation at most `V`:
  `(n − 1) ε ≤ V` for `n` points shattered at margin `ε`.
* `fatDim_le_of_monotone_unit`, `fatDim_monotoneUnitClass_le`: **Example 2.6.26**,
  `V(ε, F) ≤ 1 + 1/ε` for the monotone (nondecreasing or nonincreasing) functions into `[0, 1]`
  on a linear order, and on `ℝ` (the library's `monotoneUnitClass`).
* `vcDimSubgraph_monotone_unit_eq_top`, `vcDimSubgraph_monotoneUnitClass_eq_top`: the same class
  is not VC (Example 2.6.26, p. 216), on any infinite linear order.

## Implementation notes

* The points are elements of `X × ℝ`, as in the book's description of the subgraph picking out
  the points `(xᵢ, tᵢ)` with margin `ε`; the definition is purely combinatorial (no measurability).
* The book takes the functions with values in `[0, 1]` throughout §2.6.7; the results here need
  this only where stated.
* Theorems 2.6.25, 2.6.27 and 2.6.28 (entropy bounds in terms of the fat-shattering dimension),
  whose proofs the book does not give (it cites Mendelson and Vershynin (2003) and Rudelson and
  Vershynin (2006)), enter as explicit hypotheses in `EmpiricalProcess.VC.FatShatteringEntropy`,
  together with their consequences in the book.
-/

namespace EmpiricalProcess

open Finset

variable {α : Type*}

/-! ### Definitions -/

/-- The finite set `P` of points of `α × ℝ` is shattered by `F` at margin `ε` (p. 216): for every
`I ⊆ P` some `f ∈ F` satisfies `f x ≥ t + ε` for `(x, t) ∈ I` and `f x ≤ t` for `(x, t) ∈ P \ I`. -/
def FatShatters (F : Set (α → ℝ)) (ε : ℝ) (P : Finset (α × ℝ)) : Prop :=
  ∀ I ⊆ P, ∃ f ∈ F, ∀ p ∈ P, (p ∈ I → p.2 + ε ≤ f p.1) ∧ (p ∉ I → f p.1 ≤ p.2)

/-- The fat-shattering dimension `V(ε, F)` (p. 216): the supremum of the cardinalities of the
finite sets shattered by `F` at margin `ε`. -/
noncomputable def fatDim (F : Set (α → ℝ)) (ε : ℝ) : ℕ∞ :=
  ⨆ (P : Finset (α × ℝ)) (_ : FatShatters F ε P), (P.card : ℕ∞)

variable {F G : Set (α → ℝ)} {ε ε' : ℝ} {P : Finset (α × ℝ)}

theorem card_le_fatDim (h : FatShatters F ε P) : (P.card : ℕ∞) ≤ fatDim F ε :=
  le_iSup₂ (f := fun (P : Finset (α × ℝ)) (_ : FatShatters F ε P) => (P.card : ℕ∞)) P h

theorem fatDim_le_iff {n : ℕ∞} :
    fatDim F ε ≤ n ↔ ∀ P : Finset (α × ℝ), FatShatters F ε P → (P.card : ℕ∞) ≤ n :=
  iSup₂_le_iff

theorem FatShatters.mono_class (h : FatShatters F ε P) (hFG : F ⊆ G) : FatShatters G ε P := by
  intro I hI
  obtain ⟨f, hf, hfI⟩ := h I hI
  exact ⟨f, hFG hf, hfI⟩

theorem FatShatters.mono_margin (h : FatShatters F ε' P) (hεε' : ε ≤ ε') : FatShatters F ε P := by
  intro I hI
  obtain ⟨f, hf, hfI⟩ := h I hI
  exact ⟨f, hf, fun p hp =>
    ⟨fun hpI => le_trans (by linarith) ((hfI p hp).1 hpI), (hfI p hp).2⟩⟩

theorem FatShatters.mono_set (h : FatShatters F ε P) {Q : Finset (α × ℝ)} (hQ : Q ⊆ P) :
    FatShatters F ε Q := by
  intro I hI
  obtain ⟨f, hf, hfI⟩ := h I (hI.trans hQ)
  exact ⟨f, hf, fun p hp => hfI p (hQ hp)⟩

theorem fatDim_mono (hFG : F ⊆ G) : fatDim F ε ≤ fatDim G ε :=
  fatDim_le_iff.2 fun _ h => card_le_fatDim (h.mono_class hFG)

/-- `V(ε, F)` is nonincreasing in `ε`. -/
theorem fatDim_anti (hεε' : ε ≤ ε') : fatDim F ε' ≤ fatDim F ε :=
  fatDim_le_iff.2 fun _ h => card_le_fatDim (h.mono_margin hεε')

/-! ### Comparison with the VC-dimension -/

/-- Shattering at a positive margin implies shattering by the subgraphs (p. 216). -/
theorem FatShatters.shatters_subgraph (h : FatShatters F ε P) (hε : 0 < ε) :
    Shatters (subgraph '' F) P := by
  intro I hI
  obtain ⟨f, hf, hfI⟩ := h I hI
  refine ⟨subgraph f, ⟨f, hf, rfl⟩, ?_⟩
  ext p
  simp only [Set.mem_inter_iff, Finset.mem_coe, mem_subgraph]
  constructor
  · rintro ⟨hp, hlt⟩
    by_contra hpI
    exact absurd ((hfI p hp).2 hpI) (not_le.2 hlt)
  · intro hpI
    have hp := hI hpI
    exact ⟨hp, by linarith [(hfI p hp).1 hpI]⟩

/-- `V(ε, F) ≤ V(F)` for every `ε > 0` (p. 216). -/
theorem fatDim_le_vcDimSubgraph (hε : 0 < ε) : fatDim F ε ≤ vcDimSubgraph F :=
  fatDim_le_iff.2 fun _ h => card_le_vcDim (h.shatters_subgraph hε)

/-- If `F` is closed under multiplication by positive scalars, a set shattered by the subgraphs
of `F` can be rescaled to a set of the same size shattered at any margin `ε > 0`. -/
theorem vcDimSubgraph_le_fatDim_of_smul (hF : ∀ c : ℝ, 0 < c → ∀ f ∈ F, c • f ∈ F)
    (hε : 0 < ε) : vcDimSubgraph F ≤ fatDim F ε := by
  classical
  refine vcDim_le_iff.2 fun P hP => ?_
  obtain ⟨w, hw⟩ := hP.exists_witness
  set M : Finset ℝ := P.powerset.biUnion fun I => I.image fun p => w I p.1 - p.2 with hM
  obtain ⟨δ, hδ, hδM⟩ := exists_pos_lt_of_finset M
  set c : ℝ := ε / δ with hc
  have hc0 : 0 < c := div_pos hε hδ
  set e : α × ℝ → α × ℝ := fun p => (p.1, c * p.2) with he
  have hinj : Function.Injective e := by
    rintro ⟨x, t⟩ ⟨y, u⟩ hxy
    simp only [he, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (mul_left_cancel₀ hc0.ne' hxy.2)
  have key : FatShatters F ε (P.image e) := by
    intro I' _
    set I := P.filter fun p => e p ∈ I' with hI
    have hIP : I ⊆ P := filter_subset _ _
    obtain ⟨hwF, hwP⟩ := hw I hIP
    refine ⟨c • w I, hF c hc0 _ hwF, ?_⟩
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    simp only [he, Pi.smul_apply, smul_eq_mul]
    have hmem : p ∈ I ↔ e p ∈ I' := by simp [hI, hp]
    constructor
    · intro hpI'
      have hpI : p ∈ I := hmem.2 hpI'
      have hsub : p ∈ subgraph (w I) := by
        have : p ∈ (P : Set (α × ℝ)) ∩ subgraph (w I) := by rw [hwP]; exact hpI
        exact this.2
      have hlt : p.2 < w I p.1 := hsub
      have hδlt : δ < w I p.1 - p.2 := by
        refine hδM _ ?_ (by linarith)
        rw [hM, mem_biUnion]
        exact ⟨I, mem_powerset.2 hIP, mem_image.2 ⟨p, hpI, rfl⟩⟩
      have h1 : c * δ = ε := by rw [hc]; field_simp
      nlinarith
    · intro hpI'
      have hpI : p ∉ I := fun h => hpI' (hmem.1 h)
      have hnot : p ∉ subgraph (w I) := by
        intro hs
        have : p ∈ (P : Set (α × ℝ)) ∩ subgraph (w I) := ⟨hp, hs⟩
        rw [hwP] at this
        exact hpI this
      have hle : w I p.1 ≤ p.2 := not_lt.1 hnot
      exact mul_le_mul_of_nonneg_left hle hc0.le
  calc (P.card : ℕ∞) = ((P.image e).card : ℕ∞) := by rw [card_image_of_injective _ hinj]
    _ ≤ fatDim F ε := card_le_fatDim key

/-- **Problem 2.6.24** (p. 221). If `F` is closed under multiplication by positive scalars, then
`V(ε, F) = V(F)` for every `ε > 0`. The book assumes closure under all real scalars. -/
theorem fatDim_eq_vcDimSubgraph_of_smul (hF : ∀ c : ℝ, 0 < c → ∀ f ∈ F, c • f ∈ F)
    (hε : 0 < ε) : fatDim F ε = vcDimSubgraph F :=
  le_antisymm (fatDim_le_vcDimSubgraph hε) (vcDimSubgraph_le_fatDim_of_smul hF hε)

/-! ### Classes of bounded variation (Example 2.6.26) -/

/-- At a positive margin, the points of a shattered set have distinct first coordinates. -/
theorem FatShatters.injOn_fst (h : FatShatters F ε P) (hε : 0 < ε) :
    Set.InjOn Prod.fst (P : Set (α × ℝ)) := by
  classical
  intro p hp q hq hpq
  by_contra hne
  obtain ⟨f, -, hf⟩ := h {p} (singleton_subset_iff.2 hp)
  obtain ⟨g, -, hg⟩ := h {q} (singleton_subset_iff.2 hq)
  have h1 := (hf p hp).1 (mem_singleton_self p)
  have h2 := (hf q hq).2 (by rw [mem_singleton]; exact fun h' => hne h'.symm)
  have h3 := (hg q hq).1 (mem_singleton_self q)
  have h4 := (hg p hp).2 (by rw [mem_singleton]; exact hne)
  rw [hpq] at h1 h4
  linarith

/-- The argument of **Example 2.6.26** (pp. 216–217), for a general class: if every member of `F`
has total variation at most `V` on the linearly ordered set `α`, then any `n` points shattered at
margin `ε > 0` satisfy `(n − 1) ε ≤ V`. (For the monotone functions into `[0, 1]`, `V = 1`.) -/
theorem FatShatters.card_sub_one_mul_le [LinearOrder α] {V : ℝ} (hV0 : 0 ≤ V)
    (hV : ∀ f ∈ F, eVariationOn f Set.univ ≤ ENNReal.ofReal V) (h : FatShatters F ε P)
    (hε : 0 < ε) : ((P.card : ℝ) - 1) * ε ≤ V := by
  classical
  set n := P.card with hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]; push_cast; nlinarith
  set s := P.image Prod.fst with hs
  have hcard : s.card = n := card_image_of_injOn (h.injOn_fst hε)
  set e := s.orderEmbOfFin hcard with he
  set idx : α → ℕ := fun x =>
    if hx : x ∈ s then (((s.orderIsoOfFin hcard).symm ⟨x, hx⟩ : Fin n) : ℕ) else 0 with hidx
  have hidx_e : ∀ i : Fin n, idx (e i) = i := by
    intro i
    have hmem : e i ∈ s := s.orderEmbOfFin_mem hcard i
    simp only [hidx, hmem, dite_true]
    have : (⟨e i, hmem⟩ : s) = s.orderIsoOfFin hcard i :=
      Subtype.ext (s.coe_orderIsoOfFin_apply hcard i).symm
    rw [this, OrderIso.symm_apply_apply]
  set Io := P.filter fun p => Even (idx p.1)
  set Ie := P.filter fun p => ¬ Even (idx p.1)
  obtain ⟨fo, hfo, hfoI⟩ := h Io (filter_subset _ _)
  obtain ⟨fe, hfe, hfeI⟩ := h Ie (filter_subset _ _)
  have hpt : ∀ i : Fin n, ∃ p ∈ P, p.1 = e i := by
    intro i
    obtain ⟨p, hp, hpe⟩ := mem_image.1 (s.orderEmbOfFin_mem hcard i)
    exact ⟨p, hp, hpe⟩
  have heven : ∀ i : Fin n, Even (i : ℕ) → ε ≤ fo (e i) - fe (e i) := by
    intro i hi
    obtain ⟨p, hp, hpe⟩ := hpt i
    have hio : p ∈ Io := mem_filter.2 ⟨hp, by rw [hpe, hidx_e]; exact hi⟩
    have hie : p ∉ Ie := fun h' => (mem_filter.1 h').2 (by rw [hpe, hidx_e]; exact hi)
    have h1 := (hfoI p hp).1 hio
    have h2 := (hfeI p hp).2 hie
    rw [hpe] at h1 h2
    linarith
  have hodd : ∀ i : Fin n, ¬ Even (i : ℕ) → fo (e i) - fe (e i) ≤ -ε := by
    intro i hi
    obtain ⟨p, hp, hpe⟩ := hpt i
    have hio : p ∉ Io := fun h' => hi (by have := (mem_filter.1 h').2; rwa [hpe, hidx_e] at this)
    have hie : p ∈ Ie := mem_filter.2 ⟨hp, by rw [hpe, hidx_e]; exact hi⟩
    have h1 := (hfoI p hp).2 hio
    have h2 := (hfeI p hp).1 hie
    rw [hpe] at h1 h2
    linarith
  set u : ℕ → α := fun k => e ⟨min k (n - 1), by omega⟩ with hu
  have hmono : Monotone u := by
    intro a b hab
    exact e.monotone (Fin.mk_le_mk.2 (min_le_min_right _ hab))
  have hstep : ∀ k ∈ range (n - 1), ENNReal.ofReal (2 * ε) ≤
      edist (fo (u (k + 1))) (fo (u k)) + edist (fe (u (k + 1))) (fe (u k)) := by
    intro k hk
    have hk' : k < n - 1 := mem_range.1 hk
    have hu0 : u k = e ⟨k, by omega⟩ := by simp only [hu]; congr; omega
    have hu1 : u (k + 1) = e ⟨k + 1, by omega⟩ := by simp only [hu]; congr; omega
    rw [hu0, hu1, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    set a1 := e ⟨k + 1, by omega⟩
    set a0 := e ⟨k, by omega⟩
    have htri : |(fo a1 - fe a1) - (fo a0 - fe a0)| ≤ |fo a1 - fo a0| + |fe a1 - fe a0| := by
      rw [show (fo a1 - fe a1) - (fo a0 - fe a0) = (fo a1 - fo a0) - (fe a1 - fe a0) by ring]
      exact abs_sub _ _
    refine le_trans ?_ htri
    rcases Nat.even_or_odd k with hke | hko
    · have h1 := heven ⟨k, by omega⟩ hke
      have h2 := hodd ⟨k + 1, by omega⟩ (by simpa [Nat.even_add_one] using hke)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have h1 := hodd ⟨k, by omega⟩ (Nat.not_even_iff_odd.2 hko)
      have h2 := heven ⟨k + 1, by omega⟩ (by simp [Nat.even_add_one, Nat.not_even_iff_odd.2 hko])
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hsum := Finset.sum_le_sum hstep
  rw [sum_const, card_range, Finset.sum_add_distrib] at hsum
  have hvar := hsum.trans (add_le_add (eVariationOn.sum_le (f := fo) (s := Set.univ) hmono
    fun _ => Set.mem_univ _) (eVariationOn.sum_le (f := fe) (s := Set.univ) hmono
    fun _ => Set.mem_univ _))
  have hvar' := hvar.trans (add_le_add (hV fo hfo) (hV fe hfe))
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add hV0 hV0, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hvar'
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hvar'
  linarith

/-- Telescoping bound for the variation sums of a function dominated by a monotone `g`. -/
theorem sum_edist_le_of_monotone_dominated [Preorder α] {f g : α → ℝ} (hg : Monotone g)
    (hfg : ∀ x y, x ≤ y → edist (f y) (f x) ≤ ENNReal.ofReal (g y - g x)) {u : ℕ → α}
    (hu : Monotone u) (m : ℕ) :
    ∑ i ∈ range m, edist (f (u (i + 1))) (f (u i)) ≤ ENNReal.ofReal (g (u m) - g (u 0)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    calc ∑ i ∈ range m, edist (f (u (i + 1))) (f (u i)) + edist (f (u (m + 1))) (f (u m))
        ≤ ENNReal.ofReal (g (u m) - g (u 0)) + ENNReal.ofReal (g (u (m + 1)) - g (u m)) :=
          add_le_add ih (hfg _ _ (hu m.le_succ))
      _ = ENNReal.ofReal (g (u (m + 1)) - g (u 0)) := by
          rw [← ENNReal.ofReal_add (sub_nonneg.2 (hg (hu (Nat.zero_le m))))
            (sub_nonneg.2 (hg (hu m.le_succ)))]
          congr 1
          ring

/-- A monotone (nondecreasing or nonincreasing) function into `[0, 1]` on a linear order has
total variation at most `1`. -/
theorem eVariationOn_le_one_of_monotone_unit [LinearOrder α] {f : α → ℝ}
    (hf : Monotone f ∨ Antitone f) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    eVariationOn f Set.univ ≤ 1 := by
  refine iSup_le fun p => ?_
  obtain ⟨m, u, hu, -⟩ := p
  rcases hf with hf | hf
  · refine (sum_edist_le_of_monotone_dominated hf (fun x y hxy => ?_) hu m).trans ?_
    · rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hf hxy))]
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [(h01 (u m)).2, (h01 (u 0)).1])
  · refine (sum_edist_le_of_monotone_dominated (g := fun x => -f x) hf.neg
      (fun x y hxy => ?_) hu m).trans ?_
    · rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hf hxy))]
      exact le_of_eq (by ring_nf)
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [(h01 (u m)).1, (h01 (u 0)).2])

/-- **Example 2.6.26** (pp. 216–217): for the class of monotone (nondecreasing or nonincreasing)
functions from a linear order into `[0, 1]`, `V(ε, F) ≤ 1 + 1/ε` for every `ε > 0`. -/
theorem fatDim_le_of_monotone_unit [LinearOrder α] (hε : 0 < ε) :
    fatDim {f : α → ℝ | (Monotone f ∨ Antitone f) ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1} ε ≤
      (⌊1 + 1 / ε⌋₊ : ℕ∞) := by
  refine fatDim_le_iff.2 fun P hP => ?_
  have hb := hP.card_sub_one_mul_le zero_le_one
    (fun f hf => by rw [ENNReal.ofReal_one]; exact eVariationOn_le_one_of_monotone_unit hf.1 hf.2)
    hε
  have hle : (P.card : ℝ) ≤ 1 + 1 / ε := by
    have : (P.card : ℝ) - 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; exact hb
    linarith
  exact_mod_cast Nat.le_floor hle

/-- The rank of `x` in the finite set `s`: the number of elements of `s` below `x`. -/
private theorem card_filter_lt_lt [LinearOrder α] {s : Finset α} {x y : α} (hx : x ∈ s)
    (hxy : x < y) : (s.filter (· < x)).card < (s.filter (· < y)).card := by
  refine card_lt_card ((ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, ?_, ?_⟩)
  · exact mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.trans hxy⟩
  · exact mem_filter.2 ⟨hx, hxy⟩
  · simp

/-- **Example 2.6.26** (p. 216): the monotone functions from an infinite linear order into
`[0, 1]` do not form a VC-subgraph class. Points `x₁ < ⋯ < xₙ` with levels
`tᵢ = (2i − 1)/(2n + 2)` are shattered by monotone step functions. -/
theorem vcDimSubgraph_monotone_unit_eq_top [LinearOrder α] [Infinite α] :
    vcDimSubgraph {f : α → ℝ | Monotone f ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1} = ⊤ := by
  classical
  refine eq_top_iff.2 (ENat.forall_natCast_le_iff_le.1 fun n _ => ?_)
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α n
  set rk : α → ℕ := fun x => (s.filter (· < x)).card with hrk
  have hrk_lt : ∀ x ∈ s, rk x < n := by
    intro x hx
    rw [← hs]
    refine card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).2 ⟨x, hx, ?_⟩)
    simp
  set N : ℝ := 2 * n + 2 with hN
  have hN0 : 0 < N := by positivity
  set e : α → α × ℝ := fun x => (x, (2 * rk x + 1 : ℝ) / N) with he
  have hinj : Function.Injective e := fun x y hxy => (Prod.mk.injEq _ _ _ _ ▸ hxy).1
  have hsh : Shatters (subgraph '' {f : α → ℝ | Monotone f ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1})
      (s.image e) := by
    refine shatters_image_of_forall fun I hI => ?_
    set w : α → ℕ := fun x => 2 * rk x + if x ∈ I then 2 else 0 with hw
    set f : α → ℝ := fun y => (((s.filter (· ≤ y)).sup w : ℕ) : ℝ) / N with hf
    have hsup : ∀ x ∈ s, (s.filter (· ≤ x)).sup w = w x := by
      intro x hx
      refine le_antisymm (Finset.sup_le fun x' hx' => ?_)
        (Finset.le_sup (f := w) (mem_filter.2 ⟨hx, le_rfl⟩))
      obtain ⟨hx's, hx'x⟩ := mem_filter.1 hx'
      rcases hx'x.eq_or_lt with h | h
      · rw [h]
      · have := card_filter_lt_lt hx's h
        simp only [hw]
        split_ifs <;> simp only [hrk] at this ⊢ <;> omega
    refine ⟨subgraph f, ⟨f, ⟨fun y y' hyy' => ?_, fun y => ⟨by positivity, ?_⟩⟩, rfl⟩, ?_⟩
    · refine div_le_div_of_nonneg_right ?_ hN0.le
      have hsub : s.filter (· ≤ y) ⊆ s.filter (· ≤ y') := fun z hz =>
        mem_filter.2 ⟨(mem_filter.1 hz).1, le_trans (mem_filter.1 hz).2 hyy'⟩
      exact_mod_cast Finset.sup_mono (f := w) hsub
    · rw [hf, div_le_one hN0]
      have : (s.filter (· ≤ y)).sup w ≤ 2 * n := by
        refine Finset.sup_le fun x hx => ?_
        have := hrk_lt x (mem_filter.1 hx).1
        simp only [hw]
        split_ifs <;> omega
      have : (((s.filter (· ≤ y)).sup w : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast this
      linarith
    · intro x hx
      simp only [mem_subgraph, he, hf, hsup x hx]
      rw [div_lt_div_iff_of_pos_right hN0]
      simp only [hw]
      split_ifs with hxI
      · simp only [hxI, iff_true]; push_cast; linarith
      · simp only [hxI, iff_false, not_lt]; push_cast; linarith
  calc (n : ℕ∞) = ((s.image e).card : ℕ∞) := by rw [card_image_of_injective _ hinj, hs]
    _ ≤ _ := card_le_vcDim hsh

/-- **Example 2.6.26** on `ℝ`: the library's `monotoneUnitClass` (nondecreasing or nonincreasing
functions `ℝ → [0, 1]`) has `V(ε, F) ≤ 1 + 1/ε` for every `ε > 0`. -/
theorem fatDim_monotoneUnitClass_le (hε : 0 < ε) :
    fatDim monotoneUnitClass ε ≤ (⌊1 + 1 / ε⌋₊ : ℕ∞) :=
  fatDim_le_of_monotone_unit hε

/-- **Example 2.6.26** on `ℝ`: `monotoneUnitClass` is not VC-subgraph (its subgraphs shatter
arbitrarily large sets), although its fat-shattering dimension is finite at every margin. -/
theorem vcDimSubgraph_monotoneUnitClass_eq_top : vcDimSubgraph monotoneUnitClass = ⊤ :=
  eq_top_iff.2 (vcDimSubgraph_monotone_unit_eq_top (α := ℝ) ▸
    vcDim_mono (Set.image_mono fun _ hf => ⟨Or.inl hf.1, hf.2⟩))

theorem not_isVCSubgraph_monotoneUnitClass : ¬ IsVCSubgraph monotoneUnitClass := by
  rw [isVCSubgraph_iff_vcDimSubgraph_lt_top, vcDimSubgraph_monotoneUnitClass_eq_top]
  exact lt_irrefl _

end EmpiricalProcess
