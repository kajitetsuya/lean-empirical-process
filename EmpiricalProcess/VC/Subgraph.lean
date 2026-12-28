/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.Permanence
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# VC-subgraph classes of functions

van der Vaart and Wellner (2023), §2.6.2 (p. 206) and §2.6.5–2.6.6.

The subgraph of `f : α → ℝ` is `{(x, t) : t < f x}` (p. 206), and a class of functions is
*VC-subgraph* if its subgraphs form a VC-class of sets in `α × ℝ`.

## Main declarations

* `subgraph`, `closedSubgraph`, `IsVCSubgraph`, `vcDimSubgraph`.
* `vcDim_closedSubgraph`: open and closed subgraphs have the same VC-dimension (Problem 2.6.10,
  p. 219, used in the proof of Lemma 2.6.20 (iv)). The closed convention `t ≤ f x` is that of
  van de Geer (2000, 2006).
* `vcDim_subgraph_le_finrank`: **Lemma 2.6.16**, a finite-dimensional vector space of functions
  is VC-subgraph of dimension at most `dim + 1`.
* `vcDim_subgraph_monotone_translates_le_one`, `vcDimSubgraph_monotone_translates_eq_one`:
  **Lemma 2.6.17**, corrected to dimension at most one, with equality for nonconstant functions.
* The book takes the functions of a VC-subgraph class (and of the vector space in Lemma 2.6.16) to
  be measurable; the notions here are purely combinatorial, which is more general.
* Lemma 2.6.20: (i) `IsVCSubgraph.inf`, (ii) `IsVCSubgraph.sup`, (iii) `IsVCSubgraph.pos`,
  (iv) `IsVCSubgraph.neg`, (v) `IsVCSubgraph.add_fun`, (vii) `IsVCSubgraph.comp`. Parts (vi)
  (products with a fixed function, `IsVCSubgraph.mul_fun`) and (viii) (monotone
  transformations, `IsVCSubgraph.comp_monotone_or_antitone`) are in `VC/PermanenceClosure.lean`.
-/

namespace EmpiricalProcess

open Finset

variable {α β : Type*}

/-! ### Definitions -/

/-- The subgraph `{(x, t) : t < f x}` of `f` (van der Vaart and Wellner 2023, p. 206). -/
def subgraph (f : α → ℝ) : Set (α × ℝ) := {p | p.2 < f p.1}

/-- The closed subgraph `{(x, t) : t ≤ f x}`. -/
def closedSubgraph (f : α → ℝ) : Set (α × ℝ) := {p | p.2 ≤ f p.1}

@[simp] theorem mem_subgraph {f : α → ℝ} {p : α × ℝ} : p ∈ subgraph f ↔ p.2 < f p.1 := Iff.rfl

@[simp] theorem mem_closedSubgraph {f : α → ℝ} {p : α × ℝ} :
    p ∈ closedSubgraph f ↔ p.2 ≤ f p.1 := Iff.rfl

/-- A class of functions is VC-subgraph if its subgraphs form a VC-class (p. 206). Unlike the
book, the functions need not be measurable. -/
def IsVCSubgraph (F : Set (α → ℝ)) : Prop := IsVCClass (subgraph '' F)

/-- The VC-dimension `V(F)` of a class of functions: that of its subgraphs (p. 206). -/
noncomputable def vcDimSubgraph (F : Set (α → ℝ)) : ℕ∞ := vcDim (subgraph '' F)

variable {F G : Set (α → ℝ)}

theorem IsVCSubgraph.mono (h : IsVCSubgraph G) (hFG : F ⊆ G) : IsVCSubgraph F :=
  IsVCClass.mono h (Set.image_mono hFG)

theorem isVCSubgraph_iff_vcDimSubgraph_lt_top : IsVCSubgraph F ↔ vcDimSubgraph F < ⊤ :=
  isVCClass_iff_vcDim_lt_top

/-! ### Transfer of shattered sets -/

/-- If for every `t ⊆ s` some `c ∈ C` contains `e p`, for `p ∈ s`, exactly when `p ∈ t`, then `C`
shatters the image of `s` under `e`. -/
theorem shatters_image_of_forall [DecidableEq β] {C : Set (Set β)} {s : Finset α} {e : α → β}
    (h : ∀ t ⊆ s, ∃ c ∈ C, ∀ p ∈ s, e p ∈ c ↔ p ∈ t) :
    Shatters C (s.image e) := by
  classical
  intro t' ht'
  obtain ⟨c, hc, hpc⟩ := h (s.filter fun p => e p ∈ t') (filter_subset _ _)
  refine ⟨c, hc, ?_⟩
  ext q
  simp only [Set.mem_inter_iff, mem_coe, coe_image, Set.mem_image]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hq⟩
    exact (mem_filter.1 ((hpc p hp).1 hq)).2
  · intro hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (ht' hq)
    exact ⟨⟨p, hp, rfl⟩, (hpc p hp).2 (mem_filter.2 ⟨hp, hq⟩)⟩

/-- A positive lower bound for the positive elements of a finite set of reals. -/
theorem exists_pos_lt_of_finset (S : Finset ℝ) : ∃ ε > 0, ∀ r ∈ S, 0 < r → ε < r := by
  classical
  by_cases hS : (S.filter (0 < ·)).Nonempty
  · have hmin := mem_filter.1 ((S.filter (0 < ·)).min'_mem hS)
    refine ⟨(S.filter (0 < ·)).min' hS / 2, by linarith [hmin.2], fun r hr hpos => ?_⟩
    have := (S.filter (0 < ·)).min'_le r (mem_filter.2 ⟨hr, hpos⟩)
    linarith [hmin.2]
  · exact ⟨1, one_pos, fun r hr hpos => absurd ⟨r, mem_filter.2 ⟨hr, hpos⟩⟩ hS⟩

/-- Witnesses for a shattered set, chosen once for all subsets. -/
theorem Shatters.exists_witness {F : Set (α → ℝ)} {S : (α → ℝ) → Set (α × ℝ)}
    {s : Finset (α × ℝ)} (h : Shatters (S '' F) s) :
    ∃ w : Finset (α × ℝ) → α → ℝ, ∀ t ⊆ s, w t ∈ F ∧ (s : Set (α × ℝ)) ∩ S (w t) = t := by
  classical
  have hw : ∀ t : Finset (α × ℝ), ∃ f : α → ℝ,
      t ⊆ s → f ∈ F ∧ (s : Set (α × ℝ)) ∩ S f = t := by
    intro t
    by_cases ht : t ⊆ s
    · obtain ⟨_, ⟨f, hf, rfl⟩, hft⟩ := h t ht
      exact ⟨f, fun _ => ⟨hf, hft⟩⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose w hw using hw
  exact ⟨w, hw⟩

/-- A set shattered by closed subgraphs, moved down by a small `ε`, is shattered by open
subgraphs. -/
theorem Shatters.subgraph_of_closedSubgraph {s : Finset (α × ℝ)}
    (h : Shatters (closedSubgraph '' F) s) :
    ∃ s' : Finset (α × ℝ), s'.card = s.card ∧ Shatters (subgraph '' F) s' := by
  classical
  obtain ⟨w, hw⟩ := h.exists_witness
  obtain ⟨ε, hε, hεlt⟩ :=
    exists_pos_lt_of_finset ((s.powerset ×ˢ s).image fun q => q.2.2 - w q.1 q.2.1)
  let e : α × ℝ → α × ℝ := fun p => (p.1, p.2 - ε)
  have he : Function.Injective e := by
    intro p q hpq
    simp only [e, Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 (by linarith [hpq.2])
  refine ⟨s.image e, card_image_of_injective _ he, shatters_image_of_forall fun t ht => ?_⟩
  obtain ⟨hwF, hwt⟩ := hw t ht
  refine ⟨subgraph (w t), ⟨w t, hwF, rfl⟩, fun p hp => ?_⟩
  have hpt : p ∈ t ↔ p.2 ≤ w t p.1 := by
    have := Set.ext_iff.1 hwt p
    simp only [Set.mem_inter_iff, mem_coe, mem_closedSubgraph] at this
    exact ⟨fun h => (this.2 h).2, fun h => this.1 ⟨hp, h⟩⟩
  rw [hpt, mem_subgraph]
  constructor
  · intro h'
    by_contra hle
    push Not at hle
    have := hεlt (p.2 - w t p.1)
      (mem_image.2 ⟨(t, p), mem_product.2 ⟨mem_powerset.2 ht, hp⟩, rfl⟩) (by linarith)
    simp only [e] at h'
    linarith
  · intro h'
    simp only [e]
    linarith

/-- A set shattered by open subgraphs, moved up by a small `ε`, is shattered by closed
subgraphs. -/
theorem Shatters.closedSubgraph_of_subgraph {s : Finset (α × ℝ)}
    (h : Shatters (subgraph '' F) s) :
    ∃ s' : Finset (α × ℝ), s'.card = s.card ∧ Shatters (closedSubgraph '' F) s' := by
  classical
  obtain ⟨w, hw⟩ := h.exists_witness
  obtain ⟨ε, hε, hεlt⟩ :=
    exists_pos_lt_of_finset ((s.powerset ×ˢ s).image fun q => w q.1 q.2.1 - q.2.2)
  let e : α × ℝ → α × ℝ := fun p => (p.1, p.2 + ε)
  have he : Function.Injective e := by
    intro p q hpq
    simp only [e, Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 (by linarith [hpq.2])
  refine ⟨s.image e, card_image_of_injective _ he, shatters_image_of_forall fun t ht => ?_⟩
  obtain ⟨hwF, hwt⟩ := hw t ht
  refine ⟨closedSubgraph (w t), ⟨w t, hwF, rfl⟩, fun p hp => ?_⟩
  have hpt : p ∈ t ↔ p.2 < w t p.1 := by
    have := Set.ext_iff.1 hwt p
    simp only [Set.mem_inter_iff, mem_coe, mem_subgraph] at this
    exact ⟨fun h => (this.2 h).2, fun h => this.1 ⟨hp, h⟩⟩
  rw [hpt, mem_closedSubgraph]
  simp only [e]
  constructor
  · intro h'
    linarith
  · intro h'
    have := hεlt (w t p.1 - p.2)
      (mem_image.2 ⟨(t, p), mem_product.2 ⟨mem_powerset.2 ht, hp⟩, rfl⟩) (by linarith)
    linarith

/-- Open and closed subgraphs have the same VC-dimension (Problem 2.6.10, p. 219). -/
theorem vcDim_closedSubgraph (F : Set (α → ℝ)) :
    vcDim (closedSubgraph '' F) = vcDim (subgraph '' F) := by
  apply le_antisymm
  · refine vcDim_le_iff.2 fun s hs => ?_
    obtain ⟨s', hs', hsh⟩ := hs.subgraph_of_closedSubgraph
    rw [← hs']
    exact card_le_vcDim hsh
  · refine vcDim_le_iff.2 fun s hs => ?_
    obtain ⟨s', hs', hsh⟩ := hs.closedSubgraph_of_subgraph
    rw [← hs']
    exact card_le_vcDim hsh

theorem isVCSubgraph_iff_closedSubgraph : IsVCSubgraph F ↔ IsVCClass (closedSubgraph '' F) := by
  rw [IsVCSubgraph, isVCClass_iff_vcDim_lt_top, isVCClass_iff_vcDim_lt_top,
    vcDim_closedSubgraph]

/-! ### Lemma 2.6.16: finite-dimensional vector spaces -/

/-- The subgraphs of a finite-dimensional vector space `V` of functions shatter no set of
`dim V + 2` points (proof of Lemma 2.6.16). -/
theorem not_shatters_subgraph_of_finrank_add_two_le (V : Submodule ℝ (α → ℝ))
    [FiniteDimensional ℝ V] {s : Finset (α × ℝ)} (hs : Module.finrank ℝ V + 2 ≤ s.card) :
    ¬ Shatters (subgraph '' (V : Set (α → ℝ))) s := by
  classical
  intro hsh
  -- the linear map `(f, c) ↦ (f(xᵢ) - c tᵢ)ᵢ` has range of dimension at most `dim V + 1`
  let L : (V × ℝ) →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun p : s =>
    (LinearMap.proj p.1.1 ∘ₗ V.subtype ∘ₗ LinearMap.fst ℝ V ℝ) - p.1.2 • LinearMap.snd ℝ V ℝ
  have hL : ∀ (f : V) (p : s), L (f, 1) p = (f : α → ℝ) p.1.1 - p.1.2 := by
    intro f p
    simp [L]
  have hlt : LinearMap.range L < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have h1 := LinearMap.finrank_range_le L
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Module.finrank_prod, Module.finrank_self] at h1
    omega
  -- a nonzero vector `a` orthogonal to that range
  obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  set a : s → ℝ := fun p => φ fun j => if p = j then 1 else 0 with ha
  have hφsum : ∀ v, φ v = ∑ p, v p * a p := by
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ φ v]
    simp [ha, smul_eq_mul]
  have hzero : ∀ f : V, ∑ p, ((f : α → ℝ) p.1.1 - p.1.2) * a p = 0 := by
    intro f
    have hmem : φ (L (f, 1)) ∈ (LinearMap.range L).map φ :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self L _)
    rw [hmap, Submodule.mem_bot, hφsum] at hmem
    simpa [hL] using hmem
  have hane : ∃ p, a p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hφ (LinearMap.ext fun v => by rw [hφsum]; simp [hall])
  -- a sign choice with a strictly positive coordinate
  obtain ⟨b, ⟨p₀, hp₀⟩, hb⟩ : ∃ b : s → ℝ, (∃ p, 0 < b p) ∧
      ∀ f : V, ∑ p, ((f : α → ℝ) p.1.1 - p.1.2) * b p = 0 := by
    by_cases hpos : ∃ p, 0 < a p
    · exact ⟨a, hpos, hzero⟩
    · push Not at hpos
      obtain ⟨p, hp⟩ := hane
      refine ⟨-a, ⟨p, ?_⟩, fun f => ?_⟩
      · have := lt_of_le_of_ne (hpos p) hp
        simp only [Pi.neg_apply]
        linarith
      · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hzero f, neg_zero]
  -- the subgraphs cannot pick out the points with positive coefficient
  obtain ⟨_, ⟨g, hg, rfl⟩, hgt⟩ :=
    hsh (s.filter fun x => ∃ h : x ∈ s, 0 < b ⟨x, h⟩) (filter_subset _ _)
  have hiff : ∀ p : s, p.1.2 < g p.1.1 ↔ 0 < b p := by
    intro p
    have := Set.ext_iff.1 hgt p.1
    simp only [Set.mem_inter_iff, mem_coe, mem_subgraph, mem_filter] at this
    simpa [p.2] using this
  have hpos : 0 < ∑ p, (g p.1.1 - p.1.2) * b p := by
    refine Finset.sum_pos' (fun p _ => ?_) ⟨p₀, mem_univ _, ?_⟩
    · by_cases hbp : 0 < b p
      · exact (mul_pos (by linarith [(hiff p).2 hbp]) hbp).le
      · push Not at hbp
        have : ¬ p.1.2 < g p.1.1 := fun h => by linarith [(hiff p).1 h]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hbp
    · exact mul_pos (by linarith [(hiff p₀).2 hp₀]) hp₀
  have := hb ⟨g, hg⟩
  simp only at this
  linarith

/-- **Lemma 2.6.16.** A finite-dimensional vector space of functions is VC-subgraph of dimension
at most `dim + 1`. The book's measurability of the functions is not needed. -/
theorem vcDim_subgraph_le_finrank (V : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ V] :
    vcDimSubgraph (V : Set (α → ℝ)) ≤ (Module.finrank ℝ V + 1 : ℕ) :=
  vcDim_le_of_not_shatters fun _ hs =>
    not_shatters_subgraph_of_finrank_add_two_le V (by omega)

theorem isVCSubgraph_of_subset_finiteDimensional (V : Submodule ℝ (α → ℝ))
    [FiniteDimensional ℝ V] (hF : F ⊆ V) : IsVCSubgraph F :=
  (IsVCClass.of_vcDim_le (vcDim_subgraph_le_finrank V)).mono (Set.image_mono hF)

/-! ### Lemma 2.6.17: monotone translates -/

/-- **Lemma 2.6.17.** The translates `x ↦ φ (x - h)` of a fixed monotone (nondecreasing or
nonincreasing) function have subgraphs linearly ordered by inclusion, hence VC-dimension at most
one. The book says "of dimension 1"; for a constant function all translates coincide and the
dimension is `0`. Equality for nonconstant functions is
`vcDimSubgraph_monotone_translates_eq_one`. -/
theorem vcDim_subgraph_monotone_translates_le_one {φ : ℝ → ℝ} (hφ : Monotone φ ∨ Antitone φ) :
    vcDimSubgraph (Set.range fun h : ℝ => fun x => φ (x - h)) ≤ 1 := by
  refine vcDim_le_one_of_isChain ?_
  rintro _ ⟨_, ⟨h₁, rfl⟩, rfl⟩ _ ⟨_, ⟨h₂, rfl⟩, rfl⟩ -
  rcases le_total h₁ h₂ with h | h <;> rcases hφ with hφ | hφ
  · exact Or.inr fun p hp => lt_of_lt_of_le hp (hφ (by linarith))
  · exact Or.inl fun p hp => lt_of_lt_of_le hp (hφ (by linarith))
  · exact Or.inl fun p hp => lt_of_lt_of_le hp (hφ (by linarith))
  · exact Or.inr fun p hp => lt_of_lt_of_le hp (hφ (by linarith))

/-- **Lemma 2.6.17**, equality: for a nonconstant function (`φ a < φ b`) the translates shatter
the one-point set `{(0, φ a)}`, so with monotonicity the dimension is exactly one. -/
theorem vcDimSubgraph_monotone_translates_eq_one {φ : ℝ → ℝ} (hφ : Monotone φ ∨ Antitone φ)
    {a b : ℝ} (hab : φ a < φ b) :
    vcDimSubgraph (Set.range fun h : ℝ => fun x => φ (x - h)) = 1 := by
  refine le_antisymm (vcDim_subgraph_monotone_translates_le_one hφ) ?_
  have hsh : Shatters (subgraph '' Set.range fun h : ℝ => fun x => φ (x - h))
      {((0 : ℝ), φ a)} := by
    intro t ht
    rcases Finset.subset_singleton_iff.1 ht with rfl | rfl
    · refine ⟨subgraph fun x => φ (x - -a), ⟨_, ⟨-a, rfl⟩, rfl⟩, ?_⟩
      ext p
      simp only [Finset.coe_singleton, Finset.coe_empty, Set.mem_inter_iff,
        Set.mem_singleton_iff, mem_subgraph, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      simp
    · refine ⟨subgraph fun x => φ (x - -b), ⟨_, ⟨-b, rfl⟩, rfl⟩, ?_⟩
      ext p
      simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_singleton_iff, mem_subgraph]
      constructor
      · exact And.left
      · rintro rfl
        exact ⟨rfl, by simpa using hab⟩
  have h1 := card_le_vcDim hsh
  rw [Finset.card_singleton, Nat.cast_one] at h1
  exact h1

/-! ### Lemma 2.6.20: permanence for VC-subgraph classes -/

theorem subgraph_sup (f g : α → ℝ) : subgraph (f ⊔ g) = subgraph f ∪ subgraph g := by
  ext p
  simp

theorem subgraph_inf (f g : α → ℝ) : subgraph (f ⊓ g) = subgraph f ∩ subgraph g := by
  ext p
  simp

/-- **Lemma 2.6.20 (ii).** Pointwise maxima `f ∨ g`. -/
theorem IsVCSubgraph.sup (hF : IsVCSubgraph F) (hG : IsVCSubgraph G) :
    IsVCSubgraph (Set.image2 (· ⊔ ·) F G) := by
  refine (IsVCClass.union hF hG).mono ?_
  rintro _ ⟨_, ⟨f, hf, g, hg, rfl⟩, rfl⟩
  exact ⟨subgraph f, ⟨f, hf, rfl⟩, subgraph g, ⟨g, hg, rfl⟩, (subgraph_sup f g).symm⟩

/-- **Lemma 2.6.20 (i).** Pointwise minima `f ∧ g`. -/
theorem IsVCSubgraph.inf (hF : IsVCSubgraph F) (hG : IsVCSubgraph G) :
    IsVCSubgraph (Set.image2 (· ⊓ ·) F G) := by
  refine (IsVCClass.inter hF hG).mono ?_
  rintro _ ⟨_, ⟨f, hf, g, hg, rfl⟩, rfl⟩
  exact ⟨subgraph f, ⟨f, hf, rfl⟩, subgraph g, ⟨g, hg, rfl⟩, (subgraph_inf f g).symm⟩

/-- **Lemma 2.6.20 (iii).** The sets `{f > 0}`, `f ∈ F`, form a VC-class. -/
theorem IsVCSubgraph.pos (hF : IsVCSubgraph F) :
    IsVCClass ((fun f : α → ℝ => {x | 0 < f x}) '' F) := by
  refine (hF.preimage fun x => (x, (0 : ℝ))).mono ?_
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨subgraph f, ⟨f, hf, rfl⟩, rfl⟩

/-- **Lemma 2.6.20 (iv).** The class `-F`. Its subgraphs are preimages under `(x, t) ↦ (x, -t)` of
the complements of the closed subgraphs of `F`. -/
theorem IsVCSubgraph.neg (hF : IsVCSubgraph F) : IsVCSubgraph ((fun f => -f) '' F) := by
  have hc : IsVCClass (closedSubgraph '' F) := isVCSubgraph_iff_closedSubgraph.1 hF
  refine (hc.compl.preimage fun p : α × ℝ => (p.1, -p.2)).mono ?_
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  refine ⟨(closedSubgraph f)ᶜ, ⟨closedSubgraph f, ⟨f, hf, rfl⟩, rfl⟩, ?_⟩
  ext p
  simp only [Set.mem_preimage, Set.mem_compl_iff, mem_closedSubgraph, mem_subgraph, Pi.neg_apply,
    not_le]
  constructor <;> intro h <;> linarith

/-- **Lemma 2.6.20 (v).** Adding a fixed function `g`. -/
theorem IsVCSubgraph.add_fun (hF : IsVCSubgraph F) (g : α → ℝ) :
    IsVCSubgraph ((fun f => f + g) '' F) := by
  refine (hF.preimage fun p : α × ℝ => (p.1, p.2 - g p.1)).mono ?_
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  refine ⟨subgraph f, ⟨f, hf, rfl⟩, ?_⟩
  ext p
  simp only [Set.mem_preimage, mem_subgraph, Pi.add_apply]
  constructor <;> intro h <;> linarith

/-- **Lemma 2.6.20 (vii).** Composition with a fixed map `ψ`. -/
theorem IsVCSubgraph.comp (hF : IsVCSubgraph F) (ψ : β → α) :
    IsVCSubgraph ((fun f => f ∘ ψ) '' F) := by
  refine (hF.preimage (Prod.map ψ id)).mono ?_
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  exact ⟨subgraph f, ⟨f, hf, rfl⟩, rfl⟩

end EmpiricalProcess
