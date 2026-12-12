/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.Subgraph
import Mathlib.Topology.Sequences

/-!
# Further permanence properties of VC-classes

van der Vaart and Wellner (2023), §2.6.6: the parts of Lemma 2.6.19 (pp. 213–214) and Lemma 2.6.20
(pp. 214–215) not covered by `EmpiricalProcess.VC.Permanence` and `EmpiricalProcess.VC.Subgraph`.

* **Lemma 2.6.19 (vi)**: `vcDim_seqClosure_indicator`, `IsVCClass.seqClosure_indicator`. The
  book's "sequential closure of `C` for pointwise convergence of indicator functions" is read
  here as follows (the encoding is the library's): a set `c` is identified with its indicator
  `c.indicator 1 : α → ℝ`, the space `α → ℝ` carries the product topology (pointwise
  convergence), and the class is `{c | c.indicator 1 ∈ seqClosure (indicators of C)}`, i.e. the
  sets whose indicators are pointwise limits of sequences of indicators of sets of `C`. The book's
  argument is phrased for nets, so it applies verbatim to the full pointwise closure; this
  stronger form is `vcDim_closure_indicator`. The iterated sequential closure (the smallest
  sequentially closed class containing `C`), which the phrase might also mean, lies in the
  closure; it is not stated as a separate theorem, but follows from `vcDim_closure_indicator` by
  monotonicity. In both cases the dimension is unchanged (in the library's `vcDim`; the book
  states only "is VC").
* **Lemma 2.6.20 (vi)**: `IsVCSubgraph.mul_fun`, products `f * g` with a fixed `g : α → ℝ`. As in
  the book, the subgraph of `f g` is split into the three pieces over `{g > 0}`, `{g < 0}` and
  `{g = 0}`. The book appeals to Problem 2.6.12 for combining the pieces; here each piece is
  intersected with the fixed region (a one-set class, which is VC) and the pieces are joined by
  Lemma 2.6.19 (ii)–(iii).
* **Lemma 2.6.20 (viii)**: `vcDimSubgraph_comp_monotone_le` (with the dimension bound, which the
  book's proof gives but does not state) and `IsVCSubgraph.comp_monotone` for nondecreasing `φ`,
  following the book's proof; `IsVCSubgraph.comp_antitone` for nonincreasing `φ`, which the
  book's "monotone" includes but its proof does not treat, via Lemma 2.6.20 (iv). The maximum
  `sᵢ = max {fⱼ(xᵢ) : φ(fⱼ(xᵢ)) ≤ tᵢ}` in the book's proof is over a nonempty set because the
  empty subset is picked out; the book leaves this implicit.

The general lemmas `card_le_vcDim_of_forall` (a set mapped into one that a class picks out in the
same pattern counts towards the dimension) and `vcDim_le_of_forall_finset` (a class that agrees
with `C` on every finite set has no larger dimension) are the library's.
-/

namespace EmpiricalProcess

open Finset Filter Topology

variable {α : Type*}

/-! ### General tools -/

/-- If for every `t ⊆ s` some `c ∈ C` contains `e p`, for `p ∈ s`, exactly when `p ∈ t`, then `e`
is injective on `s` and `C` shatters `e '' s`, so `#s ≤ vcDim C`. -/
theorem card_le_vcDim_of_forall {β : Type*} {C : Set (Set β)} {s : Finset α} {e : α → β}
    (h : ∀ t ⊆ s, ∃ c ∈ C, ∀ p ∈ s, e p ∈ c ↔ p ∈ t) : (s.card : ℕ∞) ≤ vcDim C := by
  classical
  have hinj : Set.InjOn e s := by
    intro p hp q hq hpq
    obtain ⟨c, -, hc⟩ := h {p} (singleton_subset_iff.2 hp)
    have hpc : e p ∈ c := (hc p hp).2 (mem_singleton_self p)
    rw [hpq] at hpc
    exact (mem_singleton.1 ((hc q hq).1 hpc)).symm
  rw [← card_image_of_injOn hinj]
  exact card_le_vcDim (shatters_image_of_forall h)

/-- A class `D` each of whose members agrees on every finite set with some member of `C` shatters
only sets that `C` shatters, so `vcDim D ≤ vcDim C` (the argument of the proof of Lemma 2.6.19
(vi)). -/
theorem vcDim_le_of_forall_finset {C D : Set (Set α)}
    (h : ∀ d ∈ D, ∀ s : Finset α, ∃ c ∈ C, (s : Set α) ∩ c = (s : Set α) ∩ d) :
    vcDim D ≤ vcDim C := by
  refine vcDim_le_iff.2 fun s hs => card_le_vcDim fun t ht => ?_
  obtain ⟨d, hd, hsd⟩ := hs t ht
  obtain ⟨c, hc, hsc⟩ := h d hd s
  exact ⟨c, hc, hsc.trans hsd⟩

/-! ### Lemma 2.6.19 (vi): the pointwise (sequential) closure -/

/-- The indicator function `1_c : α → ℝ` of a set; the encoding of sets used for pointwise
convergence. -/
noncomputable abbrev indicatorFun (c : Set α) : α → ℝ := c.indicator 1

/-- If `1_c` lies in the closure of the indicators of `C` for the topology of pointwise
convergence, then on every finite set `c` agrees with some member of `C` (proof of Lemma 2.6.19
(vi), p. 214). -/
theorem exists_inter_eq_of_mem_closure {C : Set (Set α)} {c : Set α}
    (h : indicatorFun c ∈ closure (indicatorFun '' C)) (s : Finset α) :
    ∃ c' ∈ C, (s : Set α) ∩ c' = (s : Set α) ∩ c := by
  rw [mem_closure_iff] at h
  let U : Set (α → ℝ) := Set.pi (s : Set α) fun x => Metric.ball (indicatorFun c x) (1 / 2)
  have hU : IsOpen U := isOpen_set_pi s.finite_toSet fun _ _ => Metric.isOpen_ball
  have hcU : indicatorFun c ∈ U := fun x _ => Metric.mem_ball_self (by norm_num)
  obtain ⟨_, hgU, c', hc', rfl⟩ := h U hU hcU
  refine ⟨c', hc', Set.ext fun x => and_congr_right fun hx => ?_⟩
  have hd := hgU x hx
  simp only [Metric.mem_ball, Real.dist_eq, indicatorFun] at hd
  by_cases h1 : x ∈ c' <;> by_cases h2 : x ∈ c
  · exact iff_of_true h1 h2
  · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2] at hd
    norm_num at hd
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2] at hd
    norm_num at hd
  · exact iff_of_false h1 h2

/-- **Lemma 2.6.19 (vi)**, in the stronger form the book's proof gives: the sets whose indicators
lie in the closure of the indicators of `C` for pointwise convergence (limits of nets) form a
class of the same VC-dimension as `C`. -/
theorem vcDim_closure_indicator (C : Set (Set α)) :
    vcDim {c : Set α | indicatorFun c ∈ closure (indicatorFun '' C)} = vcDim C := by
  refine le_antisymm (vcDim_le_of_forall_finset fun d hd s => ?_) (vcDim_mono ?_)
  · exact exists_inter_eq_of_mem_closure hd s
  · exact fun c hc => subset_closure (Set.mem_image_of_mem _ hc)

/-- **Lemma 2.6.19 (vi).** The sets whose indicators are pointwise limits of sequences of
indicators of sets of `C` form a class of the same VC-dimension as `C`. -/
theorem vcDim_seqClosure_indicator (C : Set (Set α)) :
    vcDim {c : Set α | indicatorFun c ∈ seqClosure (indicatorFun '' C)} = vcDim C := by
  refine le_antisymm ?_ (vcDim_mono fun c hc => subset_seqClosure (Set.mem_image_of_mem _ hc))
  rw [← vcDim_closure_indicator C]
  exact vcDim_mono fun c hc => seqClosure_subset_closure hc

/-- **Lemma 2.6.19 (vi).** The sequential closure of a VC-class for pointwise convergence of
indicator functions is a VC-class. -/
theorem IsVCClass.seqClosure_indicator {C : Set (Set α)} (h : IsVCClass C) :
    IsVCClass {c : Set α | indicatorFun c ∈ seqClosure (indicatorFun '' C)} := by
  rwa [isVCClass_iff_vcDim_lt_top, vcDim_seqClosure_indicator, ← isVCClass_iff_vcDim_lt_top]

/-- The pointwise closure (limits of nets of indicators) of a VC-class is a VC-class. -/
theorem IsVCClass.closure_indicator {C : Set (Set α)} (h : IsVCClass C) :
    IsVCClass {c : Set α | indicatorFun c ∈ closure (indicatorFun '' C)} := by
  rwa [isVCClass_iff_vcDim_lt_top, vcDim_closure_indicator, ← isVCClass_iff_vcDim_lt_top]

/-! ### Lemma 2.6.20 (vi): products with a fixed function -/

/-- A class consisting of one set is a VC-class. -/
theorem isVCClass_singleton (c : Set α) : IsVCClass {c} :=
  isVCClass_of_isChain Set.subsingleton_singleton.isChain

/-- **Lemma 2.6.20 (vi).** The products `f g`, `f ∈ F`, with a fixed `g : α → ℝ`. With
`Φ (x, t) = (x, t / g x)`, the subgraph of `f g` is the union of `{g > 0} ∩ Φ⁻¹(subgraph f)`,
`{g < 0} ∩ Φ⁻¹((closed subgraph f)ᶜ)` and the fixed set `{g = 0, t < 0}` (pp. 214–215). Lean's
`t / 0 = 0` is irrelevant, since `Φ` is used only on `{g ≠ 0}`. The book cites Problem 2.6.12
to combine the pieces and Problem 2.6.10 for closed subgraphs; here the pieces are joined by
Lemma 2.6.19 (ii)–(iii), and closed subgraphs use the library's
`isVCSubgraph_iff_closedSubgraph`. -/
theorem IsVCSubgraph.mul_fun {F : Set (α → ℝ)} (hF : IsVCSubgraph F) (g : α → ℝ) :
    IsVCSubgraph ((fun f => f * g) '' F) := by
  let Φ : α × ℝ → α × ℝ := fun p => (p.1, p.2 / g p.1)
  let P : Set (α × ℝ) := {p | 0 < g p.1}
  let N : Set (α × ℝ) := {p | g p.1 < 0}
  let Z : Set (α × ℝ) := {p | g p.1 = 0 ∧ p.2 < 0}
  have h₁ : IsVCClass (Set.image2 (· ∩ ·) {P} (Set.preimage Φ '' (subgraph '' F))) :=
    (isVCClass_singleton P).inter (hF.preimage Φ)
  have h₂ : IsVCClass (Set.image2 (· ∩ ·) {N} (Set.preimage Φ '' (compl '' (closedSubgraph '' F))))
    := (isVCClass_singleton N).inter
      ((isVCSubgraph_iff_closedSubgraph.1 hF).compl.preimage Φ)
  refine (h₁.union (h₂.union (isVCClass_singleton Z))).mono ?_
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  have heq : subgraph (f * g) =
      (P ∩ Φ ⁻¹' subgraph f) ∪ ((N ∩ Φ ⁻¹' (closedSubgraph f)ᶜ) ∪ Z) := by
    ext ⟨x, t⟩
    simp only [mem_subgraph, Pi.mul_apply, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_iff, mem_closedSubgraph, P, N, Z, Φ, not_le]
    rcases lt_trichotomy (g x) 0 with hg | hg | hg
    · rw [lt_div_iff_of_neg hg]
      constructor
      · intro h
        exact Or.inr (Or.inl ⟨hg, h⟩)
      · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
        · exact absurd h (not_lt.2 hg.le)
        · exact h
        · exact absurd h hg.ne
    · simp [hg]
    · rw [div_lt_iff₀ hg]
      constructor
      · intro h
        exact Or.inl ⟨hg, h⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        · exact h
        · exact absurd h (not_lt.2 hg.le)
        · exact absurd h hg.ne'
  rw [heq]
  refine Set.mem_image2_of_mem (Set.mem_image2_of_mem (Set.mem_singleton P)
    (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hf))) (Set.mem_image2_of_mem
      (Set.mem_image2_of_mem (Set.mem_singleton N) (Set.mem_image_of_mem _
        (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hf)))) (Set.mem_singleton Z))

/-! ### Lemma 2.6.20 (viii): monotone transformations -/

/-- **Lemma 2.6.20 (viii)**, with the dimension bound of the book's proof (p. 215): for
nondecreasing `φ`, if the subgraphs of `φ ∘ F` shatter `{(xᵢ, tᵢ)}`, those of `F` shatter
`{(xᵢ, sᵢ)}` with `sᵢ = max {f(xᵢ) : φ(f(xᵢ)) ≤ tᵢ}`, the maximum taken over the finitely many
witnesses `f`. -/
theorem vcDimSubgraph_comp_monotone_le {F : Set (α → ℝ)} {φ : ℝ → ℝ} (hφ : Monotone φ) :
    vcDimSubgraph ((fun f => φ ∘ f) '' F) ≤ vcDimSubgraph F := by
  classical
  refine vcDim_le_iff.2 fun s hs => ?_
  rw [Set.image_image] at hs
  obtain ⟨w, hw⟩ := hs.exists_witness (S := fun f => subgraph (φ ∘ f))
  have hmem : ∀ t ⊆ s, ∀ p ∈ s, p ∈ t ↔ p.2 < φ (w t p.1) := by
    intro t ht p hp
    have := Set.ext_iff.1 (hw t ht).2 p
    simp only [Set.mem_inter_iff, mem_coe, mem_subgraph, Function.comp_apply] at this
    exact ⟨fun h => (this.2 h).2, fun h => this.1 ⟨hp, h⟩⟩
  -- the candidate values `f(xᵢ)` with `φ(f(xᵢ)) ≤ tᵢ`, and their maximum
  let S : α × ℝ → Finset ℝ := fun p =>
    (s.powerset.filter fun t => φ (w t p.1) ≤ p.2).image fun t => w t p.1
  have hS : ∀ p ∈ s, (S p).Nonempty := by
    intro p hp
    refine ⟨w ∅ p.1, mem_image.2 ⟨∅, mem_filter.2 ⟨empty_mem_powerset s, ?_⟩, rfl⟩⟩
    exact not_lt.1 fun h => by simpa using (hmem ∅ (empty_subset s) p hp).2 h
  let σ : α × ℝ → ℝ := fun p => if h : (S p).Nonempty then (S p).max' h else 0
  have hσ : ∀ t ⊆ s, ∀ p ∈ s, σ p < w t p.1 ↔ p.2 < φ (w t p.1) := by
    intro t ht p hp
    have hσp : σ p = (S p).max' (hS p hp) := by simp [σ, hS p hp]
    constructor
    · intro hlt
      by_contra hle
      have hle' : φ (w t p.1) ≤ p.2 := not_lt.1 hle
      have hin : w t p.1 ∈ S p :=
        mem_image.2 ⟨t, mem_filter.2 ⟨mem_powerset.2 ht, hle'⟩, rfl⟩
      have := (S p).le_max' _ hin
      rw [← hσp] at this
      linarith
    · intro hlt
      by_contra hle
      obtain ⟨t', ht', heq⟩ := mem_image.1 ((S p).max'_mem (hS p hp))
      have hφt' : φ (w t' p.1) ≤ p.2 := (mem_filter.1 ht').2
      rw [heq, ← hσp] at hφt'
      have := hφ (not_lt.1 hle)
      linarith
  refine card_le_vcDim_of_forall (e := fun p => (p.1, σ p)) fun t ht => ?_
  refine ⟨subgraph (w t), ⟨w t, (hw t ht).1, rfl⟩, fun p hp => ?_⟩
  rw [mem_subgraph, hσ t ht p hp, hmem t ht p hp]

/-- **Lemma 2.6.20 (viii)** for nondecreasing `φ`. -/
theorem IsVCSubgraph.comp_monotone {F : Set (α → ℝ)} (hF : IsVCSubgraph F) {φ : ℝ → ℝ}
    (hφ : Monotone φ) : IsVCSubgraph ((fun f => φ ∘ f) '' F) := by
  rw [isVCSubgraph_iff_vcDimSubgraph_lt_top] at hF ⊢
  exact lt_of_le_of_lt (vcDimSubgraph_comp_monotone_le hφ) hF

/-- **Lemma 2.6.20 (viii)** for nonincreasing `φ`: `φ ∘ f = -((-φ) ∘ f)` with `-φ`
nondecreasing, so this follows from the nondecreasing case and Lemma 2.6.20 (iv). -/
theorem IsVCSubgraph.comp_antitone {F : Set (α → ℝ)} (hF : IsVCSubgraph F) {φ : ℝ → ℝ}
    (hφ : Antitone φ) : IsVCSubgraph ((fun f => φ ∘ f) '' F) := by
  refine (hF.comp_monotone hφ.neg).neg.mono ?_
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨(-φ) ∘ f, ⟨f, hf, rfl⟩, ?_⟩
  ext x
  simp

/-- **Lemma 2.6.20 (viii).** `φ ∘ F` is VC-subgraph for monotone (nondecreasing or nonincreasing)
`φ : ℝ → ℝ`. -/
theorem IsVCSubgraph.comp_monotone_or_antitone {F : Set (α → ℝ)} (hF : IsVCSubgraph F)
    {φ : ℝ → ℝ} (hφ : Monotone φ ∨ Antitone φ) : IsVCSubgraph ((fun f => φ ∘ f) '' F) :=
  hφ.elim hF.comp_monotone hF.comp_antitone

end EmpiricalProcess
