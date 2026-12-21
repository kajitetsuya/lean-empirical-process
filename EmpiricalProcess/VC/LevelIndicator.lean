/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.Subgraph

/-!
# Lemma 2.6.18: the functions `x ↦ t 1{F(x) ≥ t}`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.6.5,
Lemma 2.6.18 (p. 213).

For a fixed function `F : α → ℝ`, the class of functions `x ↦ t 1{F(x) ≥ t}`, with `t` ranging
over `ℝ`, is VC-subgraph of dimension `V(ℱ) ≤ 2`: its (open) subgraphs `{(x, u) : u < f x}`
shatter no set of three points.

## Main declarations

* `levelIndicator F t`, `levelIndicatorClass F`: the function `x ↦ t 1{F(x) ≥ t}` (written as
  `if t ≤ F x then t else 0`; `levelIndicator_eq_mul_indicator` gives the book's form) and the
  class of these functions over `t ∈ ℝ`.
* `not_shatters_subgraph_levelIndicatorClass`: no three-point set is shattered.
* `vcDimSubgraph_levelIndicatorClass_le_two`: **Lemma 2.6.18**, `V(ℱ) ≤ 2`.
* `isVCSubgraph_levelIndicatorClass`: the class is VC-subgraph.

## Deviations from the book

* `V(ℱ)` is the book's notation, `ℱ` the class `levelIndicatorClass F`.
* The book assumes `F` nonnegative. The statement here holds for every `F : α → ℝ`; the
  hypothesis is not used.
* The book's proof takes the three points in `𝒳 × [0, ∞)` and does not treat points with a
  negative second coordinate. Such points are handled here by a separate argument
  (`nonneg_of_separated`): a shattered set of two or more points lies in `α × [0, ∞)`, because a
  point `(x, u)` with `u < 0` lies in the subgraph of `x ↦ t 1{F(x) ≥ t}` exactly when
  `t > min(F(x), u)`, and any subgraph containing a point of `α × [0, ∞)` has `t > 0`, hence
  contains every point with a negative second coordinate.
* For the points of `α × [0, ∞)`, the argument is the book's: with `F(x₁) ≤ F(x₂) ≤ F(x₃)`, the
  parameters `s₁`, `s₂` selecting the single points `(x₁, t₁)` and `(x₂, t₂)` force
  `t₃ > F(x₁)`, so `{(x₁, t₁), (x₃, t₃)}` is not selected (`not_three_intervals`). The reduction
  to sorted values of `F` is by case analysis on the six orderings.
* As elsewhere in this library, VC-subgraph classes are purely combinatorial (no measurability).
* Only the upper bound `V(ℱ) ≤ 2` of the book is formalized; sharpness is not claimed.
-/

namespace EmpiricalProcess

open Finset

variable {α β : Type*}

/-! ### The class -/

/-- The function `x ↦ t 1{F(x) ≥ t}` of Lemma 2.6.18 (p. 213), written as a case split. -/
noncomputable def levelIndicator (F : α → ℝ) (t : ℝ) : α → ℝ := fun x => if t ≤ F x then t else 0

/-- The class `{x ↦ t 1{F(x) ≥ t} : t ∈ ℝ}` of Lemma 2.6.18 (p. 213). -/
noncomputable def levelIndicatorClass (F : α → ℝ) : Set (α → ℝ) := Set.range (levelIndicator F)

/-- `levelIndicator F t` is the book's `x ↦ t 1{F(x) ≥ t}`. -/
theorem levelIndicator_eq_mul_indicator (F : α → ℝ) (t : ℝ) :
    levelIndicator F t = fun x => t * Set.indicator {x | t ≤ F x} 1 x := by
  funext x
  by_cases h : t ≤ F x <;> simp [levelIndicator, Set.indicator, h]

/-! ### Membership in the subgraphs -/

/-- A point with a negative second coordinate lies in the subgraph of `x ↦ t 1{F(x) ≥ t}` unless
`t ≤ F(x)` and `t ≤ u`. -/
theorem lt_levelIndicator_iff_of_neg {F : α → ℝ} {t : ℝ} {p : α × ℝ} (hp : p.2 < 0) :
    p.2 < levelIndicator F t p.1 ↔ (t ≤ F p.1 → p.2 < t) := by
  unfold levelIndicator
  by_cases h : t ≤ F p.1 <;> simp [h, hp]

/-- A point `(x, u)` with `u ≥ 0` lies in the subgraph of `x ↦ t 1{F(x) ≥ t}` iff
`u < t ≤ F(x)`. -/
theorem lt_levelIndicator_iff_of_nonneg {F : α → ℝ} {t : ℝ} {p : α × ℝ} (hp : 0 ≤ p.2) :
    p.2 < levelIndicator F t p.1 ↔ (p.2 < t ∧ t ≤ F p.1) := by
  unfold levelIndicator
  by_cases h : t ≤ F p.1
  · simp [h]
  · simp only [h, ite_false, and_false, iff_false, not_lt]
    exact hp

/-! ### The combinatorial steps -/

/-- If the subgraphs of the class separate two points both ways, the first point has a
nonnegative second coordinate. This covers the case the book's proof leaves out. -/
theorem nonneg_of_separated {F : α → ℝ} {p q : α × ℝ}
    (h₁ : ∃ t, p.2 < levelIndicator F t p.1 ∧ ¬ q.2 < levelIndicator F t q.1)
    (h₂ : ∃ t, ¬ p.2 < levelIndicator F t p.1 ∧ q.2 < levelIndicator F t q.1) :
    0 ≤ p.2 := by
  by_contra hp
  push Not at hp
  obtain ⟨t₁, hp₁, hq₁⟩ := h₁
  obtain ⟨t₂, hp₂, hq₂⟩ := h₂
  rw [lt_levelIndicator_iff_of_neg hp] at hp₁ hp₂
  push Not at hp₂
  by_cases hq : q.2 < 0
  · rw [lt_levelIndicator_iff_of_neg hq] at hq₁ hq₂
    push Not at hq₁
    by_cases h : t₁ ≤ F p.1
    · have := hp₁ h
      have := hq₂ (by linarith)
      linarith
    · have := hq₂ (by linarith)
      linarith
  · push Not at hq
    rw [lt_levelIndicator_iff_of_nonneg hq] at hq₂
    linarith

/-- The core of the book's proof of Lemma 2.6.18 (p. 213). Write `(aᵢ, bᵢ] = (tᵢ, F(xᵢ)]` and
`b₁ ≤ b₂ ≤ b₃`. If `s₁` selects index `1` but not `2`, and `s₂` selects `2` but neither `1` nor
`3`, then `a₃ ≥ s₂ > b₁`, so no `s` selects both `1` and `3`. -/
theorem not_three_intervals {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h₁₂ : b₁ ≤ b₂) (h₂₃ : b₂ ≤ b₃)
    (h₁ : ∃ s, (a₁ < s ∧ s ≤ b₁) ∧ ¬ (a₂ < s ∧ s ≤ b₂))
    (h₂ : ∃ s, ¬ (a₁ < s ∧ s ≤ b₁) ∧ (a₂ < s ∧ s ≤ b₂) ∧ ¬ (a₃ < s ∧ s ≤ b₃))
    (h₁₃ : ∃ s, (a₁ < s ∧ s ≤ b₁) ∧ (a₃ < s ∧ s ≤ b₃)) : False := by
  obtain ⟨s₁, ⟨ha₁, hb₁⟩, hn₂⟩ := h₁
  obtain ⟨s₂, hn₁, ⟨ha₂, hb₂⟩, hn₃⟩ := h₂
  obtain ⟨s, ⟨-, hb⟩, ⟨ha₃, -⟩⟩ := h₁₃
  -- `s₁ ≤ t₂`, since `s₁ ≤ F(x₁) ≤ F(x₂)`
  have hs₁ : s₁ ≤ a₂ := by
    by_contra h
    exact hn₂ ⟨by linarith, by linarith⟩
  -- `s₂ > F(x₁)`, since `s₂ ≤ t₁` would give `t₁ < s₁ ≤ t₂ < s₂ ≤ t₁`
  have hs₂ : b₁ < s₂ := by
    by_contra h
    exact hn₁ ⟨by linarith, by linarith⟩
  -- `s₂ ≤ t₃`, since `s₂ ≤ F(x₂) ≤ F(x₃)`
  have hs₂' : s₂ ≤ a₃ := by
    by_contra h
    exact hn₃ ⟨by linarith, by linarith⟩
  linarith

/-- `not_three_intervals` with all eight selection patterns available. -/
theorem not_three_intervals' {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h₁₂ : b₁ ≤ b₂) (h₂₃ : b₂ ≤ b₃)
    (P : ∀ e₁ e₂ e₃ : Prop, ∃ s, ((a₁ < s ∧ s ≤ b₁) ↔ e₁) ∧ ((a₂ < s ∧ s ≤ b₂) ↔ e₂) ∧
      ((a₃ < s ∧ s ≤ b₃) ↔ e₃)) : False := by
  refine not_three_intervals (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) h₁₂ h₂₃ ?_ ?_ ?_
  · obtain ⟨s, h₁, h₂, -⟩ := P True False False
    exact ⟨s, h₁.2 trivial, fun h => h₂.1 h⟩
  · obtain ⟨s, h₁, h₂, h₃⟩ := P False True False
    exact ⟨s, fun h => h₁.1 h, h₂.2 trivial, fun h => h₃.1 h⟩
  · obtain ⟨s, h₁, -, h₃⟩ := P True False True
    exact ⟨s, h₁.2 trivial, h₃.2 trivial⟩

/-- A class shattering three distinct points realizes every membership pattern on them. -/
theorem Shatters.exists_mem_iff_three [DecidableEq β] {C : Set (Set β)} {x y z : β}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h : Shatters C {x, y, z}) (e₁ e₂ e₃ : Prop) :
    ∃ c ∈ C, (x ∈ c ↔ e₁) ∧ (y ∈ c ↔ e₂) ∧ (z ∈ c ↔ e₃) := by
  classical
  obtain ⟨c, hc, hT⟩ := h (({x, y, z} : Finset β).filter
    fun p => (p = x ∧ e₁) ∨ (p = y ∧ e₂) ∨ (p = z ∧ e₃)) (filter_subset _ _)
  have key : ∀ p ∈ ({x, y, z} : Finset β),
      (p ∈ c ↔ (p = x ∧ e₁) ∨ (p = y ∧ e₂) ∨ (p = z ∧ e₃)) := by
    intro p hp
    have := congrArg (p ∈ ·) hT
    simp only [Set.mem_inter_iff, mem_coe, coe_filter, Set.mem_ofPred_eq, eq_iff_iff] at this
    simpa [hp] using this
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · simpa [hxy, hxz] using key x (by simp)
  · simpa [hxy.symm, hyz] using key y (by simp)
  · simpa [hxz.symm, hyz.symm] using key z (by simp)

/-! ### Lemma 2.6.18 -/

/-- The subgraphs of `{x ↦ t 1{F(x) ≥ t} : t ∈ ℝ}` shatter no three-point set (proof of
Lemma 2.6.18, p. 213). Holds for every `F`, not only nonnegative ones. -/
theorem not_shatters_subgraph_levelIndicatorClass (F : α → ℝ) (s : Finset (α × ℝ))
    (hs : s.card = 3) : ¬ Shatters (subgraph '' levelIndicatorClass F) s := by
  classical
  intro hsh
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hs
  have P : ∀ e₁ e₂ e₃ : Prop, ∃ t : ℝ, (x.2 < levelIndicator F t x.1 ↔ e₁) ∧
      (y.2 < levelIndicator F t y.1 ↔ e₂) ∧ (z.2 < levelIndicator F t z.1 ↔ e₃) := by
    intro e₁ e₂ e₃
    obtain ⟨c, ⟨f, ⟨t, rfl⟩, rfl⟩, hc⟩ := hsh.exists_mem_iff_three hxy hxz hyz e₁ e₂ e₃
    exact ⟨t, hc⟩
  -- every point of a shattered set of size `≥ 2` lies in `α × [0, ∞)`
  have sep : ∀ {p q : α × ℝ} (e : ∀ e₁ e₂ : Prop, ∃ t : ℝ,
      (p.2 < levelIndicator F t p.1 ↔ e₁) ∧ (q.2 < levelIndicator F t q.1 ↔ e₂)), 0 ≤ p.2 := by
    intro p q e
    refine nonneg_of_separated (F := F) (q := q) ?_ ?_
    · obtain ⟨t, h₁, h₂⟩ := e True False
      exact ⟨t, h₁.2 trivial, fun h => h₂.1 h⟩
    · obtain ⟨t, h₁, h₂⟩ := e False True
      exact ⟨t, fun h => h₁.1 h, h₂.2 trivial⟩
  have hx : 0 ≤ x.2 := sep fun e₁ e₂ => (P e₁ e₂ True).imp fun _ h => ⟨h.1, h.2.1⟩
  have hy : 0 ≤ y.2 := sep fun e₁ e₂ => (P e₂ e₁ True).imp fun _ h => ⟨h.2.1, h.1⟩
  have hz : 0 ≤ z.2 := sep fun e₁ e₂ => (P e₂ True e₁).imp fun _ h => ⟨h.2.2, h.1⟩
  simp only [lt_levelIndicator_iff_of_nonneg hx, lt_levelIndicator_iff_of_nonneg hy,
    lt_levelIndicator_iff_of_nonneg hz] at P
  -- sort the three points by the value of `F`
  rcases le_total (F x.1) (F y.1) with h₁ | h₁ <;>
    rcases le_total (F y.1) (F z.1) with h₂ | h₂ <;>
    rcases le_total (F x.1) (F z.1) with h₃ | h₃ <;>
    first
    | exact not_three_intervals' (by linarith) (by linarith) P
    | exact not_three_intervals' (by linarith) (by linarith)
        fun e₁ e₂ e₃ => (P e₁ e₃ e₂).imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩
    | exact not_three_intervals' (by linarith) (by linarith)
        fun e₁ e₂ e₃ => (P e₂ e₁ e₃).imp fun _ h => ⟨h.2.1, h.1, h.2.2⟩
    | exact not_three_intervals' (by linarith) (by linarith)
        fun e₁ e₂ e₃ => (P e₃ e₁ e₂).imp fun _ h => ⟨h.2.1, h.2.2, h.1⟩
    | exact not_three_intervals' (by linarith) (by linarith)
        fun e₁ e₂ e₃ => (P e₂ e₃ e₁).imp fun _ h => ⟨h.2.2, h.1, h.2.1⟩
    | exact not_three_intervals' (by linarith) (by linarith)
        fun e₁ e₂ e₃ => (P e₃ e₂ e₁).imp fun _ h => ⟨h.2.2, h.2.1, h.1⟩

/-- **Lemma 2.6.18** (van der Vaart and Wellner 2023, p. 213). For a fixed function
`F : α → ℝ`, the class of functions `x ↦ t 1{F(x) ≥ t}`, `t ∈ ℝ`, is VC of dimension
`V(ℱ) ≤ 2`. The book assumes `F` nonnegative; the bound holds without that hypothesis. -/
theorem vcDimSubgraph_levelIndicatorClass_le_two (F : α → ℝ) :
    vcDimSubgraph (levelIndicatorClass F) ≤ 2 :=
  vcDim_le_of_not_shatters (n := 2) fun s hs => not_shatters_subgraph_levelIndicatorClass F s hs

/-- **Lemma 2.6.18** (p. 213): the class `{x ↦ t 1{F(x) ≥ t} : t ∈ ℝ}` is VC-subgraph. -/
theorem isVCSubgraph_levelIndicatorClass (F : α → ℝ) :
    IsVCSubgraph (levelIndicatorClass F) :=
  IsVCClass.of_vcDim_le (vcDimSubgraph_levelIndicatorClass_le_two F)

end EmpiricalProcess
