/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.Subgraph

/-!
# Examples of VC-classes

* `isVCClass_Iic`: the half-lines `(-∞, c]` in a linear order (Example 2.6.1).
* `isVCSubgraph_affine`: the affine functions `u ↦ a + b u` on `ℝ` (Lemma 2.6.16).
* `isVCSubgraph_piecewiseLinear`: the class of functions on `ℝ` that are affine on each side of a
  break point, `u ↦ (a + b u) 1{u ≤ c} + (d + e u) 1{u > c}`, in both the open and the closed
  subgraph conventions (`isVCClass_closedSubgraph_piecewiseLinear`). This is van de Geer (2006),
  §4.4, Examples (c), p. 18, and van der Vaart and Wellner (2023), Lemmas 2.6.16 and 2.6.19.
-/

namespace EmpiricalProcess

open Finset

/-- **Example 2.6.1.** The half-lines `(-∞, c]` are linearly ordered by inclusion, so they form a
VC-class of dimension at most one. The book's "equals 1" (for `ℝ`) is `vcDim_Iic_eq_one`. -/
theorem vcDim_Iic_le_one {α : Type*} [LinearOrder α] :
    vcDim (Set.range (Set.Iic : α → Set α)) ≤ 1 := by
  refine vcDim_le_one_of_isChain ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
  rcases le_total a b with h | h
  · exact Or.inl (Set.Iic_subset_Iic.2 h)
  · exact Or.inr (Set.Iic_subset_Iic.2 h)

/-- **Example 2.6.1**, equality: in a linear order with two points `a < b`, the half-lines shatter
`{b}`, so their VC-dimension is exactly one. -/
theorem vcDim_Iic_eq_one {α : Type*} [LinearOrder α] [Nontrivial α] :
    vcDim (Set.range (Set.Iic : α → Set α)) = 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_lt α
  refine le_antisymm vcDim_Iic_le_one ?_
  have hsh : Shatters (Set.range (Set.Iic : α → Set α)) {b} := by
    intro t ht
    rcases Finset.subset_singleton_iff.1 ht with rfl | rfl
    · refine ⟨Set.Iic a, ⟨a, rfl⟩, ?_⟩
      ext x
      simp only [Finset.coe_singleton, Finset.coe_empty, Set.mem_inter_iff,
        Set.mem_singleton_iff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact not_le.2 hab
    · refine ⟨Set.Iic b, ⟨b, rfl⟩, ?_⟩
      ext x
      simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Iic]
      constructor
      · exact And.left
      · rintro rfl
        exact ⟨rfl, le_rfl⟩
  simpa using card_le_vcDim hsh

theorem isVCClass_Iic {α : Type*} [LinearOrder α] : IsVCClass (Set.range (Set.Iic : α → Set α)) :=
  IsVCClass.of_vcDim_le (n := 1) vcDim_Iic_le_one

/-- The functions `u ↦ a + b u` on `ℝ`. -/
def affineClass : Set (ℝ → ℝ) := {g | ∃ a b : ℝ, g = fun u => a + b * u}

/-- The span of the constant function `1` and the identity: a two-dimensional space containing
the affine functions. -/
noncomputable def affineSpan : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {fun _ => 1, id}

instance : FiniteDimensional ℝ affineSpan :=
  FiniteDimensional.span_of_finite ℝ (Set.toFinite _)

theorem affineClass_subset : affineClass ⊆ affineSpan := by
  rintro _ ⟨a, b, rfl⟩
  have h1 : (fun _ : ℝ => (1 : ℝ)) ∈ affineSpan := Submodule.subset_span (by simp)
  have h2 : (id : ℝ → ℝ) ∈ affineSpan := Submodule.subset_span (by simp)
  have : (fun u : ℝ => a + b * u) = a • (fun _ : ℝ => (1 : ℝ)) + b • id := by
    ext u
    simp
  rw [SetLike.mem_coe, this]
  exact affineSpan.add_mem (affineSpan.smul_mem a h1) (affineSpan.smul_mem b h2)

theorem isVCSubgraph_affine : IsVCSubgraph affineClass :=
  isVCSubgraph_of_subset_finiteDimensional affineSpan affineClass_subset

/-- The functions on `ℝ` affine on each side of a break point `c`:
`u ↦ (a + b u) 1{u ≤ c} + (d + e u) 1{u > c}`. -/
def piecewiseLinearClass : Set (ℝ → ℝ) :=
  {g | ∃ a b c d e : ℝ, g = fun u => if u ≤ c then a + b * u else d + e * u}

/-- The piecewise-linear class is VC-subgraph. Its subgraphs are
`(H ∩ S₁) ∪ (Hᶜ ∩ S₂)` with `H = {(u, t) : u ≤ c}` a VC-class (Example 2.6.1 and Lemma 2.6.19 (v))
and `S₁`, `S₂` subgraphs of affine functions (Lemma 2.6.16); Lemma 2.6.19 (i)–(iii) applies. -/
theorem isVCSubgraph_piecewiseLinear : IsVCSubgraph piecewiseLinearClass := by
  have hH : IsVCClass (Set.preimage (Prod.fst : ℝ × ℝ → ℝ) '' Set.range Set.Iic) :=
    isVCClass_Iic.preimage _
  have hA : IsVCSubgraph affineClass := isVCSubgraph_affine
  refine ((hH.inter hA).union (hH.compl.inter hA)).mono ?_
  rintro _ ⟨_, ⟨a, b, c, d, e, rfl⟩, rfl⟩
  set H : Set (ℝ × ℝ) := Prod.fst ⁻¹' Set.Iic c
  have hHm : H ∈ Set.preimage (Prod.fst : ℝ × ℝ → ℝ) '' Set.range Set.Iic :=
    ⟨Set.Iic c, ⟨c, rfl⟩, rfl⟩
  have hS₁ : subgraph (fun u => a + b * u) ∈ subgraph '' affineClass := ⟨_, ⟨a, b, rfl⟩, rfl⟩
  have hS₂ : subgraph (fun u => d + e * u) ∈ subgraph '' affineClass := ⟨_, ⟨d, e, rfl⟩, rfl⟩
  refine ⟨H ∩ subgraph (fun u => a + b * u), ⟨H, hHm, _, hS₁, rfl⟩,
    Hᶜ ∩ subgraph (fun u => d + e * u), ⟨Hᶜ, ⟨H, hHm, rfl⟩, _, hS₂, rfl⟩, ?_⟩
  ext p
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
    mem_subgraph]
  split_ifs with h <;> tauto

theorem isVCClass_closedSubgraph_piecewiseLinear :
    IsVCClass (closedSubgraph '' piecewiseLinearClass) :=
  isVCSubgraph_iff_closedSubgraph.1 isVCSubgraph_piecewiseLinear

/-- The piecewise-linear class in the closed-subgraph convention of van de Geer (2006), Def. 4.4.1,
and the first-edition form of a VC-class: for some `n`, no set of `n` points is shattered by the
sets `{(u, t) : t ≤ g u}`. -/
theorem exists_not_shatters_closedSubgraph_piecewiseLinear :
    ∃ n : ℕ, ∀ S : Finset (ℝ × ℝ), S.card = n →
      ¬ Shatters ((fun g : ℝ → ℝ => {p : ℝ × ℝ | p.2 ≤ g p.1}) '' piecewiseLinearClass) S :=
  isVCClass_iff_exists_not_shatters.1 isVCClass_closedSubgraph_piecewiseLinear

end EmpiricalProcess
