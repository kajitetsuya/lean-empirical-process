/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.ConvexRegression.Boundary
import EmpiricalProcess.ConvexRegression.Existence

/-!
# Kur, Gao, Guntuboyina and Sen (2024): flat decompositions of box grids in every dimension

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815: the fixed-design results
(Theorem 3.3, p. 2800, display (21)) for the grid design of Section 2.2 (display (15)), through
the entropy bound (46) (p. 2807) and Theorem 4.11 (p. 2809, display (52)); Supplement,
Lemmas C.2, C.4, C.7 and the boundary step of the proof of Theorem 4.11 (pp. 23–38).

`ConvexRegression/Boundary.lean` derives (46), (48) and the risk bounds of Theorems 3.3, 3.5 and
the lower bound (25) of Theorem 3.6 from a `FlatDecomposition` of the design, and constructs one
for the grid `{0, 1, …, N}` of an interval. This file constructs a decomposition with
`(2 ⌊log₂ N⌋ + 10)ᵈ` pieces for the grid `{0, 1, …, N}ᵈ` of the cube `[0, N]ᵈ` in **every**
dimension `d ≥ 1`, as a product of one-dimensional decompositions, and so proves (46) and
Theorem 3.3 on that grid with no entropy premise, for every least squares selection (one
exists, `ConvexRegression/Existence.lean`).

## Main results

* `IntervalDecomposition`: the one-dimensional case of `FlatDecomposition` in real
  coordinates; `gridOneInterval`: the dyadic decomposition `gridOneDecomposition` of
  `{0, 1, …, N}` transported to `ℝ`.
* `boxDecomposition`: **the product of interval decompositions** `Δₖ` of designs `Pₖ ⊆ Ωₖ`
  (`k < d`) is a `FlatDecomposition` of `∏ₖ Pₖ ⊆ ∏ₖ Ωₖ ⊆ ℝᵈ` with constants `c₀ᵈ`, `d R`, `η`,
  `(M + 1)ᵈ` (for `c₀ ≤ 1`), and `card_boxDecomposition_le`: at most
  `∏ₖ (#pieces of Δₖ + #exceptional points of Δₖ)` pieces. A product piece chooses, on every
  coordinate, an interval piece or an exceptional point, at least one interval piece; its
  dimension is the number of interval pieces (the exceptional coordinates are frozen), and the
  half-space depth of its core follows from that of the factors by the orthant argument: a
  closed half-space through `x` contains an orthant at `x`, whose grid points are a product of
  one-sided sets.
* `gridBoxDecomposition`, `card_gridBoxDecomposition_le`, `entropyConst_gridBoxDecomposition_le`:
  the grid `{0, 1, …, N}ᵈ` of `[0, N]ᵈ`, with at most `(2 ⌊log₂ N⌋ + 10)ᵈ` pieces and the
  entropy constant `gridBoxEntropyConst N d ≍ (log n)^{d+1}`, `n = (N + 1)ᵈ`.
* `gridSet_one_inter_gridBoxDomain`, `image_eq_gridBoxPoints_of_isGridDesign`,
  `isGridDesign_gridBoxEnum`: the paper's grid design (`IsGridDesign`, `δ = 1`) of the cube is
  exactly an enumeration of `{0, 1, …, N}ᵈ`, and one exists.
* `hasLocalEntropy_gridBox`: **(46) on the grid of the cube**, every `d ≥ 1`.
* `fixedDesignRisk_gridBox_le_of_le_three`, `fixedDesignRisk_gridBox_le_four`,
  `fixedDesignRisk_gridBox_le_of_five_le`: **Theorem 3.3 on the grid of the cube** (all three
  cases of (21)), for every least squares selection; `exists_isLSE_selection_gridBox`: such a
  selection exists. The example after it checks the hypotheses together for `d = 5`.

## Deviations

* `Ω` is the cube `[0, N]ᵈ` with spacing `1` (the paper's `[0, 1]ᵈ` with `δ = 1/N`, after
  scaling); `boxDecomposition` covers any product of interval decompositions (rectangular
  grids with different sides, given decompositions of the factors); only `{0, 1, …, N}` has
  one here, and the rectangular grids `∏ₖ {0, 1, …, Nₖ}` are treated in
  `ConvexRegression/RectGrid.lean`. The paper's normalization `r_d B_d ⊆ Ω ⊆ B_d` is not used.
* The constant is `A ≍ (log n)^{d+1}` against the paper's `C_d (log n)^F` with `F = d` slabs
  (one extra logarithm from the count of level vectors, as in `ConvexRegression/Boundary.lean`).
  The extra logarithm is in `A`; in the rates of Theorem 3.3 it becomes an extra factor
  `(log n)^{2/d}` (`d ≥ 5`, in the `𝔏` term), `(log n)^{4/(d+4)}` (`d ≤ 3`) or `(log n)^{1/2}`
  (`d = 4`).
* The cube needs no flatness argument: its boundary layers are products of lower-dimensional
  grids, which the product construction covers by lower-dimensional pieces.

## Not covered

* Decompositions for grids of other polytopes of the form (14) (oblique facets, in particular
  irrational facet normals, where the paper's covering of the boundary layer by boundedly many
  hyperplanes fails; see `exists_finset_int_of_mem_slab`), except the lattice parallelepipeds
  (images of boxes under affine equivalences carrying `ℤᵈ` onto `δℤᵈ`) of
  `ConvexRegression/Parallelepiped.lean`.
  Hence the statements `RiskUpperBoundAffine`, `RiskLowerBoundAffine`,
  `RiskUpperBoundPiecewiseAffine` of `ConvexRegression/Basic.lean`, which quantify over all such
  polytopes with constants uniform in the shape, are not derived; neither is the paper's
  `(log n)^F`.
* Theorem 3.5 and the lower bound (25) on the grid of the cube are available from
  `gridBoxDecomposition` through `FlatDecomposition.fixedDesignRisk_le_of_eqOn_concaveOn` and
  `FlatDecomposition.ofReal_le_fixedDesignRisk`, whose premise is stated on the piece domains of
  the decomposition; they are not restated here.
* The Gao–Wellner bracketing bound (Theorem 4.5) is not discharged.
-/

namespace EmpiricalProcess.ConvexRegression

open Set Metric Filter Topology

/-! ### Decompositions of a finite design on the line -/

open Classical in
/-- **A decomposition of a finite design `P ⊆ ℝ` into interval pieces and single points**: the
one-dimensional case of `FlatDecomposition`, written in real coordinates. Each piece `i` has an
affine parametrization `y ↦ shiftᵢ + scaleᵢ y` (`scaleᵢ ≠ 0`), a convex domain `domᵢ ⊆ Ω`, point
sets `Sᵢ ⊆ Gᵢ` (in the piece's coordinates) mapped into `P ∩ domᵢ`, and a convex compact core
`coreᵢ ⊆ [−R, R]` inside the interior of the preimage of `domᵢ`, every point `x` of which has at
least `c₀ #Gᵢ` points of `Gᵢ` on each side and at least `c₀ #Gᵢ` points `y ∈ Gᵢ` with
`2y − x ∈ coreᵢ`; the targets lie at depth more than `η` in the core. The targets and the
exceptional points `V` partition `P`, and every point of `P` lies in at most `M` of the
parametrized `Gᵢ`. -/
structure IntervalDecomposition (P : Finset ℝ) (Ω : Set ℝ) (c₀ R η : ℝ) (M : ℕ) where
  /-- The index type of the interval pieces. -/
  ι : Type
  [instFintype : Fintype ι]
  /-- The slope of the parametrization of each piece. -/
  scale : ι → ℝ
  /-- The intercept of the parametrization of each piece. -/
  shift : ι → ℝ
  scale_ne : ∀ i, scale i ≠ 0
  /-- The convex domain of each piece. -/
  dom : ι → Set ℝ
  dom_subset : ∀ i, dom i ⊆ Ω
  dom_convex : ∀ i, Convex ℝ (dom i)
  /-- The points of each piece, in its coordinates. -/
  G : ι → Finset ℝ
  /-- The target points of each piece, in its coordinates. -/
  S : ι → Finset ℝ
  /-- The core of each piece, in its coordinates. -/
  core : ι → Set ℝ
  /-- The exceptional points. -/
  V : Finset ℝ
  c₀_pos : 0 < c₀
  R_nonneg : 0 ≤ R
  η_pos : 0 < η
  V_subset : V ⊆ P
  G_mem : ∀ i, ∀ y ∈ G i, shift i + scale i * y ∈ P ∧ shift i + scale i * y ∈ dom i
  S_subset : ∀ i, S i ⊆ G i
  cover : ∀ x ∈ P, x ∈ V ∨ ∃ i, ∃ y ∈ S i, shift i + scale i * y = x
  S_disjoint : ∀ i j, ∀ y ∈ S i, ∀ y' ∈ S j,
    shift i + scale i * y = shift j + scale j * y' → i = j
  V_disjoint : ∀ i, ∀ y ∈ S i, shift i + scale i * y ∉ V
  overlap : ∀ x ∈ P,
    (Finset.univ.filter fun i => ∃ y ∈ G i, shift i + scale i * y = x).card ≤ M
  core_convex : ∀ i, Convex ℝ (core i)
  core_compact : ∀ i, IsCompact (core i)
  core_subset : ∀ i, core i ⊆ Icc (-R) R
  core_subset_interior : ∀ i, core i ⊆ interior ((fun y => shift i + scale i * y) ⁻¹' dom i)
  depth_le : ∀ i, ∀ x ∈ core i, c₀ * (G i).card ≤ (((G i).filter fun y => y ≤ x).card : ℝ)
  depth_ge : ∀ i, ∀ x ∈ core i, c₀ * (G i).card ≤ (((G i).filter fun y => x ≤ y).card : ℝ)
  mid : ∀ i, ∀ x ∈ core i,
    c₀ * (G i).card ≤ (((G i).filter fun y => 2 * y - x ∈ core i).card : ℝ)
  target_depth : ∀ i, ∀ y ∈ S i, η < infDist y (core i)ᶜ

attribute [instance] IntervalDecomposition.instFintype

/-! ### The equispaced design `{0, 1, …, N}` in real coordinates -/

section GridOneInterval

local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

/-- The coordinate `ℝ¹ → ℝ`. -/
private noncomputable def coordOne (u : ℝ¹) : ℝ := u 0

/-- The embedding `ℝ → ℝ¹`. -/
private noncomputable def embOne (a : ℝ) : ℝ¹ := a • unitVecOne

private theorem coordOne_embOne (a : ℝ) : coordOne (embOne a) = a := by
  simp [coordOne, embOne]

private theorem embOne_coordOne (u : ℝ¹) : embOne (coordOne u) = u :=
  (eq_smul_unitVecOne u).symm

private theorem coordOne_injective : Function.Injective coordOne := fun u v h => by
  rw [← embOne_coordOne u, ← embOne_coordOne v, h]

private theorem embOne_injective : Function.Injective embOne := fun a b h => by
  rw [← coordOne_embOne a, ← coordOne_embOne b, h]

private theorem isometry_embOne : Isometry embOne :=
  Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm, embOne, embOne, ← sub_smul, norm_smul_unitVecOne,
      Real.norm_eq_abs]

private theorem mem_image_coordOne {A : Finset ℝ¹} {a : ℝ} :
    a ∈ A.image coordOne ↔ embOne a ∈ A := by
  constructor
  · rintro h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
    rwa [embOne_coordOne]
  · intro h
    exact Finset.mem_image.2 ⟨_, h, coordOne_embOne a⟩

private theorem card_filter_image_coordOne (A : Finset ℝ¹) (p : ℝ → Prop) [DecidablePred p] :
    ((A.image coordOne).filter p).card = (A.filter fun u => p (coordOne u)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ coordOne_injective]

private theorem card_image_coordOne (A : Finset ℝ¹) : (A.image coordOne).card = A.card :=
  Finset.card_image_of_injective _ coordOne_injective

variable (N : ℕ)

/-- The slope of the real parametrization of the piece `(r, s)` of `gridOneDecomposition`. -/
noncomputable def gridOneScale (i : Fin (Nat.log 2 N + 1) × Bool) : ℝ :=
  if i.2 then (2 : ℝ) ^ ((i.1 : ℕ) + 2) else -(2 : ℝ) ^ ((i.1 : ℕ) + 2)

/-- The intercept of the real parametrization of the piece `(r, s)`. -/
noncomputable def gridOneShift (i : Fin (Nat.log 2 N + 1) × Bool) : ℝ :=
  if i.2 then 0 else N

private theorem gridOnePsi_embOne (i : Fin (Nat.log 2 N + 1) × Bool) (a : ℝ) :
    gridOnePsi N i.1 i.2 (embOne a) = embOne (gridOneShift N i + gridOneScale N i * a) := by
  rw [eq_smul_unitVecOne (gridOnePsi N i.1 i.2 (embOne a)), gridOnePsi_apply_zero]
  simp only [embOne, smul_unitVecOne_apply_zero, gridOnePos, gridOneShift, gridOneScale]
  cases i.2 <;> simp [sub_eq_add_neg]

private theorem embOne_mem_gridOneDomain {a : ℝ} :
    embOne a ∈ gridOneDomain N ↔ a ∈ Icc (0 : ℝ) N := by
  rw [gridOneDomain, embOne, mem_closedBall_smul_unitVecOne_iff, smul_unitVecOne_apply_zero,
    abs_le, mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The points `0, 1, …, N` of the real line. -/
noncomputable def gridOnePoints : Finset ℝ := (Finset.univ.image (gridOneMap N)).image coordOne

theorem mem_gridOnePoints {a : ℝ} : a ∈ gridOnePoints N ↔ ∃ j : ℕ, j ≤ N ∧ a = j := by
  rw [gridOnePoints, mem_image_coordOne]
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    refine ⟨j, Nat.lt_succ_iff.1 j.2, ?_⟩
    have := congrArg coordOne hj
    rw [coordOne_embOne] at this
    rw [← this]
    simp [gridOneMap, coordOne]
  · rintro ⟨j, hj, rfl⟩
    exact Finset.mem_image.2 ⟨⟨j, Nat.lt_succ_iff.2 hj⟩, Finset.mem_univ _, rfl⟩

open Classical in
/-- **The dyadic decomposition of `{0, 1, …, N}` in real coordinates**: `gridOneDecomposition`
(`d = 1`, `c₀ = 1/16`, `R = 3`, `η = 1/4`, `M = 10`) transported from `ℝ¹` to `ℝ`, with domain
`[0, N]`. -/
noncomputable def gridOneInterval :
    IntervalDecomposition (gridOnePoints N) (Icc 0 N) (1 / 16) 3 (1 / 4) 10 where
  ι := Fin (Nat.log 2 N + 1) × Bool
  scale := gridOneScale N
  shift := gridOneShift N
  scale_ne := fun i => by
    unfold gridOneScale
    split_ifs <;> simp
  dom := fun _ => Icc 0 N
  dom_subset := fun _ => subset_rfl
  dom_convex := fun _ => convex_Icc _ _
  G := fun i => (gridOneG N i.1).image coordOne
  S := fun i => (gridOneS N i.1 i.2).image coordOne
  core := fun i => embOne ⁻¹' gridOneCore N i.1 i.2
  V := (gridOneV N).image coordOne
  c₀_pos := by norm_num
  R_nonneg := by norm_num
  η_pos := by norm_num
  V_subset := Finset.image_subset_image (Finset.filter_subset _ _)
  G_mem := fun i y hy => by
    rw [mem_image_coordOne] at hy
    have h := gridOne_g_mem N i.1 i.2 _ hy
    rw [gridOnePsi_embOne] at h
    exact ⟨by rw [gridOnePoints, mem_image_coordOne]; exact h.1,
      (embOne_mem_gridOneDomain N).1 h.2⟩
  S_subset := fun i => Finset.image_subset_image (gridOneS_subset N i.1 i.2)
  cover := fun x hx => by
    rw [gridOnePoints, mem_image_coordOne] at hx
    rcases gridOne_cover N _ hx with h | ⟨i, y, hy, he⟩
    · exact Or.inl (mem_image_coordOne.2 h)
    · refine Or.inr ⟨i, coordOne y, Finset.mem_image_of_mem _ hy, embOne_injective ?_⟩
      rw [← gridOnePsi_embOne, embOne_coordOne, he]
  S_disjoint := fun i j y hy y' hy' he => by
    rw [mem_image_coordOne] at hy hy'
    refine gridOne_s_disjoint N i j _ hy _ hy' ?_
    rw [gridOnePsi_embOne, gridOnePsi_embOne, he]
  V_disjoint := fun i y hy hV => by
    rw [mem_image_coordOne] at hy hV
    rw [← gridOnePsi_embOne] at hV
    exact gridOne_v_disjoint N i _ hy hV
  overlap := fun x hx => by
    rw [gridOnePoints, mem_image_coordOne] at hx
    refine le_trans (Finset.card_le_card fun i hi => ?_) (gridOne_overlap N _ hx)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨y, hy, he⟩ := hi
    rw [mem_image_coordOne] at hy
    refine Finset.mem_image.2 ⟨_, hy, ?_⟩
    rw [gridOnePsi_embOne, he]
  core_convex := fun i => (gridOne_core_convex N i.1 i.2).linear_preimage
    (LinearMap.toSpanSingleton ℝ _ unitVecOne)
  core_compact := fun i => (isClosedEmbedding_smul_left (c := unitVecOne)
    (by intro h; have := congrArg (fun u : ℝ¹ => u 0) h; simp at this)).isCompact_preimage
    (gridOne_core_compact N i.1 i.2)
  core_subset := fun i a ha => by
    have h := gridOne_core_subset_ball N i.1 i.2 ha
    rw [mem_closedBall, dist_zero_right, embOne, norm_smul_unitVecOne] at h
    exact abs_le.1 h
  core_subset_interior := fun i a ha => by
    have h := gridOne_core_subset_interior N i.1 i.2 ha
    have hc : Continuous embOne := isometry_embOne.continuous
    refine interior_mono ?_ (preimage_interior_subset_interior_preimage hc h)
    intro b hb
    simp only [mem_preimage] at hb ⊢
    rw [gridOnePsi_embOne] at hb
    exact (embOne_mem_gridOneDomain N).1 hb
  depth_le := fun i a ha => by
    have h := gridOne_depth N i.1 i.2 _ ha (-EuclideanSpace.proj 0)
    rw [card_filter_image_coordOne, card_image_coordOne]
    refine h.trans (le_of_eq ?_)
    norm_cast
    congr 1
    exact Finset.filter_congr fun u _ => by simp [coordOne, embOne]
  depth_ge := fun i a ha => by
    have h := gridOne_depth N i.1 i.2 _ ha (EuclideanSpace.proj 0)
    rw [card_filter_image_coordOne, card_image_coordOne]
    refine h.trans (le_of_eq ?_)
    norm_cast
    congr 1
    exact Finset.filter_congr fun u _ => by simp [coordOne, embOne]
  mid := fun i a ha => by
    have h := gridOne_mid N i.1 i.2 _ ha
    rw [card_filter_image_coordOne, card_image_coordOne]
    refine h.trans (le_of_eq ?_)
    congr 2
    ext u
    have e : embOne (2 * coordOne u - a) = (2 : ℝ) • u - embOne a := by
      rw [embOne, sub_smul, mul_smul, ← embOne, embOne_coordOne, embOne]
    simp only [Finset.mem_filter, mem_preimage, e]
  target_depth := fun i a ha => by
    rw [Finset.mem_image] at ha
    obtain ⟨y, hy, rfl⟩ := ha
    have h := gridOne_target_depth N i.1 i.2 y hy
    rw [← embOne_coordOne y] at h
    have hset : embOne '' (embOne ⁻¹' gridOneCore N i.1 i.2)ᶜ = (gridOneCore N i.1 i.2)ᶜ := by
      ext u
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact hb
      · intro hu
        exact ⟨coordOne u, by simpa [embOne_coordOne] using hu, embOne_coordOne u⟩
    rw [← Metric.infDist_image isometry_embOne, hset]
    exact h

theorem card_gridOneInterval_ι : Fintype.card (gridOneInterval N).ι = 2 * (Nat.log 2 N + 1) := by
  change Fintype.card (Fin (Nat.log 2 N + 1) × Bool) = _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

theorem card_gridOneInterval_V : (gridOneInterval N).V.card ≤ 8 := by
  change ((gridOneV N).image coordOne).card ≤ 8
  rw [card_image_coordOne]
  exact card_gridOneV_le N

end GridOneInterval

/-! ### Pieces and exceptional points on one coordinate -/

namespace IntervalDecomposition

variable {P : Finset ℝ} {Ω : Set ℝ} {c₀ R η : ℝ} {M : ℕ}
  (D : IntervalDecomposition P Ω c₀ R η M)

/-- A coordinate item: an interval piece (`inl`) or an exceptional point (`inr`). An exceptional
point `v` is treated as a degenerate piece with points `{0}`, core `{0}` and constant
parametrization `v`. -/
abbrev Item := D.ι ⊕ D.V

/-- The slope of an item's parametrization (`0` for an exceptional point). -/
def qScale : D.Item → ℝ := Sum.elim D.scale fun _ => 0

/-- The intercept of an item's parametrization (the point itself for an exceptional point). -/
def qShift : D.Item → ℝ := Sum.elim D.shift fun v => (v : ℝ)

/-- The parametrization of an item. -/
def qMap (q : D.Item) (a : ℝ) : ℝ := D.qShift q + D.qScale q * a

/-- The points of an item, in its coordinates. -/
def qG : D.Item → Finset ℝ := Sum.elim D.G fun _ => {0}

/-- The targets of an item, in its coordinates. -/
def qS : D.Item → Finset ℝ := Sum.elim D.S fun _ => {0}

/-- The core of an item, in its coordinates. -/
def qCore : D.Item → Set ℝ := Sum.elim D.core fun _ => {0}

/-- The domain of an item. -/
def qDom : D.Item → Set ℝ := Sum.elim D.dom fun v => {(v : ℝ)}

variable {D}

theorem qMap_inr (v : D.V) (a : ℝ) : D.qMap (Sum.inr v) a = v := by
  simp [qMap, qShift, qScale]

theorem qMap_inl (i : D.ι) (a : ℝ) : D.qMap (Sum.inl i) a = D.shift i + D.scale i * a := rfl

theorem qMap_mem_qDom_of_not_isLeft {q : D.Item} (hq : q.isLeft = false) (a : ℝ) :
    D.qMap q a ∈ D.qDom q := by
  rcases q with i | v
  · simp at hq
  · simp [qMap_inr, qDom]

theorem qG_mem {q : D.Item} {a : ℝ} (ha : a ∈ D.qG q) :
    D.qMap q a ∈ P ∧ D.qMap q a ∈ D.qDom q := by
  rcases q with i | v
  · exact D.G_mem i a ha
  · rw [qMap_inr]
    exact ⟨D.V_subset v.2, rfl⟩

theorem qS_subset (q : D.Item) : D.qS q ⊆ D.qG q := by
  rcases q with i | v
  · exact D.S_subset i
  · exact subset_rfl

theorem qCover {x : ℝ} (hx : x ∈ P) : ∃ q : D.Item, ∃ a ∈ D.qS q, D.qMap q a = x := by
  rcases D.cover x hx with h | ⟨i, y, hy, he⟩
  · exact ⟨Sum.inr ⟨x, h⟩, 0, by simp [qS], by rw [qMap_inr]⟩
  · exact ⟨Sum.inl i, y, hy, he⟩

theorem qDisjoint {q q' : D.Item} {a a' : ℝ} (ha : a ∈ D.qS q) (ha' : a' ∈ D.qS q')
    (he : D.qMap q a = D.qMap q' a') : q = q' := by
  rcases q with i | v <;> rcases q' with i' | v'
  · rw [D.S_disjoint i i' a ha a' ha' he]
  · rw [qMap_inr, qMap_inl] at he
    exact absurd (he ▸ v'.2) (D.V_disjoint i a ha)
  · rw [qMap_inr, qMap_inl] at he
    exact absurd (he.symm ▸ v.2) (D.V_disjoint i' a' ha')
  · rw [qMap_inr, qMap_inr] at he
    rw [Subtype.ext he]

open Classical in
theorem qOverlap {x : ℝ} (hx : x ∈ P) :
    (Finset.univ.filter fun q : D.Item => ∃ a ∈ D.qG q, D.qMap q a = x).card ≤ M + 1 := by
  set B := Finset.univ.filter fun i => ∃ y ∈ D.G i, D.shift i + D.scale i * y = x
  set C := Finset.univ.filter fun v : D.V => (v : ℝ) = x
  have hsub : (Finset.univ.filter fun q : D.Item => ∃ a ∈ D.qG q, D.qMap q a = x) ⊆
      B.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ C.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases q with i | v
    · refine Finset.mem_union_left _ (Finset.mem_map.2 ⟨i, ?_, rfl⟩)
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hq
    · obtain ⟨a, -, he⟩ := hq
      rw [qMap_inr] at he
      exact Finset.mem_union_right _ (Finset.mem_map.2 ⟨v, by simpa [C] using he, rfl⟩)
  have hC : C.card ≤ 1 := Finset.card_le_one.2 fun v hv w hw => by
    simp only [C, Finset.mem_filter] at hv hw
    exact Subtype.ext (hv.2.trans hw.2.symm)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_map, Finset.card_map]
  exact add_le_add (D.overlap x hx) hC

theorem qCore_convex (q : D.Item) : Convex ℝ (D.qCore q) := by
  rcases q with i | v
  · exact D.core_convex i
  · exact convex_singleton 0

theorem qCore_compact (q : D.Item) : IsCompact (D.qCore q) := by
  rcases q with i | v
  · exact D.core_compact i
  · exact isCompact_singleton

theorem qCore_subset (q : D.Item) : D.qCore q ⊆ Icc (-R) R := by
  rcases q with i | v
  · exact D.core_subset i
  · rintro a rfl
    exact ⟨by linarith [D.R_nonneg], D.R_nonneg⟩

theorem qCore_subset_interior (q : D.Item) :
    D.qCore q ⊆ interior (D.qMap q ⁻¹' D.qDom q) := by
  rcases q with i | v
  · exact D.core_subset_interior i
  · have : D.qMap (Sum.inr v) ⁻¹' D.qDom (Sum.inr v) = univ := by
      ext a
      simp [qMap_inr, qDom]
    rw [this, interior_univ]
    exact subset_univ _

theorem qDom_convex (q : D.Item) : Convex ℝ (D.qDom q) := by
  rcases q with i | v
  · exact D.dom_convex i
  · exact convex_singleton _

theorem qDom_subset (hPΩ : ↑P ⊆ Ω) (q : D.Item) : D.qDom q ⊆ Ω := by
  rcases q with i | v
  · exact D.dom_subset i
  · rintro a rfl
    exact hPΩ (D.V_subset v.2)

open Classical in
theorem qDepth (hc₀ : c₀ ≤ 1) (q : D.Item) {x : ℝ} (hx : x ∈ D.qCore q) :
    c₀ * (D.qG q).card ≤ (((D.qG q).filter fun y => y ≤ x).card : ℝ) ∧
    c₀ * (D.qG q).card ≤ (((D.qG q).filter fun y => x ≤ y).card : ℝ) ∧
    c₀ * (D.qG q).card ≤ (((D.qG q).filter fun y => 2 * y - x ∈ D.qCore q).card : ℝ) := by
  rcases q with i | v
  · exact ⟨D.depth_le i x hx, D.depth_ge i x hx, D.mid i x hx⟩
  · have hx0 : x = 0 := hx
    subst hx0
    simp only [qG, qCore, Sum.elim_inr]
    refine ⟨?_, ?_, ?_⟩ <;> simp [Finset.filter_singleton, hc₀]

theorem qTarget_depth (i : D.ι) {a : ℝ} (ha : a ∈ D.qS (Sum.inl i)) :
    η < infDist a (D.qCore (Sum.inl i))ᶜ :=
  D.target_depth i a ha

theorem qScale_ne (i : D.ι) : D.qScale (Sum.inl i) ≠ 0 := D.scale_ne i

end IntervalDecomposition

/-! ### Products of interval decompositions -/

section Box

variable {d : ℕ}

/-- The product design `∏ₖ Pₖ ⊆ ℝᵈ`. -/
noncomputable def boxDesign (P : Fin d → Finset ℝ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Fintype.piFinset P).image (WithLp.toLp 2)

/-- The product domain `∏ₖ Ωₖ ⊆ ℝᵈ`. -/
def boxDomain (Ω : Fin d → Set ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ k, z k ∈ Ω k}

theorem mem_boxDesign {P : Fin d → Finset ℝ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ boxDesign P ↔ ∀ k, z k ∈ P k := by
  constructor
  · intro h
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 h
    simpa [Fintype.mem_piFinset] using hg
  · intro h
    exact Finset.mem_image.2 ⟨z.ofLp, Fintype.mem_piFinset.2 h, WithLp.toLp_ofLp 2 z⟩

theorem card_boxDesign (P : Fin d → Finset ℝ) : (boxDesign P).card = ∏ k, (P k).card := by
  rw [boxDesign, Finset.card_image_of_injective _ (WithLp.toLp_injective 2),
    Fintype.card_piFinset]

variable {P : Fin d → Finset ℝ} {Ω : Fin d → Set ℝ} {c₀ R η : ℝ} {M : ℕ}
  (Δ : ∀ k, IntervalDecomposition (P k) (Ω k) c₀ R η M)

/-- A choice of a coordinate item (interval piece or exceptional point) on every coordinate. -/
abbrev BoxItem := ∀ k, (Δ k).Item

open Classical in
/-- The coordinates on which `κ` chooses an interval piece. -/
noncomputable def flatSet (κ : BoxItem Δ) : Finset (Fin d) :=
  Finset.univ.filter fun k => (κ k).isLeft

/-- The increasing enumeration of `flatSet κ`. -/
noncomputable def flatEmb (κ : BoxItem Δ) : Fin (flatSet Δ κ).card ↪o Fin d :=
  (flatSet Δ κ).orderEmbOfFin rfl

/-- The position of a coordinate of `flatSet κ` in its increasing enumeration. -/
noncomputable def flatInv (κ : BoxItem Δ) (k : Fin d) (h : k ∈ flatSet Δ κ) :
    Fin (flatSet Δ κ).card :=
  ((flatSet Δ κ).orderIsoOfFin rfl).symm ⟨k, h⟩

variable {Δ}

theorem mem_flatSet {κ : BoxItem Δ} {k : Fin d} : k ∈ flatSet Δ κ ↔ (κ k).isLeft = true := by
  simp [flatSet]

theorem flatEmb_mem (κ : BoxItem Δ) (j : Fin (flatSet Δ κ).card) :
    flatEmb Δ κ j ∈ flatSet Δ κ :=
  Finset.orderEmbOfFin_mem _ _ _

theorem flatEmb_flatInv (κ : BoxItem Δ) (k : Fin d) (h : k ∈ flatSet Δ κ) :
    flatEmb Δ κ (flatInv Δ κ k h) = k := by
  have := Finset.coe_orderIsoOfFin_apply (flatSet Δ κ) rfl (flatInv Δ κ k h)
  rw [flatInv, OrderIso.apply_symm_apply] at this
  exact this.symm

theorem flatInv_flatEmb (κ : BoxItem Δ) (j : Fin (flatSet Δ κ).card) :
    flatInv Δ κ (flatEmb Δ κ j) (flatEmb_mem κ j) = j := by
  rw [flatInv, OrderIso.symm_apply_eq]
  exact Subtype.ext (Finset.coe_orderIsoOfFin_apply (flatSet Δ κ) rfl j).symm

theorem exists_eq_inl_of_mem_flatSet {κ : BoxItem Δ} {k : Fin d} (h : k ∈ flatSet Δ κ) :
    ∃ i, κ k = Sum.inl i := by
  rw [mem_flatSet] at h
  rcases hk : κ k with i | v
  · exact ⟨i, rfl⟩
  · rw [hk] at h
    simp at h

theorem exists_eq_inr_of_not_mem_flatSet {κ : BoxItem Δ} {k : Fin d} (h : k ∉ flatSet Δ κ) :
    ∃ v, κ k = Sum.inr v := by
  rw [mem_flatSet] at h
  rcases hk : κ k with i | v
  · rw [hk] at h
    simp at h
  · exact ⟨v, rfl⟩

theorem isLeft_eq_false_of_not_mem_flatSet {κ : BoxItem Δ} {k : Fin d} (h : k ∉ flatSet Δ κ) :
    (κ k).isLeft = false := by
  simpa [mem_flatSet] using h

variable (Δ) in
/-- The coordinates in `ℝᵈ` attached to a point `u` of a piece: `u` on the coordinates of
`flatSet κ`, `0` elsewhere. -/
noncomputable def boxLift (κ : BoxItem Δ) (u : EuclideanSpace ℝ (Fin (flatSet Δ κ).card))
    (k : Fin d) : ℝ :=
  if h : k ∈ flatSet Δ κ then u (flatInv Δ κ k h) else 0

theorem boxLift_flatEmb (κ : BoxItem Δ) (u : EuclideanSpace ℝ (Fin (flatSet Δ κ).card))
    (j : Fin (flatSet Δ κ).card) : boxLift Δ κ u (flatEmb Δ κ j) = u j := by
  simp only [boxLift, flatEmb_mem, ↓reduceDIte, flatInv_flatEmb]

theorem boxLift_of_not_mem (κ : BoxItem Δ) (u : EuclideanSpace ℝ (Fin (flatSet Δ κ).card))
    {k : Fin d} (hk : k ∉ flatSet Δ κ) : boxLift Δ κ u k = 0 := by
  simp [boxLift, hk]

variable (Δ) in
/-- The linear part of the parametrization of a product piece. -/
noncomputable def boxLinear (κ : BoxItem Δ) :
    EuclideanSpace ℝ (Fin (flatSet Δ κ).card) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun u := WithLp.toLp 2 fun k => (Δ k).qScale (κ k) * boxLift Δ κ u k
  map_add' u v := by
    ext k
    by_cases h : k ∈ flatSet Δ κ <;> simp [boxLift, h, mul_add]
  map_smul' c u := by
    ext k
    by_cases h : k ∈ flatSet Δ κ
    · simp [boxLift, h]
      ring
    · simp [boxLift, h]

variable (Δ) in
/-- The parametrization of a product piece:
`u ↦ (shift_{κ k} + scale_{κ k} · boxLift(u)ₖ)ₖ`. -/
noncomputable def boxPsi (κ : BoxItem Δ) :
    EuclideanSpace ℝ (Fin (flatSet Δ κ).card) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (boxLinear Δ κ).toAffineMap +
    AffineMap.const ℝ _ (WithLp.toLp 2 fun k => (Δ k).qShift (κ k))

theorem boxPsi_apply (κ : BoxItem Δ) (u : EuclideanSpace ℝ (Fin (flatSet Δ κ).card))
    (k : Fin d) : boxPsi Δ κ u k = (Δ k).qMap (κ k) (boxLift Δ κ u k) := by
  simp only [boxPsi, boxLinear, IntervalDecomposition.qMap, FunLike.coe_add, Pi.add_apply,
    LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, AffineMap.const_apply,
    PiLp.add_apply]
  ring

variable (Δ) in
/-- A product set of a piece: the points `u` with `uⱼ ∈ A_{κ(σ j)}` for every `j`. -/
noncomputable def boxPi (A : ∀ k, (Δ k).Item → Finset ℝ) (κ : BoxItem Δ) :
    Finset (EuclideanSpace ℝ (Fin (flatSet Δ κ).card)) :=
  (Fintype.piFinset fun j => A (flatEmb Δ κ j) (κ (flatEmb Δ κ j))).image (WithLp.toLp 2)

theorem mem_boxPi {A : ∀ k, (Δ k).Item → Finset ℝ} (hA : ∀ k v, A k (Sum.inr v) = {0})
    (κ : BoxItem Δ) (u : EuclideanSpace ℝ (Fin (flatSet Δ κ).card)) :
    u ∈ boxPi Δ A κ ↔ ∀ k, boxLift Δ κ u k ∈ A k (κ k) := by
  constructor
  · intro hu k
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hu
    by_cases hk : k ∈ flatSet Δ κ
    · have := Fintype.mem_piFinset.1 hg (flatInv Δ κ k hk)
      rw [flatEmb_flatInv] at this
      simpa [boxLift, hk] using this
    · obtain ⟨v, hv⟩ := exists_eq_inr_of_not_mem_flatSet hk
      rw [boxLift_of_not_mem _ _ hk, hv, hA]
      exact Finset.mem_singleton_self 0
  · intro h
    refine Finset.mem_image.2 ⟨u.ofLp, Fintype.mem_piFinset.2 fun j => ?_, WithLp.toLp_ofLp 2 u⟩
    have := h (flatEmb Δ κ j)
    rwa [boxLift_flatEmb] at this

theorem card_boxPi (A : ∀ k, (Δ k).Item → Finset ℝ) (κ : BoxItem Δ) :
    (boxPi Δ A κ).card = ∏ j, (A (flatEmb Δ κ j) (κ (flatEmb Δ κ j))).card := by
  rw [boxPi, Finset.card_image_of_injective _ (WithLp.toLp_injective 2), Fintype.card_piFinset]

variable (Δ) in
/-- The core of a product piece: the product of the cores of its interval pieces. -/
def boxCore (κ : BoxItem Δ) : Set (EuclideanSpace ℝ (Fin (flatSet Δ κ).card)) :=
  {u | ∀ j, u j ∈ (Δ (flatEmb Δ κ j)).qCore (κ (flatEmb Δ κ j))}

theorem mem_boxCore (κ : BoxItem Δ) (u : EuclideanSpace ℝ (Fin (flatSet Δ κ).card)) :
    u ∈ boxCore Δ κ ↔ ∀ k, boxLift Δ κ u k ∈ (Δ k).qCore (κ k) := by
  constructor
  · intro hu k
    by_cases hk : k ∈ flatSet Δ κ
    · have := hu (flatInv Δ κ k hk)
      rw [flatEmb_flatInv] at this
      simpa [boxLift, hk] using this
    · obtain ⟨v, hv⟩ := exists_eq_inr_of_not_mem_flatSet hk
      rw [boxLift_of_not_mem _ _ hk, hv]
      rfl
  · intro h j
    have := h (flatEmb Δ κ j)
    rwa [boxLift_flatEmb] at this

variable (Δ) in
/-- The domain of a product piece: the product of the domains of its items. -/
def boxDom (κ : BoxItem Δ) : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ k, z k ∈ (Δ k).qDom (κ k)}

end Box

/-! ### The fields of the product decomposition -/

section BoxFields

variable {d : ℕ} {P : Fin d → Finset ℝ} {Ω : Fin d → Set ℝ} {c₀ R η : ℝ} {M : ℕ}
  {Δ : ∀ k, IntervalDecomposition (P k) (Ω k) c₀ R η M}

theorem boxPsi_injective (κ : BoxItem Δ) : Function.Injective (boxPsi Δ κ) := by
  intro u v h
  ext j
  have hj := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z (flatEmb Δ κ j)) h
  simp only [boxPsi_apply, boxLift_flatEmb] at hj
  obtain ⟨i, hi⟩ := exists_eq_inl_of_mem_flatSet (flatEmb_mem κ j)
  rw [hi, IntervalDecomposition.qMap_inl, IntervalDecomposition.qMap_inl] at hj
  exact mul_left_cancel₀ ((Δ _).scale_ne i) (add_left_cancel hj)

theorem boxDom_subset (hPΩ : ∀ k, ↑(P k) ⊆ Ω k) (κ : BoxItem Δ) :
    boxDom Δ κ ⊆ boxDomain Ω :=
  fun _ hz k => (Δ k).qDom_subset (hPΩ k) (κ k) (hz k)

theorem boxDom_convex (κ : BoxItem Δ) : Convex ℝ (boxDom Δ κ) := by
  intro z hz w hw a b ha hb hab k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact (Δ k).qDom_convex (κ k) (hz k) (hw k) ha hb hab

theorem boxG_mem (κ : BoxItem Δ) : ∀ y ∈ boxPi Δ (fun k => (Δ k).qG) κ,
    boxPsi Δ κ y ∈ boxDesign P ∧ boxPsi Δ κ y ∈ boxDom Δ κ := by
  intro y hy
  rw [mem_boxPi (fun k v => rfl)] at hy
  refine ⟨mem_boxDesign.2 fun k => ?_, fun k => ?_⟩
  · rw [boxPsi_apply]
    exact ((Δ k).qG_mem (hy k)).1
  · rw [boxPsi_apply]
    exact ((Δ k).qG_mem (hy k)).2

theorem boxS_subset (κ : BoxItem Δ) :
    boxPi Δ (fun k => (Δ k).qS) κ ⊆ boxPi Δ (fun k => (Δ k).qG) κ := by
  intro y hy
  rw [mem_boxPi (fun k v => rfl)] at hy ⊢
  exact fun k => (Δ k).qS_subset _ (hy k)

theorem box_cover : ∀ x ∈ boxDesign P, x ∈ boxDesign (fun k => (Δ k).V) ∨
    ∃ κ : BoxItem Δ, (∃ k, (κ k).isLeft = true) ∧
      ∃ y ∈ boxPi Δ (fun k => (Δ k).qS) κ, boxPsi Δ κ y = x := by
  intro x hx
  rw [mem_boxDesign] at hx
  choose q a ha he using fun k => (Δ k).qCover (hx k)
  by_cases hl : ∃ k, (q k).isLeft = true
  · right
    have hlift : ∀ k, boxLift Δ q (WithLp.toLp 2 fun j => a (flatEmb Δ q j)) k = a k := by
      intro k
      by_cases hk : k ∈ flatSet Δ q
      · simp [boxLift, hk, flatEmb_flatInv]
      · obtain ⟨v, hv⟩ := exists_eq_inr_of_not_mem_flatSet hk
        have h := ha k
        rw [hv] at h
        rw [boxLift_of_not_mem _ _ hk]
        exact (Finset.mem_singleton.1 h).symm
    refine ⟨q, hl, WithLp.toLp 2 fun j => a (flatEmb Δ q j), ?_, ?_⟩
    · rw [mem_boxPi (fun k v => rfl)]
      intro k
      rw [hlift]
      exact ha k
    · ext k
      rw [boxPsi_apply, hlift]
      exact he k
  · left
    rw [mem_boxDesign]
    intro k
    push Not at hl
    rcases hq : q k with i | v
    · have := hl k
      rw [hq] at this
      simp at this
    · have h := he k
      rw [hq, IntervalDecomposition.qMap_inr] at h
      rw [← h]
      exact v.2

theorem box_S_disjoint (κ κ' : BoxItem Δ) : ∀ y ∈ boxPi Δ (fun k => (Δ k).qS) κ,
    ∀ y' ∈ boxPi Δ (fun k => (Δ k).qS) κ', boxPsi Δ κ y = boxPsi Δ κ' y' → κ = κ' := by
  intro y hy y' hy' he
  rw [mem_boxPi (fun k v => rfl)] at hy hy'
  funext k
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z k) he
  simp only [boxPsi_apply] at h
  exact (Δ k).qDisjoint (hy k) (hy' k) h

theorem box_V_disjoint (κ : BoxItem Δ) (hκ : ∃ k, (κ k).isLeft = true) :
    ∀ y ∈ boxPi Δ (fun k => (Δ k).qS) κ, boxPsi Δ κ y ∉ boxDesign (fun k => (Δ k).V) := by
  intro y hy hV
  obtain ⟨k, hk⟩ := hκ
  rw [mem_boxPi (fun k v => rfl)] at hy
  have h1 := mem_boxDesign.1 hV k
  rw [boxPsi_apply] at h1
  obtain ⟨i, hi⟩ := exists_eq_inl_of_mem_flatSet (mem_flatSet.2 hk)
  have h2 := hy k
  rw [hi] at h1 h2
  exact (Δ k).V_disjoint i _ h2 h1

variable (Δ) in
/-- The index type of the product pieces: the choices of coordinate items with at least one
interval piece (the choices with none are the exceptional points). -/
def BoxIndex := {κ : BoxItem Δ // ∃ k, (κ k).isLeft = true}

noncomputable instance : Fintype (BoxIndex Δ) := by
  classical
  unfold BoxIndex
  infer_instance

open Classical in
theorem box_overlap : ∀ x ∈ boxDesign P,
    (Finset.univ.filter fun κ : BoxIndex Δ =>
      x ∈ (boxPi Δ (fun k => (Δ k).qG) κ.1).image (boxPsi Δ κ.1)).card ≤ (M + 1) ^ d := by
  intro x hx
  rw [mem_boxDesign] at hx
  set A : ∀ k, Finset (Δ k).Item := fun k =>
    Finset.univ.filter fun q => ∃ a ∈ (Δ k).qG q, (Δ k).qMap q a = x k
  calc _ ≤ (Fintype.piFinset A).card := by
        refine Finset.card_le_card_of_injOn (fun κ => κ.1) (fun κ hκ => ?_)
          Subtype.val_injective.injOn
        simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hκ
        obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hκ
        rw [mem_boxPi (fun k v => rfl)] at hy
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro k
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨_, hy k, ?_⟩
        rw [← boxPsi_apply, he]
    _ = ∏ k, (A k).card := Fintype.card_piFinset _
    _ ≤ ∏ _k : Fin d, (M + 1) := Finset.prod_le_prod fun k _ => (Δ k).qOverlap (hx k)
    _ = (M + 1) ^ d := by simp

theorem boxCore_convex (κ : BoxItem Δ) : Convex ℝ (boxCore Δ κ) := by
  intro u hu v hv a b ha hb hab j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact (Δ _).qCore_convex _ (hu j) (hv j) ha hb hab

theorem boxCore_compact (κ : BoxItem Δ) : IsCompact (boxCore Δ κ) := by
  have : boxCore Δ κ = WithLp.toLp 2 ''
      (univ.pi fun j => (Δ (flatEmb Δ κ j)).qCore (κ (flatEmb Δ κ j))) := by
    ext u
    constructor
    · intro hu
      exact ⟨u.ofLp, fun j _ => hu j, WithLp.toLp_ofLp 2 u⟩
    · rintro ⟨g, hg, rfl⟩ j
      exact hg j (mem_univ j)
  rw [this]
  exact (isCompact_univ_pi fun j => (Δ _).qCore_compact _).image (PiLp.continuous_toLp 2 _)

theorem boxCore_subset_ball (hR : 0 ≤ R) (κ : BoxItem Δ) :
    boxCore Δ κ ⊆ closedBall 0 (d * R) := by
  intro u hu
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hm : (flatSet Δ κ).card ≤ d := (Finset.card_le_univ _).trans (by simp)
  have hsum : ∑ j, ‖u j‖ ^ 2 ≤ ∑ _j : Fin (flatSet Δ κ).card, R ^ 2 :=
    Finset.sum_le_sum fun j _ => by
      have h := (Δ _).qCore_subset _ (hu j)
      rw [Real.norm_eq_abs, sq_abs]
      exact sq_le_sq' h.1 h.2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hdd : ((flatSet Δ κ).card : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (flatSet Δ κ).card ≤ d ^ 2 := hm.trans (by nlinarith)
    exact_mod_cast this
  calc √(∑ j, ‖u j‖ ^ 2) ≤ √((d * R) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg R])
    _ = d * R := Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg d) hR)

theorem boxCore_subset_interior (κ : BoxItem Δ) :
    boxCore Δ κ ⊆ interior (boxPsi Δ κ ⁻¹' boxDom Δ κ) := by
  intro u hu
  rw [mem_interior_iff_mem_nhds]
  set A : ∀ j : Fin (flatSet Δ κ).card, Set ℝ := fun j =>
    (Δ (flatEmb Δ κ j)).qMap (κ (flatEmb Δ κ j)) ⁻¹' (Δ (flatEmb Δ κ j)).qDom (κ (flatEmb Δ κ j))
  have hN : WithLp.ofLp ⁻¹' (univ.pi A) ∈ 𝓝 u :=
    (PiLp.continuous_ofLp 2 _).continuousAt.preimage_mem_nhds
      (set_pi_mem_nhds finite_univ fun j _ =>
        mem_interior_iff_mem_nhds.1 ((Δ _).qCore_subset_interior _ (hu j)))
  refine Filter.mem_of_superset hN fun v hv => ?_
  show ∀ k, boxPsi Δ κ v k ∈ (Δ k).qDom (κ k)
  intro k
  rw [boxPsi_apply]
  by_cases hk : k ∈ flatSet Δ κ
  · have h := hv (flatInv Δ κ k hk) (mem_univ _)
    simp only [A, mem_preimage] at h
    rw [flatEmb_flatInv] at h
    simpa [boxLift, hk] using h
  · exact (Δ k).qMap_mem_qDom_of_not_isLeft (isLeft_eq_false_of_not_mem_flatSet hk) _

private theorem euclidean_eq_sum_single {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    u = ∑ j, u j • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  simp [Pi.single_apply]

/-- Counting in a product piece: if each factor `A_j` has at least `c₀ #A_j` points with
`p_j`, the product has at least `c₀^d #(∏ A_j)` points with `∀ j, p_j`. -/
private theorem card_boxPi_filter_ge (hc₀ : 0 ≤ c₀) (hc₀1 : c₀ ≤ 1) (κ : BoxItem Δ)
    (p : Fin (flatSet Δ κ).card → ℝ → Prop) [∀ j, DecidablePred (p j)]
    (hp : ∀ j, c₀ * ((Δ (flatEmb Δ κ j)).qG (κ (flatEmb Δ κ j))).card ≤
      ((((Δ (flatEmb Δ κ j)).qG (κ (flatEmb Δ κ j))).filter (p j)).card : ℝ)) :
    c₀ ^ d * (boxPi Δ (fun k => (Δ k).qG) κ).card ≤
      (((boxPi Δ (fun k => (Δ k).qG) κ).filter fun y => ∀ j, p j (y j)).card : ℝ) := by
  have hm : (flatSet Δ κ).card ≤ d := (Finset.card_le_univ _).trans (by simp)
  have hcard : ((boxPi Δ (fun k => (Δ k).qG) κ).filter fun y => ∀ j, p j (y j)).card =
      ∏ j, (((Δ (flatEmb Δ κ j)).qG (κ (flatEmb Δ κ j))).filter (p j)).card := by
    have : ((boxPi Δ (fun k => (Δ k).qG) κ).filter fun y => ∀ j, p j (y j)) =
        (Fintype.piFinset fun j =>
          ((Δ (flatEmb Δ κ j)).qG (κ (flatEmb Δ κ j))).filter (p j)).image (WithLp.toLp 2) := by
      ext y
      simp only [boxPi, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨g, hg, rfl⟩, hp⟩
        exact ⟨g, fun j => ⟨hg j, hp j⟩, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨⟨g, fun j => (hg j).1, rfl⟩, fun j => (hg j).2⟩
    rw [this, Finset.card_image_of_injective _ (WithLp.toLp_injective 2), Fintype.card_piFinset]
  calc c₀ ^ d * ((boxPi Δ (fun k => (Δ k).qG) κ).card : ℝ)
      ≤ c₀ ^ (flatSet Δ κ).card * (boxPi Δ (fun k => (Δ k).qG) κ).card :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc₀ hc₀1 hm) (Nat.cast_nonneg _)
    _ = ∏ j, (c₀ * ((Δ (flatEmb Δ κ j)).qG (κ (flatEmb Δ κ j))).card) := by
        rw [card_boxPi, Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ j, ((((Δ (flatEmb Δ κ j)).qG (κ (flatEmb Δ κ j))).filter (p j)).card : ℝ) :=
        Finset.prod_le_prod₀ (fun j _ => mul_nonneg hc₀ (Nat.cast_nonneg _)) fun j _ => hp j
    _ = _ := by rw [hcard, Nat.cast_prod]

theorem box_depth (hc₀ : 0 ≤ c₀) (hc₀1 : c₀ ≤ 1) (κ : BoxItem Δ) :
    ∀ x ∈ boxCore Δ κ, HasHalfspaceDepth (boxPi Δ (fun k => (Δ k).qG) κ)
      (c₀ ^ d * (boxPi Δ (fun k => (Δ k).qG) κ).card) x := by
  intro x hx φ
  set w : Fin (flatSet Δ κ).card → ℝ := fun j => φ (EuclideanSpace.single j 1)
  have hφ : ∀ u : EuclideanSpace ℝ (Fin (flatSet Δ κ).card), φ u = ∑ j, u j * w j := by
    intro u
    conv_lhs => rw [euclidean_eq_sum_single u]
    simp [map_sum, map_smul, w]
  set side : Fin (flatSet Δ κ).card → ℝ → Prop := fun j a => if 0 ≤ w j then x j ≤ a else a ≤ x j
  have hsub : (boxPi Δ (fun k => (Δ k).qG) κ).filter (fun y => ∀ j, side j (y j)) ⊆
      (boxPi Δ (fun k => (Δ k).qG) κ).filter (fun y => φ x ≤ φ y) := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨hy.1, ?_⟩
    rw [hφ x, hφ y, ← sub_nonneg, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j _ => ?_
    have h := hy.2 j
    simp only [side] at h
    split_ifs at h with hw
    · nlinarith
    · push Not at hw
      nlinarith
  refine (card_boxPi_filter_ge hc₀ hc₀1 κ side fun j => ?_).trans ?_
  swap
  · norm_cast
    exact Finset.card_le_card fun y hy => hsub (Finset.mem_filter.2 (Finset.mem_filter.1 hy))
  obtain ⟨h1, h2, -⟩ := (Δ _).qDepth hc₀1 _ (hx j)
  simp only [side]
  split_ifs
  · exact h2
  · exact h1

open Classical in
theorem box_mid (hc₀ : 0 ≤ c₀) (hc₀1 : c₀ ≤ 1) (κ : BoxItem Δ) :
    ∀ x ∈ boxCore Δ κ, c₀ ^ d * ((boxPi Δ (fun k => (Δ k).qG) κ).card : ℝ) ≤
      (((boxPi Δ (fun k => (Δ k).qG) κ).filter fun y => (2 : ℝ) • y - x ∈ boxCore Δ κ).card :
        ℝ) := by
  intro x hx
  refine (card_boxPi_filter_ge hc₀ hc₀1 κ
    (fun j a => 2 * a - x j ∈ (Δ (flatEmb Δ κ j)).qCore (κ (flatEmb Δ κ j)))
    fun j => ((Δ _).qDepth hc₀1 _ (hx j)).2.2).trans ?_
  norm_cast
  refine Finset.card_le_card fun y hy => ?_
  rw [Finset.mem_filter] at hy ⊢
  refine ⟨hy.1, fun j => ?_⟩
  have h := hy.2 j
  simpa [two_smul, two_mul] using h

theorem box_target_depth (κ : BoxItem Δ) (hκ : ∃ k, (κ k).isLeft = true) :
    ∀ y ∈ boxPi Δ (fun k => (Δ k).qS) κ, η < infDist y (boxCore Δ κ)ᶜ := by
  intro y hy
  obtain ⟨k, hk⟩ := hκ
  have hm : 0 < (flatSet Δ κ).card := Finset.card_pos.2 ⟨k, mem_flatSet.2 hk⟩
  rw [mem_boxPi (fun k v => rfl)] at hy
  have hyj : ∀ j, η < infDist (y j) ((Δ (flatEmb Δ κ j)).qCore (κ (flatEmb Δ κ j)))ᶜ := by
    intro j
    obtain ⟨i, hi⟩ := exists_eq_inl_of_mem_flatSet (flatEmb_mem κ j)
    have h := hy (flatEmb Δ κ j)
    rw [boxLift_flatEmb, hi] at h
    rw [hi]
    exact (Δ _).qTarget_depth i h
  set j₀ : Fin (flatSet Δ κ).card := ⟨0, hm⟩
  have hne : (Finset.univ : Finset (Fin (flatSet Δ κ).card)).Nonempty := ⟨j₀, Finset.mem_univ _⟩
  set δ := Finset.univ.inf' hne fun j =>
    infDist (y j) ((Δ (flatEmb Δ κ j)).qCore (κ (flatEmb Δ κ j)))ᶜ
  have hηδ : η < δ := (Finset.lt_inf'_iff hne).2 fun j _ => hyj j
  have hc : ((Δ (flatEmb Δ κ j₀)).qCore (κ (flatEmb Δ κ j₀)))ᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := hyj j₀
    rw [h, infDist_empty] at this
    exact absurd this (not_lt.2 (Δ (flatEmb Δ κ j₀)).η_pos.le)
  obtain ⟨c, hc⟩ := hc
  have hz : WithLp.toLp 2 (Function.update y.ofLp j₀ c) ∈ (boxCore Δ κ)ᶜ := fun h =>
    hc (by simpa using h j₀)
  refine hηδ.trans_le ((le_infDist ⟨_, hz⟩).2 fun z hz => ?_)
  simp only [mem_compl_iff, boxCore, mem_ofPred_eq, not_forall] at hz
  obtain ⟨j, hj⟩ := hz
  calc δ ≤ infDist (y j) ((Δ (flatEmb Δ κ j)).qCore (κ (flatEmb Δ κ j)))ᶜ :=
        Finset.inf'_le _ (Finset.mem_univ j)
    _ ≤ dist (y j) (z j) := infDist_le_dist_of_mem hj
    _ ≤ dist y z := PiLp.dist_apply_le y z j

end BoxFields

/-! ### The product decomposition -/

section BoxDecomposition

variable {d : ℕ} {P : Fin d → Finset ℝ} {Ω : Fin d → Set ℝ} {c₀ R η : ℝ} {M : ℕ}

open Classical in
/-- **The product of interval decompositions** (`FlatDecomposition` of a product design
`∏ₖ Pₖ ⊆ ∏ₖ Ωₖ ⊆ ℝᵈ`). A piece is a choice `κ` of an item (interval piece or exceptional
point) on every coordinate, with at least one interval piece; its dimension is the number `m` of
interval pieces, its points, targets and core are the products of theirs (in the coordinates of
the interval pieces), and the exceptional coordinates are frozen at their points. The choices
with no interval piece are the exceptional points `∏ₖ Vₖ`. The constants are `c₀^d` (half-space
depth by the orthant argument), `d R`, `η` and `(M + 1)^d`. -/
noncomputable def boxDecomposition (Δ : ∀ k, IntervalDecomposition (P k) (Ω k) c₀ R η M)
    (hd : 0 < d) (hc₀ : c₀ ≤ 1) (hPΩ : ∀ k, ↑(P k) ⊆ Ω k) :
    FlatDecomposition (boxDesign P) (boxDomain Ω) d (c₀ ^ d) (d * R) η ((M + 1) ^ d) where
  ι := BoxIndex Δ
  dim := fun κ => (flatSet Δ κ.1).card
  dim_mem := fun κ => ⟨Finset.card_pos.2 (κ.2.elim fun k hk => ⟨k, mem_flatSet.2 hk⟩),
    (Finset.card_le_univ _).trans (by simp)⟩
  ψ := fun κ => boxPsi Δ κ.1
  ψ_injective := fun κ => boxPsi_injective κ.1
  dom := fun κ => boxDom Δ κ.1
  dom_subset := fun κ => boxDom_subset hPΩ κ.1
  dom_convex := fun κ => boxDom_convex κ.1
  G := fun κ => boxPi Δ (fun k => (Δ k).qG) κ.1
  S := fun κ => boxPi Δ (fun k => (Δ k).qS) κ.1
  core := fun κ => boxCore Δ κ.1
  V := boxDesign fun k => (Δ k).V
  c₀_pos := pow_pos (Δ ⟨0, hd⟩).c₀_pos d
  R_nonneg := mul_nonneg (Nat.cast_nonneg d) (Δ ⟨0, hd⟩).R_nonneg
  η_pos := (Δ ⟨0, hd⟩).η_pos
  V_subset := fun z hz => mem_boxDesign.2 fun k => (Δ k).V_subset (mem_boxDesign.1 hz k)
  G_mem := fun κ => boxG_mem κ.1
  S_subset := fun κ => boxS_subset κ.1
  cover := fun x hx => by
    rcases box_cover x hx with h | ⟨κ, hκ, y, hy, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨κ, hκ⟩, y, hy, he⟩
  S_disjoint := fun κ κ' y hy y' hy' he =>
    Subtype.ext (box_S_disjoint κ.1 κ'.1 y hy y' hy' he)
  V_disjoint := fun κ => box_V_disjoint κ.1 κ.2
  overlap := fun x hx => by convert box_overlap (Δ := Δ) x hx
  core_convex := fun κ => boxCore_convex κ.1
  core_compact := fun κ => boxCore_compact κ.1
  core_subset_ball := fun κ => boxCore_subset_ball (Δ ⟨0, hd⟩).R_nonneg κ.1
  core_subset_interior := fun κ => boxCore_subset_interior κ.1
  depth := fun κ => box_depth (Δ ⟨0, hd⟩).c₀_pos.le hc₀ κ.1
  mid := fun κ => box_mid (Δ ⟨0, hd⟩).c₀_pos.le hc₀ κ.1
  target_depth := fun κ => box_target_depth κ.1 κ.2

/-- The number of pieces of the product decomposition is at most
`∏ₖ (#interval pieces of Δₖ + #exceptional points of Δₖ)`. -/
theorem card_boxDecomposition_le (Δ : ∀ k, IntervalDecomposition (P k) (Ω k) c₀ R η M)
    (hd : 0 < d) (hc₀ : c₀ ≤ 1) (hPΩ : ∀ k, ↑(P k) ⊆ Ω k) :
    (boxDecomposition Δ hd hc₀ hPΩ).card ≤ ∏ k, (Fintype.card (Δ k).ι + (Δ k).V.card) := by
  classical
  change Fintype.card (BoxIndex Δ) + (boxDesign fun k => (Δ k).V).card ≤ _
  rw [card_boxDesign]
  have h3 : Fintype.card (BoxItem Δ) = ∏ k, (Fintype.card (Δ k).ι + (Δ k).V.card) := by
    simp [BoxItem, IntervalDecomposition.Item, Fintype.card_pi, Fintype.card_sum]
  have h2 : ∏ k, (Δ k).V.card ≤
      Fintype.card {κ : BoxItem Δ // ¬ ∃ k, (κ k).isLeft = true} := by
    have e : ∏ k, (Δ k).V.card = Fintype.card (∀ k, (Δ k).V) := by simp [Fintype.card_pi]
    rw [e]
    refine Fintype.card_le_of_injective (fun v => ⟨fun k => Sum.inr (v k), by simp⟩) ?_
    intro v w h
    funext k
    exact Sum.inr_injective (congrFun (congrArg Subtype.val h) k)
  have e : Fintype.card (BoxIndex Δ) =
      Fintype.card {κ : BoxItem Δ // ∃ k, (κ k).isLeft = true} :=
    Fintype.card_congr (Equiv.refl _)
  have hle := Fintype.card_subtype_le (fun κ : BoxItem Δ => ∃ k, (κ k).isLeft = true)
  have hc := Fintype.card_subtype_compl (fun κ : BoxItem Δ => ∃ k, (κ k).isLeft = true)
  rw [e]
  omega

end BoxDecomposition

namespace FlatDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {d : ℕ}
  {c₀ R η : ℝ} {M : ℕ}

/-- Transporting a decomposition along an equality of designs does not change its entropy
constant. -/
theorem entropyConst_cast {P P' : Finset E} (h : P = P') (Δ : FlatDecomposition P Ω d c₀ R η M) :
    (h ▸ Δ : FlatDecomposition P' Ω d c₀ R η M).entropyConst = Δ.entropyConst := by
  subst h
  rfl

end FlatDecomposition

/-! ### The grid `{0, 1, …, N}ᵈ` of the cube `[0, N]ᵈ` -/

section GridBox

variable (N d : ℕ)

/-- The grid `{0, 1, …, N}ᵈ ⊆ ℝᵈ`. -/
noncomputable def gridBoxPoints : Finset (EuclideanSpace ℝ (Fin d)) :=
  boxDesign fun _ => gridOnePoints N

/-- The cube `[0, N]ᵈ`. -/
def gridBoxDomain : Set (EuclideanSpace ℝ (Fin d)) := boxDomain fun _ => Icc (0 : ℝ) N

theorem convex_gridBoxDomain : Convex ℝ (gridBoxDomain N d) := by
  intro z hz w hw a b ha hb hab k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact convex_Icc _ _ (hz k) (hw k) ha hb hab

theorem gridOnePoints_subset : ↑(gridOnePoints N) ⊆ Icc (0 : ℝ) N := by
  intro a ha
  obtain ⟨j, hj, rfl⟩ := (mem_gridOnePoints N).1 ha
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast hj⟩

theorem card_gridOnePoints : (gridOnePoints N).card = N + 1 := by
  rw [gridOnePoints, card_image_coordOne, Finset.card_image_of_injective]
  · simp
  · intro i j h
    have := smul_unitVecOne_injective h
    exact Fin.ext (by exact_mod_cast this)

theorem card_gridBoxPoints : (gridBoxPoints N d).card = (N + 1) ^ d := by
  rw [gridBoxPoints, card_boxDesign]
  simp [card_gridOnePoints]

/-- **A flat decomposition of the grid `{0, 1, …, N}ᵈ` of the cube `[0, N]ᵈ`**, for every
`d ≥ 1`: the product of `d` copies of the dyadic decomposition of `{0, 1, …, N}`
(`gridOneInterval`, from `gridOneDecomposition`), with `c₀ = 16⁻ᵈ`, `R = 3d`, `η = 1/4`,
`M = 11ᵈ`, and at most `(2 ⌊log₂ N⌋ + 10)ᵈ` pieces and exceptional points together
(`card_gridBoxDecomposition_le`). -/
noncomputable def gridBoxDecomposition (hd : 0 < d) :
    FlatDecomposition (gridBoxPoints N d) (gridBoxDomain N d) d ((1 / 16) ^ d) (d * 3) (1 / 4)
      ((10 + 1) ^ d) :=
  boxDecomposition (fun _ => gridOneInterval N) hd (by norm_num) fun _ => gridOnePoints_subset N

theorem card_gridBoxDecomposition_le (hd : 0 < d) :
    (gridBoxDecomposition N d hd).card ≤ (2 * Nat.log 2 N + 10) ^ d := by
  refine (card_boxDecomposition_le _ _ _ _).trans ?_
  have h : ∀ k : Fin d, Fintype.card (gridOneInterval N).ι + (gridOneInterval N).V.card ≤
      2 * Nat.log 2 N + 10 := fun _ => by
    rw [card_gridOneInterval_ι]
    have := card_gridOneInterval_V N
    omega
  calc _ ≤ ∏ _k : Fin d, (2 * Nat.log 2 N + 10) := Finset.prod_le_prod fun k _ => h k
    _ = _ := by simp

/-- The constant of the entropy bound (46) for the grid `{0, 1, …, N}ᵈ`:
`(2 ⌊log₂ N⌋ + 10)ᵈ (log((11ᵈ + 1)(N + 1)ᵈ + 1) + flatEntropyConst d 16⁻ᵈ 18(3d + 1) 11ᵈ)`,
of order `(log n)^{d+1}` for `n = (N + 1)ᵈ` and fixed `d`. -/
noncomputable def gridBoxEntropyConst : ℝ :=
  (2 * Nat.log 2 N + 10 : ℝ) ^ d * (Real.log ((11 ^ d + 1) * ((N : ℝ) + 1) ^ d + 1) +
    flatEntropyConst d ((1 / 16) ^ d) (2 * (1 + 2 / (1 / 4)) * (d * 3 + 1)) (11 ^ d))

theorem entropyConst_gridBoxDecomposition_le (hd : 0 < d) :
    (gridBoxDecomposition N d hd).entropyConst ≤ gridBoxEntropyConst N d := by
  unfold FlatDecomposition.entropyConst gridBoxEntropyConst
  rw [card_gridBoxPoints]
  have hcard : ((gridBoxDecomposition N d hd).card : ℝ) ≤ (2 * Nat.log 2 N + 10 : ℝ) ^ d := by
    exact_mod_cast card_gridBoxDecomposition_le N d hd
  have hlog : 0 ≤ Real.log ((11 ^ d + 1) * ((N : ℝ) + 1) ^ d + 1) := by
    refine Real.log_nonneg ?_
    have : 0 ≤ ((11 : ℝ) ^ d + 1) * ((N : ℝ) + 1) ^ d := by positivity
    linarith
  have hnn := add_nonneg hlog (flatEntropyConst_nonneg d ((1 / 16) ^ d)
    (2 * (1 + 2 / (1 / 4)) * (d * 3 + 1)) (11 ^ d))
  push_cast
  exact mul_le_mul_of_nonneg_right hcard hnn

/-- The grid points of the cube: `δℤᵈ ∩ [0, N]ᵈ` with `δ = 1` (display (15) of the paper) is the
grid `{0, 1, …, N}ᵈ`. -/
theorem gridSet_one_inter_gridBoxDomain :
    gridSet d 1 ∩ gridBoxDomain N d = ↑(gridBoxPoints N d) := by
  ext z
  simp only [mem_inter_iff, gridSet, gridBoxDomain, boxDomain, Finset.mem_coe, gridBoxPoints,
    mem_boxDesign, mem_gridOnePoints, mul_one]
  change (∀ i, ∃ k : ℤ, z i = k) ∧ (∀ k, z k ∈ Icc (0 : ℝ) N) ↔ _
  constructor
  · rintro ⟨h1, h2⟩ i
    obtain ⟨k, hk⟩ := h1 i
    have h0 : (0 : ℝ) ≤ k := hk ▸ (h2 i).1
    have hN : (k : ℝ) ≤ N := hk ▸ (h2 i).2
    have hk0 : 0 ≤ k := by exact_mod_cast h0
    refine ⟨k.toNat, ?_, ?_⟩
    · have : k ≤ N := by exact_mod_cast hN
      omega
    · rw [hk]
      exact_mod_cast (Int.toNat_of_nonneg hk0).symm
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩
    · obtain ⟨j, -, hj⟩ := h i
      exact ⟨j, by rw [hj]; norm_cast⟩
    · obtain ⟨j, hj, hj'⟩ := h i
      rw [hj']
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast hj⟩

variable {N d}

/-- A grid design of the cube `[0, N]ᵈ` with `δ = 1` (`IsGridDesign`, Section 2.2 of the paper)
enumerates `{0, 1, …, N}ᵈ`. -/
theorem image_eq_gridBoxPoints_of_isGridDesign {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (gridBoxDomain N d) 1 x) : Finset.univ.image x = gridBoxPoints N d := by
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, image_univ, hx.2,
    gridSet_one_inter_gridBoxDomain]

theorem card_eq_of_isGridDesign_gridBox {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (gridBoxDomain N d) 1 x) : n = (N + 1) ^ d := by
  have h := congrArg Finset.card (image_eq_gridBoxPoints_of_isGridDesign hx)
  rwa [Finset.card_image_of_injective _ hx.1, Finset.card_univ, Fintype.card_fin,
    card_gridBoxPoints] at h

theorem mem_gridBoxDomain_of_isGridDesign {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (gridBoxDomain N d) 1 x) (i : Fin n) : x i ∈ gridBoxDomain N d := by
  have : x i ∈ range x := mem_range_self i
  rw [hx.2] at this
  exact this.2

variable (N d) in
/-- An enumeration of `{0, 1, …, N}ᵈ`. -/
noncomputable def gridBoxEnum : Fin (gridBoxPoints N d).card → EuclideanSpace ℝ (Fin d) :=
  fun i => ((gridBoxPoints N d).equivFin.symm i : EuclideanSpace ℝ (Fin d))

variable (N d) in
theorem isGridDesign_gridBoxEnum : IsGridDesign (gridBoxDomain N d) 1 (gridBoxEnum N d) := by
  refine ⟨fun i j h => (gridBoxPoints N d).equivFin.symm.injective (Subtype.ext h), ?_⟩
  rw [gridSet_one_inter_gridBoxDomain]
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact ((gridBoxPoints N d).equivFin.symm i).2
  · intro hz
    exact ⟨(gridBoxPoints N d).equivFin ⟨z, hz⟩, by simp [gridBoxEnum]⟩

/-- **The entropy bound (46) on the grid `{0, 1, …, N}ᵈ`, with no premise** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2807, display (46), for the cube `Ω = [0, N]ᵈ` and its grid
design with `δ = 1`, `n = (N + 1)ᵈ`): for every `f₀`, every concave (e.g. affine) `a₀` on the
cube with `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏` and every `t > 0`,
`log N(ε, {g ∈ C(Ω) : ℓ_{Pₙ}(g, f₀) ≤ t}, ℓ_{Pₙ}) ≤ A ((t + 𝔏)/ε)^{d/2}` for
`0 < ε ≤ t + 𝔏`, with `A = gridBoxEntropyConst N d ≍ (log n)^{d+1}` (the paper has
`C_d (log n)^F` with `F = d` slabs; the extra logarithm is the count of level vectors in the
allocation). -/
theorem hasLocalEntropy_gridBox (hd : 1 ≤ d) {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (gridBoxDomain N d) 1 x) {f₀ a₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha₀ : ConcaveOn ℝ (gridBoxDomain N d) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {t : ℝ}
    (ht : 0 < t) :
    HasLocalEntropy (convexClass (gridBoxDomain N d)) x f₀ t (t + 𝔏) (gridBoxEntropyConst N d)
      (d / 2) := by
  classical
  have hP := image_eq_gridBoxPoints_of_isGridDesign hx
  have h := (FlatDecomposition.hasLocalEntropyBound_add hx.1
    (hP.symm ▸ gridBoxDecomposition N d hd) hd ha₀ h𝔏 ht)
  rw [FlatDecomposition.entropyConst_cast] at h
  exact h.mono_const (entropyConst_gridBoxDecomposition_le N d hd)

open Real in
/-- **Theorem 3.3 (`d ≥ 5`) on the grid of the cube, with no entropy premise** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2800, display (21), third case; the cube `[0, N]ᵈ` is a polytope
of the form (14) with `F = d` slabs, and `x` its grid design with `δ = 1`, `n = (N + 1)ᵈ`). For
every `f₀` convex on the cube, every concave (e.g. affine) `a₀` with `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏`,
`σ > 0` and every least squares selection over `C([0, N]ᵈ)` (one exists,
`exists_isLSE_selection_convexClass`): with `A = max(1, gridBoxEntropyConst N d)` and
`M' = 2 c_{d/2} σ (A/n)^{2/d}`, `E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 M'² + 8 M' 𝔏 + 16 π² σ²/n`; this is
`≍ σ² ((log n)^{d+1}/n)^{4/d} + 𝔏 σ ((log n)^{d+1}/n)^{2/d}`, the paper's rate with one more
logarithm. The cube `[0, N]ᵈ` with spacing `1` is the paper's `[0, 1]ᵈ` with `δ = 1/N` up to
scaling; the paper's normalization `r_d B_d ⊆ Ω ⊆ B_d` is not imposed (the bound is not uniform
in the shape of `Ω`). -/
theorem fixedDesignRisk_gridBox_le_of_five_le (hd : 5 ≤ d) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign (gridBoxDomain N d) 1 x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀ : f₀ ∈ convexClass (gridBoxDomain N d))
    (ha₀ : ConcaveOn ℝ (gridBoxDomain N d) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {σ : ℝ}
    {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (gridBoxDomain N d)) x Y (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (32 * (2 * entropyRateConst (d / 2) * σ *
          (max 1 (gridBoxEntropyConst N d) / n) ^ (2 / d : ℝ)) ^ 2 +
        8 * (2 * entropyRateConst (d / 2) * σ *
          (max 1 (gridBoxEntropyConst N d) / n) ^ (2 / d : ℝ)) * 𝔏 +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have hn : 0 < n := by rw [card_eq_of_isGridDesign_gridBox hx]; positivity
  exact fixedDesignRisk_convexClass_le_of_localEntropy_add hd hf₀ hlse hσ hn (le_max_left _ _)
    ((empNorm_nonneg x f₀ a₀).trans h𝔏) fun _t ht =>
      (hasLocalEntropy_gridBox (by omega) hx ha₀ h𝔏 ht).mono_const (le_max_right _ _)

open Real in
/-- **Theorem 3.3 (`d ≤ 3`) on the grid of the cube, with no entropy premise** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2800, display (21), first case), in the setting of
`fixedDesignRisk_gridBox_le_of_five_le`: with `A = max(1, gridBoxEntropyConst N d)` and
`c = c'_{d/2} σ √A/√n`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 64 c² + (8 c 𝔏^{d/4})^{4/(2 + d/2)} + 16 π² σ²/n`, the middle term being
`≍ 𝔏^{2d/(d+4)} (σ² (log n)^{d+1}/n)^{4/(d+4)}`. -/
theorem fixedDesignRisk_gridBox_le_of_le_three (hd1 : 1 ≤ d) (hd : d ≤ 3) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign (gridBoxDomain N d) 1 x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀ : f₀ ∈ convexClass (gridBoxDomain N d))
    (ha₀ : ConcaveOn ℝ (gridBoxDomain N d) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {σ : ℝ}
    {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (gridBoxDomain N d)) x Y (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (64 * (entropyRateConstOfLtTwo (d / 2) * σ * √(max 1 (gridBoxEntropyConst N d)) / √n) ^ 2 +
        (8 * (entropyRateConstOfLtTwo (d / 2) * σ * √(max 1 (gridBoxEntropyConst N d)) / √n) *
          𝔏 ^ ((d / 2 : ℝ) / 2)) ^ (4 / (2 + (d / 2 : ℝ))) +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have hn : 0 < n := by rw [card_eq_of_isGridDesign_gridBox hx]; positivity
  have hd' : (d : ℝ) ≤ 3 := by exact_mod_cast hd
  exact fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two (convex_convexClass _) hf₀ hlse hσ hn
    (le_max_left _ _) (by positivity) (by linarith) ((empNorm_nonneg x f₀ a₀).trans h𝔏)
    fun _t ht => (hasLocalEntropy_gridBox hd1 hx ha₀ h𝔏 ht).mono_const (le_max_right _ _)

open Real in
/-- **Theorem 3.3 (`d = 4`) on the grid of the cube, with no entropy premise** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2800, display (21), second case), in the setting of
`fixedDesignRisk_gridBox_le_of_five_le`: with `A = max(1, gridBoxEntropyConst N 4)` and
`M' = σ (6√A + 9√(2A)(⌊log₂ n⌋ + 1) + 1)/√n`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 M'² + 8 M' 𝔏 + 16 π² σ²/n`. With `A ≍ (log n)⁵` the `𝔏` term is
`≍ σ 𝔏 (log n)^{7/2}/√n`, against the paper's `σ 𝔏 (log n)³/√n` (`F = 4`): an extra `√(log n)`. -/
theorem fixedDesignRisk_gridBox_le_four {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 4)} (hx : IsGridDesign (gridBoxDomain N 4) 1 x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin 4) → ℝ} (hf₀ : f₀ ∈ convexClass (gridBoxDomain N 4))
    (ha₀ : ConcaveOn ℝ (gridBoxDomain N 4) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {σ : ℝ}
    {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 4) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (gridBoxDomain N 4)) x Y (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (32 * (σ * (6 * √(max 1 (gridBoxEntropyConst N 4)) +
          9 * √(2 * max 1 (gridBoxEntropyConst N 4)) * (Nat.log 2 n + 1) + 1) / √n) ^ 2 +
        8 * (σ * (6 * √(max 1 (gridBoxEntropyConst N 4)) +
          9 * √(2 * max 1 (gridBoxEntropyConst N 4)) * (Nat.log 2 n + 1) + 1) / √n) * 𝔏 +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have hn : 0 < n := by rw [card_eq_of_isGridDesign_gridBox hx]; positivity
  have h2 : ((4 : ℕ) / 2 : ℝ) = 2 := by norm_num
  exact fixedDesignRisk_le_of_hasLocalEntropy_two ((convex_convexClass _).starConvex hf₀) hlse
    hσ hn (le_max_left _ _) ((empNorm_nonneg x f₀ a₀).trans h𝔏) fun _t ht => by
      have h := (hasLocalEntropy_gridBox (by norm_num) hx ha₀ h𝔏 ht).mono_const
        (le_max_right 1 (gridBoxEntropyConst N 4))
      rwa [h2] at h

/-- **Existence of a least squares selection on the grid of the cube** (every `d`): for a grid
design of `[0, N]ᵈ` with `δ = 1`, some `est` has `est Y` a least squares estimator over
`C([0, N]ᵈ)` for every `Y`. This is the hypothesis `hlse` of the risk bounds above. -/
theorem exists_isLSE_selection_gridBox {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (gridBoxDomain N d) 1 x) :
    ∃ est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
      ∀ Y, IsLSE (convexClass (gridBoxDomain N d)) x Y (est Y) :=
  exists_isLSE_selection_convexClass (convex_gridBoxDomain N d)
    (mem_gridBoxDomain_of_isGridDesign hx)

/-- **Non-vacuity**: on the grid `{0, …, 10}⁵` of the cube `[0, 10]⁵` (`n = 11⁵`), for the true
function `f₀ = 0` and `a₀ = 0` (`𝔏 = 0`), some least squares selection exists and obeys the bound
of `fixedDesignRisk_gridBox_le_of_five_le`. -/
example (σ : ℝ) (hσ : 0 < σ) :
    ∃ est : (Fin (gridBoxPoints 10 5).card → ℝ) → EuclideanSpace ℝ (Fin 5) → ℝ,
      (∀ Y, IsLSE (convexClass (gridBoxDomain 10 5)) (gridBoxEnum 10 5) Y (est Y)) ∧
      fixedDesignRisk (gridBoxEnum 10 5) σ est 0 ≤ ENNReal.ofReal
        (32 * (2 * entropyRateConst ((5 : ℕ) / 2) * σ *
            (max 1 (gridBoxEntropyConst 10 5) / (gridBoxPoints 10 5).card) ^
              (2 / (5 : ℕ) : ℝ)) ^ 2 +
          8 * (2 * entropyRateConst ((5 : ℕ) / 2) * σ *
            (max 1 (gridBoxEntropyConst 10 5) / (gridBoxPoints 10 5).card) ^
              (2 / (5 : ℕ) : ℝ)) * 0 +
          16 * Real.pi ^ 2 * σ ^ 2 / (gridBoxPoints 10 5).card) := by
  obtain ⟨est, hest⟩ := exists_isLSE_selection_gridBox (isGridDesign_gridBoxEnum 10 5)
  exact ⟨est, hest, fixedDesignRisk_gridBox_le_of_five_le le_rfl (isGridDesign_gridBoxEnum 10 5)
    (convexOn_const 0 (convex_gridBoxDomain 10 5)) (concaveOn_const 0 (convex_gridBoxDomain 10 5))
    (by show empNorm _ 0 0 ≤ 0; rw [empNorm_self]) hest hσ⟩

/-- **Non-vacuity** of `fixedDesignRisk_gridBox_le_of_le_three`: on the grid `{0, …, 10}²` of
`[0, 10]²`, with `f₀ = 0`, `a₀ = 0` and `𝔏 = 0`. -/
example (σ : ℝ) (hσ : 0 < σ) :
    ∃ est : (Fin (gridBoxPoints 10 2).card → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ Y, IsLSE (convexClass (gridBoxDomain 10 2)) (gridBoxEnum 10 2) Y (est Y)) ∧
      fixedDesignRisk (gridBoxEnum 10 2) σ est 0 ≤ ENNReal.ofReal
        (64 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
            √(max 1 (gridBoxEntropyConst 10 2)) / √((gridBoxPoints 10 2).card : ℝ)) ^ 2 +
          (8 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
            √(max 1 (gridBoxEntropyConst 10 2)) / √((gridBoxPoints 10 2).card : ℝ)) *
            (0 : ℝ) ^ (((2 : ℕ) / 2 : ℝ) / 2)) ^ (4 / (2 + ((2 : ℕ) / 2 : ℝ))) +
          16 * Real.pi ^ 2 * σ ^ 2 / (gridBoxPoints 10 2).card) := by
  obtain ⟨est, hest⟩ := exists_isLSE_selection_gridBox (isGridDesign_gridBoxEnum 10 2)
  exact ⟨est, hest, fixedDesignRisk_gridBox_le_of_le_three (by norm_num) (by norm_num)
    (isGridDesign_gridBoxEnum 10 2) (convexOn_const 0 (convex_gridBoxDomain 10 2))
    (concaveOn_const 0 (convex_gridBoxDomain 10 2))
    (by show empNorm _ 0 0 ≤ 0; rw [empNorm_self]) hest hσ⟩

/-- **Non-vacuity** of `fixedDesignRisk_gridBox_le_four`: on the grid `{0, …, 10}⁴` of
`[0, 10]⁴`, with `f₀ = 0`, `a₀ = 0` and `𝔏 = 0`. -/
example (σ : ℝ) (hσ : 0 < σ) :
    ∃ est : (Fin (gridBoxPoints 10 4).card → ℝ) → EuclideanSpace ℝ (Fin 4) → ℝ,
      (∀ Y, IsLSE (convexClass (gridBoxDomain 10 4)) (gridBoxEnum 10 4) Y (est Y)) ∧
      fixedDesignRisk (gridBoxEnum 10 4) σ est 0 ≤ ENNReal.ofReal
        (32 * (σ * (6 * √(max 1 (gridBoxEntropyConst 10 4)) +
            9 * √(2 * max 1 (gridBoxEntropyConst 10 4)) *
              (Nat.log 2 (gridBoxPoints 10 4).card + 1) + 1) /
            √((gridBoxPoints 10 4).card : ℝ)) ^ 2 +
          8 * (σ * (6 * √(max 1 (gridBoxEntropyConst 10 4)) +
            9 * √(2 * max 1 (gridBoxEntropyConst 10 4)) *
              (Nat.log 2 (gridBoxPoints 10 4).card + 1) + 1) /
            √((gridBoxPoints 10 4).card : ℝ)) * 0 +
          16 * Real.pi ^ 2 * σ ^ 2 / (gridBoxPoints 10 4).card) := by
  obtain ⟨est, hest⟩ := exists_isLSE_selection_gridBox (isGridDesign_gridBoxEnum 10 4)
  exact ⟨est, hest, fixedDesignRisk_gridBox_le_four (isGridDesign_gridBoxEnum 10 4)
    (convexOn_const 0 (convex_gridBoxDomain 10 4)) (concaveOn_const 0 (convex_gridBoxDomain 10 4))
    (by show empNorm _ 0 0 ≤ 0; rw [empNorm_self]) hest hσ⟩

end GridBox

end EmpiricalProcess.ConvexRegression
