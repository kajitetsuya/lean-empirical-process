/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.ConvexRegression.RectGrid

/-!
# Kur, Gao, Guntuboyina and Sen (2024): grids of lattice parallelepipeds

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815: the entropy bound (46)
(p. 2807) and Theorem 3.3 (p. 2800, display (21)) for the grid design `δℤᵈ ∩ Ω` of Section 2.2
(display (15)) when `Ω` is a **lattice parallelepiped** `T(∏ₖ [0, Nₖ])`, `T` an affine
equivalence of `ℝᵈ` carrying `ℤᵈ` onto `δℤᵈ`, for instance `z ↦ δ(Bz + p)` with `B` an integer
matrix with integer inverse and `p ∈ ℤᵈ`. Such an `Ω` is a polytope of the form (14) with
`F = d` slabs whose normals (the rows of `B⁻¹`) are integer vectors; its facets are oblique
unless `B` is a signed permutation matrix. This extends the axis-parallel boxes of
`ConvexRegression/RectGrid.lean` to a class of polytopes with oblique rational facets.

The fixed-design risk depends on the design and the class only through the values at the design
points, and convexity is invariant under affine equivalences; at the level of the
decompositions used for Theorem 4.11 on all of `Ω` (`FlatDecomposition`,
`ConvexRegression/Boundary.lean`) this is `FlatDecomposition.mapAffineEquiv`: a decomposition of
`P ⊆ Ω` transports to one of `T(P) ⊆ T(Ω)` with the same constants and number of pieces, since
the point sets and cores of the pieces live in the coordinates of the pieces.

## Main results

* `FlatDecomposition.mapAffineEquiv`, `card_mapAffineEquiv`, `entropyConst_mapAffineEquiv`:
  transport of a decomposition along an affine equivalence.
* `IsGridEquiv T δ` (`T` carries `ℤᵈ` onto `δℤᵈ`), `IsGridEquiv.isGridDesign_symm`,
  `IsGridEquiv.isGridDesign_map`; `latticeAffineEquiv` and `isGridEquiv_latticeAffineEquiv`:
  the maps `z ↦ δ(Bz + p)` with `BC = 1` over `ℤ` are such equivalences.
* `parallelepipedDecomposition`, `card_parallelepipedDecomposition_le`: a flat decomposition of
  the grid of `T(∏ₖ [0, Nₖ])` with at most `∏ₖ (2 ⌊log₂ Nₖ⌋ + 10)` pieces.
* `isSlabDomain_parallelepipedDomain`: `T(∏ₖ [0, Nₖ])` is of the form (14) with `F = d`, for
  every affine equivalence `T`.
* `hasLocalEntropy_parallelepiped`: **(46) on the grid of a lattice parallelepiped**, every
  `d ≥ 1`, with `A = rectGridEntropyConst N`.
* `fixedDesignRisk_parallelepiped_le_of_five_le`, `fixedDesignRisk_parallelepiped_le_of_le_three`,
  `fixedDesignRisk_parallelepiped_le_four`: **Theorem 3.3 on the grid of a lattice
  parallelepiped** (all three cases of (21)), for every least squares selection over `C(Ω)`,
  with no entropy premise; `exists_isLSE_selection_parallelepiped`: such a selection exists.
* Non-vacuity: the oblique parallelogram `shearEquiv([0, 3] × [0, 5])` (the shear
  `z ↦ (z₀ + z₁, z₁)/10`, `δ = 1/10`, `n = 24`), with its slab representation, a least squares
  selection and the risk bound.

## Deviations

* The constant `A = rectGridEntropyConst N ≍ (∏ₖ log(Nₖ + 2)) log n` depends only on the side
  lengths `Nₖ`, not on `T` or `δ`: the bounds are uniform over all lattice parallelepipeds with
  the same `N`, however skewed. As for boxes, `A` is at most `(log n)^{d+1}` up to constants,
  one logarithm more than the paper's `C_d (log n)^F` with `F = d`.
* The normalization (3) `r_d B_d ⊆ Ω ⊆ B_d` is not imposed (it plays no role here), and `δ` is
  arbitrary (the paper's standing assumption `δ ≤ κ_d` is not needed).

## Treated in `ConvexRegression/BoxCover.lean`

* Lattice parallelepipeds whose edge vectors span a proper sublattice of `ℤᵈ` (`|det B| > 1`),
  whose grids are unions of at most `|det B|` translated box grids, and lattice triangles in
  `d = 2`.

## Not covered

* Simplices in `d ≥ 3` and other polytopes with rational normals; polytopes with irrational
  facet normals (see `exists_finset_int_of_mem_slab` in `ConvexRegression/Boundary.lean`). The
  paper's Lemmas C.2, C.4 and C.7 for general polytopes are not formalized.
* Hence the statements `RiskUpperBoundAffine`, `RiskLowerBoundAffine`,
  `RiskUpperBoundPiecewiseAffine` of `ConvexRegression/Basic.lean` are not derived: they quantify
  over all normalized polytopes of the form (14) with constants uniform in the shape, and Theorem
  3.3 has the factor `(log n)^F` where the decomposition route gives `(log n)^{F+1}` in `A` even for
  boxes. Theorem 3.5 and the lower bound (25) on these grids are available through
  `FlatDecomposition.fixedDesignRisk_le_of_eqOn_concaveOn` and
  `FlatDecomposition.ofReal_le_fixedDesignRisk` applied to `parallelepipedDecomposition`, with the
  premise stated on its piece domains; they are not restated here.
* The Gao–Wellner bracketing bound (`ConvexPolytopeBracketingBound`) is not discharged.
-/

namespace EmpiricalProcess.ConvexRegression

open Set Metric Filter Topology

/-! ### Transport of a decomposition along an affine equivalence -/

namespace FlatDecomposition

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {P : Finset E} {Ω : Set E} {d : ℕ} {c₀ R η : ℝ} {M : ℕ}

open Classical in
/-- **Transport of a flat decomposition along an affine equivalence** `T : E ≃ᵃ[ℝ] E'`: the
pieces are reparametrized by `T ∘ ψᵢ`, the domains and exceptional points are mapped by `T`,
and the point sets, cores and all constants are unchanged (they live in the coordinates of the
pieces). -/
noncomputable def mapAffineEquiv (Δ : FlatDecomposition P Ω d c₀ R η M) (T : E ≃ᵃ[ℝ] E') :
    FlatDecomposition (P.map T.toEquiv.toEmbedding) (T '' Ω) d c₀ R η M where
  ι := Δ.ι
  dim := Δ.dim
  dim_mem := Δ.dim_mem
  ψ i := (T : E →ᵃ[ℝ] E').comp (Δ.ψ i)
  ψ_injective i := T.injective.comp (Δ.ψ_injective i)
  dom i := T '' Δ.dom i
  dom_subset i := image_mono (Δ.dom_subset i)
  dom_convex i := (Δ.dom_convex i).affine_image (T : E →ᵃ[ℝ] E')
  G := Δ.G
  S := Δ.S
  core := Δ.core
  V := Δ.V.map T.toEquiv.toEmbedding
  c₀_pos := Δ.c₀_pos
  R_nonneg := Δ.R_nonneg
  η_pos := Δ.η_pos
  V_subset := Finset.map_subset_map.2 Δ.V_subset
  G_mem i y hy := ⟨Finset.mem_map_of_mem _ (Δ.G_mem i y hy).1,
    mem_image_of_mem _ (Δ.G_mem i y hy).2⟩
  S_subset := Δ.S_subset
  cover x hx := by
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
    rcases Δ.cover x' hx' with h | ⟨i, y, hy, hyx⟩
    · exact Or.inl (Finset.mem_map_of_mem _ h)
    · refine Or.inr ⟨i, y, hy, ?_⟩
      simp [hyx]
  S_disjoint i j y hy y' hy' h := Δ.S_disjoint i j y hy y' hy' (T.injective (by simpa using h))
  V_disjoint i y hy h := by
    obtain ⟨v, hv, hvy⟩ := Finset.mem_map.1 h
    have : v = Δ.ψ i y := T.injective (by simpa using hvy)
    exact Δ.V_disjoint i y hy (this ▸ hv)
  overlap x hx := by
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
    refine le_of_eq_of_le (congrArg Finset.card (Finset.filter_congr fun i _ => ?_))
      (Δ.overlap x' hx')
    simp only [Finset.mem_image, AffineMap.coe_comp, Function.comp_apply,
      AffineEquiv.coe_toAffineMap, Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv]
    exact exists_congr fun y => and_congr_right fun _ => T.injective.eq_iff
  core_convex := Δ.core_convex
  core_compact := Δ.core_compact
  core_subset_ball := Δ.core_subset_ball
  core_subset_interior i := by
    have h : ((T : E →ᵃ[ℝ] E').comp (Δ.ψ i)) ⁻¹' (T '' Δ.dom i) = Δ.ψ i ⁻¹' Δ.dom i := by
      ext y
      simp [T.injective.mem_set_image]
    rw [h]
    exact Δ.core_subset_interior i
  depth := Δ.depth
  mid := Δ.mid
  target_depth := Δ.target_depth

theorem card_mapAffineEquiv (Δ : FlatDecomposition P Ω d c₀ R η M) (T : E ≃ᵃ[ℝ] E') :
    (Δ.mapAffineEquiv T).card = Δ.card := by
  simp only [card, mapAffineEquiv, Finset.card_map]
  exact congrArg (· + Δ.V.card) (Fintype.card_congr (Equiv.refl _))

theorem entropyConst_mapAffineEquiv (Δ : FlatDecomposition P Ω d c₀ R η M) (T : E ≃ᵃ[ℝ] E') :
    (Δ.mapAffineEquiv T).entropyConst = Δ.entropyConst := by
  simp only [entropyConst, card_mapAffineEquiv, Finset.card_map]

end FlatDecomposition

/-! ### Affine equivalences carrying the integer lattice onto a grid -/

section GridEquiv

variable {d : ℕ}

/-- `T` carries the integer lattice `ℤᵈ` onto the grid `δℤᵈ` of display (15) (p. 2798):
`T z ∈ δℤᵈ` exactly when `z ∈ ℤᵈ`. -/
def IsGridEquiv (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) (δ : ℝ) : Prop :=
  ∀ z, T z ∈ gridSet d δ ↔ z ∈ gridSet d 1

variable {T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)} {δ : ℝ}

theorem IsGridEquiv.gridSet_inter_image (hT : IsGridEquiv T δ)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    gridSet d δ ∩ T '' A = T '' (gridSet d 1 ∩ A) := by
  ext w
  constructor
  · rintro ⟨hw, z, hz, rfl⟩
    exact ⟨z, ⟨(hT z).1 hw, hz⟩, rfl⟩
  · rintro ⟨z, ⟨hz1, hz⟩, rfl⟩
    exact ⟨(hT z).2 hz1, z, hz, rfl⟩

/-- A grid design of `T(A)` with spacing `δ`, pulled back by `T`, is a grid design of `A` with
spacing `1`. -/
theorem IsGridEquiv.isGridDesign_symm (hT : IsGridEquiv T δ) {A : Set (EuclideanSpace ℝ (Fin d))}
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign (T '' A) δ x) :
    IsGridDesign A 1 fun i => T.symm (x i) := by
  refine ⟨fun i j h => hx.1 (T.symm.injective h), ?_⟩
  rw [show range (fun i => T.symm (x i)) = T.symm '' range x from range_comp _ _, hx.2,
    hT.gridSet_inter_image, image_image]
  simp

/-- A grid design of `A` with spacing `1`, pushed forward by `T`, is a grid design of `T(A)`
with spacing `δ`. -/
theorem IsGridEquiv.isGridDesign_map (hT : IsGridEquiv T δ) {A : Set (EuclideanSpace ℝ (Fin d))}
    {n : ℕ} {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : IsGridDesign A 1 y) :
    IsGridDesign (T '' A) δ fun i => T (y i) := by
  refine ⟨fun i j h => hy.1 (T.injective h), ?_⟩
  rw [show range (fun i => T (y i)) = T '' range y from range_comp _ _, hy.2,
    hT.gridSet_inter_image]

/-- The linear map `z ↦ Bz` of an integer matrix `B` on `ℝᵈ`: Mathlib's `Matrix.toEuclideanLin`
of `B` cast to `ℝ`. -/
noncomputable def intMatrixLinearMap (B : Matrix (Fin d) (Fin d) ℤ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanLin (B.map (Int.cast : ℤ → ℝ))

theorem intMatrixLinearMap_apply (B : Matrix (Fin d) (Fin d) ℤ) (z : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : intMatrixLinearMap B z i = ∑ j, (B i j : ℝ) * z j := by
  simp [intMatrixLinearMap, Matrix.mulVec, dotProduct]

theorem intMatrixLinearMap_comp {B C : Matrix (Fin d) (Fin d) ℤ} (hBC : B * C = 1) :
    (intMatrixLinearMap B).comp (intMatrixLinearMap C) = LinearMap.id := by
  have key : ∀ i k, ∑ j, (B i j : ℝ) * C j k = if i = k then 1 else 0 := by
    intro i k
    have h := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hBC i) k)
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    push_cast at h
    by_cases hik : i = k
    · simpa [hik] using h
    · simpa [hik] using h
  ext z i
  simp only [LinearMap.comp_apply, intMatrixLinearMap_apply, LinearMap.id_apply,
    Finset.mul_sum]
  calc ∑ j, ∑ k, (B i j : ℝ) * ((C j k : ℝ) * z k)
      = ∑ k, (∑ j, (B i j : ℝ) * C j k) * z k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = z i := by simp [key]

theorem intMatrixLinearMap_mem_gridSet_one (B : Matrix (Fin d) (Fin d) ℤ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ gridSet d 1) :
    intMatrixLinearMap B z ∈ gridSet d 1 := by
  choose k hk using hz
  intro i
  refine ⟨∑ j, B i j * k j, ?_⟩
  rw [intMatrixLinearMap_apply]
  push_cast
  simp only [mul_one] at hk ⊢
  exact Finset.sum_congr rfl fun j _ => by rw [hk j]

/-- The linear equivalence `z ↦ Bz` of a unimodular integer matrix `B` with integer inverse
`C` (`BC = 1`). -/
noncomputable def intMatrixLinearEquiv {B C : Matrix (Fin d) (Fin d) ℤ} (hBC : B * C = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.ofLinearMap (intMatrixLinearMap B) (intMatrixLinearMap C)
    (intMatrixLinearMap_comp hBC) (intMatrixLinearMap_comp (mul_eq_one_comm.1 hBC))

/-- **The lattice affine equivalence** `z ↦ δ (Bz + p)` of a unimodular integer matrix `B`
(with integer inverse `C`, `BC = 1`), an integer vector `p` and a spacing `δ ≠ 0`. -/
noncomputable def latticeAffineEquiv {B C : Matrix (Fin d) (Fin d) ℤ} (hBC : B * C = 1)
    (p : Fin d → ℤ) {δ : ℝ} (hδ : δ ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((intMatrixLinearEquiv hBC).trans (LinearEquiv.smulOfNeZero ℝ _ δ hδ)).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ _ (δ • WithLp.toLp 2 fun i => (p i : ℝ)))

theorem latticeAffineEquiv_apply {B C : Matrix (Fin d) (Fin d) ℤ} (hBC : B * C = 1)
    (p : Fin d → ℤ) {δ : ℝ} (hδ : δ ≠ 0) (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    latticeAffineEquiv hBC p hδ z i = δ * (∑ j, (B i j : ℝ) * z j + p i) := by
  simp [latticeAffineEquiv, intMatrixLinearEquiv, intMatrixLinearMap_apply, mul_add, add_comm]

/-- A lattice affine equivalence carries `ℤᵈ` onto `δℤᵈ`. -/
theorem isGridEquiv_latticeAffineEquiv {B C : Matrix (Fin d) (Fin d) ℤ} (hBC : B * C = 1)
    (p : Fin d → ℤ) {δ : ℝ} (hδ : δ ≠ 0) : IsGridEquiv (latticeAffineEquiv hBC p hδ) δ := by
  intro z
  constructor
  · intro h
    have hw : intMatrixLinearMap B z ∈ gridSet d 1 := by
      intro i
      obtain ⟨k, hk⟩ := h i
      rw [latticeAffineEquiv_apply] at hk
      refine ⟨k - p i, ?_⟩
      rw [intMatrixLinearMap_apply]
      push_cast
      have := mul_left_cancel₀ hδ (hk.trans (mul_comm _ _))
      linarith
    have hz : intMatrixLinearMap C (intMatrixLinearMap B z) = z := by
      rw [← LinearMap.comp_apply, intMatrixLinearMap_comp (mul_eq_one_comm.1 hBC),
        LinearMap.id_apply]
    rw [← hz]
    exact intMatrixLinearMap_mem_gridSet_one C hw
  · intro hz i
    obtain ⟨m, hm⟩ := intMatrixLinearMap_mem_gridSet_one B hz i
    refine ⟨m + p i, ?_⟩
    rw [latticeAffineEquiv_apply, ← intMatrixLinearMap_apply, hm]
    push_cast
    ring

end GridEquiv

/-! ### The grid of a parallelepiped -/

section Parallelepiped

variable {d : ℕ} (N : Fin d → ℕ) (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))

/-- The parallelepiped `T(∏ₖ [0, Nₖ])`. -/
def parallelepipedDomain : Set (EuclideanSpace ℝ (Fin d)) := T '' rectGridDomain N

/-- The points `T(∏ₖ {0, 1, …, Nₖ})`. -/
noncomputable def parallelepipedPoints : Finset (EuclideanSpace ℝ (Fin d)) :=
  (rectGridPoints N).map T.toEquiv.toEmbedding

theorem convex_parallelepipedDomain : Convex ℝ (parallelepipedDomain N T) :=
  (convex_rectGridDomain N).affine_image T.toAffineMap

theorem card_parallelepipedPoints : (parallelepipedPoints N T).card = ∏ k, (N k + 1) := by
  rw [parallelepipedPoints, Finset.card_map, card_rectGridPoints]

/-- **A flat decomposition of the grid of a parallelepiped**: the decomposition
`rectGridDecomposition` of `∏ₖ {0, 1, …, Nₖ}`, transported by `T`, with the same constants
`c₀ = 16⁻ᵈ`, `R = 3d`, `η = 1/4`, `M = 11ᵈ` and the same number of pieces. -/
noncomputable def parallelepipedDecomposition (hd : 0 < d) :
    FlatDecomposition (parallelepipedPoints N T) (parallelepipedDomain N T) d ((1 / 16) ^ d)
      (d * 3) (1 / 4) ((10 + 1) ^ d) :=
  (rectGridDecomposition N hd).mapAffineEquiv T

theorem card_parallelepipedDecomposition_le (hd : 0 < d) :
    (parallelepipedDecomposition N T hd).card ≤ ∏ k, (2 * Nat.log 2 (N k) + 10) := by
  exact le_of_eq_of_le (FlatDecomposition.card_mapAffineEquiv _ T)
    (card_rectGridDecomposition_le N hd)

theorem entropyConst_parallelepipedDecomposition_le (hd : 0 < d) :
    (parallelepipedDecomposition N T hd).entropyConst ≤ rectGridEntropyConst N := by
  exact le_of_eq_of_le (FlatDecomposition.entropyConst_mapAffineEquiv _ T)
    (entropyConst_rectGridDecomposition_le N hd)

variable {N T} {δ : ℝ}

/-- If `T` carries `ℤᵈ` onto `δℤᵈ`, a grid design of the parallelepiped `T(∏ₖ [0, Nₖ])` with
spacing `δ` enumerates `T(∏ₖ {0, 1, …, Nₖ})`. -/
theorem image_eq_parallelepipedPoints_of_isGridDesign (hT : IsGridEquiv T δ) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign (parallelepipedDomain N T) δ x) :
    Finset.univ.image x = parallelepipedPoints N T := by
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, image_univ, hx.2,
    parallelepipedDomain, hT.gridSet_inter_image, gridSet_one_inter_rectGridDomain,
    parallelepipedPoints, Finset.coe_map]
  rfl

theorem card_eq_of_isGridDesign_parallelepiped (hT : IsGridEquiv T δ) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign (parallelepipedDomain N T) δ x) :
    n = ∏ k, (N k + 1) := by
  have h := congrArg Finset.card (image_eq_parallelepipedPoints_of_isGridDesign hT hx)
  rwa [Finset.card_image_of_injective _ hx.1, Finset.card_univ, Fintype.card_fin,
    card_parallelepipedPoints] at h

theorem pos_of_isGridDesign_parallelepiped (hT : IsGridEquiv T δ) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign (parallelepipedDomain N T) δ x) :
    0 < n := by
  rw [card_eq_of_isGridDesign_parallelepiped hT hx]
  exact Finset.prod_pos fun k _ => Nat.succ_pos _

theorem mem_parallelepipedDomain_of_isGridDesign {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (parallelepipedDomain N T) δ x) (i : Fin n) :
    x i ∈ parallelepipedDomain N T := by
  have : x i ∈ range x := mem_range_self i
  rw [hx.2] at this
  exact this.2

/-- **The entropy bound (46) on the grid of a lattice parallelepiped, with no premise** (Kur,
Gao, Guntuboyina and Sen (2024), p. 2807, display (46), for `Ω = T(∏ₖ [0, Nₖ])` with `T`
carrying `ℤᵈ` onto `δℤᵈ`, and its grid design with spacing `δ`, `n = ∏ₖ (Nₖ + 1)`): for every
`f₀`, every concave (e.g. affine) `a₀` on `Ω` with `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏` and every `t > 0`,
`log N(ε, {g ∈ C(Ω) : ℓ_{Pₙ}(g, f₀) ≤ t}, ℓ_{Pₙ}) ≤ A ((t + 𝔏)/ε)^{d/2}` for
`0 < ε ≤ t + 𝔏`, with `A = rectGridEntropyConst N` (the constant of the axis-parallel box with
the same side lengths; the paper has `C_d (log n)^F`, `F = d`). -/
theorem hasLocalEntropy_parallelepiped (hd : 1 ≤ d) (hT : IsGridEquiv T δ) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign (parallelepipedDomain N T) δ x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin d) → ℝ} (ha₀ : ConcaveOn ℝ (parallelepipedDomain N T) a₀)
    {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {t : ℝ} (ht : 0 < t) :
    HasLocalEntropy (convexClass (parallelepipedDomain N T)) x f₀ t (t + 𝔏)
      (rectGridEntropyConst N) (d / 2) := by
  classical
  have hP := image_eq_parallelepipedPoints_of_isGridDesign hT hx
  have h := (FlatDecomposition.hasLocalEntropyBound_add hx.1
    (hP.symm ▸ parallelepipedDecomposition N T hd) hd ha₀ h𝔏 ht)
  rw [FlatDecomposition.entropyConst_cast] at h
  exact h.mono_const (entropyConst_parallelepipedDecomposition_le N T hd)

open Real in
/-- **Theorem 3.3 (`d ≥ 5`) on the grid of a lattice parallelepiped, with no entropy premise**
(Kur, Gao, Guntuboyina and Sen (2024), p. 2800, display (21), third case; `x` the grid design
with spacing `δ` of `Ω = T(∏ₖ [0, Nₖ])`, `T` carrying `ℤᵈ` onto `δℤᵈ`). For every `f₀` convex
on `Ω`, every concave (e.g. affine) `a₀` with `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏`, `σ > 0` and every least
squares selection over `C(Ω)`: with `A = max(1, rectGridEntropyConst N)` and
`M' = 2 c_{d/2} σ (A/n)^{2/d}`, `E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 M'² + 8 M' 𝔏 + 16 π² σ²/n`.
The paper's case `f₀ ∈ 𝓕^L(Ω)` (display (9)) is `a₀` an affine function with
`ℓ_{Pₙ}(f₀, a₀) ≤ L` and `𝔏 = L` (the infimum in (9) is a distance to a linear subspace of `ℝⁿ`,
hence attained; this is not formalized here). The bound holds for every grid, with no threshold
`n ≥ N_{d,σ/L}`. -/
theorem fixedDesignRisk_parallelepiped_le_of_five_le (hd : 5 ≤ d) (hT : IsGridEquiv T δ)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (parallelepipedDomain N T) δ x) {f₀ a₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : f₀ ∈ convexClass (parallelepipedDomain N T))
    (ha₀ : ConcaveOn ℝ (parallelepipedDomain N T) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏)
    {σ : ℝ} {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (parallelepipedDomain N T)) x Y (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (32 * (2 * entropyRateConst (d / 2) * σ *
          (max 1 (rectGridEntropyConst N) / n) ^ (2 / d : ℝ)) ^ 2 +
        8 * (2 * entropyRateConst (d / 2) * σ *
          (max 1 (rectGridEntropyConst N) / n) ^ (2 / d : ℝ)) * 𝔏 +
        16 * π ^ 2 * σ ^ 2 / n) :=
  fixedDesignRisk_convexClass_le_of_localEntropy_add hd hf₀ hlse hσ
    (pos_of_isGridDesign_parallelepiped hT hx) (le_max_left _ _)
    ((empNorm_nonneg x f₀ a₀).trans h𝔏) fun _t ht =>
      (hasLocalEntropy_parallelepiped (by omega) hT hx ha₀ h𝔏 ht).mono_const (le_max_right _ _)

open Real in
/-- **Theorem 3.3 (`d ≤ 3`) on the grid of a lattice parallelepiped, with no entropy premise**
(Kur, Gao, Guntuboyina and Sen (2024), p. 2800, display (21), first case), in the setting of
`fixedDesignRisk_parallelepiped_le_of_five_le`: with `A = max(1, rectGridEntropyConst N)` and
`c = c'_{d/2} σ √A/√n`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 64 c² + (8 c 𝔏^{d/4})^{4/(2 + d/2)} + 16 π² σ²/n`. As there,
`f₀ ∈ 𝓕^L(Ω)` is the case `a₀` affine with `ℓ_{Pₙ}(f₀, a₀) ≤ L`, `𝔏 = L`, and the bound holds
for every grid, with no threshold `n ≥ N_{d,σ/L}`. -/
theorem fixedDesignRisk_parallelepiped_le_of_le_three (hd1 : 1 ≤ d) (hd : d ≤ 3)
    (hT : IsGridEquiv T δ) {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (parallelepipedDomain N T) δ x) {f₀ a₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : f₀ ∈ convexClass (parallelepipedDomain N T))
    (ha₀ : ConcaveOn ℝ (parallelepipedDomain N T) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏)
    {σ : ℝ} {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (parallelepipedDomain N T)) x Y (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (64 * (entropyRateConstOfLtTwo (d / 2) * σ * √(max 1 (rectGridEntropyConst N)) / √n) ^ 2 +
        (8 * (entropyRateConstOfLtTwo (d / 2) * σ * √(max 1 (rectGridEntropyConst N)) / √n) *
          𝔏 ^ ((d / 2 : ℝ) / 2)) ^ (4 / (2 + (d / 2 : ℝ))) +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have hd' : (d : ℝ) ≤ 3 := by exact_mod_cast hd
  exact fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two (convex_convexClass _) hf₀ hlse hσ
    (pos_of_isGridDesign_parallelepiped hT hx) (le_max_left _ _) (by positivity) (by linarith)
    ((empNorm_nonneg x f₀ a₀).trans h𝔏)
    fun _t ht => (hasLocalEntropy_parallelepiped hd1 hT hx ha₀ h𝔏 ht).mono_const
      (le_max_right _ _)

open Real in
/-- **Theorem 3.3 (`d = 4`) on the grid of a lattice parallelepiped, with no entropy premise**
(Kur, Gao, Guntuboyina and Sen (2024), p. 2800, display (21), second case), in the setting of
`fixedDesignRisk_parallelepiped_le_of_five_le`: with `A = max(1, rectGridEntropyConst N)` and
`M' = σ (6√A + 9√(2A)(⌊log₂ n⌋ + 1) + 1)/√n`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 M'² + 8 M' 𝔏 + 16 π² σ²/n`. As there, `f₀ ∈ 𝓕^L(Ω)` is the case
`a₀` affine with `ℓ_{Pₙ}(f₀, a₀) ≤ L`, `𝔏 = L`, and the bound holds for every grid, with no
threshold `n ≥ N_{d,σ/L}`. -/
theorem fixedDesignRisk_parallelepiped_le_four {N : Fin 4 → ℕ}
    {T : EuclideanSpace ℝ (Fin 4) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 4)} (hT : IsGridEquiv T δ) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 4)} (hx : IsGridDesign (parallelepipedDomain N T) δ x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin 4) → ℝ} (hf₀ : f₀ ∈ convexClass (parallelepipedDomain N T))
    (ha₀ : ConcaveOn ℝ (parallelepipedDomain N T) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏)
    {σ : ℝ} {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 4) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (parallelepipedDomain N T)) x Y (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (32 * (σ * (6 * √(max 1 (rectGridEntropyConst N)) +
          9 * √(2 * max 1 (rectGridEntropyConst N)) * (Nat.log 2 n + 1) + 1) / √n) ^ 2 +
        8 * (σ * (6 * √(max 1 (rectGridEntropyConst N)) +
          9 * √(2 * max 1 (rectGridEntropyConst N)) * (Nat.log 2 n + 1) + 1) / √n) * 𝔏 +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have h2 : ((4 : ℕ) / 2 : ℝ) = 2 := by norm_num
  exact fixedDesignRisk_le_of_hasLocalEntropy_two ((convex_convexClass _).starConvex hf₀) hlse
    hσ (pos_of_isGridDesign_parallelepiped hT hx) (le_max_left _ _)
    ((empNorm_nonneg x f₀ a₀).trans h𝔏) fun _t ht => by
      have h := (hasLocalEntropy_parallelepiped (by norm_num) hT hx ha₀ h𝔏 ht).mono_const
        (le_max_right 1 (rectGridEntropyConst N))
      rwa [h2] at h

/-- **Existence of a least squares selection on the grid of a parallelepiped** (the hypothesis
`hlse` of the risk bounds above). -/
theorem exists_isLSE_selection_parallelepiped {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (parallelepipedDomain N T) δ x) :
    ∃ est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
      ∀ Y, IsLSE (convexClass (parallelepipedDomain N T)) x Y (est Y) :=
  exists_isLSE_selection_convexClass (convex_parallelepipedDomain N T)
    (mem_parallelepipedDomain_of_isGridDesign hx)

variable (N T) in
/-- An enumeration of the grid `T(∏ₖ {0, 1, …, Nₖ})` of the parallelepiped. -/
noncomputable def parallelepipedEnum :
    Fin (rectGridPoints N).card → EuclideanSpace ℝ (Fin d) :=
  fun i => T (rectGridEnum N i)

theorem isGridDesign_parallelepipedEnum (hT : IsGridEquiv T δ) :
    IsGridDesign (parallelepipedDomain N T) δ (parallelepipedEnum N T) :=
  hT.isGridDesign_map (isGridDesign_rectGridEnum N)

end Parallelepiped

/-! ### Parallelepipeds are polytopes of the form (14) -/

section Slab

variable {d : ℕ}

/-- **A parallelepiped is a polytope of the form (14) with `F = d` slabs** (display (14),
p. 2798): for every affine equivalence `T` of `ℝᵈ`, `T(∏ₖ [0, Nₖ])` is the intersection of the
`d` slabs `{aₖ ≤ vₖᵀ z ≤ bₖ}`, `vₖ` the normalized gradient of the `k`-th coordinate of `T⁻¹`.
For a lattice affine equivalence `z ↦ δ(Bz + p)` the normals are the rows of `B⁻¹`, which are
integer vectors: these facets are rational and, unless `B` is a signed permutation matrix,
oblique. -/
theorem isSlabDomain_parallelepipedDomain (N : Fin d → ℕ)
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsSlabDomain d (parallelepipedDomain N T) := by
  set L := T.symm.toAffineMap.linear with hL
  have hdecomp : ∀ z k, T.symm z k = L z k + T.symm 0 k := by
    intro z k
    have h := T.symm.toAffineMap.linear_apply_vsub z 0
    simp only [vsub_eq_sub, sub_zero, AffineEquiv.coe_toAffineMap] at h
    rw [← hL] at h
    rw [h]
    simp
  let ℓ : Fin d → StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := fun k =>
    LinearMap.toContinuousLinearMap
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).toLinearMap.comp L)
  let a : Fin d → EuclideanSpace ℝ (Fin d) := fun k =>
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (ℓ k)
  have ha : ∀ k z, inner ℝ (a k) z = L z k := fun k z => by
    simp [a, ℓ, InnerProductSpace.toDual_symm_apply]
  have ha0 : ∀ k, a k ≠ 0 := by
    intro k hk
    have h1 := ha k (T (T.symm 0 + EuclideanSpace.single k 1))
    rw [hk, inner_zero_left] at h1
    have h2 := hdecomp (T (T.symm 0 + EuclideanSpace.single k 1)) k
    rw [← h1, AffineEquiv.symm_apply_apply] at h2
    simp at h2
  have hpos : ∀ k, 0 < ‖a k‖ := fun k => norm_pos_iff.2 (ha0 k)
  refine ⟨fun k => (‖a k‖⁻¹ : ℝ) • a k, fun k => -T.symm 0 k / ‖a k‖,
    fun k => ((N k : ℝ) - T.symm 0 k) / ‖a k‖, fun k => norm_smul_inv_norm (ha0 k), ?_⟩
  ext z
  have hmem : z ∈ parallelepipedDomain N T ↔ ∀ k, T.symm z k ∈ Icc (0 : ℝ) (N k) := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [rectGridDomain, boxDomain] using hw
    · intro h
      exact ⟨T.symm z, h, by simp⟩
  rw [hmem, mem_ofPred_eq]
  refine forall_congr' fun k => ?_
  rw [real_inner_smul_left, ha, hdecomp, inv_mul_eq_div, mem_Icc,
    div_le_div_iff_of_pos_right (hpos k), div_le_div_iff_of_pos_right (hpos k)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

end Slab

/-! ### Non-vacuity: an oblique parallelogram -/

section Example

/-- The shear matrix `[[1, 1], [0, 1]]`. -/
def shearMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

/-- Its integer inverse `[[1, −1], [0, 1]]`. -/
def shearMatrixInv : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]

theorem shearMatrix_mul_inv : shearMatrix * shearMatrixInv = 1 := by
  decide

/-- The shear `z ↦ (z₀ + z₁, z₁)/10`, which carries `ℤ²` onto `(1/10)ℤ²`. -/
noncomputable def shearEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  latticeAffineEquiv shearMatrix_mul_inv 0 (by norm_num : (1 / 10 : ℝ) ≠ 0)

theorem isGridEquiv_shearEquiv : IsGridEquiv shearEquiv (1 / 10) :=
  isGridEquiv_latticeAffineEquiv _ _ _

/-- The parallelogram `shearEquiv([0, 3] × [0, 5])`, with vertices `0`, `(3/10, 0)`,
`(8/10, 5/10)` and `(5/10, 5/10)`, has the oblique facets `z₀ − z₁ ∈ {0, 3/10}`. -/
example : shearEquiv (WithLp.toLp 2 ![3, 5]) = WithLp.toLp 2 ![8 / 10, 5 / 10] := by
  ext i
  fin_cases i <;>
    simp [shearEquiv, latticeAffineEquiv_apply, shearMatrix, Fin.sum_univ_two] <;> norm_num

/-- **Non-vacuity**: on the grid of the oblique parallelogram `shearEquiv([0, 3] × [0, 5])`
with spacing `δ = 1/10` (`n = 24` points), for `f₀ = 0` and `a₀ = 0` (`𝔏 = 0`), some least
squares selection exists and obeys the bound of
`fixedDesignRisk_parallelepiped_le_of_le_three`; the domain is a polytope of the form (14). -/
example (σ : ℝ) (hσ : 0 < σ) :
    IsSlabDomain 2 (parallelepipedDomain ![3, 5] shearEquiv) ∧
    ∃ est : (Fin (rectGridPoints ![3, 5]).card → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ Y, IsLSE (convexClass (parallelepipedDomain ![3, 5] shearEquiv))
        (parallelepipedEnum ![3, 5] shearEquiv) Y (est Y)) ∧
      fixedDesignRisk (parallelepipedEnum ![3, 5] shearEquiv) σ est 0 ≤ ENNReal.ofReal
        (64 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
            √(max 1 (rectGridEntropyConst ![3, 5])) /
              √((rectGridPoints ![3, 5]).card : ℝ)) ^ 2 +
          (8 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
            √(max 1 (rectGridEntropyConst ![3, 5])) /
              √((rectGridPoints ![3, 5]).card : ℝ)) *
            (0 : ℝ) ^ (((2 : ℕ) / 2 : ℝ) / 2)) ^ (4 / (2 + ((2 : ℕ) / 2 : ℝ))) +
          16 * Real.pi ^ 2 * σ ^ 2 / (rectGridPoints ![3, 5]).card) := by
  have hx := isGridDesign_parallelepipedEnum (N := ![3, 5]) isGridEquiv_shearEquiv
  obtain ⟨est, hest⟩ := exists_isLSE_selection_parallelepiped hx
  exact ⟨isSlabDomain_parallelepipedDomain _ _, est, hest,
    fixedDesignRisk_parallelepiped_le_of_le_three (by norm_num) (by norm_num)
      isGridEquiv_shearEquiv hx (convexOn_const 0 (convex_parallelepipedDomain _ _))
      (concaveOn_const 0 (convex_parallelepipedDomain _ _))
      (by show empNorm _ 0 0 ≤ 0; rw [empNorm_self]) hest hσ⟩

/-- **Non-vacuity with `𝔏 > 0`**: on the same grid, the affine `f₀ = 1` against `a₀ = 0` has
`ℓ_{Pₙ}(f₀, a₀) = 1`, so the bound of `fixedDesignRisk_parallelepiped_le_of_le_three` applies
with `𝔏 = 1`. -/
example (σ : ℝ) (hσ : 0 < σ) :
    ∃ est : (Fin (rectGridPoints ![3, 5]).card → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ Y, IsLSE (convexClass (parallelepipedDomain ![3, 5] shearEquiv))
        (parallelepipedEnum ![3, 5] shearEquiv) Y (est Y)) ∧
      empNorm (parallelepipedEnum ![3, 5] shearEquiv) (fun _ => 1) 0 = 1 ∧
      fixedDesignRisk (parallelepipedEnum ![3, 5] shearEquiv) σ est (fun _ => 1) ≤ ENNReal.ofReal
        (64 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
            √(max 1 (rectGridEntropyConst ![3, 5])) /
              √((rectGridPoints ![3, 5]).card : ℝ)) ^ 2 +
          (8 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
            √(max 1 (rectGridEntropyConst ![3, 5])) /
              √((rectGridPoints ![3, 5]).card : ℝ)) *
            (1 : ℝ) ^ (((2 : ℕ) / 2 : ℝ) / 2)) ^ (4 / (2 + ((2 : ℕ) / 2 : ℝ))) +
          16 * Real.pi ^ 2 * σ ^ 2 / (rectGridPoints ![3, 5]).card) := by
  have hx := isGridDesign_parallelepipedEnum (N := ![3, 5]) isGridEquiv_shearEquiv
  obtain ⟨est, hest⟩ := exists_isLSE_selection_parallelepiped hx
  have hn : ((rectGridPoints ![3, 5]).card : ℝ) ≠ 0 := by
    rw [card_rectGridPoints]; simp [Fin.prod_univ_two]
  have hL : empNorm (parallelepipedEnum ![3, 5] shearEquiv) (fun _ => 1) 0 = 1 := by
    simp [empNorm, empSq, hn]
  exact ⟨est, hest, hL, fixedDesignRisk_parallelepiped_le_of_le_three (by norm_num) (by norm_num)
    isGridEquiv_shearEquiv hx (convexOn_const 1 (convex_parallelepipedDomain _ _))
    (concaveOn_const 0 (convex_parallelepipedDomain _ _)) hL.le hest hσ⟩

/-- The grid of the parallelogram has `24` points. -/
example : (parallelepipedPoints ![3, 5] shearEquiv).card = 24 := by
  rw [card_parallelepipedPoints]
  simp [Fin.prod_univ_two]

end Example

end EmpiricalProcess.ConvexRegression
