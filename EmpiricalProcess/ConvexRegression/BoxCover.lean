/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.ConvexRegression.Parallelepiped
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Kur, Gao, Guntuboyina and Sen (2024): grids covered by lattice parallelepipeds

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815: the entropy bound (46)
(p. 2807) and Theorem 3.3 (p. 2800, display (21)) for the grid design `δℤᵈ ∩ Ω` of Section 2.2
(display (15)) on two classes of rational polytopes `Ω` of the form (14) beyond the unimodular
lattice parallelepipeds of `ConvexRegression/Parallelepiped.lean`:

* **sublattice parallelepipeds** `T(∏ₖ [0, Nₖ])`, `T` an affine equivalence carrying `ℤᵈ` into
  (not necessarily onto) `δℤᵈ`, for instance `z ↦ δ(Bz + p)` with `B` an integer matrix with
  `det B ≠ 0` (`F = d` slabs with integer normals, any `|det B| ≥ 1`);
* **lattice triangles** (`d = 2`): `T({z : z₀, z₁ ≥ 0, z₀ + z₁ ≤ N})` with `T` carrying `ℤ²` onto
  `δℤ²` (`F = 3` slabs, `isSlabDomain_image_triangleDomain`), the two-dimensional lattice
  simplices of this shape.

Both rest on one device. Theorem 4.11 on all of `Ω` (p. 2809) is available for any design given
with a flat decomposition (`FlatDecomposition`, `ConvexRegression/Boundary.lean`), and
decompositions combine: `FlatDecomposition.iUnion` is a decomposition of `⋃ₖ Qₖ` built from
decompositions of finitely many point sets `Qₖ` in a common `Ω`, with overlap constant `M'` any
bound on `M · #{k : x ∈ Qₖ}` (`M' = M` when the `Qₖ` are disjoint). A grid covered by finitely
many parallelepiped grids `Tₖ(∏ⱼ {0, …, Nₖⱼ}) ⊆ Ω` therefore has a decomposition with
`∑ₖ ∏ⱼ (2 ⌊log₂ Nₖⱼ⌋ + 10)` pieces (`boxCoverDecomposition`, `hasLocalEntropy_boxCover`).

* For a sublattice parallelepiped, `T⁻¹(δℤᵈ)` is a lattice between `ℤᵈ` and `(1/D)ℤᵈ`
  (`IsSublatticeMap`), and the grid is the **disjoint** union over the coset representatives
  `r ∈ [0, 1)ᵈ` of `T⁻¹(δℤᵈ)/ℤᵈ` of the translated box grids `T(r + ∏ₖ {0, …, N'ₖ})`,
  `N'ₖ ∈ {Nₖ − 1, Nₖ}` (`coe_boxCoverPoints_sublattice`). For `z ↦ δ(Bz + p)` there are at
  most `|det B|` representatives (`card_cosetReps_intMatrixAffineEquiv_le`: `r ↦ Br mod Bℤᵈ`
  is injective and `|ℤᵈ/Bℤᵈ| = |det B|`).
* For the triangle `{z₀, z₁ ≥ 0, z₀ + z₁ ≤ N}`, the three parallelograms at the vertices spanned
  by half the edges, the images of `[0, ⌊N/2⌋]²` under `z ↦ z`, `z ↦ (N − z₀ − z₁, z₁)` and
  `z ↦ (z₀, N − z₀ − z₁)`, lie in the triangle and their grids cover its grid (at most one
  coordinate of an integer point of the triangle exceeds `⌊N/2⌋`; `exists_triangleMap_eq`).
  They overlap on segments, so `M' = 3 · 11²`.

## Main results

* `FlatDecomposition.mono`, `FlatDecomposition.iUnion`, `FlatDecomposition.card_iUnion_le`.
* `boxCoverDecomposition`, `card_boxCoverDecomposition_le`, `hasLocalEntropy_boxCover`: (46)
  for any grid covered by parallelepiped grids in `Ω`.
* `IsSublatticeMap`, `cosetReps`, `coe_boxCoverPoints_sublattice`,
  `intMatrixAffineEquiv`, `isSublatticeMap_intMatrixAffineEquiv`,
  `card_cosetReps_intMatrixAffineEquiv_le`.
* `hasLocalEntropy_sublattice`: **(46) on the grid of a sublattice parallelepiped**, every
  `d ≥ 1`, and `fixedDesignRisk_sublattice_le_of_five_le`,
  `fixedDesignRisk_sublattice_le_of_le_three`, `fixedDesignRisk_sublattice_le_four`:
  **Theorem 3.3 there** (all three cases of (21)), for every least squares selection over
  `C(Ω)`, with no entropy premise.
* `hasLocalEntropy_triangle`, `fixedDesignRisk_triangle_le`: **(46) and Theorem 3.3 (`d = 2`)
  on the grid of a lattice triangle**.
* `isSlabDomain_of_affineEquiv`, `isSlabDomain_image_triangleDomain`: lattice triangles are of
  the form (14) with `F = 3`.
* Non-vacuity: the tilted square `z ↦ (z₀ + z₁, z₁ − z₀)` of `[0, 3]²` (`|det B| = 2`, exactly
  two coset representatives, `card_cosetReps_diamondEquiv`) with `𝔏 = 1`, and the oblique
  triangle `shearEquiv({z₀, z₁ ≥ 0, z₀ + z₁ ≤ 6})` with spacing `1/10` and `𝔏 = 1`.

## Deviations

* The decompositions are not the paper's. The paper (Supplement, Lemma C.7, p. 37, and the
  proof of Theorem 4.11, p. 38) cuts the interior of `Ω` into `≍ (log(1/δ))^F` convex cells
  `D_K` bounded by dyadic slabs and treats each cell by a lattice-point count (Lemmas C.2 and
  C.4, pp. 32 and 34, with the John ellipsoid) and the boundary by a flatness argument; here
  every piece is a parallelepiped carried to a box grid, so no lattice-point counting in general
  convex cells is needed and the constants come from the one-dimensional dyadic decomposition.
* Constants. For sublattice parallelepipeds, `A = sublatticeEntropyConst N c n ≍
  c (∏ₖ log(Nₖ + 2)) log n` with `c ≤ |det B|` coset representatives: the bound is uniform over
  all `T` with the same `N` and the same number of cosets, however skewed, but it grows linearly
  in `c`, whereas the paper's `C_d (log n)^F` is uniform over all normalized polytopes (3) of
  the form (14). As for boxes, `A` has one logarithm more than `(log n)^d`. For lattice
  triangles, `A = triangleEntropyConst N n ≍ (log N)² log n ≍ (log n)³`, the paper's order
  `(log n)^F` with `F = 3`, with constants independent of `T` and `δ`.
* The normalization (3) `r_d B_d ⊆ Ω ⊆ B_d` is not imposed, `δ` is arbitrary (the paper's
  `δ ≤ κ_d` is not needed), and the bounds hold for every grid, with no threshold
  `n ≥ N_{d,σ/L}`.

## Not covered

* Simplices in `d ≥ 3`: the vertex parallelepipeds spanned by half the edges leave the simplex
  for `d ≥ 3`, and no cover of the grid of a `d`-simplex by `(log n)^{O(1)}` parallelepiped grids
  inside it is constructed. General rational polytopes, and the paper's Lemmas C.2, C.4 and C.7
  themselves, are not formalized. The triangle result here needs `T` onto `δℤ²`; lattice
  triangles whose edge vectors span a proper sublattice are treated in
  `ConvexRegression/SublatticeTriangle.lean`.
* Polytopes with irrational facet normals (see `exists_finset_int_of_mem_slab` in
  `ConvexRegression/Boundary.lean`, and `ConvexRegression/IrrationalFacet.lean` for a
  counterexample to the paper's boundary step there).
* Hence the statements `RiskUpperBoundAffine`, `RiskLowerBoundAffine`,
  `RiskUpperBoundPiecewiseAffine` of `ConvexRegression/Basic.lean` are not derived (they quantify
  over all normalized polytopes of the form (14) with uniform constants; `RiskUpperBoundAffine` at
  `d = 1` with `F ≥ 2` is in `ConvexRegression/IntervalRate.lean`; the reduction of each to `F ≥ d`
  slabs (the cases `F < d` are vacuous in the paper as in the library: no domain (14) with `F < d`
  satisfies (3)) and `RiskUpperBoundPiecewiseAffine` at `d = 1` with `h ≥ 2` are in
  `ConvexRegression/PiecewiseRate.lean`). Theorem 3.5 and the lower bound (25) on these grids follow
  from `FlatDecomposition.fixedDesignRisk_le_of_eqOn_concaveOn` and
  `FlatDecomposition.ofReal_le_fixedDesignRisk` applied to `boxCoverDecomposition`, with the premise
  on its piece domains; they are not restated.
* The Gao–Wellner bracketing bound (`ConvexPolytopeBracketingBound`) is not discharged.
-/

namespace EmpiricalProcess.ConvexRegression

open Set Metric Filter Topology

/-! ### Unions of flat decompositions -/

namespace FlatDecomposition

section Owner

variable {E : Type*} {κ : Type} {Q : κ → Finset E}

/-- The index `k` owns the point `x` of `⋃ₖ Qₖ`: it is the index chosen (by choice) among those
`j` with `x ∈ Qⱼ`. Every point of the union has exactly one owner. -/
def IsCoverOwner (Q : κ → Finset E) (k : κ) (x : E) : Prop := ∃ h : ∃ j, x ∈ Q j, h.choose = k

theorem IsCoverOwner.unique {k l : κ} {x : E} (hk : IsCoverOwner Q k x)
    (hl : IsCoverOwner Q l x) : k = l := by
  obtain ⟨h, rfl⟩ := hk
  obtain ⟨h', rfl⟩ := hl
  rfl

theorem isCoverOwner_choose {x : E} (h : ∃ j, x ∈ Q j) : IsCoverOwner Q h.choose x := ⟨h, rfl⟩

theorem IsCoverOwner.mem {k : κ} {x : E} (hk : IsCoverOwner Q k x) : x ∈ Q k := by
  obtain ⟨h, rfl⟩ := hk
  exact h.choose_spec

end Owner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Finset E} {Ω Ω' : Set E}
  {d : ℕ} {c₀ R η : ℝ} {M : ℕ}

/-- A flat decomposition of `P` in `Ω` is one in every larger `Ω'`: only the inclusions of the
piece domains in `Ω` change. -/
def mono (Δ : FlatDecomposition P Ω d c₀ R η M) (h : Ω ⊆ Ω') :
    FlatDecomposition P Ω' d c₀ R η M :=
  { Δ with dom_subset := fun i => (Δ.dom_subset i).trans h }

@[simp] theorem card_mono (Δ : FlatDecomposition P Ω d c₀ R η M) (h : Ω ⊆ Ω') :
    (Δ.mono h).card = Δ.card := rfl

section Union

variable {κ : Type} [Fintype κ] {Q : κ → Finset E}

open Classical in
/-- **The union of flat decompositions** of point sets `Qₖ ⊆ Ω` (`k` in a finite nonempty
type) with common constants: the pieces of all the decompositions together, each point of
`⋃ₖ Qₖ` being a target (or exceptional) point only in the decomposition of its owner. The
overlap constant is any `M'` with `M · #{k : x ∈ Qₖ} ≤ M'` for every point `x`; for pairwise
disjoint `Qₖ` this is `M' = M`. -/
noncomputable def iUnion [DecidableEq E] [Nonempty κ]
    (Δ : ∀ k, FlatDecomposition (Q k) Ω d c₀ R η M)
    {M' : ℕ} (hM : ∀ x ∈ Finset.univ.biUnion Q, M * Nat.card {k // x ∈ Q k} ≤ M') :
    FlatDecomposition (Finset.univ.biUnion Q) Ω d c₀ R η M' where
  ι := Σ k, (Δ k).ι
  dim a := (Δ a.1).dim a.2
  dim_mem a := (Δ a.1).dim_mem a.2
  ψ a := (Δ a.1).ψ a.2
  ψ_injective a := (Δ a.1).ψ_injective a.2
  dom a := (Δ a.1).dom a.2
  dom_subset a := (Δ a.1).dom_subset a.2
  dom_convex a := (Δ a.1).dom_convex a.2
  G a := (Δ a.1).G a.2
  S a := ((Δ a.1).S a.2).filter fun y => IsCoverOwner Q a.1 ((Δ a.1).ψ a.2 y)
  core a := (Δ a.1).core a.2
  V := Finset.univ.biUnion fun k => (Δ k).V.filter (IsCoverOwner Q k)
  c₀_pos := (Δ (Classical.arbitrary κ)).c₀_pos
  R_nonneg := (Δ (Classical.arbitrary κ)).R_nonneg
  η_pos := (Δ (Classical.arbitrary κ)).η_pos
  V_subset x hx := by
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hx
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _,
      (Δ k).V_subset (Finset.mem_filter.1 hk).1⟩
  G_mem a y hy := ⟨Finset.mem_biUnion.2 ⟨a.1, Finset.mem_univ _, ((Δ a.1).G_mem a.2 y hy).1⟩,
    ((Δ a.1).G_mem a.2 y hy).2⟩
  S_subset a := (Finset.filter_subset _ _).trans ((Δ a.1).S_subset a.2)
  cover x hx := by
    have h : ∃ j, x ∈ Q j := by
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hx
      exact ⟨k, hk⟩
    rcases (Δ h.choose).cover x h.choose_spec with hV | ⟨i, y, hy, hyx⟩
    · exact Or.inl (Finset.mem_biUnion.2 ⟨h.choose, Finset.mem_univ _,
        Finset.mem_filter.2 ⟨hV, isCoverOwner_choose h⟩⟩)
    · refine Or.inr ⟨⟨h.choose, i⟩, y, Finset.mem_filter.2 ⟨hy, ?_⟩, hyx⟩
      rw [hyx]
      exact isCoverOwner_choose h
  S_disjoint a b y hy y' hy' h := by
    obtain ⟨k, i⟩ := a
    obtain ⟨l, j⟩ := b
    have hy1 := Finset.mem_filter.1 hy
    have hy1' := Finset.mem_filter.1 hy'
    have hkl : k = l := hy1.2.unique (h ▸ hy1'.2)
    subst hkl
    have := (Δ k).S_disjoint i j y hy1.1 y' hy1'.1 h
    subst this
    rfl
  V_disjoint a y hy hV := by
    obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.1 hV
    have hl' := Finset.mem_filter.1 hl
    have hy1 := Finset.mem_filter.1 hy
    have hkl : l = a.1 := hl'.2.unique hy1.2
    subst hkl
    exact (Δ _).V_disjoint a.2 y hy1.1 hl'.1
  overlap x hx := by
    rw [Finset.card_filter, Fintype.sum_sigma]
    refine le_trans ?_ (hM x hx)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : x ∈ Q k
    · have h := (Δ k).overlap x hk
      rw [Finset.card_filter] at h
      simpa [hk] using h
    · simp only [hk]
      simp only [Finset.mem_image]
      simp only [ite_false, mul_zero, nonpos_iff_eq_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
      intro y hy hyx
      exact hk (hyx ▸ ((Δ k).G_mem i y hy).1)
  core_convex a := (Δ a.1).core_convex a.2
  core_compact a := (Δ a.1).core_compact a.2
  core_subset_ball a := (Δ a.1).core_subset_ball a.2
  core_subset_interior a := (Δ a.1).core_subset_interior a.2
  depth a := (Δ a.1).depth a.2
  mid a := (Δ a.1).mid a.2
  target_depth a y hy := (Δ a.1).target_depth a.2 y (Finset.mem_filter.1 hy).1

/-- The union has at most as many pieces and exceptional points as the decompositions
together. -/
theorem card_iUnion_le [DecidableEq E] [Nonempty κ] (Δ : ∀ k, FlatDecomposition (Q k) Ω d c₀ R η M)
    {M' : ℕ} (hM : ∀ x ∈ Finset.univ.biUnion Q, M * Nat.card {k // x ∈ Q k} ≤ M') :
    (iUnion Δ hM).card ≤ ∑ k, (Δ k).card := by
  classical
  have h1 : Fintype.card (iUnion Δ hM).ι = ∑ k, Fintype.card (Δ k).ι := Fintype.card_sigma
  have h2 : (iUnion Δ hM).V.card ≤ ∑ k, (Δ k).V.card := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun k _ => ?_)
    exact Finset.card_filter_le _ _
  simp only [card, Finset.sum_add_distrib]
  omega

end Union

end FlatDecomposition

/-! ### Grids covered by lattice parallelepipeds -/

section BoxCover

variable {d : ℕ} {κ : Type} [Fintype κ] (N : κ → Fin d → ℕ)
  (T : κ → EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
  {Ω : Set (EuclideanSpace ℝ (Fin d))}

open Classical in
/-- The union `⋃ₖ Tₖ(∏ⱼ {0, 1, …, Nₖⱼ})` of the grids of the parallelepipeds `Tₖ(∏ⱼ [0, Nₖⱼ])`. -/
noncomputable abbrev boxCoverPoints : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.biUnion fun k => parallelepipedPoints (N k) (T k)

open Classical in
/-- **A flat decomposition of a union of parallelepiped grids**: the union
(`FlatDecomposition.iUnion`) of the decompositions `parallelepipedDecomposition` of the grids of
`Tₖ(∏ⱼ [0, Nₖⱼ]) ⊆ Ω`, with `c₀ = 16⁻ᵈ`, `R = 3d`, `η = 1/4` and any overlap constant `M'`
with `11ᵈ · #{k : x ∈ Tₖ(∏ⱼ {0, …, Nₖⱼ})} ≤ M'` for every grid point `x`. -/
noncomputable def boxCoverDecomposition [Nonempty κ] (hd : 0 < d)
    (hΩ : ∀ k, parallelepipedDomain (N k) (T k) ⊆ Ω) {M' : ℕ}
    (hM : ∀ x ∈ boxCoverPoints N T,
      (10 + 1) ^ d * Nat.card {k // x ∈ parallelepipedPoints (N k) (T k)} ≤ M') :
    FlatDecomposition (boxCoverPoints N T) Ω d ((1 / 16) ^ d) (d * 3) (1 / 4) M' :=
  FlatDecomposition.iUnion (fun k => (parallelepipedDecomposition (N k) (T k) hd).mono (hΩ k)) hM

theorem card_boxCoverDecomposition_le [Nonempty κ] (hd : 0 < d)
    (hΩ : ∀ k, parallelepipedDomain (N k) (T k) ⊆ Ω) {M' : ℕ}
    (hM : ∀ x ∈ boxCoverPoints N T,
      (10 + 1) ^ d * Nat.card {k // x ∈ parallelepipedPoints (N k) (T k)} ≤ M') :
    (boxCoverDecomposition N T hd hΩ hM).card ≤ ∑ k, ∏ j, (2 * Nat.log 2 (N k j) + 10) :=
  (FlatDecomposition.card_iUnion_le _ hM).trans (Finset.sum_le_sum fun k _ =>
    card_parallelepipedDecomposition_le (N k) (T k) hd)

variable (d) in
/-- The constant of the entropy bound (46) for a grid of `n` points with a decomposition into
at most `K` pieces of the parallelepiped kind and overlap constant `M'`:
`K (log((M' + 1) n + 1) + flatEntropyConst d 16⁻ᵈ 18(3d + 1) M')`. -/
noncomputable def boxCoverEntropyConst (K : ℝ) (M' n : ℕ) : ℝ :=
  K * (Real.log ((M' + 1) * n + 1) +
    flatEntropyConst d ((1 / 16) ^ d) (2 * (1 + 2 / (1 / 4)) * (d * 3 + 1)) M')

theorem boxCoverEntropyConst_mono {K K' : ℝ} (h : K ≤ K') (M' n : ℕ) :
    boxCoverEntropyConst d K M' n ≤ boxCoverEntropyConst d K' M' n := by
  unfold boxCoverEntropyConst
  refine mul_le_mul_of_nonneg_right h (add_nonneg (Real.log_nonneg ?_)
    (flatEntropyConst_nonneg _ _ _ _))
  have : (0 : ℝ) ≤ ((M' : ℝ) + 1) * n := by positivity
  linarith

/-- **The entropy bound (46) on a grid covered by lattice parallelepipeds** (Kur, Gao, Guntuboyina
and Sen (2024), p. 2807, display (46)). Let `x` be an injective design whose points are the union
of the grids `Tₖ(∏ⱼ {0, …, Nₖⱼ})` of parallelepipeds `Tₖ(∏ⱼ [0, Nₖⱼ]) ⊆ Ω` (`k` in a finite
nonempty type), and `M'` an overlap constant as in `boxCoverDecomposition`. For every `f₀`, every
concave (e.g. affine) `a₀` on `Ω` with `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏` and every `t > 0`,
`log N(ε, {g ∈ C(Ω) : ℓ_{Pₙ}(g, f₀) ≤ t}, ℓ_{Pₙ}) ≤ A ((t + 𝔏)/ε)^{d/2}` for
`0 < ε ≤ t + 𝔏`, with `A = boxCoverEntropyConst d K M' n`, `K = ∑ₖ ∏ⱼ (2 ⌊log₂ Nₖⱼ⌋ + 10)`. -/
theorem hasLocalEntropy_boxCover [Nonempty κ] (hd : 1 ≤ d)
    (hΩ : ∀ k, parallelepipedDomain (N k) (T k) ⊆ Ω) {M' : ℕ}
    (hM : ∀ x ∈ boxCoverPoints N T,
      (10 + 1) ^ d * Nat.card {k // x ∈ parallelepipedPoints (N k) (T k)} ≤ M')
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    (hP : Finset.univ.image x = boxCoverPoints N T)
    {f₀ a₀ : EuclideanSpace ℝ (Fin d) → ℝ} (ha₀ : ConcaveOn ℝ Ω a₀) {𝔏 : ℝ}
    (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {t : ℝ} (ht : 0 < t) :
    HasLocalEntropy (convexClass Ω) x f₀ t (t + 𝔏)
      (boxCoverEntropyConst d (∑ k, ∏ j, (2 * Nat.log 2 (N k j) + 10 : ℝ)) M' n) (d / 2) := by
  classical
  have h := FlatDecomposition.hasLocalEntropyBound_add hx
    (hP.symm ▸ boxCoverDecomposition N T hd hΩ hM) hd ha₀ h𝔏 ht
  rw [FlatDecomposition.entropyConst_cast] at h
  refine h.mono_const ?_
  have hn : (Finset.univ.image x).card = n := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  have hn' : (boxCoverPoints N T).card = n := hP ▸ hn
  unfold FlatDecomposition.entropyConst boxCoverEntropyConst
  rw [hn']
  have hcard : ((boxCoverDecomposition N T hd hΩ hM).card : ℝ) ≤
      ∑ k, ∏ j, (2 * Nat.log 2 (N k j) + 10 : ℝ) := by
    exact_mod_cast card_boxCoverDecomposition_le N T hd hΩ hM
  have hlog : 0 ≤ Real.log (((M' : ℝ) + 1) * n + 1) := by
    refine Real.log_nonneg ?_
    have : (0 : ℝ) ≤ ((M' : ℝ) + 1) * n := by positivity
    linarith
  have hnn := add_nonneg hlog (flatEntropyConst_nonneg d ((1 / 16) ^ d)
    (2 * (1 + 2 / (1 / 4)) * (d * 3 + 1)) M')
  exact mul_le_mul_of_nonneg_right hcard hnn

end BoxCover

/-! ### Sublattice parallelepipeds -/

section Sublattice

variable {d : ℕ}

theorem zero_mem_gridSet (δ : ℝ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ gridSet d δ :=
  fun _ => ⟨0, by simp⟩

theorem add_mem_gridSet {δ : ℝ} {z w : EuclideanSpace ℝ (Fin d)} (hz : z ∈ gridSet d δ)
    (hw : w ∈ gridSet d δ) : z + w ∈ gridSet d δ := by
  intro i
  obtain ⟨a, ha⟩ := hz i
  obtain ⟨b, hb⟩ := hw i
  exact ⟨a + b, by rw [PiLp.add_apply, ha, hb]; push_cast; ring⟩

theorem sub_mem_gridSet {δ : ℝ} {z w : EuclideanSpace ℝ (Fin d)} (hz : z ∈ gridSet d δ)
    (hw : w ∈ gridSet d δ) : z - w ∈ gridSet d δ := by
  intro i
  obtain ⟨a, ha⟩ := hz i
  obtain ⟨b, hb⟩ := hw i
  exact ⟨a - b, by rw [PiLp.sub_apply, ha, hb]; push_cast; ring⟩

/-- `T` carries `ℤᵈ` **into** `δℤᵈ`, and `T⁻¹(δℤᵈ) ⊆ (1/D)ℤᵈ` with `D ≥ 1`. Then `T⁻¹(δℤᵈ)` is
a lattice between `ℤᵈ` and `(1/D)ℤᵈ`, and the grid `δℤᵈ ∩ T(∏ₖ [0, Nₖ])` of the parallelepiped
`T(∏ₖ [0, Nₖ])` is the union of the translated box grids `T(r + ∏ₖ {0, …, N'ₖ})` over the coset
representatives `r ∈ [0, 1)ᵈ` of `T⁻¹(δℤᵈ)/ℤᵈ`. For `z ↦ δ(Bz + p)` with `B` an integer matrix,
`det B ≠ 0`, this holds with `D = |det B|` (`isSublatticeMap_intMatrixAffineEquiv`); `D = 1`
is the unimodular case `IsGridEquiv`. -/
structure IsSublatticeMap (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    (D : ℕ) : Prop where
  pos : 0 < D
  map_int : ∀ z ∈ gridSet d 1, T z ∈ gridSet d δ
  preimage_subset : ∀ z, T z ∈ gridSet d δ → z ∈ gridSet d (1 / D)

variable (N : Fin d → ℕ) {T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)} {δ : ℝ}
  {D : ℕ}

theorem IsGridEquiv.isSublatticeMap (hT : IsGridEquiv T δ) : IsSublatticeMap T δ 1 :=
  ⟨one_pos, fun z hz => (hT z).2 hz, fun z hz => by simpa using (hT z).1 hz⟩

theorem affineEquiv_map_add (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (z m : EuclideanSpace ℝ (Fin d)) : T (z + m) = T z + (T m - T 0) := by
  have h1 := T.toAffineMap.map_vadd z m
  have h2 := T.toAffineMap.linear_apply_vsub m 0
  simp only [AffineEquiv.coe_toAffineMap, vadd_eq_add, vsub_eq_sub, sub_zero] at h1 h2
  rw [add_comm z m, h1, h2, add_comm]

/-- `T⁻¹(δℤᵈ)` is invariant under translation by `ℤᵈ`. -/
theorem IsSublatticeMap.add_mem_iff (hT : IsSublatticeMap T δ D) (z : EuclideanSpace ℝ (Fin d))
    {m : EuclideanSpace ℝ (Fin d)} (hm : m ∈ gridSet d 1) :
    T (z + m) ∈ gridSet d δ ↔ T z ∈ gridSet d δ := by
  have hc : T m - T 0 ∈ gridSet d δ :=
    sub_mem_gridSet (hT.map_int m hm) (hT.map_int 0 (zero_mem_gridSet 1))
  rw [affineEquiv_map_add]
  constructor
  · intro h
    simpa using sub_mem_gridSet h hc
  · intro h
    exact add_mem_gridSet h hc

variable (T δ D) in
/-- The coset representatives `r ∈ (1/D){0, …, D − 1}ᵈ ⊆ [0, 1)ᵈ` with `T r ∈ δℤᵈ`. -/
noncomputable def cosetReps : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical exact ((Finset.univ : Finset (Fin d → Fin D)).image fun j =>
    WithLp.toLp 2 fun k => ((j k : ℕ) : ℝ) / D).filter fun r => T r ∈ gridSet d δ

theorem mem_cosetReps {r : EuclideanSpace ℝ (Fin d)} :
    r ∈ cosetReps T δ D ↔
      (∃ j : Fin d → Fin D, (WithLp.toLp 2 fun k => ((j k : ℕ) : ℝ) / D) = r) ∧
        T r ∈ gridSet d δ := by
  simp only [cosetReps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]

theorem cosetReps_bounds {r : EuclideanSpace ℝ (Fin d)} (hr : r ∈ cosetReps T δ D) (k : Fin d) :
    0 ≤ r k ∧ r k < 1 := by
  obtain ⟨⟨j, rfl⟩, -⟩ := mem_cosetReps.1 hr
  have hD : (0 : ℝ) < D := by exact_mod_cast (j k).pos
  refine ⟨by positivity, ?_⟩
  exact (div_lt_one hD).2 (by exact_mod_cast (j k).2)

variable (T δ D) in
/-- There are at most `Dᵈ` coset representatives. -/
theorem card_cosetReps_le : (cosetReps T δ D).card ≤ D ^ d := by
  classical
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp

/-- The fractional part of `a/D`, `a ∈ ℤ`, is `(a mod D)/D`. -/
theorem fract_intCast_mul_one_div (a : ℤ) {D : ℕ} (hD : 0 < D) :
    Int.fract ((a : ℝ) * (1 / D)) = (((a % (D : ℤ)).toNat : ℕ) : ℝ) / D ∧
      (a % (D : ℤ)).toNat < D := by
  have hDℝ : (0 : ℝ) < D := by exact_mod_cast hD
  have h0 : 0 ≤ a % (D : ℤ) := Int.emod_nonneg a (by exact_mod_cast hD.ne')
  have hlt : a % (D : ℤ) < D := Int.emod_lt_of_pos a (by exact_mod_cast hD)
  have hcast : (((a % (D : ℤ)).toNat : ℕ) : ℝ) = ((a % (D : ℤ) : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  refine ⟨?_, by omega⟩
  rw [hcast, Int.fract_eq_iff]
  refine ⟨div_nonneg (by exact_mod_cast h0) hDℝ.le, (div_lt_one hDℝ).2 (by exact_mod_cast hlt),
    a / D, ?_⟩
  have h := Int.emod_add_mul_ediv a D
  have h' : (a : ℝ) = ((a % (D : ℤ) : ℤ) : ℝ) + D * ((a / (D : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast h.symm
  rw [h']
  field_simp
  ring

variable (T δ D) in
/-- The coset representatives whose translated grid meets `∏ₖ [0, Nₖ]`: those with `rₖ = 0`
whenever `Nₖ = 0`. -/
noncomputable def sublatticeReps : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical exact (cosetReps T δ D).filter fun r => ∀ k, r k ≠ 0 → 1 ≤ N k

open Classical in
/-- The side lengths `N'ₖ = Nₖ` if `rₖ = 0` and `Nₖ − 1` otherwise of the box grid
`∏ₖ {0, …, N'ₖ}` of the integer points `m` with `r + m ∈ ∏ₖ [0, Nₖ]`. -/
noncomputable def sublatticeSides (r : EuclideanSpace ℝ (Fin d)) : Fin d → ℕ :=
  fun k => if r k = 0 then N k else N k - 1

theorem sublatticeSides_le (r : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    sublatticeSides N r k ≤ N k := by
  unfold sublatticeSides
  split_ifs <;> omega

variable (T) in
/-- The piece map `z ↦ T(r + z)`. -/
noncomputable def sublatticePieceMap (r : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) r).trans T

theorem sublatticePieceMap_apply (r z : EuclideanSpace ℝ (Fin d)) :
    sublatticePieceMap T r z = T (r + z) := by
  simp [sublatticePieceMap]

variable (T δ D) in
/-- The index type of the translated box grids. -/
abbrev SublatticeIndex := {r // r ∈ sublatticeReps N T δ D}

theorem mem_rectGridPoints_iff {N : Fin d → ℕ} {m : EuclideanSpace ℝ (Fin d)} :
    m ∈ rectGridPoints N ↔ m ∈ gridSet d 1 ∧ m ∈ rectGridDomain N := by
  rw [← Finset.mem_coe, ← gridSet_one_inter_rectGridDomain]
  rfl

theorem mem_parallelepipedPoints_iff {N : Fin d → ℕ}
    {T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ parallelepipedPoints N T ↔ ∃ m ∈ rectGridPoints N, T m = w := by
  simp only [parallelepipedPoints, Finset.mem_map, Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv]

theorem zero_mem_sublatticeReps (hT : IsSublatticeMap T δ D) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ sublatticeReps N T δ D := by
  refine Finset.mem_filter.2 ⟨mem_cosetReps.2 ⟨⟨fun _ => ⟨0, hT.pos⟩, ?_⟩,
    hT.map_int 0 (zero_mem_gridSet 1)⟩, fun k h => (h (by simp)).elim⟩
  ext k
  simp

/-- Each translated parallelepiped `T(r + ∏ₖ [0, N'ₖ])` lies in `T(∏ₖ [0, Nₖ])`. -/
theorem parallelepipedDomain_sublattice_subset {r : EuclideanSpace ℝ (Fin d)}
    (hr : r ∈ sublatticeReps N T δ D) :
    parallelepipedDomain (sublatticeSides N r) (sublatticePieceMap T r) ⊆
      parallelepipedDomain N T := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨r + z, fun k => ?_, by rw [sublatticePieceMap_apply]⟩
  have hb := cosetReps_bounds (Finset.mem_filter.1 hr).1 k
  have hz' : z k ∈ Icc (0 : ℝ) (sublatticeSides N r k) := hz k
  show (r + z) k ∈ Icc (0 : ℝ) (N k)
  rw [PiLp.add_apply]
  simp only [sublatticeSides] at hz'
  split_ifs at hz' with h0
  · rw [h0]
    exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  · have h1 := (Finset.mem_filter.1 hr).2 k h0
    rw [Nat.cast_sub h1] at hz'
    push_cast at hz'
    exact ⟨by linarith [hz'.1], by linarith [hz'.2, hb.2]⟩

/-- **The grid of a sublattice parallelepiped is a union of translated box grids**:
`δℤᵈ ∩ T(∏ₖ [0, Nₖ]) = ⋃_r T(r + ∏ₖ {0, …, N'ₖ})`, `r` over `sublatticeReps`. -/
theorem coe_boxCoverPoints_sublattice (hT : IsSublatticeMap T δ D) :
    (boxCoverPoints (fun r : SublatticeIndex N T δ D => sublatticeSides N r.1)
      (fun r => sublatticePieceMap T r.1) : Set (EuclideanSpace ℝ (Fin d))) =
      gridSet d δ ∩ parallelepipedDomain N T := by
  ext w
  rw [Finset.mem_coe, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨r, hr⟩, hw⟩
    obtain ⟨m, hm, rfl⟩ := mem_parallelepipedPoints_iff.1 hw
    have hm' := mem_rectGridPoints_iff.1 hm
    refine ⟨?_, parallelepipedDomain_sublattice_subset N hr ⟨m, hm'.2, rfl⟩⟩
    rw [sublatticePieceMap_apply, hT.add_mem_iff r hm'.1]
    exact (mem_cosetReps.1 (Finset.mem_filter.1 hr).1).2
  · rintro ⟨hw, z, hz, rfl⟩
    choose a ha using hT.preimage_subset z hw
    set r : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k => Int.fract (z k) with hr_def
    set m : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k => ((⌊z k⌋ : ℤ) : ℝ) with hm_def
    have hrm : r + m = z := by
      ext k
      simp [r, m, Int.fract_add_floor]
    have hm1 : m ∈ gridSet d 1 := fun k => ⟨⌊z k⌋, by simp [m]⟩
    have hTr : T r ∈ gridSet d δ := by
      rw [← hT.add_mem_iff r hm1, hrm]
      exact hw
    have hrep : r ∈ cosetReps T δ D := by
      refine mem_cosetReps.2 ⟨⟨fun k => ⟨(a k % (D : ℤ)).toNat,
        (fract_intCast_mul_one_div (a k) hT.pos).2⟩, ?_⟩, hTr⟩
      ext k
      have hf := (fract_intCast_mul_one_div (a k) hT.pos).1
      rw [← ha k] at hf
      simp [r, hf]
    have hzk : ∀ k, z k ∈ Icc (0 : ℝ) (N k) := hz
    have hadm : ∀ k, r k ≠ 0 → 1 ≤ N k := by
      intro k hk
      by_contra h
      have hN0 : N k = 0 := by omega
      have h0 : z k = 0 := by
        have := hzk k
        rw [hN0, Nat.cast_zero] at this
        exact le_antisymm this.2 this.1
      apply hk
      simp [r, h0]
    refine ⟨⟨r, Finset.mem_filter.2 ⟨hrep, hadm⟩⟩, mem_parallelepipedPoints_iff.2
      ⟨m, mem_rectGridPoints_iff.2 ⟨hm1, fun k => ?_⟩, by rw [sublatticePieceMap_apply, hrm]⟩⟩
    have hfl0 : (0 : ℝ) ≤ ⌊z k⌋ := by exact_mod_cast Int.floor_nonneg.2 (hzk k).1
    show m k ∈ Icc (0 : ℝ) (sublatticeSides N r k)
    have hmk : m k = ⌊z k⌋ := by simp [m]
    rw [hmk]
    unfold sublatticeSides
    split_ifs with h0
    · have hfr : Int.fract (z k) = 0 := by simpa [r] using h0
      have : (⌊z k⌋ : ℝ) = z k := by
        have := Int.fract_add_floor (z k)
        linarith
      exact ⟨hfl0, by rw [this]; exact (hzk k).2⟩
    · have h1 := hadm k h0
      have hlt : z k < N k := by
        rcases lt_or_eq_of_le (hzk k).2 with h | h
        · exact h
        · exfalso
          apply h0
          simp [r, h]
      have hfl : ⌊z k⌋ < (N k : ℤ) := Int.floor_lt.2 (by exact_mod_cast hlt)
      refine ⟨hfl0, ?_⟩
      rw [Nat.cast_sub h1]
      have : (⌊z k⌋ : ℝ) ≤ ((N k : ℤ) - 1 : ℤ) := by exact_mod_cast Int.le_sub_one_of_lt hfl
      push_cast at this
      simpa using this

/-- The translated box grids are pairwise disjoint: `T(r + m) = T(r' + m')` with `m, m' ∈ ℤᵈ`
and `r, r' ∈ [0, 1)ᵈ` forces `r = r'`. -/
theorem sublatticeIndex_eq_of_mem {r r' : SublatticeIndex N T δ D} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ parallelepipedPoints (sublatticeSides N r.1) (sublatticePieceMap T r.1))
    (hw' : w ∈ parallelepipedPoints (sublatticeSides N r'.1) (sublatticePieceMap T r'.1)) :
    r = r' := by
  obtain ⟨m, hm, rfl⟩ := mem_parallelepipedPoints_iff.1 hw
  obtain ⟨m', hm', h⟩ := mem_parallelepipedPoints_iff.1 hw'
  rw [sublatticePieceMap_apply, sublatticePieceMap_apply] at h
  have h2 := T.injective h
  refine Subtype.ext (PiLp.ext fun k => ?_)
  have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) => Int.fract (v k)) h2
  obtain ⟨a, ha⟩ := (mem_rectGridPoints_iff.1 hm).1 k
  obtain ⟨b, hb⟩ := (mem_rectGridPoints_iff.1 hm').1 k
  simp only [PiLp.add_apply, ha, hb, mul_one, Int.fract_add_intCast] at hk
  have hb1 := cosetReps_bounds (Finset.mem_filter.1 r.2).1 k
  have hb2 := cosetReps_bounds (Finset.mem_filter.1 r'.2).1 k
  rwa [Int.fract_eq_self.2 hb1, Int.fract_eq_self.2 hb2, eq_comm] at hk

theorem sublattice_overlap (x : EuclideanSpace ℝ (Fin d)) :
    (10 + 1) ^ d * Nat.card {r : SublatticeIndex N T δ D //
      x ∈ parallelepipedPoints (sublatticeSides N r.1) (sublatticePieceMap T r.1)} ≤ 11 ^ d := by
  have : Nat.card {r : SublatticeIndex N T δ D //
      x ∈ parallelepipedPoints (sublatticeSides N r.1) (sublatticePieceMap T r.1)} ≤ 1 := by
    refine Finite.card_le_one_iff_subsingleton.2 ⟨fun a b => Subtype.ext ?_⟩
    exact sublatticeIndex_eq_of_mem N a.2 b.2
  calc (10 + 1) ^ d * _ ≤ (10 + 1) ^ d * 1 := Nat.mul_le_mul_left _ this
    _ = 11 ^ d := by norm_num

theorem sum_prod_sublatticeSides_le :
    ∑ r : SublatticeIndex N T δ D, ∏ j, (2 * Nat.log 2 (sublatticeSides N r.1 j) + 10 : ℝ) ≤
      (cosetReps T δ D).card * ∏ j, (2 * Nat.log 2 (N j) + 10 : ℝ) := by
  classical
  calc ∑ r : SublatticeIndex N T δ D, ∏ j, (2 * Nat.log 2 (sublatticeSides N r.1 j) + 10 : ℝ)
      ≤ ∑ _r : SublatticeIndex N T δ D, ∏ j, (2 * Nat.log 2 (N j) + 10 : ℝ) := by
        refine Finset.sum_le_sum fun r _ => Finset.prod_le_prod₀ (fun j _ => by positivity)
          fun j _ => ?_
        have := Nat.log_mono_right (b := 2) (sublatticeSides_le N r.1 j)
        have : (Nat.log 2 (sublatticeSides N r.1 j) : ℝ) ≤ Nat.log 2 (N j) := by
          exact_mod_cast this
        linarith
    _ = (sublatticeReps N T δ D).card * ∏ j, (2 * Nat.log 2 (N j) + 10 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe]
    _ ≤ (cosetReps T δ D).card * ∏ j, (2 * Nat.log 2 (N j) + 10 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Finset.card_filter_le _ _

/-- The constant of (46) on the grid of a sublattice parallelepiped with `c` coset
representatives and `n` points:
`c (∏ₖ (2 ⌊log₂ Nₖ⌋ + 10)) (log((11ᵈ + 1) n + 1) + flatEntropyConst d 16⁻ᵈ 18(3d + 1) 11ᵈ)`. -/
noncomputable def sublatticeEntropyConst (c n : ℕ) : ℝ :=
  boxCoverEntropyConst d (c * ∏ j, (2 * Nat.log 2 (N j) + 10 : ℝ)) (11 ^ d) n

variable {N}

theorem image_eq_boxCoverPoints_of_isGridDesign_sublattice (hT : IsSublatticeMap T δ D) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign (parallelepipedDomain N T) δ x) :
    Finset.univ.image x = boxCoverPoints (fun r : SublatticeIndex N T δ D => sublatticeSides N r.1)
      (fun r => sublatticePieceMap T r.1) := by
  rw [← Finset.coe_inj, coe_boxCoverPoints_sublattice N hT, Finset.coe_image, Finset.coe_univ,
    image_univ, hx.2]

theorem pos_of_isGridDesign_sublattice (hT : IsSublatticeMap T δ D) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign (parallelepipedDomain N T) δ x) :
    0 < n := by
  have h : T 0 ∈ range x := by
    rw [hx.2]
    refine ⟨hT.map_int 0 (zero_mem_gridSet 1), 0, fun k => ?_, rfl⟩
    exact ⟨le_rfl, Nat.cast_nonneg _⟩
  obtain ⟨i, -⟩ := h
  exact Fin.pos i

/-- **The entropy bound (46) on the grid of a sublattice parallelepiped, with no premise** (Kur,
Gao, Guntuboyina and Sen (2024), p. 2807, display (46), for `Ω = T(∏ₖ [0, Nₖ])` with `T`
carrying `ℤᵈ` into `δℤᵈ` and `T⁻¹(δℤᵈ) ⊆ (1/D)ℤᵈ` (`IsSublatticeMap`), and its grid design
with spacing `δ`): for every `f₀`, every concave (e.g. affine) `a₀` on `Ω` with
`ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏` and every `t > 0`,
`log N(ε, {g ∈ C(Ω) : ℓ_{Pₙ}(g, f₀) ≤ t}, ℓ_{Pₙ}) ≤ A ((t + 𝔏)/ε)^{d/2}` for
`0 < ε ≤ t + 𝔏`, with `A = sublatticeEntropyConst N c n`, `c` the number of coset
representatives (`c ≤ Dᵈ`, and `c ≤ |det B|` for `z ↦ δ(Bz + p)`, whose hypotheses
`IsSublatticeMap` hold in every `d` by `isSublatticeMap_intMatrixAffineEquiv`). The paper has
`C_d (log n)^F`, `F = d`; as for boxes, `A ≍ c (∏ₖ log(Nₖ + 2)) log n` has one logarithm more,
and it grows linearly in `c`. -/
theorem hasLocalEntropy_sublattice (hd : 1 ≤ d) (hT : IsSublatticeMap T δ D) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign (parallelepipedDomain N T) δ x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin d) → ℝ} (ha₀ : ConcaveOn ℝ (parallelepipedDomain N T) a₀)
    {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {t : ℝ} (ht : 0 < t) :
    HasLocalEntropy (convexClass (parallelepipedDomain N T)) x f₀ t (t + 𝔏)
      (sublatticeEntropyConst N (cosetReps T δ D).card n) (d / 2) := by
  have : Nonempty (SublatticeIndex N T δ D) := ⟨⟨0, zero_mem_sublatticeReps N hT⟩⟩
  have h := hasLocalEntropy_boxCover (fun r : SublatticeIndex N T δ D => sublatticeSides N r.1)
    (fun r => sublatticePieceMap T r.1) hd
    (fun r => parallelepipedDomain_sublattice_subset N r.2) (M' := 11 ^ d)
    (fun x _ => sublattice_overlap N x) hx.1
    (image_eq_boxCoverPoints_of_isGridDesign_sublattice hT hx) ha₀ h𝔏 ht
  exact h.mono_const (boxCoverEntropyConst_mono (sum_prod_sublatticeSides_le N) _ _)

end Sublattice

section SublatticeRates

variable {d : ℕ} {N : Fin d → ℕ} {T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)}
  {δ : ℝ} {D : ℕ}

open Real in
/-- **Theorem 3.3 (`d ≥ 5`) on the grid of a sublattice parallelepiped, with no entropy
premise** (Kur, Gao, Guntuboyina and Sen (2024), p. 2800, display (21), third case; `x` the
grid design with spacing `δ` of `Ω = T(∏ₖ [0, Nₖ])`, `IsSublatticeMap T δ D`). For every `f₀`
convex on `Ω`, every concave (e.g. affine) `a₀` with `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏`, `σ > 0` and every
least squares selection over `C(Ω)`: with `A = max(1, sublatticeEntropyConst N c n)`, `c` the
number of coset representatives, and `M' = 2 c_{d/2} σ (A/n)^{2/d}`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 M'² + 8 M' 𝔏 + 16 π² σ²/n`. As for
`fixedDesignRisk_parallelepiped_le_of_five_le`, `f₀ ∈ 𝓕^L(Ω)` is the case `a₀` affine with
`ℓ_{Pₙ}(f₀, a₀) ≤ L`, `𝔏 = L`, and the bound holds for every grid. -/
theorem fixedDesignRisk_sublattice_le_of_five_le (hd : 5 ≤ d) (hT : IsSublatticeMap T δ D)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (parallelepipedDomain N T) δ x) {f₀ a₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : f₀ ∈ convexClass (parallelepipedDomain N T))
    (ha₀ : ConcaveOn ℝ (parallelepipedDomain N T) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏)
    {σ : ℝ} {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (parallelepipedDomain N T)) x Y (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (32 * (2 * entropyRateConst (d / 2) * σ *
          (max 1 (sublatticeEntropyConst N (cosetReps T δ D).card n) / n) ^ (2 / d : ℝ)) ^ 2 +
        8 * (2 * entropyRateConst (d / 2) * σ *
          (max 1 (sublatticeEntropyConst N (cosetReps T δ D).card n) / n) ^ (2 / d : ℝ)) * 𝔏 +
        16 * π ^ 2 * σ ^ 2 / n) :=
  fixedDesignRisk_convexClass_le_of_localEntropy_add hd hf₀ hlse hσ
    (pos_of_isGridDesign_sublattice hT hx) (le_max_left _ _)
    ((empNorm_nonneg x f₀ a₀).trans h𝔏) fun _t ht =>
      (hasLocalEntropy_sublattice (by omega) hT hx ha₀ h𝔏 ht).mono_const (le_max_right _ _)

open Real in
/-- **Theorem 3.3 (`d ≤ 3`) on the grid of a sublattice parallelepiped, with no entropy
premise** (Kur, Gao, Guntuboyina and Sen (2024), p. 2800, display (21), first case), in the
setting of `fixedDesignRisk_sublattice_le_of_five_le`: with
`A = max(1, sublatticeEntropyConst N c n)` and `c' = c'_{d/2} σ √A/√n`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 64 c'² + (8 c' 𝔏^{d/4})^{4/(2 + d/2)} + 16 π² σ²/n`. -/
theorem fixedDesignRisk_sublattice_le_of_le_three (hd1 : 1 ≤ d) (hd : d ≤ 3)
    (hT : IsSublatticeMap T δ D) {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (parallelepipedDomain N T) δ x) {f₀ a₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : f₀ ∈ convexClass (parallelepipedDomain N T))
    (ha₀ : ConcaveOn ℝ (parallelepipedDomain N T) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏)
    {σ : ℝ} {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (parallelepipedDomain N T)) x Y (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (64 * (entropyRateConstOfLtTwo (d / 2) * σ *
          √(max 1 (sublatticeEntropyConst N (cosetReps T δ D).card n)) / √n) ^ 2 +
        (8 * (entropyRateConstOfLtTwo (d / 2) * σ *
          √(max 1 (sublatticeEntropyConst N (cosetReps T δ D).card n)) / √n) *
          𝔏 ^ ((d / 2 : ℝ) / 2)) ^ (4 / (2 + (d / 2 : ℝ))) +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have hd' : (d : ℝ) ≤ 3 := by exact_mod_cast hd
  exact fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two (convex_convexClass _) hf₀ hlse hσ
    (pos_of_isGridDesign_sublattice hT hx) (le_max_left _ _) (by positivity) (by linarith)
    ((empNorm_nonneg x f₀ a₀).trans h𝔏)
    fun _t ht => (hasLocalEntropy_sublattice hd1 hT hx ha₀ h𝔏 ht).mono_const
      (le_max_right _ _)

open Real in
/-- **Theorem 3.3 (`d = 4`) on the grid of a sublattice parallelepiped, with no entropy
premise** (Kur, Gao, Guntuboyina and Sen (2024), p. 2800, display (21), second case), in the
setting of `fixedDesignRisk_sublattice_le_of_five_le`: with
`A = max(1, sublatticeEntropyConst N c n)` and
`M' = σ (6√A + 9√(2A)(⌊log₂ n⌋ + 1) + 1)/√n`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 M'² + 8 M' 𝔏 + 16 π² σ²/n`. -/
theorem fixedDesignRisk_sublattice_le_four {N : Fin 4 → ℕ}
    {T : EuclideanSpace ℝ (Fin 4) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 4)} (hT : IsSublatticeMap T δ D)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 4)}
    (hx : IsGridDesign (parallelepipedDomain N T) δ x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin 4) → ℝ} (hf₀ : f₀ ∈ convexClass (parallelepipedDomain N T))
    (ha₀ : ConcaveOn ℝ (parallelepipedDomain N T) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏)
    {σ : ℝ} {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 4) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (parallelepipedDomain N T)) x Y (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (32 * (σ * (6 * √(max 1 (sublatticeEntropyConst N (cosetReps T δ D).card n)) +
          9 * √(2 * max 1 (sublatticeEntropyConst N (cosetReps T δ D).card n)) *
            (Nat.log 2 n + 1) + 1) / √n) ^ 2 +
        8 * (σ * (6 * √(max 1 (sublatticeEntropyConst N (cosetReps T δ D).card n)) +
          9 * √(2 * max 1 (sublatticeEntropyConst N (cosetReps T δ D).card n)) *
            (Nat.log 2 n + 1) + 1) / √n) * 𝔏 +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have h2 : ((4 : ℕ) / 2 : ℝ) = 2 := by norm_num
  exact fixedDesignRisk_le_of_hasLocalEntropy_two ((convex_convexClass _).starConvex hf₀) hlse
    hσ (pos_of_isGridDesign_sublattice hT hx) (le_max_left _ _)
    ((empNorm_nonneg x f₀ a₀).trans h𝔏) fun _t ht => by
      have h := (hasLocalEntropy_sublattice (by norm_num) hT hx ha₀ h𝔏 ht).mono_const
        (le_max_right 1 (sublatticeEntropyConst N (cosetReps T δ D).card n))
      rwa [h2] at h

/-- **Existence of a least squares selection on the grid of a sublattice parallelepiped** (the
hypothesis `hlse` of the risk bounds above). -/
theorem exists_isLSE_selection_sublattice {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (parallelepipedDomain N T) δ x) :
    ∃ est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
      ∀ Y, IsLSE (convexClass (parallelepipedDomain N T)) x Y (est Y) :=
  exists_isLSE_selection_parallelepiped hx

end SublatticeRates

/-! ### Integer matrices with nonzero determinant -/

section IntMatrix

variable {d : ℕ}

/-- `(det B) z = adj(B) (Bz)` coordinatewise, for an integer matrix `B`. -/
theorem intMatrix_det_mul_apply (B : Matrix (Fin d) (Fin d) ℤ) (z : EuclideanSpace ℝ (Fin d))
    (l : Fin d) :
    (B.det : ℝ) * z l = ∑ i, (B.adjugate l i : ℝ) * intMatrixLinearMap B z i := by
  have key : ∀ j, ∑ i, (B.adjugate l i : ℝ) * B i j = if l = j then (B.det : ℝ) else 0 := by
    intro j
    have h := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun (Matrix.adjugate_mul B) l) j)
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
    push_cast at h
    by_cases hlj : l = j
    · simpa [hlj] using h
    · simpa [hlj] using h
  simp only [intMatrixLinearMap_apply, Finset.mul_sum]
  calc (B.det : ℝ) * z l = ∑ j, (if l = j then (B.det : ℝ) else 0) * z j := by simp
    _ = ∑ j, (∑ i, (B.adjugate l i : ℝ) * B i j) * z j := by simp only [key]
    _ = ∑ i, ∑ j, (B.adjugate l i : ℝ) * (B i j * z j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring

theorem intMatrixLinearMap_injective {B : Matrix (Fin d) (Fin d) ℤ} (hB : B.det ≠ 0) :
    Function.Injective (intMatrixLinearMap B) := by
  intro z w hzw
  have hB' : (B.det : ℝ) ≠ 0 := by exact_mod_cast hB
  ext l
  have h1 := intMatrix_det_mul_apply B z l
  have h2 := intMatrix_det_mul_apply B w l
  rw [hzw, ← h2] at h1
  exact mul_left_cancel₀ hB' h1

/-- **The affine map `z ↦ δ(Bz + p)`** of an integer matrix `B` with `det B ≠ 0`, an integer
vector `p` and a spacing `δ ≠ 0`, as an affine equivalence of `ℝᵈ`. For `|det B| = 1` this is
`latticeAffineEquiv`. -/
noncomputable def intMatrixAffineEquiv {B : Matrix (Fin d) (Fin d) ℤ} (hB : B.det ≠ 0)
    (p : Fin d → ℤ) {δ : ℝ} (hδ : δ ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((LinearEquiv.ofInjectiveEndo (intMatrixLinearMap B) (intMatrixLinearMap_injective hB)).trans
    (LinearEquiv.smulOfNeZero ℝ _ δ hδ)).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ _ (δ • WithLp.toLp 2 fun i => (p i : ℝ)))

theorem intMatrixAffineEquiv_apply {B : Matrix (Fin d) (Fin d) ℤ} (hB : B.det ≠ 0)
    (p : Fin d → ℤ) {δ : ℝ} (hδ : δ ≠ 0) (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    intMatrixAffineEquiv hB p hδ z i = δ * (∑ j, (B i j : ℝ) * z j + p i) := by
  simp [intMatrixAffineEquiv, intMatrixLinearMap_apply, mul_add, add_comm]

/-- **`z ↦ δ(Bz + p)` is a sublattice map with `D = |det B|`**: it carries `ℤᵈ` into `δℤᵈ`,
and `δ(Bz + p) ∈ δℤᵈ` gives `Bz ∈ ℤᵈ`, so `z = adj(B)(Bz)/det B ∈ (1/|det B|)ℤᵈ`. -/
theorem isSublatticeMap_intMatrixAffineEquiv {B : Matrix (Fin d) (Fin d) ℤ} (hB : B.det ≠ 0)
    (p : Fin d → ℤ) {δ : ℝ} (hδ : δ ≠ 0) :
    IsSublatticeMap (intMatrixAffineEquiv hB p hδ) δ B.det.natAbs where
  pos := Int.natAbs_pos.2 hB
  map_int z hz i := by
    obtain ⟨m, hm⟩ := intMatrixLinearMap_mem_gridSet_one B hz i
    refine ⟨m + p i, ?_⟩
    rw [intMatrixAffineEquiv_apply, ← intMatrixLinearMap_apply, hm]
    push_cast
    ring
  preimage_subset z hz l := by
    have hu : ∀ i, ∃ u : ℤ, intMatrixLinearMap B z i = u := by
      intro i
      obtain ⟨k, hk⟩ := hz i
      rw [intMatrixAffineEquiv_apply] at hk
      refine ⟨k - p i, ?_⟩
      rw [intMatrixLinearMap_apply]
      push_cast
      have := mul_left_cancel₀ hδ (hk.trans (mul_comm _ _))
      linarith
    choose u hu using hu
    have hdet := intMatrix_det_mul_apply B z l
    simp only [hu] at hdet
    refine ⟨Int.sign B.det * ∑ i, B.adjugate l i * u i, ?_⟩
    have hN : ((B.det.natAbs : ℕ) : ℝ) = ((Int.sign B.det * B.det : ℤ) : ℝ) := by
      rw [Int.sign_mul_self_eq_natAbs]
      exact (Int.cast_natCast _).symm
    have hN0 : ((B.det.natAbs : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.2 hB
    rw [mul_one_div, eq_div_iff hN0, hN, Int.cast_mul, Int.cast_mul, Int.cast_sum]
    simp only [Int.cast_mul]
    rw [← hdet]
    ring

end IntMatrix

section IntMatrixCard

variable {d : ℕ}

theorem exists_int_of_intMatrixAffineEquiv_mem {B : Matrix (Fin d) (Fin d) ℤ} (hB : B.det ≠ 0)
    {p : Fin d → ℤ} {δ : ℝ} (hδ : δ ≠ 0) {z : EuclideanSpace ℝ (Fin d)}
    (hz : intMatrixAffineEquiv hB p hδ z ∈ gridSet d δ) :
    ∃ u : Fin d → ℤ, ∀ i, intMatrixLinearMap B z i = u i := by
  choose k hk using hz
  refine ⟨fun i => k i - p i, fun i => ?_⟩
  have h := hk i
  rw [intMatrixAffineEquiv_apply] at h
  rw [intMatrixLinearMap_apply]
  push_cast
  have := mul_left_cancel₀ hδ (h.trans (mul_comm _ _))
  linarith

theorem intMatrixLinearMap_toLp_intCast (B : Matrix (Fin d) (Fin d) ℤ) (m : Fin d → ℤ)
    (i : Fin d) :
    intMatrixLinearMap B (WithLp.toLp 2 fun j => (m j : ℝ)) i = ((B.mulVec m i : ℤ) : ℝ) := by
  rw [intMatrixLinearMap_apply]
  simp [Matrix.mulVec, dotProduct]

/-- `|ℤᵈ / Bℤᵈ| = |det B|` for an integer matrix with `det B ≠ 0`. -/
theorem natCard_quotient_range_mulVecLin {B : Matrix (Fin d) (Fin d) ℤ} (hB : B.det ≠ 0) :
    Nat.card ((Fin d → ℤ) ⧸ LinearMap.range B.mulVecLin) = B.det.natAbs := by
  have hinj : Function.Injective B.mulVecLin := by
    intro u v huv
    have h : B.adjugate.mulVec (B.mulVec u) = B.adjugate.mulVec (B.mulVec v) := by
      simpa using congrArg B.adjugate.mulVec huv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h
    exact smul_right_injective _ hB h
  rw [← Submodule.natAbs_det_equiv (LinearMap.range B.mulVecLin)
    (LinearEquiv.ofInjective B.mulVecLin hinj)]
  have : (LinearMap.range B.mulVecLin).subtype ∘ₗ AddMonoidHom.toIntLinearMap
      ((LinearEquiv.ofInjective B.mulVecLin hinj : (Fin d → ℤ) ≃ₗ[ℤ] _) :
        (Fin d → ℤ) →+ LinearMap.range B.mulVecLin) = B.mulVecLin := by
    ext u i
    rfl
  rw [this, Matrix.det_mulVecLin]

/-- **At most `|det B|` coset representatives** for `z ↦ δ(Bz + p)`: `r ↦ Br mod Bℤᵈ` is
injective on the representatives, and `|ℤᵈ / Bℤᵈ| = |det B|`. Hence the grid of
`δ(B ∏ₖ [0, Nₖ] + p)` is a union of at most `|det B|` translated box grids. -/
theorem card_cosetReps_intMatrixAffineEquiv_le {B : Matrix (Fin d) (Fin d) ℤ} (hB : B.det ≠ 0)
    (p : Fin d → ℤ) {δ : ℝ} (hδ : δ ≠ 0) :
    (cosetReps (intMatrixAffineEquiv hB p hδ) δ B.det.natAbs).card ≤ B.det.natAbs := by
  classical
  set R := cosetReps (intMatrixAffineEquiv hB p hδ) δ B.det.natAbs
  have hu : ∀ r : R, ∃ u : Fin d → ℤ, ∀ i, intMatrixLinearMap B r.1 i = u i := fun r =>
    exists_int_of_intMatrixAffineEquiv_mem hB hδ (mem_cosetReps.1 r.2).2
  choose u hu using hu
  have hcard := natCard_quotient_range_mulVecLin hB
  have : Finite ((Fin d → ℤ) ⧸ LinearMap.range B.mulVecLin) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Int.natAbs_ne_zero.2 hB)
  let f : R → (Fin d → ℤ) ⧸ LinearMap.range B.mulVecLin := fun r => Submodule.Quotient.mk (u r)
  have hf : Function.Injective f := by
    intro r r' h
    obtain ⟨m, hm⟩ := (Submodule.Quotient.eq _).1 h
    have hlin : intMatrixLinearMap B (r.1 - r'.1) =
        intMatrixLinearMap B (WithLp.toLp 2 fun j => (m j : ℝ)) := by
      ext i
      rw [map_sub, PiLp.sub_apply, hu r i, hu r' i, intMatrixLinearMap_toLp_intCast,
        show B.mulVec m = B.mulVecLin m from rfl, hm]
      simp
    have hdiff := intMatrixLinearMap_injective hB hlin
    refine Subtype.ext (PiLp.ext fun k => ?_)
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v k) hdiff
    simp only [PiLp.sub_apply] at hk
    have h1 := cosetReps_bounds r.2 k
    have h2 := cosetReps_bounds r'.2 k
    have e1 : Int.fract (r.1 k) = r.1 k := Int.fract_eq_self.2 h1
    have e2 : Int.fract (r'.1 k) = r'.1 k := Int.fract_eq_self.2 h2
    have hrk : r.1 k = r'.1 k + m k := by linarith
    rw [← e1, ← e2, hrk, Int.fract_add_intCast]
  calc R.card = Nat.card R := (Nat.card_eq_finsetCard R).symm
    _ ≤ Nat.card ((Fin d → ℤ) ⧸ LinearMap.range B.mulVecLin) := Nat.card_le_card_of_injective f hf
    _ = B.det.natAbs := hcard

end IntMatrixCard

/-! ### Enumerations of grids -/

section Enum

variable {d : ℕ}

/-- An enumeration of a finite set of grid points. -/
noncomputable def finsetEnum (s : Finset (EuclideanSpace ℝ (Fin d))) :
    Fin s.card → EuclideanSpace ℝ (Fin d) :=
  fun i => (s.equivFin.symm i : EuclideanSpace ℝ (Fin d))

/-- If a finite set `s` is `δℤᵈ ∩ Ω`, its enumeration is a grid design of `Ω`. -/
theorem isGridDesign_finsetEnum {s : Finset (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ} (hs : (s : Set _) = gridSet d δ ∩ Ω) :
    IsGridDesign Ω δ (finsetEnum s) := by
  refine ⟨fun i j h => s.equivFin.symm.injective (Subtype.ext h), ?_⟩
  rw [← hs]
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact (s.equivFin.symm i).2
  · intro hz
    exact ⟨s.equivFin ⟨z, hz⟩, by simp [finsetEnum]⟩

end Enum

/-! ### Non-vacuity: a lattice square of determinant 2 -/

section SublatticeExample

/-- The matrix `[[1, 1], [−1, 1]]`, of determinant `2`. -/
def diamondMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; -1, 1]

theorem det_diamondMatrix : diamondMatrix.det = 2 := by
  simp [diamondMatrix, Matrix.det_fin_two_of]

theorem diamondMatrix_det_ne_zero : diamondMatrix.det ≠ 0 := by
  rw [det_diamondMatrix]
  norm_num

/-- The map `z ↦ (z₀ + z₁, z₁ − z₀)`, which carries `ℤ²` onto the index-2 sublattice
`{w : w₀ + w₁ even}`. -/
noncomputable def diamondEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  intMatrixAffineEquiv diamondMatrix_det_ne_zero 0 one_ne_zero

theorem isSublatticeMap_diamondEquiv :
    IsSublatticeMap diamondEquiv 1 diamondMatrix.det.natAbs :=
  isSublatticeMap_intMatrixAffineEquiv _ _ _

/-- The two coset representatives `0` and `(1/2, 1/2)`: the grid `ℤ² ∩ diamondEquiv([0, 3]²)` of
the tilted square with vertices `0`, `(3, −3)`, `(6, 0)`, `(3, 3)` is the union of two
translated box grids, exactly two in this construction (the coset count is `|det B| = 2`). -/
theorem card_cosetReps_diamondEquiv :
    (cosetReps diamondEquiv 1 diamondMatrix.det.natAbs).card = 2 := by
  classical
  have hD : diamondMatrix.det.natAbs = 2 := by rw [det_diamondMatrix]; rfl
  refine le_antisymm ?_ ?_
  · have := card_cosetReps_intMatrixAffineEquiv_le diamondMatrix_det_ne_zero 0
      (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [hD] at this ⊢
    exact this
  · set h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ cosetReps diamondEquiv 1
        diamondMatrix.det.natAbs := by
      refine mem_cosetReps.2 ⟨⟨fun _ => ⟨0, by rw [hD]; norm_num⟩, ?_⟩,
        isSublatticeMap_diamondEquiv.map_int 0 (zero_mem_gridSet 1)⟩
      ext k
      simp
    have hh : h ∈ cosetReps diamondEquiv 1 diamondMatrix.det.natAbs := by
      refine mem_cosetReps.2 ⟨⟨fun _ => ⟨1, by rw [hD]; norm_num⟩, ?_⟩, ?_⟩
      · ext k
        fin_cases k <;> simp [h, hD]
      · intro i
        fin_cases i
        · exact ⟨1, by simp [diamondEquiv, intMatrixAffineEquiv_apply, diamondMatrix, h,
            Fin.sum_univ_two]; norm_num⟩
        · exact ⟨0, by simp [diamondEquiv, intMatrixAffineEquiv_apply, diamondMatrix, h,
            Fin.sum_univ_two]⟩
    have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ h := by
      intro he
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he
      simp [h] at this
    have hsub : ({0, h} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆
        cosetReps diamondEquiv 1 diamondMatrix.det.natAbs := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact h0
      · rw [Finset.mem_singleton.1 hw]
        exact hh
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this

/-- The grid of the tilted square `diamondEquiv([0, 3]²)`, as a union of translated box grids. -/
noncomputable abbrev diamondPoints : Finset (EuclideanSpace ℝ (Fin 2)) :=
  boxCoverPoints (fun r : SublatticeIndex ![3, 3] diamondEquiv 1 diamondMatrix.det.natAbs =>
    sublatticeSides ![3, 3] r.1) (fun r => sublatticePieceMap diamondEquiv r.1)

theorem isGridDesign_diamondPoints :
    IsGridDesign (parallelepipedDomain ![3, 3] diamondEquiv) 1 (finsetEnum diamondPoints) :=
  isGridDesign_finsetEnum (coe_boxCoverPoints_sublattice ![3, 3] isSublatticeMap_diamondEquiv)

/-- **Non-vacuity**: on the grid of the tilted square `diamondEquiv([0, 3]²)` (spacing `δ = 1`;
its edge vectors `(1, −1)`, `(1, 1)` span a sublattice of index `2`, so the grid is not the
image of a box grid under a lattice affine equivalence), for the affine `f₀ = 1` against
`a₀ = 0` (`𝔏 = 1`), some least squares selection exists and obeys the bound of
`fixedDesignRisk_sublattice_le_of_le_three`, with two coset representatives; the domain is a
polytope of the form (14). -/
example (σ : ℝ) (hσ : 0 < σ) :
    IsSlabDomain 2 (parallelepipedDomain ![3, 3] diamondEquiv) ∧
    (cosetReps diamondEquiv 1 diamondMatrix.det.natAbs).card = 2 ∧
    ∃ est : (Fin diamondPoints.card → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ Y, IsLSE (convexClass (parallelepipedDomain ![3, 3] diamondEquiv))
        (finsetEnum diamondPoints) Y (est Y)) ∧
      empNorm (finsetEnum diamondPoints) (fun _ => 1) 0 = 1 ∧
      fixedDesignRisk (finsetEnum diamondPoints) σ est (fun _ => 1) ≤ ENNReal.ofReal
        (64 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
            √(max 1 (sublatticeEntropyConst ![3, 3] 2 diamondPoints.card)) /
              √(diamondPoints.card : ℝ)) ^ 2 +
          (8 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
            √(max 1 (sublatticeEntropyConst ![3, 3] 2 diamondPoints.card)) /
              √(diamondPoints.card : ℝ)) *
            (1 : ℝ) ^ (((2 : ℕ) / 2 : ℝ) / 2)) ^ (4 / (2 + ((2 : ℕ) / 2 : ℝ))) +
          16 * Real.pi ^ 2 * σ ^ 2 / diamondPoints.card) := by
  have hx := isGridDesign_diamondPoints
  obtain ⟨est, hest⟩ := exists_isLSE_selection_sublattice hx
  have hn := pos_of_isGridDesign_sublattice isSublatticeMap_diamondEquiv hx
  have hn' : (diamondPoints.card : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hL : empNorm (finsetEnum diamondPoints) (fun _ => 1) 0 = 1 := by
    simp [empNorm, empSq, hn']
  have hc := card_cosetReps_diamondEquiv
  refine ⟨isSlabDomain_parallelepipedDomain _ _, hc, est, hest, hL, ?_⟩
  have h := fixedDesignRisk_sublattice_le_of_le_three (by norm_num) (by norm_num)
    isSublatticeMap_diamondEquiv hx (convexOn_const 1 (convex_parallelepipedDomain _ _))
    (concaveOn_const 0 (convex_parallelepipedDomain _ _)) hL.le hest hσ
  rwa [hc] at h

end SublatticeExample

/-! ### Lattice triangles -/

section Triangle

/-- The standard triangle `{z ∈ ℝ² : z₀ ≥ 0, z₁ ≥ 0, z₀ + z₁ ≤ N}`. -/
def triangleDomain (N : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ N}

theorem convex_triangleDomain (N : ℕ) : Convex ℝ (triangleDomain N) := by
  intro z hz w hw a b ha hb hab
  simp only [triangleDomain, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  refine ⟨add_nonneg (mul_nonneg ha hz.1) (mul_nonneg hb hw.1),
    add_nonneg (mul_nonneg ha hz.2.1) (mul_nonneg hb hw.2.1), ?_⟩
  nlinarith [hz.2.2, hw.2.2]

/-- The three unimodular integer matrices `1`, `[[−1, −1], [0, 1]]`, `[[1, 0], [−1, −1]]`, each
its own inverse. -/
def triangleMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1, 0; 0, 1], !![-1, -1; 0, 1], !![1, 0; -1, -1]]

theorem triangleMatrix_mul_self (k : Fin 3) : triangleMatrix k * triangleMatrix k = 1 := by
  fin_cases k <;> decide

/-- The integer shifts `0`, `(N, 0)`, `(0, N)`. -/
def triangleShift (N : ℕ) : Fin 3 → Fin 2 → ℤ := ![![0, 0], ![N, 0], ![0, N]]

/-- The three lattice affine equivalences `z ↦ z`, `z ↦ (N − z₀ − z₁, z₁)`,
`z ↦ (z₀, N − z₀ − z₁)`; they carry the square `[0, ⌊N/2⌋]²` onto the parallelograms at the
three vertices of the triangle spanned by half its edges. -/
noncomputable def triangleMap (N : ℕ) (k : Fin 3) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  latticeAffineEquiv (triangleMatrix_mul_self k) (triangleShift N k) one_ne_zero

theorem triangleMap_zero_apply (N : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    triangleMap N 0 z 0 = z 0 ∧ triangleMap N 0 z 1 = z 1 := by
  simp [triangleMap, latticeAffineEquiv_apply, triangleMatrix, triangleShift, Fin.sum_univ_two]

theorem triangleMap_one_apply (N : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    triangleMap N 1 z 0 = N - z 0 - z 1 ∧ triangleMap N 1 z 1 = z 1 := by
  simp [triangleMap, latticeAffineEquiv_apply, triangleMatrix, triangleShift, Fin.sum_univ_two]
  ring

theorem triangleMap_two_apply (N : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    triangleMap N 2 z 0 = z 0 ∧ triangleMap N 2 z 1 = N - z 0 - z 1 := by
  simp [triangleMap, latticeAffineEquiv_apply, triangleMatrix, triangleShift, Fin.sum_univ_two]
  ring

/-- The three vertex parallelograms `triangleMap N k ([0, ⌊N/2⌋]²)` lie in the triangle. -/
theorem image_triangleMap_subset (N : ℕ) (k : Fin 3) :
    triangleMap N k '' rectGridDomain ![N / 2, N / 2] ⊆ triangleDomain N := by
  rintro _ ⟨z, hz, rfl⟩
  have h0 : z 0 ∈ Icc (0 : ℝ) (N / 2 : ℕ) := hz 0
  have h1 : z 1 ∈ Icc (0 : ℝ) (N / 2 : ℕ) := hz 1
  have hN : ((N / 2 : ℕ) : ℝ) * 2 ≤ N := by exact_mod_cast Nat.div_mul_le_self N 2
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · obtain ⟨e0, e1⟩ := triangleMap_zero_apply N z
    exact ⟨by rw [e0]; exact h0.1, by rw [e1]; exact h1.1,
      by rw [e0, e1]; linarith [h0.2, h1.2]⟩
  · obtain ⟨e0, e1⟩ := triangleMap_one_apply N z
    exact ⟨by rw [e0]; linarith [h0.2, h1.2], by rw [e1]; exact h1.1,
      by rw [e0, e1]; linarith [h0.1]⟩
  · obtain ⟨e0, e1⟩ := triangleMap_two_apply N z
    exact ⟨by rw [e0]; exact h0.1, by rw [e1]; linarith [h0.2, h1.2],
      by rw [e0, e1]; linarith [h1.1]⟩

/-- **The integer points of the triangle are covered by the three vertex parallelograms**:
every `z ∈ ℤ²` with `z₀, z₁ ≥ 0`, `z₀ + z₁ ≤ N` is `triangleMap N k m` for some `k` and some
`m ∈ {0, …, ⌊N/2⌋}²` (at most one coordinate of `z` exceeds `⌊N/2⌋`). -/
theorem exists_triangleMap_eq {N : ℕ} {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ gridSet 2 1)
    (ht : z ∈ triangleDomain N) :
    ∃ k : Fin 3, ∃ m ∈ rectGridPoints ![N / 2, N / 2], triangleMap N k m = z := by
  obtain ⟨a, ha⟩ := hz 0
  obtain ⟨b, hb⟩ := hz 1
  rw [mul_one] at ha hb
  obtain ⟨t0, t1, t2⟩ := ht
  rw [ha] at t0 t2
  rw [hb] at t1 t2
  have ia : 0 ≤ a := Int.cast_le.1 (by simpa using t0 : ((0 : ℤ) : ℝ) ≤ (a : ℝ))
  have ib : 0 ≤ b := Int.cast_le.1 (by simpa using t1 : ((0 : ℤ) : ℝ) ≤ (b : ℝ))
  have iab : a + b ≤ N :=
    Int.cast_le.1 (by push_cast; linarith : ((a + b : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ))
  have hh1 : ((N / 2 : ℕ) : ℤ) * 2 ≤ N := by exact_mod_cast Nat.div_mul_le_self N 2
  have hh2 : (N : ℤ) ≤ ((N / 2 : ℕ) : ℤ) * 2 + 1 := by
    have := Nat.lt_div_mul_add (a := N) (b := 2) two_pos
    omega
  set h : ℕ := N / 2 with hh
  have hz_eq : z = WithLp.toLp 2 ![(a : ℝ), (b : ℝ)] := by
    ext i
    fin_cases i
    · simpa using ha
    · simpa using hb
  have mem : ∀ u v : ℤ, 0 ≤ u → u ≤ h → 0 ≤ v → v ≤ h →
      WithLp.toLp 2 ![(u : ℝ), (v : ℝ)] ∈ rectGridPoints ![h, h] := by
    intro u v hu0 hu1 hv0 hv1
    refine mem_rectGridPoints_iff.2 ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · exact ⟨u, by simp⟩
      · exact ⟨v, by simp⟩
    · fin_cases i
      · exact ⟨by simpa using (by exact_mod_cast hu0 : (0 : ℝ) ≤ u),
          by simpa using (by exact_mod_cast hu1 : (u : ℝ) ≤ (h : ℤ))⟩
      · exact ⟨by simpa using (by exact_mod_cast hv0 : (0 : ℝ) ≤ v),
          by simpa using (by exact_mod_cast hv1 : (v : ℝ) ≤ (h : ℤ))⟩
  by_cases hA : a ≤ h
  · by_cases hB : b ≤ h
    · refine ⟨0, _, mem a b ia hA ib hB, ?_⟩
      rw [hz_eq]
      ext i
      obtain ⟨e0, e1⟩ := triangleMap_zero_apply N (WithLp.toLp 2 ![(a : ℝ), (b : ℝ)])
      fin_cases i
      · simpa using e0
      · simpa using e1
    · refine ⟨2, _, mem a (N - a - b) ia hA (by omega) (by omega), ?_⟩
      rw [hz_eq]
      ext i
      obtain ⟨e0, e1⟩ := triangleMap_two_apply N
        (WithLp.toLp 2 ![(a : ℝ), ((N - a - b : ℤ) : ℝ)])
      fin_cases i
      · simpa using e0
      · simp only [Fin.reduceFinMk] at e1 ⊢
        rw [e1]
        simp
  · refine ⟨1, _, mem (N - a - b) b (by omega) (by omega) ib (by omega), ?_⟩
    rw [hz_eq]
    ext i
    obtain ⟨e0, e1⟩ := triangleMap_one_apply N (WithLp.toLp 2 ![((N - a - b : ℤ) : ℝ), (b : ℝ)])
    fin_cases i
    · simp only [Fin.zero_eta] at e0 ⊢
      rw [e0]
      simp
      ring
    · simpa using e1

variable {N : ℕ} {T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} {δ : ℝ}

/-- The grid of a lattice triangle `T(triangleDomain N)` (`T` carrying `ℤ²` onto `δℤ²`) is the
union of the grids of the three parallelograms `T(triangleMap N k ([0, ⌊N/2⌋]²))`. -/
theorem coe_boxCoverPoints_triangle (hT : IsGridEquiv T δ) :
    (boxCoverPoints (fun _ : Fin 3 => ![N / 2, N / 2]) (fun k => (triangleMap N k).trans T) :
      Set (EuclideanSpace ℝ (Fin 2))) = gridSet 2 δ ∩ T '' triangleDomain N := by
  rw [hT.gridSet_inter_image]
  ext w
  rw [Finset.mem_coe, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hw⟩
    obtain ⟨m, hm, rfl⟩ := mem_parallelepipedPoints_iff.1 hw
    have hm' := mem_rectGridPoints_iff.1 hm
    refine ⟨triangleMap N k m, ⟨(isGridEquiv_latticeAffineEquiv _ _ _ m).2 hm'.1,
      image_triangleMap_subset N k ⟨m, hm'.2, rfl⟩⟩, rfl⟩
  · rintro ⟨z, ⟨hz, ht⟩, rfl⟩
    obtain ⟨k, m, hm, rfl⟩ := exists_triangleMap_eq hz ht
    exact ⟨k, mem_parallelepipedPoints_iff.2 ⟨m, hm, rfl⟩⟩

theorem parallelepipedDomain_triangle_subset (k : Fin 3) :
    parallelepipedDomain ![N / 2, N / 2] ((triangleMap N k).trans T) ⊆ T '' triangleDomain N := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨triangleMap N k z, image_triangleMap_subset N k ⟨z, hz, rfl⟩, rfl⟩

theorem triangle_overlap (x : EuclideanSpace ℝ (Fin 2)) :
    (10 + 1) ^ 2 * Nat.card {k : Fin 3 //
      x ∈ parallelepipedPoints ![N / 2, N / 2] ((triangleMap N k).trans T)} ≤ 3 * 11 ^ 2 := by
  have := Finite.card_subtype_le (α := Fin 3)
    fun k => x ∈ parallelepipedPoints ![N / 2, N / 2] ((triangleMap N k).trans T)
  have h3 : Nat.card (Fin 3) = 3 := Nat.card_eq_fintype_card.trans (Fintype.card_fin 3)
  calc (10 + 1) ^ 2 * _ ≤ (10 + 1) ^ 2 * Nat.card (Fin 3) := Nat.mul_le_mul_left _ this
    _ = 3 * 11 ^ 2 := by rw [h3]; norm_num

variable (N) in
/-- The constant of (46) on the grid of a lattice triangle with `n` points:
`3 (2 ⌊log₂ ⌊N/2⌋⌋ + 10)² (log((3 · 11² + 1) n + 1) + flatEntropyConst 2 16⁻² 18 · 7 (3 · 11²))`.
-/
noncomputable def triangleEntropyConst (n : ℕ) : ℝ :=
  boxCoverEntropyConst 2 (3 * (2 * Nat.log 2 (N / 2) + 10 : ℝ) ^ 2) (3 * 11 ^ 2) n

theorem pos_of_isGridDesign_triangle (hT : IsGridEquiv T δ) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} (hx : IsGridDesign (T '' triangleDomain N) δ x) :
    0 < n := by
  have h : T 0 ∈ range x := by
    rw [hx.2]
    exact ⟨(hT 0).2 (zero_mem_gridSet 1), 0, ⟨by simp, by simp, by simp⟩, rfl⟩
  obtain ⟨i, -⟩ := h
  exact Fin.pos i

/-- **The entropy bound (46) on the grid of a lattice triangle, with no premise** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2807, display (46), for `d = 2`, the simplex
`Ω = T({z : z₀, z₁ ≥ 0, z₀ + z₁ ≤ N})` with `T` carrying `ℤ²` onto `δℤ²`, a polytope of the
form (14) with `F = 3` slabs (`isSlabDomain_image_triangleDomain`), and its grid design
with spacing `δ`): for every `f₀`, every concave (e.g. affine) `a₀` on `Ω` with
`ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏` and every `t > 0`,
`log N(ε, {g ∈ C(Ω) : ℓ_{Pₙ}(g, f₀) ≤ t}, ℓ_{Pₙ}) ≤ A ((t + 𝔏)/ε)^{d/2}` for
`0 < ε ≤ t + 𝔏`, with `A = triangleEntropyConst N n ≍ (log N)² log n` (the paper has
`C_d (log n)^F = C (log n)³`). The decomposition is not the paper's (Lemma C.7 and the
boundary step): the grid is covered by the grids of the three parallelograms at the vertices
spanned by half the edges, each decomposed as a box grid, with overlap constant `3 · 11²`. -/
theorem hasLocalEntropy_triangle (hT : IsGridEquiv T δ) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} (hx : IsGridDesign (T '' triangleDomain N) δ x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (ha₀ : ConcaveOn ℝ (T '' triangleDomain N) a₀)
    {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {t : ℝ} (ht : 0 < t) :
    HasLocalEntropy (convexClass (T '' triangleDomain N)) x f₀ t (t + 𝔏)
      (triangleEntropyConst N n) ((2 : ℕ) / 2) := by
  have hP : Finset.univ.image x =
      boxCoverPoints (fun _ : Fin 3 => ![N / 2, N / 2]) (fun k => (triangleMap N k).trans T) := by
    rw [← Finset.coe_inj, coe_boxCoverPoints_triangle hT, Finset.coe_image, Finset.coe_univ,
      image_univ, hx.2]
  have h := hasLocalEntropy_boxCover (fun _ : Fin 3 => ![N / 2, N / 2])
    (fun k => (triangleMap N k).trans T) (by norm_num)
    (fun k => parallelepipedDomain_triangle_subset k) (M' := 3 * 11 ^ 2)
    (fun x _ => triangle_overlap x) hx.1 hP ha₀ h𝔏 ht
  refine h.mono_const (le_of_eq ?_)
  unfold triangleEntropyConst
  congr 1
  simp [Fin.prod_univ_two]
  ring

open Real in
/-- **Theorem 3.3 (`d = 2`) on the grid of a lattice triangle, with no entropy premise** (Kur,
Gao, Guntuboyina and Sen (2024), p. 2800, display (21), first case; `x` the grid design with
spacing `δ` of `Ω = T({z : z₀, z₁ ≥ 0, z₀ + z₁ ≤ N})`, `T` carrying `ℤ²` onto `δℤ²`). For
every `f₀` convex on `Ω`, every concave (e.g. affine) `a₀` with `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏`, `σ > 0`
and every least squares selection over `C(Ω)`: with `A = max(1, triangleEntropyConst N n)` and
`c = c'₁ σ √A/√n`, `E ℓ²_{Pₙ}(f̂, f₀) ≤ 64 c² + (8 c 𝔏^{1/2})^{4/3} + 16 π² σ²/n`. As for
parallelepipeds, `f₀ ∈ 𝓕^L(Ω)` is the case `a₀` affine with `ℓ_{Pₙ}(f₀, a₀) ≤ L`, `𝔏 = L`,
and the bound holds for every `N`, with no threshold `n ≥ N_{d,σ/L}`. -/
theorem fixedDesignRisk_triangle_le (hT : IsGridEquiv T δ) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} (hx : IsGridDesign (T '' triangleDomain N) δ x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hf₀ : f₀ ∈ convexClass (T '' triangleDomain N))
    (ha₀ : ConcaveOn ℝ (T '' triangleDomain N) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏)
    {σ : ℝ} {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (T '' triangleDomain N)) x Y (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (64 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
          √(max 1 (triangleEntropyConst N n)) / √n) ^ 2 +
        (8 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
          √(max 1 (triangleEntropyConst N n)) / √n) *
          𝔏 ^ (((2 : ℕ) / 2 : ℝ) / 2)) ^ (4 / (2 + ((2 : ℕ) / 2 : ℝ))) +
        16 * π ^ 2 * σ ^ 2 / n) :=
  fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two (convex_convexClass _) hf₀ hlse hσ
    (pos_of_isGridDesign_triangle hT hx) (le_max_left _ _) (by norm_num) (by norm_num)
    ((empNorm_nonneg x f₀ a₀).trans h𝔏)
    fun _t ht => (hasLocalEntropy_triangle hT hx ha₀ h𝔏 ht).mono_const (le_max_right _ _)

/-- **Existence of a least squares selection on the grid of a lattice triangle**. -/
theorem exists_isLSE_selection_triangle {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hx : IsGridDesign (T '' triangleDomain N) δ x) :
    ∃ est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ,
      ∀ Y, IsLSE (convexClass (T '' triangleDomain N)) x Y (est Y) :=
  exists_isLSE_selection_convexClass ((convex_triangleDomain N).affine_image T.toAffineMap)
    fun i => by
      have : x i ∈ range x := mem_range_self i
      rw [hx.2] at this
      exact this.2

/-- **Slabs pulled back by an affine equivalence are slabs**: for an affine equivalence `S` of
`ℝᵈ` and nonzero `cᵢ`, the set `{w : loᵢ ≤ ⟨cᵢ, S w⟩ ≤ hiᵢ for all i}` is of the form (14)
(p. 2798) with `F` slabs, the normals being the normalized vectors representing
`w ↦ ⟨cᵢ, L w⟩`, `L` the linear part of `S`. -/
theorem isSlabDomain_of_affineEquiv {d F : ℕ}
    (S : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin F → EuclideanSpace ℝ (Fin d)) (hc : ∀ i, c i ≠ 0) (lo hi : Fin F → ℝ) :
    IsSlabDomain F
      {w | ∀ i, lo i ≤ inner ℝ (c i) (S w) ∧ inner ℝ (c i) (S w) ≤ hi i} := by
  set L := S.toAffineMap.linear with hL
  have hdecomp : ∀ w, S w = L w + S 0 := by
    intro w
    have h := S.toAffineMap.linear_apply_vsub w 0
    simp only [vsub_eq_sub, sub_zero, AffineEquiv.coe_toAffineMap] at h
    rw [← hL] at h
    rw [h]
    simp
  let ℓ : Fin F → StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := fun i =>
    (innerSL ℝ (c i)).comp (LinearMap.toContinuousLinearMap L)
  let a : Fin F → EuclideanSpace ℝ (Fin d) := fun i =>
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (ℓ i)
  have ha : ∀ i w, inner ℝ (a i) w = inner ℝ (c i) (L w) := fun i w => by
    simp [a, ℓ, InnerProductSpace.toDual_symm_apply]
  have ha0 : ∀ i, a i ≠ 0 := by
    intro i hi0
    have h1 := ha i (S.symm (c i + S 0))
    rw [hi0, inner_zero_left] at h1
    have h2 := hdecomp (S.symm (c i + S 0))
    rw [AffineEquiv.apply_symm_apply] at h2
    have h3 : L (S.symm (c i + S 0)) = c i := by
      have := congrArg (· - S 0) h2
      simpa using this.symm
    rw [h3] at h1
    exact hc i (inner_self_eq_zero.1 h1.symm)
  have hpos : ∀ i, 0 < ‖a i‖ := fun i => norm_pos_iff.2 (ha0 i)
  refine ⟨fun i => (‖a i‖⁻¹ : ℝ) • a i, fun i => (lo i - inner ℝ (c i) (S 0)) / ‖a i‖,
    fun i => (hi i - inner ℝ (c i) (S 0)) / ‖a i‖, fun i => norm_smul_inv_norm (ha0 i), ?_⟩
  ext w
  simp only [mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  rw [real_inner_smul_left, ha, inv_mul_eq_div, div_le_div_iff_of_pos_right (hpos i),
    div_le_div_iff_of_pos_right (hpos i), hdecomp, inner_add_right]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- **A lattice triangle is a polytope of the form (14) with `F = 3` slabs** (display (14),
p. 2798): for every affine equivalence `T` of `ℝ²`, `T({z₀, z₁ ≥ 0, z₀ + z₁ ≤ N})` is the
intersection of the slabs `0 ≤ z₀ ≤ N`, `0 ≤ z₁ ≤ N`, `0 ≤ z₀ + z₁ ≤ N` in the coordinates
`z = T⁻¹ w`. -/
theorem isSlabDomain_image_triangleDomain (N : ℕ)
    (T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsSlabDomain 3 (T '' triangleDomain N) := by
  set c : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![EuclideanSpace.single 0 1,
    EuclideanSpace.single 1 1, EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1] with hc
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0 + v 1) h
    fin_cases i <;> simp [c] at this
  have hin : ∀ u : EuclideanSpace ℝ (Fin 2), inner ℝ (c 0) u = u 0 ∧ inner ℝ (c 1) u = u 1 ∧
      inner ℝ (c 2) u = u 0 + u 1 := by
    intro u
    simp [c, inner_add_left, EuclideanSpace.inner_single_left]
  convert isSlabDomain_of_affineEquiv T.symm c hc0 (fun _ => 0) (fun _ => N) using 1
  ext w
  simp only [mem_ofPred_eq]
  rw [show w ∈ T '' triangleDomain N ↔ T.symm w ∈ triangleDomain N from
    ⟨fun ⟨z, hz, h⟩ => by rw [← h, AffineEquiv.symm_apply_apply]; exact hz,
      fun h => ⟨T.symm w, h, AffineEquiv.apply_symm_apply _ _⟩⟩]
  obtain ⟨e0, e1, e2⟩ := hin (T.symm w)
  simp only [triangleDomain, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · simp only [Fin.zero_eta]; rw [e0]; exact ⟨h0, by linarith⟩
    · simp only [Fin.mk_one]; rw [e1]; exact ⟨h1, by linarith⟩
    · simp only [Fin.reduceFinMk]; rw [e2]; exact ⟨by linarith, h2⟩
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [e0] at h0
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨h0.1, h1.1, h2.2⟩

end Triangle

/-! ### Non-vacuity: an oblique lattice triangle -/

section TriangleExample

/-- The grid of the oblique triangle `shearEquiv({z₀, z₁ ≥ 0, z₀ + z₁ ≤ 6})`. -/
noncomputable abbrev shearTrianglePoints : Finset (EuclideanSpace ℝ (Fin 2)) :=
  boxCoverPoints (fun _ : Fin 3 => ![6 / 2, 6 / 2]) (fun k => (triangleMap 6 k).trans shearEquiv)

/-- **Non-vacuity**: on the grid of the oblique triangle `shearEquiv({z₀, z₁ ≥ 0,
z₀ + z₁ ≤ 6})` (vertices `0`, `(6/10, 0)`, `(6/10, 6/10)`, spacing `δ = 1/10`), a polytope of
the form (14) with `F = 3`, for the affine `f₀ = 1` against `a₀ = 0` (`𝔏 = 1`), some least
squares selection exists and obeys the bound of `fixedDesignRisk_triangle_le`. -/
example (σ : ℝ) (hσ : 0 < σ) :
    IsSlabDomain 3 (shearEquiv '' triangleDomain 6) ∧
    ∃ est : (Fin shearTrianglePoints.card → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ Y, IsLSE (convexClass (shearEquiv '' triangleDomain 6))
        (finsetEnum shearTrianglePoints) Y (est Y)) ∧
      empNorm (finsetEnum shearTrianglePoints) (fun _ => 1) 0 = 1 ∧
      fixedDesignRisk (finsetEnum shearTrianglePoints) σ est (fun _ => 1) ≤ ENNReal.ofReal
        (64 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
            √(max 1 (triangleEntropyConst 6 shearTrianglePoints.card)) /
              √(shearTrianglePoints.card : ℝ)) ^ 2 +
          (8 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
            √(max 1 (triangleEntropyConst 6 shearTrianglePoints.card)) /
              √(shearTrianglePoints.card : ℝ)) *
            (1 : ℝ) ^ (((2 : ℕ) / 2 : ℝ) / 2)) ^ (4 / (2 + ((2 : ℕ) / 2 : ℝ))) +
          16 * Real.pi ^ 2 * σ ^ 2 / shearTrianglePoints.card) := by
  have hx : IsGridDesign (shearEquiv '' triangleDomain 6) (1 / 10)
      (finsetEnum shearTrianglePoints) :=
    isGridDesign_finsetEnum (coe_boxCoverPoints_triangle isGridEquiv_shearEquiv)
  obtain ⟨est, hest⟩ := exists_isLSE_selection_triangle hx
  have hconv : Convex ℝ (shearEquiv '' triangleDomain 6) :=
    (convex_triangleDomain 6).affine_image shearEquiv.toAffineMap
  have hn := pos_of_isGridDesign_triangle isGridEquiv_shearEquiv hx
  have hn' : (shearTrianglePoints.card : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hL : empNorm (finsetEnum shearTrianglePoints) (fun _ => 1) 0 = 1 := by
    simp [empNorm, empSq, hn']
  exact ⟨isSlabDomain_image_triangleDomain 6 shearEquiv, est, hest, hL,
    fixedDesignRisk_triangle_le isGridEquiv_shearEquiv hx
      (convexOn_const 1 hconv) (concaveOn_const 0 hconv) hL.le hest hσ⟩

end TriangleExample

end EmpiricalProcess.ConvexRegression
