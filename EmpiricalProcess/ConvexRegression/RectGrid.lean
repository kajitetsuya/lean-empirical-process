/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.ConvexRegression.Decomposition

/-!
# Kur, Gao, Guntuboyina and Sen (2024): the grids of rectangular boxes

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815: the entropy bound (46)
(p. 2807) and Theorem 3.3 (p. 2800, display (21)) for the grid design of Section 2.2
(display (15), `δ = 1`) of a rectangular box `∏ₖ [0, Nₖ] ⊆ ℝᵈ` with arbitrary integer side
lengths `N₀, …, N_{d−1} ≥ 0`. A box is a polytope of the form (14) with `F = d` slabs. The
cube `[0, N]ᵈ` (all sides equal) is treated in `ConvexRegression/Decomposition.lean`; here the
product decomposition `boxDecomposition` is applied to the dyadic decompositions of
`{0, 1, …, Nₖ}` with different `Nₖ`, whose constants do not depend on `Nₖ`.

## Main results

* `rectGridDecomposition`, `card_rectGridDecomposition_le`: a flat decomposition of the grid
  `∏ₖ {0, 1, …, Nₖ}` with at most `∏ₖ (2 ⌊log₂ Nₖ⌋ + 10)` pieces and exceptional points.
* `isGridDesign_rectGridEnum`, `image_eq_rectGridPoints_of_isGridDesign`: the paper's grid design
  (`IsGridDesign`, `δ = 1`) of the box is an enumeration of `∏ₖ {0, …, Nₖ}`, and one exists.
* `hasLocalEntropy_rectGrid`: **(46) on the grid of the box**, every `d ≥ 1`, with
  `A = rectGridEntropyConst N ≍ (∏ₖ log(Nₖ + 2)) log n`.
* `fixedDesignRisk_rectGrid_le_of_five_le`, `fixedDesignRisk_rectGrid_le_of_le_three`,
  `fixedDesignRisk_rectGrid_le_four`: **Theorem 3.3 on the grid of the box** (all three cases
  of (21)), for every least squares selection over `C(∏ₖ [0, Nₖ])`, with no entropy premise.

## Deviations

* The constant `A` is `≍ (∏ₖ log(Nₖ + 2)) log n` with `n = ∏ₖ (Nₖ + 1)`, which is at most
  `(log n)^{d+1}` up to constants: one logarithm more than the paper's `C_d (log n)^F`
  (`F = d`), as for the cube. It is never larger than the cube's constant for the largest side.
* The paper's normalization `r_d B_d ⊆ Ω ⊆ B_d` is not imposed, and the bounds are not uniform
  over the shapes of (14): the boxes are axis-parallel. Their images under affine equivalences
  carrying `ℤᵈ` onto `δℤᵈ` (lattice parallelepipeds, with oblique rational facets) are treated in
  `ConvexRegression/Parallelepiped.lean`, sublattice parallelepipeds and lattice triangles in
  `ConvexRegression/BoxCover.lean`; other polytopes with oblique facets are not treated.
-/

namespace EmpiricalProcess.ConvexRegression

open Set Metric Filter Topology

section RectGrid

variable {d : ℕ} (N : Fin d → ℕ)

/-- The grid `∏ₖ {0, 1, …, Nₖ} ⊆ ℝᵈ`. -/
noncomputable def rectGridPoints : Finset (EuclideanSpace ℝ (Fin d)) :=
  boxDesign fun k => gridOnePoints (N k)

/-- The box `∏ₖ [0, Nₖ] ⊆ ℝᵈ`. -/
def rectGridDomain : Set (EuclideanSpace ℝ (Fin d)) := boxDomain fun k => Icc (0 : ℝ) (N k)

theorem convex_rectGridDomain : Convex ℝ (rectGridDomain N) := by
  intro z hz w hw a b ha hb hab k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact convex_Icc _ _ (hz k) (hw k) ha hb hab

theorem card_rectGridPoints : (rectGridPoints N).card = ∏ k, (N k + 1) := by
  rw [rectGridPoints, card_boxDesign]
  simp [card_gridOnePoints]

/-- **A flat decomposition of the grid `∏ₖ {0, 1, …, Nₖ}` of the box `∏ₖ [0, Nₖ]`**, for every
`d ≥ 1`: the product of the dyadic decompositions of the `{0, 1, …, Nₖ}` (`gridOneInterval`),
with `c₀ = 16⁻ᵈ`, `R = 3d`, `η = 1/4`, `M = 11ᵈ` (independent of the side lengths). -/
noncomputable def rectGridDecomposition (hd : 0 < d) :
    FlatDecomposition (rectGridPoints N) (rectGridDomain N) d ((1 / 16) ^ d) (d * 3) (1 / 4)
      ((10 + 1) ^ d) :=
  boxDecomposition (fun k => gridOneInterval (N k)) hd (by norm_num) fun k =>
    gridOnePoints_subset (N k)

theorem card_rectGridDecomposition_le (hd : 0 < d) :
    (rectGridDecomposition N hd).card ≤ ∏ k, (2 * Nat.log 2 (N k) + 10) := by
  refine (card_boxDecomposition_le _ _ _ _).trans (Finset.prod_le_prod fun k _ => ?_)
  rw [card_gridOneInterval_ι]
  have := card_gridOneInterval_V (N k)
  omega

/-- The constant of the entropy bound (46) for the grid `∏ₖ {0, 1, …, Nₖ}`:
`(∏ₖ (2 ⌊log₂ Nₖ⌋ + 10)) (log((11ᵈ + 1) ∏ₖ (Nₖ + 1) + 1) + flatEntropyConst d 16⁻ᵈ 18(3d + 1)
11ᵈ)`. -/
noncomputable def rectGridEntropyConst : ℝ :=
  (∏ k, (2 * Nat.log 2 (N k) + 10 : ℝ)) * (Real.log ((11 ^ d + 1) * ∏ k, ((N k : ℝ) + 1) + 1) +
    flatEntropyConst d ((1 / 16) ^ d) (2 * (1 + 2 / (1 / 4)) * (d * 3 + 1)) (11 ^ d))

theorem entropyConst_rectGridDecomposition_le (hd : 0 < d) :
    (rectGridDecomposition N hd).entropyConst ≤ rectGridEntropyConst N := by
  unfold FlatDecomposition.entropyConst rectGridEntropyConst
  rw [card_rectGridPoints]
  have hcard : ((rectGridDecomposition N hd).card : ℝ) ≤ ∏ k, (2 * Nat.log 2 (N k) + 10 : ℝ) := by
    exact_mod_cast card_rectGridDecomposition_le N hd
  have hlog : 0 ≤ Real.log ((11 ^ d + 1) * ∏ k, ((N k : ℝ) + 1) + 1) := by
    refine Real.log_nonneg ?_
    have : 0 ≤ ((11 : ℝ) ^ d + 1) * ∏ k, ((N k : ℝ) + 1) := by positivity
    linarith
  have hnn := add_nonneg hlog (flatEntropyConst_nonneg d ((1 / 16) ^ d)
    (2 * (1 + 2 / (1 / 4)) * (d * 3 + 1)) (11 ^ d))
  push_cast
  exact mul_le_mul_of_nonneg_right hcard hnn

/-- The grid points of the box: `δℤᵈ ∩ ∏ₖ [0, Nₖ]` with `δ = 1` (display (15) of the paper) is
the grid `∏ₖ {0, 1, …, Nₖ}`. -/
theorem gridSet_one_inter_rectGridDomain :
    gridSet d 1 ∩ rectGridDomain N = ↑(rectGridPoints N) := by
  ext z
  simp only [mem_inter_iff, gridSet, rectGridDomain, boxDomain, Finset.mem_coe, rectGridPoints,
    mem_boxDesign, mem_gridOnePoints, mul_one]
  change (∀ i, ∃ k : ℤ, z i = k) ∧ (∀ k, z k ∈ Icc (0 : ℝ) (N k)) ↔ _
  constructor
  · rintro ⟨h1, h2⟩ i
    obtain ⟨k, hk⟩ := h1 i
    have h0 : (0 : ℝ) ≤ k := hk ▸ (h2 i).1
    have hN : (k : ℝ) ≤ N i := hk ▸ (h2 i).2
    have hk0 : 0 ≤ k := by exact_mod_cast h0
    refine ⟨k.toNat, ?_, ?_⟩
    · have : k ≤ N i := by exact_mod_cast hN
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

variable {N}

/-- A grid design of the box `∏ₖ [0, Nₖ]` with `δ = 1` (`IsGridDesign`) enumerates
`∏ₖ {0, 1, …, Nₖ}`. -/
theorem image_eq_rectGridPoints_of_isGridDesign {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (rectGridDomain N) 1 x) : Finset.univ.image x = rectGridPoints N := by
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, image_univ, hx.2,
    gridSet_one_inter_rectGridDomain]

theorem card_eq_of_isGridDesign_rectGrid {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (rectGridDomain N) 1 x) : n = ∏ k, (N k + 1) := by
  have h := congrArg Finset.card (image_eq_rectGridPoints_of_isGridDesign hx)
  rwa [Finset.card_image_of_injective _ hx.1, Finset.card_univ, Fintype.card_fin,
    card_rectGridPoints] at h

theorem pos_of_isGridDesign_rectGrid {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (rectGridDomain N) 1 x) : 0 < n := by
  rw [card_eq_of_isGridDesign_rectGrid hx]
  exact Finset.prod_pos fun k _ => Nat.succ_pos _

theorem mem_rectGridDomain_of_isGridDesign {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (rectGridDomain N) 1 x) (i : Fin n) : x i ∈ rectGridDomain N := by
  have : x i ∈ range x := mem_range_self i
  rw [hx.2] at this
  exact this.2

variable (N) in
/-- An enumeration of `∏ₖ {0, 1, …, Nₖ}`. -/
noncomputable def rectGridEnum : Fin (rectGridPoints N).card → EuclideanSpace ℝ (Fin d) :=
  fun i => ((rectGridPoints N).equivFin.symm i : EuclideanSpace ℝ (Fin d))

variable (N) in
theorem isGridDesign_rectGridEnum : IsGridDesign (rectGridDomain N) 1 (rectGridEnum N) := by
  refine ⟨fun i j h => (rectGridPoints N).equivFin.symm.injective (Subtype.ext h), ?_⟩
  rw [gridSet_one_inter_rectGridDomain]
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact ((rectGridPoints N).equivFin.symm i).2
  · intro hz
    exact ⟨(rectGridPoints N).equivFin ⟨z, hz⟩, by simp [rectGridEnum]⟩

/-- **The entropy bound (46) on the grid of a box, with no premise** (Kur, Gao, Guntuboyina and
Sen (2024), p. 2807, display (46), for `Ω = ∏ₖ [0, Nₖ]` and its grid design with `δ = 1`,
`n = ∏ₖ (Nₖ + 1)`): for every `f₀`, every concave (e.g. affine) `a₀` on the box with
`ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏` and every `t > 0`,
`log N(ε, {g ∈ C(Ω) : ℓ_{Pₙ}(g, f₀) ≤ t}, ℓ_{Pₙ}) ≤ A ((t + 𝔏)/ε)^{d/2}` for
`0 < ε ≤ t + 𝔏`, with `A = rectGridEntropyConst N` (the paper has `C_d (log n)^F`, `F = d`). -/
theorem hasLocalEntropy_rectGrid (hd : 1 ≤ d) {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (rectGridDomain N) 1 x) {f₀ a₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha₀ : ConcaveOn ℝ (rectGridDomain N) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {t : ℝ}
    (ht : 0 < t) :
    HasLocalEntropy (convexClass (rectGridDomain N)) x f₀ t (t + 𝔏) (rectGridEntropyConst N)
      (d / 2) := by
  classical
  have hP := image_eq_rectGridPoints_of_isGridDesign hx
  have h := (FlatDecomposition.hasLocalEntropyBound_add hx.1
    (hP.symm ▸ rectGridDecomposition N hd) hd ha₀ h𝔏 ht)
  rw [FlatDecomposition.entropyConst_cast] at h
  exact h.mono_const (entropyConst_rectGridDecomposition_le N hd)

open Real in
/-- **Theorem 3.3 (`d ≥ 5`) on the grid of a box, with no entropy premise** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2800, display (21), third case; `x` the grid design of
`∏ₖ [0, Nₖ]` with `δ = 1`). For every `f₀` convex on the box, every concave (e.g. affine) `a₀`
with `ℓ_{Pₙ}(f₀, a₀) ≤ 𝔏`, `σ > 0` and every least squares selection over `C(∏ₖ [0, Nₖ])`:
with `A = max(1, rectGridEntropyConst N)` and `M' = 2 c_{d/2} σ (A/n)^{2/d}`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 M'² + 8 M' 𝔏 + 16 π² σ²/n`. -/
theorem fixedDesignRisk_rectGrid_le_of_five_le (hd : 5 ≤ d) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign (rectGridDomain N) 1 x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀ : f₀ ∈ convexClass (rectGridDomain N))
    (ha₀ : ConcaveOn ℝ (rectGridDomain N) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {σ : ℝ}
    {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (rectGridDomain N)) x Y (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (32 * (2 * entropyRateConst (d / 2) * σ *
          (max 1 (rectGridEntropyConst N) / n) ^ (2 / d : ℝ)) ^ 2 +
        8 * (2 * entropyRateConst (d / 2) * σ *
          (max 1 (rectGridEntropyConst N) / n) ^ (2 / d : ℝ)) * 𝔏 +
        16 * π ^ 2 * σ ^ 2 / n) :=
  fixedDesignRisk_convexClass_le_of_localEntropy_add hd hf₀ hlse hσ
      (pos_of_isGridDesign_rectGrid hx)
    (le_max_left _ _) ((empNorm_nonneg x f₀ a₀).trans h𝔏) fun _t ht =>
      (hasLocalEntropy_rectGrid (by omega) hx ha₀ h𝔏 ht).mono_const (le_max_right _ _)

open Real in
/-- **Theorem 3.3 (`d ≤ 3`) on the grid of a box, with no entropy premise** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2800, display (21), first case), in the setting of
`fixedDesignRisk_rectGrid_le_of_five_le`: with `A = max(1, rectGridEntropyConst N)` and
`c = c'_{d/2} σ √A/√n`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 64 c² + (8 c 𝔏^{d/4})^{4/(2 + d/2)} + 16 π² σ²/n`. -/
theorem fixedDesignRisk_rectGrid_le_of_le_three (hd1 : 1 ≤ d) (hd : d ≤ 3) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign (rectGridDomain N) 1 x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀ : f₀ ∈ convexClass (rectGridDomain N))
    (ha₀ : ConcaveOn ℝ (rectGridDomain N) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {σ : ℝ}
    {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (rectGridDomain N)) x Y (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (64 * (entropyRateConstOfLtTwo (d / 2) * σ * √(max 1 (rectGridEntropyConst N)) / √n) ^ 2 +
        (8 * (entropyRateConstOfLtTwo (d / 2) * σ * √(max 1 (rectGridEntropyConst N)) / √n) *
          𝔏 ^ ((d / 2 : ℝ) / 2)) ^ (4 / (2 + (d / 2 : ℝ))) +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have hd' : (d : ℝ) ≤ 3 := by exact_mod_cast hd
  exact fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two (convex_convexClass _) hf₀ hlse hσ
    (pos_of_isGridDesign_rectGrid hx) (le_max_left _ _) (by positivity) (by linarith)
    ((empNorm_nonneg x f₀ a₀).trans h𝔏)
    fun _t ht => (hasLocalEntropy_rectGrid hd1 hx ha₀ h𝔏 ht).mono_const (le_max_right _ _)

open Real in
/-- **Theorem 3.3 (`d = 4`) on the grid of a box, with no entropy premise** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2800, display (21), second case), in the setting of
`fixedDesignRisk_rectGrid_le_of_five_le`: with `A = max(1, rectGridEntropyConst N)` and
`M' = σ (6√A + 9√(2A)(⌊log₂ n⌋ + 1) + 1)/√n`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 M'² + 8 M' 𝔏 + 16 π² σ²/n`. -/
theorem fixedDesignRisk_rectGrid_le_four {N : Fin 4 → ℕ} {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 4)} (hx : IsGridDesign (rectGridDomain N) 1 x)
    {f₀ a₀ : EuclideanSpace ℝ (Fin 4) → ℝ} (hf₀ : f₀ ∈ convexClass (rectGridDomain N))
    (ha₀ : ConcaveOn ℝ (rectGridDomain N) a₀) {𝔏 : ℝ} (h𝔏 : empNorm x f₀ a₀ ≤ 𝔏) {σ : ℝ}
    {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 4) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass (rectGridDomain N)) x Y (est Y)) (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (32 * (σ * (6 * √(max 1 (rectGridEntropyConst N)) +
          9 * √(2 * max 1 (rectGridEntropyConst N)) * (Nat.log 2 n + 1) + 1) / √n) ^ 2 +
        8 * (σ * (6 * √(max 1 (rectGridEntropyConst N)) +
          9 * √(2 * max 1 (rectGridEntropyConst N)) * (Nat.log 2 n + 1) + 1) / √n) * 𝔏 +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have h2 : ((4 : ℕ) / 2 : ℝ) = 2 := by norm_num
  exact fixedDesignRisk_le_of_hasLocalEntropy_two ((convex_convexClass _).starConvex hf₀) hlse
    hσ (pos_of_isGridDesign_rectGrid hx) (le_max_left _ _) ((empNorm_nonneg x f₀ a₀).trans h𝔏)
    fun _t ht => by
      have h := (hasLocalEntropy_rectGrid (by norm_num) hx ha₀ h𝔏 ht).mono_const
        (le_max_right 1 (rectGridEntropyConst N))
      rwa [h2] at h

/-- **Existence of a least squares selection on the grid of a box**: for a grid design of
`∏ₖ [0, Nₖ]` with `δ = 1`, some `est` has `est Y` a least squares estimator over
`C(∏ₖ [0, Nₖ])` for every `Y` (the hypothesis `hlse` of the risk bounds above). -/
theorem exists_isLSE_selection_rectGrid {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsGridDesign (rectGridDomain N) 1 x) :
    ∃ est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
      ∀ Y, IsLSE (convexClass (rectGridDomain N)) x Y (est Y) :=
  exists_isLSE_selection_convexClass (convex_rectGridDomain N)
    (mem_rectGridDomain_of_isGridDesign hx)

/-- **Non-vacuity**: on the grid `{0, …, 3} × {0, …, 40}` of the rectangle `[0, 3] × [0, 40]`
(`n = 164`), for `f₀ = 0` and `a₀ = 0` (`𝔏 = 0`), some least squares selection exists and obeys
the bound of `fixedDesignRisk_rectGrid_le_of_le_three`. -/
example (σ : ℝ) (hσ : 0 < σ) :
    ∃ est : (Fin (rectGridPoints ![3, 40]).card → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ Y, IsLSE (convexClass (rectGridDomain ![3, 40])) (rectGridEnum ![3, 40]) Y (est Y)) ∧
      fixedDesignRisk (rectGridEnum ![3, 40]) σ est 0 ≤ ENNReal.ofReal
        (64 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
            √(max 1 (rectGridEntropyConst ![3, 40])) /
              √((rectGridPoints ![3, 40]).card : ℝ)) ^ 2 +
          (8 * (entropyRateConstOfLtTwo ((2 : ℕ) / 2) * σ *
            √(max 1 (rectGridEntropyConst ![3, 40])) /
              √((rectGridPoints ![3, 40]).card : ℝ)) *
            (0 : ℝ) ^ (((2 : ℕ) / 2 : ℝ) / 2)) ^ (4 / (2 + ((2 : ℕ) / 2 : ℝ))) +
          16 * Real.pi ^ 2 * σ ^ 2 / (rectGridPoints ![3, 40]).card) := by
  obtain ⟨est, hest⟩ := exists_isLSE_selection_rectGrid (isGridDesign_rectGridEnum ![3, 40])
  exact ⟨est, hest, fixedDesignRisk_rectGrid_le_of_le_three (by norm_num) (by norm_num)
    (isGridDesign_rectGridEnum ![3, 40]) (convexOn_const 0 (convex_rectGridDomain ![3, 40]))
    (concaveOn_const 0 (convex_rectGridDomain ![3, 40]))
    (by show empNorm _ 0 0 ≤ 0; rw [empNorm_self]) hest hσ⟩

/-- The grid `{0, …, 3} × {0, …, 40}` has `164` points. -/
example : (rectGridPoints ![3, 40]).card = 164 := by
  rw [card_rectGridPoints]
  simp [Fin.prod_univ_two]

end RectGrid

end EmpiricalProcess.ConvexRegression
