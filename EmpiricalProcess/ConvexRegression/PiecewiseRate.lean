/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.ConvexRegression.IntervalRate

/-!
# Kur, Gao, Guntuboyina and Sen (2024): few slabs, and Theorem 3.5 for `d = 1`

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815. The fixed-design results
Theorems 3.3, 3.4 and 3.5 (pp. 2800–2801) concern the grid design `δℤᵈ ∩ Ω` (Section 2.2,
display (15)) of a convex body `Ω ⊆ ℝᵈ` normalized by `r B_d ⊆ Ω ⊆ B_d` (display (3), p. 2792)
and of the form (14) (p. 2798), an intersection of `F` slabs `{aᵢ ≤ vᵢᵀ z ≤ bᵢ}`. Theorem 3.5
bounds the risk of the convex least squares estimator over the class `𝔆_{k,h}(Ω)` of convex
functions affine on each of `k` convex pieces `Ωᵢ`, each an intersection of at most `h` slabs,
whose grid points partition the grid of `Ω` (p. 2801):
`sup_{f ∈ 𝔆_{k,h}(Ω)} E_f ℓ²_{Pₙ}(f̂ₙ(C(Ω)), f) ≤ C_d σ² (k/n) (log n)^h` for `d ≤ 3`
(display (23), first case).

## Main results

* `not_isNormalizedBody_of_isSlabDomain`: in a space of dimension `d`, an intersection of
  `F < d` slabs is never a normalized body (it contains a whole line through `0`).
  Consequently `riskUpperBoundAffine_iff`, `riskLowerBoundAffine_iff`,
  `riskUpperBoundPiecewiseAffine_iff`: each of the statements `RiskUpperBoundAffine`,
  `RiskLowerBoundAffine`, `RiskUpperBoundPiecewiseAffine` of `ConvexRegression/Basic.lean` is
  equivalent to its restriction to `F ≥ d`. The cases `F < d` (in particular `F = 1` with `d ≥ 2`)
  are vacuous in the paper as in the library: no domain of the form (14) with `F < d` satisfies (3),
  so they were never substantive open cases.
* `hasLocalEntropy_piecewiseAffine_intervalGrid`: **the entropy bound (48)** (p. 2807) on the
  grid design of any subset of the line, for every `f₀ ∈ 𝔆_{k,h}(Ω)`, with the constant
  `k · intervalEntropyConst n ≍ k (log n)²` (the paper: `k (c log n)^h`), with no premise;
  this is weaker than the paper's constant only for `h = 1` (for `h ≥ 2`, `(log n)² ≤
  (log n)^h` once `log n ≥ 1`).
* `fixedDesignRisk_piecewiseAffine_intervalGrid_le` and its rate form
  `fixedDesignRisk_piecewiseAffine_intervalGrid_le_rate`: **Theorem 3.5 for `d = 1`**,
  `E ℓ²_{Pₙ}(f̂, f₀) ≤ C₂ σ² (k/n) (log n)²` for every least squares selection over `C(Ω)` and
  `n ≥ 3`, with an explicit absolute constant `C₂ = piecewiseIntervalRateConst`.
* `sup_fixedDesignRisk_piecewiseAffineClass_le_piecewiseAffineRiskRate_one`: **the statement
  `RiskUpperBoundPiecewiseAffine` restricted to `d = 1` and `h ≥ 2`**, proved, with `κ = r`.

The method for (48): the grid points of each piece `Ωᵢ` (an interval) are consecutive grid
points, hence the image of `{0, …, N}` under a lattice map; the dyadic flat decompositions of
these interval grids are joined into one decomposition of the whole grid (disjoint, since the
`Ωᵢ ∩ S` are), every piece domain of which lies in some `Ωᵢ`, where `f₀` is affine; Theorem
4.11 for decompositions then gives (48). The risk bound is the `α = 1/2 < 2` chaining bound
with no approximation term (`L = 0`).

## Deviations

* The restriction `h ≥ 2` in the `RiskUpperBoundPiecewiseAffine` form. The bound proved has
  `(log n)²` (one logarithm from the `≍ log n` pieces of the dyadic decomposition of an interval,
  one from the count of level vectors), where the paper has `(log n)^h`; for `h ≥ 2` the paper's
  bound follows, for `h = 1` it is not obtained. Every interval is also an intersection of `h ≥ 2`
  slabs (repeat a slab), so the restriction is on the bound, not on the pieces.
* The normalization (3) and the slab form (14) of `Ω` and of the pieces are not used by the
  risk bound, which holds for every `Ω ⊆ ℝ`, every `δ > 0` and every grid with `n ≥ 3` points;
  in the `RiskUpperBoundPiecewiseAffine` form, (3) with `δ ≤ r` only guarantees `n ≥ 3`. The paper's
  Theorem 3.5 has no threshold on `n`, and neither does this form.

## Not covered

`RiskUpperBoundAffine` at `d = 1` with `F = 1` (the bound here has `(log n)²` where the paper has
`log n`), `RiskUpperBoundPiecewiseAffine` for `d ≥ 2` or `h = 1`, `RiskUpperBoundAffine` for `d ≥ 2`
with `F ≥ d` (general polytopes; constants uniform over all normalized polytopes of the form (14)),
`RiskLowerBoundAffine` (only non-asymptotic lower bounds given (48) are available, in
`ConvexRegression/LowerBound.lean`), and the Gao–Wellner bracketing bound
(`ConvexPolytopeBracketingBound`).
-/

namespace EmpiricalProcess.ConvexRegression

open Set Filter Topology

/-! ### Fewer slabs than dimensions -/

section FewSlabs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Fewer than `dim E` vectors have a common nonzero orthogonal vector. -/
private theorem exists_ne_zero_forall_inner_eq_zero {F : ℕ} (hF : F < Module.finrank ℝ E)
    (v : Fin F → E) : ∃ w : E, w ≠ 0 ∧ ∀ i, inner ℝ (v i) w = 0 := by
  let L : E →ₗ[ℝ] (Fin F → ℝ) := LinearMap.pi fun i => innerₛₗ ℝ (v i)
  have hL : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hF)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hL
  refine ⟨w, hw0, fun i => ?_⟩
  have := congrFun (LinearMap.mem_ker.1 hw) i
  simpa [L] using this

/-- **An intersection of fewer slabs than the dimension is not a normalized body.** If
`F < dim E` and `Ω` is an intersection of `F` slabs (display (14)), then `Ω` does not satisfy the
normalization (3) for any `r ≥ 0`: it contains `0` and hence the whole line through `0` in a
direction orthogonal to all slab normals, so it is not contained in the unit ball. -/
theorem not_isNormalizedBody_of_isSlabDomain {F : ℕ} (hF : F < Module.finrank ℝ E) {r : ℝ}
    (hr : 0 ≤ r) {Ω : Set E} (hΩ : IsSlabDomain F Ω) : ¬ IsNormalizedBody r Ω := by
  obtain ⟨v, a, b, -, rfl⟩ := hΩ
  rintro ⟨-, -, hball, hsub⟩
  obtain ⟨w, hw0, hw⟩ := exists_ne_zero_forall_inner_eq_zero hF v
  have h0 := hball (Metric.mem_closedBall_self hr)
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hz : (2 / ‖w‖) • w ∈ {z | ∀ i, a i ≤ inner ℝ (v i) z ∧ inner ℝ (v i) z ≤ b i} := by
    intro i
    have := h0 i
    simp only [inner_zero_right] at this
    simpa [real_inner_smul_right, hw i] using this
  have h1 := hsub hz
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), div_mul_cancel₀ _ hwpos.ne'] at h1
  norm_num at h1

end FewSlabs


/-! ### Theorems 3.3–3.5 reduce to `F ≥ d` -/

section Reduction

/-- `not_isNormalizedBody_of_isSlabDomain` in `ℝᵈ`: an intersection of `F < d` slabs is not a
normalized body (3) for any `r ≥ 0`. -/
theorem not_isNormalizedBody_of_isSlabDomain_euclidean {d F : ℕ} (hF : F < d) {r : ℝ}
    (hr : 0 ≤ r) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsSlabDomain F Ω) :
    ¬ IsNormalizedBody r Ω :=
  not_isNormalizedBody_of_isSlabDomain (by rwa [finrank_euclideanSpace_fin]) hr hΩ

/-- **`RiskUpperBoundAffine` is equivalent to its restriction to `F ≥ d`**: for `F < d` slabs no
domain satisfies both (3) and (14) (`not_isNormalizedBody_of_isSlabDomain`), so those cases hold
vacuously. They are vacuous in the paper as in the library (a domain (14) with `F < d` is
unbounded, so it violates (3)), and were never substantive open cases. In particular
`RiskUpperBoundAffine` for `F = 1` and `d ≥ 2` holds. -/
theorem riskUpperBoundAffine_iff : RiskUpperBoundAffine ↔
    ∀ d : ℕ, 1 ≤ d → ∀ r : ℝ, 0 < r → ∀ Fmax : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧
      ∃ N : ℝ → ℕ, ∀ 𝔏 σ : ℝ, 0 < 𝔏 → 0 < σ → ∀ F : ℕ, 1 ≤ F → d ≤ F → F ≤ Fmax →
      ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsNormalizedBody r Ω → IsSlabDomain F Ω →
      ∀ δ : ℝ, 0 < δ → δ ≤ κ → ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
        IsGridDesign Ω δ x → N (σ / 𝔏) ≤ n →
      ∀ est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ Y, IsLSE (convexClass Ω) x Y (est Y)) →
        ⨆ f ∈ affineBallClass Ω x 𝔏, fixedDesignRisk x σ est f ≤
          ENNReal.ofReal (affineRiskRate d C 𝔏 σ n F) := by
  constructor
  · intro h d hd r hr Fmax
    obtain ⟨κ, hκ, C, hC, N, hN⟩ := h d hd r hr Fmax
    exact ⟨κ, hκ, C, hC, N, fun 𝔏 σ h𝔏 hσ F hF _ hFm => hN 𝔏 σ h𝔏 hσ F hF hFm⟩
  · intro h d hd r hr Fmax
    obtain ⟨κ, hκ, C, hC, N, hN⟩ := h d hd r hr Fmax
    refine ⟨κ, hκ, C, hC, N, fun 𝔏 σ h𝔏 hσ F hF hFm Ω hΩ hS => ?_⟩
    rcases le_or_gt d F with hdF | hdF
    · exact hN 𝔏 σ h𝔏 hσ F hF hdF hFm Ω hΩ hS
    · exact absurd hΩ (not_isNormalizedBody_of_isSlabDomain_euclidean hdF hr.le hS)

/-- **`RiskLowerBoundAffine` is equivalent to its restriction to `F ≥ d`** (see
`riskUpperBoundAffine_iff`): the cases `F < d` are vacuous in the paper as in the library, since no
domain of the form (14) with `F < d` satisfies (3). -/
theorem riskLowerBoundAffine_iff : RiskLowerBoundAffine ↔
    ∀ d : ℕ, 5 ≤ d → ∀ r : ℝ, 0 < r → ∀ Fmax : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∃ c : ℝ, 0 < c ∧
      ∃ N : ℝ → ℕ, ∀ L σ : ℝ, 0 < L → 0 < σ → ∀ F : ℕ, 1 ≤ F → d ≤ F → F ≤ Fmax →
      ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsNormalizedBody r Ω → IsSlabDomain F Ω →
      ∀ δ : ℝ, 0 < δ → δ ≤ κ → ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
        IsGridDesign Ω δ x → N (σ / L) ≤ n →
      ∀ est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ Y, IsLSE (convexClass Ω) x Y (est Y)) →
        ENNReal.ofReal (c * σ * L * lowerRate d n) ≤
          ⨆ f ∈ boundedLipschitzConvexClass Ω L L, fixedDesignRisk x σ est f := by
  constructor
  · intro h d hd r hr Fmax
    obtain ⟨κ, hκ, c, hc, N, hN⟩ := h d hd r hr Fmax
    exact ⟨κ, hκ, c, hc, N, fun L σ hL hσ F hF _ hFm => hN L σ hL hσ F hF hFm⟩
  · intro h d hd r hr Fmax
    obtain ⟨κ, hκ, c, hc, N, hN⟩ := h d hd r hr Fmax
    refine ⟨κ, hκ, c, hc, N, fun L σ hL hσ F hF hFm Ω hΩ hS => ?_⟩
    rcases le_or_gt d F with hdF | hdF
    · exact hN L σ hL hσ F hF hdF hFm Ω hΩ hS
    · exact absurd hΩ (not_isNormalizedBody_of_isSlabDomain_euclidean hdF hr.le hS)

/-- **`RiskUpperBoundPiecewiseAffine` is equivalent to its restriction to `F ≥ d`** (see
`riskUpperBoundAffine_iff`): the cases `F < d` are vacuous in the paper as in the library, since no
domain of the form (14) with `F < d` satisfies (3). -/
theorem riskUpperBoundPiecewiseAffine_iff : RiskUpperBoundPiecewiseAffine ↔
    ∀ d : ℕ, 1 ≤ d → ∀ r : ℝ, 0 < r → ∀ Fmax : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ k h : ℕ, 1 ≤ k → 1 ≤ h → ∀ σ : ℝ, 0 < σ → ∀ F : ℕ, 1 ≤ F → d ≤ F → F ≤ Fmax →
      ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsNormalizedBody r Ω → IsSlabDomain F Ω →
      ∀ δ : ℝ, 0 < δ → δ ≤ κ → ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
        IsGridDesign Ω δ x →
      ∀ est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ Y, IsLSE (convexClass Ω) x Y (est Y)) →
        ⨆ f ∈ piecewiseAffineClass Ω δ k h, fixedDesignRisk x σ est f ≤
          ENNReal.ofReal (piecewiseAffineRiskRate d C σ k h n) := by
  constructor
  · intro h d hd r hr Fmax
    obtain ⟨κ, hκ, C, hC, hN⟩ := h d hd r hr Fmax
    exact ⟨κ, hκ, C, hC, fun k h hk hh σ hσ F hF _ hFm => hN k h hk hh σ hσ F hF hFm⟩
  · intro h d hd r hr Fmax
    obtain ⟨κ, hκ, C, hC, hN⟩ := h d hd r hr Fmax
    refine ⟨κ, hκ, C, hC, fun k h hk hh σ hσ F hF hFm Ω hΩ hS => ?_⟩
    rcases le_or_gt d F with hdF | hdF
    · exact hN k h hk hh σ hσ F hF hdF hFm Ω hΩ hS
    · exact absurd hΩ (not_isNormalizedBody_of_isSlabDomain_euclidean hdF hr.le hS)

end Reduction

/-! ### Theorem 3.5 for `d = 1` -/

section PiecewiseOne

local notation "𝔼₁" => EuclideanSpace ℝ (Fin 1)

/-- The grid points `δℤ ∩ A` of a convex `A ⊆ ℝ`, if finite and nonempty, are the image of
`{0, 1, …, N}` under a lattice map `z ↦ δ(z + k₀)` whose segment lies in `A`. -/
theorem exists_intervalGridMap_of_convex {A : Set 𝔼₁} (hA : Convex ℝ A) {δ : ℝ} (hδ : 0 < δ)
    {Q : Finset 𝔼₁} (hQ : (Q : Set 𝔼₁) = gridSet 1 δ ∩ A) (hne : Q.Nonempty) :
    ∃ (k₀ : ℤ) (N : ℕ), N + 1 = Q.card ∧
      Q = parallelepipedPoints ![N] (intervalGridMap k₀ hδ.ne') ∧
      parallelepipedDomain ![N] (intervalGridMap k₀ hδ.ne') ⊆ A := by
  classical
  have hx := isGridDesign_finsetEnum hQ
  obtain ⟨k₀, N, hN, himage, hdom⟩ := isGridDesign_one_eq hA hδ hx hne.card_pos
  have hQi : Finset.univ.image (finsetEnum Q) = Q := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, image_univ, hx.2, hQ]
  exact ⟨k₀, N, hN, hQi ▸ himage, hdom⟩

private theorem hasLocalEntropyBound_of_image_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq E] {Ω : Set E} {d : ℕ} {c₀ R η : ℝ} {M : ℕ} {P : Finset E}
    {n : ℕ} {x : Fin n → E} (hx : Function.Injective x)
    (Δ : FlatDecomposition P Ω d c₀ R η M) (hP : Finset.univ.image x = P) (hd : 1 ≤ d)
    {f₀ : E → ℝ} (hf₀ : ∀ i, ∃ a : E → ℝ, ConcaveOn ℝ (Δ.dom i) a ∧ EqOn f₀ a (Δ.dom i))
    {t : ℝ} (ht : 0 < t) :
    HasLocalEntropy (convexClass Ω) x f₀ t t Δ.entropyConst (d / 2) := by
  subst hP
  exact Δ.hasLocalEntropyBound hx hd hf₀ ht

/-- **The entropy bound (48) on the grid design of a subset of the line, with no
premise** (Kur, Gao, Guntuboyina and Sen (2024), p. 2807, display (48), `d = 1`): for every
`Ω ⊆ ℝ`, `δ > 0`, every grid design `x` of `Ω` with `n ≥ 1` points, every `f₀` in the
piecewise affine class `𝔆_{k,h}(Ω)` (p. 2801) and every `t > 0`,
`log N(ε, {g ∈ C(Ω) : ℓ_{Pₙ}(g, f₀) ≤ t}, ℓ_{Pₙ}) ≤ k A (t/ε)^{1/2}` for `0 < ε ≤ t`, with
`A = intervalEntropyConst n ≍ (log n)²` (the paper: `k (c log n)^h`).

Method: the grid points of each piece `Ωᵢ` (an interval) are consecutive grid points
(`exists_intervalGridMap_of_convex`); the flat decompositions of these interval grids are joined
(`FlatDecomposition.iUnion`, disjoint since the `Ωᵢ ∩ S` are), every piece domain lies in some
`Ωᵢ`, on which `f₀` is affine, and (48) follows from `FlatDecomposition.hasLocalEntropyBound`. -/
theorem hasLocalEntropy_piecewiseAffine_intervalGrid {Ω : Set 𝔼₁} {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} {x : Fin n → 𝔼₁} (hx : IsGridDesign Ω δ x) (hn : 0 < n) {k h : ℕ}
    {f₀ : 𝔼₁ → ℝ} (hf₀ : f₀ ∈ piecewiseAffineClass Ω δ k h) {t : ℝ} (ht : 0 < t) :
    HasLocalEntropy (convexClass Ω) x f₀ t t (k * intervalEntropyConst n) (1 / 2) := by
  classical
  obtain ⟨-, A, hA, hdisj, hunion⟩ := hf₀
  set P : Finset 𝔼₁ := Finset.univ.image x with hPdef
  set Q : Fin k → Finset 𝔼₁ := fun i => P.filter (· ∈ A i) with hQdef
  have hPmem : ∀ z, z ∈ P ↔ z ∈ gridSet 1 δ ∩ Ω := by
    intro z
    rw [← hx.2, hPdef, Finset.mem_image]
    simp [Set.mem_range]
  have hQ : ∀ i, (Q i : Set 𝔼₁) = gridSet 1 δ ∩ A i := by
    intro i
    ext z
    simp only [hQdef, Finset.coe_filter, mem_ofPred_eq, mem_inter_iff, hPmem]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hA i).2.1 h.2⟩, h.2⟩⟩
  have hQP : ∀ i, Q i ⊆ P := fun i => Finset.filter_subset _ _
  let ι := {i : Fin k // (Q i).Nonempty}
  have hrep : ∀ i : ι, ∃ (k₀ : ℤ) (N : ℕ), N + 1 = (Q i.1).card ∧
      Q i.1 = parallelepipedPoints ![N] (intervalGridMap k₀ hδ.ne') ∧
      parallelepipedDomain ![N] (intervalGridMap k₀ hδ.ne') ⊆ A i.1 :=
    fun i => exists_intervalGridMap_of_convex (hA i.1).1 hδ (hQ i.1) i.2
  choose k₀ N hN hQeq hdom using hrep
  let Nι : ι → Fin 1 → ℕ := fun i => ![N i]
  let T : ι → 𝔼₁ ≃ᵃ[ℝ] 𝔼₁ := fun i => intervalGridMap (k₀ i) hδ.ne'
  -- every grid point lies in exactly one piece
  have hcover : ∀ z ∈ P, ∃ i, z ∈ Q i := by
    intro z hz
    have hz0 := (hPmem z).1 hz
    have hz' : z ∈ Ω ∩ gridSet 1 δ := ⟨hz0.2, hz0.1⟩
    rw [← hunion] at hz'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
    exact ⟨i, Finset.mem_filter.2 ⟨hz, hi.1⟩⟩
  have huniq : ∀ z i j, z ∈ Q i → z ∈ Q j → i = j := by
    intro z i j hi hj
    by_contra hij
    have h1 : z ∈ (Q i : Set 𝔼₁) := hi
    have h2 : z ∈ (Q j : Set 𝔼₁) := hj
    rw [hQ] at h1 h2
    exact Set.disjoint_left.1 (hdisj hij) ⟨h1.2, h1.1⟩ ⟨h2.2, h2.1⟩
  have : Nonempty ι := by
    obtain ⟨i, hi⟩ := hcover (x ⟨0, hn⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact ⟨⟨i, x ⟨0, hn⟩, hi⟩⟩
  have hP : Finset.univ.image x = boxCoverPoints Nι T := by
    ext z
    rw [Finset.mem_biUnion]
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := hcover z hz
      refine ⟨⟨i, z, hi⟩, Finset.mem_univ _, ?_⟩
      have := hQeq ⟨i, z, hi⟩
      simp only at this
      rw [← this]
      exact hi
    · rintro ⟨i, -, hi⟩
      have := hQeq i
      rw [← this] at hi
      exact hQP i.1 hi
  have hΩ' : ∀ i, parallelepipedDomain (Nι i) (T i) ⊆ Ω := fun i => (hdom i).trans (hA i.1).2.1
  have hM : ∀ z ∈ boxCoverPoints Nι T,
      (10 + 1) ^ 1 * Nat.card {i // z ∈ parallelepipedPoints (Nι i) (T i)} ≤ 11 := by
    intro z _
    have hsub : Subsingleton {i // z ∈ parallelepipedPoints (Nι i) (T i)} := by
      constructor
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      have hi' : z ∈ Q i.1 := (hQeq i).symm ▸ hi
      have hj' : z ∈ Q j.1 := (hQeq j).symm ▸ hj
      exact Subtype.ext (Subtype.ext (huniq z _ _ hi' hj'))
    have := (Finite.card_le_one_iff_subsingleton).2 hsub
    omega
  let Δ := boxCoverDecomposition Nι T one_pos hΩ' hM
  have hent := hasLocalEntropyBound_of_image_eq hx.1 Δ hP le_rfl (f₀ := f₀) (fun a => by
      obtain ⟨w, c, hw⟩ := (hA a.1.1).2.2.2
      have hsub : Δ.dom a ⊆ A a.1.1 :=
        ((parallelepipedDecomposition (Nι a.1) (T a.1) one_pos).dom_subset a.2).trans (hdom a.1)
      exact ⟨fun z => inner ℝ w z + c, concaveOn_inner_add_const (Δ.dom_convex a) w c,
        fun z hz => hw z (hsub hz)⟩) ht
  have hα : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
  rw [hα] at hent
  refine hent.mono_const ?_
  have hPn : P.card = n := by
    rw [hPdef, Finset.card_image_of_injective _ hx.1, Finset.card_univ, Fintype.card_fin]
  have hNn : ∀ i, N i ≤ n := fun i => by
    have := hN i
    have := Finset.card_le_card (hQP i.1)
    omega
  have hcard : (Δ.card : ℝ) ≤ k * (2 * Nat.log 2 n + 10 : ℝ) := by
    have h1 := card_boxCoverDecomposition_le Nι T one_pos hΩ' hM
    have h2 : ∑ i, ∏ j, (2 * Nat.log 2 (Nι i j) + 10) ≤
        ∑ _i : ι, (2 * Nat.log 2 n + 10) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Nι,
        Matrix.cons_val_zero]
      have := Nat.log_mono_right (b := 2) (hNn i)
      omega
    have h3 : Fintype.card ι ≤ k := by
      have := Fintype.card_subtype_le (fun i : Fin k => (Q i).Nonempty)
      simpa using this
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
    have h4 : Δ.card ≤ k * (2 * Nat.log 2 n + 10) :=
      h1.trans (h2.trans (Nat.mul_le_mul_right _ h3))
    exact_mod_cast h4
  unfold FlatDecomposition.entropyConst intervalEntropyConst boxCoverEntropyConst
  have hPn' : (boxCoverPoints Nι T).card = n := by rw [← hP, ← hPdef, hPn]
  rw [hPn']
  have hlog : 0 ≤ Real.log ((((11 : ℕ) : ℝ) + 1) * n + 1) := by
    refine Real.log_nonneg ?_
    have : (0 : ℝ) ≤ (((11 : ℕ) : ℝ) + 1) * n := by positivity
    linarith
  have hnn := add_nonneg hlog (flatEntropyConst_nonneg 1 ((1 / 16) ^ 1)
    (2 * (1 + 2 / (1 / 4)) * (((1 : ℕ) : ℝ) * 3 + 1)) ((11 : ℕ) : ℝ))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcard hnn

open Real in
/-- **Theorem 3.5 for `d = 1` on the grid design of a subset of the line, with no entropy
premise** (Kur, Gao, Guntuboyina and Sen (2024), p. 2801, display (23), first case, `d = 1`).
For every `δ > 0`, every grid design `x` of `Ω ⊆ ℝ` with `n ≥ 1` points, every
`f₀ ∈ 𝔆_{k,h}(Ω)`, `σ > 0` and every least squares selection over `C(Ω)`: with
`A = max(1, k · intervalEntropyConst n)` and `c' = entropyRateConstOfLtTwo (1/2)`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 64 (c' σ √A/√n)² + 16 π² σ²/n`. -/
theorem fixedDesignRisk_piecewiseAffine_intervalGrid_le {Ω : Set 𝔼₁} {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} {x : Fin n → 𝔼₁} (hx : IsGridDesign Ω δ x) (hn : 0 < n) {k h : ℕ}
    {f₀ : 𝔼₁ → ℝ} (hf₀ : f₀ ∈ piecewiseAffineClass Ω δ k h) {σ : ℝ}
    {est : (Fin n → ℝ) → 𝔼₁ → ℝ} (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y))
    (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (64 * (entropyRateConstOfLtTwo (1 / 2) * σ * √(max 1 (k * intervalEntropyConst n)) /
          √n) ^ 2 + 16 * π ^ 2 * σ ^ 2 / n) := by
  have h := fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two (convex_convexClass Ω)
    (show f₀ ∈ convexClass Ω from hf₀.1) hlse hσ hn (le_max_left 1 (k * intervalEntropyConst n))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) le_rfl fun t ht => by
      rw [add_zero]
      exact (hasLocalEntropy_piecewiseAffine_intervalGrid hδ hx hn hf₀ ht).mono_const
        (le_max_right _ _)
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [Real.zero_rpow (by norm_num), mul_zero, Real.zero_rpow (by norm_num)]
  ring

open Real in
/-- The absolute constant `64 c'² K₀ + 16 π²` of the rate form of Theorem 3.5 for `d = 1`,
`c' = entropyRateConstOfLtTwo (1/2)`, `K₀ = intervalLogConst`. -/
noncomputable def piecewiseIntervalRateConst : ℝ :=
  64 * entropyRateConstOfLtTwo (1 / 2) ^ 2 * intervalLogConst + 16 * π ^ 2

/-- The constant `piecewiseIntervalRateConst` is positive. -/
theorem piecewiseIntervalRateConst_pos : 0 < piecewiseIntervalRateConst := by
  unfold piecewiseIntervalRateConst
  have := one_le_intervalLogConst
  positivity

open Real in
/-- **Theorem 3.5 for `d = 1`, rate form** (Kur, Gao, Guntuboyina and Sen (2024), p. 2801,
display (23), first case): on the grid design of any `Ω ⊆ ℝ` with `n ≥ 3` points, for every
`f₀ ∈ 𝔆_{k,h}(Ω)` with `k ≥ 1`, `σ > 0` and every least squares selection over `C(Ω)`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ C₂ σ² (k/n) (log n)²` with the absolute constant
`C₂ = piecewiseIntervalRateConst`. The paper has `(log n)^h`; the bound here has `(log n)²`
for every `h`. -/
theorem fixedDesignRisk_piecewiseAffine_intervalGrid_le_rate {Ω : Set 𝔼₁} {δ : ℝ}
    (hδ : 0 < δ) {n : ℕ} {x : Fin n → 𝔼₁} (hx : IsGridDesign Ω δ x) (hn : 3 ≤ n) {k h : ℕ}
    (hk : 1 ≤ k) {f₀ : 𝔼₁ → ℝ} (hf₀ : f₀ ∈ piecewiseAffineClass Ω δ k h) {σ : ℝ}
    {est : (Fin n → ℝ) → 𝔼₁ → ℝ} (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y))
    (hσ : 0 < σ) :
    fixedDesignRisk x σ est f₀ ≤
      ENNReal.ofReal (piecewiseIntervalRateConst * σ ^ 2 * (k / n) * log n ^ 2) := by
  refine (fixedDesignRisk_piecewiseAffine_intervalGrid_le hδ hx (by omega) hf₀ hlse hσ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  set L := log n with hL
  have hL1 : 1 ≤ L := intervalGrid_one_le_log hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set I := intervalEntropyConst n with hI
  set c := entropyRateConstOfLtTwo (1 / 2) with hc
  set K₀ := intervalLogConst with hK₀
  have hK₀1 := one_le_intervalLogConst
  have hIK : max 1 I ≤ K₀ * L ^ 2 := max_one_intervalEntropyConst_le hn
  have hA : max 1 (k * I) ≤ k * (K₀ * L ^ 2) := by
    have h1 : max 1 (k * I) ≤ k * max 1 I := max_le (by nlinarith [le_max_left 1 I])
      (mul_le_mul_of_nonneg_left (le_max_right 1 I) (by linarith))
    exact h1.trans (mul_le_mul_of_nonneg_left hIK (by linarith))
  have hA0 : 0 ≤ max 1 (k * I) := le_trans zero_le_one (le_max_left _ _)
  have hsq : (c * σ * √(max 1 (k * I)) / √n) ^ 2 = c ^ 2 * σ ^ 2 * max 1 (k * I) / n := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hn0.le]
  rw [hsq]
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have e : piecewiseIntervalRateConst * σ ^ 2 * (k / n) * L ^ 2 =
      (64 * c ^ 2 * σ ^ 2 * (k * (K₀ * L ^ 2)) + 16 * π ^ 2 * σ ^ 2 * (k * L ^ 2)) / n := by
    unfold piecewiseIntervalRateConst
    rw [← hc, ← hK₀]
    field_simp
  rw [e]
  have h1 : 64 * (c ^ 2 * σ ^ 2 * max 1 (k * I) / n) =
      64 * c ^ 2 * σ ^ 2 * max 1 (k * I) / n := by ring
  rw [h1, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hn0.le
  have hc2 : 0 ≤ 64 * c ^ 2 * σ ^ 2 := by positivity
  have t1 := mul_le_mul_of_nonneg_left hA hc2
  have t2 : 16 * π ^ 2 * σ ^ 2 ≤ 16 * π ^ 2 * σ ^ 2 * (k * L ^ 2) :=
    le_mul_of_one_le_right (by positivity) (by nlinarith)
  linarith

/-- Three grid points `−δ, 0, δ` lie in every normalized body of the line when `δ ≤ r`, so its
grid design has at least three points. -/
theorem three_le_of_isGridDesign_one {r : ℝ} {Ω : Set 𝔼₁} (hΩ : IsNormalizedBody r Ω)
    {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) {n : ℕ} {x : Fin n → 𝔼₁} (hx : IsGridDesign Ω δ x) :
    3 ≤ n := by
  classical
  let p : ℤ → 𝔼₁ := fun j => ((j : ℝ) * δ) • unitVecOne
  have hp : ∀ j : ℤ, |j| ≤ 1 → p j ∈ range x := by
    intro j hj
    rw [hx.2]
    refine ⟨fun i => ⟨j, ?_⟩, hΩ.2.2.1 ?_⟩
    · fin_cases i
      simp [p]
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul_unitVecOne, abs_mul,
        abs_of_pos hδ]
      have : |(j : ℝ)| ≤ 1 := by exact_mod_cast hj
      nlinarith [abs_nonneg (j : ℝ)]
  have hinj : Function.Injective p := by
    intro i j hij
    have := smul_unitVecOne_injective hij
    have h2 : (i : ℝ) = j := mul_right_cancel₀ hδ.ne' this
    exact_mod_cast h2
  have hsub : (({-1, 0, 1} : Finset ℤ).image p) ⊆ Finset.univ.image x := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
    have hj1 : |j| ≤ 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> norm_num
    obtain ⟨i, hi⟩ := hp j hj1
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hx.1] at h
  simpa using h

/-- **The statement `RiskUpperBoundPiecewiseAffine` of `ConvexRegression/Basic.lean` restricted to
`d = 1` and `h ≥ 2` slabs per piece, proved** (Kur, Gao, Guntuboyina and Sen (2024), Theorem 3.5, p.
2801, display (23), first case), with `κ = r` and `C = piecewiseIntervalRateConst`: for every
normalized body `Ω ⊆ ℝ` (3) of the form (14), every `δ ∈ (0, r]`, the grid design of `Ω`, every
`k ≥ 1`, `h ≥ 2`, `σ > 0` and every least squares selection over `C(Ω)`,
`sup_{f ∈ 𝔆_{k,h}(Ω)} E_f ℓ²_{Pₙ}(f̂, f) ≤ C σ² (k/n) (log n)^h`. The normalization is used
only to guarantee `n ≥ 3` (through `δ ≤ r`); the slab form is not used. The case `h = 1` is
not covered: the bound proved has `(log n)²` where the paper has `log n`. -/
theorem sup_fixedDesignRisk_piecewiseAffineClass_le_piecewiseAffineRiskRate_one :
    ∀ r : ℝ, 0 < r → ∀ Fmax : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ k h : ℕ, 1 ≤ k → 2 ≤ h → ∀ σ : ℝ, 0 < σ → ∀ F : ℕ, 1 ≤ F → F ≤ Fmax →
      ∀ Ω : Set (EuclideanSpace ℝ (Fin 1)), IsNormalizedBody r Ω → IsSlabDomain F Ω →
      ∀ δ : ℝ, 0 < δ → δ ≤ κ → ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin 1)),
        IsGridDesign Ω δ x →
      ∀ est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ,
        (∀ Y, IsLSE (convexClass Ω) x Y (est Y)) →
        ⨆ f ∈ piecewiseAffineClass Ω δ k h, fixedDesignRisk x σ est f ≤
          ENNReal.ofReal (piecewiseAffineRiskRate 1 C σ k h n) := by
  intro r hr _
  refine ⟨r, hr, piecewiseIntervalRateConst, piecewiseIntervalRateConst_pos, ?_⟩
  intro k h hk hh σ hσ F _ _ Ω hΩ _ δ hδ hδr n x hx est hlse
  have hn3 := three_le_of_isGridDesign_one hΩ hδ hδr hx
  have hrate : piecewiseAffineRiskRate 1 piecewiseIntervalRateConst σ k h n =
      piecewiseIntervalRateConst * σ ^ 2 * (k / n) * Real.log n ^ h := by
    unfold piecewiseAffineRiskRate
    norm_num
  rw [hrate]
  refine iSup₂_le fun f hf => (fixedDesignRisk_piecewiseAffine_intervalGrid_le_rate hδ hx hn3
    hk hf hlse hσ).trans (ENNReal.ofReal_le_ofReal ?_)
  have hL1 := intervalGrid_one_le_log hn3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hC := piecewiseIntervalRateConst_pos
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hh) (by positivity)

end PiecewiseOne

/-! ### Non-vacuity -/

section Example

local notation "𝔼₁" => EuclideanSpace ℝ (Fin 1)

/-- The hypothesis of `not_isNormalizedBody_of_isSlabDomain_euclidean` is satisfiable: the strip
`{z ∈ ℝ² : −1 ≤ z₀ ≤ 1}` is an intersection of `F = 1 < 2 = d` slabs, hence is not a normalized
body for any `r ≥ 0`. -/
example : IsSlabDomain 1 {z : EuclideanSpace ℝ (Fin 2) | -1 ≤ z 0 ∧ z 0 ≤ 1} ∧
    ∀ r : ℝ, 0 ≤ r →
      ¬ IsNormalizedBody r {z : EuclideanSpace ℝ (Fin 2) | -1 ≤ z 0 ∧ z 0 ≤ 1} := by
  have h : IsSlabDomain 1 {z : EuclideanSpace ℝ (Fin 2) | -1 ≤ z 0 ∧ z 0 ≤ 1} := by
    refine ⟨fun _ => EuclideanSpace.single 0 1, fun _ => -1, fun _ => 1, fun _ => by simp, ?_⟩
    ext z
    simp [EuclideanSpace.inner_single_left]
  exact ⟨h, fun r hr => not_isNormalizedBody_of_isSlabDomain_euclidean (by norm_num) hr h⟩

private theorem inner_unitVecOne (z : 𝔼₁) : inner ℝ unitVecOne z = z 0 := by
  simp [unitVecOne, EuclideanSpace.inner_single_left]

/-- The unit interval `[0, 1] ⊆ ℝ`. -/
private def unitIcc : Set 𝔼₁ := {z | 0 ≤ z 0 ∧ z 0 ≤ 1}

/-- Its grid points at spacing `1/2`: `0, 1/2, 1`. -/
private noncomputable def halfGridPoints : Finset 𝔼₁ :=
  (Finset.range 3).image fun m : ℕ => ((m : ℝ) / 2) • unitVecOne

private theorem card_halfGridPoints : halfGridPoints.card = 3 := by
  rw [halfGridPoints, Finset.card_image_of_injective, Finset.card_range]
  intro i j hij
  have := smul_unitVecOne_injective hij
  have h2 : (i : ℝ) = j := by linarith
  exact_mod_cast h2

private theorem coe_halfGridPoints :
    (halfGridPoints : Set 𝔼₁) = gridSet 1 (1 / 2) ∩ unitIcc := by
  ext z
  simp only [halfGridPoints, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio,
    mem_inter_iff, unitIcc, mem_ofPred_eq, gridSet]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨fun i => ⟨m, ?_⟩, ?_, ?_⟩
    · fin_cases i
      simp
      ring
    · simp; positivity
    · have : (m : ℝ) ≤ 2 := by exact_mod_cast (by omega : m ≤ 2)
      simp; linarith
  · rintro ⟨hg, h0, h1⟩
    obtain ⟨m, hm⟩ := hg 0
    have hm0 : (0 : ℝ) ≤ m := by nlinarith
    have hm2 : (m : ℝ) ≤ 2 := by nlinarith
    have hm0' : 0 ≤ m := by exact_mod_cast hm0
    have hm2' : m ≤ 2 := by exact_mod_cast hm2
    refine ⟨m.toNat, by omega, ?_⟩
    rw [eq_smul_unitVecOne z, hm]
    congr 1
    have : ((m.toNat : ℤ) : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hm0'
    push_cast at this
    rw [this]
    ring

/-- The two pieces `[0, 1/4]` and `[1/2, 1]`. -/
private def halfPieces : Fin 2 → Set 𝔼₁ :=
  ![{z | 0 ≤ z 0 ∧ z 0 ≤ 1 / 4}, {z | 1 / 2 ≤ z 0 ∧ z 0 ≤ 1}]

private theorem isSlabSetAtMost_interval (a b : ℝ) :
    IsSlabSetAtMost 2 {z : 𝔼₁ | a ≤ z 0 ∧ z 0 ≤ b} := by
  refine ⟨1, by norm_num, fun _ => unitVecOne, fun _ => a, fun _ => b, fun _ => by simp, ?_⟩
  ext z
  simp [inner_unitVecOne]

/-- `f₀(z) = |z − 1/4|` lies in `𝔆_{2,2}([0, 1])` for the grid `(1/2)ℤ`: it is affine on
`[0, 1/4]` and on `[1/2, 1]`, whose grid points `{0}` and `{1/2, 1}` partition the grid. -/
private theorem abs_mem_piecewiseAffineClass :
    (fun z : 𝔼₁ => |z 0 - 1 / 4|) ∈ piecewiseAffineClass unitIcc (1 / 2) 2 2 := by
  refine ⟨?_, halfPieces, fun i => ?_, ?_, ?_⟩
  · have hc : Convex ℝ unitIcc := by
      intro z hz w hw s t hs ht hst
      simp only [unitIcc, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz hw ⊢
      constructor <;> nlinarith
    refine ⟨hc, fun z _ w _ s t hs ht hst => ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have e : s * z 0 + t * w 0 - 1 / 4 = s * (z 0 - 1 / 4) + t * (w 0 - 1 / 4) := by
      linear_combination (1 / 4 : ℝ) * hst
    rw [e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
  · fin_cases i
    · refine ⟨?_, ?_, isSlabSetAtMost_interval 0 (1 / 4), -unitVecOne, 1 / 4, fun z hz => ?_⟩
      · intro z hz w hw s t hs ht hst
        simp only [halfPieces, Fin.zero_eta, Matrix.cons_val_zero, mem_ofPred_eq,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz hw ⊢
        constructor <;> nlinarith
      · intro z hz
        simp only [halfPieces, Fin.zero_eta, Matrix.cons_val_zero, mem_ofPred_eq] at hz
        exact ⟨hz.1, by linarith⟩
      · simp only [halfPieces, Fin.zero_eta, Matrix.cons_val_zero, mem_ofPred_eq] at hz
        show |z 0 - 1 / 4| = _
        rw [inner_neg_left, inner_unitVecOne, abs_of_nonpos (by linarith)]
        ring
    · refine ⟨?_, ?_, isSlabSetAtMost_interval (1 / 2) 1, unitVecOne, -1 / 4, fun z hz => ?_⟩
      · intro z hz w hw s t hs ht hst
        simp only [halfPieces, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz hw ⊢
        constructor <;> nlinarith
      · intro z hz
        simp only [halfPieces, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          mem_ofPred_eq] at hz
        exact ⟨by linarith, hz.2⟩
      · simp only [halfPieces, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          mem_ofPred_eq] at hz
        show |z 0 - 1 / 4| = _
        rw [inner_unitVecOne, abs_of_nonneg (by linarith)]
        ring
  · intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨hzi, -⟩ ⟨hzj, -⟩
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp only [halfPieces, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, mem_ofPred_eq] at hzi hzj
      linarith [hzi.2, hzj.1]
    · simp only [halfPieces, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, mem_ofPred_eq] at hzi hzj
      linarith [hzi.1, hzj.2]
    · exact hij rfl
  · ext z
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨i, hzi, hg⟩
      refine ⟨?_, hg⟩
      fin_cases i
      · simp only [halfPieces, Fin.zero_eta, Matrix.cons_val_zero, mem_ofPred_eq] at hzi
        exact ⟨hzi.1, by linarith⟩
      · simp only [halfPieces, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          mem_ofPred_eq] at hzi
        exact ⟨by linarith, hzi.2⟩
    · rintro ⟨hz, hg⟩
      obtain ⟨m, hm⟩ := hg 0
      simp only [unitIcc, mem_ofPred_eq] at hz
      rcases le_or_gt m 0 with hm0 | hm0
      · refine ⟨0, ?_, hg⟩
        have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
        simp only [halfPieces, Matrix.cons_val_zero, mem_ofPred_eq]
        exact ⟨hz.1, by nlinarith⟩
      · refine ⟨1, ?_, hg⟩
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        simp only [halfPieces, Matrix.cons_val_one, Matrix.cons_val_zero, mem_ofPred_eq]
        exact ⟨by nlinarith, hz.2⟩

/-- **Non-vacuity** of `fixedDesignRisk_piecewiseAffine_intervalGrid_le_rate`: on the grid
`{0, 1/2, 1}` of `Ω = [0, 1]` (`n = 3`), for the genuinely piecewise affine
`f₀(z) = |z − 1/4| ∈ 𝔆_{2,2}(Ω)` (`k = 2` pieces `[0, 1/4]`, `[1/2, 1]`), some least squares
selection over `C(Ω)` exists, and for every `σ > 0` it obeys the bound. -/
example (σ : ℝ) (hσ : 0 < σ) :
    ∃ est : (Fin halfGridPoints.card → ℝ) → 𝔼₁ → ℝ,
      (∀ Y, IsLSE (convexClass unitIcc) (finsetEnum halfGridPoints) Y (est Y)) ∧
      fixedDesignRisk (finsetEnum halfGridPoints) σ est (fun z => |z 0 - 1 / 4|) ≤
        ENNReal.ofReal (piecewiseIntervalRateConst * σ ^ 2 * (2 / 3) * Real.log 3 ^ 2) := by
  have hx := isGridDesign_finsetEnum coe_halfGridPoints
  obtain ⟨est, hest⟩ := exists_isLSE_selection_convexClass
    (abs_mem_piecewiseAffineClass.1.1) (x := finsetEnum halfGridPoints) fun i => by
      have : finsetEnum halfGridPoints i ∈ range (finsetEnum halfGridPoints) := mem_range_self i
      rw [hx.2] at this
      exact this.2
  refine ⟨est, hest, ?_⟩
  have h := fixedDesignRisk_piecewiseAffine_intervalGrid_le_rate (by norm_num) hx
    (by rw [card_halfGridPoints]) (by norm_num) abs_mem_piecewiseAffineClass hest hσ
  have hc : (halfGridPoints.card : ℝ) = 3 := by exact_mod_cast card_halfGridPoints
  rw [hc] at h
  simpa using h

end Example

end EmpiricalProcess.ConvexRegression
