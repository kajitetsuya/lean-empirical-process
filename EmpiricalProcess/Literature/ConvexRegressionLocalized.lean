/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ConvexRegressionLocalBound
import EmpiricalProcess.Literature.ConvexRegressionAllocation
import EmpiricalProcess.Literature.ConvexRegression
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Kur, Gao, Guntuboyina and Sen (2024), Theorem 4.5: localized bracketing of convex functions

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815, Theorem 4.5 (p. 2806): let
`Ω` be a convex body in the unit ball, `f̃` convex on `Ω` and bounded by `Γ`, and
`B_p(f̃, t, Ω) = {f ∈ C^Γ(Ω) : ∫_Ω |f − f̃|^p ≤ t^p}` ((42)). If `Δ_1, …, Δ_k ⊆ Ω` are
`d`-simplices with disjoint interiors on each of which `f̃` is affine, then for `0 < ε < Γ`,
`t > 0`,

  `log N_[](ε, B_p(f̃, t, Ω), ‖·‖_{p, ∪Δ_i}) ≤ C_{d,p} k (log(Γ/ε))^{d+1} (t/ε)^{d/2}`   (43).

## Main results

* `GaoWellnerPolytopeBracketing d m p C`: the bracketing bound for uniformly bounded convex
  functions on polytopes `{lo_j ≤ φ_j ≤ hi_j, j < m}` (Gao and Wellner 2017, as quoted in the
  paper, p. 2806), an explicit hypothesis.
* `lpBracketingNumber_localizedConvexBall_le`: Theorem 4.5 in parametric form, for cells
  `Δ_i = {ℓ_{ij} ≥ 0, j < m}` given by affine coordinates normalized to `max_{Δ_i} ℓ_{ij} = 1`
  (for a `d`-simplex, `m = d + 1` and `ℓ_{ij}` are the barycentric coordinates), with `f̃`
  concave on each cell (affine in the paper): for `K, L ≥ 1` with
  `(2Γ)^p W ≤ L^p t^p` and `(4Γ)^p · 2dm 2^{−K} W < ε^p/2`, `W = ∑_i |Δ_i|`,
  `log N_[](ε, B_p(f̃, t, Ω), L_p(∪Δ_i)) ≤ k K^m (log L + C (2^{p+2} κ 4^m t^p/ε^p)^{d/(2p)})`,
  `κ = 2 · 4^p · 64^d`. Choosing `K ≍ log(Γ W^{1/p}/ε)` and `L ≍ Γ W^{1/p}/t` gives
  `log N ≲ k (log(e Γ W^{1/p}/ε))^m (log(e Γ W^{1/p}/t) + (t/ε)^{d/2})`, which for `m = d + 1`
  and `(t/ε)^{d/2} ≥ log(eΓ W^{1/p}/t)` is the shape of (43). In Lean the paper's `f̃` is
  written `f₀`, and it is assumed measurable.
* `lpBracketingNumber_localizedConvexBall_le_explicit`: the same with the explicit choices
  `K = ⌈log₂(8(4Γ)^p dmW/ε^p)⌉₊ + 1` and `L = ⌈2ΓW^{1/p}/t⌉₊ + 1`.
* `not_bracketing_bound_of_eps_near_Gamma`: (43) as printed fails for `ε` close to `Γ`, where
  `log(Γ/ε) → 0`; a one-dimensional counterexample.
* Non-vacuity: `affineCell_unitInterval` (the geometric hypotheses for `[0, 1]`) and an example
  for the allocation lemma. The hypothesis `GaoWellnerPolytopeBracketing` is not discharged here.

## Method

The interior of each cell is cut into the dyadic pieces
`A_{i,s} = {2^{−s_j−1} < ℓ_{ij} ≤ 2^{−s_j}, j < m}`, `s ∈ {0, …, K−1}^m`, with enlargements
`Ã_{i,s} = {2^{−s_j−2} ≤ ℓ_{ij} ≤ 2^{1−s_j}}` of overlap at most `4^m`. Each point of the
closure of `A_{i,s}` is a symmetric core point of `Ã_{i,s}` with ratio `1/8`, so a convex
`f − f̃` is bounded there by its `L_p` average over `Ã_{i,s}`
(`abs_rpow_mul_measure_le_lintegral`); the Gao–Wellner bound is applied on each piece, and the
allocation of the paper's proof (`lpBracketingNumber_lpBall_le_of_localBound`) assembles the
pieces. The leftover strip `{min_j ℓ_{ij} ≤ 2^{−K}}` has volume `≤ 2dm 2^{−K}|Δ_i|` and gets the
bracket `f̃ ± 2Γ`.

## Deviations from the paper and what is not covered

* **Decomposition.** The paper proves its Lemma B.5 (a single simplex) by induction over the
  `d + 1` facet directions, with dyadic slabs `K_i` towards each facet ((131)–(143)), and glues
  simplices in the proof of Theorem 4.5 by a second allocation (p. 17). Here one allocation over
  all `k K^m` barycentric dyadic pieces does both. The exponent `m = d + 1` of `K ≍ log(Γ/ε)`
  is the exponent `d + 1` of (43).
* **Gaps in the printed proof.** (i) The count of level vectors contributes
  `(2m + 2) log⌈Γ/t⌉` in (136); in the induction step for `r = 1`, the target bound (131) is
  `C₁ C₂ log(Γ/ε) (t/ε)^{d/2}`, which does not dominate `(2m + 2) log⌈Γ/t⌉ ≍ log(Γ/ε) log(Γ/t)`
  when `t ≍ ε`; the bound here keeps this term as `k K^m log L`. (ii) The last display of the
  proof of Theorem 4.5 (Supplement, p. 18) carries a factor `[log k + log Γ + log(1/ε)]^{d+1}`,
  and `log k` is not bounded by `log(Γ/ε)`; the bound here has no `log k`, because levels are
  normalized by volume. Normalisation remark: the bound `|K_L|, |K_R| ≲ 2^{−m}` (p. 21) uses that
  the body lies in the unit ball and that the widths `b_i − a_i` in (128) are bounded, which
  carries over to the sub-bodies of the induction; (128) should require `b_i − a_i ≤ c`.
* **Error in the statement.** (43) cannot hold for `ε` close to `Γ`
  (`not_bracketing_bound_of_eps_near_Gamma`); `log(Γ/ε)` should be read as `log(cΓ/ε)` for a
  constant `c > 1`, or `ε ≤ Γ/2`.
* **Generality.** Cells are arbitrary polytopes `{ℓ_j ≥ 0}` with normalized affine coordinates
  (any number `m` of them), `f̃` need only be concave on each cell and bounded by `Γ` on `Ω`,
  and `Ω` need not lie in the unit ball (the bound is scale-free through `W`).
* **Hypothesis.** The Gao–Wellner bound enters as `GaoWellnerPolytopeBracketing`; it is not
  proved in this library (the library's own bound,
  `lpBracketingNumber_boundedConvexClass_le_dyadic`, carries extra logarithmic factors).
* **Not done.** A form with an existential constant `C_{d,p}` (it follows from the explicit form
  by elementary estimates of `K` and `log L`), and the deduction of Theorems 3.3–3.6 from (46)
  and (48) through Dudley's bound. Theorem 4.11 on a user-chosen interior core `⋃ S_i`
  (strictly inside the paper's `Ω₀` in general), with the discrete analogues of the local bound
  and of the allocation, is in `ConvexRegressionDiscrete.lean`.
-/

namespace EmpiricalProcess.ConvexRegression

open Set MeasureTheory Function Module
open scoped ENNReal

/-! ### Polytopes in affine coordinates -/

section Cells

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- The cell `{x : ℓ_j(x) ≥ 0 for all j < m}` cut out by affine functions `ℓ_j`. -/
def affineCell (ℓ : Fin m → E →ᵃ[ℝ] ℝ) : Set E := {x | ∀ j, 0 ≤ ℓ j x}

/-- The polytope `{x : lo_j ≤ ℓ_j(x) ≤ hi_j for all j < m}`. -/
def slabPolytope (ℓ : Fin m → E →ᵃ[ℝ] ℝ) (lo hi : Fin m → ℝ) : Set E :=
  {x | ∀ j, lo j ≤ ℓ j x ∧ ℓ j x ≤ hi j}

/-- The dyadic piece `{x : 2^{−s_j−1} < ℓ_j(x) ≤ 2^{−s_j} for all j}` of a cell. -/
def dyadicCellPiece (ℓ : Fin m → E →ᵃ[ℝ] ℝ) (s : Fin m → ℕ) : Set E :=
  {x | ∀ j, (1 / 2 : ℝ) ^ (s j + 1) < ℓ j x ∧ ℓ j x ≤ (1 / 2 : ℝ) ^ s j}

theorem affine_apply_add_smul_sub (ℓ : E →ᵃ[ℝ] ℝ) (x z : E) (c : ℝ) :
    ℓ (x + c • (z - x)) = ℓ x + c * (ℓ z - ℓ x) := by
  have h : x + c • (z - x) = AffineMap.lineMap x z c := by
    rw [AffineMap.lineMap_apply_module', add_comm]
  rw [h, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module', smul_eq_mul]
  ring

theorem convex_slabPolytope (ℓ : Fin m → E →ᵃ[ℝ] ℝ) (lo hi : Fin m → ℝ) :
    Convex ℝ (slabPolytope ℓ lo hi) := by
  intro x hx y hy a b ha hb hab j
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  obtain ⟨hx1, hx2⟩ := hx j
  obtain ⟨hy1, hy2⟩ := hy j
  have e1 : lo j = a * lo j + b * lo j := by rw [← add_mul, hab, one_mul]
  have e2 : hi j = a * hi j + b * hi j := by rw [← add_mul, hab, one_mul]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb,
    mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]

theorem convex_affineCell (ℓ : Fin m → E →ᵃ[ℝ] ℝ) : Convex ℝ (affineCell ℓ) := by
  intro x hx y hy a b ha hb hab j
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  have := hx j
  have := hy j
  positivity

theorem dyadicCellPiece_subset (ℓ : Fin m → E →ᵃ[ℝ] ℝ) (s : Fin m → ℕ) :
    dyadicCellPiece ℓ s ⊆
      slabPolytope ℓ (fun j => (1 / 2 : ℝ) ^ (s j + 1)) (fun j => (1 / 2 : ℝ) ^ s j) :=
  fun _ hx j => ⟨(hx j).1.le, (hx j).2⟩

theorem slabPolytope_dyadic_subset (ℓ : Fin m → E →ᵃ[ℝ] ℝ) (s : Fin m → ℕ) :
    slabPolytope ℓ (fun j => (1 / 2 : ℝ) ^ (s j + 1)) (fun j => (1 / 2 : ℝ) ^ s j) ⊆
      slabPolytope ℓ (fun j => (1 / 2 : ℝ) ^ (s j + 2)) (fun j => 2 * (1 / 2 : ℝ) ^ s j) := by
  intro x hx j
  obtain ⟨h1, h2⟩ := hx j
  simp only at h1 h2 ⊢
  have hu : (0 : ℝ) < (1 / 2) ^ s j := by positivity
  have h3 : (1 / 2 : ℝ) ^ (s j + 2) ≤ (1 / 2) ^ (s j + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact ⟨h3.trans h1, h2.trans (by linarith)⟩

theorem slabPolytope_dyadic_subset_pos (ℓ : Fin m → E →ᵃ[ℝ] ℝ) (s : Fin m → ℕ) :
    slabPolytope ℓ (fun j => (1 / 2 : ℝ) ^ (s j + 2)) (fun j => 2 * (1 / 2 : ℝ) ^ s j) ⊆
      {x | ∀ j, 0 < ℓ j x} :=
  fun _ hx j => lt_of_lt_of_le (by positivity) (hx j).1

theorem setOf_pos_subset_affineCell (ℓ : Fin m → E →ᵃ[ℝ] ℝ) :
    {x | ∀ j, 0 < ℓ j x} ⊆ affineCell ℓ := fun _ hx j => (hx j).le

/-- **Core points of the enlarged dyadic pieces.** A point of the closure
`{2^{−s_j−1} ≤ ℓ_j ≤ 2^{−s_j}}` of a dyadic piece is a symmetric core point, with ratio `1/8`,
of the enlarged piece `{2^{−s_j−2} ≤ ℓ_j ≤ 2^{1−s_j}}`. -/
theorem isSymmetricCorePoint_slabPolytope_dyadic (ℓ : Fin m → E →ᵃ[ℝ] ℝ) (s : Fin m → ℕ)
    {x : E}
    (hx : x ∈ slabPolytope ℓ (fun j => (1 / 2 : ℝ) ^ (s j + 1)) (fun j => (1 / 2 : ℝ) ^ s j)) :
    IsSymmetricCorePoint (1 / 8)
      (slabPolytope ℓ (fun j => (1 / 2 : ℝ) ^ (s j + 2)) (fun j => 2 * (1 / 2 : ℝ) ^ s j)) x := by
  intro z hz c hc j
  rw [affine_apply_add_smul_sub]
  obtain ⟨hx1, hx2⟩ := hx j
  obtain ⟨hz1, hz2⟩ := hz j
  simp only at hx1 hx2 hz1 hz2 ⊢
  set u : ℝ := (1 / 2) ^ s j
  have hu : 0 < u := by positivity
  have e1 : (1 / 2 : ℝ) ^ (s j + 1) = u / 2 := by rw [pow_succ]; ring
  have e2 : (1 / 2 : ℝ) ^ (s j + 2) = u / 4 := by rw [pow_succ, pow_succ]; ring
  rw [e1] at hx1
  rw [e2] at hz1 ⊢
  have hw : |ℓ j z - ℓ j x| ≤ 3 / 2 * u := by
    rw [abs_le]; constructor <;> linarith
  have hcw : |c * (ℓ j z - ℓ j x)| ≤ 1 / 8 * (3 / 2 * u) := by
    rw [abs_mul]
    exact mul_le_mul hc hw (abs_nonneg _) (by norm_num)
  have := abs_le.1 hcw
  constructor <;> linarith [this.1, this.2]

/-- Dyadic levels are unique: `2^{−a−1} < r ≤ 2^{−a}` and `2^{−b−1} < r ≤ 2^{−b}` force
`a = b`. -/
theorem dyadic_level_unique {a b : ℕ} {r : ℝ}
    (ha : (1 / 2 : ℝ) ^ (a + 1) < r ∧ r ≤ (1 / 2 : ℝ) ^ a)
    (hb : (1 / 2 : ℝ) ^ (b + 1) < r ∧ r ≤ (1 / 2 : ℝ) ^ b) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (by omega : a + 1 ≤ b)
    linarith [ha.1, hb.2]
  · have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (by omega : b + 1 ≤ a)
    linarith [ha.2, hb.1]

/-- Every `r ∈ (2^{−K}, 1]` has a dyadic level `s < K`: `2^{−s−1} < r ≤ 2^{−s}`. -/
theorem exists_dyadic_level {r : ℝ} (hr : r ≤ 1) :
    ∀ {K : ℕ}, (1 / 2 : ℝ) ^ K < r →
      ∃ s < K, (1 / 2 : ℝ) ^ (s + 1) < r ∧ r ≤ (1 / 2 : ℝ) ^ s
  | 0, h => by simp at h; linarith
  | K + 1, h => by
    by_cases hK : (1 / 2 : ℝ) ^ K < r
    · obtain ⟨s, hs, h1⟩ := exists_dyadic_level hr hK
      exact ⟨s, by omega, h1⟩
    · exact ⟨K, by omega, h, not_lt.1 hK⟩

/-- At most four dyadic levels `σ` have `2^{−σ−2} ≤ r ≤ 2^{1−σ}`. -/
theorem card_le_four_of_dyadic {r : ℝ} (S : Finset ℕ)
    (hS : ∀ σ ∈ S, (1 / 2 : ℝ) ^ (σ + 2) ≤ r ∧ r ≤ 2 * (1 / 2 : ℝ) ^ σ) : S.card ≤ 4 := by
  rcases S.eq_empty_or_nonempty with h | hne
  · simp [h]
  set σ₀ := S.min' hne
  have hsub : S ⊆ Finset.Icc σ₀ (σ₀ + 3) := by
    intro σ hσ
    refine Finset.mem_Icc.2 ⟨S.min'_le σ hσ, ?_⟩
    by_contra hlt
    push Not at hlt
    have h1 := (hS σ₀ (S.min'_mem hne)).1
    have h2 := (hS σ hσ).2
    have h3 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (Nat.succ_le_of_lt hlt)
    have e : (1 / 2 : ℝ) ^ (σ₀ + 3).succ = (1 / 2) ^ (σ₀ + 2) / 4 := by
      rw [Nat.succ_eq_add_one, show σ₀ + 3 + 1 = σ₀ + 2 + 2 by ring, pow_add]; ring
    have hpos : (0 : ℝ) < (1 / 2) ^ (σ₀ + 2) := by positivity
    linarith
  calc S.card ≤ (Finset.Icc σ₀ (σ₀ + 3)).card := Finset.card_le_card hsub
    _ = 4 := by rw [Nat.card_Icc]; omega

end Cells

/-! ### Volumes and integrals on a union of cells -/

section Volume

variable {d m : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

theorem isClosed_slabPolytope (ℓ : Fin m → 𝔼 →ᵃ[ℝ] ℝ) (lo hi : Fin m → ℝ) :
    IsClosed (slabPolytope ℓ lo hi) := by
  simp only [slabPolytope, ofPred_forall, ofPred_and]
  exact isClosed_iInter fun j =>
    (isClosed_le continuous_const (ℓ j).continuous_of_finiteDimensional).inter
      (isClosed_le (ℓ j).continuous_of_finiteDimensional continuous_const)

theorem isClosed_affineCell (ℓ : Fin m → 𝔼 →ᵃ[ℝ] ℝ) : IsClosed (affineCell ℓ) := by
  simp only [affineCell, ofPred_forall]
  exact isClosed_iInter fun j =>
    isClosed_le continuous_const (ℓ j).continuous_of_finiteDimensional

theorem measurableSet_dyadicCellPiece (ℓ : Fin m → 𝔼 →ᵃ[ℝ] ℝ) (s : Fin m → ℕ) :
    MeasurableSet (dyadicCellPiece ℓ s) := by
  simp only [dyadicCellPiece, ofPred_forall, ofPred_and]
  exact MeasurableSet.iInter fun j =>
    (measurableSet_lt measurable_const (ℓ j).continuous_of_finiteDimensional.measurable).inter
      (measurableSet_le (ℓ j).continuous_of_finiteDimensional.measurable measurable_const)

theorem setOf_pos_subset_interior_affineCell (ℓ : Fin m → 𝔼 →ᵃ[ℝ] ℝ) :
    {x | ∀ j, 0 < ℓ j x} ⊆ interior (affineCell ℓ) := by
  refine interior_maximal (setOf_pos_subset_affineCell ℓ) ?_
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const (ℓ j).continuous_of_finiteDimensional

/-- **Thin boundary strips of a normalized cell.** If `v ∈ Δ = {ℓ ≥ 0}` has `ℓ_j(v) = 1` and
`0 < 2η ≤ 1`, then `|Δ ∩ {ℓ_j ≤ η}| ≤ 2dη |Δ|` in `ℝ^d`. Proof: the homothety of ratio `1 − 2η`
about `v` maps `Δ` into `Δ ∩ {ℓ_j ≥ 2η}`; Bernoulli. -/
theorem volume_affineCell_inter_le (ℓ : Fin m → 𝔼 →ᵃ[ℝ] ℝ) (j : Fin m) {v : 𝔼}
    (hv : v ∈ affineCell ℓ) (hvj : ℓ j v = 1) (hfin : volume (affineCell ℓ) ≠ ⊤) {η : ℝ}
    (hη : 0 < η) (hη1 : 2 * η ≤ 1) :
    volume (affineCell ℓ ∩ {x | ℓ j x ≤ η}) ≤
      ENNReal.ofReal (2 * d * η) * volume (affineCell ℓ) := by
  set c : ℝ := 1 - 2 * η with hc
  have hc0 : 0 ≤ c := by linarith
  set Δ := affineCell ℓ
  set A := AffineMap.homothety v c '' Δ
  have hAΔ : A ⊆ Δ := by
    rintro _ ⟨y, hy, rfl⟩
    rw [homothety_apply_eq_add]
    have := convex_affineCell ℓ hv hy (by linarith : (0 : ℝ) ≤ 1 - c) hc0 (by ring)
    convert this using 1
    module
  have hdisj : Disjoint A (Δ ∩ {x | ℓ j x ≤ η}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨-, hle⟩
    simp only [mem_ofPred_eq, homothety_apply_eq_add, affine_apply_add_smul_sub, hvj] at hle
    have := hy j
    nlinarith
  have hSm : MeasurableSet (Δ ∩ {x | ℓ j x ≤ η}) :=
    (isClosed_affineCell ℓ).measurableSet.inter
      (measurableSet_le (ℓ j).continuous_of_finiteDimensional.measurable measurable_const)
  have hvolA : volume A = ENNReal.ofReal (c ^ d) * volume Δ := by
    rw [Measure.addHaar_image_homothety, finrank_euclideanSpace_fin, abs_of_nonneg (by positivity)]
  have hsum : ENNReal.ofReal (c ^ d) * volume Δ + volume (Δ ∩ {x | ℓ j x ≤ η}) ≤ volume Δ := by
    rw [← hvolA, ← measure_union hdisj hSm]
    exact measure_mono (union_subset hAΔ inter_subset_left)
  have hbern : 1 ≤ 2 * d * η + c ^ d := by
    have := one_add_mul_le_pow (a := -(2 * η)) (by linarith) d
    simp only [hc, sub_eq_add_neg]
    nlinarith
  have hfinA : ENNReal.ofReal (c ^ d) * volume Δ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  refine (ENNReal.add_le_add_iff_left hfinA).1 (hsum.trans ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
  conv_lhs => rw [← one_mul (volume Δ)]
  exact mul_le_mul' (ENNReal.one_le_ofReal.2 hbern) le_rfl

theorem volume_comap_val_preimage {U : Set 𝔼} (hU : MeasurableSet U) {S : Set 𝔼} (hSU : S ⊆ U) :
    volume.comap (Subtype.val : U → 𝔼) (Subtype.val ⁻¹' S) = volume S := by
  rw [(MeasurableEmbedding.subtype_coe hU).comap_apply, Subtype.image_preimage_coe,
    inter_eq_right.2 hSU]

theorem setLIntegral_comap_val {U : Set 𝔼} (hU : MeasurableSet U) {S : Set 𝔼} (hS : MeasurableSet S)
    (hSU : S ⊆ U) (F : 𝔼 → ℝ≥0∞) :
    ∫⁻ y in Subtype.val ⁻¹' S, F y ∂(volume.comap (Subtype.val : U → 𝔼)) = ∫⁻ x in S, F x := by
  have hemb := MeasurableEmbedding.subtype_coe hU
  rw [← lintegral_indicator (hS.preimage measurable_subtype_coe)]
  have : (Subtype.val ⁻¹' S).indicator (fun y : U => F y) = fun y : U => S.indicator F y := by
    funext y
    by_cases hy : (y : 𝔼) ∈ S
    · rw [indicator_of_mem (show y ∈ Subtype.val ⁻¹' S from hy), indicator_of_mem hy]
    · rw [indicator_of_notMem (show y ∉ Subtype.val ⁻¹' S from hy), indicator_of_notMem hy]
  rw [this, ← hemb.lintegral_map (fun x => S.indicator F x), map_comap_subtype_coe hU,
    lintegral_indicator hS, Measure.restrict_restrict hS, inter_eq_left.2 hSU]

theorem lintegral_comap_val {U : Set 𝔼} (hU : MeasurableSet U) (F : 𝔼 → ℝ≥0∞) :
    ∫⁻ y, F y ∂(volume.comap (Subtype.val : U → 𝔼)) = ∫⁻ x in U, F x := by
  rw [← (MeasurableEmbedding.subtype_coe hU).lintegral_map, map_comap_subtype_coe hU]

end Volume

/-! ### The Gao–Wellner hypothesis and Theorem 4.5 -/

/-- **Gao–Wellner bracketing bound on polytopes (hypothesis).** Let `d ≥ 1` (for `d = 0` the
bound would read `log N ≤ C`, which fails on a one-point space, so the statement is vacuous
there). For every bounded polytope
`P = {x ∈ ℝ^d : lo_j ≤ φ_j(x) ≤ hi_j, j < m}` (`φ_j` affine), every `B > 0` and every `η > 0`,
the convex functions on `P` bounded by `B` are covered, on `P`, by at most
`exp(C (B |P|^{1/p}/η)^{d/2})` measurable brackets `[l, u]` with `|l|, |u| ≤ B`, `l ≤ u` on `P`
and `∫_P |u − l|^p ≤ η^p`.

This is the bound of F. Gao and J. A. Wellner, *Entropy of convex functions on ℝ^d*, Constr.
Approx. 46 (2017), 565–592 (see also C. R. Doss, *Bracketing numbers of convex and m-monotone
functions on polytopes*, J. Approx. Theory 256 (2020), 105425), as cited in Kur, Gao,
Guntuboyina and Sen (2024), p. 2806 ("If the `L_p` constraint is dropped, then the bracketing
entropy is of the order `(Γ/ε)^{d/2}`") and Table 3 (p. 2793); no theorem number is given
there. The uniform form stated here (a constant depending on `d`, `p`, `m` only, valid for all
`η > 0`) follows from the bound for one simplex: a bounded polytope with at most `2m` facets is a
union of at most `N(d, m)` simplices with disjoint interiors, all affinely equivalent, and
`(B|Δ|^{1/p}/η)` is affine invariant; for `η ≥ 2B|P|^{1/p}` the single bracket `[−B, B]`
suffices; brackets can be truncated to `[−B, B]` and restricted to those meeting the class. It is
not proved in this library. -/
def GaoWellnerPolytopeBracketing (d m : ℕ) (p C : ℝ) : Prop :=
  1 ≤ d → ∀ (φ : Fin m → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (lo hi : Fin m → ℝ) (B η : ℝ),
    0 < B → 0 < η → Bornology.IsBounded (slabPolytope φ lo hi) →
    ∃ T : Finset ((EuclideanSpace ℝ (Fin d) → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ)),
      Real.log T.card ≤
        C * (B * (volume (slabPolytope φ lo hi)).toReal ^ (1 / p) / η) ^ ((d : ℝ) / 2) ∧
      (∀ b ∈ T, Measurable b.1 ∧ Measurable b.2 ∧ (∀ x, |b.1 x| ≤ B) ∧
        (∀ x, |b.2 x| ≤ B) ∧ (∀ x ∈ slabPolytope φ lo hi, b.1 x ≤ b.2 x) ∧
        ∫⁻ x in slabPolytope φ lo hi, ENNReal.ofReal (|b.2 x - b.1 x| ^ p) ≤
          ENNReal.ofReal (η ^ p)) ∧
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ (slabPolytope φ lo hi) g →
        (∀ x ∈ slabPolytope φ lo hi, |g x| ≤ B) →
        ∃ b ∈ T, ∀ x ∈ slabPolytope φ lo hi, b.1 x ≤ g x ∧ g x ≤ b.2 x

section Localized

variable {d m : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The class `B_p(f₀, t, Ω) = {f ∈ C^Γ(Ω) : ∫_Ω |f − f₀|^p ≤ t^p}` of Kur, Gao, Guntuboyina and
Sen (2024), (42) (p. 2806): convex functions on `Ω` bounded by `Γ` in an `L_p(Ω)` ball of radius
`t` about `f₀` (lower Lebesgue integral; no measurability is imposed). -/
def localizedConvexBall (Ω : Set 𝔼) (Γ : ℝ) (f₀ : 𝔼 → ℝ) (p t : ℝ) : Set (𝔼 → ℝ) :=
  {f | f ∈ boundedConvexClass Ω Γ ∧
    ∫⁻ x in Ω, ENNReal.ofReal (|f x - f₀ x| ^ p) ≤ ENNReal.ofReal (t ^ p)}

/-- **Kur, Gao, Guntuboyina and Sen (2024), Theorem 4.5 (p. 2806), parametric form.** Let
`Δ_i = {x ∈ ℝ^d : ℓ_{ij}(x) ≥ 0, j < m}` (`i ∈ ι`, `k = #ι`) be bounded cells with disjoint
interiors, each `ℓ_{ij}` affine with `ℓ_{ij} ≤ 1` on `Δ_i` and `ℓ_{ij}(v) = 1` at some `v ∈ Δ_i`
(for `d`-simplices: `m = d + 1` barycentric coordinates). Let `Δ_i ⊆ Ω`, `Γ ≥ 0`, `f₀` measurable,
`|f₀| ≤ Γ` on `Ω` and concave on each `Δ_i` (affine in the paper), `p ≥ 1`, `d ≥ 1`, and
assume the Gao–Wellner bound `GaoWellnerPolytopeBracketing d m p C`. Let `W = ∑_i |Δ_i|`,
`t, ε > 0` and `K, L ≥ 1` with `(2Γ)^p W ≤ L^p t^p` and `(4Γ)^p · 2dm 2^{−K} W < ε^p/2`.
Then, for brackets in `L_p` of Lebesgue measure on `U = ⋃_i Δ_i`,
`log N_[](ε, B_p(f₀, t, Ω), L_p(U)) ≤ k K^m (log L + C (2^{p+2} κ 4^m t^p/ε^p)^{d/(2p)})` with
`κ = 2 · 4^p · 64^d`.

With `K ≍ log(Γ W^{1/p}/ε)` this is `≲ k (log(eΓW^{1/p}/ε))^m (log L + (t/ε)^{d/2})`, the bound
(43) for `m = d + 1` when `(t/ε)^{d/2} ≳ log L`. See the module docstring for the deviations (a
single barycentric dyadic decomposition instead of the facet induction of Supplement Lemma B.5;
the count term `log L`; the statement's failure for `ε` near `Γ`). Non-vacuity: the hypothesis
`hGW` is a literature result not proved in this library, so no unconditional instance is given;
`affineCell_unitInterval` checks the geometric hypotheses for `[0, 1]`. -/
theorem lpBracketingNumber_localizedConvexBall_le {p : ℝ} (hp : 1 ≤ p) {C : ℝ} (hC : 0 ≤ C)
    (hGW : GaoWellnerPolytopeBracketing d m p C) (hd : 1 ≤ d) {ι : Type*} [Fintype ι]
    (ℓ : ι → Fin m → 𝔼 →ᵃ[ℝ] ℝ) (hle1 : ∀ i, ∀ x ∈ affineCell (ℓ i), ∀ j, ℓ i j x ≤ 1)
    (hvert : ∀ i j, ∃ v ∈ affineCell (ℓ i), ℓ i j v = 1)
    (hbdd : ∀ i, Bornology.IsBounded (affineCell (ℓ i)))
    (hdisj : Pairwise fun i i' =>
      Disjoint (interior (affineCell (ℓ i))) (interior (affineCell (ℓ i'))))
    {Ω : Set 𝔼} (hΩ : ∀ i, affineCell (ℓ i) ⊆ Ω) {Γ : ℝ} (hΓ : 0 ≤ Γ) {f₀ : 𝔼 → ℝ}
    (hf₀m : Measurable f₀) (hf₀Γ : ∀ x ∈ Ω, |f₀ x| ≤ Γ)
    (hf₀ : ∀ i, ConcaveOn ℝ (affineCell (ℓ i)) f₀) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hLt : (2 * Γ) ^ p * ∑ i, (volume (affineCell (ℓ i))).toReal ≤ (L : ℝ) ^ p * t ^ p)
    (hKZ : (4 * Γ) ^ p * (2 * d * m * (1 / 2 : ℝ) ^ K *
      ∑ i, (volume (affineCell (ℓ i))).toReal) < ε ^ p / 2) :
    ∃ N : ℕ, Real.log N ≤ Fintype.card ι * K ^ m *
        (Real.log L + C * (2 ^ (p + 2) * (2 * 4 ^ p * 64 ^ d) * 4 ^ m * t ^ p / ε ^ p) ^
          ((d : ℝ) / (2 * p))) ∧
      lpBracketingNumber (volume.comap (Subtype.val : (⋃ i, affineCell (ℓ i)) → 𝔼))
        (ENNReal.ofReal p) (ENNReal.ofReal ε)
        ((fun f (y : ⋃ i, affineCell (ℓ i)) => f y) '' localizedConvexBall Ω Γ f₀ p t) ≤ N := by
  classical
  have hp0 : 0 < p := by linarith
  set U := ⋃ i, affineCell (ℓ i) with hUdef
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun i => (isClosed_affineCell _).measurableSet
  have hcellU : ∀ i, affineCell (ℓ i) ⊆ U := fun i => subset_iUnion (fun i => affineCell (ℓ i)) i
  have hUΩ : U ⊆ Ω := iUnion_subset hΩ
  have hcellfin : ∀ i, volume (affineCell (ℓ i)) ≠ ⊤ := fun i => (hbdd i).measure_lt_top.ne
  set μ : Measure U := volume.comap Subtype.val with hμdef
  have hemb := MeasurableEmbedding.subtype_coe hUm
  have hμuniv : μ univ ≤ ∑ i, volume (affineCell (ℓ i)) := by
    rw [hemb.comap_apply, image_univ, Subtype.range_coe]
    exact measure_iUnion_fintype_le _ _
  have hsumfin : ∑ i, volume (affineCell (ℓ i)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun i _ => (hcellfin i).lt_top).ne
  have : IsFiniteMeasure μ := ⟨hμuniv.trans_lt hsumfin.lt_top⟩
  set W := ∑ i, (volume (affineCell (ℓ i))).toReal with hWdef
  have hW : ∑ i, volume (affineCell (ℓ i)) = ENNReal.ofReal W := by
    rw [hWdef, ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hcellfin i)).symm
  have hVW : (μ univ).toReal ≤ W := by
    have := ENNReal.toReal_mono hsumfin hμuniv
    rwa [hW, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)] at this
  -- the pieces
  set lo : (Fin m → Fin K) → Fin m → ℝ := fun s j => (1 / 2 : ℝ) ^ ((s j : ℕ) + 1)
  set hi : (Fin m → Fin K) → Fin m → ℝ := fun s j => (1 / 2 : ℝ) ^ (s j : ℕ)
  set lo' : (Fin m → Fin K) → Fin m → ℝ := fun s j => (1 / 2 : ℝ) ^ ((s j : ℕ) + 2)
  set hi' : (Fin m → Fin K) → Fin m → ℝ := fun s j => 2 * (1 / 2 : ℝ) ^ (s j : ℕ)
  let A : ι × (Fin m → Fin K) → Set U := fun q =>
    Subtype.val ⁻¹' dyadicCellPiece (ℓ q.1) (fun j => (q.2 j : ℕ))
  let Abar : ι × (Fin m → Fin K) → Set U := fun q =>
    Subtype.val ⁻¹' slabPolytope (ℓ q.1) (lo q.2) (hi q.2)
  let Ã : ι × (Fin m → Fin K) → Set U := fun q =>
    Subtype.val ⁻¹' slabPolytope (ℓ q.1) (lo' q.2) (hi' q.2)
  have hPcell : ∀ q : ι × (Fin m → Fin K),
      slabPolytope (ℓ q.1) (lo' q.2) (hi' q.2) ⊆ affineCell (ℓ q.1) := fun q =>
    (slabPolytope_dyadic_subset_pos (ℓ q.1) (fun j => (q.2 j : ℕ))).trans
      (setOf_pos_subset_affineCell _)
  have hP'cell : ∀ q : ι × (Fin m → Fin K),
      slabPolytope (ℓ q.1) (lo q.2) (hi q.2) ⊆ affineCell (ℓ q.1) := fun q =>
    (slabPolytope_dyadic_subset (ℓ q.1) (fun j => (q.2 j : ℕ))).trans (hPcell q)
  have hAm : ∀ q, MeasurableSet (A q) := fun q =>
    (measurableSet_dyadicCellPiece _ _).preimage measurable_subtype_coe
  have hÃm : ∀ q, MeasurableSet (Ã q) := fun q =>
    (isClosed_slabPolytope _ _ _).measurableSet.preimage measurable_subtype_coe
  have hAAbar : ∀ q, A q ⊆ Abar q := fun q y hy =>
    dyadicCellPiece_subset (ℓ q.1) (fun j => (q.2 j : ℕ)) hy
  have hAbarÃ : ∀ q, Abar q ⊆ Ã q := fun q y hy =>
    slabPolytope_dyadic_subset (ℓ q.1) (fun j => (q.2 j : ℕ)) hy
  -- enlarged pieces of different cells are disjoint
  have hcross : ∀ {q q' : ι × (Fin m → Fin K)} {x : 𝔼},
      x ∈ slabPolytope (ℓ q.1) (lo' q.2) (hi' q.2) →
      x ∈ slabPolytope (ℓ q'.1) (lo' q'.2) (hi' q'.2) → q.1 = q'.1 := by
    intro q q' x hx hx'
    by_contra hne
    exact (hdisj hne).le_bot ⟨setOf_pos_subset_interior_affineCell _
      (slabPolytope_dyadic_subset_pos _ (fun j => (q.2 j : ℕ)) hx),
      setOf_pos_subset_interior_affineCell _
      (slabPolytope_dyadic_subset_pos _ (fun j => (q'.2 j : ℕ)) hx')⟩
  have hdisjA : Pairwise (Disjoint on A) := by
    intro q q' hqq'
    rw [onFun, Set.disjoint_left]
    intro y hy hy'
    have h1 := hcross (hAbarÃ q (hAAbar q hy)) (hAbarÃ q' (hAAbar q' hy'))
    have h2 : q.2 ≠ q'.2 := fun h => hqq' (Prod.ext h1 h)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h2
    have hy1 := hy j
    have hy2 := hy' j
    rw [show q'.1 = q.1 from h1.symm] at hy2
    exact hj (Fin.ext (dyadic_level_unique hy1 hy2))
  have hover : ∀ (y : U) (s : Finset (ι × (Fin m → Fin K))), (∀ q ∈ s, y ∈ Ã q) →
      s.card ≤ 4 ^ m := by
    intro y s hs
    rcases s.eq_empty_or_nonempty with h | ⟨q₀, hq₀⟩
    · simp [h]
    have hfst : ∀ q ∈ s, q.1 = q₀.1 := fun q hq => hcross (hs q hq) (hs q₀ hq₀)
    have hinj : Set.InjOn Prod.snd (s : Set (ι × (Fin m → Fin K))) := by
      intro q hq q' hq' h
      exact Prod.ext ((hfst q hq).trans (hfst q' hq').symm) h
    rw [← Finset.card_image_of_injOn hinj]
    set S := s.image Prod.snd
    have hsub : S ⊆ Fintype.piFinset fun j => S.image fun σ => σ j := by
      intro σ hσ
      exact Fintype.mem_piFinset.2 fun j => Finset.mem_image.2 ⟨σ, hσ, rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Fintype.card_piFinset]
    calc ∏ j, (S.image fun σ => σ j).card ≤ ∏ _j : Fin m, 4 := by
          refine Finset.prod_le_prod fun j _ => ?_
          rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
          refine card_le_four_of_dyadic (r := ℓ q₀.1 j y) _ fun σ hσ => ?_
          obtain ⟨τ, hτ, rfl⟩ := Finset.mem_map.1 hσ
          obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 hτ
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hσ'
          have := hs q hq j
          rw [hfst q hq] at this
          exact this
      _ = 4 ^ m := by simp
  -- the class on `U`
  set F : Set (U → ℝ) := (fun f (y : U) => f y) '' localizedConvexBall Ω Γ f₀ p t
  set g₀ : U → ℝ := fun y => f₀ y
  have hg₀ : Measurable g₀ := hf₀m.comp measurable_subtype_coe
  have hg₀b : ∀ y : U, |g₀ y| ≤ Γ := fun y => hf₀Γ y (hUΩ y.2)
  have hg₀L : MemLp g₀ (ENNReal.ofReal p) μ :=
    MemLp.of_bound hg₀.aestronglyMeasurable Γ (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hg₀b y)
  have hFG : ∀ f ∈ F, ∀ y, |f y - g₀ y| ≤ 2 * Γ := by
    rintro _ ⟨f, hf, rfl⟩ y
    have h1 := hf.1.2 y (hUΩ y.2)
    have h2 := hg₀b y
    calc |f y - g₀ y| ≤ |f y| + |g₀ y| := abs_sub _ _
      _ ≤ 2 * Γ := by linarith
  set κ : ℝ := 2 * 4 ^ p * 64 ^ d with hκdef
  have hκ : 0 < κ := by positivity
  have hloc : ∀ f ∈ F, ∀ q, ∀ y ∈ Abar q, ENNReal.ofReal (|f y - g₀ y| ^ p) * μ (Ã q) ≤
      ENNReal.ofReal κ * ∫⁻ y' in Ã q, ENNReal.ofReal (|f y' - g₀ y'| ^ p) ∂μ := by
    rintro _ ⟨f, hf, rfl⟩ q y hy
    set S := slabPolytope (ℓ q.1) (lo' q.2) (hi' q.2)
    have hSU : S ⊆ U := (hPcell q).trans (hcellU q.1)
    have hSm : MeasurableSet S := (isClosed_slabPolytope _ _ _).measurableSet
    have hcore := isSymmetricCorePoint_slabPolytope_dyadic (ℓ q.1) (fun j => (q.2 j : ℕ)) hy
    have hconv : ConvexOn ℝ S (fun x => f x - f₀ x) :=
      (hf.1.1.subset ((hPcell q).trans (hΩ q.1)) (convex_slabPolytope _ _ _)).sub
        ((hf₀ q.1).subset (hPcell q) (convex_slabPolytope _ _ _))
    have h := abs_rpow_mul_measure_le_lintegral volume (convex_slabPolytope _ _ _) hSm
      (by norm_num) (by norm_num) hcore hconv hp0
    rw [finrank_euclideanSpace_fin, show (8 : ℝ) / (1 / 8) = 64 by norm_num] at h
    rw [volume_comap_val_preimage hUm hSU,
      setLIntegral_comap_val hUm hSm hSU (fun x => ENNReal.ofReal (|f x - f₀ x| ^ p))]
    exact h
  have hpiece : ∀ q, ∀ β e : ℝ, 0 < β → 0 < e → ∃ T : Finset ((U → ℝ) × (U → ℝ)),
      Real.log T.card ≤ C * (β * (μ (Abar q)).toReal / e) ^ ((d : ℝ) / (2 * p)) ∧
      (∀ b ∈ T, Measurable b.1 ∧ Measurable b.2 ∧
        MemLp b.1 (ENNReal.ofReal p) (μ.restrict (A q)) ∧
        MemLp b.2 (ENNReal.ofReal p) (μ.restrict (A q)) ∧ (∀ y ∈ A q, b.1 y ≤ b.2 y) ∧
        ∫⁻ y in A q, ENNReal.ofReal (|b.2 y - b.1 y| ^ p) ∂μ ≤ ENNReal.ofReal e) ∧
      ∀ f ∈ F, (∀ y ∈ Abar q, |f y - g₀ y| ^ p ≤ β) →
        ∃ b ∈ T, ∀ y ∈ A q, b.1 y ≤ f y ∧ f y ≤ b.2 y := by
    intro q β e hβ he
    set P := slabPolytope (ℓ q.1) (lo q.2) (hi q.2)
    have hPU : P ⊆ U := (hP'cell q).trans (hcellU q.1)
    have hPm : MeasurableSet P := (isClosed_slabPolytope _ _ _).measurableSet
    have hPb : Bornology.IsBounded P := (hbdd q.1).subset (hP'cell q)
    set B := β ^ (1 / p) with hBdef
    have hB : 0 < B := Real.rpow_pos_of_pos hβ _
    obtain ⟨T₀, hT₀log, hT₀b, hT₀cov⟩ := hGW hd (ℓ q.1) (lo q.2) (hi q.2) B (e ^ (1 / p)) hB
      (Real.rpow_pos_of_pos he _) hPb
    let lift : (𝔼 → ℝ) × (𝔼 → ℝ) → (U → ℝ) × (U → ℝ) := fun b =>
      (fun y => f₀ y + b.1 y, fun y => f₀ y + b.2 y)
    have hμAbar : μ (Abar q) = volume P := volume_comap_val_preimage hUm hPU
    refine ⟨T₀.image lift, ?_, ?_, ?_⟩
    · have hrhs : C * (B * (volume P).toReal ^ (1 / p) / e ^ (1 / p)) ^ ((d : ℝ) / 2) =
          C * (β * (μ (Abar q)).toReal / e) ^ ((d : ℝ) / (2 * p)) := by
        rw [hμAbar, hBdef, ← Real.mul_rpow hβ.le ENNReal.toReal_nonneg,
          ← Real.div_rpow (by positivity) he.le, ← Real.rpow_mul (by positivity)]
        congr 2
        field_simp
      rw [← hrhs]
      refine le_trans ?_ hT₀log
      rcases Nat.eq_zero_or_pos (T₀.image lift).card with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg _
      · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Finset.card_image_le)
    · intro b hb
      obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT₀b b₀ hb₀
      have hm1 : Measurable fun y : U => f₀ y + b₀.1 y :=
        hg₀.add (h1.comp measurable_subtype_coe)
      have hm2 : Measurable fun y : U => f₀ y + b₀.2 y :=
        hg₀.add (h2.comp measurable_subtype_coe)
      refine ⟨hm1, hm2, ?_, ?_, fun y hy => ?_, ?_⟩
      · exact MemLp.of_bound hm1.aestronglyMeasurable (Γ + B) (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs]
          exact (abs_add_le _ _).trans (add_le_add (hg₀b y) (h3 y)))
      · exact MemLp.of_bound hm2.aestronglyMeasurable (Γ + B) (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs]
          exact (abs_add_le _ _).trans (add_le_add (hg₀b y) (h4 y)))
      · have := h5 y (dyadicCellPiece_subset _ _ hy)
        show f₀ y + b₀.1 y ≤ f₀ y + b₀.2 y
        linarith
      · show ∫⁻ y in A q, ENNReal.ofReal (|(f₀ y + b₀.2 y) - (f₀ y + b₀.1 y)| ^ p) ∂μ ≤ _
        simp_rw [add_sub_add_left_eq_sub]
        calc ∫⁻ y in A q, ENNReal.ofReal (|b₀.2 y - b₀.1 y| ^ p) ∂μ
            ≤ ∫⁻ y in Abar q, ENNReal.ofReal (|b₀.2 y - b₀.1 y| ^ p) ∂μ :=
              lintegral_mono_set (hAAbar q)
          _ = ∫⁻ x in P, ENNReal.ofReal (|b₀.2 x - b₀.1 x| ^ p) :=
              setLIntegral_comap_val hUm hPm hPU
                (fun x => ENNReal.ofReal (|b₀.2 x - b₀.1 x| ^ p))
          _ ≤ ENNReal.ofReal ((e ^ (1 / p)) ^ p) := h6
          _ = ENNReal.ofReal e := by
              rw [← Real.rpow_mul he.le, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    · rintro _ ⟨f, hf, rfl⟩ hfb
      have hconv : ConvexOn ℝ P (fun x => f x - f₀ x) :=
        (hf.1.1.subset ((hP'cell q).trans (hΩ q.1)) (convex_slabPolytope _ _ _)).sub
          ((hf₀ q.1).subset (hP'cell q) (convex_slabPolytope _ _ _))
      have hbd : ∀ x ∈ P, |f x - f₀ x| ≤ B := by
        intro x hx
        have h := hfb ⟨x, hPU hx⟩ hx
        have h' := Real.rpow_le_rpow (by positivity) h (by positivity : (0 : ℝ) ≤ 1 / p)
        rwa [one_div, Real.rpow_rpow_inv (abs_nonneg _) hp0.ne', ← one_div] at h'
      obtain ⟨b₀, hb₀, hcov⟩ := hT₀cov (fun x => f x - f₀ x) hconv hbd
      refine ⟨lift b₀, Finset.mem_image_of_mem _ hb₀, fun y hy => ?_⟩
      have := hcov y (dyadicCellPiece_subset _ _ hy)
      show f₀ y + b₀.1 y ≤ f y ∧ f y ≤ f₀ y + b₀.2 y
      constructor <;> linarith [this.1, this.2]
  -- the leftover strip
  have hZsub : (⋃ q, A q)ᶜ ⊆ ⋃ i, ⋃ j : Fin m,
      Subtype.val ⁻¹' (affineCell (ℓ i) ∩ {x | ℓ i j x ≤ (1 / 2 : ℝ) ^ K}) := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 y.2
    by_contra hno
    simp only [mem_iUnion, not_exists] at hno
    have hlev : ∀ j, ∃ s < K, (1 / 2 : ℝ) ^ (s + 1) < ℓ i j y ∧ ℓ i j y ≤ (1 / 2 : ℝ) ^ s := by
      intro j
      refine exists_dyadic_level (hle1 i y hi j) ?_
      by_contra hle
      exact hno i j ⟨hi, not_lt.1 hle⟩
    choose s hsK hs using hlev
    exact hy (mem_iUnion.2 ⟨(i, fun j => ⟨s j, hsK j⟩), fun j => hs j⟩)
  have hμZ : μ (⋃ q, A q)ᶜ ≤
      ENNReal.ofReal (2 * d * (1 / 2 : ℝ) ^ K) * m * ∑ i, volume (affineCell (ℓ i)) := by
    have hK2 : 2 * (1 / 2 : ℝ) ^ K ≤ 1 := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hK
      linarith
    calc μ (⋃ q, A q)ᶜ ≤ ∑ i, ∑ j : Fin m,
          μ (Subtype.val ⁻¹' (affineCell (ℓ i) ∩ {x | ℓ i j x ≤ (1 / 2 : ℝ) ^ K})) :=
          (measure_mono hZsub).trans ((measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _))
      _ ≤ ∑ i, ∑ _j : Fin m,
          ENNReal.ofReal (2 * d * (1 / 2 : ℝ) ^ K) * volume (affineCell (ℓ i)) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [volume_comap_val_preimage hUm (inter_subset_left.trans (hcellU i))]
          obtain ⟨v, hv, hvj⟩ := hvert i j
          exact volume_affineCell_inter_le (ℓ i) j hv hvj (hcellfin i) (by positivity) hK2
      _ = ENNReal.ofReal (2 * d * (1 / 2 : ℝ) ^ K) * m * ∑ i, volume (affineCell (ℓ i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hZ : ENNReal.ofReal ((2 * (2 * Γ)) ^ p) * μ (⋃ q, A q)ᶜ <
      ENNReal.ofReal (ε ^ p / 2) := by
    calc ENNReal.ofReal ((2 * (2 * Γ)) ^ p) * μ (⋃ q, A q)ᶜ
        ≤ ENNReal.ofReal ((2 * (2 * Γ)) ^ p) *
            (ENNReal.ofReal (2 * d * (1 / 2 : ℝ) ^ K) * m * ENNReal.ofReal W) := by
          rw [← hW]; gcongr
      _ = ENNReal.ofReal ((4 * Γ) ^ p * (2 * d * m * (1 / 2 : ℝ) ^ K * W)) := by
          rw [show (m : ℝ≥0∞) = ENNReal.ofReal m by simp, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring_nf
      _ < ENNReal.ofReal (ε ^ p / 2) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hKZ
  have hLt' : (2 * Γ) ^ p * (μ univ).toReal ≤ (L : ℝ) ^ p * t ^ p :=
    (mul_le_mul_of_nonneg_left hVW (by positivity)).trans hLt
  obtain ⟨N, hN, hbr⟩ := lpBracketingNumber_lpBall_le_of_localBound (μ := μ) hp A Abar Ã hAm
    hÃm hdisjA hAAbar hAbarÃ (M := 4 ^ m) (by positivity) hover hg₀ hg₀L (by positivity) hFG hκ
    hloc hC (by positivity) hpiece ht hε hL hLt' hZ
  refine ⟨N, ?_, le_trans (bracketingNumber_mono_set ?_) hbr⟩
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hN
    push_cast at hN
    convert hN using 3
  · rintro _ ⟨f, hf, rfl⟩
    refine ⟨⟨f, hf, rfl⟩, ?_⟩
    rw [lintegral_comap_val hUm (fun x => ENNReal.ofReal (|f x - f₀ x| ^ p))]
    exact (lintegral_mono_set hUΩ).trans hf.2

end Localized

/-- **Theorem 4.5 with explicit parameters.** Under the hypotheses of
`lpBracketingNumber_localizedConvexBall_le`, with `W = ∑_i |Δ_i|`,
`X = 8 (4Γ)^p d m W/ε^p`, `K = ⌈log₂ X⌉₊ + 1` and `L = ⌈2Γ W^{1/p}/t⌉₊ + 1`,
`log N_[](ε, B_p(f̃, t, Ω), L_p(U)) ≤ k K^m (log L + C (2^{p+2} κ 4^m t^p/ε^p)^{d/(2p)})`,
`κ = 2 · 4^p · 64^d`. Since `K ≤ log₂ X + 2` and `log L ≤ log(2 + 2ΓW^{1/p}/t)`, this is
`log N ≲_{d,p,m} k (1 + log₊(ΓW^{1/p}/ε))^m (log(2 + ΓW^{1/p}/t) + (t/ε)^{d/2})`: the bound
(43) of Kur, Gao, Guntuboyina and Sen (2024) (p. 2806) for `m = d + 1`, with `log(Γ/ε)` read as
`1 + log₊(ΓW^{1/p}/ε)` and the additional count term `log(2 + ΓW^{1/p}/t)`, which (43) does
not have; the printed proof does not justify dropping it when `t ≍ ε` (see the module
docstring). -/
theorem lpBracketingNumber_localizedConvexBall_le_explicit {d m : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {C : ℝ} (hC : 0 ≤ C) (hGW : GaoWellnerPolytopeBracketing d m p C) (hd : 1 ≤ d)
    {ι : Type*} [Fintype ι]
    (ℓ : ι → Fin m → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (hle1 : ∀ i, ∀ x ∈ affineCell (ℓ i), ∀ j, ℓ i j x ≤ 1)
    (hvert : ∀ i j, ∃ v ∈ affineCell (ℓ i), ℓ i j v = 1)
    (hbdd : ∀ i, Bornology.IsBounded (affineCell (ℓ i)))
    (hdisj : Pairwise fun i i' =>
      Disjoint (interior (affineCell (ℓ i))) (interior (affineCell (ℓ i'))))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : ∀ i, affineCell (ℓ i) ⊆ Ω) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀m : Measurable f₀) (hf₀Γ : ∀ x ∈ Ω, |f₀ x| ≤ Γ)
    (hf₀ : ∀ i, ConcaveOn ℝ (affineCell (ℓ i)) f₀) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ N : ℕ, Real.log N ≤ Fintype.card ι *
        (⌈Real.logb 2 (8 * (4 * Γ) ^ p * d * m *
          (∑ i, (volume (affineCell (ℓ i))).toReal) / ε ^ p)⌉₊ + 1 : ℕ) ^ m *
        (Real.log (⌈2 * Γ * (∑ i, (volume (affineCell (ℓ i))).toReal) ^ (1 / p) / t⌉₊ + 1 : ℕ) +
          C * (2 ^ (p + 2) * (2 * 4 ^ p * 64 ^ d) * 4 ^ m * t ^ p / ε ^ p) ^
            ((d : ℝ) / (2 * p))) ∧
      lpBracketingNumber
        (volume.comap (Subtype.val : (⋃ i, affineCell (ℓ i)) → EuclideanSpace ℝ (Fin d)))
        (ENNReal.ofReal p) (ENNReal.ofReal ε)
        ((fun f (y : ⋃ i, affineCell (ℓ i)) => f y) '' localizedConvexBall Ω Γ f₀ p t) ≤ N := by
  have hp0 : 0 < p := by linarith
  set W := ∑ i, (volume (affineCell (ℓ i))).toReal with hWdef
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  set X : ℝ := 8 * (4 * Γ) ^ p * d * m * W / ε ^ p with hXdef
  refine lpBracketingNumber_localizedConvexBall_le hp hC hGW hd ℓ hle1 hvert hbdd hdisj hΩ hΓ hf₀m
    hf₀Γ hf₀ ht hε (by omega) (by omega) ?_ ?_
  · -- `(2Γ)^p W ≤ L^p t^p`
    set L := ⌈2 * Γ * W ^ (1 / p) / t⌉₊ + 1
    have hLt : 2 * Γ * W ^ (1 / p) ≤ (L : ℝ) * t := by
      have h1 : 2 * Γ * W ^ (1 / p) / t ≤ (L : ℝ) := by
        have := Nat.le_ceil (2 * Γ * W ^ (1 / p) / t)
        simp only [L, Nat.cast_add, Nat.cast_one]
        linarith
      rwa [div_le_iff₀ ht] at h1
    have h2 := Real.rpow_le_rpow (by positivity) hLt hp0.le
    rwa [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hW0, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) ht.le] at h2
  · -- `(4Γ)^p 2dm 2^{−K} W < ε^p/2`
    set K := ⌈Real.logb 2 X⌉₊ + 1
    have hX : X < 2 ^ K := by
      rcases le_or_gt X 0 with h0 | h0
      · exact lt_of_le_of_lt h0 (by positivity)
      · have h1 : Real.logb 2 X ≤ (⌈Real.logb 2 X⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : X ≤ (2 : ℝ) ^ (⌈Real.logb 2 X⌉₊ : ℝ) := by
          calc X = (2 : ℝ) ^ Real.logb 2 X := (Real.rpow_logb (by norm_num) (by norm_num) h0).symm
            _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 X⌉₊ : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        rw [Real.rpow_natCast] at h2
        simp only [K, pow_succ]
        linarith
    have hpos : (0 : ℝ) < 2 ^ K := by positivity
    have e : (1 / 2 : ℝ) ^ K = 1 / 2 ^ K := by rw [one_div_pow]
    rw [e]
    have hεp : 0 < ε ^ p := by positivity
    simp only [hXdef] at hX
    rw [div_lt_iff₀ hεp] at hX
    have : (4 * Γ) ^ p * (2 * d * m * (1 / 2 ^ K) * W) =
        (8 * (4 * Γ) ^ p * d * m * W) / (4 * 2 ^ K) := by
      field_simp
      ring
    rw [this, div_lt_iff₀ (by positivity)]
    nlinarith

/-! ### The unit interval, and the failure of (43) for `ε` near `Γ` -/

section Interval

/-- The coordinates `x ↦ x₀` and `x ↦ 1 − x₀` on `ℝ¹`, whose cell is the unit interval. -/
noncomputable def unitIntervalCoord : Fin 2 → EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] ℝ :=
  ![(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap.toAffineMap,
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin 1)) (1 : ℝ) -
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap.toAffineMap]

theorem unitIntervalCoord_zero_apply (x : EuclideanSpace ℝ (Fin 1)) :
    unitIntervalCoord 0 x = x 0 := by
  simp [unitIntervalCoord]

theorem unitIntervalCoord_one_apply (x : EuclideanSpace ℝ (Fin 1)) :
    unitIntervalCoord 1 x = 1 - x 0 := by
  simp [unitIntervalCoord]

theorem mem_affineCell_unitIntervalCoord {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ affineCell unitIntervalCoord ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
  simp only [affineCell, mem_ofPred_eq, Fin.forall_fin_two, unitIntervalCoord_zero_apply,
    unitIntervalCoord_one_apply, sub_nonneg]

/-- **Non-vacuity of the geometric hypotheses.** The unit interval `[0, 1] ⊆ ℝ¹`, as the cell of
`unitIntervalCoord`, satisfies the hypotheses of `lpBracketingNumber_localizedConvexBall_le` on
the cells (`ℓ_j ≤ 1` on the cell, each `ℓ_j` attains `1`, boundedness), and has length `1`. -/
theorem affineCell_unitInterval :
    (∀ x ∈ affineCell unitIntervalCoord, ∀ j, unitIntervalCoord j x ≤ 1) ∧
      (∀ j, ∃ v ∈ affineCell unitIntervalCoord, unitIntervalCoord j v = 1) ∧
      Bornology.IsBounded (affineCell unitIntervalCoord) ∧
      volume (affineCell unitIntervalCoord) = 1 := by
  refine ⟨fun x hx j => ?_, fun j => ?_, ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := mem_affineCell_unitIntervalCoord.1 hx
    fin_cases j
    · simpa [unitIntervalCoord_zero_apply] using h1
    · simp only [Fin.mk_one, unitIntervalCoord_one_apply]; linarith
  · fin_cases j
    · refine ⟨EuclideanSpace.single 0 1, mem_affineCell_unitIntervalCoord.2 (by simp), ?_⟩
      simp [unitIntervalCoord_zero_apply]
    · refine ⟨0, mem_affineCell_unitIntervalCoord.2 (by simp), ?_⟩
      simp [unitIntervalCoord_one_apply]
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset
      fun x hx => ?_
    obtain ⟨h0, h1⟩ := mem_affineCell_unitIntervalCoord.1 hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith
  · have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
      (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
    have hset : affineCell unitIntervalCoord =
        (fun x : EuclideanSpace ℝ (Fin 1) => x 0) ⁻¹' Icc 0 1 := by
      ext x
      rw [mem_affineCell_unitIntervalCoord, mem_preimage, mem_Icc]
    rw [hset, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one]

/-- **(43) fails for `ε` close to `Γ`.** Take `d = 1`, `p = 1`, `k = 1`, `Ω = Δ₁ = [0, 1]`,
`f̃ = 0`, `Γ = 1` and `t = 2`, so that `B_1(0, 2, Ω)` contains the constants `±1`. Any single
bracket containing both has `L_1` size at least `2 > ε`, so `N_[](ε) ≥ 2` for `ε < 1`. The
right-hand side of (43), `C k (log(Γ/ε))^{d+1} (t/ε)^{d/2} = C (log(1/ε))^2 (2/ε)^{1/2}`, tends to
`0` as `ε → 1 = Γ`. Hence for every constant `C` there is `ε ∈ (0, Γ)` at which (43) fails:
no `N` with `log N ≤ C (log(1/ε))^2 (2/ε)^{1/2}` bounds `N_[](ε)`. This is an error in the
statement of Kur, Gao, Guntuboyina and Sen (2024), Theorem 4.5 (p. 2806); it disappears if
`log(Γ/ε)` is replaced by `log(cΓ/ε)` with `c > 1`, or if `ε ≤ Γ/2`. -/
theorem not_bracketing_bound_of_eps_near_Gamma (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ¬ ∃ N : ℕ,
      Real.log N ≤ C * 1 * Real.log (1 / ε) ^ (1 + 1) * (2 / ε) ^ ((1 : ℝ) / 2) ∧
      lpBracketingNumber
        (volume.comap (Subtype.val : affineCell unitIntervalCoord → EuclideanSpace ℝ (Fin 1)))
        (ENNReal.ofReal 1) (ENNReal.ofReal ε)
        ((fun f (y : affineCell unitIntervalCoord) => f y) ''
          localizedConvexBall (affineCell unitIntervalCoord) 1 0 1 2) ≤ N := by
  obtain ⟨-, -, -, hvol⟩ := affineCell_unitInterval
  set I := affineCell unitIntervalCoord
  have hIm : MeasurableSet I := (isClosed_affineCell _).measurableSet
  set θ : ℝ := min (1 / 2) (1 / (10 * (|C| + 1))) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθC : |C| * θ ≤ 1 / 10 := by
    have h := min_le_right (1 / 2 : ℝ) (1 / (10 * (|C| + 1)))
    calc |C| * θ ≤ |C| * (1 / (10 * (|C| + 1))) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ ≤ 1 / 10 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [abs_nonneg C]
  set ε := Real.exp (-θ) with hεdef
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨ε, hε0, hε1, ?_⟩
  rintro ⟨N, hlog, hN⟩
  -- the right-hand side is below `log 2`
  have hlogε : Real.log (1 / ε) = θ := by
    rw [one_div, Real.log_inv, hεdef, Real.log_exp, neg_neg]
  have h2ε : 2 / ε ≤ 6 := by
    rw [hεdef, Real.exp_neg, div_inv_eq_mul]
    have := Real.exp_le_exp.2 (show θ ≤ 1 by linarith)
    have := Real.exp_one_lt_d9
    nlinarith
  have h2ε1 : 1 ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hsq : (2 / ε) ^ ((1 : ℝ) / 2) ≤ 2 / ε := by
    have := Real.rpow_le_rpow_of_exponent_le h2ε1 (show (1 : ℝ) / 2 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hrhs : C * 1 * Real.log (1 / ε) ^ (1 + 1) * (2 / ε) ^ ((1 : ℝ) / 2) < Real.log 2 := by
    rw [hlogε, mul_one]
    calc C * θ ^ (1 + 1) * (2 / ε) ^ ((1 : ℝ) / 2)
        ≤ |C| * θ ^ (1 + 1) * (2 / ε) ^ ((1 : ℝ) / 2) := by
          gcongr; exact le_abs_self C
      _ ≤ |C| * θ ^ (1 + 1) * 6 := by gcongr; exact hsq.trans h2ε
      _ = 6 * (|C| * θ) * θ := by ring
      _ ≤ 6 * (1 / 10) * (1 / 2) := by gcongr
      _ < Real.log 2 := by have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  -- the bracketing number is at least `2`
  set μ : Measure I := volume.comap Subtype.val
  have hμ : μ univ = 1 := by
    rw [(MeasurableEmbedding.subtype_coe hIm).comap_apply, image_univ, Subtype.range_coe, hvol]
  have hmem : ∀ c : ℝ, |c| ≤ 1 → (fun _ : I => c) ∈ (fun f (y : I) => f y) ''
      localizedConvexBall I 1 0 1 2 := by
    intro c hc
    refine ⟨fun _ => c, ⟨⟨convexOn_const c (convex_affineCell _), fun _ _ => hc⟩, ?_⟩, rfl⟩
    calc ∫⁻ x in I, ENNReal.ofReal (|c - (0 : EuclideanSpace ℝ (Fin 1) → ℝ) x| ^ (1 : ℝ))
        ≤ ∫⁻ _ in I, ENNReal.ofReal 1 := by
          refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
          simpa using hc
      _ = 1 := by rw [setLIntegral_const, hvol, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (2 ^ (1 : ℝ)) := by rw [Real.rpow_one]; norm_num
  have hge : (2 : ℕ∞) ≤ lpBracketingNumber μ (ENNReal.ofReal 1) (ENNReal.ofReal ε)
      ((fun f (y : I) => f y) '' localizedConvexBall I 1 0 1 2) := by
    by_contra hlt
    push Not at hlt
    unfold lpBracketingNumber at hlt
    have hne := ne_top_of_lt hlt
    obtain ⟨b, hbc⟩ := exists_cover_of_bracketingNumber_ne_top hne
    rw [← ENat.natCast_toNat hne] at hlt
    have hk : ∀ k : ℕ, (k : ℕ∞) < 2 → k ≤ 1 := fun k hk => by
      have : k < 2 := by exact_mod_cast hk
      omega
    have hn := hk _ hlt
    obtain ⟨i, -, hi1⟩ := hbc.2 _ (hmem 1 (by norm_num))
    obtain ⟨i', hi'2, -⟩ := hbc.2 _ (hmem (-1) (by norm_num))
    have hii : i' = i := Fin.ext (by have := i.2; have := i'.2; omega)
    rw [hii] at hi'2
    obtain ⟨hadm, -, hsize⟩ := hbc.1 i
    have hgap : ∀ y, 2 ≤ (b i).2 y - (b i).1 y := fun y => by
      have h1 := hi1 y
      have h2 := hi'2 y
      simp only at h1 h2
      linarith
    have hbig : (2 : ℝ≥0∞) ≤ lpBracketSize μ (ENNReal.ofReal 1) (b i).1 (b i).2 := by
      unfold lpBracketSize
      rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm
        (hadm.2.1.sub hadm.1).aestronglyMeasurable]
      calc (2 : ℝ≥0∞) = ∫⁻ _, 2 ∂μ := by rw [lintegral_const, hμ, mul_one]
        _ ≤ ∫⁻ y, ‖((b i).2 - (b i).1) y‖ₑ ∂μ := lintegral_mono fun y => by
            rw [Pi.sub_apply, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by linarith [hgap y])]
            calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
              _ ≤ ENNReal.ofReal ((b i).2 y - (b i).1 y) := ENNReal.ofReal_le_ofReal (hgap y)
    have hsmall : ENNReal.ofReal ε < 2 :=
      (ENNReal.ofReal_le_one.2 hε1.le).trans_lt (by norm_num)
    exact absurd (hsize.trans hsmall) (not_lt.2 hbig)
  have hN2 : (2 : ℝ) ≤ N := by
    have := hge.trans hN
    exact_mod_cast this
  have := Real.log_le_log (by norm_num) hN2
  linarith

end Interval

/-! ### Non-vacuity of the allocation lemma -/

section Examples

/-- **Non-vacuity of `lpBracketingNumber_lpBall_le_of_localBound`.** On a one-point space with
the Dirac measure, one piece, `F = {f : f(·) ∈ {0, 1}}`, `g₀ = 0`, `p = 1`, `κ = 1`, `C = 1`,
`q = 0`, `t = ε = L = 1`, all hypotheses hold (the two brackets `[0, 0]`, `[1, 1]` give the piece
bound, and `log 2 ≤ 1`), and the lemma yields `log N ≤ 1` with `N_[](1, F, L_1) ≤ N`; here
`N_[](1, F, L_1) = 2`, as no single bracket of size `< 1` contains both functions. -/
example : ∃ N : ℕ, Real.log N ≤ 1 ∧
    lpBracketingNumber (Measure.dirac ()) (ENNReal.ofReal 1) (ENNReal.ofReal 1)
      {f : Unit → ℝ | f ∈ {f : Unit → ℝ | f () = 0 ∨ f () = 1} ∧
        ∫⁻ x, ENNReal.ofReal (|f x - (fun _ => (0 : ℝ)) x| ^ (1 : ℝ)) ∂Measure.dirac () ≤
          ENNReal.ofReal ((1 : ℝ) ^ (1 : ℝ))} ≤ N := by
  have hbr := lpBracketingNumber_lpBall_le_of_localBound (μ := Measure.dirac ()) (p := 1)
    le_rfl (ι := Unit) (fun _ => univ) (fun _ => univ) (fun _ => univ)
    (fun _ => MeasurableSet.univ) (fun _ => MeasurableSet.univ)
    (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ => le_rfl) (fun _ => le_rfl)
    (M := 1) one_pos
    (fun _ s _ => by simpa using Finset.card_le_univ s)
    (F := {f : Unit → ℝ | f () = 0 ∨ f () = 1}) (g₀ := fun _ => 0) measurable_const
    (memLp_const 0) (G := 1) zero_le_one
    (fun f hf x => by
      rcases hf with h | h <;> simp [show x = () from rfl, h])
    (κ := 1) one_pos
    (fun f _ i x _ => by
      simp only [Measure.restrict_univ, lintegral_dirac, Measure.dirac_apply_of_mem (mem_univ _),
        mul_one, ENNReal.ofReal_one, one_mul, show x = () from rfl, le_refl])
    (C := 1) (q := 0) zero_le_one le_rfl
    (fun i β e _ he => by
      refine ⟨{((fun _ => 0), (fun _ => 0)), ((fun _ => 1), (fun _ => 1))}, ?_, ?_, ?_⟩
      · rw [Real.rpow_zero, mul_one]
        set T : Finset ((Unit → ℝ) × (Unit → ℝ)) :=
          {((fun _ => 0), (fun _ => 0)), ((fun _ => 1), (fun _ => 1))}
        have hc : (T.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
        have hc0 : (0 : ℝ) < T.card := by
          exact_mod_cast Finset.card_pos.2 ⟨_, Finset.mem_insert_self _ _⟩
        refine (Real.log_le_log hc0 hc).trans ?_
        have := Real.log_two_lt_d9
        norm_num at this ⊢
        linarith
      · intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact ⟨measurable_const, measurable_const, memLp_const _, memLp_const _,
            fun _ _ => le_rfl, by simp⟩
        · rw [Finset.mem_singleton] at hb
          subst hb
          exact ⟨measurable_const, measurable_const, memLp_const _, memLp_const _,
            fun _ _ => le_rfl, by simp⟩
      · intro f hf _
        rcases hf with h | h
        · exact ⟨_, Finset.mem_insert_self _ _, fun x _ => by
            simp [show x = () from rfl, h]⟩
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun x _ => by
            simp [show x = () from rfl, h]⟩)
    (t := 1) (ε := 1) one_pos one_pos (L := 1) le_rfl (by simp)
    (by simp)
  obtain ⟨N, hN, hle⟩ := hbr
  refine ⟨N, ?_, hle⟩
  simpa using hN

end Examples

end EmpiricalProcess.ConvexRegression
