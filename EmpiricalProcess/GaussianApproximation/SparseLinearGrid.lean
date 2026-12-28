/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.SparseGrid

/-!
# Lemma D.1 of [CCK17] in linear-invariant form without Barvinok's approximation

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.
* [Bar] A. Barvinok (2014), Thrifty approximations of convex bodies by polytopes, *Int. Math.
  Res. Not. IMRN* 2014(16), 4341–4356 ([CCK17]'s reference [4]).

Locators checked in [CCK17]: statement of Lemma D.1 in the proof of Proposition 3.2, p. 2336;
its application to the components `B_q` in Step 1 (`μ = 2p^{1/2}R/ε`), p. 2336; proof of
Lemma D.1 with (36), the application of [Bar], Corollary 1.5, and the facet count (37),
pp. 2338–2339.

The existence part of Lemma D.1 of [CCK17] approximates a convex component `A_q`, depending on
the coordinates in `J` (`card J = s`) and with `−A_q ⊆ μA_q`, by a polytope `P` with
`P ⊆ A_q ⊆ (1 + ε)P` whose facet number is bounded in terms of `s`, `μ` and `ε` only. [CCK17]
take the vertices from [Bar], Corollary 1.5(2), the hypothesis
`HighDimSparseThin.BarvinokApprox` of `HighDimSparseThin.exists_component_approx` and
`HighDimSparseFacets.exists_component_approx`. This file proves an approximation of the same
linear-invariant kind with an elementary vertex bound, and with it Lemma D.1's existence part
with no literature hypothesis.

## Main results

1. **Linear-invariant vertex approximation** (`exists_finset_subset_smul_convexHull_of_neg_subset`):
   if `C ⊆ ℝ^d` is compact and convex, contains the origin in its interior and `−C ⊆ μC`,
   `μ ≥ 1`, then for every `t > 0` there is a finite `V ⊆ C` with
   `card V ≤ (2(1 + t)(d + 1)²μ/t + 3)^d` and `conv V ⊆ C ⊆ (1 + t) conv V`.
2. **[CCK17], Lemma D.1, existence of the component approximations** (`exists_component_approx`):
   for every `ε > 0` (no threshold), a convex `A_q` depending only on the coordinates in `J`
   whose base `C ⊆ ℝ^J` is compact, contains the origin in its interior and satisfies
   `−C ⊆ μC` is sandwiched as `{v w ≤ c} ⊆ A_q ⊆ (1 + ε){v w ≤ c}` with
   `m ≤ (2(1 + ε)(s + 1)²μ/ε + 3)^{s²}` unit normals supported in `J`; for `ε ≤ 1`,
   `m ≤ (7(s + 1)²μ/ε)^{s²}` (`exists_component_approx_of_le_one`). This is the conclusion of
   `HighDimSparseFacets.exists_component_approx` without the hypothesis `BarvinokApprox`, but
   with a weaker facet bound: of order `ε^{−s²}` and linear in `μ`, against Barvinok's order
   `ε^{−s²/2}` (times `log^{s²}(1/ε)`) and `√μ`. `BarvinokApprox` itself remains unproved.
3. **Non-vacuity** (`cubeCylinder_exists_component_approx`): the cube cylinder of
   `HighDimSparseThin.cubeCylinder_component_facts`, `J` a two-point set in `ℝ³`, `ε = 1/2`.

## Method

Choose `x₁, …, x_d ∈ C` maximizing `|det(x₁, …, x_d)|` (compactness); the maximum is positive
since `C` contains a ball about the origin. Let `N` be the matrix with columns `xᵢ`. By Cramer's
rule, every `y = Na ∈ C` has `|aᵢ| |det N| = |det(N with column i replaced by y)| ≤ |det N|`, so
`N⁻¹C` lies in the cube `{|aᵢ| ≤ 1}`. Since `−xᵢ/μ ∈ C`, `N⁻¹C` contains the cross-polytope
`{∑ᵢ |aᵢ| ≤ 1/μ}` and hence the Euclidean ball of radius `1/(μ(d + 1))`. The grid
approximation `HighDimSparseGrid.exists_finset_subset_smul_convexHull` applied to `N⁻¹C` and
mapped back by `N` gives item 1. Item 2 follows as in `HighDimSparseThin.exists_component_approx`,
with the facet count `HighDimSparseFacets.polytopeFacetCount`.

## Comparison with [CCK17] and [Bar]

* **Vertex bound.** [Bar], Corollary 1.5, as applied in [CCK17], p. 2338, gives at most
  `(γ √((μ + 1)/ε) log(1/ε))^d` vertices for `0 < ε < ε₀(γ)`, `γ > e/8` (the statement of [Bar]
  itself was not checked against a copy for this file); here the bound is of order `(d²μ/ε)^d`,
  for every `ε > 0`. This is weaker than Barvinok's: of order `ε^{−d}` against `ε^{−d/2}` up to
  a logarithmic factor, and linear in `μ` against `√μ`. Both bounds depend on `C` only through
  `d` and `μ` (they are invariant under invertible linear maps). [CCK17] use the facet number
  only through condition (C) (p. 2336): if `R ≤ (pn)^{d₀}` and `μ ≤ (pn)^{d₀}` for a constant
  `d₀ ≥ 1`, the set admits an approximation with precision `εR` by an `m`-generated convex set
  with `m` at most a power of `pn` whose exponent depends only on `s` and `d₀`. The bound here
  has the same property (not formalized in this file); Propositions 3.2 and 4.2 in the library
  use the inradius-based grid of `GaussianApproximation.SparseGrid`, not this result. The constants
  differ.
* **Compactness of the base** is assumed, as in `HighDimSparseThin.exists_component_approx`
  (see its docstring for why [CCK17]'s components need the truncation to have it).

## Not formalized

* [Bar], Corollary 1.5(2) itself (`HighDimSparseThin.BarvinokApprox`): its `√(1/ε)` order and
  its constant `γ > e/8` are not obtained by the argument here, so that Prop is not proved.
-/

namespace EmpiricalProcess
namespace HighDimSparseLinearGrid

open Set Finset HighDimSparseThin
open scoped Pointwise Matrix

section Approx

variable {ι : Type*} [Fintype ι]

/-- A nonnegative combination with total weight at most one of points of a convex set containing
the origin lies in the set. -/
private lemma sum_smul_mem_of_sum_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) (h0 : (0 : E) ∈ C) (c : ι → ℝ) (w : ι → E)
    (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i ≤ 1) (hw : ∀ i, w i ∈ C) :
    ∑ i, c i • w i ∈ C := by
  set S := ∑ i, c i with hS
  rcases (Finset.sum_nonneg fun i _ => hc i : 0 ≤ S).eq_or_lt with h | h
  · have hc0 : ∀ i, c i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hc i).1 h.symm i (Finset.mem_univ _)
    simp [hc0, h0]
  · have hin : ∑ i, (c i / S) • w i ∈ C :=
      hC.sum_mem (fun i _ => div_nonneg (hc i) h.le)
        (by rw [← Finset.sum_div, div_self h.ne']) fun i _ => hw i
    have := hC.smul_mem_of_zero_mem h0 hin ⟨h.le, hs⟩
    convert this using 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_div_cancel₀ _ h.ne']

/-- The matrix whose columns are the `x i`, applied to `a`, is `∑ᵢ aᵢ xᵢ`. -/
private lemma transpose_of_mulVec (x : ι → ι → ℝ) (a : ι → ℝ) :
    (Matrix.of x)ᵀ *ᵥ a = ∑ i, a i • x i := by
  funext j
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

omit [Fintype ι] in
/-- Replacing the `i`-th column of `(of x)ᵀ` by `y` replaces `x i` by `y`. -/
private lemma updateCol_transpose_of [DecidableEq ι] (x : ι → ι → ℝ) (i : ι) (y : ι → ℝ) :
    ((Matrix.of x)ᵀ).updateCol i y = (Matrix.of (Function.update x i y))ᵀ := by
  rw [Matrix.updateCol_transpose]
  congr 1

/-- Cramer's rule for `N *ᵥ a`: `cramer N (N a) = det N • a`. -/
private lemma cramer_mulVec_self [DecidableEq ι] (N : Matrix ι ι ℝ) (a : ι → ℝ) :
    N.cramer (N *ᵥ a) = N.det • a := by
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **Maximal-determinant frame.** A compact `C ∋ 0` contains `x₁, …, x_d` maximizing
`|det(x₁, …, x_d)|` over `C^d`. -/
private lemma exists_isMax_abs_det [DecidableEq ι] {C : Set (ι → ℝ)} (hC : IsCompact C)
    (h0 : (0 : ι → ℝ) ∈ C) :
    ∃ x : ι → ι → ℝ, (∀ i, x i ∈ C) ∧ ∀ y : ι → ι → ℝ, (∀ i, y i ∈ C) →
      |(Matrix.of y).det| ≤ |(Matrix.of x).det| := by
  have hK : IsCompact (Set.pi univ fun _ : ι => C) := isCompact_univ_pi fun _ => hC
  have hne : (Set.pi univ fun _ : ι => C).Nonempty := ⟨fun _ => 0, fun _ _ => h0⟩
  have hcont : Continuous fun x : ι → ι → ℝ => |(Matrix.of x).det| :=
    (Continuous.matrix_det (continuous_id (X := Matrix ι ι ℝ))).abs
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  exact ⟨x, fun i => hx i (mem_univ _), fun y hy => hmax (fun i _ => hy i)⟩

/-- **Linear-invariant vertex approximation.** Let `C ⊆ ℝ^ι` (`card ι = d`) be compact and
convex, contain the origin in its interior and satisfy `−C ⊆ μC` with `μ ≥ 1`. For every `t > 0`
there is a finite `V ⊆ C` with `card V ≤ (2(1 + t)(d + 1)²μ/t + 3)^d` and
`conv V ⊆ C ⊆ (1 + t) conv V`. The bound depends on `C` only through `d` and `μ`. -/
theorem exists_finset_subset_smul_convexHull_of_neg_subset {C : Set (ι → ℝ)}
    (hC : IsCompact C) (hconv : Convex ℝ C) (h0 : (0 : ι → ℝ) ∈ interior C) {μ : ℝ}
    (hμ : 1 ≤ μ) (hsym : -C ⊆ μ • C) {t : ℝ} (ht : 0 < t) :
    ∃ V : Finset (ι → ℝ),
      (V.card : ℝ) ≤ (2 * (1 + t) * (Fintype.card ι + 1) ^ 2 * μ / t + 3) ^ Fintype.card ι ∧
      (V : Set (ι → ℝ)) ⊆ C ∧ convexHull ℝ (V : Set (ι → ℝ)) ⊆ C ∧
      C ⊆ (1 + t) • convexHull ℝ (V : Set (ι → ℝ)) := by
  classical
  have h0C : (0 : ι → ℝ) ∈ C := interior_subset h0
  have hμ0 : 0 < μ := lt_of_lt_of_le one_pos hμ
  obtain ⟨x, hxC, hmax⟩ := exists_isMax_abs_det hC h0C
  set N : Matrix ι ι ℝ := (Matrix.of x)ᵀ with hN
  -- the determinant is nonzero: `C` contains a ball about the origin
  have hdet : N.det ≠ 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
    set x₀ : ι → ι → ℝ := fun i => Pi.single i (r / 2) with hx₀
    have hx₀C : ∀ i, x₀ i ∈ C := fun i => hball <| by
      rw [Metric.mem_ball, dist_zero_right]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_)
        (half_lt_self hr)
      by_cases h : j = i
      · subst h; simp [hx₀, abs_of_pos hr]
      · simp [hx₀, h]; positivity
    have hdiag : Matrix.of x₀ = Matrix.diagonal fun _ => r / 2 := by
      ext i j
      by_cases h : i = j
      · subst h; simp [hx₀]
      · simp [hx₀, h, Ne.symm h]
    have h1 : |(Matrix.of x₀).det| ≤ |(Matrix.of x).det| := hmax x₀ hx₀C
    rw [hdiag, Matrix.det_diagonal, Finset.prod_const, abs_pow,
      abs_of_pos (half_pos hr)] at h1
    rw [hN, Matrix.det_transpose]
    intro h
    rw [h, abs_zero] at h1
    exact absurd h1 (not_le.2 (pow_pos (half_pos hr) _))
  have hunit : IsUnit N.det := isUnit_iff_ne_zero.2 hdet
  -- Cramer: coefficients of points of `C` are at most one in absolute value
  have hcoef : ∀ a : ι → ℝ, N *ᵥ a ∈ C → ∀ i, |a i| ≤ 1 := by
    intro a ha i
    have hc := congrFun (cramer_mulVec_self N a) i
    rw [Matrix.cramer_apply, updateCol_transpose_of, Matrix.det_transpose, Pi.smul_apply,
      smul_eq_mul] at hc
    have h1 := hmax (Function.update x i (N *ᵥ a)) fun k => by
      by_cases h : k = i
      · subst h; simpa using ha
      · simpa [h] using hxC k
    rw [hc, abs_mul, hN, Matrix.det_transpose] at h1
    have hpos : 0 < |(Matrix.of x).det| := by
      rw [abs_pos]; rwa [hN, Matrix.det_transpose] at hdet
    nlinarith [abs_nonneg (a i)]
  -- the preimage contains the Euclidean ball of radius `1/(μ(d + 1))`
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  set r : ℝ := 1 / (μ * (d + 1)) with hr
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hr0 : 0 < r := by positivity
  set D : Set (ι → ℝ) := (Matrix.mulVecLin N) ⁻¹' C with hD
  have hDconv : Convex ℝ D := hconv.linear_preimage _
  have hDball : ∀ z : ι → ℝ, ∑ j, z j ^ 2 ≤ r ^ 2 → z ∈ D := by
    intro z hz
    have hzi : ∀ i, |z i| ≤ r := fun i => by
      have : z i ^ 2 ≤ r ^ 2 :=
        (Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)).trans hz
      have := sq_le_sq.1 this
      rwa [abs_of_pos hr0] at this
    show N *ᵥ z ∈ C
    rw [hN, transpose_of_mulVec]
    set c : ι → ℝ := fun i => if 0 ≤ z i then z i else μ * -z i with hc
    set w : ι → ι → ℝ := fun i => if 0 ≤ z i then x i else -(μ⁻¹ • x i) with hw
    have hcw : ∀ i, z i • x i = c i • w i := fun i => by
      by_cases h : 0 ≤ z i
      · simp [hc, hw, h]
      · simp only [hc, hw, h, ↓reduceIte, smul_neg, smul_smul]
        rw [show μ * -z i * μ⁻¹ = -z i by field_simp, neg_smul, neg_neg]
    have hc0 : ∀ i, 0 ≤ c i := fun i => by
      by_cases h : 0 ≤ z i
      · simp [hc, h]
      · simp only [hc, h, ↓reduceIte]; nlinarith
    have hcle : ∀ i, c i ≤ μ * r := fun i => by
      have h1 := hzi i
      by_cases h : 0 ≤ z i
      · simp only [hc, h, ↓reduceIte]
        rw [abs_of_nonneg h] at h1
        nlinarith
      · simp only [hc, h, ↓reduceIte]
        rw [abs_of_neg (not_le.1 h)] at h1
        nlinarith
    have hsum : ∑ i, c i ≤ 1 := by
      calc ∑ i, c i ≤ ∑ _i : ι, μ * r := Finset.sum_le_sum fun i _ => hcle i
        _ = d * (μ * r) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = d / (d + 1) := by rw [hr]; field_simp
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hwC : ∀ i, w i ∈ C := fun i => by
      by_cases h : 0 ≤ z i
      · simpa [hw, h] using hxC i
      · simp only [hw, h, ↓reduceIte]
        obtain ⟨y, hy, hxy⟩ := hsym (show -x i ∈ -C by simpa using hxC i)
        have : -(μ⁻¹ • x i) = y := by
          rw [← smul_neg, ← hxy, smul_smul, inv_mul_cancel₀ hμ0.ne', one_smul]
        rw [this]; exact hy
    rw [Finset.sum_congr rfl fun i _ => hcw i]
    exact sum_smul_mem_of_sum_le_one hconv h0C c w hc0 hsum hwC
  have hDbound : ∀ z ∈ D, ∀ j, |z j| ≤ 1 := fun z hz j => hcoef z hz j
  obtain ⟨W, hWcard, hWD, hDW⟩ := HighDimSparseGrid.exists_finset_subset_smul_convexHull hDconv
    hr0 zero_le_one ht hDball hDbound
  refine ⟨W.image (N *ᵥ ·), ?_, ?_, ?_, ?_⟩
  · calc ((W.image (N *ᵥ ·)).card : ℝ) ≤ W.card := by exact_mod_cast Finset.card_image_le
      _ ≤ _ := hWcard
      _ = _ := by
        congr 1
        rw [hr]
        field_simp
        rw [hd]
        ring
  · intro y hy
    rw [Finset.coe_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hWD hz
  · refine convexHull_min ?_ hconv
    intro y hy
    rw [Finset.coe_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hWD hz
  · intro y hy
    have hyN : N *ᵥ (N⁻¹ *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have ha : N⁻¹ *ᵥ y ∈ D := by
      show N *ᵥ (N⁻¹ *ᵥ y) ∈ C
      rw [hyN]; exact hy
    obtain ⟨b, hb, hba⟩ := hDW ha
    refine ⟨N *ᵥ b, ?_, ?_⟩
    · rw [Finset.coe_image]
      have := LinearMap.image_convexHull (Matrix.mulVecLin N) (W : Set (ι → ℝ))
      rw [Matrix.coe_mulVecLin] at this
      rw [← this]
      exact ⟨b, hb, rfl⟩
    · have hba' : (1 + t) • b = N⁻¹ *ᵥ y := hba
      show (1 + t) • (N *ᵥ b) = y
      rw [← Matrix.mulVec_smul, hba', hyN]

end Approx

/-! ### Lemma D.1 of [CCK17] without a literature hypothesis -/

section LemmaD1

variable {p : ℕ}

/-- **[CCK17], Lemma D.1, existence of the component approximations, with no literature
hypothesis.** Let `ε > 0` and let `A_q ⊆ ℝᵖ` be convex and depend only on the coordinates in `J`
(`IsCylinder J A_q`), with base `C = {(zⱼ)_{j ∈ J} : z ∈ A_q} ⊆ ℝ^J` compact, containing the
origin in its interior and satisfying `−C ⊆ μC`, `μ ≥ 1`. Then there is a polytope `{v w ≤ c}`
with `m ≤ (2(1 + ε)(s + 1)²μ/ε + 3)^{s²}` facets, `s = card J`, whose normals are unit vectors
supported in `J`, such that `{v w ≤ c} ⊆ A_q ⊆ (1 + ε){v w ≤ c}`. This is
`HighDimSparseFacets.exists_component_approx` without the hypothesis `BarvinokApprox`, for every
`ε > 0`, with this facet bound in place of `(γ √((μ + 1)/ε) log(1/ε))^{s²}`. The bound is weaker
than Barvinok's: of order `ε^{−s²}` against `ε^{−s²/2}` times a logarithmic factor, and linear in
`μ` against `√μ`. `HighDimSparseThin.BarvinokApprox` itself is not proved here. -/
theorem exists_component_approx {ε : ℝ} (hε : 0 < ε) (J : Finset (Fin p))
    (Aq : Set (Fin p → ℝ)) {μ : ℝ} (hμ : 1 ≤ μ) (hconv : Convex ℝ Aq) (hcyl : IsCylinder J Aq)
    (hcpt : IsCompact ((fun z (j : J) => z j) '' Aq))
    (h0 : (0 : J → ℝ) ∈ interior ((fun z (j : J) => z j) '' Aq))
    (hsym : -((fun z (j : J) => z j) '' Aq) ⊆ μ • ((fun z (j : J) => z j) '' Aq)) :
    ∃ (m : ℕ) (v : Matrix (Fin m) (Fin p) ℝ) (c : Fin m → ℝ),
      (m : ℝ) ≤ (2 * (1 + ε) * (J.card + 1) ^ 2 * μ / ε + 3) ^ (J.card * J.card) ∧
      (∀ k, ∑ j, v k j ^ 2 = 1) ∧ (∀ k j, j ∉ J → v k j = 0) ∧
      HighDimCLTConvex.polySet v c ⊆ Aq ∧ Aq ⊆ (1 + ε) • HighDimCLTConvex.polySet v c := by
  classical
  let res : (Fin p → ℝ) →ₗ[ℝ] (J → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  have hres : ∀ z j, res z j = z j := fun _ _ => rfl
  set C := (fun z (j : J) => z j) '' Aq with hC
  have hCres : C = res '' Aq := rfl
  have hCconv : Convex ℝ C := by rw [hCres]; exact hconv.linear_image res
  obtain ⟨V, hVcard, -, hVsub, hVsup⟩ :=
    exists_finset_subset_smul_convexHull_of_neg_subset hcpt hCconv h0 hμ hsym hε
  have hε1' : (1 + ε) ≠ 0 := by positivity
  have hint : (interior (convexHull ℝ (V : Set (J → ℝ)))).Nonempty := by
    have h1 : interior C ⊆ (1 + ε) • interior (convexHull ℝ (V : Set (J → ℝ))) := by
      rw [← interior_smul₀ hε1']; exact interior_mono hVsup
    obtain ⟨y, hy, -⟩ := h1 h0
    exact ⟨y, hy⟩
  obtain ⟨m, v', c, hm, hv'1, hhull⟩ := HighDimSparseFacets.polytopeFacetCount J V hint
  let v : Matrix (Fin m) (Fin p) ℝ := fun k j => if h : j ∈ J then v' k ⟨j, h⟩ else 0
  have hv : ∀ z k, (v *ᵥ z) k = (v' *ᵥ res z) k := fun z k => by
    simp only [Matrix.mulVec, dotProduct, hres]
    rw [← sum_dite_mem_eq J (fun j => v' k j * z j)]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : j ∈ J <;> simp [v, h]
  have hpoly : ∀ z, z ∈ HighDimCLTConvex.polySet v c ↔ res z ∈ convexHull ℝ (V : Set (J → ℝ)) :=
    fun z => by
      rw [hhull]
      simp only [HighDimCLTConvex.polySet, mem_ofPred_eq, hv]
  have hX0 : 0 ≤ 2 * (1 + ε) * ((Fintype.card J : ℝ) + 1) ^ 2 * μ / ε + 3 := by
    have : 0 < μ := lt_of_lt_of_le one_pos hμ
    positivity
  refine ⟨m, v, c, ?_, fun k => ?_, fun k j hj => by simp [v, hj], fun z hz => ?_,
    fun z hz => ?_⟩
  · have hcardJ : Fintype.card J = J.card := Fintype.card_coe J
    rw [hcardJ] at hm hVcard hX0
    calc (m : ℝ) ≤ (V.card : ℝ) ^ J.card := by exact_mod_cast hm
      _ ≤ ((2 * (1 + ε) * (J.card + 1) ^ 2 * μ / ε + 3) ^ J.card) ^ J.card :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hVcard _
      _ = _ := (pow_mul _ _ _).symm
  · rw [← hv'1 k, ← sum_dite_mem_eq J (fun j => v' k j ^ 2)]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : j ∈ J <;> simp [v, h]
  · obtain ⟨x, hx, hxz⟩ := hVsub ((hpoly z).1 hz)
    exact hcyl x hx z fun j hj => (congrFun hxz ⟨j, hj⟩).symm
  · obtain ⟨h, hh, hhz⟩ := hVsup (show res z ∈ C from ⟨z, hz, rfl⟩)
    refine ⟨(1 + ε)⁻¹ • z, (hpoly _).2 ?_, smul_inv_smul₀ hε1' z⟩
    have : res ((1 + ε)⁻¹ • z) = h := by
      rw [map_smul, ← hhz]; exact inv_smul_smul₀ hε1' h
    rw [this]; exact hh

/-- **[CCK17], Lemma D.1, existence part, for `ε ≤ 1`**: `exists_component_approx` with the
facet bound `m ≤ (7(s + 1)²μ/ε)^{s²}`, `s = card J`. This is weaker than [CCK17]'s
`(γ √((μ + 1)/ε) log(1/ε))^{s²}` from [Bar]: of order `ε^{−s²}` against `ε^{−s²/2}` times a
logarithmic factor, and linear in `μ` against `√μ`. -/
theorem exists_component_approx_of_le_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (J : Finset (Fin p)) (Aq : Set (Fin p → ℝ)) {μ : ℝ} (hμ : 1 ≤ μ) (hconv : Convex ℝ Aq)
    (hcyl : IsCylinder J Aq) (hcpt : IsCompact ((fun z (j : J) => z j) '' Aq))
    (h0 : (0 : J → ℝ) ∈ interior ((fun z (j : J) => z j) '' Aq))
    (hsym : -((fun z (j : J) => z j) '' Aq) ⊆ μ • ((fun z (j : J) => z j) '' Aq)) :
    ∃ (m : ℕ) (v : Matrix (Fin m) (Fin p) ℝ) (c : Fin m → ℝ),
      (m : ℝ) ≤ (7 * (J.card + 1) ^ 2 * μ / ε) ^ (J.card * J.card) ∧
      (∀ k, ∑ j, v k j ^ 2 = 1) ∧ (∀ k j, j ∉ J → v k j = 0) ∧
      HighDimCLTConvex.polySet v c ⊆ Aq ∧ Aq ⊆ (1 + ε) • HighDimCLTConvex.polySet v c := by
  obtain ⟨m, v, c, hm, h1, h2, h3, h4⟩ :=
    exists_component_approx hε J Aq hμ hconv hcyl hcpt h0 hsym
  refine ⟨m, v, c, hm.trans (pow_le_pow_left₀ (by positivity) ?_ _), h1, h2, h3, h4⟩
  set s : ℝ := (J.card : ℝ) + 1
  have hs : 1 ≤ s := by simp [s]
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
  have hμ0 : 0 < μ := lt_of_lt_of_le one_pos hμ
  rw [div_add' _ _ _ hε.ne', div_le_div_iff_of_pos_right hε]
  nlinarith [mul_le_mul_of_nonneg_left hε1 (by positivity : 0 ≤ 2 * s ^ 2 * μ),
    mul_le_mul_of_nonneg_left hε1 (by norm_num : (0 : ℝ) ≤ 3),
    one_le_mul_of_one_le_of_one_le hs2 hμ]

/-- **Non-vacuity of `exists_component_approx`.** For the cube cylinder
`A_q = {z ∈ ℝ³ : |zⱼ| ≤ 1 for j ∈ J}` with `J = {0, 1}` (a component depending on two of the
three coordinates; `HighDimSparseThin.cubeCylinder_component_facts`), `μ = 1` and `ε = 1/2`, every
hypothesis is discharged: there is a polytope `{v w ≤ c}` with `m ≤ (7 · 9 · 2)^4` unit normals
supported in `J` and `{v w ≤ c} ⊆ A_q ⊆ (3/2){v w ≤ c}`. The same cube discharges the
hypotheses for every `μ ≥ 1`: its base is symmetric (`−C = C ⊆ μC`, since `C` is convex and
contains the origin), and the hypotheses are monotone in `μ`. -/
theorem cubeCylinder_exists_component_approx :
    ∃ (m : ℕ) (v : Matrix (Fin m) (Fin 3) ℝ) (c : Fin m → ℝ),
      (m : ℝ) ≤ (7 * 9 * 2 : ℝ) ^ 4 ∧
      (∀ k, ∑ j, v k j ^ 2 = 1) ∧ (∀ k j, j ∉ ({0, 1} : Finset (Fin 3)) → v k j = 0) ∧
      HighDimCLTConvex.polySet v c ⊆ {z : Fin 3 → ℝ | ∀ j ∈ ({0, 1} : Finset (Fin 3)), |z j| ≤ 1} ∧
      {z : Fin 3 → ℝ | ∀ j ∈ ({0, 1} : Finset (Fin 3)), |z j| ≤ 1}
        ⊆ (1 + 1 / 2 : ℝ) • HighDimCLTConvex.polySet v c := by
  obtain ⟨hconv, hcyl, hcpt, h0, hsym⟩ := cubeCylinder_component_facts (p := 3) {0, 1}
  obtain ⟨m, v, c, hm, h1, h2, h3, h4⟩ := exists_component_approx_of_le_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) {0, 1} _ le_rfl hconv hcyl hcpt h0 hsym
  refine ⟨m, v, c, ?_, h1, h2, h3, h4⟩
  have hJ : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  rw [hJ] at hm
  convert hm using 1
  norm_num
end LemmaD1

end HighDimSparseLinearGrid
end EmpiricalProcess
