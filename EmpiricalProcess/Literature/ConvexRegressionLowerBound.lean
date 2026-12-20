/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ConvexRegressionRates
import Mathlib.InformationTheory.Hamming

/-!
# Kur, Gao, Guntuboyina and Sen (2024): the lower bound (50), Lemmas 3.2, 4.9 and 4.10

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815, and its Supplementary Material.
In the fixed-design model `Yᵢ = f(xᵢ) + ξᵢ`, `ξ ~ N(0, σ² I)`, the lower bound of Theorem 3.6
(p. 2802, display (25)) for the convex least squares estimator at a piecewise affine `f̃ₖ`
combines an entropy upper bound (48) with the linear lower bound (50) of Lemma 4.9 (p. 2808),
`G_{f̃ₖ}(t, C(Ω)) ≥ b t` for small `t`, where
`G_f(t, F) = E sup {⟨ξ, g − f⟩ₙ : g ∈ F, ℓ_{Pₙ}(g, f) ≤ t}`. This file proves (50), Lemma 4.10
and a form of Lemma 3.2, and derives Theorems 3.6 and 3.4 with (48) as the only remaining
hypothesis.

## Main results

* `tangentMax p c`: the maximum `y ↦ maxᵢ (‖pᵢ‖² − cᵢ + 2⟨pᵢ, y − pᵢ⟩)` of lowered tangent
  planes of `‖·‖²`; convex (`convexOn_tangentMax`), with explicit values at the nodes
  (`tangentMax_apply_self`) and Lipschitz constant (`abs_tangentMax_sub_le`).
* `mul_le_expectedLocalSup_of_signFlips`: if for every sign pattern `θ ∈ {0, 1}ⁿ` the class
  contains `g` with `g(xᵢ) = q(xᵢ) − a θᵢ` within `ℓ_{Pₙ}`-distance `T` of `f`, then
  `G_f(T, F) ≥ a σ/√(2π)`.
* **Lemma 4.9** (`mul_le_expectedLocalSup_convexClass`): for convex `Ω`, a design with
  `‖xᵢ − x_j‖² ≥ a > 0` (`i ≠ j`) in any real inner product space, and `f ∈ C(Ω)` with
  `ℓ_{Pₙ}(f, ‖·‖²) ≤ ρ`: `G_f(t, C(Ω)) ≥ b t` for `0 ≤ t ≤ ρ + a`,
  `b = a σ √(2/π)/(2(ρ + a))` (`lowerSlope`). A grid design of spacing `δ` has `a = δ²`
  (`sq_le_norm_sub_of_isGridDesign`).
* **Lemma 4.10** (`le_log_card_of_net_convexClass`): every `ε`-net, `ε < a/4`, of the
  `ℓ_{Pₙ}`-ball of radius `t ≥ a` about `‖·‖²` in `C(Ω)` has log-cardinality at least `n/8`;
  from the packing `exists_separated_convexClass` and the Varshamov–Gilbert bound
  `exists_varshamovGilbert` (proved here).
* **Theorem 3.6 given (48)** (`ofReal_le_fixedDesignRisk_convexClass_of_sep`, any separated
  design and any entropy exponent `α > 2`; `ofReal_le_fixedDesignRisk_gridDesign`, grid design,
  `d ≥ 5`, `α = d/2`): `E ℓ²_{Pₙ}(f̂, f) ≥ (B²/(8M))² (1 − 4 exp(−n B²/(32π²σ²)))`,
  `B = min(ρ + a, b)`, `M = 2 c_α σ (A/n)^{1/α}`.
* **Lemma 3.2, tangent-plane form** (`gridTangentMax_spec`): for convex `Ω ⊆ B_d` and `m ≥ 1`,
  `f̃ₘ = gridTangentMax d m` (at most `(2m + 1)^d` affine pieces) lies in `C^{1+d}_{2√d}(Ω)` and
  approximates `‖·‖²` within `d/(4m²)` uniformly on `Ω`.
* **Theorem 3.4 given (48)** (`ofReal_le_fixedDesignRisk_gridTangentMax`), a non-asymptotic
  analogue: the bound of Theorem 3.6 at `f̃ₘ ∈ C^{1+d}_{2√d}(Ω)`, with `ρ = d/(4m²)`. The cells
  of `f̃ₘ` are cubes of side `1/m` intersected with `Ω ⊆ [−1, 1]^d`; when `Ω` is of the form
  (14) the paper's (48) applies to `f̃ₘ` (this membership is not formalized), and for other
  convex `Ω` the hypothesis (48) at `f̃ₘ` is unverified.
* Tools: `hasLocalEntropy_of_pos` (a crude entropy bound `A = n (1 + log(√n + 2))` valid for
  every class), `isLSE_sphereInterpolant` (on designs in convex position the convex least
  squares estimator exists and interpolates).
* Non-vacuity: strictly positive risk lower bounds for the saturated class on `2000` points and
  for the convex class on the `8000`-point orthonormal design; instances of Lemma 4.10 and of
  the hypotheses of Theorem 3.4.

## Relation to the paper, and deviations

* **Lemma 4.9.** The paper bounds `G_{f₀}` below by Sudakov minoration applied to the packing of
  Lemma 4.10, then uses concavity of `G`. Here the expectation is bounded directly by the `2ⁿ`
  sign-flip functions (no Sudakov, no packing), with the explicit constant `1/√(2π)`, and
  concavity gives the small-`t` range as in the paper. The design need only be separated, `E`
  is any real inner product space, and `Ω` any convex set (no polytope or normalization (3)).
* **Lemma 4.10.** The paper's perturbations `f₀ + c ∑ θ_s g_s` with smooth `cos³` bumps are
  replaced by the tangent-plane maxima `g_θ`, convex by construction; the packing is the
  variant of the Varshamov–Gilbert bound used by the paper, with its constants `exp(n/8)` and
  Hamming distance `n/4`.
* **Lemma 3.2.** The paper triangulates `Ω` into simplices and interpolates `‖·‖²` linearly at
  the vertices; this interpolant is convex iff the triangulation is Delaunay, i.e. regular for
  the lift `‖·‖²` (regularity for some other lift is not enough), which the paper's proof does
  not discuss; nor does it argue face-to-face compatibility of the triangulations of
  neighbouring cells `B ∩ Ω`. The tangent-plane maximum at the grid points is convex by
  construction. Items 1–2 of Lemma 3.2 (the simplicial
  structure, used in the paper only to obtain (48) from Theorem 4.11) are not formalized.
* **What remains a hypothesis.** The entropy bound (48) at `f̃ₖ` is not proved and enters as
  `HasLocalEntropy`; the paper derives (48) (Supplement Section C.6) from Theorem 4.11,
  whose proof (Section C.7, p. 38) has a gap at the boundary step for irrational facet
  normals. With the crude
  `hasLocalEntropy_of_pos` the bounds are positive for fixed `n` but carry no rate; the rate
  `(k/n)^{4/d} (log n)^{−4(d+1)/d}` of (25) needs (48) with `A = C_d k (c_d log n)^{d+1}`.
  The bookkeeping to the asymptotic form (22), including the lower half of the bound (16) on
  the grid spacing and the rescaling to general `L`, is carried out given (48) in
  `ConvexRegressionLowerRate.lean`; the bookkeeping to (24)–(25) is carried out given (48) in
  `ConvexRegressionAdaptiveLowerRate.lean`.
-/

namespace EmpiricalProcess.ConvexRegression

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology

/-! ### Maxima of tangent planes of the squared norm -/

section TangentMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- The maximum over `i` of the tangent planes of `y ↦ ‖y‖²` at the points `p i`, lowered by
`c i`: `y ↦ maxᵢ (‖pᵢ‖² − cᵢ + 2 ⟨pᵢ, y − pᵢ⟩)`. A maximum of finitely many affine functions,
hence convex and piecewise affine with at most `#ι` pieces. -/
noncomputable def tangentMax [Fintype ι] (p : ι → E) (c : ι → ℝ) (y : E) : ℝ :=
  ⨆ i, (‖p i‖ ^ 2 - c i + 2 * inner ℝ (p i) (y - p i))

/-- The tangent plane of `‖·‖²` at `p` lies `‖y − p‖²` below `‖y‖²`. -/
theorem tangentPlane_eq_sq_norm_sub (p y : E) (c : ℝ) :
    ‖p‖ ^ 2 - c + 2 * inner ℝ p (y - p) = ‖y‖ ^ 2 - ‖y - p‖ ^ 2 - c := by
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  ring

theorem le_tangentMax [Fintype ι] (p : ι → E) (c : ι → ℝ) (y : E) (i : ι) :
    ‖y‖ ^ 2 - ‖y - p i‖ ^ 2 - c i ≤ tangentMax p c y :=
  (tangentPlane_eq_sq_norm_sub (p i) y (c i)).symm.trans_le (le_ciSup (Set.finite_range
    (fun i => ‖p i‖ ^ 2 - c i + 2 * inner ℝ (p i) (y - p i))).bddAbove i)

theorem tangentMax_le [Fintype ι] [Nonempty ι] {p : ι → E} {c : ι → ℝ} {y : E} {r : ℝ}
    (h : ∀ i, ‖y‖ ^ 2 - ‖y - p i‖ ^ 2 - c i ≤ r) : tangentMax p c y ≤ r :=
  ciSup_le fun i => (tangentPlane_eq_sq_norm_sub (p i) y (c i)).trans_le (h i)

/-- With nonnegative offsets, the tangent-plane maximum lies below `‖·‖²`. -/
theorem tangentMax_le_sq_norm [Fintype ι] [Nonempty ι] {p : ι → E} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (y : E) : tangentMax p c y ≤ ‖y‖ ^ 2 :=
  tangentMax_le fun i => by nlinarith [hc i, sq_nonneg ‖y - p i‖]

/-- **Convexity**: a maximum of affine functions is convex on all of `E`. -/
theorem convexOn_tangentMax [Fintype ι] [Nonempty ι] (p : ι → E) (c : ι → ℝ) :
    ConvexOn ℝ univ (tangentMax p c) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
  refine ciSup_le fun i => ?_
  have hy := le_ciSup (Set.finite_range
    (fun i => ‖p i‖ ^ 2 - c i + 2 * inner ℝ (p i) (y - p i))).bddAbove i
  have hz := le_ciSup (Set.finite_range
    (fun i => ‖p i‖ ^ 2 - c i + 2 * inner ℝ (p i) (z - p i))).bddAbove i
  have e : ‖p i‖ ^ 2 - c i + 2 * inner ℝ (p i) (a • y + b • z - p i) =
      a * (‖p i‖ ^ 2 - c i + 2 * inner ℝ (p i) (y - p i)) +
        b * (‖p i‖ ^ 2 - c i + 2 * inner ℝ (p i) (z - p i)) := by
    have : a • y + b • z - p i = a • (y - p i) + b • (z - p i) := by
      conv_lhs => rw [show p i = a • p i + b • p i by rw [← add_smul, hab, one_smul]]
      rw [smul_sub, smul_sub]
      abel
    rw [this, inner_add_right, inner_smul_right, inner_smul_right]
    linear_combination (-(‖p i‖ ^ 2 - c i)) * hab
  simp only [smul_eq_mul, tangentMax]
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hb)

theorem tangentMax_mem_convexClass [Fintype ι] [Nonempty ι] {Ω : Set E} (hΩ : Convex ℝ Ω)
    (p : ι → E)
    (c : ι → ℝ) : tangentMax p c ∈ convexClass Ω :=
  (convexOn_tangentMax p c).subset (subset_univ _) hΩ

/-- **Values at the nodes**: if `0 ≤ cᵢ` and `c_j ≤ ‖p_j − pᵢ‖² + cᵢ` for `i ≠ j`, the
tangent-plane maximum equals `‖p_j‖² − c_j` at `p_j`. -/
theorem tangentMax_apply_self [Fintype ι] [Nonempty ι] {p : ι → E} {c : ι → ℝ} {j : ι}
    (h : ∀ i, i ≠ j → c j ≤ ‖p j - p i‖ ^ 2 + c i) :
    tangentMax p c (p j) = ‖p j‖ ^ 2 - c j := by
  refine le_antisymm (tangentMax_le fun i => ?_) ?_
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · linarith [h i hij]
  · simpa using le_tangentMax p c (p j) j

/-- **Lipschitz bound**: if `‖pᵢ‖ ≤ R` for all `i`, the tangent-plane maximum is
`2R`-Lipschitz. -/
theorem abs_tangentMax_sub_le [Fintype ι] [Nonempty ι] {p : ι → E} (c : ι → ℝ) {R : ℝ}
    (hR : ∀ i, ‖p i‖ ≤ R) (y z : E) :
    |tangentMax p c y - tangentMax p c z| ≤ 2 * R * dist y z := by
  have key : ∀ y z : E, tangentMax p c y ≤ tangentMax p c z + 2 * R * dist y z := by
    intro y z
    refine ciSup_le fun i => ?_
    have hz := le_ciSup (Set.finite_range
      (fun i => ‖p i‖ ^ 2 - c i + 2 * inner ℝ (p i) (z - p i))).bddAbove i
    have e : inner ℝ (p i) (y - p i) = inner ℝ (p i) (z - p i) + inner ℝ (p i) (y - z) := by
      rw [← inner_add_right]
      congr 1
      abel
    have hi : inner ℝ (p i) (y - z) ≤ R * dist y z := by
      rw [dist_eq_norm]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hR i) (norm_nonneg _))
    simp only [tangentMax] at hz ⊢
    rw [e]
    linarith
  rw [abs_le]
  constructor
  · have := key z y
    rw [dist_comm] at this
    linarith
  · linarith [key y z]

end TangentMax

/-! ### A lower bound for `G` from sign flips -/

section Flips

open GaussianComparison

variable {𝒳 : Type*} {n : ℕ} {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳} {f : 𝒳 → ℝ} {σ : ℝ}

theorem integrable_apply_noiseLaw (σ : ℝ) (i : Fin n) :
    Integrable (fun ξ : Fin n → ℝ => ξ i) (noiseLaw n σ) :=
  (integrable_abs_noiseLaw σ i).mono' (continuous_apply i).aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)

/-- `E ξᵢ = 0` for `ξ ~ N(0, σ² I)`. -/
theorem integral_apply_noiseLaw (σ : ℝ) (i : Fin n) : ∫ ξ, ξ i ∂noiseLaw n σ = 0 := by
  rw [integral_noiseLaw (f := fun ξ : Fin n → ℝ => ξ i) (continuous_apply i), integral_const_mul]
  have h := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  have key : ∫ y, y ∂gaussianReal 0 1 = ∫ a, a i ∂gaussPi (Fin n) := by
    rw [← h.map_eq, integral_map (f := fun y : ℝ => y) h.measurable.aemeasurable
      measurable_id'.aestronglyMeasurable]
  rw [← key, integral_id_gaussianReal, mul_zero]

/-- **Sign-flip lower bound for `G`**: let `f ∈ F`, `n > 0`, `σ ≥ 0`, `T ≥ 0`, and suppose that
for every sign pattern `θ ∈ {0, 1}ⁿ` there is `g ∈ F` with `ℓ_{Pₙ}(g, f) ≤ T` and
`g(xᵢ) = q(xᵢ) − a θᵢ` for all `i`, for a fixed reference function `q`. Then
`G_f(T, F) ≥ a σ √(2/π) / 2 = a σ / √(2π)`. (Choose `θᵢ = 1{ξᵢ < 0}`; then
`⟨ξ, g − f⟩ₙ = ⟨ξ, q − f⟩ₙ + (a/2n) ∑ᵢ (|ξᵢ| − ξᵢ)`, whose expectation is `a σ √(2/π)/2`.) -/
theorem mul_le_expectedLocalSup_of_signFlips (hf : f ∈ F) (hn : 0 < n) (hσ : 0 ≤ σ)
    {q : 𝒳 → ℝ} {a T : ℝ} (hT : 0 ≤ T)
    (hfam : ∀ θ : Fin n → Bool, ∃ g ∈ F, empNorm x g f ≤ T ∧
      ∀ i, g (x i) = q (x i) - a * (if θ i then 1 else 0)) :
    a * (σ * √(2 / π)) / 2 ≤ expectedLocalSup F x f σ T := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set u : Fin n → (Fin n → ℝ) → ℝ := fun i ξ =>
    ξ i * (q (x i) - f (x i)) + a / 2 * (|ξ i| - ξ i)
  have hpt : ∀ ξ, (n : ℝ)⁻¹ * ∑ i, u i ξ ≤ localSupReal F x f ξ T := by
    intro ξ
    obtain ⟨g, hg, hgT, hgv⟩ := hfam fun i => decide (ξ i < 0)
    refine le_trans (le_of_eq ?_) (le_localSupReal hg hgT)
    simp only [u, empInner]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hgv i]
    by_cases h : ξ i < 0
    · simp only [h, decide_true, ite_true, abs_of_neg h]
      ring
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, abs_of_nonneg (not_lt.1 h)]
      ring
  have hint : ∀ i, Integrable (u i) (noiseLaw n σ) := fun i =>
    ((integrable_apply_noiseLaw σ i).mul_const _).add
      (((integrable_abs_noiseLaw σ i).sub (integrable_apply_noiseLaw σ i)).const_mul _)
  have hui : ∀ i, ∫ ξ, u i ξ ∂noiseLaw n σ = a / 2 * (σ * √(2 / π)) := fun i => by
    have h1 : Integrable (fun ξ : Fin n → ℝ => ξ i * (q (x i) - f (x i))) (noiseLaw n σ) :=
      (integrable_apply_noiseLaw σ i).mul_const _
    have h3 : Integrable (fun ξ : Fin n → ℝ => |ξ i| - ξ i) (noiseLaw n σ) :=
      (integrable_abs_noiseLaw σ i).sub (integrable_apply_noiseLaw σ i)
    have h2 : Integrable (fun ξ : Fin n → ℝ => a / 2 * (|ξ i| - ξ i)) (noiseLaw n σ) :=
      h3.const_mul _
    simp only [u]
    rw [integral_add h1 h2, integral_mul_const, integral_const_mul,
      integral_sub (integrable_abs_noiseLaw σ i) (integrable_apply_noiseLaw σ i),
      integral_apply_noiseLaw, integral_abs_noiseLaw hσ]
    ring
  have hℓ : ∫ ξ, (n : ℝ)⁻¹ * ∑ i, u i ξ ∂noiseLaw n σ = a * (σ * √(2 / π)) / 2 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
    simp only [hui, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [← hℓ]
  exact integral_mono ((integrable_finsetSum _ fun i _ => hint i).const_mul _)
    (integrable_localSupReal hf hT) hpt

/-- **Linear lower bound from concavity**: for a convex class `F ∋ f` and `0 ≤ t ≤ T`,
`(t/T) G_f(T, F) ≤ G_f(t, F)` (`G` is concave on `[0, ∞)` with `G(0) = 0`). -/
theorem div_mul_le_expectedLocalSup (hF : Convex ℝ F) (hf : f ∈ F) {t T : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) : t / T * expectedLocalSup F x f σ T ≤ expectedLocalSup F x f σ t := by
  rcases eq_or_lt_of_le (ht.trans htT) with hT | hT
  · rw [← hT, div_zero, zero_mul]
    exact expectedLocalSup_nonneg hf ht
  have h := mul_le_mul_of_concaveOn_Ici (concaveOn_expectedLocalSup (x := x) (σ := σ) hF hf)
    (expectedLocalSup_zero hf).ge ht htT
  rw [div_mul_eq_mul_div, div_le_iff₀ hT, mul_comm _ T]
  exact h

end Flips

/-! ### Lemma 4.9: the lower bound (50) -/

section Lemma49

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Set E} {n : ℕ} {x : Fin n → E} {f : E → ℝ} {σ a ρ : ℝ}

/-- The slope `b = a σ √(2/π) / (2 (ρ + a))` of the linear lower bound (50) on `G`
(`mul_le_expectedLocalSup_convexClass`). -/
noncomputable def lowerSlope (σ a ρ : ℝ) : ℝ := a * (σ * √(2 / π)) / (2 * (ρ + a))

/-- The sign-flip family for the convex class: `g_θ = maxᵢ (‖xᵢ‖² − a θᵢ + 2⟨xᵢ, · − xᵢ⟩)`.
If the design points are `√a`-separated, `g_θ(x_j) = ‖x_j‖² − a θ_j`. -/
theorem tangentMax_signFlip_apply [Nonempty (Fin n)] (ha : 0 ≤ a)
    (hsep : ∀ i j, i ≠ j → a ≤ ‖x i - x j‖ ^ 2) (θ : Fin n → Bool) (j : Fin n) :
    tangentMax x (fun i => a * (if θ i then 1 else 0)) (x j) =
      ‖x j‖ ^ 2 - a * (if θ j then 1 else 0) := by
  refine tangentMax_apply_self fun i hij => ?_
  have h1 : a * (if θ j then 1 else 0) ≤ a := by
    split_ifs <;> simp [ha]
  have h2 : 0 ≤ a * (if θ i then 1 else 0) := by
    split_ifs <;> simp [ha]
  linarith [hsep j i (Ne.symm hij)]

/-- **Lemma 4.9, general form** (Kur, Gao, Guntuboyina and Sen (2024), p. 2808, display (50);
Supplement, Section C.5, pp. 27–28). Let `Ω` be convex, `x₁, …, xₙ ∈ E` design points
(`n > 0`) with `‖xᵢ − x_j‖² ≥ a > 0` for `i ≠ j`, `σ ≥ 0`, and `f ∈ C(Ω)` with
`ℓ_{Pₙ}(f, ‖·‖²) ≤ ρ`. Then for `0 ≤ t ≤ ρ + a`,
`G_f(t, C(Ω)) ≥ b t` with `b = a σ √(2/π) / (2 (ρ + a))` (`lowerSlope σ a ρ`).

In the paper, the design is the grid `S ∩ Ω` with spacing `δ ≍ n^{−1/d}` (so `a = δ²`,
`sq_le_norm_sub_of_isGridDesign`), `f = f̃ₖ` with `ρ ≤ C_d k^{−2/d}` (Lemma 3.2), and (50)
reads `G(t) ≥ c_d σ (k/n)^{2/d} t` for `0 < t ≤ c_d k^{−2/d}`, `k ≤ c_d n`: here
`b ≍ σ δ²/(ρ + δ²) ≍ σ (k/n)^{2/d}` when `k ≤ n`. The proof differs from the paper's: instead
of Sudakov minoration and the packing of Lemma 4.10, the expectation is bounded directly through
the `2ⁿ` sign-flip functions of `tangentMax_signFlip_apply`
(`mul_le_expectedLocalSup_of_signFlips`); the bound for small `t` follows from concavity of `G`
as in the paper. No Lipschitz, boundedness or polytope assumption is needed, `E` is any real
inner product space, and the design is any separated design. -/
theorem mul_le_expectedLocalSup_convexClass (hΩ : Convex ℝ Ω) (hn : 0 < n) (hσ : 0 ≤ σ)
    (ha : 0 < a) (hsep : ∀ i j, i ≠ j → a ≤ ‖x i - x j‖ ^ 2) (hf : f ∈ convexClass Ω)
    (hρ : empNorm x f (fun y => ‖y‖ ^ 2) ≤ ρ) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ ρ + a) :
    lowerSlope σ a ρ * t ≤ expectedLocalSup (convexClass Ω) x f σ t := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hρ0 : 0 ≤ ρ := (empNorm_nonneg _ _ _).trans hρ
  have hT : 0 < ρ + a := by linarith
  have hG : a * (σ * √(2 / π)) / 2 ≤ expectedLocalSup (convexClass Ω) x f σ (ρ + a) := by
    refine mul_le_expectedLocalSup_of_signFlips hf hn hσ (q := fun y => ‖y‖ ^ 2) hT.le
      fun θ => ⟨_, tangentMax_mem_convexClass hΩ x fun i => a * (if θ i then 1 else 0), ?_,
        tangentMax_signFlip_apply ha.le hsep θ⟩
    refine (empNorm_le_add x _ (fun y => ‖y‖ ^ 2) f).trans ?_
    rw [add_comm ρ a, empNorm_comm x (fun y => ‖y‖ ^ 2) f]
    refine add_le_add (empNorm_le_of_forall_abs_le ha.le fun i => ?_) hρ
    rw [tangentMax_signFlip_apply ha.le hsep θ i]
    split_ifs <;> simp [abs_of_pos ha, ha.le]
  have h := div_mul_le_expectedLocalSup (x := x) (σ := σ) (convex_convexClass Ω) hf ht htT
  refine le_trans ?_ h
  rw [lowerSlope]
  calc a * (σ * √(2 / π)) / (2 * (ρ + a)) * t = t / (ρ + a) * (a * (σ * √(2 / π)) / 2) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (div_nonneg ht hT.le)

end Lemma49

/-! ### The grid design is separated -/

section Grid

/-- Distinct points of the grid `δ ℤ^d` are at squared distance at least `δ²`. -/
theorem sq_le_norm_sub_of_mem_gridSet {d : ℕ} {δ : ℝ} {z w : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ gridSet d δ) (hw : w ∈ gridSet d δ) (hzw : z ≠ w) : δ ^ 2 ≤ ‖z - w‖ ^ 2 := by
  have : ∃ k, z k ≠ w k := by
    by_contra h
    push Not at h
    exact hzw (PiLp.ext h)
  obtain ⟨k, hk⟩ := this
  obtain ⟨m, hm⟩ := hz k
  obtain ⟨m', hm'⟩ := hw k
  have hmm : m ≠ m' := fun h => hk (by rw [hm, hm', h])
  have h1 : (1 : ℝ) ≤ |(m : ℝ) - m'| := by
    have : (1 : ℤ) ≤ |m - m'| := Int.one_le_abs (sub_ne_zero.2 hmm)
    exact_mod_cast this
  have h2 : δ ^ 2 ≤ (z k - w k) ^ 2 := by
    rw [hm, hm', ← sub_mul, mul_pow, ← sq_abs ((m : ℝ) - m')]
    have h3 : 1 ≤ |(m : ℝ) - m'| ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg δ)]
  rw [EuclideanSpace.real_norm_sq_eq]
  refine h2.trans ?_
  have := Finset.single_le_sum (f := fun i => ((z - w) i) ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ k)
  simpa using this

/-- A grid design (`IsGridDesign Ω δ x`) is `δ`-separated: `‖xᵢ − x_j‖² ≥ δ²` for `i ≠ j`. -/
theorem sq_le_norm_sub_of_isGridDesign {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign Ω δ x) {i j : Fin n}
    (hij : i ≠ j) : δ ^ 2 ≤ ‖x i - x j‖ ^ 2 := by
  have hi : x i ∈ gridSet d δ := (hx.2 ▸ mem_range_self i : x i ∈ gridSet d δ ∩ Ω).1
  have hj : x j ∈ gridSet d δ := (hx.2 ▸ mem_range_self j : x j ∈ gridSet d δ ∩ Ω).1
  exact sq_le_norm_sub_of_mem_gridSet hi hj fun h => hij (hx.1 h)

end Grid

/-! ### Theorem 3.6 with (50) discharged -/

section Theorem36

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Set E} {n : ℕ} {x : Fin n → E} {f : E → ℝ} {σ a ρ : ℝ}
  {est : (Fin n → ℝ) → E → ℝ}

theorem lowerSlope_pos (hσ : 0 < σ) (ha : 0 < a) (hρ : 0 ≤ ρ) : 0 < lowerSlope σ a ρ := by
  unfold lowerSlope
  have : 0 < √(2 / π) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- **Lower bound of Theorem 3.6 given (48), with (50) proved** (Kur, Gao, Guntuboyina and Sen
(2024), p. 2802, display (25); Supplement, Sections C.4–C.5, pp. 26–28). Let `Ω` be convex,
`x₁, …, xₙ ∈ E` (`n > 0`) with `‖xᵢ − x_j‖² ≥ a > 0` for `i ≠ j`, `σ > 0`, `f ∈ C(Ω)` with
`ℓ_{Pₙ}(f, ‖·‖²) ≤ ρ`, and suppose the local entropy bound (48) holds at `f`:
`HasLocalEntropy (C(Ω)) x f t t A α` for every `t > 0`, with `A ≥ 1`, `α > 2`. Then every least
squares selection over `C(Ω)` satisfies
`E ℓ²_{Pₙ}(f̂, f) ≥ (B²/(8M))² (1 − 4 exp(−n B²/(32 π² σ²)))`, where `B = min(ρ + a, b)`,
`b = a σ √(2/π)/(2(ρ + a))` and `M = 2 c_α σ (A/n)^{1/α}`.

The lower bound (50) of Lemma 4.9 is proved (`mul_le_expectedLocalSup_convexClass`); only the
entropy bound (48) remains a hypothesis. In the paper, `f = f̃ₖ`, `a = δ² ≍ n^{−2/d}`,
`ρ ≍ k^{−2/d}`, `α = d/2` and `A = C_d k (c_d log n)^{d+1}`; then `B = b ≍ σ (k/n)^{2/d}` when
`b ≤ ρ + a` (the constraint `k ≤ √n σ^{−d/4}` of (24)), and
`B²/(8M) ≍ σ (k/n)^{2/d} (log n)^{−2(d+1)/d}`, which gives (25). -/
theorem ofReal_le_fixedDesignRisk_convexClass_of_sep (hΩ : Convex ℝ Ω)
    (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y)) (hσ : 0 < σ) (hn : 0 < n) (ha : 0 < a)
    (hsep : ∀ i j, i ≠ j → a ≤ ‖x i - x j‖ ^ 2) (hf : f ∈ convexClass Ω)
    (hρ : empNorm x f (fun y => ‖y‖ ^ 2) ≤ ρ) {A α : ℝ} (hA : 1 ≤ A) (hα : 2 < α)
    (hent : ∀ t, 0 < t → HasLocalEntropy (convexClass Ω) x f t t A α) :
    ENNReal.ofReal
        ((min (ρ + a) (lowerSlope σ a ρ) ^ 2 /
            (8 * (2 * entropyRateConst α * σ * (A / n) ^ (1 / α)))) ^ 2 *
          (1 - 4 * Real.exp (-(n * min (ρ + a) (lowerSlope σ a ρ) ^ 2 /
            (32 * π ^ 2 * σ ^ 2)))))
      ≤ fixedDesignRisk x σ est f := by
  have hρ0 : 0 ≤ ρ := (empNorm_nonneg _ _ _).trans hρ
  exact ofReal_le_fixedDesignRisk_of_hasLocalEntropy hf hlse hσ hn hA hα hent
    (lowerSlope_pos hσ ha hρ0) (by linarith) fun t ht htT =>
      mul_le_expectedLocalSup_convexClass hΩ hn hσ.le ha hsep hf hρ ht.le htT

/-- **Theorem 3.6 on a grid design, `d ≥ 5`, given (48)** (Kur, Gao, Guntuboyina and Sen
(2024), p. 2802, display (25)): the case `E = ℝ^d`, `x` an enumeration of `δℤ^d ∩ Ω`
(`IsGridDesign`), `a = δ²`, `α = d/2` of `ofReal_le_fixedDesignRisk_convexClass_of_sep`. With
`B = min(ρ + δ², b)`, `b = δ² σ √(2/π)/(2(ρ + δ²))` and `M = 2 c_{d/2} σ (A/n)^{2/d}`,
`E ℓ²_{Pₙ}(f̂, f) ≥ (B²/(8M))² (1 − 4 exp(−n B²/(32 π² σ²)))` for every `f ∈ C(Ω)` with
`ℓ_{Pₙ}(f, ‖·‖²) ≤ ρ` at which (48) holds. -/
theorem ofReal_le_fixedDesignRisk_gridDesign {d : ℕ} (hd : 5 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Convex ℝ Ω) {δ : ℝ} (hδ : δ ≠ 0)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign Ω δ x)
    {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y)) (hσ : 0 < σ) (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ convexClass Ω)
    (hρ : empNorm x f (fun y => ‖y‖ ^ 2) ≤ ρ) {A : ℝ} (hA : 1 ≤ A)
    (h48 : ∀ t, 0 < t → HasLocalEntropy (convexClass Ω) x f t t A (d / 2)) :
    ENNReal.ofReal
        ((min (ρ + δ ^ 2) (lowerSlope σ (δ ^ 2) ρ) ^ 2 /
            (8 * (2 * entropyRateConst (d / 2) * σ * (A / n) ^ (2 / d : ℝ)))) ^ 2 *
          (1 - 4 * Real.exp (-(n * min (ρ + δ ^ 2) (lowerSlope σ (δ ^ 2) ρ) ^ 2 /
            (32 * π ^ 2 * σ ^ 2)))))
      ≤ fixedDesignRisk x σ est f := by
  have hρ0 : 0 ≤ ρ := (empNorm_nonneg _ _ _).trans hρ
  have hδ2 : 0 < δ ^ 2 := by positivity
  exact ofReal_le_fixedDesignRisk_convexClass_of_entropy48 hd hf hlse hσ hn hA h48
    (lowerSlope_pos hσ hδ2 hρ0) (by linarith) fun t ht htT =>
      mul_le_expectedLocalSup_convexClass hΩ hn hσ.le hδ2
        (fun i j hij => sq_le_norm_sub_of_isGridDesign hx hij) hf hρ ht.le htT

end Theorem36

/-! ### A crude local entropy bound on `n` design points -/

section NetBound

/-- A finite `ε`-net of `[−R, R]` with at most `⌈R/ε⌉₊ + 1` points. -/
theorem exists_finset_interval_net {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ C : Finset ℝ, C.card ≤ ⌈R / ε⌉₊ + 1 ∧ ∀ y, |y| ≤ R → ∃ c ∈ C, |y - c| ≤ ε := by
  refine ⟨(Finset.range (⌈R / ε⌉₊ + 1)).image fun j : ℕ => -R + 2 * j * ε,
    Finset.card_image_le.trans (by simp), fun y hy => ?_⟩
  have hy0 : 0 ≤ y + R + ε := by linarith [(abs_le.1 hy).1]
  set j := ⌊(y + R + ε) / (2 * ε)⌋₊ with hj
  have h1 : (j : ℝ) ≤ (y + R + ε) / (2 * ε) := Nat.floor_le (by positivity)
  have h2 : (y + R + ε) / (2 * ε) < j + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  refine ⟨-R + 2 * j * ε, Finset.mem_image_of_mem _ (Finset.mem_range.2 ?_), ?_⟩
  · have h3 : (j : ℝ) < R / ε + 1 := by
      have : (j : ℝ) ≤ (2 * R + ε) / (2 * ε) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [(abs_le.1 hy).2]
      have e : (2 * R + ε) / (2 * ε) = R / ε + 1 / 2 := by field_simp
      linarith
    have h4 : (j : ℝ) < ⌈R / ε⌉₊ + 1 := h3.trans_le (by gcongr; exact Nat.le_ceil _)
    exact_mod_cast h4
  · rw [abs_le]
    constructor <;> linarith

variable {𝒳 : Type*} {n : ℕ}

/-- **A crude local entropy bound valid for every class**: on `n > 0` design points, for
`0 ≤ t ≤ s` and `α ≥ 1`, every class satisfies `HasLocalEntropy F x f₀ t s A α` with
`A = n (1 + log(√n + 2))`. (Each `g` in the `t`-ball has `|g(xᵢ) − f₀(xᵢ)| ≤ √n t`; a product
of one-dimensional `ε`-nets of `[−√n t, √n t]` is an `ε`-net in `ℓ_{Pₙ}`.) This is the volumetric
order `n log(s/ε)` up to the factor `log n`; it has no smallness, and serves to exhibit
consistent instances of the lower bounds. -/
theorem hasLocalEntropy_of_pos (F : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (f₀ : 𝒳 → ℝ) (hn : 0 < n)
    {t s α : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hα : 1 ≤ α) :
    HasLocalEntropy F x f₀ t s (n * (1 + Real.log (√n + 2))) α := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  intro ε hε hεs
  set R := √n * t with hR
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨C, hCcard, hC⟩ := exists_finset_interval_net hR0 hε
  set N : Finset (𝒳 → ℝ) := (Fintype.piFinset fun _ : Fin n => C).image
    fun v z => f₀ z + v (Function.invFun x z) with hN
  refine ⟨N, fun g _ hg => ?_, ?_⟩
  · have hcoord : ∀ i, |g (x i) - f₀ (x i)| ≤ R := by
      intro i
      have hsq : (g (x i) - f₀ (x i)) ^ 2 ≤ n * t ^ 2 := by
        have h1 := Finset.single_le_sum (f := fun j => (g (x j) - f₀ (x j)) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have h2 : empSq x g f₀ ≤ t ^ 2 := by
          rw [← sq_empNorm]
          exact pow_le_pow_left₀ (empNorm_nonneg _ _ _) hg 2
        rw [empSq] at h2
        have h3 : ∑ j, (g (x j) - f₀ (x j)) ^ 2 ≤ n * t ^ 2 := by
          rwa [inv_mul_le_iff₀ hn'] at h2
        exact h1.trans h3
      rw [hR, ← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq ht,
        ← Real.sqrt_mul hn'.le]
      exact Real.sqrt_le_sqrt hsq
    choose c hcC hc using fun i => hC _ (hcoord i)
    refine ⟨fun z => f₀ z + c (Function.invFun x z),
      Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 hcC),
      empNorm_le_of_forall_abs_le hε.le fun i => ?_⟩
    have hx : x (Function.invFun x (x i)) = x i := Function.invFun_eq ⟨i, rfl⟩
    have := hc (Function.invFun x (x i))
    rw [hx] at this
    calc |g (x i) - (f₀ (x i) + c (Function.invFun x (x i)))|
        = |g (x i) - f₀ (x i) - c (Function.invFun x (x i))| := by ring_nf
      _ ≤ ε := this
  · have hu : 1 ≤ s / ε := by rw [le_div_iff₀ hε, one_mul]; exact hεs
    have hcard : (N.card : ℝ) ≤ ((⌈R / ε⌉₊ + 1 : ℕ) : ℝ) ^ n := by
      have h1 : N.card ≤ (Fintype.piFinset fun _ : Fin n => C).card := Finset.card_image_le
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      have h2 : C.card ^ n ≤ (⌈R / ε⌉₊ + 1) ^ n := Nat.pow_le_pow_left hCcard n
      exact_mod_cast h1.trans h2
    have hm : ((⌈R / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (√n + 2) * (s / ε) := by
      push_cast
      have h1 : (⌈R / ε⌉₊ : ℝ) < R / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : R / ε ≤ √n * (s / ε) := by
        rw [hR, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hts hε.le)
          (Real.sqrt_nonneg _)
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hlog : Real.log N.card ≤ n * Real.log ((√n + 2) * (s / ε)) := by
      rcases Nat.eq_zero_or_pos N.card with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]
        exact mul_nonneg hn'.le (Real.log_nonneg (by nlinarith [Real.sqrt_nonneg (n : ℝ)]))
      · have hpos : (0 : ℝ) < N.card := by exact_mod_cast h
        calc Real.log N.card ≤ Real.log (((⌈R / ε⌉₊ + 1 : ℕ) : ℝ) ^ n) :=
              Real.log_le_log hpos hcard
          _ = n * Real.log ((⌈R / ε⌉₊ + 1 : ℕ) : ℝ) := Real.log_pow _ _
          _ ≤ n * Real.log ((√n + 2) * (s / ε)) := by
              refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hm) hn'.le
    have hsplit : Real.log ((√n + 2) * (s / ε)) ≤ (1 + Real.log (√n + 2)) * (s / ε) ^ α := by
      rw [Real.log_mul (by positivity) (by positivity)]
      have hl0 : 0 ≤ Real.log (√n + 2) := Real.log_nonneg (by linarith [Real.sqrt_nonneg (n : ℝ)])
      have hl : Real.log (s / ε) ≤ s / ε := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < s / ε)
        linarith
      have hpow : s / ε ≤ (s / ε) ^ α := by
        calc s / ε = (s / ε) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (s / ε) ^ α := Real.rpow_le_rpow_of_exponent_le hu hα
      have hp1 : 1 ≤ (s / ε) ^ α := le_trans hu hpow
      nlinarith
    calc Real.log N.card ≤ n * Real.log ((√n + 2) * (s / ε)) := hlog
      _ ≤ n * ((1 + Real.log (√n + 2)) * (s / ε) ^ α) :=
          mul_le_mul_of_nonneg_left hsplit hn'.le
      _ = n * (1 + Real.log (√n + 2)) * (s / ε) ^ α := by ring

end NetBound

/-! ### Least squares estimators on designs in convex position -/

section Interpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {x : Fin n → E}
  {a : ℝ}

/-- The scale `λ = √(2 ∑ₖ |Yₖ| / a)` of `sphereInterpolant`. -/
noncomputable def interpScale (a : ℝ) (Y : Fin n → ℝ) : ℝ := √(2 * (∑ k, |Y k|) / a)

/-- A convex interpolant of the data `Y` at design points on the unit sphere:
`y ↦ maxᵢ (Yᵢ + 2λ² (⟨xᵢ, y⟩ − 1))` written as a tangent-plane maximum at the points `λ xᵢ`,
with `λ = interpScale a Y`. -/
noncomputable def sphereInterpolant (x : Fin n → E) (a : ℝ) (Y : Fin n → ℝ) (y : E) : ℝ :=
  tangentMax (fun i => interpScale a Y • x i) (fun i => interpScale a Y ^ 2 - Y i)
    (interpScale a Y • y)

theorem convexOn_sphereInterpolant [Nonempty (Fin n)] (x : Fin n → E) (a : ℝ)
    (Y : Fin n → ℝ) : ConvexOn ℝ univ (sphereInterpolant x a Y) := by
  have h := (convexOn_tangentMax (fun i => interpScale a Y • x i)
    (fun i => interpScale a Y ^ 2 - Y i)).comp_linearMap
      (interpScale a Y • (LinearMap.id : E →ₗ[ℝ] E))
  unfold sphereInterpolant
  simpa [Function.comp_def] using h

/-- **Interpolation**: if `‖xᵢ‖ = 1` and `‖xᵢ − x_j‖² ≥ a > 0` for `i ≠ j`, then
`sphereInterpolant x a Y (x_j) = Y_j`. -/
theorem sphereInterpolant_apply [Nonempty (Fin n)] (ha : 0 < a) (hnorm : ∀ i, ‖x i‖ = 1)
    (hsep : ∀ i j, i ≠ j → a ≤ ‖x i - x j‖ ^ 2) (Y : Fin n → ℝ) (j : Fin n) :
    sphereInterpolant x a Y (x j) = Y j := by
  set S := ∑ k, |Y k|
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hlam : interpScale a Y ^ 2 = 2 * S / a := Real.sq_sqrt (by positivity)
  unfold sphereInterpolant
  rw [tangentMax_apply_self fun i hij => ?_]
  · rw [norm_smul, mul_pow, hnorm, Real.norm_eq_abs, sq_abs]
    ring
  · rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hlam]
    have hYi : |Y i| ≤ S := Finset.single_le_sum (f := fun k => |Y k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ i)
    have hYj : |Y j| ≤ S := Finset.single_le_sum (f := fun k => |Y k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have h1 : 2 * S ≤ 2 * S / a * ‖x j - x i‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      exact mul_le_mul_of_nonneg_left (hsep j i (Ne.symm hij)) (by positivity)
    have h2 := abs_le.1 hYi
    have h3 := abs_le.1 hYj
    linarith

/-- **The convex least squares estimator exists on designs in convex position**: for
`‖xᵢ‖ = 1` and `‖xᵢ − x_j‖² ≥ a > 0` (`i ≠ j`), the interpolant `sphereInterpolant x a Y` is a
least squares estimator over `C(Ω)` for every convex `Ω` (its residual sum of squares is `0`).
For such designs the convex least squares estimator interpolates the data. -/
theorem isLSE_sphereInterpolant {Ω : Set E} (hΩ : Convex ℝ Ω) (hn : 0 < n) (ha : 0 < a)
    (hnorm : ∀ i, ‖x i‖ = 1) (hsep : ∀ i j, i ≠ j → a ≤ ‖x i - x j‖ ^ 2) (Y : Fin n → ℝ) :
    IsLSE (convexClass Ω) x Y (sphereInterpolant x a Y) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨(convexOn_sphereInterpolant x a Y).subset (subset_univ _) hΩ, fun g _ => ?_⟩
  have h0 : sumSq x Y (sphereInterpolant x a Y) = 0 := by
    simp [sumSq, sphereInterpolant_apply ha hnorm hsep]
  rw [h0]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- An orthonormal design is `√2`-separated. -/
theorem sq_norm_sub_of_orthonormal (hx : Orthonormal ℝ x) {i j : Fin n} (hij : i ≠ j) :
    ‖x i - x j‖ ^ 2 = 2 := by
  rw [norm_sub_sq_real, hx.1 i, hx.1 j, hx.2 hij]
  norm_num

end Interpolation

/-! ### The Varshamov–Gilbert bound and Lemma 4.10 -/

section VarshamovGilbert

variable {n : ℕ}

/-- `∑_θ λ^{d_H(w, θ)} = (1 + λ)ⁿ` over `θ ∈ {0, 1}ⁿ`. -/
theorem sum_pow_hammingDist (w : Fin n → Bool) (lam : ℝ) :
    ∑ θ : Fin n → Bool, lam ^ hammingDist w θ = (1 + lam) ^ n := by
  classical
  have h1 : ∀ θ : Fin n → Bool,
      lam ^ hammingDist w θ = ∏ i, (if w i ≠ θ i then lam else 1) := fun θ => by
    rw [hammingDist, ← Finset.prod_const, Finset.prod_filter]
  have h2 : ∀ i : Fin n, ∑ b : Bool, (if w i ≠ b then lam else 1) = 1 + lam := fun i => by
    rw [Fintype.sum_bool]
    cases w i <;> simp [add_comm]
  simp_rw [h1]
  rw [(Fintype.prod_sum fun i (b : Bool) => if w i ≠ b then lam else 1).symm]
  simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Hamming balls are small** (Chernoff): for `0 < λ ≤ 1` and real `r`,
`#{θ : d_H(w, θ) ≤ r} λ^r ≤ (1 + λ)ⁿ`. -/
theorem card_hammingBall_mul_rpow_le (w : Fin n → Bool) {lam r : ℝ} (hl0 : 0 < lam)
    (hl1 : lam ≤ 1) :
    ((Finset.univ.filter fun θ : Fin n → Bool => (hammingDist w θ : ℝ) ≤ r).card : ℝ) *
      lam ^ r ≤ (1 + lam) ^ n := by
  classical
  rw [← sum_pow_hammingDist w lam, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun θ hθ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun θ _ _ => pow_nonneg hl0.le _)
  rw [Finset.mem_filter] at hθ
  rw [Nat.cast_one, one_mul, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hl0 hl1 hθ.2

/-- **Greedy packing**: for every real `r` there is a set `W ⊆ {0, 1}ⁿ` with pairwise Hamming
distances at least `r` whose `r`-balls cover `{0, 1}ⁿ`, so that
`2ⁿ ≤ #W · max_w #{θ : d_H(w, θ) < r}`. -/
theorem exists_hamming_packing (r : ℝ) :
    ∃ W : Finset (Fin n → Bool), (∀ u ∈ W, ∀ v ∈ W, u ≠ v → r ≤ hammingDist u v) ∧
      ∀ θ : Fin n → Bool, ∃ w ∈ W, (hammingDist w θ : ℝ) < r ∨ w = θ := by
  classical
  set P := (Finset.univ : Finset (Finset (Fin n → Bool))).filter
    fun W => ∀ u ∈ W, ∀ v ∈ W, u ≠ v → r ≤ hammingDist u v
  have hP : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨W, hW, hmax⟩ := Finset.exists_max_image P Finset.card hP
  rw [Finset.mem_filter] at hW
  refine ⟨W, hW.2, fun θ => ?_⟩
  by_cases hθ : θ ∈ W
  · exact ⟨θ, hθ, Or.inr rfl⟩
  by_contra hne
  push Not at hne
  have hins : insert θ W ∈ P := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun u hu v hv huv => ?_⟩
    rw [Finset.mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact absurd rfl huv
    · rw [hammingDist_comm]
      exact (hne v hv).1
    · exact (hne u hu).1
    · exact hW.2 u hu v hv huv
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem hθ] at this
  omega

/-- **A variant of the Varshamov–Gilbert bound** (cf. Tsybakov (2009), Lemma 2.9, with
constants `2^{n/8}` and `n/8`): for every `n` there is
`W ⊆ {0, 1}ⁿ` with `#W ≥ exp(n/8)` whose distinct elements are at Hamming distance at least
`n/4`. (Proof: a maximal `n/4`-packing covers `{0, 1}ⁿ` by Hamming balls of radius `n/4`, and
each such ball has at most `3^{n/4} (4/3)ⁿ` points by `card_hammingBall_mul_rpow_le` with
`λ = 1/3`; finally `(3/2) 3^{−1/4} ≥ e^{1/8}`, i.e. `27/16 ≥ e^{1/2}`.) -/
theorem exists_varshamovGilbert (n : ℕ) :
    ∃ W : Finset (Fin n → Bool), Real.exp (n / 8) ≤ W.card ∧
      ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (n : ℝ) / 4 ≤ hammingDist u v := by
  classical
  obtain ⟨W, hW, hcov⟩ := exists_hamming_packing (n := n) ((n : ℝ) / 4)
  refine ⟨W, ?_, hW⟩
  set lam : ℝ := 1 / 3
  set V : ℝ := (1 + lam) ^ n / lam ^ ((n : ℝ) / 4)
  have hl0 : 0 < lam := by norm_num [lam]
  have hball : ∀ w : Fin n → Bool,
      ((Finset.univ.filter fun θ : Fin n → Bool =>
        (hammingDist w θ : ℝ) ≤ (n : ℝ) / 4).card : ℝ) ≤ V := fun w => by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hl0 _)]
    exact card_hammingBall_mul_rpow_le w hl0 (by norm_num [lam])
  -- covering: `2ⁿ ≤ #W · V`
  have hcover : (2 : ℝ) ^ n ≤ W.card * V := by
    have hsub : (Finset.univ : Finset (Fin n → Bool)) ⊆ W.biUnion fun w =>
        Finset.univ.filter fun θ : Fin n → Bool => (hammingDist w θ : ℝ) ≤ (n : ℝ) / 4 := by
      intro θ _
      obtain ⟨w, hw, h⟩ := hcov θ
      refine Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      rcases h with h | rfl
      · exact h.le
      · simp only [hammingDist_self, Nat.cast_zero]
        positivity
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := W) (t := fun w =>
      Finset.univ.filter fun θ : Fin n → Bool => (hammingDist w θ : ℝ) ≤ (n : ℝ) / 4)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    have h3 : ((2 ^ n : ℕ) : ℝ) ≤ ∑ w ∈ W, ((Finset.univ.filter fun θ : Fin n → Bool =>
        (hammingDist w θ : ℝ) ≤ (n : ℝ) / 4).card : ℝ) := by
      exact_mod_cast h1.trans h2
    push_cast at h3
    refine h3.trans ?_
    calc _ ≤ ∑ _w ∈ W, V := Finset.sum_le_sum fun w _ => hball w
      _ = W.card * V := by rw [Finset.sum_const, nsmul_eq_mul]
  have hV : 0 < V := by positivity
  have hW' : (2 : ℝ) ^ n / V ≤ W.card := by rwa [div_le_iff₀ hV]
  refine le_trans ?_ hW'
  -- arithmetic: `exp(n/8) ≤ 2ⁿ λ^{n/4} / (1 + λ)ⁿ`
  set c : ℝ := 3 / 2 * lam ^ ((1 : ℝ) / 4)
  have hc0 : 0 < c := by positivity
  have hrw : (2 : ℝ) ^ n / V = c ^ n := by
    simp only [V, c, mul_pow]
    rw [← Real.rpow_natCast (lam ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hl0.le]
    have : (1 : ℝ) / 4 * n = n / 4 := by ring
    rw [this]
    have h43 : (1 + lam) = 4 / 3 := by norm_num [lam]
    rw [h43, div_div_eq_mul_div, div_pow]
    have : (0 : ℝ) < (4 / 3) ^ n := by positivity
    field_simp
    rw [show (3 : ℝ) / 2 = 2 / (4 / 3) by norm_num, div_pow]
    field_simp
    rw [← mul_pow]
    norm_num
  rw [hrw, show (n : ℝ) / 8 = n * (1 / 8) by ring, Real.exp_natCast_mul]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ n
  -- `exp(1/8) ≤ c` iff `exp(1/2) ≤ c⁴ = 27/16`
  have hc4 : c ^ 4 = 27 / 16 := by
    simp only [c, mul_pow]
    rw [← Real.rpow_natCast (lam ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hl0.le]
    norm_num [lam]
  have he : Real.exp (1 / 2) ≤ 27 / 16 := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  have h8 : Real.exp (1 / 8) ^ 4 = Real.exp (1 / 2) := by
    rw [← Real.exp_natCast_mul]
    norm_num
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le hc0.le (by norm_num : (4 : ℕ) ≠ 0)).1
    (by rw [h8, hc4]; exact he)

end VarshamovGilbert

section Lemma410

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Set E} {n : ℕ} {x : Fin n → E} {a : ℝ}

/-- The squared `ℓ_{Pₙ}` distance between two sign-flip functions is `a² d_H(θ, θ')/n`. -/
theorem empSq_tangentMax_signFlip [Nonempty (Fin n)] (ha : 0 ≤ a)
    (hsep : ∀ i j, i ≠ j → a ≤ ‖x i - x j‖ ^ 2) (θ θ' : Fin n → Bool) :
    empSq x (tangentMax x fun i => a * (if θ i then 1 else 0))
        (tangentMax x fun i => a * (if θ' i then 1 else 0)) =
      a ^ 2 * hammingDist θ θ' / n := by
  classical
  simp only [empSq, tangentMax_signFlip_apply ha hsep]
  have : ∀ i, (‖x i‖ ^ 2 - a * (if θ i then 1 else 0) -
      (‖x i‖ ^ 2 - a * (if θ' i then 1 else 0))) ^ 2 = a ^ 2 * (if θ i ≠ θ' i then 1 else 0) := by
    intro i
    cases θ i <;> cases θ' i <;> simp
  simp only [this, ← Finset.mul_sum, Finset.sum_boole, hammingDist]
  ring

/-- **Lemma 4.10, packing form** (Kur, Gao, Guntuboyina and Sen (2024), p. 2808; Supplement,
Section C.5, pp. 28–29). Let `Ω` be convex and `x₁, …, xₙ ∈ E` (`n > 0`) with
`‖xᵢ − x_j‖² ≥ a > 0` for `i ≠ j`. There are at least `exp(n/8)` functions in `C(Ω)`, each
within `ℓ_{Pₙ}`-distance `a` of `‖·‖²`, at pairwise `ℓ_{Pₙ}`-distance at least `a/2`.

The paper perturbs `‖·‖²` by smooth bumps `cos³` supported on the grid cells; here the
perturbations are the tangent-plane maxima `g_θ` of `tangentMax_signFlip_apply`, which need no
smoothness computation and work for every separated design in every real inner product space.
The packing is the Varshamov–Gilbert set (`exists_varshamovGilbert`). -/
theorem exists_separated_convexClass (hΩ : Convex ℝ Ω) (hn : 0 < n) (ha : 0 < a)
    (hsep : ∀ i j, i ≠ j → a ≤ ‖x i - x j‖ ^ 2) :
    ∃ W : Finset (E → ℝ), Real.exp (n / 8) ≤ W.card ∧
      (∀ g ∈ W, g ∈ convexClass Ω ∧ empNorm x g (fun y => ‖y‖ ^ 2) ≤ a) ∧
      ∀ g ∈ W, ∀ h ∈ W, g ≠ h → a / 2 ≤ empNorm x g h := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨C, hCcard, hC⟩ := exists_varshamovGilbert n
  set G : (Fin n → Bool) → E → ℝ := fun θ => tangentMax x fun i => a * (if θ i then 1 else 0)
  have hdist : ∀ θ ∈ C, ∀ θ' ∈ C, θ ≠ θ' → a / 2 ≤ empNorm x (G θ) (G θ') := by
    intro θ hθ θ' hθ' hne
    have h1 := hC θ hθ θ' hθ' hne
    rw [empNorm, empSq_tangentMax_signFlip ha.le hsep]
    rw [show a / 2 = √((a / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hn']
    nlinarith [sq_nonneg a]
  have hinj : Set.InjOn G C := by
    intro θ hθ θ' hθ' hG
    by_contra hne
    have := hdist θ hθ θ' hθ' hne
    rw [hG, empNorm_self] at this
    linarith
  refine ⟨C.image G, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    exact hCcard
  · intro g hg
    obtain ⟨θ, -, rfl⟩ := Finset.mem_image.1 hg
    refine ⟨tangentMax_mem_convexClass hΩ x _, empNorm_le_of_forall_abs_le ha.le fun i => ?_⟩
    simp only [G]
    rw [tangentMax_signFlip_apply ha.le hsep]
    split_ifs <;> simp [abs_of_pos ha, ha.le]
  · intro g hg h hh hgh
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨θ', hθ', rfl⟩ := Finset.mem_image.1 hh
    exact hdist θ hθ θ' hθ' fun h => hgh (h ▸ rfl)

/-- **Lemma 4.10** (Kur, Gao, Guntuboyina and Sen (2024), p. 2808): the metric entropy lower
bound `log N(ε, {g ∈ C(Ω) : ℓ_{Pₙ}(‖·‖², g) ≤ t}, ℓ_{Pₙ}) ≥ n/8` for `t ≥ a` and `ε < a/4`,
in the form: every finite `ε`-net `S` (centres anywhere) of that ball has `log #S ≥ n/8`.
Here `x₁, …, xₙ` (`n > 0`) is any design with `‖xᵢ − x_j‖² ≥ a > 0` for `i ≠ j`; for the grid
design of spacing `δ`, `a = δ²` (`sq_le_norm_sub_of_isGridDesign`), and with `δ ≍ n^{−1/d}`
this is the paper's statement with `c₁ n^{−2/d} < δ²/4`, `t ≥ c₂ n^{−2/d}`. -/
theorem le_log_card_of_net_convexClass (hΩ : Convex ℝ Ω) (hn : 0 < n) (ha : 0 < a)
    (hsep : ∀ i j, i ≠ j → a ≤ ‖x i - x j‖ ^ 2) {t ε : ℝ} (hat : a ≤ t) (hε : ε < a / 4)
    (S : Finset (E → ℝ))
    (hS : ∀ g ∈ convexClass Ω, empNorm x g (fun y => ‖y‖ ^ 2) ≤ t →
      ∃ c ∈ S, empNorm x g c ≤ ε) :
    (n : ℝ) / 8 ≤ Real.log S.card := by
  classical
  obtain ⟨W, hWcard, hWmem, hWsep⟩ := exists_separated_convexClass hΩ hn ha hsep
  choose! c hcS hc using fun g (hg : g ∈ W) => hS g (hWmem g hg).1 ((hWmem g hg).2.trans hat)
  have hle : W.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn c (fun g hg => hcS g hg) fun g hg h hh hgh => ?_
    by_contra hne
    have h1 := hWsep g hg h hh hne
    have h3 : empNorm x (c g) h ≤ ε := by rw [empNorm_comm x (c g) h, hgh]; exact hc h hh
    have h2 := (empNorm_le_add x g (c g) h).trans (add_le_add (hc g hg) h3)
    linarith
  rw [← Real.log_exp ((n : ℝ) / 8)]
  exact Real.log_le_log (Real.exp_pos _) (hWcard.trans (by exact_mod_cast hle))

end Lemma410

/-! ### Lemma 3.2: a piecewise affine approximation of `‖·‖²` -/

section Lemma32

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  [Nonempty ι]

/-- **Approximation by tangent planes**: `0 ≤ ‖y‖² − maxᵢ (tangent plane at pᵢ)(y) ≤ ‖y − pᵢ‖²`
for every `i`. -/
theorem abs_sq_norm_sub_tangentMax_le (p : ι → E) (y : E) (i : ι) :
    |‖y‖ ^ 2 - tangentMax p 0 y| ≤ ‖y - p i‖ ^ 2 := by
  have h1 := tangentMax_le_sq_norm (p := p) (c := 0) (fun _ => le_rfl) y
  have h2 := le_tangentMax p 0 y i
  simp only [Pi.zero_apply, sub_zero] at h2
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- The points `((jₖ − m)/m)ₖ`, `jₖ ∈ {0, …, 2m}`, of the grid `m⁻¹ ℤ^d ∩ [−1, 1]^d`. -/
noncomputable def cubeGridPoint (d m : ℕ) (v : Fin d → Fin (2 * m + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k => (((v k : ℕ) : ℝ) - m) / m

/-- `f̃ₘ`: the maximum of the tangent planes of `‖·‖²` at the `(2m + 1)^d` points of
`cubeGridPoint d m`, a convex piecewise affine function with at most `(2m + 1)^d` affine pieces
(the construction replacing the paper's triangulation in Lemma 3.2). -/
noncomputable def gridTangentMax (d m : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  tangentMax (cubeGridPoint d m) 0

theorem norm_cubeGridPoint_le {d m : ℕ} (hm : 0 < m) (v : Fin d → Fin (2 * m + 1)) :
    ‖cubeGridPoint d m v‖ ≤ √d := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  refine Real.sqrt_le_sqrt ?_
  have : ∀ k, (cubeGridPoint d m v k) ^ 2 ≤ 1 := by
    intro k
    simp only [cubeGridPoint, PiLp.toLp_apply]
    have hv : ((v k : ℕ) : ℝ) ≤ 2 * m := by
      have := (v k).isLt
      have : (v k : ℕ) ≤ 2 * m := by omega
      exact_mod_cast this
    have hv0 : (0 : ℝ) ≤ (v k : ℕ) := Nat.cast_nonneg _
    rw [div_pow, div_le_one (by positivity)]
    nlinarith
  calc ∑ k, (cubeGridPoint d m v k) ^ 2 ≤ ∑ _k : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => this k
    _ = d := by simp

/-- Every point of the closed unit ball is within squared distance `d/(4m²)` of the grid
`cubeGridPoint d m`. -/
theorem exists_sq_norm_sub_cubeGridPoint_le {d m : ℕ} (hm : 0 < m) (y : EuclideanSpace ℝ (Fin d))
    (hy : ‖y‖ ≤ 1) : ∃ v, ‖y - cubeGridPoint d m v‖ ^ 2 ≤ d / (4 * m ^ 2) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hyk : ∀ k, |y k| ≤ 1 := by
    intro k
    have h1 : (y k) ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ k)
    have h2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hu0 : ∀ k, 0 ≤ m * y k + m + 1 / 2 := fun k => by
    nlinarith [(abs_le.1 (hyk k)).1]
  have hlt : ∀ k, ⌊m * y k + m + 1 / 2⌋₊ < 2 * m + 1 := fun k => by
    rw [Nat.floor_lt (hu0 k)]
    push_cast
    nlinarith [(abs_le.1 (hyk k)).2]
  refine ⟨fun k => ⟨⌊m * y k + m + 1 / 2⌋₊, hlt k⟩, ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq]
  have hk : ∀ k, ((y - cubeGridPoint d m fun k => ⟨⌊m * y k + m + 1 / 2⌋₊, hlt k⟩) k) ^ 2 ≤
      1 / (4 * m ^ 2) := by
    intro k
    simp only [cubeGridPoint, PiLp.sub_apply]
    set j : ℝ := ((⌊m * y k + m + 1 / 2⌋₊ : ℕ) : ℝ)
    have h1 : j ≤ m * y k + m + 1 / 2 := Nat.floor_le (hu0 k)
    have h2 : m * y k + m + 1 / 2 < j + 1 := Nat.lt_floor_add_one _
    have e : y k - (j - m) / m = (m * y k + m - j) / m := by field_simp; ring
    rw [e, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (m * y k + m - j) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 4 * m ^ 2)]
  calc ∑ k, _ ≤ ∑ _k : Fin d, 1 / (4 * (m : ℝ) ^ 2) := Finset.sum_le_sum fun k _ => hk k
    _ = d / (4 * m ^ 2) := by simp [div_eq_mul_inv]

/-- **Lemma 3.2, tangent-plane form** (Kur, Gao, Guntuboyina and Sen (2024), p. 2800, Lemma 3.2,
items 3–5; Supplement, Section B.6, p. 22). Let `Ω ⊆ B_d` (the closed unit ball) be convex and
`m ≥ 1`. The function `f̃ₘ = gridTangentMax d m` is convex and affine on each of at most
`k = (2m + 1)^d` pieces (a maximum of `k` affine functions), and
1. `sup_{y ∈ Ω} |‖y‖² − f̃ₘ(y)| ≤ d/(4m²)`, hence `≤ (9d/4) k^{−2/d}` as `2m + 1 ≤ 3m`;
2. `f̃ₘ ∈ C^{1+d}_{2√d}(Ω)`: `|f̃ₘ| ≤ 1 + d` on `Ω` and `f̃ₘ` is `2√d`-Lipschitz.

Deviation: the paper triangulates `Ω` into `m ≤ C_d k` simplices and interpolates `‖·‖²`
linearly at their vertices (convex iff the triangulation is Delaunay, i.e. regular for the lift
`‖·‖²`, which the paper does not argue); here `f̃ₘ` is the maximum of the tangent planes at the
grid points, which is convex by construction (the pieces are the cells
`{y : ‖y − pᵢ‖ ≤ ‖y − p_j‖ ∀ j}`,
cubes of side `1/m` intersected with `Ω`). Items 1–2 of the paper (the simplicial structure)
are not used here, since the entropy bound (48) they feed is a hypothesis
(`HasLocalEntropy`). -/
theorem gridTangentMax_spec {d m : ℕ} (hm : 0 < m) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Convex ℝ Ω) (hΩ1 : Ω ⊆ Metric.closedBall 0 1) :
    gridTangentMax d m ∈ boundedLipschitzConvexClass Ω (1 + d) (2 * √d) ∧
      ∀ y ∈ Ω, |‖y‖ ^ 2 - gridTangentMax d m y| ≤ d / (4 * m ^ 2) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have happrox : ∀ y ∈ Ω, |‖y‖ ^ 2 - gridTangentMax d m y| ≤ d / (4 * m ^ 2) := by
    intro y hy
    have hy1 : ‖y‖ ≤ 1 := by simpa using hΩ1 hy
    obtain ⟨v, hv⟩ := exists_sq_norm_sub_cubeGridPoint_le hm y hy1
    exact (abs_sq_norm_sub_tangentMax_le _ y v).trans hv
  refine ⟨⟨⟨tangentMax_mem_convexClass hΩ _ _, fun y hy => ?_⟩,
    ⟨tangentMax_mem_convexClass hΩ _ _, fun y _ z _ => ?_⟩⟩, happrox⟩
  · have hy1 : ‖y‖ ≤ 1 := by simpa using hΩ1 hy
    have h1 := happrox y hy
    have h2 : d / (4 * (m : ℝ) ^ 2) ≤ d := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h4 : (1 : ℝ) ≤ 4 * m ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) d)]
    have h3 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith [sq_nonneg ‖y‖]
  · exact abs_tangentMax_sub_le _ (norm_cubeGridPoint_le hm) y z

end Lemma32

/-! ### Theorem 3.4 given (48) -/

section Theorem34

/-- **Non-asymptotic analogue of the lower bound of Theorem 3.4 given (48)** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2801,
display (22); Supplement, Section C.3, p. 26). Let `d ≥ 5`, `Ω ⊆ B_d` convex, `x` an enumeration
of the grid `δℤ^d ∩ Ω` (`δ ≠ 0`, `n > 0`), `σ > 0`, `m ≥ 1`, and `est` any least squares
selection over `C(Ω)`. If the local entropy bound (48) holds at `f̃ₘ = gridTangentMax d m` with
a constant `A ≥ 1`, then `f̃ₘ ∈ C^{1+d}_{2√d}(Ω)` and
`E ℓ²_{Pₙ}(f̂, f̃ₘ) ≥ (B²/(8M))² (1 − 4 exp(−n B²/(32 π² σ²)))`, with `ρ = d/(4m²)`,
`B = min(ρ + δ², b)`, `b = δ² σ √(2/π)/(2(ρ + δ²))`, `M = 2 c_{d/2} σ (A/n)^{2/d}`. Hence
`sup_{f ∈ C^{1+d}_{2√d}(Ω)} E_f ℓ²_{Pₙ}(f̂, f)` is at least this bound.

In the paper `k = (2m + 1)^d ≍ √n σ^{−d/4}`, `δ ≍ n^{−1/d}` and (48) holds with
`A = C_d k (c_d log n)^{d+1}`, which turns the bound into
`c_d σ² (k/n)^{4/d} (log n)^{−4(d+1)/d} ≍ σ n^{−2/d} (log n)^{−4(d+1)/d}`, the order of (22).
The bound (48) at `f̃ₘ` (from Theorem 4.11) is not proved and enters as the hypothesis `h48`.
The cells of `f̃ₘ` are the cubes of side `1/m` about the grid points intersected with
`Ω ⊆ [−1, 1]^d` (ties on cell boundaries assigned to one cell), each an intersection of `d`
slabs with `Ω`; so when `Ω` is of the form (14) with `F` slabs,
`f̃ₘ ∈ 𝔆_{(2m+1)^d, d+F}(Ω)` and the paper's (48) covers `h48` (this membership is not
formalized), while for other convex `Ω` the hypothesis `h48` is unverified. The constants
`1 + d`, `2√d` play the role of the paper's `C_d`; the rescaling to an arbitrary `L` in (22) and
the asymptotic bookkeeping are carried out given (48) in `ConvexRegressionLowerRate.lean`
(`ofReal_le_sup_fixedDesignRisk_of_entropy48`), which also gives a strictly positive grid
instance (`n = 2201⁵`, with the crude entropy bound). -/
theorem ofReal_le_fixedDesignRisk_gridTangentMax {d n m : ℕ} (hd : 5 ≤ d) (hm : 0 < m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Convex ℝ Ω) (hΩ1 : Ω ⊆ Metric.closedBall 0 1)
    {δ : ℝ} (hδ : δ ≠ 0) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsGridDesign Ω δ x)
    {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y)) {σ : ℝ} (hσ : 0 < σ) (hn : 0 < n) {A : ℝ}
    (hA : 1 ≤ A)
    (h48 : ∀ t, 0 < t → HasLocalEntropy (convexClass Ω) x (gridTangentMax d m) t t A (d / 2)) :
    gridTangentMax d m ∈ boundedLipschitzConvexClass Ω (1 + d) (2 * √d) ∧
      ENNReal.ofReal
        ((min (d / (4 * m ^ 2) + δ ^ 2) (lowerSlope σ (δ ^ 2) (d / (4 * m ^ 2))) ^ 2 /
            (8 * (2 * entropyRateConst (d / 2) * σ * (A / n) ^ (2 / d : ℝ)))) ^ 2 *
          (1 - 4 * Real.exp (-(n * min (d / (4 * m ^ 2) + δ ^ 2)
            (lowerSlope σ (δ ^ 2) (d / (4 * m ^ 2))) ^ 2 / (32 * π ^ 2 * σ ^ 2)))))
      ≤ fixedDesignRisk x σ est (gridTangentMax d m) := by
  obtain ⟨hmem, happrox⟩ := gridTangentMax_spec hm hΩ hΩ1
  refine ⟨hmem, ofReal_le_fixedDesignRisk_gridDesign hd hΩ hδ hx hlse hσ hn hmem.1.1 ?_ hA h48⟩
  have hxΩ : ∀ i, x i ∈ Ω := fun i => (hx.2 ▸ mem_range_self i : x i ∈ gridSet d δ ∩ Ω).2
  refine empNorm_le_of_forall_abs_le (by positivity) fun i => ?_
  rw [abs_sub_comm]
  exact happrox (x i) (hxΩ i)

end Theorem34

/-! ### Non-vacuity of the lower bounds -/

section Examples

private theorem ofReal_pos_of_three_lt {B M X : ℝ} (hB : B ≠ 0) (hM : M ≠ 0) (hX : 3 < X) :
    0 < ENNReal.ofReal ((B ^ 2 / (8 * M)) ^ 2 * (1 - 4 * Real.exp (-X))) := by
  have he : Real.exp (-X) < 1 / 4 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp X]
  have : B ^ 2 / (8 * M) ≠ 0 := div_ne_zero (pow_ne_zero 2 hB) (by positivity)
  exact ENNReal.ofReal_pos.2 (mul_pos (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 this).symm)
    (by linarith))

private theorem pi_cube_lt : π ^ 3 < 31.3 := by
  have h3 : π ^ 3 < 3.15 ^ 3 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
  linarith [show (3.15 : ℝ) ^ 3 < 31.3 by norm_num]

/-- **A positive instance of the lower bound of Theorem 3.6**
(`ofReal_le_fixedDesignRisk_of_hasLocalEntropy`): the saturated class `ℝⁿ` on `n = 2000`
design points, `f₀ = 0`, `σ = 1`,
`α = 3`, `A = n (1 + log(√n + 2))` (`hasLocalEntropy_of_pos`), `b = √(2/π)`, `t₁ = 1`
(`mul_le_expectedLocalSup_univ`): all hypotheses hold and the conclusion is a strictly
positive lower bound on the risk of the least squares estimator `f̂ = Y`. -/
example : 0 < fixedDesignRisk (id : Fin 2000 → Fin 2000) 1 (fun Y => Y) 0 := by
  have hb : 0 < √(2 / π) := Real.sqrt_pos.2 (by positivity)
  have hb1 : √(2 / π) ≤ 1 := by
    rw [Real.sqrt_le_one]
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have h := ofReal_le_fixedDesignRisk_of_hasLocalEntropy (est := fun Y => Y)
    (F := (univ : Set (Fin 2000 → ℝ))) (x := id) (f₀ := 0) (mem_univ _)
    (fun Y => isLSE_univ_id Y) one_pos (by norm_num) (α := 3) (b := √(2 / π)) (t₁ := 1)
    (A := (2000 : ℕ) * (1 + Real.log (√(2000 : ℕ) + 2)))
    (by
      have : (0 : ℝ) ≤ Real.log (√(2000 : ℕ) + 2) :=
        Real.log_nonneg (by linarith [Real.sqrt_nonneg ((2000 : ℕ) : ℝ)])
      have h1 : (1 : ℝ) ≤ ((2000 : ℕ) : ℝ) := by norm_num
      nlinarith)
    (by norm_num)
    (fun t ht => hasLocalEntropy_of_pos _ _ _ (by norm_num) ht.le le_rfl (by norm_num))
    hb one_pos fun t ht _ => by
      have := mul_le_expectedLocalSup_univ (n := 2000) (by norm_num) zero_le_one ht.le
      linarith
  refine lt_of_lt_of_le (ofReal_pos_of_three_lt ?_ ?_ ?_) h
  · exact (lt_min one_pos hb).ne'
  · have : 0 < entropyRateConst 3 := entropyRateConst_pos (by norm_num)
    have : (0 : ℝ) < (2000 : ℕ) * (1 + Real.log (√(2000 : ℕ) + 2)) / (2000 : ℕ) := by
      have : (0 : ℝ) ≤ Real.log (√(2000 : ℕ) + 2) :=
        Real.log_nonneg (by linarith [Real.sqrt_nonneg ((2000 : ℕ) : ℝ)])
      positivity
    positivity
  · rw [min_eq_right hb1, Real.sq_sqrt (by positivity)]
    have hπ := pi_cube_lt
    have hπ0 := Real.pi_pos
    rw [lt_div_iff₀ (by positivity)]
    have e : ((2000 : ℕ) : ℝ) * (2 / π) = 4000 / π := by push_cast; ring
    rw [e, lt_div_iff₀ hπ0]
    nlinarith

/-- **A positive instance for the convex class** (`ofReal_le_fixedDesignRisk_convexClass_of_sep`,
with (50) proved): the design `xᵢ = eᵢ` (the standard basis of `ℝ^{8000}`, `n = 8000`), which is
`√2`-separated and in convex position, `Ω = ℝ^{8000}`, `f = ‖·‖²` (`ρ = 0`), `σ = 1`, `α = 3`,
`A = n (1 + log(√n + 2))` (`hasLocalEntropy_of_pos`), and the least squares estimator
`sphereInterpolant` (`isLSE_sphereInterpolant`): all hypotheses hold and the conclusion is a
strictly positive lower bound on the risk. Since the least squares estimator interpolates the
data here, its risk is exactly `σ²`; the example shows that the hypotheses are jointly
satisfiable with a positive conclusion, not suboptimality. -/
example : 0 < fixedDesignRisk (EuclideanSpace.basisFun (Fin 8000) ℝ) 1
    (sphereInterpolant (EuclideanSpace.basisFun (Fin 8000) ℝ) 2)
    (fun y : EuclideanSpace ℝ (Fin 8000) => ‖y‖ ^ 2) := by
  set x : Fin 8000 → EuclideanSpace ℝ (Fin 8000) := ⇑(EuclideanSpace.basisFun (Fin 8000) ℝ)
  have hx : Orthonormal ℝ x := (EuclideanSpace.basisFun (Fin 8000) ℝ).orthonormal
  have hsep : ∀ i j, i ≠ j → (2 : ℝ) ≤ ‖x i - x j‖ ^ 2 := fun i j hij =>
    (sq_norm_sub_of_orthonormal hx hij).ge
  have hf : (fun y : EuclideanSpace ℝ (Fin 8000) => ‖y‖ ^ 2) ∈ convexClass univ := by
    exact (convexOn_univ_norm (E := EuclideanSpace ℝ (Fin 8000))).pow
      (fun _ _ => norm_nonneg _) 2
  have hA0 : (0 : ℝ) ≤ Real.log (√(8000 : ℕ) + 2) :=
    Real.log_nonneg (by linarith [Real.sqrt_nonneg ((8000 : ℕ) : ℝ)])
  have h := ofReal_le_fixedDesignRisk_convexClass_of_sep convex_univ
    (isLSE_sphereInterpolant convex_univ (by norm_num) (by norm_num) hx.1 hsep) one_pos
    (by norm_num) (by norm_num) hsep hf (ρ := 0) (by rw [empNorm_self]) (α := 3)
    (A := (8000 : ℕ) * (1 + Real.log (√(8000 : ℕ) + 2)))
    (by have h1 : (1 : ℝ) ≤ ((8000 : ℕ) : ℝ) := by norm_num
        nlinarith)
    (by norm_num) (fun t ht => hasLocalEntropy_of_pos _ _ _ (by norm_num) ht.le le_rfl
      (by norm_num))
  have hb : lowerSlope 1 2 0 = √(2 / π) / 2 := by
    unfold lowerSlope
    ring
  have hb0 : 0 < √(2 / π) := Real.sqrt_pos.2 (by positivity)
  have hb1 : √(2 / π) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hB : min (0 + 2) (lowerSlope 1 2 0) = √(2 / π) / 2 := by
    rw [hb]
    exact min_eq_right (by linarith)
  rw [hB] at h
  refine lt_of_lt_of_le (ofReal_pos_of_three_lt ?_ ?_ ?_) h
  · positivity
  · have : 0 < entropyRateConst 3 := entropyRateConst_pos (by norm_num)
    have : (0 : ℝ) < (8000 : ℕ) * (1 + Real.log (√(8000 : ℕ) + 2)) / (8000 : ℕ) := by
      positivity
    positivity
  · rw [div_pow, Real.sq_sqrt (by positivity)]
    have hπ := pi_cube_lt
    have hπ0 := Real.pi_pos
    rw [lt_div_iff₀ (by positivity)]
    have e : ((8000 : ℕ) : ℝ) * (2 / π / 2 ^ 2) = 4000 / π := by push_cast; ring
    rw [e, lt_div_iff₀ (by positivity)]
    nlinarith

/-- **Non-vacuity of Lemma 4.10** (`le_log_card_of_net_convexClass`): for the orthonormal design
`xᵢ = eᵢ` in `ℝⁿ` (`a = 2`), every `ε`-net with `ε < 1/2` of the `ℓ_{Pₙ}`-ball of radius `2`
about `‖·‖²` in `C(ℝⁿ)` has at least `exp(n/8)` elements. -/
example (n : ℕ) (hn : 0 < n) (S : Finset (EuclideanSpace ℝ (Fin n) → ℝ)) {ε : ℝ}
    (hε : ε < 1 / 2)
    (hS : ∀ g ∈ convexClass (univ : Set (EuclideanSpace ℝ (Fin n))),
      empNorm (EuclideanSpace.basisFun (Fin n) ℝ) g (fun y => ‖y‖ ^ 2) ≤ 2 →
        ∃ c ∈ S, empNorm (EuclideanSpace.basisFun (Fin n) ℝ) g c ≤ ε) :
    (n : ℝ) / 8 ≤ Real.log S.card :=
  le_log_card_of_net_convexClass convex_univ hn two_pos (fun i j hij =>
    (sq_norm_sub_of_orthonormal (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal hij).ge)
    le_rfl (by linarith) S hS

/-- `{0}` with the one-point design `x = 0` is a grid design for every `δ`. -/
theorem isGridDesign_singleton_zero (d : ℕ) (δ : ℝ) :
    IsGridDesign ({0} : Set (EuclideanSpace ℝ (Fin d))) δ (fun _ : Fin 1 => 0) := by
  refine ⟨fun i j _ => Subsingleton.elim i j, ?_⟩
  ext z
  simp only [mem_range, exists_const, mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro rfl
    exact ⟨fun i => ⟨0, by simp⟩, rfl⟩
  · rintro ⟨-, rfl⟩
    rfl

/-- **The hypotheses of the grid forms of Theorems 3.6 and 3.4 are consistent**
(`ofReal_le_fixedDesignRisk_gridTangentMax`): for `d = 5`, `m = 1`, `Ω = {0}` with its one-point
grid design (`δ = 1`), `σ = 1` and the least squares estimator `Y ↦ const Y₀`, every hypothesis
holds, with (48) from `hasLocalEntropy_of_pos` (`A = 1 + log 3`). With one design point the
conclusion is not positive (`n B²/σ² < 1`); the positive instance of the general form is the
`8000`-point orthonormal design above. -/
example : gridTangentMax 5 1 ∈ boundedLipschitzConvexClass ({0} : Set (EuclideanSpace ℝ (Fin 5)))
    (1 + (5 : ℕ)) (2 * √(5 : ℕ)) := by
  have hA : (1 : ℝ) ≤ (1 : ℕ) * (1 + Real.log (√(1 : ℕ) + 2)) := by
    rw [Nat.cast_one, one_mul]
    have : (0 : ℝ) ≤ Real.log (√1 + 2) := Real.log_nonneg (by linarith [Real.sqrt_nonneg 1])
    linarith
  refine (ofReal_le_fixedDesignRisk_gridTangentMax (d := 5) (n := 1) (m := 1) (σ := 1)
    (est := fun Y _ => Y 0) (by norm_num) one_pos (convex_singleton 0)
    (by simp) one_ne_zero (isGridDesign_singleton_zero 5 1) (fun Y => ⟨?_, ?_⟩) one_pos one_pos
    hA fun t ht => hasLocalEntropy_of_pos _ _ _ one_pos ht.le le_rfl (by norm_num)).1
  · exact convexOn_const _ (convex_singleton 0)
  · intro g _
    have : sumSq (fun _ : Fin 1 => (0 : EuclideanSpace ℝ (Fin 5))) Y (fun _ => Y 0) = 0 := by
      simp [sumSq]
    rw [this]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _

end Examples

end EmpiricalProcess.ConvexRegression
