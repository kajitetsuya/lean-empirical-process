/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.BootstrapAlmostSure
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Thin convex sets lie in thin slabs; first cases of Propositions 3.2 and 4.2 of [CCK17]

Continuation of `EmpiricalProcess.GaussianApproximation.BootstrapAlmostSure` (the reductions of the
proof of Proposition 3.2, its second case, and the assembly step of Lemma D.1). Sources:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.
* [Bar] A. Barvinok (2014), Thrifty approximations of convex bodies by polytopes, *Int. Math.
  Res. Not. IMRN* 2014(16), 4341–4356 ([CCK17]'s reference [4]); checked against the preprint
  arXiv:1206.3993v2.

Locators checked in [CCK17]: Definition 3.1 (sparse representation, main
components), p. 2316; Proposition 3.2 and (M.1''), p. 2317; Proposition 4.2, p. 2321;
Lemma A.2, p. 2324; proof of Proposition 3.2: truncation, (34), statement of Lemma D.1 and
Step 1, pp. 2335–2337; Step 2 (first case: Lemma A.2 and [CCK17]'s reference [24], Theorem 1.3),
pp. 2337–2338; proof of Lemma D.1 and (37), pp. 2338–2339; proof of Proposition 4.2,
pp. 2345–2347. [Bar], Corollary 1.5(2), p. 4 of the preprint.

## Main results

1. **A width–inradius inequality** (`exists_slab_of_forall_not_ball_subset`): a bounded convex
   `K ⊆ ℝ^ι`, `card ι = s ≥ 1`, containing no closed Euclidean ball of radius `r > 0` lies in a
   slab `c ≤ uᵀz ≤ c + 8sr` with `‖u‖₂ = 1`. Elementary proof by a near-maximal simplex,
   Cramer's rule and the adjugate (`exists_slab_of_det`), with the degenerate case of a
   hyperplane (`exists_hyperplane_of_det_eq_zero`). The constant `8s` is not sharp (Steinhagen's
   inequality gives order `√s`); only its dependence on `s` alone matters here. For a set
   depending only on the coordinates in `J` (`IsCylinder J K`), the normal `u` is supported in
   `J` (`exists_sparse_slab_of_forall_not_ball_subset`, `exists_sparse_slab_of_subset`).
2. **[CCK17], proof of Proposition 3.2, Step 2, first case**
   (`sparseConvex_noBall_sub_le_of_expMoment`, `_of_polyMoment`, paper form
   `sparseConvex_noBall_sub_le_of_expMoment_inv`): if a component `K = A_q` of a sparse
   representation contains no Euclidean ball of radius `ε`, then for every bounded `A ⊆ K`,
   `|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C s D_n^{(1)} + (8sε/√b)(√(2 log 2) + 2)` (plus `D_{n,q}^{(2)}`
   under (E.2), with factor `s²`); with `ε = 1/n` this is `C(b, s) D_n^{(1)}`, the bound (12).
3. **[CCK17], proof of Proposition 4.2, first case** (`multiplierBootstrap_noBall_of_expMoment`,
   `_of_polyMoment`): on the event of Proposition 4.1 (probability `≥ 1 − α`), uniformly over such
   `A`, `|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ C D_n^{(1)}(α) + (8sε/√b)(√(2 log 2) + 2)` (plus
   `D_{n,q}^{(2)}(α)` under (E.2)).
4. **[CCK17], Lemma D.1, existence of the component approximations** (`exists_component_approx`)
   from two literature inputs, `BarvinokApprox` ([Bar], Corollary 1.5(2)) and
   `PolytopeFacetCount` (facet description of a full-dimensional polytope with at most
   `card(V)^d` facets, the count (37)): for a convex component depending on the coordinates in
   `J` (`card J = s`) whose base is a convex body with `−C ⊆ μC`, a polytope with
   `m ≤ (γ √((μ + 1)/ε) log(1/ε))^{s²}` unit normals supported in `J` and
   `{v w ≤ c} ⊆ A_q ⊆ (1 + ε){v w ≤ c}`. This is the hypothesis `happrox` of
   `HighDimFacetBootstrap.polySet_stackMat_subset_iInter_subset`.
5. **Second case of Step 2 under (E.2)** (`sparsePolytope_thin_sub_le_of_polyMoment`), the companion
   of `HighDimFacetBootstrap.sparsePolytope_thin_sub_le_of_expMoment`.
6. **Non-vacuity**: Rademacher `Xᵢ` against Gaussian `Yᵢ`, `Wᵢ` with the thin slab
   `{|z_{j₀}| ≤ ε/4}` (`thinCoordSlab_facts`: convex, depends on one coordinate, contains no
   ball of radius `ε`) and `A` its intersection with the unit cube:
   `radGaussCopy_sparseConvex_noBall_of_expMoment`, `_of_polyMoment`,
   `radGaussCopy_multiplierBootstrap_noBall_of_expMoment`, `_of_polyMoment`; for
   `exists_component_approx`, the cube cylinder (`cubeCylinder_component_facts`).

## Route and deviations

* **First cases without Lemma A.2 or a Berry–Esseen bound.** [CCK17] bound
  `P(S^Y ∈ A_q) ≤ Cε` by Lemma A.2 (Nazarov's bound `γ_A(Q^{h₁} \ Q^{−h₂}) ≤
  C(h₁ + h₂)‖A‖_{HS}^{1/2}` for convex `Q`) and `|P(S^X ∈ A_q) − P(S^Y ∈ A_q)|` by a
  Berry–Esseen theorem for convex sets in dimension `s` ([CCK17]'s reference [24], Theorem 1.3);
  for Proposition 4.2 they use Lemma A.2 for the conditional Gaussian law. Here the thin
  component is put inside a thin `s`-sparse slab (item 1), a two-facet polytope with empty
  shrinkage, so the existing polytope results apply: Step 1 / Proposition 4.1 for the slab and
  Lemma A.1 (Nazarov's inequality for polytopes, proved in the library) for its boundary layer.
  No literature hypothesis is needed for items 2 and 3.
* **(M.1'')** ([CCK17]: `n⁻¹ ∑ᵢ E (vᵀXᵢ)² ≥ b` for unit `v` with `‖v‖₀ ≤ s`) is assumed in that
  form (unit vectors with at most `s` nonzero entries).
* **Boundedness.** `A` is assumed bounded (`|zⱼ| ≤ R`), which is [CCK17]'s reduction (34)
  (`HighDimFacetBootstrap.abs_sub_le_cube_of_expMoment`); `R` does not enter the bounds.
* **Sparse representation.** Only the component `K = A_q` without a ball enters: it is convex,
  depends only on its main components `J` (`card J ≤ s`) and need not be Borel; `A ⊆ K`.
* **Constants** are the library's own: `simpleConvexConstExp 0 b 1`, `simpleConvexConstPoly 0 b 1 q`
  (Step 1 for a two-facet polytope, `d = 1`), `bootSimpleConvexConstExp 0 b 1 s`,
  `bootSimpleConvexConstPoly 0 b 1 s q`, and `8s`.
* **(E.2).** The CLT forms need `q ≥ 3` (as `HighDimCLTConvex.sparsePolytope_sub_le_of_polyMoment`);
  the bootstrap form assumes `q ≥ 2` (square integrability; for `q < 2` the bound (15) is trivial).
* **An error in Step 1 of [CCK17]'s proof of Proposition 3.2 (p. 2336).** Lemma D.1 itself
  assumes `−A_q ⊆ μA_q`. Step 1 applies it to the components `B_q = A_q − w_A` and claims
  `−B_q ⊆ μB_q` with `μ = 2p^{1/2}R/ε`; this holds for `B` (bounded, containing the `ε`-ball)
  but fails for unbounded components (for instance a half-space component `{w₁ ≤ 1}` of a
  bounded `A`), and Barvinok's corollary applies only to convex bodies (compact). The repair is
  to intersect each component with the cube on its main components, which leaves `A` unchanged
  under (34); `exists_component_approx` assumes a compact base. The second case of Step 2
  (p. 2337) and the proof of Proposition 4.2 (p. 2347), which apply Lemma D.1 to the components
  in the same way, need the same repair.

## Not formalized

* `BarvinokApprox` is not proved (Mathlib has no theory of polytope approximation).
  Propositions 3.2 and 4.2 over `A^{sp}(s)` no longer depend on it: they are proved without it
  in `EmpiricalProcess.GaussianApproximation.SparseGrid`.
  `PolytopeFacetCount` is proved in `EmpiricalProcess.GaussianApproximation.SparseFacets`
  (`polytopeFacetCount`), which also restates the main results with it discharged. The
  assembled Propositions 3.2 ((12), (13)) and 4.2 ((14)) over all of `A^{sp}(s)` are in
  `EmpiricalProcess.GaussianApproximation.SparseAssembly`;
  Proposition 4.2, (15) (case (E.2)), over all of `A^{sp}(s)` is in
  `EmpiricalProcess.GaussianApproximation.SparseBootstrap`.
* (E.2) with `q < 3` in the CLT forms here; for every `q ≥ 2` they are
  `HighDimCLTConvexTrunc.sparsePolytope_thin_sub_le_of_polyMoment_of_two_le` and
  `HighDimCLTConvexTrunc.sparseConvex_noBall_sub_le_of_polyMoment_of_two_le`.
-/

namespace EmpiricalProcess
namespace HighDimSparseThin

open Matrix Finset

/-! ### Geometry: a convex set without a ball of radius `r` lies in a slab of width `8sr` -/

section Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The closed Euclidean ball `{z : ∑ⱼ (zⱼ − yⱼ)² ≤ r²}` (the sup norm is the default norm on
`ι → ℝ`). -/
def euclidBall (y : ι → ℝ) (r : ℝ) : Set (ι → ℝ) := {z | ∑ j, (z j - y j) ^ 2 ≤ r ^ 2}

/-- The edge matrix of the points `x₀` and `xᵢ`, `i ∈ ι`: its `i`-th column is `xᵢ − x₀`. -/
def edgeMat (x₀ : ι → ℝ) (x : ι → ι → ℝ) : Matrix ι ι ℝ := Matrix.of fun j i => x i j - x₀ j

omit [Fintype ι] in
lemma updateCol_edgeMat (x₀ : ι → ℝ) (x : ι → ι → ℝ) (i : ι) (y : ι → ℝ) :
    (edgeMat x₀ x).updateCol i (y - x₀) = edgeMat x₀ (Function.update x i y) := by
  ext j k
  by_cases h : k = i
  · subst h; simp [edgeMat]
  · simp [edgeMat, h]

omit [DecidableEq ι] in
lemma abs_sum_mul_le_sqrt (a b : ι → ℝ) :
    |∑ j, a j * b j| ≤ √(∑ j, a j ^ 2) * √(∑ j, b j ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- **The non-degenerate case.** If `x₀, xᵢ ∈ K` span a simplex whose edge determinant `Δ`
satisfies `|det| ≤ S < 2|Δ|` for every simplex obtained by replacing one `xᵢ` by a point of `K`,
and `K` contains no Euclidean ball of radius `r`, then `K` lies in a slab of width
`8 card(ι) r`. -/
lemma exists_slab_of_det [Nonempty ι] {K : Set (ι → ℝ)} (hK : Convex ℝ K) {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ K) {x : ι → ι → ℝ} (hx : ∀ i, x i ∈ K) {S : ℝ}
    (hS : ∀ y ∈ K, ∀ i, |(edgeMat x₀ (Function.update x i y)).det| ≤ S)
    (hΔ : S < 2 * |(edgeMat x₀ x).det|) {r : ℝ} (hr : 0 < r)
    (hball : ∀ y, ¬ euclidBall y r ⊆ K) :
    ∃ u : ι → ℝ, ∑ j, u j ^ 2 = 1 ∧ ∃ c, ∀ z ∈ K,
      c ≤ u ⬝ᵥ z ∧ u ⬝ᵥ z ≤ c + 8 * Fintype.card ι * r := by
  set M := edgeMat x₀ x with hM
  set Δ := M.det with hΔdef
  set g := M.adjugate with hg
  have hSΔ : |Δ| ≤ S := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := hS (x i) (hx i) i
    rwa [Function.update_eq_self] at this
  have hΔ0 : 0 < |Δ| := by linarith
  have hΔne : Δ ≠ 0 := abs_pos.1 hΔ0
  have key1 : ∀ b, M *ᵥ (g *ᵥ b) = Δ • b := fun b => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key2 : ∀ b, g *ᵥ (M *ᵥ b) = Δ • b := fun b => by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key3 : ∀ y i, (g *ᵥ (y - x₀)) i = (edgeMat x₀ (Function.update x i y)).det := by
    intro y i
    rw [hg, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, updateCol_edgeMat]
  set α : ι → ℝ := fun i => √(∑ j, g i j ^ 2) with hα
  have hα0 : ∀ i, 0 ≤ α i := fun i => Real.sqrt_nonneg _
  have hdot : ∀ b i, |(g *ᵥ b) i| ≤ α i * √(∑ j, b j ^ 2) := fun b i => by
    simpa [Matrix.mulVec, dotProduct] using abs_sum_mul_le_sqrt (g i) b
  set A := ∑ i, α i with hA
  have hApos : 0 < A := by
    by_contra hle
    have hall : ∀ i, α i = 0 := fun i => by
      have h1 := Finset.single_le_sum (f := α) (fun i _ => hα0 i) (Finset.mem_univ i)
      linarith [hα0 i]
    have hg0 : g = 0 := by
      ext i j
      have h1 : ∑ j, g i j ^ 2 = 0 := by
        have := hall i
        simp only [hα, Real.sqrt_eq_zero'] at this
        exact le_antisymm this (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (g i j))).1 h1 j
        (Finset.mem_univ j)
      simpa using h2
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := congrFun (key1 (Pi.single i 1)) i
    rw [hg0, Matrix.zero_mulVec, Matrix.mulVec_zero] at this
    simp at this
    exact hΔne this.symm
  -- the ball
  set ρ := |Δ| / (2 * A) with hρ
  have hρ0 : 0 < ρ := by positivity
  set μ : ι → ℝ := fun i => α i / (2 * A) with hμ
  set yc : ι → ℝ := x₀ + M *ᵥ μ with hyc
  have hρr : ρ < r := by
    by_contra hle
    push Not at hle
    refine hball yc fun z hz => ?_
    have hz' : ∑ j, (z j - yc j) ^ 2 ≤ ρ ^ 2 :=
      hz.trans (pow_le_pow_left₀ hr.le hle 2)
    have hsq : √(∑ j, (z - yc) j ^ 2) ≤ ρ := by
      rw [Real.sqrt_le_left hρ0.le]
      simpa using hz'
    set lam : ι → ℝ := Δ⁻¹ • (g *ᵥ (z - x₀)) with hlam
    have hzx : z - x₀ = M *ᵥ μ + (z - yc) := by
      rw [hyc]; abel
    have hlam' : ∀ i, lam i = μ i + Δ⁻¹ * (g *ᵥ (z - yc)) i := fun i => by
      simp only [hlam, hzx, Matrix.mulVec_add, key2, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, mul_add]
      rw [← mul_assoc, inv_mul_cancel₀ hΔne, one_mul]
    have hdev : ∀ i, |Δ⁻¹ * (g *ᵥ (z - yc)) i| ≤ μ i := fun i => by
      rw [abs_mul, abs_inv]
      have h1 := hdot (z - yc) i
      calc |Δ|⁻¹ * |(g *ᵥ (z - yc)) i| ≤ |Δ|⁻¹ * (α i * ρ) := by
            gcongr
            exact h1.trans (mul_le_mul_of_nonneg_left hsq (hα0 i))
        _ = μ i := by
            simp only [hμ, hρ]
            field_simp
    have hlam0 : ∀ i, 0 ≤ lam i := fun i => by
      rw [hlam' i]; linarith [neg_abs_le (Δ⁻¹ * (g *ᵥ (z - yc)) i), hdev i]
    have hlam2 : ∀ i, lam i ≤ 2 * μ i := fun i => by
      rw [hlam' i]; linarith [le_abs_self (Δ⁻¹ * (g *ᵥ (z - yc)) i), hdev i]
    have hsum : ∑ i, lam i ≤ 1 := by
      calc ∑ i, lam i ≤ ∑ i, 2 * μ i := Finset.sum_le_sum fun i _ => hlam2 i
        _ = 1 := by
          simp only [hμ, ← Finset.mul_sum, ← Finset.sum_div, ← hA]
          field_simp
    have hMlam : M *ᵥ lam = z - x₀ := by
      rw [hlam, Matrix.mulVec_smul, key1, smul_smul, inv_mul_cancel₀ hΔne, one_smul]
    -- `z` is a convex combination of `x₀` and the `xᵢ`
    have hw0 : ∀ o ∈ (Finset.univ : Finset (Option ι)),
        0 ≤ (o.elim (1 - ∑ i, lam i) lam : ℝ) := by
      intro o _
      cases o with
      | none => simp only [Option.elim]; linarith
      | some i => exact hlam0 i
    have hw1 : ∑ o : Option ι, (o.elim (1 - ∑ i, lam i) lam : ℝ) = 1 := by
      rw [Fintype.sum_option]; simp
    have hmem := hK.sum_mem hw0 hw1 (z := fun o => o.elim x₀ x) (fun o _ => by
      cases o with
      | none => exact hx₀
      | some i => exact hx i)
    convert hmem using 1
    funext j
    rw [Fintype.sum_option]
    simp only [Option.elim, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    have hj := congrFun hMlam j
    simp only [Matrix.mulVec, dotProduct, hM, edgeMat, Matrix.of_apply, Pi.sub_apply] at hj
    have e : ∑ i, lam i * x i j = ∑ i, (x i j - x₀ j) * lam i + (∑ i, lam i) * x₀ j := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hj]
    ring
  -- the slab
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ α Finset.univ_nonempty
  have hAk : A ≤ Fintype.card ι * α k := by
    have := Finset.sum_le_card_nsmul Finset.univ α (α k) fun i _ => hk i (Finset.mem_univ i)
    simpa [Finset.card_univ, nsmul_eq_mul] using this
  have hΔlt : |Δ| < 2 * Fintype.card ι * r * α k := by
    have h1 : |Δ| = 2 * A * ρ := by rw [hρ]; field_simp
    rw [h1]
    have := mul_lt_mul_of_pos_left hρr (by positivity : (0 : ℝ) < 2 * A)
    nlinarith [hr.le]
  have hαk : 0 < α k := by
    by_contra h
    push Not at h
    have : 2 * Fintype.card ι * r * α k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  refine ⟨fun j => g k j / α k, ?_, (fun j => g k j / α k) ⬝ᵥ x₀ - 2 * |Δ| / α k,
    fun z hz => ?_⟩
  · simp only [div_pow, ← Finset.sum_div]
    rw [div_eq_one_iff_eq (by positivity), hα]
    exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  · have hdiff : (fun j => g k j / α k) ⬝ᵥ z - (fun j => g k j / α k) ⬝ᵥ x₀
        = (g *ᵥ (z - x₀)) k / α k := by
      rw [← dotProduct_sub]
      simp only [dotProduct, Matrix.mulVec, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hb : |(g *ᵥ (z - x₀)) k| < 2 * |Δ| := by
      rw [key3]; exact (hS z hz k).trans_lt hΔ
    have hb' : |(g *ᵥ (z - x₀)) k / α k| < 2 * |Δ| / α k := by
      rw [abs_div, abs_of_pos hαk]; exact div_lt_div_of_pos_right hb hαk
    have hw : 4 * |Δ| / α k ≤ 8 * Fintype.card ι * r := by
      rw [div_le_iff₀ hαk]; nlinarith
    constructor
    · linarith [neg_abs_le ((g *ᵥ (z - x₀)) k / α k)]
    · have : 2 * |Δ| / α k + 2 * |Δ| / α k = 4 * |Δ| / α k := by ring
      linarith [le_abs_self ((g *ᵥ (z - x₀)) k / α k)]

/-- **The degenerate case.** If every edge determinant `det(x₁ − x₀, …, x_s − x₀)` with
`xᵢ ∈ K` vanishes, then `K` lies in a hyperplane through `x₀`. -/
lemma exists_hyperplane_of_det_eq_zero [Nonempty ι] {K : Set (ι → ℝ)} {x₀ : ι → ℝ}
    (hdet : ∀ x : ι → ι → ℝ, (∀ i, x i ∈ K) → (edgeMat x₀ x).det = 0) :
    ∃ u : ι → ℝ, ∑ j, u j ^ 2 = 1 ∧ ∀ z ∈ K, u ⬝ᵥ z = u ⬝ᵥ x₀ := by
  set V := Submodule.span ℝ ((fun z => z - x₀) '' K) with hV
  have hVtop : V ≠ ⊤ := by
    intro htop
    obtain ⟨b, hbt, hspan, hli⟩ := exists_linearIndependent ℝ ((fun z => z - x₀) '' K)
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : b → ι → ℝ)) := by
      rw [Subtype.range_coe, hspan, ← hV, htop]
    let Bs := Module.Basis.mk hli hsp
    have : Finite b := Module.Finite.finite_basis Bs
    let _ : Fintype b := Fintype.ofFinite b
    have hcard : Fintype.card ι = Fintype.card b := by
      rw [← Module.finrank_eq_card_basis Bs, Module.finrank_fintype_fun_eq_card]
    let e : ι ≃ b := Fintype.equivOfCardEq hcard
    have hmem : ∀ i, ∃ z ∈ K, z - x₀ = (e i : ι → ℝ) := fun i => hbt (e i).2
    choose x hxK hxe using hmem
    have hcol : (edgeMat x₀ x).col = fun i => (e i : ι → ℝ) := by
      funext i j
      simp [Matrix.col, edgeMat, ← hxe i]
    have hli' : LinearIndependent ℝ (edgeMat x₀ x).col := by
      rw [hcol]; exact hli.comp e e.injective
    have hu := Matrix.linearIndependent_col_iff_isUnit.1 hli'
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero (hdet x hxK)
  obtain ⟨f, hf0, hfV⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hVtop)
    inferInstance
  set w : ι → ℝ := fun i => f fun j => if i = j then 1 else 0 with hw
  have hfw : ∀ z, f z = w ⬝ᵥ z := fun z => by
    rw [LinearMap.pi_apply_eq_sum_univ f z, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  have hwne : w ≠ 0 := by
    intro h
    exact hf0 (LinearMap.ext fun z => by rw [hfw, h, zero_dotProduct]; rfl)
  have hpos : 0 < ∑ j, w j ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hwne
    exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj)))
      (Finset.single_le_sum (f := fun j => w j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  set ν := √(∑ j, w j ^ 2) with hν
  have hν0 : 0 < ν := Real.sqrt_pos.2 hpos
  refine ⟨fun j => w j / ν, ?_, fun z hz => ?_⟩
  · simp only [div_pow, ← Finset.sum_div]
    rw [div_eq_one_iff_eq (by positivity), hν, Real.sq_sqrt hpos.le]
  · have hzV : z - x₀ ∈ V := Submodule.subset_span ⟨z, hz, rfl⟩
    have h0 : f (z - x₀) = 0 := by
      have : f (z - x₀) ∈ V.map f := Submodule.mem_map_of_mem hzV
      rw [hfV] at this
      exact (Submodule.mem_bot ℝ).1 this
    rw [hfw, dotProduct_sub] at h0
    have e1 : ∀ y, (fun j => w j / ν) ⬝ᵥ y = (w ⬝ᵥ y) / ν := fun y => by
      simp only [dotProduct, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e1]
    congr 1
    linarith

/-- **A bounded convex set without a Euclidean ball of radius `r` lies in a slab of width
`8 s r`**, `s = card ι` (a Steinhagen-type width–inradius inequality, with a non-sharp
constant). If `K ⊆ ℝ^ι` is convex and bounded and contains no closed Euclidean ball of radius
`r > 0`, then there are a unit vector `u` and `c` with `c ≤ uᵀz ≤ c + 8sr` for all `z ∈ K`.

Proof: take points `x₀, xᵢ ∈ K` whose edge determinant `Δ` is at least half the supremum `S`
of such determinants. Cramer's rule writes every `z` in barycentric coordinates `λ(z)`, with
`|λᵢ(z)| ≤ S/|Δ| < 2` on `K`; with `αᵢ` the Euclidean norm of the gradient of `Δλᵢ` (a row of
the adjugate), the ball of radius `|Δ|/(2∑ᵢ αᵢ)` around the point with coordinates
`αᵢ/(2∑ αᵢ)` lies in the simplex, hence in `K`; so `|Δ| < 2r ∑ᵢ αᵢ ≤ 2srαₖ` for the largest
`αₖ`, and `K` lies in the slab `|λₖ| < 2`, of width `4|Δ|/αₖ < 8sr`. If all determinants vanish,
`K` lies in a hyperplane. -/
theorem exists_slab_of_forall_not_ball_subset [Nonempty ι] {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    {R : ℝ} (hR : ∀ z ∈ K, ∀ j, |z j| ≤ R) {r : ℝ} (hr : 0 < r)
    (hball : ∀ y, ¬ euclidBall y r ⊆ K) :
    ∃ u : ι → ℝ, ∑ j, u j ^ 2 = 1 ∧ ∃ c, ∀ z ∈ K,
      c ≤ u ⬝ᵥ z ∧ u ⬝ᵥ z ≤ c + 8 * Fintype.card ι * r := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨Pi.single i 1, by simp [Pi.single_apply], 0, fun z hz => hz.elim⟩
  by_cases hdeg : ∀ y₀ ∈ K, ∀ x : ι → ι → ℝ, (∀ i, x i ∈ K) → (edgeMat y₀ x).det = 0
  · obtain ⟨u, hu, hK'⟩ := exists_hyperplane_of_det_eq_zero (hdeg x₀ hx₀)
    refine ⟨u, hu, u ⬝ᵥ x₀, fun z hz => ?_⟩
    rw [hK' z hz]
    exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
  push Not at hdeg
  obtain ⟨y₀, hy₀, x, hx, hne⟩ := hdeg
  set T : Set ℝ := {t | ∃ y ∈ K, ∃ x' : ι → ι → ℝ, (∀ i, x' i ∈ K) ∧
    t = |(edgeMat y x').det|} with hT
  have hbdd : BddAbove T := by
    refine ⟨(Fintype.card ι).factorial • (2 * R) ^ Fintype.card ι, ?_⟩
    rintro t ⟨y, hy, x', hx', rfl⟩
    refine Matrix.det_le (abv := AbsoluteValue.abs) fun j i => ?_
    simp only [edgeMat, Matrix.of_apply, AbsoluteValue.abs_apply]
    have h1 := hR _ (hx' i) j
    have h2 := hR _ hy j
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hmemT : |(edgeMat y₀ x).det| ∈ T := ⟨y₀, hy₀, x, hx, rfl⟩
  set S := sSup T with hS
  have hpos : 0 < S := lt_of_lt_of_le (abs_pos.2 hne) (le_csSup hbdd hmemT)
  obtain ⟨t, ⟨y₁, hy₁, x₁, hx₁, rfl⟩, ht⟩ :=
    exists_lt_of_lt_csSup ⟨_, hmemT⟩ (show S / 2 < S by linarith)
  refine exists_slab_of_det hK hy₁ hx₁ (S := S) (fun y hy i => le_csSup hbdd
    ⟨y₁, hy₁, Function.update x₁ i y, fun i' => ?_, rfl⟩) (by linarith) hr hball
  by_cases h : i' = i
  · subst h; simpa using hy
  · rw [Function.update_of_ne h]; exact hx₁ i'

end Geometry

/-! ### Sets depending on few coordinates -/

section Cylinder

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `K ⊆ ℝ^κ` depends only on the coordinates in `J`: membership is decided by `(zⱼ)_{j ∈ J}`.
In [CCK17], Definition 3.1, p. 2316, the components `A_q` of a sparse representation have this
property with `J` the set of main components, `card J ≤ s`. -/
def IsCylinder (J : Finset κ) (K : Set (κ → ℝ)) : Prop :=
  ∀ x ∈ K, ∀ z : κ → ℝ, (∀ j ∈ J, z j = x j) → z ∈ K

lemma sum_dite_mem_eq (J : Finset κ) (f : J → ℝ) :
    ∑ j, (if h : j ∈ J then f ⟨j, h⟩ else 0) = ∑ j : J, f j := by
  calc ∑ j, (if h : j ∈ J then f ⟨j, h⟩ else 0)
      = ∑ j ∈ J, (if h : j ∈ J then f ⟨j, h⟩ else 0) :=
        (Finset.sum_subset (Finset.subset_univ J) fun j _ hj => by simp [hj]).symm
    _ = ∑ j ∈ J.attach, (if h : (j : κ) ∈ J then f ⟨j, h⟩ else 0) :=
        (Finset.sum_attach J _).symm
    _ = ∑ j : J, f j := by
        rw [← Finset.attach_eq_univ]
        exact Finset.sum_congr rfl fun j _ => by simp

/-- **A thin convex set depending on few coordinates lies in a thin sparse slab.** Let
`K ⊆ ℝ^κ` be convex, depend only on the coordinates in a nonempty `J`, be bounded in those
coordinates, and contain no closed Euclidean ball of radius `r > 0`. Then there are a unit
vector `u` supported in `J` and `c` with `c ≤ uᵀz ≤ c + 8 card(J) r` for all `z ∈ K`. -/
theorem exists_sparse_slab_of_forall_not_ball_subset {K : Set (κ → ℝ)} (hK : Convex ℝ K)
    {J : Finset κ} (hJ : J.Nonempty) (hcyl : IsCylinder J K) {R : ℝ}
    (hR : ∀ z ∈ K, ∀ j ∈ J, |z j| ≤ R) {r : ℝ} (hr : 0 < r)
    (hball : ∀ y, ¬ euclidBall y r ⊆ K) :
    ∃ u : κ → ℝ, (∀ j, j ∉ J → u j = 0) ∧ ∑ j, u j ^ 2 = 1 ∧ ∃ c, ∀ z ∈ K,
      c ≤ u ⬝ᵥ z ∧ u ⬝ᵥ z ≤ c + 8 * J.card * r := by
  have : Nonempty J := hJ.coe_sort
  let res : (κ → ℝ) →ₗ[ℝ] (J → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  have hres : ∀ z j, res z j = z j := fun _ _ => rfl
  set K' := res '' K with hK'
  have hcK' : Convex ℝ K' := hK.linear_image res
  have hRK' : ∀ z ∈ K', ∀ j, |z j| ≤ R := by
    rintro _ ⟨z, hz, rfl⟩ j
    exact hR z hz j j.2
  have hball' : ∀ y, ¬ euclidBall y r ⊆ K' := by
    intro y hy
    refine hball (fun j => if h : j ∈ J then y ⟨j, h⟩ else 0) fun z hz => ?_
    have hz' : res z ∈ euclidBall y r := by
      simp only [euclidBall, Set.mem_ofPred_eq, hres] at hz ⊢
      refine le_trans ?_ hz
      rw [← sum_dite_mem_eq J (fun j => (z j - y j) ^ 2)]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : j ∈ J
      · simp [h]
      · simp only [h, dite_false]; positivity
    obtain ⟨x, hx, hxz⟩ := hy hz'
    exact hcyl x hx z fun j hj => (congrFun hxz ⟨j, hj⟩).symm
  obtain ⟨u', hu', c, hc⟩ := exists_slab_of_forall_not_ball_subset hcK' hRK' hr hball'
  have hdot : ∀ z : κ → ℝ, (fun j => if h : j ∈ J then u' ⟨j, h⟩ else 0) ⬝ᵥ z = u' ⬝ᵥ res z :=
    fun z => by
      simp only [dotProduct, hres]
      rw [← sum_dite_mem_eq J (fun j => u' j * z j)]
      exact Finset.sum_congr rfl fun j _ => by by_cases h : j ∈ J <;> simp [h]
  refine ⟨fun j => if h : j ∈ J then u' ⟨j, h⟩ else 0, fun j hj => by simp [hj], ?_, c,
    fun z hz => ?_⟩
  · rw [← hu', ← sum_dite_mem_eq J (fun j => u' j ^ 2)]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : j ∈ J <;> simp [h]
  · rw [hdot]
    have := hc (res z) ⟨z, hz, rfl⟩
    rwa [Fintype.card_coe] at this

end Cylinder

/-! ### The sparse slab as a two-facet polytope -/

section Slab

open MeasureTheory ProbabilityTheory Set HighDimCLTConvex

variable {p : ℕ}

/-- The two-facet matrix with rows `u` and `−u`: `{v w ≤ (c + w₀, −c)}` is the slab
`c ≤ uᵀw ≤ c + w₀`. -/
def sparseSlabMat (u : Fin p → ℝ) : Matrix (Fin 2) (Fin p) ℝ := Matrix.of ![u, -u]

lemma sparseSlabMat_mulVec (u z : Fin p → ℝ) (k : Fin 2) :
    (sparseSlabMat u *ᵥ z) k = (if k = 0 then 1 else -1) * (u ⬝ᵥ z) := by
  fin_cases k <;> simp [sparseSlabMat, Matrix.mulVec, dotProduct]

lemma sq_sparseSlabMat_mulVec (u z : Fin p → ℝ) (k : Fin 2) :
    (sparseSlabMat u *ᵥ z) k ^ 2 = (u ⬝ᵥ z) ^ 2 := by
  rw [sparseSlabMat_mulVec]; split_ifs <;> ring

/-- The facts about the slab used below: (S) for its two rows, and the slab with its empty
`w₀`-shrinkage. -/
lemma sparseSlab_facts {u : Fin p → ℝ} {J : Finset (Fin p)} (hu0 : ∀ j, j ∉ J → u j = 0)
    (hu1 : ∑ j, u j ^ 2 = 1) {s : ℕ} (hJs : J.card ≤ s) (c : ℝ) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    (Finset.univ.filter fun j => u j ≠ 0).card ≤ s ∧
      (∀ k, (rowSupp (sparseSlabMat u) k).card ≤ s) ∧ (∀ k j, |sparseSlabMat u k j| ≤ 1) ∧
      {z | c ≤ u ⬝ᵥ z ∧ u ⬝ᵥ z ≤ c + w₀} ⊆ polySet (sparseSlabMat u) ![c + w₀, -c] ∧
      polySet (sparseSlabMat u) (fun k => ![c + w₀, -c] k - w₀) = ∅ := by
  have hsub : (Finset.univ.filter fun j => u j ≠ 0) ⊆ J := fun j hj => by
    by_contra h
    exact (Finset.mem_filter.1 hj).2 (hu0 j h)
  have hcard := (Finset.card_le_card hsub).trans hJs
  have hle : ∀ j, |u j| ≤ 1 := fun j => by
    have := Finset.single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
    rw [hu1] at this
    exact (sq_le_one_iff_abs_le_one _).1 this
  refine ⟨hcard, fun k => le_trans (Finset.card_le_card fun j hj => ?_) hcard,
    fun k j => ?_, fun z hz k => ?_, ?_⟩
  · simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    fin_cases k <;> simpa [sparseSlabMat] using hj
  · fin_cases k <;> simp [sparseSlabMat, hle j]
  · rw [sparseSlabMat_mulVec]
    fin_cases k <;> simp <;> linarith [hz.1, hz.2]
  · ext z
    simp only [mem_empty_iff_false, iff_false]
    intro h
    have h0 := h 0
    have h1 := h 1
    rw [sparseSlabMat_mulVec] at h0 h1
    norm_num at h0 h1
    linarith

/-- **Reduction to a slab.** If `A ⊆ K`, `A` is bounded, `K` is convex, depends only on the
coordinates in a nonempty `J` and contains no closed Euclidean ball of radius `ε > 0`, then `A`
lies in a slab `c ≤ uᵀz ≤ c + 8 card(J) ε` with `u` a unit vector supported in `J`. (The
bound on `A` replaces [CCK17]'s reduction (34), p. 2336, to `sup_{w ∈ A} maxⱼ |wⱼ| ≤ R`.) -/
theorem exists_sparse_slab_of_subset {K A : Set (Fin p → ℝ)} (hK : Convex ℝ K)
    {J : Finset (Fin p)} (hJ : J.Nonempty) (hcyl : IsCylinder J K) {R : ℝ}
    (hA : ∀ z ∈ A, ∀ j, |z j| ≤ R) {ε : ℝ} (hε : 0 < ε) (hball : ∀ y, ¬ euclidBall y ε ⊆ K)
    (hAK : A ⊆ K) :
    ∃ u : Fin p → ℝ, (∀ j, j ∉ J → u j = 0) ∧ ∑ j, u j ^ 2 = 1 ∧ ∃ c, ∀ z ∈ A,
      c ≤ u ⬝ᵥ z ∧ u ⬝ᵥ z ≤ c + 8 * J.card * ε := by
  set K' := K ∩ {z : Fin p → ℝ | ∀ j ∈ J, |z j| ≤ R} with hK'
  have hbox : Convex ℝ {z : Fin p → ℝ | ∀ j ∈ J, |z j| ≤ R} := by
    intro x hx y hy a b ha hb hab j hj
    have h1 := hx j hj
    have h2 := hy j hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
      _ = a * |x j| + b * |y j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R + b * R := by gcongr
      _ = R := by rw [← add_mul, hab, one_mul]
  have hcyl' : IsCylinder J K' := fun x hx z hz =>
    ⟨hcyl x hx.1 z hz, fun j hj => by rw [hz j hj]; exact hx.2 j hj⟩
  obtain ⟨u, hu0, hu1, c, hc⟩ := exists_sparse_slab_of_forall_not_ball_subset (hK.inter hbox) hJ
    hcyl' (fun z hz j hj => hz.2 j hj) hε (fun y hy => hball y (hy.trans inter_subset_left))
  exact ⟨u, hu0, hu1, c, fun z hz => hc z ⟨hAK hz, fun j _ => hA z hz j⟩⟩

end Slab

/-! ### Proposition 3.2 of [CCK17], Step 2, first case -/

section Prop32FirstCase

open MeasureTheory ProbabilityTheory Real Set HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimCLTConvex HighDimFacetBootstrap GaussianComparison

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ}
  {X Y W : Fin n → Ω → Fin p → ℝ}

/-- `2 ≤ (pn)¹` for `log p ≥ 1` and `n ≥ 1`. -/
lemma two_le_rpow_one (hp : 1 ≤ Real.log p) (hn : 0 < n) :
    ((2 : ℕ) : ℝ) ≤ ((p : ℝ) * n) ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  have hp3 : (2 : ℝ) ≤ p := by
    by_contra h
    push Not at h
    have hp0 : (0 : ℝ) < p := by
      rcases Nat.eq_zero_or_pos p with h0 | h0
      · subst h0; simp at hp; linarith
      · exact_mod_cast h0
    have := Real.log_le_log hp0 h.le
    linarith [Real.log_two_lt_d9]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast; nlinarith

omit [IsProbabilityMeasure P] in
/-- (M.1'') for `s`-sparse unit vectors gives (M.1') on the two facets of the slab. -/
lemma le_secondMoment_linData_sparseSlabMat {u : Fin p → ℝ} {s : ℕ}
    (hus : (Finset.univ.filter fun j => u j ≠ 0).card ≤ s) (hu1 : ∑ j, u j ^ 2 = 1) {b : ℝ}
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P) (k : Fin 2) :
    b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData (sparseSlabMat u) X i ω k ^ 2 ∂P := by
  simp only [linData, sq_sparseSlabMat_mulVec]
  exact hM1 u hus hu1

omit [IsProbabilityMeasure P] in
/-- (M.1'') with `b > 0` for one sparse unit vector forces `n ≥ 1`. -/
lemma pos_of_le_secondMoment_dotProduct {u : Fin p → ℝ} {s : ℕ}
    (hus : (Finset.univ.filter fun j => u j ≠ 0).card ≤ s) (hu1 : ∑ j, u j ^ 2 = 1) {b : ℝ}
    (hb : 0 < b) (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have := hM1 u hus hu1
    simp at this
    linarith
  · exact h

/-- **[CCK17], Proof of Proposition 3.2, Step 2, first case (p. 2337), case (E.1).** Let
`X₁, …, Xₙ` satisfy (E.1) and the `k = 1` part of (M.2) with `Bₙ ≥ 1`, `log p ≥ 1`, let `Yᵢ` be
Gaussian with the covariances of `Xᵢ` and `Wᵢ` an independent copy, and assume (M.1'')
`n⁻¹ ∑ᵢ E (uᵀXᵢ)² ≥ b > 0` for all unit `u` with at most `s` nonzero entries. Let `K ⊆ ℝᵖ` be
convex, depend only on the coordinates in a nonempty `J` with `card J ≤ s`
(`IsCylinder J K`), and contain no closed Euclidean ball of radius `ε > 0`. Then every bounded
`A ⊆ K` satisfies
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(0, b, 1) s D_n^{(1)} + (8sε/√b)(√(2 log 2) + 2)`,
`C = simpleConvexConstExp`, `D_n^{(1)} = (Bₙ² log⁷(pn)/n)^{1/6}`.

In [CCK17], `K = A_q` is a component of a sparse representation `A = ⋂_q A_q` (Definition 3.1,
p. 2316) containing no ball of radius `ε = 1/n`; the paper-form bound is
`sparseConvex_noBall_sub_le_of_expMoment_inv`.

**Route (differs from [CCK17]).** [CCK17] bound `P(S^Y ∈ A_q) ≤ Cε` by their Lemma A.2
(Nazarov's bound for the Gaussian measure of the boundary layer of a convex set, p. 2324) and
`|P(S^X ∈ A_q) − P(S^Y ∈ A_q)| ≤ CBₙ/n^{1/2}` by a Berry–Esseen theorem for convex sets in
dimension `s` (their reference [24], Theorem 1.3). Neither is used here: `A` lies in a slab
`c ≤ uᵀz ≤ c + 8sε` with `u` a unit vector supported in `J` (`exists_sparse_slab_of_subset`, an
elementary width–inradius inequality), the slab is a two-facet `s`-sparse polytope whose
`8sε`-shrinkage is empty, and `HighDimFacetBootstrap.sparsePolytope_thin_sub_le_of_expMoment` (Step
1 for the slab plus Lemma A.1 for its boundary layer) applies. The bound on `A` replaces [CCK17]'s
reduction (34) to `sup_{w ∈ A} maxⱼ |wⱼ| ≤ R`
(`HighDimFacetBootstrap.abs_sub_le_cube_of_expMoment`). -/
theorem sparseConvex_noBall_sub_le_of_expMoment (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) {s : ℕ}
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / B)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / B) ∂P ≤ 2)
    {K : Set (Fin p → ℝ)} (hK : Convex ℝ K) {J : Finset (Fin p)} (hJ : J.Nonempty)
    (hJs : J.card ≤ s) (hcyl : IsCylinder J K) {ε : ℝ} (hε : 0 < ε)
    (hball : ∀ y, ¬ euclidBall y ε ⊆ K) {A : Set (Fin p → ℝ)} (hAK : A ⊆ K) {R : ℝ}
    (hA : ∀ z ∈ A, ∀ j, |z j| ≤ R) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ simpleConvexConstExp 0 b 1 * s * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + 8 * s * ε / √b * (√(2 * Real.log 2) + 2) := by
  obtain ⟨u, hu0, hu1, c, hc⟩ := exists_sparse_slab_of_subset hK hJ hcyl hA hε hball hAK
  have hs : (J.card : ℝ) ≤ s := by exact_mod_cast hJs
  have hJ0 : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have hw : 0 < 8 * (s : ℝ) * ε := by
    have : (0 : ℝ) < s := hJ0.trans_le hs
    positivity
  obtain ⟨hus, hsupp, hv1, hslab, hempty⟩ := sparseSlab_facts hu0 hu1 hJs c hw
  have hn := pos_of_le_secondMoment_dotProduct hus hu1 hb hM1
  have hup : A ⊆ polySet (sparseSlabMat u) ![c + 8 * s * ε, -c] := fun z hz =>
    hslab ⟨(hc z hz).1, (hc z hz).2.trans (by gcongr)⟩
  have h :=
      sparsePolytope_thin_sub_le_of_expMoment (sparseSlabMat u) two_pos (two_le_rpow_one hp hn) hp
    hsupp hv1 hX hY hW hind hG hlawW hX1 hY1 hYY hb
      (le_secondMoment_linData_sparseSlabMat hus hu1 hM1) hB hM2 hE1i hE1
    hw.le hup hempty
  simpa only [Nat.cast_ofNat] using h

/-- `1/n ≤ (B² log⁷(pn)/n)^{1/6}` for `B ≥ 1`, `log(pn) ≥ 1`, `n ≥ 1`. -/
lemma inv_le_rate_sixth (hn : 0 < n) {B : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ Real.log (p * n)) :
    1 / (n : ℝ) ≤ (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / (n : ℝ) ≤ (1 / (n : ℝ)) ^ (1 / 6 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (1 / (n : ℝ))]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
      (by rw [div_le_one hn0]; exact hn1) (by norm_num)
  refine h1.trans (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
  have : 1 ≤ B ^ 2 * Real.log (p * n) ^ 7 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hB) (one_le_pow₀ hL)
  exact div_le_div_of_nonneg_right this hn0.le

/-- **[CCK17], Proof of Proposition 3.2, Step 2, first case, in the paper's form (case (E.1)).**
As `sparseConvex_noBall_sub_le_of_expMoment` with `ε = 1/n` ([CCK17]'s choice, `n ≥ 1`): if the
component `K` of `A` contains no Euclidean ball of radius `1/n`, then
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(b, s) D_n^{(1)}`,
`C(b, s) = C(0, b, 1) s + (8s/√b)(√(2 log 2) + 2)`, the form of (12) in [CCK17]. -/
theorem sparseConvex_noBall_sub_le_of_expMoment_inv (hp : 1 ≤ Real.log p) (hn : 0 < n)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) {s : ℕ}
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / B)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / B) ∂P ≤ 2)
    {K : Set (Fin p → ℝ)} (hK : Convex ℝ K) {J : Finset (Fin p)} (hJ : J.Nonempty)
    (hJs : J.card ≤ s) (hcyl : IsCylinder J K) (hball : ∀ y, ¬ euclidBall y (1 / n) ⊆ K)
    {A : Set (Fin p → ℝ)} (hAK : A ⊆ K) {R : ℝ} (hA : ∀ z ∈ A, ∀ j, |z j| ≤ R) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ (simpleConvexConstExp 0 b 1 * s + 8 * s / √b * (√(2 * Real.log 2) + 2))
        * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h :=
      sparseConvex_noBall_sub_le_of_expMoment hp hX hY hW hind hG hlawW hX1 hY1 hYY hb hM1 hB hM2
    hE1i hE1 hK hJ hJs hcyl (by positivity) hball hAK hA
  have hp0 : (1 : ℝ) ≤ p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; simp at hp; linarith
    · exact_mod_cast h0
  have hL : 1 ≤ Real.log (p * n) := hp.trans (Real.log_le_log (by linarith)
    (le_mul_of_one_le_right (by linarith) (by exact_mod_cast hn)))
  have hD := inv_le_rate_sixth hn hB hL
  have hN : 0 ≤ 8 * (s : ℝ) / √b * (√(2 * Real.log 2) + 2) := by positivity
  refine h.trans ?_
  have e : 8 * (s : ℝ) * (1 / n) / √b * (√(2 * Real.log 2) + 2)
      = 8 * (s : ℝ) / √b * (√(2 * Real.log 2) + 2) * (1 / n) := by ring
  rw [e, add_mul]
  gcongr

/-- **[CCK17], Proof of Proposition 3.2, Step 2, second case (p. 2338), case (E.2)** (the (E.2)
companion of `HighDimFacetBootstrap.sparsePolytope_thin_sub_le_of_expMoment`). In the setting of
`HighDimCLTConvex.sparsePolytope_sub_le_of_polyMoment` (`q ≥ 3`), let `U = {v w ≤ c}` have
`1 ≤ m ≤ (pn)^d` facets with at most `s` nonzero entries of modulus `≤ 1` and empty
`δ`-shrinkage `{v w ≤ c − δ}`, `δ ≥ 0`. Then every `A ⊆ U` satisfies
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(0, b, d, q) s² (D_n^{(1)} + D_{n,q}^{(2)})
  + (δ/√b)(√(2 log m) + 2)`. For `q ≥ 2` see
`HighDimCLTConvexTrunc.sparsePolytope_thin_sub_le_of_polyMoment_of_two_le`. -/
theorem sparsePolytope_thin_sub_le_of_polyMoment {m : ℕ} {d : ℝ} (v : Matrix (Fin m) (Fin p) ℝ)
    (hm0 : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d) (hp : 1 ≤ Real.log p) {s : ℕ}
    (hsupp : ∀ k, (rowSupp v k).card ≤ s) (hv1 : ∀ k j, |v k j| ≤ 1)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ k, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, linData v X i ω k ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 3 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} {c : Fin m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hup : A ⊆ polySet v c) (hempty : polySet v (fun k => c k - δ) = ∅) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ simpleConvexConstPoly 0 b d q * (s : ℝ) ^ 2
          * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
            + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ))
        + δ / √b * (√(2 * Real.log m) + 2) := by
  have hU :=
      sparsePolytope_sub_le_of_polyMoment (le_refl 0) v hm0 hmd hp hsupp hv1 hX hY hW hind hG hlawW
    hX1 hY1 hYY hb hM1 hB hM2 hq hE2i hE2 (A := polySet v c) (c := c) subset_rfl
    (fun w hw k => by simpa using hw k)
  have := ne_zero_of_one_le_log hp
  have hB0 : 0 < B := by linarith
  have hX3 := fun i => integrable_norm_pow_three_of_rpow (hX i) hB0 hq (hE2i i)
  have hX2 := fun i j => memLp_two_coord_of_norm_pow_three (hX i) (hX3 i) j
  obtain ⟨-, -, -, hindt, hGt, -, -, hY1t, hYYt⟩ :=
    linData_hypotheses v hX hY hW hind hG hlawW hX2 hX1 hY1 hYY
  have hN := polySet_enlarge_sub_le v hindt hGt hY1t hYYt hb hM1 (fun k => c k - δ) hδ
  have e1 : {ω | ∀ k, (v *ᵥ normSum Y ω) k ≤ c k - δ + δ} = {ω | normSum Y ω ∈ polySet v c} := by
    ext ω; simp [polySet]
  have e2 : {ω | ∀ k, (v *ᵥ normSum Y ω) k ≤ c k - δ} = (∅ : Set Ω) := by
    ext ω
    simp only [mem_empty_iff_false, iff_false]
    intro h
    have : normSum Y ω ∈ polySet v (fun k => c k - δ) := h
    rw [hempty] at this
    exact this
  rw [e1, e2, measureReal_empty, sub_zero] at hN
  exact (abs_measureReal_sub_le_of_subset hup).trans (add_le_add hU hN)

/-- **[CCK17], Proof of Proposition 3.2, Step 2, first case (p. 2337), case (E.2).** As
`sparseConvex_noBall_sub_le_of_expMoment`, with (E.1) replaced by (E.2) `E (maxⱼ |Xᵢⱼ|/Bₙ)^q ≤ 2`,
`q ≥ 3`: `|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C(0, b, 1, q) s² (D_n^{(1)} + D_{n,q}^{(2)})
  + (8sε/√b)(√(2 log 2) + 2)`, `C = simpleConvexConstPoly`. For `q ≥ 2` see
`HighDimCLTConvexTrunc.sparseConvex_noBall_sub_le_of_polyMoment_of_two_le`. -/
theorem sparseConvex_noBall_sub_le_of_polyMoment (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) {s : ℕ}
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 3 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    {K : Set (Fin p → ℝ)} (hK : Convex ℝ K) {J : Finset (Fin p)} (hJ : J.Nonempty)
    (hJs : J.card ≤ s) (hcyl : IsCylinder J K) {ε : ℝ} (hε : 0 < ε)
    (hball : ∀ y, ¬ euclidBall y ε ⊆ K) {A : Set (Fin p → ℝ)} (hAK : A ⊆ K) {R : ℝ}
    (hA : ∀ z ∈ A, ∀ j, |z j| ≤ R) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ simpleConvexConstPoly 0 b 1 q * (s : ℝ) ^ 2
          * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
            + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ))
        + 8 * s * ε / √b * (√(2 * Real.log 2) + 2) := by
  obtain ⟨u, hu0, hu1, c, hc⟩ := exists_sparse_slab_of_subset hK hJ hcyl hA hε hball hAK
  have hs : (J.card : ℝ) ≤ s := by exact_mod_cast hJs
  have hJ0 : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have hw : 0 < 8 * (s : ℝ) * ε := by
    have : (0 : ℝ) < s := hJ0.trans_le hs
    positivity
  obtain ⟨hus, hsupp, hv1, hslab, hempty⟩ := sparseSlab_facts hu0 hu1 hJs c hw
  have hn := pos_of_le_secondMoment_dotProduct hus hu1 hb hM1
  have hup : A ⊆ polySet (sparseSlabMat u) ![c + 8 * s * ε, -c] := fun z hz =>
    hslab ⟨(hc z hz).1, (hc z hz).2.trans (by gcongr)⟩
  have h :=
      sparsePolytope_thin_sub_le_of_polyMoment (sparseSlabMat u) two_pos (two_le_rpow_one hp hn) hp
    hsupp hv1 hX hY hW hind hG hlawW hX1 hY1 hYY hb
      (le_secondMoment_linData_sparseSlabMat hus hu1 hM1) hB hM2 hq hE2i
    hE2 hw.le hup hempty
  simpa only [Nat.cast_ofNat] using h

end Prop32FirstCase

/-! ### Proposition 4.2 of [CCK17], first case -/

section Prop42FirstCase

open MeasureTheory ProbabilityTheory Real Set HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimBootstrap HighDimBootstrapMaximal HighDimCLTConvex
  HighDimBootstrapConvex HighDimFacetBootstrap GaussianComparison GaussianComparisonMax

/-- **The Gaussian target on a thin polytope.** If `U = {v w ≤ c}` (`m` facets) has empty
`δ`-shrinkage and `∑ₗ (vB)ₖₗ² ≥ b > 0`, then `P(Bη ∈ U) ≤ (δ/√b)(√(2 log m) + 2)`
(Lemma A.1 of [CCK17], Nazarov's inequality). -/
lemma gaussPi_mulVec_mem_polySet_le {p m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix (Fin p) κ ℝ) (v : Matrix (Fin m) (Fin p) ℝ) {b : ℝ} (hb : 0 < b)
    (hvar : ∀ k, b ≤ ∑ l, (v * B) k l ^ 2) {c : Fin m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hempty : polySet v (fun k => c k - δ) = ∅) :
    (gaussPi κ).real {y | B *ᵥ y ∈ polySet v c} ≤ δ / √b * (√(2 * Real.log m) + 2) := by
  have hG : HasGaussianLaw (fun y : κ → ℝ => (v * B) *ᵥ y) (gaussPi κ) :=
    ⟨(continuous_mulVec (v * B)).measurable.aemeasurable, isGaussian_map_mulVec (v * B)⟩
  have hN := Nazarov.hasGaussianLaw_rect_sub_le hG hb
    (fun k => by rw [variance_mulVec_apply]; exact hvar k) (fun k => c k - δ) hδ
  have e1 : {y : κ → ℝ | ∀ k, ((v * B) *ᵥ y) k ≤ c k - δ + δ} = {y | B *ᵥ y ∈ polySet v c} := by
    ext y; simp [polySet, Matrix.mulVec_mulVec]
  have e2 : {y : κ → ℝ | ∀ k, ((v * B) *ᵥ y) k ≤ c k - δ} = ∅ := by
    ext y
    simp only [mem_empty_iff_false, iff_false]
    intro h
    have : B *ᵥ y ∈ polySet v (fun k => c k - δ) := fun k => by
      have := h k; rwa [← Matrix.mulVec_mulVec] at this
    rw [hempty] at this
    exact this
  rw [e1, e2, measureReal_empty, sub_zero] at hN
  exact hN

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **[CCK17], Proof of Proposition 4.2, first case (p. 2346), case (E.1)** (multiplier
bootstrap, a component without a ball of radius `ε`). Let `X₁, …, Xₙ` be independent centered
random vectors in `ℝᵖ` with (E.1) `E e^{|Xᵢⱼ|/Bₙ} ≤ 2`, the `k = 2` part of (M.2)
`n⁻¹ ∑ᵢ E Xᵢⱼ⁴ ≤ Bₙ²`, `Bₙ ≥ 1`, `log p ≥ 1`, and let `BBᵀ = Σ`. For `α ∈ (0, e⁻¹)` there is a
measurable event `G` with `P(G) ≥ 1 − α` (the event of
`HighDimBootstrapConvex.multiplierBootstrap_simpleConvex_of_expMoment`) on which, simultaneously for
all `b > 0`, `s` with (M.1'') `n⁻¹ ∑ᵢ E (uᵀXᵢ)² ≥ b` for every unit `u` with at most `s` nonzero
entries, all convex `K` depending only on the coordinates in a nonempty `J` with `card J ≤ s`
and containing no closed Euclidean ball of radius `ε > 0`, and all bounded `A ⊆ K`:
`|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ C(0, b, 1, s) D_n^{(1)}(α) + (8sε/√b)(√(2 log 2) + 2)`,
`C = bootSimpleConvexConstExp`. With `ε = 1/n` ([CCK17]) the second term is
`O(n⁻¹) = O(D_n^{(1)}(α))`. The bound therefore carries the Proposition 4.1 term
`C D_n^{(1)}(α)` for the slab: weaker than [CCK17]'s intermediate bound `C/n` for this case
(p. 2346), but enough for (14) for such `A`.

**Route (differs from [CCK17]).** [CCK17] bound both `P_e(S^{eX} ∈ A_q)` (on the covariance
event, through the conditional Gaussian law) and `P(S^Y ∈ A_q)` by Lemma A.2. Here `A` lies in
a thin `s`-sparse slab `U` (`exists_sparse_slab_of_subset`); Proposition 4.1 applies to `U`
(a two-facet polytope, `a = 0`, `d = 1`), and Lemma A.1 bounds `P(Bη ∈ U)`
(`gaussPi_mulVec_mem_polySet_le`). The bootstrap probability is the law of the multipliers at
fixed data, as in `GaussianApproximation.Bootstrap`. -/
theorem multiplierBootstrap_noBall_of_expMoment (hp : 1 ≤ Real.log p)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {Bn : ℝ} (hBn : 1 ≤ Bn)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bn)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / Bn) ∂P ≤ 2)
    (hM22 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ Bn ^ 2)
    {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ (b : ℝ) (s : ℕ), 0 < b →
      (∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
        ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', (u ⬝ᵥ X i ω') ^ 2 ∂P) →
      ∀ (K : Set (Fin p → ℝ)) (J : Finset (Fin p)) (ε R : ℝ) (A : Set (Fin p → ℝ)),
      Convex ℝ K → J.Nonempty → J.card ≤ s → IsCylinder J K → 0 < ε →
      (∀ y, ¬ euclidBall y ε ⊆ K) → A ⊆ K → (∀ z ∈ A, ∀ j, |z j| ≤ R) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ bootSimpleConvexConstExp 0 b 1 s * bootRateExp n p Bn α
          + 8 * s * ε / √b * (√(2 * Real.log 2) + 2) := by
  obtain ⟨G, hGm, hPG, hG⟩ :=
    multiplierBootstrap_simpleConvex_of_expMoment hp hX hind h0 B hB hBn hE1i hE1 hM22 hα hαe
  refine ⟨G, hGm, hPG, fun ω hω b s hb hM1 K J ε R A hK hJ hJs hcyl hε hball hAK hA => ?_⟩
  obtain ⟨u, hu0, hu1, c, hc⟩ := exists_sparse_slab_of_subset hK hJ hcyl hA hε hball hAK
  have hs : (J.card : ℝ) ≤ s := by exact_mod_cast hJs
  have hJ0 : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have hw : 0 < 8 * (s : ℝ) * ε := by
    have : (0 : ℝ) < s := hJ0.trans_le hs
    positivity
  obtain ⟨hus, hsupp, hv1, hslab, hempty⟩ := sparseSlab_facts hu0 hu1 hJs c hw
  have hn := pos_of_le_secondMoment_dotProduct hus hu1 hb hM1
  have hup : A ⊆ polySet (sparseSlabMat u) ![c + 8 * s * ε, -c] := fun z hz =>
    hslab ⟨(hc z hz).1, (hc z hz).2.trans (by gcongr)⟩
  have hM1v := le_secondMoment_linData_sparseSlabMat hus hu1 hM1
  have hU := hG ω hω 0 b 1 2 s (sparseSlabMat u) le_rfl hb two_pos (two_le_rpow_one hp hn)
    hsupp hv1 hM1v _ ![c + 8 * s * ε, -c] subset_rfl (fun w hw k => by simpa using hw k)
  have hX2 := memLp_two_of_expMoment hX (by linarith : (0 : ℝ) < Bn) hE1i
  have hvar : ∀ k, b ≤ ∑ l, (sparseSlabMat u * B) k l ^ 2 := fun k =>
    (hM1v k).trans_eq (sum_mul_sq_eq_linData B hB hX2 (sparseSlabMat u) k).symm
  have hN := gaussPi_mulVec_mem_polySet_le B (sparseSlabMat u) hb hvar hw.le hempty
  simp only [Nat.cast_ofNat] at hN
  exact (abs_measureReal_sub_le_of_subset hup).trans (add_le_add hU hN)

/-- **[CCK17], Proof of Proposition 4.2, first case (p. 2346), case (E.2).** As
`multiplierBootstrap_noBall_of_expMoment`, under (E.2) `E (maxⱼ |Xᵢⱼ|/Bₙ)^q ≤ 2` with `q ≥ 2` and
the `k = 2` part of (M.2) in lower-integral form; the event is that of
`HighDimBootstrapConvex.multiplierBootstrap_simpleConvex_of_polyMoment`, and the bound is
`C(0, b, 1, s, q) (D_n^{(1)}(α) + D_{n,q}^{(2)}(α)) + (8sε/√b)(√(2 log 2) + 2)`,
`C = bootSimpleConvexConstPoly`. (`q ≥ 2` gives square integrability, used to identify (M.1'')
with the covariance form; for `q < 2`, `D_{n,q}^{(2)}(α) ≥ 1` and (15) is trivial.) -/
theorem multiplierBootstrap_noBall_of_polyMoment (hp : 1 ≤ Real.log p)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {Bn q : ℝ} (hBn : 1 ≤ Bn) (hq : 2 ≤ q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / Bn) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / Bn) ^ q ∂P ≤ 2)
    (hM22 : ∀ j, ((n : ENNReal))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn ^ 2))
    {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ (b : ℝ) (s : ℕ), 0 < b →
      (∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
        ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω', (u ⬝ᵥ X i ω') ^ 2 ∂P) →
      ∀ (K : Set (Fin p → ℝ)) (J : Finset (Fin p)) (ε R : ℝ) (A : Set (Fin p → ℝ)),
      Convex ℝ K → J.Nonempty → J.card ≤ s → IsCylinder J K → 0 < ε →
      (∀ y, ¬ euclidBall y ε ⊆ K) → A ⊆ K → (∀ z ∈ A, ∀ j, |z j| ≤ R) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ bootSimpleConvexConstPoly 0 b 1 s q * (bootRateExp n p Bn α + bootRatePoly n p Bn q α)
          + 8 * s * ε / √b * (√(2 * Real.log 2) + 2) := by
  obtain ⟨G, hGm, hPG, hG⟩ := multiplierBootstrap_simpleConvex_of_polyMoment hp hX hind h0 B hB hBn
    (by linarith) hE2i hE2 hM22 hα hαe
  refine ⟨G, hGm, hPG, fun ω hω b s hb hM1 K J ε R A hK hJ hJs hcyl hε hball hAK hA => ?_⟩
  obtain ⟨u, hu0, hu1, c, hc⟩ := exists_sparse_slab_of_subset hK hJ hcyl hA hε hball hAK
  have hs : (J.card : ℝ) ≤ s := by exact_mod_cast hJs
  have hJ0 : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have hw : 0 < 8 * (s : ℝ) * ε := by
    have : (0 : ℝ) < s := hJ0.trans_le hs
    positivity
  obtain ⟨hus, hsupp, hv1, hslab, hempty⟩ := sparseSlab_facts hu0 hu1 hJs c hw
  have hn := pos_of_le_secondMoment_dotProduct hus hu1 hb hM1
  have hup : A ⊆ polySet (sparseSlabMat u) ![c + 8 * s * ε, -c] := fun z hz =>
    hslab ⟨(hc z hz).1, (hc z hz).2.trans (by gcongr)⟩
  have hM1v := le_secondMoment_linData_sparseSlabMat hus hu1 hM1
  have hU := hG ω hω 0 b 1 2 s (sparseSlabMat u) le_rfl hb two_pos (two_le_rpow_one hp hn)
    hsupp hv1 hM1v _ ![c + 8 * s * ε, -c] subset_rfl (fun w hw k => by simpa using hw k)
  have hX2 := memLp_two_of_polyMoment hX (by linarith : (0 : ℝ) < Bn) hq hE2i
  have hvar : ∀ k, b ≤ ∑ l, (sparseSlabMat u * B) k l ^ 2 := fun k =>
    (hM1v k).trans_eq (sum_mul_sq_eq_linData B hB hX2 (sparseSlabMat u) k).symm
  have hN := gaussPi_mulVec_mem_polySet_le B (sparseSlabMat u) hb hvar hw.le hempty
  simp only [Nat.cast_ofNat] at hN
  exact (abs_measureReal_sub_le_of_subset hup).trans (add_le_add hU hN)

end Prop42FirstCase

/-! ### Non-vacuity -/

section Examples

open MeasureTheory ProbabilityTheory Real Set HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimBootstrap HighDimBootstrapMaximal HighDimCLTConvex
  HighDimBootstrapConvex HighDimFacetBootstrap GaussianComparison GaussianComparisonMax

/-- The thin slab `{z : |z_{j₀}| ≤ ε/4}`: convex, depends only on `z_{j₀}`, and contains no
closed Euclidean ball of radius `ε > 0`. -/
lemma thinCoordSlab_facts {p : ℕ} (j₀ : Fin p) {ε : ℝ} (hε : 0 < ε) :
    Convex ℝ {z : Fin p → ℝ | |z j₀| ≤ ε / 4} ∧ IsCylinder {j₀} {z : Fin p → ℝ | |z j₀| ≤ ε / 4}
      ∧ ∀ y, ¬ euclidBall y ε ⊆ {z : Fin p → ℝ | |z j₀| ≤ ε / 4} := by
  refine ⟨?_, fun x hx z hz => ?_, fun y hy => ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    calc |a * x j₀ + b * y j₀| ≤ |a * x j₀| + |b * y j₀| := abs_add_le _ _
      _ = a * |x j₀| + b * |y j₀| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (ε / 4) + b * (ε / 4) := by gcongr
      _ = ε / 4 := by rw [← add_mul, hab, one_mul]
  · simp only [mem_ofPred_eq] at hx ⊢
    rw [hz j₀ (Finset.mem_singleton_self j₀)]; exact hx
  · have hmem : ∀ t : ℝ, |t| ≤ ε → Function.update y j₀ (y j₀ + t) ∈ euclidBall y ε := by
      intro t ht
      simp only [euclidBall, mem_ofPred_eq]
      rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [Function.update_of_ne hj])
        (by simp)]
      simp only [Function.update_self, add_sub_cancel_left]
      exact sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2
    have h1 := hy (hmem ε (by rw [abs_of_pos hε]))
    have h2 := hy (hmem (-ε) (by rw [abs_neg, abs_of_pos hε]))
    simp only [mem_ofPred_eq, Function.update_self] at h1 h2
    have := (abs_le.1 h1).2
    have := (abs_le.1 h2).1
    linarith

/-- (M.1'') for `1`-sparse unit vectors follows from the coordinate form
`n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b`. -/
lemma le_secondMoment_dotProduct_of_card_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ}
    {X : Fin n → Ω → Fin p → ℝ} {b : ℝ}
    (h : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P) :
    ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ 1 →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P := by
  intro u hcard hu1
  have hne : (Finset.univ.filter fun j => u j ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have : ∑ j, u j ^ 2 = 0 := Finset.sum_eq_zero fun j hj => by
      have := hemp hj; push Not at this; simp [this]
    linarith
  obtain ⟨j, hj⟩ := hne
  have hzero : ∀ k, k ≠ j → u k = 0 := fun k hk => by
    by_contra hk'
    have hkmem : k ∈ Finset.univ.filter fun j => u j ≠ 0 := by simp [hk']
    exact hk (Finset.card_le_one.1 hcard k hkmem j hj)
  have hsq : u j ^ 2 = 1 := by
    rwa [Finset.sum_eq_single j (fun k _ hk => by simp [hzero k hk]) (by simp)] at hu1
  have hdot : ∀ x : Fin p → ℝ, (u ⬝ᵥ x) ^ 2 = x j ^ 2 := fun x => by
    rw [dotProduct, Finset.sum_eq_single j (fun k _ hk => by simp [hzero k hk]) (by simp),
      mul_pow, hsq, one_mul]
  simp only [hdot]
  exact h j

variable (n p : ℕ) [NeZero p]

/-- **Non-vacuity of `sparseConvex_noBall_sub_le_of_expMoment`.** Rademacher `Xᵢ` against standard
Gaussian `Yᵢ`, `Wᵢ` (`b = 1`, `Bₙ = 2`, `s = 1`); `K = {z : |z_{j₀}| ≤ ε/4}`, which contains no
Euclidean ball of radius `ε`, and the bounded set `A = K ∩ {‖z‖ ≤ 1}`. -/
theorem radGaussCopy_sparseConvex_noBall_of_expMoment (hn : 0 < n) (hp : 1 ≤ Real.log p) {ε : ℝ}
    (hε : 0 < ε) :
    let j₀ : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
    let A : Set (Fin p → ℝ) := {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}
    |(radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 0) ω ∈ A}
      - (radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 1) ω ∈ A}|
      ≤ simpleConvexConstExp 0 1 1 * (1 : ℕ) * (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + 8 * (1 : ℕ) * ε / √1 * (√(2 * Real.log 2) + 2) := by
  intro j₀ A
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨-, hE1i, hE1⟩ := radGaussCopy_extra n p
  obtain ⟨hK, hcyl, hball⟩ := thinCoordSlab_facts j₀ hε
  exact sparseConvex_noBall_sub_le_of_expMoment hp hX hY hW hind hG hlawW hX1 hY1 hYY one_pos
    (le_secondMoment_dotProduct_of_card_le_one hM1) (by norm_num)
      (fun j => (hL j).trans (by norm_num)) hE1i hE1
    hK (Finset.singleton_nonempty j₀) (by simp) hcyl hε hball (fun z hz => hz.1)
    (fun z hz j => hz.2 j)

/-- **Non-vacuity of `sparseConvex_noBall_sub_le_of_polyMoment`.** The design of
`radGaussCopy_sparseConvex_noBall_of_expMoment` with (E.2), `Bₙ = 2`, `q = 3`. -/
theorem radGaussCopy_sparseConvex_noBall_of_polyMoment (hn : 0 < n) (hp : 1 ≤ Real.log p) {ε : ℝ}
    (hε : 0 < ε) :
    let j₀ : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
    let A : Set (Fin p → ℝ) := {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}
    |(radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 0) ω ∈ A}
      - (radGaussCopyMeasure n p).real {ω | normSum (radGaussCopyVec n p 1) ω ∈ A}|
      ≤ simpleConvexConstPoly 0 1 1 3 * ((1 : ℕ) : ℝ) ^ 2
          * ((2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
            + (2 ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / (3 : ℝ))) ^ (1 / 3 : ℝ))
        + 8 * (1 : ℕ) * ε / √1 * (√(2 * Real.log 2) + 2) := by
  intro j₀ A
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨hE2i, hE2⟩ := radGaussCopy_polyMoment_three n p
  obtain ⟨hK, hcyl, hball⟩ := thinCoordSlab_facts j₀ hε
  exact sparseConvex_noBall_sub_le_of_polyMoment hp hX hY hW hind hG hlawW hX1 hY1 hYY one_pos
    (le_secondMoment_dotProduct_of_card_le_one hM1) (by norm_num)
      (fun j => (hL j).trans (by norm_num)) le_rfl
    hE2i hE2 hK (Finset.singleton_nonempty j₀) (by simp) hcyl hε hball (fun z hz => hz.1)
    (fun z hz j => hz.2 j)

/-- **Non-vacuity of `multiplierBootstrap_noBall_of_expMoment`.** Rademacher data (`Σ = B = I`,
`b = 1`, `Bₙ = 2`, `s = 1`): on a measurable event of probability at least `1 − α`, for every
`ε > 0` and `A = {z : |z_{j₀}| ≤ ε/4, ‖z‖ ≤ 1}`,
`|P_e(S^{eX} ∈ A) − P(η ∈ A)| ≤ C(0, 1, 1, 1) D_n^{(1)}(α) + 8ε(√(2 log 2) + 2)`. -/
theorem radGaussCopy_multiplierBootstrap_noBall_of_expMoment (hn : 0 < n) (hp : 1 ≤ Real.log p)
    {α : ℝ}
    (hα : 0 < α) (hαe : α < rexp (-1)) :
    let j₀ : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ ε : ℝ, 0 < ε →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radGaussCopyVec n p 0 i ω) e ∈
            {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y ∈
            {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}}|
        ≤ bootSimpleConvexConstExp 0 1 1 (1 : ℕ) * bootRateExp n p 2 α
          + 8 * (1 : ℕ) * ε / √1 * (√(2 * Real.log 2) + 2) := by
  intro j₀
  obtain ⟨hX, hind, hX1, hB, hM1, -, -, hM22⟩ := radGaussCopy_multiplierBootstrap_hypotheses n p hn
  obtain ⟨-, hE1i, hE1⟩ := radGaussCopy_extra n p
  obtain ⟨G, hGm, hPG, hG⟩ := multiplierBootstrap_noBall_of_expMoment hp hX hind hX1
    (1 : Matrix (Fin p) (Fin p) ℝ) hB (by norm_num : (1 : ℝ) ≤ 2) hE1i hE1 hM22 hα hαe
  refine ⟨G, hGm, hPG, fun ω hω ε hε => ?_⟩
  obtain ⟨hK, hcyl, hball⟩ := thinCoordSlab_facts j₀ hε
  exact hG ω hω 1 1 one_pos (le_secondMoment_dotProduct_of_card_le_one hM1) _ {j₀} ε 1 _ hK
    (Finset.singleton_nonempty j₀) (by simp) hcyl hε hball (fun z hz => hz.1)
    (fun z hz j => hz.2 j)

/-- **Non-vacuity of `multiplierBootstrap_noBall_of_polyMoment`.** The design of
`radGaussCopy_multiplierBootstrap_noBall_of_expMoment` with (E.2), `Bₙ = 2`, `q = 4`. -/
theorem radGaussCopy_multiplierBootstrap_noBall_of_polyMoment (hn : 0 < n) (hp : 1 ≤ Real.log p)
    {α : ℝ}
    (hα : 0 < α) (hαe : α < rexp (-1)) :
    let j₀ : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ ε : ℝ, 0 < ε →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radGaussCopyVec n p 0 i ω) e ∈
            {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y ∈
            {z | |z j₀| ≤ ε / 4 ∧ ∀ j, |z j| ≤ 1}}|
        ≤ bootSimpleConvexConstPoly 0 1 1 (1 : ℕ) 4 * (bootRateExp n p 2 α + bootRatePoly n p 2 4 α)
          + 8 * (1 : ℕ) * ε / √1 * (√(2 * Real.log 2) + 2) := by
  intro j₀
  obtain ⟨hX, hind, hX1, hB, hM1, -, hi4, hM22⟩ :=
      radGaussCopy_multiplierBootstrap_hypotheses n p hn
  obtain ⟨hE2i, hE2⟩ := radGaussCopy_polyMoment_four n p
  obtain ⟨G, hGm, hPG, hG⟩ := multiplierBootstrap_noBall_of_polyMoment hp hX hind hX1
    (1 : Matrix (Fin p) (Fin p) ℝ) hB (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4)
    hE2i hE2 (lintegral_fourth_le_of_integral hi4 hM22) hα hαe
  refine ⟨G, hGm, hPG, fun ω hω ε hε => ?_⟩
  obtain ⟨hK, hcyl, hball⟩ := thinCoordSlab_facts j₀ hε
  exact hG ω hω 1 1 one_pos (le_secondMoment_dotProduct_of_card_le_one hM1) _ {j₀} ε 1 _ hK
    (Finset.singleton_nonempty j₀) (by simp) hcyl hε hball (fun z hz => hz.1)
    (fun z hz j => hz.2 j)

end Examples

/-! ### Lemma D.1 of [CCK17]: the component approximations from cited results -/

section LemmaD1Existence

open Set
open scoped Pointwise

/-- **Barvinok's polytope approximation** (a literature input, stated as a hypothesis).
A. Barvinok, *Thrifty approximations of convex bodies by polytopes*, Int. Math. Res. Not. IMRN
2014(16), 4341–4356; Corollary 1.5(2) in the preprint arXiv:1206.3993v2 (July 2012), p. 4:
for every `γ > e/8` there is `ε₀ = ε₀(γ) > 0` such that for every `0 < ε < ε₀` and every convex
body `C ⊆ ℝ^d` (compact, convex, with the origin in its interior) with `−C ⊆ μC` for some
`μ ≥ 1`, there is a polytope `P ⊆ ℝ^d` with at most `(γ √((μ + 1)/ε) ln(1/ε))^d` vertices and
`P ⊆ C ⊆ (1 + ε)P`. Here `ℝ^d` is `ι → ℝ` for a finite type `ι` with `card ι = d` (a relabelling
of coordinates), and the polytope is the convex hull of a finite set `V` of points (its vertices
are among `V`). [CCK17] use it, as their reference [4], Corollary 1.5, in the proof of
Lemma D.1, p. 2338. -/
def BarvinokApprox : Prop :=
  ∀ γ : ℝ, Real.exp 1 / 8 < γ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ (ι : Type) [Fintype ι] (C : Set (ι → ℝ)) (μ : ℝ), 1 ≤ μ → IsCompact C → Convex ℝ C →
      (0 : ι → ℝ) ∈ interior C → -C ⊆ μ • C →
      ∃ V : Finset (ι → ℝ),
        (V.card : ℝ) ≤ (γ * √((μ + 1) / ε) * Real.log (1 / ε)) ^ Fintype.card ι ∧
        convexHull ℝ (V : Set (ι → ℝ)) ⊆ C ∧ C ⊆ (1 + ε) • convexHull ℝ (V : Set (ι → ℝ))

/-- **Facet description of a full-dimensional polytope with few vertices** (a classical fact;
proved in `HighDimSparseFacets.polytopeFacetCount`). If the convex hull of a finite set
`V ⊆ ℝ^d` has nonempty interior, then it is the intersection of at most `card(V)^d` closed
half-spaces `{vₖᵀz ≤ cₖ}` with unit normals `vₖ`. Classically, a full-dimensional polytope is
the intersection of its facet half-spaces, and each facet hyperplane is spanned by `d` affinely
independent vertices (points of `V`), so there are at most `C(card V, d) ≤ card(V)^d` facets
(see G. M. Ziegler, *Lectures on Polytopes*, Springer 1995, Chapter 2, on faces and facets;
locator not checked against a copy). This is the count (37) of [CCK17], p. 2338 ("we need at
most `s_q` vertices to form a facet"). The proof (`PolytopeFacets.exists_halfSpaces_eq_convexHull`)
does not follow that argument: it indexes candidate half-spaces by ordered tuples `ι → V`,
giving the bound `card(V)^d` directly; the count `C(card V, d)` is not formalized. -/
def PolytopeFacetCount : Prop :=
  ∀ (ι : Type) [Fintype ι] (V : Finset (ι → ℝ)),
    (interior (convexHull ℝ (V : Set (ι → ℝ)))).Nonempty →
    ∃ (m : ℕ) (v : Matrix (Fin m) ι ℝ) (c : Fin m → ℝ), m ≤ V.card ^ Fintype.card ι ∧
      (∀ k, ∑ j, v k j ^ 2 = 1) ∧ convexHull ℝ (V : Set (ι → ℝ)) = {z | ∀ k, (v *ᵥ z) k ≤ c k}

variable {p : ℕ}

/-- **[CCK17], Lemma D.1, existence of the component approximations (p. 2338, from Barvinok's
Corollary 1.5 and the facet count (37)).** Assume `BarvinokApprox` and `PolytopeFacetCount`.
For every `γ > e/8` there is `ε₀ > 0` such that for `0 < ε < min(ε₀, 1)` the following holds.
Let `A_q ⊆ ℝᵖ` be convex and depend only on the coordinates in `J` (`IsCylinder J A_q`), and let
its base `C = {(zⱼ)_{j ∈ J} : z ∈ A_q} ⊆ ℝ^J` be compact, contain the origin in its interior
and satisfy `−C ⊆ μC`, `μ ≥ 1`. Then there is a polytope `{v w ≤ c}` with
`m ≤ (γ √((μ + 1)/ε) log(1/ε))^{s²}` facets, `s = card J`, whose normals are unit vectors
supported in `J`, such that `{v w ≤ c} ⊆ A_q ⊆ (1 + ε){v w ≤ c}`: this is the hypothesis
`happrox` of `HighDimFacetBootstrap.polySet_stackMat_subset_iInter_subset` and
`polySet_supportVal_subset_iInter_subset` for one component (those theorems use the same facet
number `M` for all components; a polytope with fewer facets can be padded by repeating a row).

**Compactness of the base is needed** and is an explicit hypothesis. Lemma D.1 of [CCK17]
assumes `−A_q ⊆ μA_q`; Step 1 of the proof of Proposition 3.2 (p. 2336) applies it to the
components `B_q = A_q − w_A` of `B = A − w_A`, asserting `−B_q ⊆ μB_q` with
`μ = 2p^{1/2}R/ε`; that holds for `B` (bounded, containing the `ε`-ball) but not for its
components in general: a component may be unbounded (for example the half-space
`{w₁ ≤ 1}` in a sparse representation of a bounded `A`), and then `−B_q ⊄ μB_q` for every `μ`.
Intersecting each `A_q` with the cube `{|wⱼ| ≤ R, j ∈ J}` repairs this (it leaves `A` unchanged
under (34) and keeps `A_q` convex and dependent on the coordinates in `J`). -/
theorem exists_component_approx (hBar : BarvinokApprox) (hFac : PolytopeFacetCount) {γ : ℝ}
    (hγ : Real.exp 1 / 8 < γ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ε < 1 →
      ∀ (J : Finset (Fin p)) (Aq : Set (Fin p → ℝ)) (μ : ℝ), 1 ≤ μ → Convex ℝ Aq →
      IsCylinder J Aq →
      IsCompact ((fun z (j : J) => z j) '' Aq) →
      (0 : J → ℝ) ∈ interior ((fun z (j : J) => z j) '' Aq) →
      -((fun z (j : J) => z j) '' Aq) ⊆ μ • ((fun z (j : J) => z j) '' Aq) →
      ∃ (m : ℕ) (v : Matrix (Fin m) (Fin p) ℝ) (c : Fin m → ℝ),
        (m : ℝ) ≤ (γ * √((μ + 1) / ε) * Real.log (1 / ε)) ^ (J.card * J.card) ∧
        (∀ k, ∑ j, v k j ^ 2 = 1) ∧ (∀ k j, j ∉ J → v k j = 0) ∧
        HighDimCLTConvex.polySet v c ⊆ Aq ∧ Aq ⊆ (1 + ε) • HighDimCLTConvex.polySet v c := by
  obtain ⟨ε₀, hε₀, hB⟩ := hBar γ hγ
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ hε1 J Aq μ hμ hconv hcyl hcpt h0 hsym => ?_⟩
  let res : (Fin p → ℝ) →ₗ[ℝ] (J → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  have hres : ∀ z j, res z j = z j := fun _ _ => rfl
  set C := (fun z (j : J) => z j) '' Aq with hC
  have hCres : C = res '' Aq := rfl
  have hCconv : Convex ℝ C := by rw [hCres]; exact hconv.linear_image res
  obtain ⟨V, hVcard, hVsub, hVsup⟩ := hB ε hε hεε₀ J C μ hμ hcpt hCconv h0 hsym
  have hε1' : (1 + ε) ≠ 0 := by positivity
  have hint : (interior (convexHull ℝ (V : Set (J → ℝ)))).Nonempty := by
    have h1 : interior C ⊆ (1 + ε) • interior (convexHull ℝ (V : Set (J → ℝ))) := by
      rw [← interior_smul₀ hε1']; exact interior_mono hVsup
    obtain ⟨y, hy, -⟩ := h1 h0
    exact ⟨y, hy⟩
  obtain ⟨m, v', c, hm, hv'1, hhull⟩ := hFac J V hint
  let v : Matrix (Fin m) (Fin p) ℝ := fun k j => if h : j ∈ J then v' k ⟨j, h⟩ else 0
  have hv : ∀ z k, (v *ᵥ z) k = (v' *ᵥ res z) k := fun z k => by
    simp only [Matrix.mulVec, dotProduct, hres]
    rw [← sum_dite_mem_eq J (fun j => v' k j * z j)]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : j ∈ J <;> simp [v, h]
  have hpoly : ∀ z, z ∈ HighDimCLTConvex.polySet v c ↔ res z ∈ convexHull ℝ (V : Set (J → ℝ)) :=
    fun z => by
      rw [hhull]
      simp only [HighDimCLTConvex.polySet, mem_ofPred_eq, hv]
  have hX0 : 0 ≤ γ * √((μ + 1) / ε) * Real.log (1 / ε) := by
    have : 0 < Real.exp 1 / 8 := by positivity
    have h1ε : 1 < 1 / ε := by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hε, hε1⟩
    have hl : 0 < Real.log (1 / ε) := Real.log_pos h1ε
    have : 0 < γ := by linarith
    positivity
  refine ⟨m, v, c, ?_, fun k => ?_, fun k j hj => by simp [v, hj], fun z hz => ?_,
    fun z hz => ?_⟩
  · have hcardJ : Fintype.card J = J.card := Fintype.card_coe J
    rw [hcardJ] at hm hVcard
    calc (m : ℝ) ≤ (V.card : ℝ) ^ J.card := by exact_mod_cast hm
      _ ≤ ((γ * √((μ + 1) / ε) * Real.log (1 / ε)) ^ J.card) ^ J.card :=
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


/-- **Non-vacuity of the conditions on the component in `exists_component_approx`.** The
cylinder `A_q = {z : |zⱼ| ≤ 1 for j ∈ J}` over the unit cube is convex and depends only on the
coordinates in `J`; its base is the unit cube of `ℝ^J`, which is compact, contains the origin in
its interior and satisfies `−C ⊆ 1 • C` (`μ = 1`). (`BarvinokApprox` and `PolytopeFacetCount`
are literature inputs and are not instantiated.) -/
theorem cubeCylinder_component_facts (J : Finset (Fin p)) :
    let Aq : Set (Fin p → ℝ) := {z | ∀ j ∈ J, |z j| ≤ 1}
    Convex ℝ Aq ∧ IsCylinder J Aq ∧ IsCompact ((fun z (j : J) => z j) '' Aq) ∧
      (0 : J → ℝ) ∈ interior ((fun z (j : J) => z j) '' Aq) ∧
      -((fun z (j : J) => z j) '' Aq) ⊆ (1 : ℝ) • ((fun z (j : J) => z j) '' Aq) := by
  intro Aq
  have hbase : (fun z (j : J) => z j) '' Aq = Metric.closedBall (0 : J → ℝ) 1 := by
    ext y
    simp only [Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
        rw [Real.norm_eq_abs]; exact hz j j.2
    · intro hy
      refine ⟨fun j => if h : j ∈ J then y ⟨j, h⟩ else 0, fun j hj => ?_, ?_⟩
      · simp only [hj, dite_true]
        exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm y ⟨j, hj⟩).trans hy
      · funext j; simp [j.2]
  refine ⟨?_, fun x hx z hz j hj => by rw [hz j hj]; exact hx j hj, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab j hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
      _ = a * |x j| + b * |y j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr <;> [exact hx j hj; exact hy j hj]
      _ = 1 := by rw [mul_one, mul_one, hab]
  · rw [hbase]; exact isCompact_closedBall _ _
  · rw [hbase]
    exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos)
  · rw [hbase, one_smul]
    intro y hy
    simp only [Set.mem_neg, Metric.mem_closedBall, dist_zero_right, norm_neg] at hy ⊢
    exact hy

end LemmaD1Existence

end HighDimSparseThin
end EmpiricalProcess
