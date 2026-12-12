/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Half-space description of a full-dimensional polytope with at most `card(V)^d` facets

Let `V ⊆ ℝ^ι` be finite, `d = card ι`, and suppose the convex hull `conv V` has nonempty interior.
Then `conv V` is the intersection of at most `card(V)^d` closed half-spaces `{z : nₖᵀz ≤ cₖ}`
with Euclidean unit normals `nₖ` (`exists_halfSpaces_eq_convexHull`). This is the classical
facet description of a full-dimensional polytope (Minkowski–Weyl), with the facet count used in
V. Chernozhukov, D. Chetverikov and K. Kato (2017), *Central limit theorems and bootstrap in high
dimensions*, Ann. Probab. 45(4), 2309–2352, display (37), p. 2338.

## Main results

* `exists_facet_of_notMem_convexHull`: if `x₀` is an interior point of `conv V` and
  `z ∉ conv V`, there are `d` points `t₁, …, t_d ∈ V` with `tᵢ − x₀` linearly independent and a
  vector `a` with `(tᵢ − x₀)ᵀa = 1` for all `i`, `(v − x₀)ᵀa ≤ 1` for all `v ∈ V` and
  `(z − x₀)ᵀa > 1`: a facet hyperplane `{y : (y − x₀)ᵀa = 1}` spanned by `d` points of `V`
  separates `z` from `V`.
* `exists_halfSpaces_eq_convexHull`: the half-space description with at most `card(V)^d`
  half-spaces, all normals of Euclidean length one.
* `stdSimplex_interior_convexHull_nonempty`, `exists_halfSpaces_eq_convexHull_stdSimplex`:
  the vertex set `{0, e₁, …, e_d}` of the standard simplex satisfies the hypothesis, so its hull
  is the intersection of at most `(d + 1)^d` unit-normal half-spaces.

## Route

Fix an interior point `x₀` and let `P = {a : (v − x₀)ᵀa ≤ 1 for all v ∈ V}` (the polar of
`conv V − x₀`). It is closed and convex, and bounded because a ball around `x₀` lies in `conv V`;
so it is compact. If `z ∉ conv V`, the separation theorem gives `a ∈ P` with `(z − x₀)ᵀa > 1`,
and by the Krein–Milman theorem there is an extreme point `e` of `P` with `(z − x₀)ᵀe > 1`.
At an extreme point the active vectors `{v − x₀ : (v − x₀)ᵀe = 1}` span `ℝ^ι` (otherwise a
nonzero direction orthogonal to them moves `e` both ways inside `P`), so `d` of them form a
basis, and `e` is the unique solution of `(tᵢ − x₀)ᵀe = 1`. Indexing the candidate half-spaces
by the `card(V)^d` maps `ι → V` (each tuple `t` determines at most one vector
`a_t = M_t⁻¹ 𝟙`, `M_t` the matrix with rows `tᵢ − x₀`) gives the count.

The count is by ordered tuples; the sharper count `C(card V, d)` by subsets is not formalized.
-/

namespace EmpiricalProcess
namespace PolytopeFacets

open Matrix Finset Filter Topology

variable {ι : Type*} [Fintype ι]

/-- A half-space `{a : wᵀa ≤ r}` is convex. -/
theorem convex_dotProduct_le (w : ι → ℝ) (r : ℝ) : Convex ℝ {a : ι → ℝ | w ⬝ᵥ a ≤ r} :=
  convex_halfSpace_le (IsLinearMap.mk (dotProduct_add w) (fun c x => dotProduct_smul c w x)) r

/-- A half-space `{a : wᵀa ≤ r}` is closed. -/
theorem isClosed_dotProduct_le (w : ι → ℝ) (r : ℝ) : IsClosed {a : ι → ℝ | w ⬝ᵥ a ≤ r} :=
  isClosed_le (show Continuous fun a : ι → ℝ => ∑ i, w i * a i from
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)) continuous_const

/-- The half-space `{y : (y − x₀)ᵀa ≤ 1}` written as `{y : aᵀy ≤ 1 + aᵀx₀}`. -/
theorem setOf_sub_dotProduct_le (x₀ a : ι → ℝ) :
    {y : ι → ℝ | (y - x₀) ⬝ᵥ a ≤ 1} = {y | a ⬝ᵥ y ≤ 1 + a ⬝ᵥ x₀} := by
  ext y
  simp only [Set.mem_ofPred_eq, sub_dotProduct, dotProduct_comm y a, dotProduct_comm x₀ a]
  constructor <;> intro h <;> linarith

/-- If `(v − x₀)ᵀa ≤ 1` on `V`, then on `conv V`. -/
theorem sub_dotProduct_le_of_mem_convexHull {V : Finset (ι → ℝ)} {x₀ a : ι → ℝ}
    (h : ∀ v ∈ V, (v - x₀) ⬝ᵥ a ≤ 1) {y : ι → ℝ}
    (hy : y ∈ convexHull ℝ (V : Set (ι → ℝ))) : (y - x₀) ⬝ᵥ a ≤ 1 := by
  have hsub : convexHull ℝ (V : Set (ι → ℝ)) ⊆ {y | (y - x₀) ⬝ᵥ a ≤ 1} := by
    rw [setOf_sub_dotProduct_le]
    refine convexHull_min (fun v hv => ?_) (convex_dotProduct_le a _)
    have := h v hv
    rw [← setOf_sub_dotProduct_le] at *
    exact this
  exact hsub hy

/-- The polar of `conv V − x₀`: the set `{a : (v − x₀)ᵀa ≤ 1 for all v ∈ V}` of normals of
half-spaces `{y : (y − x₀)ᵀa ≤ 1}` containing `V`. -/
def facetPolar (V : Finset (ι → ℝ)) (x₀ : ι → ℝ) : Set (ι → ℝ) :=
  {a | ∀ v ∈ V, (v - x₀) ⬝ᵥ a ≤ 1}

/-- `facetPolar V x₀` is an intersection of finitely many half-spaces. -/
theorem facetPolar_eq_biInter (V : Finset (ι → ℝ)) (x₀ : ι → ℝ) :
    facetPolar V x₀ = ⋂ v ∈ V, {a | (v - x₀) ⬝ᵥ a ≤ 1} := by
  ext a; simp [facetPolar]

/-- `facetPolar V x₀` is convex. -/
theorem convex_facetPolar (V : Finset (ι → ℝ)) (x₀ : ι → ℝ) :
    Convex ℝ (facetPolar V x₀) := by
  rw [facetPolar_eq_biInter]; exact convex_iInter₂ fun v _ => convex_dotProduct_le _ _

/-- `facetPolar V x₀` is closed. -/
theorem isClosed_facetPolar (V : Finset (ι → ℝ)) (x₀ : ι → ℝ) :
    IsClosed (facetPolar V x₀) := by
  rw [facetPolar_eq_biInter]; exact isClosed_biInter fun v _ => isClosed_dotProduct_le _ _

/-- The polar of `conv V − x₀` is bounded when `x₀` is an interior point of `conv V`. -/
theorem isBounded_facetPolar {V : Finset (ι → ℝ)} {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ interior (convexHull ℝ (V : Set (ι → ℝ)))) :
    Bornology.IsBounded (facetPolar V x₀) := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2 / r, fun a ha => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  have key : ∀ s : ℝ, |s| < r → s * a j ≤ 1 := fun s hs => by
    have hy : x₀ + s • (Pi.single j 1 : ι → ℝ) ∈ convexHull ℝ (V : Set (ι → ℝ)) := by
      apply interior_subset; apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Pi.norm_single,
        norm_one, mul_one, Real.norm_eq_abs]
      exact hs
    have := sub_dotProduct_le_of_mem_convexHull ha hy
    rwa [add_sub_cancel_left, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at this
  have h1 := key (r / 2) (by rw [abs_of_pos (by positivity)]; linarith)
  have h2 := key (-(r / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  rw [le_div_iff₀ hr]
  rcases abs_cases (a j) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith

/-- **Separation.** If `x₀ ∈ conv V` and `z ∉ conv V`, some `a` satisfies `(v − x₀)ᵀa ≤ 1` on
`V` and `(z − x₀)ᵀa > 1`. -/
theorem exists_mem_facetPolar_lt {V : Finset (ι → ℝ)} {x₀ z : ι → ℝ}
    (hx₀ : x₀ ∈ convexHull ℝ (V : Set (ι → ℝ))) (hz : z ∉ convexHull ℝ (V : Set (ι → ℝ))) :
    ∃ a ∈ facetPolar V x₀, 1 < (z - x₀) ⬝ᵥ a := by
  classical
  have hcl : IsClosed (convexHull ℝ (V : Set (ι → ℝ))) :=
    (V.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨f, u, hf, hfz⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl hz
  set fv : ι → ℝ := fun i => f (fun j => if i = j then 1 else 0) with hfv_def
  have hfv : ∀ y, f y = y ⬝ᵥ fv := fun y => by
    have := LinearMap.pi_apply_eq_sum_univ (f : (ι → ℝ) →ₗ[ℝ] ℝ) y
    simpa [dotProduct, fv] using this
  have hx₀u := hf x₀ hx₀
  have hpos : 0 < u - f x₀ := by linarith
  refine ⟨(u - f x₀)⁻¹ • fv, fun v hv => ?_, ?_⟩
  · rw [dotProduct_smul, smul_eq_mul, sub_dotProduct, ← hfv, ← hfv, inv_mul_le_iff₀ hpos]
    have := hf v (subset_convexHull ℝ _ hv)
    linarith
  · rw [dotProduct_smul, smul_eq_mul, sub_dotProduct, ← hfv, ← hfv, lt_inv_mul_iff₀ hpos]
    linarith

/-- **Active constraints at an extreme point span.** If `e` is an extreme point of
`facetPolar V x₀`, the vectors `v − x₀` (`v ∈ V`) with `(v − x₀)ᵀe = 1` span `ℝ^ι`. -/
theorem span_active_eq_top {V : Finset (ι → ℝ)} {x₀ e : ι → ℝ}
    (he : e ∈ (facetPolar V x₀).extremePoints ℝ) :
    Submodule.span ℝ {w | ∃ v ∈ V, w = v - x₀ ∧ w ⬝ᵥ e = 1} = ⊤ := by
  classical
  rw [mem_extremePoints] at he
  obtain ⟨heP, hext⟩ := he
  by_contra hne
  obtain ⟨g, hg0, hgker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  set d : ι → ℝ := fun i => g (fun j => if i = j then 1 else 0) with hd_def
  have hgd : ∀ y, g y = y ⬝ᵥ d := fun y => by
    simpa [dotProduct, d] using LinearMap.pi_apply_eq_sum_univ g y
  have hd0 : d ≠ 0 := by
    intro h; apply hg0; ext y; simp [hgd, h]
  have hact : ∀ v ∈ V, (v - x₀) ⬝ᵥ e = 1 → (v - x₀) ⬝ᵥ d = 0 := fun v hv h1 => by
    rw [← hgd]; exact hgker (Submodule.subset_span ⟨v, hv, rfl, h1⟩)
  have hev : ∀ v ∈ V, ∀ᶠ ε in 𝓝 (0 : ℝ),
      (v - x₀) ⬝ᵥ (e + ε • d) ≤ 1 ∧ (v - x₀) ⬝ᵥ (e - ε • d) ≤ 1 := by
    intro v hv
    by_cases h1 : (v - x₀) ⬝ᵥ e = 1
    · refine Filter.Eventually.of_forall fun ε => ?_
      simp [dotProduct_add, dotProduct_sub, dotProduct_smul, h1, hact v hv h1]
    · have hlt : (v - x₀) ⬝ᵥ e < 1 := lt_of_le_of_ne (heP v hv) h1
      have hT : ∀ σ : ℝ, Tendsto (fun ε : ℝ => (v - x₀) ⬝ᵥ e + σ * ε * ((v - x₀) ⬝ᵥ d))
          (𝓝 0) (𝓝 ((v - x₀) ⬝ᵥ e)) := fun σ =>
        (by fun_prop : Continuous fun ε : ℝ => (v - x₀) ⬝ᵥ e + σ * ε * ((v - x₀) ⬝ᵥ d)).tendsto'
          0 _ (by simp)
      filter_upwards [(hT 1).eventually (gt_mem_nhds hlt), (hT (-1)).eventually (gt_mem_nhds hlt)]
        with ε h₁ h₂
      simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      constructor <;> linarith
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ V,
      (v - x₀) ⬝ᵥ (e + ε • d) ≤ 1 ∧ (v - x₀) ⬝ᵥ (e - ε • d) ≤ 1 :=
    ((Filter.eventually_all_finset V).2 hev).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hεpos⟩ := (hall.and self_mem_nhdsWithin).exists
  have hp : e + ε • d ∈ facetPolar V x₀ := fun v hv => (hε v hv).1
  have hm : e - ε • d ∈ facetPolar V x₀ := fun v hv => (hε v hv).2
  have hseg : e ∈ openSegment ℝ (e - ε • d) (e + ε • d) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext j; simp; ring⟩
  obtain ⟨h1, -⟩ := hext _ hm _ hp hseg
  have hεd : ε • d = 0 := sub_eq_self.1 h1
  exact hd0 ((smul_eq_zero.1 hεd).resolve_left (ne_of_gt hεpos))

/-- From a spanning set of active vectors, `card ι` linearly independent ones, indexed by `ι`. -/
theorem exists_linearIndependent_tuple {V : Finset (ι → ℝ)} {x₀ e : ι → ℝ}
    (hspan : Submodule.span ℝ {w | ∃ v ∈ V, w = v - x₀ ∧ w ⬝ᵥ e = 1} = ⊤) :
    ∃ t : ι → V, LinearIndependent ℝ (fun i => (t i : ι → ℝ) - x₀) ∧
      ∀ i, ((t i : ι → ℝ) - x₀) ⬝ᵥ e = 1 := by
  classical
  set A : Set (ι → ℝ) := {w | ∃ v ∈ V, w = v - x₀ ∧ w ⬝ᵥ e = 1}
  obtain ⟨b, hbA, hbspan, hbli⟩ := exists_linearIndependent ℝ A
  let B : Module.Basis b ℝ (ι → ℝ) :=
    Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan, hspan])
  let σ : ι ≃ b := (Pi.basisFun ℝ ι).indexEquiv B
  have hmem : ∀ i, ∃ v ∈ V, (σ i : ι → ℝ) = v - x₀ ∧ (σ i : ι → ℝ) ⬝ᵥ e = 1 :=
    fun i => hbA (σ i).2
  choose v hv hveq hve using hmem
  refine ⟨fun i => ⟨v i, hv i⟩, ?_, fun i => ?_⟩
  · have : (fun i => ((⟨v i, hv i⟩ : V) : ι → ℝ) - x₀) = (Subtype.val : b → ι → ℝ) ∘ σ := by
      funext i; simp [hveq]
    rw [this]; exact hbli.comp σ σ.injective
  · simp only; rw [← hveq]; exact hve i

/-- **A facet hyperplane spanned by `card ι` points of `V` separates a point outside the hull.**
If `x₀` is an interior point of `conv V` and `z ∉ conv V`, there are `t : ι → V` with
`(tᵢ − x₀)ᵢ` linearly independent and `a` with `(tᵢ − x₀)ᵀa = 1` for all `i`,
`(v − x₀)ᵀa ≤ 1` on `V` and `(z − x₀)ᵀa > 1`. -/
theorem exists_facet_of_notMem_convexHull (V : Finset (ι → ℝ)) {x₀ z : ι → ℝ}
    (hx₀ : x₀ ∈ interior (convexHull ℝ (V : Set (ι → ℝ))))
    (hz : z ∉ convexHull ℝ (V : Set (ι → ℝ))) :
    ∃ (t : ι → V) (a : ι → ℝ), LinearIndependent ℝ (fun i => (t i : ι → ℝ) - x₀) ∧
      (∀ i, ((t i : ι → ℝ) - x₀) ⬝ᵥ a = 1) ∧ (∀ v ∈ V, (v - x₀) ⬝ᵥ a ≤ 1) ∧
      1 < (z - x₀) ⬝ᵥ a := by
  have hPc : IsCompact (facetPolar V x₀) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_facetPolar V x₀)
      (isBounded_facetPolar hx₀)
  obtain ⟨a₀, ha₀, hza₀⟩ := exists_mem_facetPolar_lt (interior_subset hx₀) hz
  obtain ⟨e, he, hze⟩ : ∃ e ∈ (facetPolar V x₀).extremePoints ℝ, 1 < (z - x₀) ⬝ᵥ e := by
    by_contra! h
    have hsub : facetPolar V x₀ ⊆ {a | (z - x₀) ⬝ᵥ a ≤ 1} := by
      rw [← closure_convexHull_extremePoints hPc (convex_facetPolar V x₀)]
      exact closure_minimal (convexHull_min (fun e he => h e he) (convex_dotProduct_le _ _))
        (isClosed_dotProduct_le _ _)
    exact absurd (hsub ha₀) (not_le.2 hza₀)
  obtain ⟨t, hli, ht⟩ := exists_linearIndependent_tuple (span_active_eq_top he)
  exact ⟨t, e, hli, ht, (mem_extremePoints.1 he).1, hze⟩

/-- **Half-space description of a full-dimensional polytope with at most `card(V)^d` facets.**
If `V ⊆ ℝ^ι` is finite and `conv V` has nonempty interior, then `conv V` is the intersection of
at most `card(V)^(card ι)` closed half-spaces `{z : (n *ᵥ z)ₖ ≤ cₖ}` whose normals `nₖ` have
Euclidean length one. -/
theorem exists_halfSpaces_eq_convexHull (V : Finset (ι → ℝ))
    (hV : (interior (convexHull ℝ (V : Set (ι → ℝ)))).Nonempty) :
    ∃ (m : ℕ) (n : Matrix (Fin m) ι ℝ) (c : Fin m → ℝ), m ≤ V.card ^ Fintype.card ι ∧
      (∀ k, ∑ j, n k j ^ 2 = 1) ∧ convexHull ℝ (V : Set (ι → ℝ)) = {z | ∀ k, (n *ᵥ z) k ≤ c k} := by
  classical
  obtain ⟨x₀, hx₀⟩ := hV
  let M : (ι → V) → Matrix ι ι ℝ := fun t => Matrix.of fun i j => (t i : ι → ℝ) j - x₀ j
  let α : (ι → V) → ι → ℝ := fun t => (M t)⁻¹ *ᵥ (fun _ => 1)
  let S : Finset (ι → V) := univ.filter fun t => (∀ v ∈ V, (v - x₀) ⬝ᵥ α t ≤ 1) ∧ α t ≠ 0
  let nrm : (ι → V) → ℝ := fun t => √(∑ j, α t j ^ 2)
  have hsum : ∀ t, α t ≠ 0 → 0 < ∑ j, α t j ^ 2 := fun t ht => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ht
    exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj)))
      (Finset.single_le_sum (fun i _ => sq_nonneg (α t i)) (mem_univ j))
  have hnrm : ∀ t, α t ≠ 0 → 0 < nrm t := fun t ht => Real.sqrt_pos.2 (hsum t ht)
  have hS : ∀ t ∈ S, (∀ v ∈ V, (v - x₀) ⬝ᵥ α t ≤ 1) ∧ α t ≠ 0 := fun t ht =>
    (Finset.mem_filter.1 ht).2
  let e : Fin S.card ≃ S := S.equivFin.symm
  let n : Matrix (Fin S.card) ι ℝ := fun k j => α (e k) j / nrm (e k)
  let c : Fin S.card → ℝ := fun k => (1 + α (e k) ⬝ᵥ x₀) / nrm (e k)
  have hiff : ∀ k z, (n *ᵥ z) k ≤ c k ↔ (z - x₀) ⬝ᵥ α (e k) ≤ 1 := fun k z => by
    have hpos := hnrm _ (hS _ (e k).2).2
    have : (n *ᵥ z) k = (α (e k) ⬝ᵥ z) / nrm (e k) := by
      simp only [n, Matrix.mulVec, dotProduct, Finset.sum_div, div_mul_eq_mul_div]
    rw [this, div_le_div_iff_of_pos_right hpos, sub_dotProduct, dotProduct_comm z,
      dotProduct_comm x₀]
    constructor <;> intro h <;> linarith
  refine ⟨S.card, n, c, ?_, fun k => ?_, ?_⟩
  · calc S.card ≤ (univ : Finset (ι → V)).card := Finset.card_filter_le _ _
      _ = V.card ^ Fintype.card ι := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
  · have hpos := hsum _ (hS _ (e k).2).2
    simp only [n, div_pow]
    rw [← Finset.sum_div, Real.sq_sqrt hpos.le, div_self (ne_of_gt hpos)]
  · ext z
    simp only [Set.mem_ofPred_eq, hiff]
    constructor
    · exact fun hz k => sub_dotProduct_le_of_mem_convexHull (hS _ (e k).2).1 hz
    · intro hz
      by_contra hzc
      obtain ⟨t, a, hli, ht, hval, hgt⟩ := exists_facet_of_notMem_convexHull V hx₀ hzc
      have hunit : IsUnit (M t).det := by
        rw [← Matrix.isUnit_iff_isUnit_det]
        exact Matrix.linearIndependent_row_iff_isUnit.1 hli
      have hMa : M t *ᵥ a = fun _ => 1 := by
        funext i; exact ht i
      have hα : α t = a := by
        simp only [α]
        rw [← hMa, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      have ha0 : a ≠ 0 := by
        rintro rfl; simp at hgt; linarith
      have htS : t ∈ S := Finset.mem_filter.2 ⟨mem_univ _, by rw [hα]; exact ⟨hval, ha0⟩⟩
      have := hz (e.symm ⟨t, htS⟩)
      rw [Equiv.apply_symm_apply, hα] at this
      linarith

/-- **Non-vacuity.** The vertex set `{0, e₁, …, e_d}` of the standard simplex in `ℝ^ι` has a
convex hull with nonempty interior. -/
theorem stdSimplex_interior_convexHull_nonempty [DecidableEq ι] :
    (interior (convexHull ℝ ((insert 0 (univ.image fun j : ι => (Pi.single j 1 : ι → ℝ)) :
      Finset (ι → ℝ)) : Set (ι → ℝ)))).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top, Finset.coe_insert,
    affineSpan_insert_zero, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have : Submodule.span ℝ (Set.range fun j : ι => (Pi.single j 1 : ι → ℝ)) = ⊤ := by
    have h := (Pi.basisFun ℝ ι).span_eq
    rwa [show ⇑(Pi.basisFun ℝ ι) = fun j : ι => (Pi.single j 1 : ι → ℝ) from
      funext fun j => Pi.basisFun_apply ℝ ι j] at h
  rw [this]; rfl

/-- **Example.** The standard simplex `conv{0, e₁, …, e_d}` is the intersection of at most
`(d + 1)^d` half-spaces with unit normals. -/
theorem exists_halfSpaces_eq_convexHull_stdSimplex [DecidableEq ι] :
    ∃ (m : ℕ) (n : Matrix (Fin m) ι ℝ) (c : Fin m → ℝ),
      m ≤ (Fintype.card ι + 1) ^ Fintype.card ι ∧ (∀ k, ∑ j, n k j ^ 2 = 1) ∧
      convexHull ℝ ((insert 0 (univ.image fun j : ι => (Pi.single j 1 : ι → ℝ)) :
        Finset (ι → ℝ)) : Set (ι → ℝ)) = {z | ∀ k, (n *ᵥ z) k ≤ c k} := by
  obtain ⟨m, n, c, hm, hn, heq⟩ :=
    exists_halfSpaces_eq_convexHull _ (stdSimplex_interior_convexHull_nonempty (ι := ι))
  refine ⟨m, n, c, hm.trans (Nat.pow_le_pow_left ?_ _), hn, heq⟩
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact Finset.card_image_le.trans (by rw [Finset.card_univ])

end PolytopeFacets
end EmpiricalProcess
