/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Dugundji's extension theorem

J. Dugundji, *An extension of Tietze's theorem*, Pacific J. Math. 1 (1951), 353–367,
Theorem 4.1: a continuous map from a closed subset `A` of a metric space `X` into a locally
convex real topological vector space `E` extends to a continuous map `X → E` whose range lies in
the convex hull of `f(A)`.

## Main results

* `exists_continuous_extension_of_isClosed_of_nonempty` — Theorem 4.1 for a nonempty `A`:
  a continuous `g : X → E` with `g = f` on `A` and `g(X) ⊆ conv f(A)`.
* `exists_continuous_extension_of_isClosed` — Theorem 4.1 for any closed `A` (the range
  statement for nonempty `A`).
* `exists_continuous_extension_of_isClosed_of_convex` — the extension can be taken with values
  in any nonempty convex set `C ⊇ f(A)`.
* `exists_continuousMap_restrict_eq_of_isClosed` — the same for a continuous map `C(A, E)`
  defined only on the closed set `A`.

## Literature input

None: the theorem is proved here from Mathlib's partitions of unity on paracompact spaces.

## Proof route and deviations

* `X` is a pseudo-metric space (Dugundji: a metric space) and `E` a real topological vector
  space that is locally convex (Dugundji: a locally convex linear space); normed spaces are
  covered through Mathlib's instance `NormedSpace.toLocallyConvexSpace`. A map on `A` is encoded
  as a total map `f : X → E` with `ContinuousOn f A` (values off `A` are irrelevant), or as
  `f : C(A, E)` in `exists_continuousMap_restrict_eq_of_isClosed`.
* Dugundji builds the extension explicitly, from a locally finite open cover of `X \ A`
  refining a cover by balls, a partition of unity subordinate to it, and a point of `A` chosen
  near each member of the cover. Here the partition of unity is hidden in Mathlib's
  convex-valued selection theorem `exists_continuous_forall_mem_convex_of_local_const` (on the
  paracompact normal space `X \ A`), applied to the convex sets
  `t(y) = conv f(A ∩ B(y, 2 d(y, A)))`: each `y ∉ A` has a point `a ∈ A` with
  `d(y, a) < (3/2) d(y, A)`, and `f(a) ∈ t(y')` for all `y'` near `y`. Continuity at a point
  `a ∈ A` follows because for `y ∉ A` with `d(y, a)` small every point of
  `A ∩ B(y, 2 d(y, A))` is within `3 d(y, a)` of `a`, and convex neighbourhoods of `f(a)` contain
  the convex hull of the image of such points.
* For `A = ∅` the convex-hull statement is void (the hull is empty) and is stated only for
  nonempty `A`.
-/

namespace EmpiricalProcess

open Set Metric Filter Topology

section Dugundji

variable {X E : Type*} [PseudoMetricSpace X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **Dugundji's extension theorem** (Dugundji (1951), Theorem 4.1), nonempty case: if `A` is a
nonempty closed subset of a (pseudo-)metric space `X` and `f` is continuous on `A` with values in
a locally convex real topological vector space `E`, then there is a continuous `g : X → E` with
`g = f` on `A` and `g(x) ∈ conv f(A)` for every `x`. -/
theorem exists_continuous_extension_of_isClosed_of_nonempty {A : Set X} (hA : IsClosed A)
    (hne : A.Nonempty) {f : X → E} (hf : ContinuousOn f A) :
    ∃ g : X → E, Continuous g ∧ EqOn g f A ∧ ∀ x, g x ∈ convexHull ℝ (f '' A) := by
  classical
  -- the convex constraint sets on the complement of `A`
  have hloc : ∀ x : (Aᶜ : Set X), ∃ c : E, ∀ᶠ y : (Aᶜ : Set X) in 𝓝 x,
      c ∈ convexHull ℝ (f '' (A ∩ ball (y : X) (2 * infDist (y : X) A))) := by
    intro x
    have hd : 0 < infDist (x : X) A := (hA.notMem_iff_infDist_pos hne).1 x.2
    obtain ⟨a, haA, hxa⟩ := (infDist_lt_iff hne).1
      (show infDist (x : X) A < 3 / 2 * infDist (x : X) A by linarith)
    refine ⟨f a, ?_⟩
    filter_upwards [ball_mem_nhds x (show 0 < infDist (x : X) A / 10 by positivity)] with y hy
    rw [mem_ball, Subtype.dist_eq] at hy
    refine subset_convexHull ℝ _ (mem_image_of_mem f ⟨haA, ?_⟩)
    rw [mem_ball]
    have h1 := infDist_le_infDist_add_dist (x := (x : X)) (y := (y : X)) (s := A)
    have h2 := dist_triangle a (x : X) (y : X)
    have h3 := dist_comm (x : X) a
    have h4 := dist_comm (x : X) (y : X)
    linarith
  obtain ⟨g₀, hg₀⟩ := exists_continuous_forall_mem_convex_of_local_const
    (fun y => convex_convexHull ℝ _) hloc
  set g : X → E := fun x => if h : x ∈ A then f x else g₀ ⟨x, h⟩ with hg_def
  have hgA : ∀ x ∈ A, g x = f x := fun x hx => dite_eq_left hx
  have hgAc : ∀ x (hx : x ∉ A), g x = g₀ ⟨x, hx⟩ := fun x hx => dite_eq_right hx
  refine ⟨g, ?_, hgA, fun x => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ A
    · -- continuity at a point of `A`, through convex neighbourhoods of `f x`
      rw [ContinuousAt, hgA x hx]
      refine ((LocallyConvexSpace.convex_basis (𝕜 := ℝ) (f x)).tendsto_right_iff).2 ?_
      rintro V ⟨hV, hVc⟩
      obtain ⟨ε, hε, hεV⟩ := mem_nhdsWithin_iff.1 (hf x hx hV)
      filter_upwards [ball_mem_nhds x (show 0 < ε / 3 by positivity)] with y hy
      rw [mem_ball] at hy
      by_cases hyA : y ∈ A
      · rw [hgA y hyA]
        exact hεV ⟨mem_ball.2 (by linarith [dist_nonneg (x := y) (y := x)]), hyA⟩
      · rw [hgAc y hyA]
        refine convexHull_min ?_ hVc (hg₀ ⟨y, hyA⟩)
        rintro _ ⟨z, ⟨hzA, hz⟩, rfl⟩
        refine hεV ⟨?_, hzA⟩
        rw [mem_ball] at hz ⊢
        have h1 : infDist y A ≤ dist y x := infDist_le_dist_of_mem hx
        have h2 := dist_triangle z y x
        linarith
    · -- continuity on the open complement of `A`
      refine ContinuousOn.continuousAt ?_ (hA.isOpen_compl.mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      have he : Aᶜ.domRestrict g = g₀ := by
        ext ⟨y, hy⟩
        exact hgAc y hy
      rw [he]
      exact g₀.continuous
  · by_cases hx : x ∈ A
    · rw [hgA x hx]
      exact subset_convexHull ℝ _ (mem_image_of_mem f hx)
    · rw [hgAc x hx]
      exact convexHull_mono (image_mono inter_subset_left) (hg₀ ⟨x, hx⟩)

/-- **Dugundji's extension theorem** (Dugundji (1951), Theorem 4.1): if `A` is a closed subset
of a (pseudo-)metric space `X` and `f` is continuous on `A` with values in a locally convex real
topological vector space `E` (for instance a real normed space), then `f|_A` extends to a
continuous `g : X → E`; if `A` is nonempty, `g` takes values in the convex hull of `f(A)`. -/
theorem exists_continuous_extension_of_isClosed {A : Set X} (hA : IsClosed A) {f : X → E}
    (hf : ContinuousOn f A) :
    ∃ g : X → E, Continuous g ∧ EqOn g f A ∧
      (A.Nonempty → ∀ x, g x ∈ convexHull ℝ (f '' A)) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, continuous_const, fun _ hx => hx.elim,
      fun h => absurd h not_nonempty_empty⟩
  · obtain ⟨g, hg, hgf, hgC⟩ := exists_continuous_extension_of_isClosed_of_nonempty hA hne hf
    exact ⟨g, hg, hgf, fun _ => hgC⟩

/-- **Dugundji's extension theorem with values in a convex set** (a consequence of Dugundji
(1951), Theorem 4.1): if moreover `f` maps `A` into a nonempty convex set `C`, the extension can
be taken with values in `C`. -/
theorem exists_continuous_extension_of_isClosed_of_convex {A : Set X} (hA : IsClosed A)
    {f : X → E} (hf : ContinuousOn f A) {C : Set E} (hC : Convex ℝ C) (hCne : C.Nonempty)
    (hfC : MapsTo f A C) : ∃ g : X → E, Continuous g ∧ EqOn g f A ∧ ∀ x, g x ∈ C := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨c, hc⟩ := hCne
    exact ⟨fun _ => c, continuous_const, fun _ hx => hx.elim, fun _ => hc⟩
  · obtain ⟨g, hg, hgf, hgC⟩ := exists_continuous_extension_of_isClosed_of_nonempty hA hne hf
    exact ⟨g, hg, hgf, fun x => convexHull_min hfC.image_subset hC (hgC x)⟩

/-- **Dugundji's extension theorem for maps defined on the closed set** (Dugundji (1951),
Theorem 4.1, in its original form): every continuous `f : C(A, E)` on a closed subset `A` of a
(pseudo-)metric space `X` is the restriction of a continuous `g : C(X, E)`; if `A` is nonempty,
`g` takes values in the convex hull of the range of `f`. -/
theorem exists_continuousMap_restrict_eq_of_isClosed {A : Set X} (hA : IsClosed A)
    (f : C(A, E)) :
    ∃ g : C(X, E), g.restrict A = f ∧ (A.Nonempty → ∀ x, g x ∈ convexHull ℝ (range f)) := by
  classical
  set F : X → E := fun x => if h : x ∈ A then f ⟨x, h⟩ else 0 with hF_def
  have hFA : A.domRestrict F = f := by
    ext ⟨x, hx⟩
    exact dite_eq_left hx
  have hF : ContinuousOn F A := by
    rw [continuousOn_iff_continuous_domRestrict, hFA]
    exact f.continuous
  obtain ⟨g, hg, hgF, hgC⟩ := exists_continuous_extension_of_isClosed hA hF
  refine ⟨⟨g, hg⟩, ?_, fun hne x => ?_⟩
  · ext ⟨x, hx⟩
    show g x = f ⟨x, hx⟩
    rw [hgF hx]
    exact dite_eq_left hx
  · refine convexHull_mono ?_ (hgC hne x)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, (congrFun hFA ⟨y, hy⟩).symm⟩

end Dugundji

end EmpiricalProcess
