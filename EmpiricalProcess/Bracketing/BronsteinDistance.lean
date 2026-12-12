/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.BronsteinSharp
import EmpiricalProcess.Bracketing.SmoothFunctions

/-!
# Bronštein's sharp Hausdorff entropy bound for convex sets (Lemma 2.7.12)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.7.4,
Lemma 2.7.12 and Corollary 2.7.13 (p. 243). Lemma 2.7.12 states Bronštein's bound
`log N(ε, 𝒞, h) ≍ ε^{−(d − 1)/2}` for the Hausdorff metric on the compact convex subsets of a
bounded subset of `ℝ^d`, `d ≥ 2`, and refers to Bronštein (1976), Dudley (1984) and Dudley
(2014), Theorem 8.25, for the proof. This file proves the upper bound, with an explicit
constant, and so discharges the hypothesis `SharpHausdorffEntropyConvex n A` of
`Bracketing/BronsteinSharp.lean` for every `n ≥ 2`. The lower bound is
`le_log_card_of_hausdorffNet_convex`.

## Main results

* `hausdorffEDist_le_of_abs_infDist_sub_le_cubeShell`: for nonempty compact convex
  `K, L ⊆ B(0, 1) ⊆ ℝ^n`, the Hausdorff distance is at most the uniform distance between the
  distance functions `d(·, K)` and `d(·, L)` on the boundary of the cube `[−3, 3]^n`.
* `infDist_cubeFacePoint_mem_jetClass`: on each face of the cube, `d(·, K)` is `C^{1,1}` with
  constants independent of `K` (a member of the jet class with `m = 1`, `α = 2`).
* `exists_hausdorffNet_convex_of_faceDist`: an explicit Hausdorff net at scale `δ²` of the
  compact convex subsets of the unit ball of `ℝ^{d+1}`, with
  `log #S ≲ log(1/δ) + δ^{−d}`, every `d ≥ 0`.
* `sharpHausdorffEntropyConvex_bronsteinConst`, `sharpHausdorffEntropyConvex_bronsteinConst_pred`,
  `exists_sharpHausdorffEntropyConvex`: **Lemma 2.7.12, sharp upper bound**:
  `SharpHausdorffEntropyConvex n (bronsteinConst (n − 1))` for every `n ≥ 2`.
* `lpBracketingNumber_convexBodies_le_sharp`: **Corollary 2.7.13** with Bronštein's exponent,
  `log N_[](η, 𝒞, L_p(Q)) ≤ bronsteinConst (d − 1) (2R/ε)^{(d − 1)/2}` for `η > (κ K₀ ε)^{1/p}`,
  `d ≥ 2`, with no hypothesis.

The consequences for convex functions (Corollary 2.7.15 without the logarithm) are in
`Literature/ConvexRegressionBronstein.lean`.

## Method

The proof is not one of the cited ones (the book gives no proof). A nonempty compact convex
`K ⊆ B(0, 1) ⊆ ℝ^{d+1}` is encoded by its distance function `d(·, K)` on the boundary of the
cube `[−3, 3]^{d+1}`:

* if `p ∈ K` is at distance `D` from `L`, with nearest point `q ∈ L`, the ray from `q` through
  `p` meets the cube boundary at a point `x` with `d(x, L) − d(x, K) ≥ D`; so the Hausdorff
  distance is bounded by the uniform distance of the distance functions on the shell;
* the shell is at distance `≥ 2` from `K`, and there `d(·, K)` lies between its tangent plane
  (convexity) and the tangent paraboloid with curvature `1/(2 d(x, K))`, while its gradient, the
  unit outer normal `(x − π x)/‖x − π x‖` (`π` the nearest-point map), is `2`-Lipschitz; on each
  of the `2(d + 1)` faces, parametrized by `[−3, 3]^d`, it is therefore `C^{1,1}` uniformly in
  `K`.

Theorem 2.7.1 (`exists_supNet_jetClass_box`, smoothness `α = 2` in `d` variables, whose
counting argument codes the jets along a chained net with `O(1)` choices per net point) gives
uniform nets of size `log N ≲ log(1/δ) + δ^{−d}` at radius `≍ δ²` on each face; one convex body
is chosen for each combination of the face approximants. With `ε ≍ δ²` this is
`log N(ε) ≲ log(1/ε) + ε^{−d/2}`, and for `d ≥ 1` the logarithm is absorbed.

## Deviations from the book

* The lemma is stated for the unit ball, `0 < ε ≤ 1`, as in `SharpHausdorffEntropyConvex`;
  other balls follow by scaling (`SharpHausdorffEntropyConvex.exists_net`).
* The constant `bronsteinConst d` is explicit and far from optimal.
* The net of `exists_hausdorffNet_convex_of_faceDist` consists of compact convex subsets of the
  ball (the empty set and members of the class), and the construction works for `d = 0` too,
  where it gives the order `log(1/ε)` (the sharp hypothesis is false in `ℝ^1`).

## Book findings

None.
-/

namespace EmpiricalProcess

open Set Metric
open scoped ENNReal RealInnerProductSpace

section DistanceFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The distance to a set is the distance to a nearest point (in the variational form). -/
theorem infDist_eq_norm_sub_of_nearest {K : Set E} {x v : E} (hvK : v ∈ K)
    (hv : ∀ y ∈ K, ⟪x - v, y - v⟫ ≤ 0) : infDist x K = ‖x - v‖ := by
  refine le_antisymm ((infDist_le_dist_of_mem hvK).trans_eq (dist_eq_norm _ _)) ?_
  refine (le_infDist ⟨v, hvK⟩).2 fun y hy => ?_
  rw [dist_eq_norm]
  exact norm_sub_le_of_nearest hv hy

/-- **The distance function lies above its tangent plane.** If `v` is the nearest point of
`K` to `x ≠ v` and `u = (x − v)/‖x − v‖`, then `d(y, K) ≥ d(x, K) + ⟪u, y − x⟫`. -/
theorem inner_sub_le_infDist_sub {K : Set E} {x v : E} (hvK : v ∈ K)
    (hv : ∀ y ∈ K, ⟪x - v, y - v⟫ ≤ 0) (hxv : x ≠ v) (y : E) :
    ⟪‖x - v‖⁻¹ • (x - v), y - x⟫ ≤ infDist y K - infDist x K := by
  rw [infDist_eq_norm_sub_of_nearest hvK hv]
  have hn : 0 < ‖x - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hxv)
  have : ⟪‖x - v‖⁻¹ • (x - v), y - x⟫ + ‖x - v‖ ≤ infDist y K := by
    refine (le_infDist ⟨v, hvK⟩).2 fun z hz => ?_
    rw [dist_eq_norm, real_inner_smul_left]
    have h1 := hv z hz
    have h2 : ⟪x - v, y - z⟫ ≤ ‖x - v‖ * ‖y - z‖ := real_inner_le_norm _ _
    have e : ⟪x - v, y - z⟫ = ⟪x - v, y - x⟫ + ‖x - v‖ ^ 2 - ⟪x - v, z - v⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right, ← inner_sub_right]
      congr 1; abel
    have key : ⟪x - v, y - x⟫ + ‖x - v‖ ^ 2 ≤ ‖x - v‖ * ‖y - z‖ := by linarith
    rw [inv_mul_eq_div, div_add' _ _ _ hn.ne', div_le_iff₀ hn]
    nlinarith
  linarith

/-- **The distance function lies below a tangent paraboloid.** If `v` is the nearest point of
`K` to `x ≠ v` and `u = (x − v)/‖x − v‖`, then
`d(y, K) ≤ d(x, K) + ⟪u, y − x⟫ + ‖y − x‖²/(2 d(x, K))`. -/
theorem infDist_sub_le_inner_add {K : Set E} {x v : E} (hvK : v ∈ K)
    (hv : ∀ y ∈ K, ⟪x - v, y - v⟫ ≤ 0) (hxv : x ≠ v) (y : E) :
    infDist y K - infDist x K ≤
      ⟪‖x - v‖⁻¹ • (x - v), y - x⟫ + ‖y - x‖ ^ 2 / (2 * ‖x - v‖) := by
  rw [infDist_eq_norm_sub_of_nearest hvK hv]
  have hn : 0 < ‖x - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hxv)
  have hy : infDist y K ≤ ‖(x - v) + (y - x)‖ := by
    refine (infDist_le_dist_of_mem hvK).trans_eq ?_
    rw [dist_eq_norm]; congr 1; abel
  set a := x - v
  set h := y - x
  set t := ⟪‖a‖⁻¹ • a, h⟫ + ‖h‖ ^ 2 / (2 * ‖a‖) with ht
  have ht2 : 2 * ‖a‖ * t = 2 * ⟪a, h⟫ + ‖h‖ ^ 2 := by
    rw [ht, real_inner_smul_left]
    field_simp
  have hsq : ‖a + h‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, h⟫ + ‖h‖ ^ 2 := norm_add_sq_real a h
  have hS0 : 0 ≤ ‖a‖ + t := by
    have : 0 ≤ 2 * ‖a‖ * (‖a‖ + t) := by nlinarith [sq_nonneg ‖a + h‖]
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this
  have hle : ‖a + h‖ ≤ ‖a‖ + t := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hS0 two_ne_zero).1 ?_
    nlinarith [sq_nonneg t]
  linarith

/-- Normalization is Lipschitz away from the origin:
`‖a/‖a‖ − b/‖b‖‖ ≤ 2‖a − b‖/‖a‖` for `a ≠ 0` (and any `b`, with `0/‖0‖ = 0`). -/
theorem norm_inv_smul_sub_inv_smul_le {a : E} (b : E) (ha : a ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 : ‖‖a‖⁻¹ • a - ‖a‖⁻¹ • b‖ = ‖a - b‖ / ‖a‖ := by
    rw [← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  have h2 : ‖‖a‖⁻¹ • b - ‖b‖⁻¹ • b‖ ≤ ‖a - b‖ / ‖a‖ := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    rcases eq_or_ne b 0 with rfl | hb
    · simp only [norm_zero, mul_zero]; positivity
    have hbn : 0 < ‖b‖ := norm_pos_iff.2 hb
    rw [inv_sub_inv hn.ne' hbn.ne', abs_div, abs_mul, abs_of_pos hn, abs_of_pos hbn,
      div_mul_eq_mul_div, mul_div_mul_right _ _ hbn.ne']
    gcongr
    exact (abs_norm_sub_norm_le b a).trans_eq (norm_sub_rev b a)
  calc ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ ‖‖a‖⁻¹ • a - ‖a‖⁻¹ • b‖ + ‖‖a‖⁻¹ • b - ‖b‖⁻¹ • b‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖a - b‖ / ‖a‖ + ‖a - b‖ / ‖a‖ := by rw [h1]; gcongr
    _ = 2 * ‖a - b‖ / ‖a‖ := by ring

/-- **The unit outer normal of the distance function is Lipschitz away from the set.** If `v`,
`v'` are the nearest points of a convex set `K` to `x`, `x'` and `‖x − v‖ ≥ r > 0`, then the unit
vectors `(x − v)/‖x − v‖` and `(x' − v')/‖x' − v'‖` differ by at most `4‖x − x'‖/r`. -/
theorem norm_unitNormal_sub_le {K : Set E} {x x' v v' : E} (hvK : v ∈ K)
    (hv : ∀ y ∈ K, ⟪x - v, y - v⟫ ≤ 0) (hv'K : v' ∈ K) (hv' : ∀ y ∈ K, ⟪x' - v', y - v'⟫ ≤ 0)
    {r : ℝ} (hr : 0 < r) (hxr : r ≤ ‖x - v‖) :
    ‖‖x - v‖⁻¹ • (x - v) - ‖x' - v'‖⁻¹ • (x' - v')‖ ≤ 4 * ‖x - x'‖ / r := by
  have hxv : x - v ≠ 0 := norm_pos_iff.1 (hr.trans_le hxr)
  refine (norm_inv_smul_sub_inv_smul_le _ hxv).trans ?_
  have hvv := norm_sub_le_of_nearest_nearest hv hvK hv' hv'K
  have hsub : ‖(x - v) - (x' - v')‖ ≤ 2 * ‖x - x'‖ := by
    have : (x - v) - (x' - v') = (x - x') - (v - v') := by abel
    rw [this]
    linarith [norm_sub_le (x - x') (v - v')]
  rw [div_le_div_iff₀ (hr.trans_le hxr) hr]
  nlinarith [norm_nonneg (x - x'), norm_nonneg ((x - v) - (x' - v'))]

end DistanceFunction

section Face

variable {d : ℕ}

/-- The point of `ℝ^{d+1}` obtained by inserting the value `s` as the `i`-th coordinate of
`y ∈ ℝ^d`; for `|s| = 3` and `y ∈ [−3, 3]^d` these are the points of the face `{xᵢ = s}` of the
cube `[−3, 3]^{d+1}`. -/
noncomputable def cubeFacePoint (i : Fin (d + 1)) (s : ℝ) (y : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.insertNth i s y)

@[simp] theorem cubeFacePoint_apply_same (i : Fin (d + 1)) (s : ℝ) (y : Fin d → ℝ) :
    cubeFacePoint i s y i = s := by
  simp [cubeFacePoint]

@[simp] theorem cubeFacePoint_apply_succAbove (i : Fin (d + 1)) (s : ℝ) (y : Fin d → ℝ)
    (c : Fin d) : cubeFacePoint i s y (i.succAbove c) = y c := by
  simp [cubeFacePoint]

/-- Inner products with increments within a face only see the free coordinates. -/
theorem inner_cubeFacePoint_sub (i : Fin (d + 1)) (s : ℝ) (x y : Fin d → ℝ)
    (w : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪w, cubeFacePoint i s y - cubeFacePoint i s x⟫ = ∑ c, (y - x) c * w (i.succAbove c) := by
  rw [PiLp.inner_apply, Fin.sum_univ_succAbove _ i]
  simp

/-- Increments within a face: `‖X(y) − X(x)‖ ≤ √d ‖y − x‖_∞`. -/
theorem norm_cubeFacePoint_sub_le (i : Fin (d + 1)) (s : ℝ) (x y : Fin d → ℝ) :
    ‖cubeFacePoint i s y - cubeFacePoint i s x‖ ≤ Real.sqrt d * ‖y - x‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_succAbove _ i,
    ← Real.sqrt_sq (norm_nonneg (y - x)), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  simp only [PiLp.sub_apply, cubeFacePoint_apply_same, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, cubeFacePoint_apply_succAbove, zero_add]
  calc ∑ c, ‖y c - x c‖ ^ 2 ≤ ∑ _c : Fin d, ‖y - x‖ ^ 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        gcongr
        exact norm_le_pi_norm (y - x) c
    _ = d * ‖y - x‖ ^ 2 := by simp

/-- Points of a face of the cube `[−3, 3]^{d+1}` have Euclidean norm at least `3`. -/
theorem three_le_norm_cubeFacePoint (i : Fin (d + 1)) {s : ℝ} (hs : |s| = 3) (y : Fin d → ℝ) :
    3 ≤ ‖cubeFacePoint i s y‖ := by
  have := PiLp.norm_apply_le (cubeFacePoint i s y) i
  rwa [cubeFacePoint_apply_same, Real.norm_eq_abs, hs] at this

/-- Points of a face of the cube `[−3, 3]^{d+1}` have Euclidean norm at most `3√(d + 1)`. -/
theorem norm_cubeFacePoint_le (i : Fin (d + 1)) {s : ℝ} (hs : |s| ≤ 3) {y : Fin d → ℝ}
    (hy : ‖y‖ ≤ 3) : ‖cubeFacePoint i s y‖ ≤ 3 * Real.sqrt (d + 1) := by
  rw [EuclideanSpace.norm_eq, show (3 : ℝ) = Real.sqrt (3 ^ 2) by
    rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  have hb : ∀ j, ‖cubeFacePoint i s y j‖ ^ 2 ≤ 3 ^ 2 := by
    intro j
    refine Fin.succAboveCases i ?_ (fun c => ?_) j
    · rw [cubeFacePoint_apply_same, Real.norm_eq_abs, sq_abs]
      nlinarith [abs_nonneg s, sq_abs s]
    · rw [cubeFacePoint_apply_succAbove]
      gcongr
      exact (norm_le_pi_norm y c).trans hy
  calc ∑ j, ‖cubeFacePoint i s y j‖ ^ 2 ≤ ∑ _j : Fin (d + 1), (3 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun j _ => hb j
    _ = 3 ^ 2 * (d + 1) := by simp; ring

end Face

section FaceJet

variable {d : ℕ}

/-- `√(d + 1) ≤ d + 1`. -/
theorem sqrt_natCast_add_one_le (d : ℕ) : Real.sqrt (d + 1) ≤ d + 1 := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- **The distance function of a convex body restricted to a face of the cube is `C^{1,1}`.**
Let `K` be a nonempty compact convex subset of the closed unit ball of `ℝ^{d+1}`, and let
`X(y) = (y₁, …, s, …, y_d)` (`s` in the `i`-th place, `|s| = 3`) parametrize a face of the cube
`[−3, 3]^{d+1}`. Then `y ↦ d(X(y), K)` lies in the jet class of order `m = 1`, smoothness
`α = 2`, with bound `3(d + 1) + 1` and constant `2(d + 1)` on `[−3, 3]^d` (sup norm), the jet
being the free coordinates of the unit outer normal `(X − π X)/‖X − π X‖`, `π` the nearest-point
map of `K`. The points of the face are at distance `≥ 2` from `K`, where the distance function
is convex and has a Lipschitz gradient. -/
theorem infDist_cubeFacePoint_mem_jetClass {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hne : K.Nonempty) (hcpt : IsCompact K) (hK : Convex ℝ K) (hK1 : K ⊆ closedBall 0 1)
    (i : Fin (d + 1)) {s : ℝ} (hs : |s| = 3) :
    (fun y => infDist (cubeFacePoint i s y) K) ∈
      jetClass (closedBall (0 : Fin d → ℝ) 3) 1 2 (3 * (d + 1) + 1) (2 * (d + 1)) := by
  classical
  choose π hπK hπ using exists_nearest_convex hne hcpt.isComplete hK
  set X := cubeFacePoint i s with hX
  set ν : (Fin d → ℝ) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun y => ‖X y - π (X y)‖⁻¹ • (X y - π (X y)) with hν
  have hfar : ∀ y, 2 ≤ ‖X y - π (X y)‖ := fun y => by
    have h3 := three_le_norm_cubeFacePoint i hs y
    have h1 : ‖π (X y)‖ ≤ 1 := mem_closedBall_zero_iff.1 (hK1 (hπK _))
    linarith [norm_sub_norm_le (X y) (π (X y))]
  have hne' : ∀ y, X y ≠ π (X y) := fun y h => by
    have := hfar y
    rw [← sub_eq_zero] at h
    rw [h, norm_zero] at this
    linarith
  have hν1 : ∀ y, ‖ν y‖ = 1 := fun y => by
    simp only [hν]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.2 (sub_ne_zero.2 (hne' y))
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨fun n c y => if h : n = 0 then infDist (X y) K else
    ν y (i.succAbove (c ⟨0, Nat.pos_of_ne_zero h⟩)), fun x _ => rfl, ?_, ?_⟩
  · intro n hn c y hy
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
    · simp only [dite_true]
      rw [abs_of_nonneg infDist_nonneg]
      obtain ⟨z, hz⟩ := hne
      have hsq := sqrt_natCast_add_one_le d
      calc infDist (X y) K ≤ dist (X y) z := infDist_le_dist_of_mem hz
        _ ≤ ‖X y‖ + ‖z‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
        _ ≤ 3 * Real.sqrt (d + 1) + 1 :=
          add_le_add (norm_cubeFacePoint_le i hs.le (mem_closedBall_zero_iff.1 hy))
            (mem_closedBall_zero_iff.1 (hK1 hz))
        _ ≤ 3 * (d + 1) + 1 := by linarith
    · simp only [one_ne_zero, dite_false]
      have := PiLp.norm_apply_le (ν y) (i.succAbove (c ⟨0, Nat.one_pos⟩))
      rw [Real.norm_eq_abs, hν1] at this
      linarith
  · intro k hk a x hx y hy
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · simp [jetTaylor, Finset.sum_range_succ]
      have hsum : ∑ b : Fin 1 → Fin d, (y (b 0) - x (b 0)) *
          ν x (i.succAbove (consTuple 1 b a 0)) = ⟪ν x, X y - X x⟫ := by
        rw [hX, inner_cubeFacePoint_sub]
        simp only [consTuple, Fin.cons_zero, Pi.sub_apply]
        exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun b => rfl
      rw [hsum]
      have hl := inner_sub_le_infDist_sub (hπK (X x)) (hπ (X x)) (hne' x) (X y)
      have hu := infDist_sub_le_inner_add (hπK (X x)) (hπ (X x)) (hne' x) (X y)
      have hXd := norm_cubeFacePoint_sub_le i s x y
      have hsq : ‖X y - X x‖ ^ 2 ≤ d * ‖y - x‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hXd 2
        rwa [mul_pow, Real.sq_sqrt hd0] at this
      have hq : ‖X y - X x‖ ^ 2 / (2 * ‖X x - π (X x)‖) ≤ d * ‖y - x‖ ^ 2 / 4 := by
        calc ‖X y - X x‖ ^ 2 / (2 * ‖X x - π (X x)‖) ≤ ‖X y - X x‖ ^ 2 / 4 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [hfar x])
          _ ≤ d * ‖y - x‖ ^ 2 / 4 := by gcongr
      have hfin : (d : ℝ) * ‖y - x‖ ^ 2 / 4 ≤ 2 * (d + 1) * ‖y - x‖ ^ 2 := by
        have := sq_nonneg ‖y - x‖
        nlinarith
      rw [abs_le]
      constructor <;> nlinarith
    · simp [jetTaylor]
      have hn := norm_unitNormal_sub_le (hπK (X y)) (hπ (X y)) (hπK (X x)) (hπ (X x))
        two_pos (hfar y)
      have hc := PiLp.norm_apply_le (ν y - ν x) (i.succAbove (a 0))
      rw [Real.norm_eq_abs, PiLp.sub_apply] at hc
      have hXd := norm_cubeFacePoint_sub_le i s x y
      have hsd : Real.sqrt d ≤ d + 1 :=
        (Real.sqrt_le_sqrt (by linarith)).trans (sqrt_natCast_add_one_le d)
      have h21 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [h21, Real.rpow_one]
      have : consTuple 0 (default : Fin 0 → Fin d) a = a := rfl
      rw [this]
      calc |ν y (i.succAbove (a 0)) - ν x (i.succAbove (a 0))| ≤ ‖ν y - ν x‖ := hc
        _ ≤ 4 * ‖X y - X x‖ / 2 := hn
        _ ≤ 4 * (Real.sqrt d * ‖y - x‖) / 2 := by gcongr
        _ ≤ 2 * (d + 1) * ‖y - x‖ := by
          have := norm_nonneg (y - x)
          nlinarith

end FaceJet

section Hausdorff

variable {n : ℕ}

/-- **The distance function on the cube shell controls the Hausdorff distance, one side.** Let
`K, L ⊆ B(0, 1) ⊆ ℝ^n`, `L` nonempty, compact and convex, and suppose that
`d(x, L) − d(x, K) ≤ η` for every point `x` of the boundary of the cube `[−3, 3]^n`, where
`η ≥ 0`. Then every point of `K` is within `η` of `L`. For `p ∈ K` with nearest point `q ∈ L`,
the ray from `q` through `p` meets the shell at a point `x = q + t(p − q)/‖p − q‖`, `t ≥ 2`, with
`d(x, L) = t` and `d(x, K) ≤ t − ‖p − q‖`. -/
theorem infEDist_le_of_infDist_sub_le_cubeShell {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hLne : L.Nonempty) (hLc : IsCompact L) (hLv : Convex ℝ L) (hK1 : K ⊆ closedBall 0 1)
    (hL1 : L ⊆ closedBall 0 1) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ x : EuclideanSpace ℝ (Fin n), (∀ j, |x j| ≤ 3) → (∃ i, |x i| = 3) →
      infDist x L - infDist x K ≤ η) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ K) :
    infEDist p L ≤ ENNReal.ofReal η := by
  obtain ⟨q, hqL, hq⟩ := exists_nearest_convex hLne hLc.isComplete hLv p
  refine (infEDist_le_edist_of_mem hqL).trans ?_
  rw [edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_ne p q with hpq | hpq
  · rw [hpq, sub_self, norm_zero]; exact hη
  set D := ‖p - q‖ with hD
  have hD0 : 0 < D := norm_pos_iff.2 (sub_ne_zero.2 hpq)
  set ν := D⁻¹ • (p - q) with hν
  have hν1 : ‖ν‖ = 1 := by
    rw [hν, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hD0.ne']
  have hpν : p - q = D • ν := by rw [hν, smul_smul, mul_inv_cancel₀ hD0.ne', one_smul]
  have hq1 : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.1 (hL1 hqL)
  have hp1 : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.1 (hK1 hp)
  have hD2 : D ≤ 2 := by linarith [norm_sub_le p q]
  obtain ⟨t, ht, hbox, i, hi⟩ := exists_ray_mem_cubeShell (R := 1) (ρ := 3) (by norm_num) hq1 hν1
  have hxL : t ≤ infDist (q + t • ν) L := by
    refine (le_infDist hLne).2 fun z hz => ?_
    have h1 := hq z hz
    have h2 : ⟪ν, q + t • ν - z⟫ ≤ ‖q + t • ν - z‖ := by
      have := real_inner_le_norm ν (q + t • ν - z)
      rwa [hν1, one_mul] at this
    have e : ⟪ν, q + t • ν - z⟫ = t - D⁻¹ * ⟪p - q, z - q⟫ := by
      have : q + t • ν - z = t • ν - (z - q) := by abel
      rw [this, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν1, hν,
        real_inner_smul_left]
      ring
    have h3 : 0 ≤ -(D⁻¹ * ⟪p - q, z - q⟫) := by
      rw [neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
    rw [dist_eq_norm]
    linarith
  have hxK : infDist (q + t • ν) K ≤ t - D := by
    refine (infDist_le_dist_of_mem hp).trans_eq ?_
    rw [dist_eq_norm]
    have : q + t • ν - p = (t - D) • ν := by
      rw [sub_smul, ← hpν]; abel
    rw [this, norm_smul, hν1, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have := h (q + t • ν) hbox ⟨i, hi⟩
  linarith

/-- **The distance function on the cube shell controls the Hausdorff distance.** If `K`, `L`
are nonempty compact convex subsets of the closed unit ball of `ℝ^n` and
`|d(x, K) − d(x, L)| ≤ η` on the boundary of the cube `[−3, 3]^n`, then the Hausdorff distance
between `K` and `L` is at most `η`. -/
theorem hausdorffEDist_le_of_abs_infDist_sub_le_cubeShell
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKne : K.Nonempty) (hKc : IsCompact K)
    (hKv : Convex ℝ K) (hLne : L.Nonempty) (hLc : IsCompact L) (hLv : Convex ℝ L)
    (hK1 : K ⊆ closedBall 0 1) (hL1 : L ⊆ closedBall 0 1) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ x : EuclideanSpace ℝ (Fin n), (∀ j, |x j| ≤ 3) → (∃ i, |x i| = 3) →
      |infDist x K - infDist x L| ≤ η) :
    hausdorffEDist K L ≤ ENNReal.ofReal η :=
  hausdorffEDist_le_of_infEDist
    (fun _ hp => infEDist_le_of_infDist_sub_le_cubeShell hLne hLc hLv hK1 hL1 hη
      (fun x hx hi => by have := h x hx hi; rw [abs_sub_comm] at this; exact (abs_le.1 this).2)
      hp)
    (fun _ hp => infEDist_le_of_infDist_sub_le_cubeShell hKne hKc hKv hL1 hK1 hη
      (fun x hx hi => (abs_le.1 (h x hx hi)).2) hp)

end Hausdorff

section Net

variable {d : ℕ}

/-- The value `±3` of the fixed coordinate on the face `{xᵢ = ±3}` of the cube `[−3, 3]^{d+1}`
indexed by `b : Bool`. -/
def cubeFaceValue (b : Bool) : ℝ := if b then 3 else -3

theorem abs_cubeFaceValue (b : Bool) : |cubeFaceValue b| = 3 := by
  cases b <;> simp [cubeFaceValue]

/-- Every point of the boundary of the cube `[−3, 3]^{d+1}` lies on one of its `2(d + 1)`
faces. -/
theorem exists_cubeFacePoint_eq {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : ∀ j, |x j| ≤ 3)
    (hi : ∃ i, |x i| = 3) : ∃ (F : Fin (d + 1) × Bool) (y : Fin d → ℝ),
      y ∈ closedBall (0 : Fin d → ℝ) 3 ∧ cubeFacePoint F.1 (cubeFaceValue F.2) y = x := by
  obtain ⟨i, hi⟩ := hi
  have hb : ∃ b, x i = cubeFaceValue b := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3)).1 hi with h | h
    · exact ⟨true, by simp [cubeFaceValue, h]⟩
    · exact ⟨false, by simp [cubeFaceValue, h]⟩
  obtain ⟨b, hb⟩ := hb
  refine ⟨(i, b), fun c => x (i.succAbove c), ?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun c => by
      rw [Real.norm_eq_abs]; exact hx _
  · ext j
    refine Fin.succAboveCases i ?_ (fun c => ?_) j
    · simp [hb]
    · simp

/-- The number of jet coordinates of order `≤ 1` in `d` variables is `d + 1`. -/
theorem card_jetIndex_one (d : ℕ) : Fintype.card (Σ n : Fin (1 + 1), Fin n → Fin d) = d + 1 := by
  simp [Fintype.card_sigma, Fin.sum_univ_two, add_comm]

/-- **Hausdorff nets of convex bodies from uniform nets of distance functions** (the upper bound
of van der Vaart and Wellner (2023), Lemma 2.7.12, p. 243, at scale `δ²`). For `d ≥ 0` and
`0 < δ ≤ 1` there is a finite family `S` of compact convex subsets of the closed unit ball of
`ℝ^{d+1}` such that every compact convex subset of the ball is within Hausdorff distance
`4(d + 1)(2 + e^d) δ²` of a member of `S`, and
`#S ≤ 1 + (Λ^{d+1} B^{(6/δ + 2)^d})^{2(d + 1)}`, with
`Λ = 2(3(d + 1) + 1)/(2(d + 1)δ²) + 2` and `B = (2⌈4 + e^{2d}⌉ + 1)^{d+1}`.

The method: a nonempty compact convex `K ⊆ B(0, 1)` is determined, up to Hausdorff distance
`η`, by its distance function `d(·, K)` on the boundary of the cube `[−3, 3]^{d+1}` up to `η`
(`hausdorffEDist_le_of_abs_infDist_sub_le_cubeShell`). On each of the `2(d + 1)` faces the
distance function is `C^{1,1}` with uniform constants (`infDist_cubeFacePoint_mem_jetClass`),
so Theorem 2.7.1 (`exists_supNet_jetClass_box`, `α = 2`, in `d` variables) gives a uniform
`(2 + e^d) 2(d + 1) δ²`-net on each face; the face nets are combined, and one convex body is
chosen for each combination of face approximants. -/
theorem exists_hausdorffNet_convex_of_faceDist (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ S : Finset (Set (EuclideanSpace ℝ (Fin (d + 1)))),
      (∀ C ∈ S, IsCompact C ∧ Convex ℝ C ∧ C ⊆ closedBall 0 1) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin (d + 1))), IsCompact K → Convex ℝ K →
        K ⊆ closedBall 0 1 → ∃ C ∈ S,
          hausdorffEDist K C ≤ ENNReal.ofReal (4 * (d + 1) * (2 + Real.exp d) * δ ^ 2)) ∧
      (S.card : ℝ) ≤ 1 + ((2 * (3 * (d + 1) + 1) / (2 * (d + 1) * δ ^ 2) + 2) ^ (d + 1) *
        (((2 * ⌈(4 : ℝ) + Real.exp (2 * d)⌉₊ + 1) ^ (d + 1) : ℕ) : ℝ) ^ ((6 / δ + 2) ^ d)) ^
          (2 * (d + 1)) := by
  classical
  set A : Set (Fin d → ℝ) := closedBall 0 3 with hAdef
  set M : ℝ := 3 * (d + 1) + 1 with hM
  set L : ℝ := 2 * (d + 1) with hL
  set 𝒦 : Set (Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    {K | K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 1} with h𝒦
  set g : Set (EuclideanSpace ℝ (Fin (d + 1))) → Fin (d + 1) × Bool → (Fin d → ℝ) → ℝ :=
    fun K F y => infDist (cubeFacePoint F.1 (cubeFaceValue F.2) y) K with hg
  have hjet : ∀ F, (fun K => g K F) '' 𝒦 ⊆ jetClass A 1 2 M L := by
    rintro F _ ⟨K, ⟨hne, hc, hv, h1⟩, rfl⟩
    exact infDist_cubeFacePoint_mem_jetClass hne hc hv h1 F.1 (abs_cubeFaceValue F.2)
  have hAc : IsPreconnected A := (convex_closedBall _ _).isPreconnected
  have hA : ∀ x ∈ A, ∀ i, |x i - (0 : Fin d → ℝ) i| ≤ 3 := fun x hx i => by
    have := (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 hx)
    simpa [Real.norm_eq_abs] using this
  have hnet := fun F => exists_supNet_jetClass_box hAc (by norm_num) hA (m := 1)
    (by norm_num) (by positivity : 0 ≤ M) (by positivity : 0 < L) hδ hδ1 (hjet F)
  choose S _ hScard hSnet using hnet
  set r : ℝ := (2 + Real.exp d) * L * δ ^ (2 : ℝ) with hr
  let Φ : Set (EuclideanSpace ℝ (Fin (d + 1))) → (F : Fin (d + 1) × Bool) → ((Fin d → ℝ) → ℝ) :=
    fun K F => if h : ∃ f ∈ S F, ∀ y ∈ A, |g K F y - f y| ≤ r then h.choose else 0
  have hΦ : ∀ K ∈ 𝒦, ∀ F, Φ K F ∈ S F ∧ ∀ y ∈ A, |g K F y - Φ K F y| ≤ r := by
    intro K hK F
    have h : ∃ f ∈ S F, ∀ y ∈ A, |g K F y - f y| ≤ r := hSnet F _ ⟨K, hK, rfl⟩
    simp only [Φ, h, dite_true]
    exact h.choose_spec
  obtain ⟨R, hR𝒦, hRcard, hRrep⟩ := exists_finset_reps Φ 𝒦 (Fintype.piFinset S)
    (fun K hK => Fintype.mem_piFinset.2 fun F => (hΦ K hK F).1)
  refine ⟨insert ∅ R, ?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_insert.1 hC with rfl | hC
    · exact ⟨isCompact_empty, convex_empty, empty_subset _⟩
    · obtain ⟨-, hc, hv, h1⟩ := hR𝒦 hC
      exact ⟨hc, hv, h1⟩
  · intro K hc hv h1
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.mem_insert_self _ _, by rw [hausdorffEDist_self]; exact bot_le⟩
    have hK : K ∈ 𝒦 := ⟨hne, hc, hv, h1⟩
    obtain ⟨K', hK'R, hK'⟩ := hRrep K hK
    have hK'𝒦 := hR𝒦 hK'R
    obtain ⟨hne', hc', hv', h1'⟩ := id hK'𝒦
    refine ⟨K', Finset.mem_insert_of_mem hK'R, ?_⟩
    have h2r : 2 * r = 4 * (d + 1) * (2 + Real.exp d) * δ ^ 2 := by
      rw [hr, hL, Real.rpow_two]; ring
    rw [← h2r]
    refine hausdorffEDist_le_of_abs_infDist_sub_le_cubeShell hne hc hv hne' hc' hv' h1 h1'
      (by positivity) fun x hx hi => ?_
    obtain ⟨F, y, hy, rfl⟩ := exists_cubeFacePoint_eq hx hi
    have e1 := (hΦ K hK F).2 y hy
    have e2 := (hΦ K' hK'𝒦 F).2 y hy
    rw [hK'] at e2
    have e3 := abs_sub_le (g K F y) (Φ K F y) (g K' F y)
    rw [abs_sub_comm (Φ K F y)] at e3
    simp only [hg] at e1 e2 e3 ⊢
    linarith
  · have hN := card_jetIndex_one d
    have hc1 : ((insert ∅ R).card : ℝ) ≤ 1 + ((Fintype.piFinset S).card : ℝ) := by
      have h1 : ((insert ∅ R).card : ℝ) ≤ R.card + 1 := by
        exact_mod_cast Finset.card_insert_le (∅ : Set (EuclideanSpace ℝ (Fin (d + 1)))) R
      have h2 : (R.card : ℝ) ≤ (Fintype.piFinset S).card := by exact_mod_cast hRcard
      linarith
    refine hc1.trans (add_le_add le_rfl ?_)
    rw [Fintype.card_piFinset, Nat.cast_prod]
    have hb : ∀ F, ((S F).card : ℝ) ≤
        (2 * (3 * (d + 1) + 1) / (2 * (d + 1) * δ ^ 2) + 2) ^ (d + 1) *
        (((2 * ⌈(4 : ℝ) + Real.exp (2 * d)⌉₊ + 1) ^ (d + 1) : ℕ) : ℝ) ^ ((6 / δ + 2) ^ d) := by
      intro F
      have := hScard F
      rw [hN, Real.rpow_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by rw [Real.rpow_two]; norm_num,
        show (2 : ℝ) * 3 = 6 by norm_num] at this
      exact this
    calc ∏ F, ((S F).card : ℝ) ≤ ∏ _F : Fin (d + 1) × Bool,
          (2 * (3 * (d + 1) + 1) / (2 * (d + 1) * δ ^ 2) + 2) ^ (d + 1) *
          (((2 * ⌈(4 : ℝ) + Real.exp (2 * d)⌉₊ + 1) ^ (d + 1) : ℕ) : ℝ) ^ ((6 / δ + 2) ^ d) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun F _ => hb F
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, hM, hL]
          ring

end Net

section Sharp

/-- The explicit constant of Bronštein's sharp bound in `ℝ^{d+1}` produced by
`sharpHausdorffEntropyConvex_bronsteinConst`:
`log 2 + 2(d + 1)((d + 1)(8(3(d + 1) + 1)(2 + e^d) + 4) + (8√(8(d + 1)(2 + e^d)))^d log B)` with
`B = (2⌈4 + e^{2d}⌉ + 1)^{d+1}`. -/
noncomputable def bronsteinConst (d : ℕ) : ℝ :=
  Real.log 2 + 2 * (d + 1) * ((d + 1) * (8 * (3 * (d + 1) + 1) * (2 + Real.exp d) + 4) +
    (8 * Real.sqrt (8 * (d + 1) * (2 + Real.exp d))) ^ d *
      Real.log (((2 * ⌈(4 : ℝ) + Real.exp (2 * d)⌉₊ + 1) ^ (d + 1) : ℕ) : ℝ))

theorem bronsteinConst_nonneg (d : ℕ) : 0 ≤ bronsteinConst d := by
  unfold bronsteinConst
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hB : 0 ≤ Real.log (((2 * ⌈(4 : ℝ) + Real.exp (2 * d)⌉₊ + 1) ^ (d + 1) : ℕ) : ℝ) :=
    Real.log_natCast_nonneg _
  positivity

/-- **Lemma 2.7.12, sharp upper bound (Bronštein's theorem)** (van der Vaart and Wellner (2023),
p. 243; Bronštein (1976); Dudley (2014), Theorem 8.25). For `d ≥ 1` the compact convex subsets
of the closed unit ball of `ℝ^{d+1}` satisfy `SharpHausdorffEntropyConvex (d + 1) A` with the
explicit constant `A = bronsteinConst d`: for `0 < ε ≤ 1` there is a finite family `S` with
every compact convex `K ⊆ B(0, 1)` within Hausdorff distance `< ε` of a member of `S`, and
`log #S ≤ A (1/ε)^{d/2}`.

Proof: `exists_hausdorffNet_convex_of_faceDist` at `δ² = ε/(8(d + 1)(2 + e^d))`; the count is
`log #S ≲ log(1/ε) + δ^{−d}`, and `log(1/ε) ≤ 2 (1/ε)^{1/2} ≤ 2 (1/ε)^{d/2}` for `d ≥ 1`.
The proof is not the book's (the book cites Bronštein (1976) and Dudley without proof): the
convex body is encoded by its distance function on the boundary of a cube, which is `C^{1,1}`
there, and the counting argument of Theorem 2.7.1 for smoothness `α = 2` in `d` variables gives
the order `δ^{−d} = ε^{−d/2}`. -/
theorem sharpHausdorffEntropyConvex_bronsteinConst {d : ℕ} (hd : 1 ≤ d) :
    SharpHausdorffEntropyConvex (d + 1) (bronsteinConst d) := by
  intro ε hε hε1
  rw [Nat.add_sub_cancel]
  set c : ℝ := 2 + Real.exp d with hc
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc3 : 3 ≤ c := by
    have := Real.add_one_le_exp (d : ℝ)
    linarith
  set k : ℝ := 8 * (d + 1) * c with hk
  have hk1 : 1 ≤ k := by nlinarith
  have hk0 : 0 < k := by linarith
  set δ := Real.sqrt (ε / k) with hδdef
  have hδ : 0 < δ := Real.sqrt_pos.2 (div_pos hε hk0)
  have hεk : ε / k ≤ 1 := (div_le_one hk0).2 (hε1.trans hk1)
  have hδ1 : δ ≤ 1 := Real.sqrt_le_one.2 hεk
  have hδ2 : δ ^ 2 = ε / k := Real.sq_sqrt (div_pos hε hk0).le
  obtain ⟨S, -, hnet, hcard⟩ := exists_hausdorffNet_convex_of_faceDist d hδ hδ1
  refine ⟨S, fun K hK hKc hK1 => ?_, ?_⟩
  · obtain ⟨C, hC, h⟩ := hnet K hK hKc hK1
    refine ⟨C, hC, h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 ?_)⟩
    rw [hδ2, hk, ← hc]
    have : 4 * (d + 1) * c * (ε / (8 * (d + 1) * c)) = ε / 2 := by field_simp; ring
    rw [show 4 * ((d : ℝ) + 1) * c * (ε / (8 * (d + 1) * c)) = 4 * (d + 1) * c *
      (ε / (8 * (d + 1) * c)) from rfl] at this
    linarith
  · set w := Real.sqrt (1 / ε) with hw
    have hw1 : 1 ≤ w := Real.one_le_sqrt.2 ((one_le_div hε).2 hε1)
    have hwd : w ≤ w ^ d := le_self_pow₀ hw1 (by omega)
    have hW1 : 1 ≤ w ^ d := one_le_pow₀ hw1
    set M : ℝ := 3 * (d + 1) + 1 with hM
    have hM0 : 0 < M := by positivity
    set Λ := 2 * M / (2 * (d + 1) * δ ^ 2) + 2 with hΛ
    have hΛe : Λ = 8 * M * c / ε + 2 := by
      rw [hΛ, hδ2, hk]
      field_simp
    have hΛ1 : 1 ≤ Λ := by
      rw [hΛe]
      have : 0 ≤ 8 * M * c / ε := by positivity
      linarith
    set b : ℝ := (((2 * ⌈(4 : ℝ) + Real.exp (2 * d)⌉₊ + 1) ^ (d + 1) : ℕ) : ℝ) with hb
    have hb1 : 1 ≤ b := by rw [hb]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
    set E := (6 / δ + 2) ^ d with hE
    have hE0 : 0 ≤ E := by positivity
    set P := (Λ ^ (d + 1) * b ^ E) ^ (2 * (d + 1)) with hP
    have hbE : 1 ≤ b ^ E := Real.one_le_rpow hb1 hE0
    have hP1 : 1 ≤ P := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ1) hbE)
    have hcard2 : (S.card : ℝ) ≤ 2 * P := by linarith
    have hlogP : Real.log P = 2 * (d + 1) * ((d + 1) * Real.log Λ + E * Real.log b) := by
      rw [hP, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_rpow (by linarith)]
      push_cast
      ring
    have hlogΛ : Real.log Λ ≤ 8 * M * c + 2 + 2 * w := by
      have h1 : Λ ≤ (8 * M * c + 2) * (1 / ε) := by
        rw [hΛe]
        have : 2 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
        rw [mul_one_div, add_div]
        linarith
      have h2 : Real.log Λ ≤ Real.log (8 * M * c + 2) + Real.log (1 / ε) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by linarith) h1
      have h3 : Real.log (8 * M * c + 2) ≤ 8 * M * c + 2 := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 8 * M * c + 2)
        linarith
      have h4 : Real.log (1 / ε) ≤ 2 * w := by
        have e : 1 / ε = w ^ 2 := (Real.sq_sqrt (by positivity)).symm
        rw [e, Real.log_pow]
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < w)
        push_cast
        linarith
      linarith
    have hEb : E ≤ (8 * Real.sqrt k) ^ d * w ^ d := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have hinv : 1 / δ = Real.sqrt k * w := by
        rw [hδdef, hw, ← Real.sqrt_mul hk0.le, mul_one_div, one_div, ← Real.sqrt_inv, inv_div]
      have h1 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
      have h6 : 6 / δ = 6 * (1 / δ) := by ring
      rw [h6, hinv] at *
      nlinarith
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg (bronsteinConst_nonneg d) (by positivity)
    have hlog : Real.log S.card ≤ Real.log 2 + Real.log P := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by exact_mod_cast hpos) hcard2
    rw [hlogP] at hlog
    have hlogb : 0 ≤ Real.log b := Real.log_nonneg hb1
    have t1 : (d + 1) * Real.log Λ ≤ (d + 1) * (8 * M * c + 4) * w ^ d := by
      have a1 : 8 * M * c + 2 ≤ (8 * M * c + 2) * w ^ d :=
        le_mul_of_one_le_right (by positivity) hW1
      have a2 : 8 * M * c + 2 + 2 * w ≤ (8 * M * c + 4) * w ^ d := by
        have : (8 * M * c + 4) * w ^ d = (8 * M * c + 2) * w ^ d + 2 * w ^ d := by ring
        linarith
      have a3 := mul_le_mul_of_nonneg_left (hlogΛ.trans a2) (by positivity : (0 : ℝ) ≤ d + 1)
      linarith [mul_assoc ((d : ℝ) + 1) (8 * M * c + 4) (w ^ d)]
    have t2 : E * Real.log b ≤ (8 * Real.sqrt k) ^ d * Real.log b * w ^ d := by
      have := mul_le_mul_of_nonneg_right hEb hlogb
      linarith [this]
    have t3 : Real.log 2 ≤ Real.log 2 * w ^ d := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    rw [bronsteinConst, ← hc, ← hk, ← hM, ← hb]
    calc Real.log S.card
        ≤ Real.log 2 + 2 * (d + 1) * ((d + 1) * Real.log Λ + E * Real.log b) := hlog
      _ ≤ Real.log 2 * w ^ d + 2 * (d + 1) * ((d + 1) * (8 * M * c + 4) * w ^ d +
          (8 * Real.sqrt k) ^ d * Real.log b * w ^ d) :=
          add_le_add t3 (mul_le_mul_of_nonneg_left (add_le_add t1 t2) (by positivity))
      _ = _ := by ring

/-- **Bronštein's theorem in every dimension `n ≥ 2`** (van der Vaart and Wellner (2023),
Lemma 2.7.12, upper bound, p. 243): `SharpHausdorffEntropyConvex n (bronsteinConst (n − 1))`.
This discharges the hypothesis of `Bracketing/BronsteinSharp.lean`; it is false for `n = 1`. -/
theorem sharpHausdorffEntropyConvex_bronsteinConst_pred {n : ℕ} (hn : 2 ≤ n) :
    SharpHausdorffEntropyConvex n (bronsteinConst (n - 1)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact sharpHausdorffEntropyConvex_bronsteinConst (by omega)

/-- **Bronštein's sharp Hausdorff entropy bound holds** for every `n ≥ 2` (Lemma 2.7.12, upper
bound, p. 243): some constant `A` satisfies `SharpHausdorffEntropyConvex n A`. -/
theorem exists_sharpHausdorffEntropyConvex {n : ℕ} (hn : 2 ≤ n) :
    ∃ A, SharpHausdorffEntropyConvex n A :=
  ⟨_, sharpHausdorffEntropyConvex_bronsteinConst_pred hn⟩

end Sharp

section Corollary

open MeasureTheory
open scoped NNReal

variable {d : ℕ}

/-- **Corollary 2.7.13** (van der Vaart and Wellner (2023), p. 243), with Bronštein's sharp
exponent and no hypothesis. Let `d ≥ 2`, `0 < ε ≤ R`, `0 < p < ∞`, and let `Q` be a finite
measure on `ℝ^d` with `Q(s) ≤ κ λ(s)` for measurable `s`. Let `𝒞` be the class of indicators of
the compact convex subsets of the Euclidean ball of radius `R`. Then for every
`η > (κ K₀ ε)^{1/p}`, with `K₀ = 2d · 5^d (6√d R)^{d − 1} λ(B(0, 1))`, the bracketing number
`N_[](η, 𝒞, L_p(Q))` is finite and
`log N_[](η, 𝒞, L_p(Q)) ≤ bronsteinConst (d − 1) · (2R/ε)^{(d − 1)/2}`. Taking `ε ≍ η^p` gives
the book's `log N_[](η, 𝒞, L_p(Q)) ≲ η^{−(d − 1)p/2}`.

Deviations from the book: the area bound is proved (`volume_thickening_diff_innerParallel_le`),
`Q` need only satisfy `Q ≤ κλ`, and the constants are explicit. It is
`lpBracketingNumber_convexBodies_le_of_sharp` with Bronštein's bound discharged by
`sharpHausdorffEntropyConvex_bronsteinConst_pred`. -/
theorem lpBracketingNumber_convexBodies_le_sharp (hd : 2 ≤ d) {R ε : ℝ} (hε : 0 < ε)
    (hεR : ε ≤ R) {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure Q] {κ : ℝ≥0∞}
    (hQ : ∀ s, MeasurableSet s → Q s ≤ κ * volume s) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    {η : ℝ≥0∞}
    (hη : (κ * (ENNReal.ofReal (2 * d * 5 ^ d * (6 * Real.sqrt d * R) ^ (d - 1) * ε) *
      volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))) ^ (1 / p.toReal) < η) :
    lpBracketingNumber Q p η ((fun K => K.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) ''
        {K | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 R}) ≠ ⊤ ∧
      Real.log (lpBracketingNumber Q p η
        ((fun K => K.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) ''
          {K | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 R})).toNat ≤
        bronsteinConst (d - 1) * Real.sqrt (2 * R / ε) ^ (d - 1) :=
  lpBracketingNumber_convexBodies_le_of_sharp (by omega)
    (sharpHausdorffEntropyConvex_bronsteinConst_pred hd) hε hεR hQ hp0 hptop hη

end Corollary

section Examples

open MeasureTheory

/-- Non-vacuity of `sharpHausdorffEntropyConvex_bronsteinConst`: in the plane, at `ε = 1/100`,
there is a finite Hausdorff `1/100`-net of the compact convex subsets of the unit disc with
`log #S ≤ 10 · bronsteinConst 1`. -/
example : ∃ S : Finset (Set (EuclideanSpace ℝ (Fin 2))),
    (∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → Convex ℝ K → K ⊆ closedBall 0 1 →
      ∃ C ∈ S, hausdorffEDist K C < ENNReal.ofReal (1 / 100)) ∧
    Real.log S.card ≤ bronsteinConst 1 * 10 := by
  obtain ⟨S, hS, hlog⟩ := sharpHausdorffEntropyConvex_bronsteinConst le_rfl (1 / 100)
    (by norm_num) (by norm_num)
  refine ⟨S, hS, hlog.trans_eq ?_⟩
  rw [show (1 : ℝ) / (1 / 100) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), pow_one]

/-- Non-vacuity of `exists_hausdorffNet_convex_of_faceDist`: it applies in every dimension,
including the line (`d = 0`), at `δ = 1/2`. -/
example : ∃ S : Finset (Set (EuclideanSpace ℝ (Fin (0 + 1)))),
    (∀ C ∈ S, IsCompact C ∧ Convex ℝ C ∧ C ⊆ closedBall 0 1) ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin (0 + 1))), IsCompact K → Convex ℝ K →
      K ⊆ closedBall 0 1 → ∃ C ∈ S, hausdorffEDist K C ≤
        ENNReal.ofReal (4 * ((0 : ℕ) + 1) * (2 + Real.exp (0 : ℕ)) * (1 / 2) ^ 2) := by
  obtain ⟨S, h1, h2, -⟩ := exists_hausdorffNet_convex_of_faceDist 0 (δ := 1 / 2) (by norm_num)
    (by norm_num)
  exact ⟨S, h1, h2⟩

/-- Non-vacuity of `lpBracketingNumber_convexBodies_le_sharp`: for Lebesgue measure on the unit
disc (`κ = 1`, `p = 1`, `ε = 1/10000`), every hypothesis holds, and the conclusion is the finite
bound `log N_[](1/2) ≤ bronsteinConst 1 · √20000`. -/
example :
    Real.log (lpBracketingNumber ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (closedBall 0 1)) 1 (ENNReal.ofReal (1 / 2))
      ((fun K => K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) ''
        {K | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 1})).toNat ≤
      bronsteinConst (2 - 1) * Real.sqrt (2 * 1 / (1 / 10000)) ^ (2 - 1) := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (closedBall 0 1)) := isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  refine (lpBracketingNumber_convexBodies_le_sharp (d := 2) le_rfl (R := 1)
    (ε := 1 / 10000) (by norm_num) (by norm_num) (κ := 1)
    (fun s _ => by rw [one_mul]; exact Measure.restrict_le_self s) one_ne_zero
    ENNReal.one_ne_top ?_).2
  rw [EuclideanSpace.volume_closedBall_fin_two, one_mul, ENNReal.toReal_one, div_one,
    ENNReal.rpow_one, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_
  have h2 : Real.sqrt (2 : ℕ) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  push_cast at h2 ⊢
  nlinarith [Real.pi_le_four, Real.sqrt_nonneg 2]

end Examples

end EmpiricalProcess
