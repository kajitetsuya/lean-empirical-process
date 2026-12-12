/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Classes
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Hausdorff entropy of convex sets (Lemma 2.7.12, up to a logarithm) and Corollary 2.7.13 in
# every dimension

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.7.4,
Lemma 2.7.12 and Corollary 2.7.13 (p. 243). The book states Bronštein's bound
`log N(ε, 𝒞, h) ≍ ε^{−(d − 1)/2}` for the Hausdorff metric on the compact convex subsets of a
bounded set in `ℝ^d`, `d ≥ 2`, citing Bronštein (1976) and Dudley without proof, and derives
the bracketing bound `log N_[](ε, 𝒞, L_r(Q)) ≲ ε^{−(d − 1)r/2}` from it and from an area bound
`λ(C^ε ∖ εC) ≤ K₀ε` that it also states without proof. Here `ℝ^d` is `EuclideanSpace ℝ (Fin d)`
and the bounded set is a Euclidean ball `B(0, R)`.

## Main results

* `exists_polytope_hausdorffEDist_le`, `exists_polytope_euclidean`: polytope approximation
  (the Bronštein–Ivanov construction). A compact convex `K ⊆ B(0, R)` is within Hausdorff
  distance `8dR/m²` of the convex hull of at most `2d(m + 1)^{d − 1}` of its points.
* `exists_hausdorffNet_convex`: **Lemma 2.7.12, upper bound up to a logarithm**,
  `log N(ε) ≤ 3d² (6√d)^{d − 1} (R/ε)^{(d − 1)/2} log(10√d R/ε)` for `0 < ε ≤ R`, every
  `d ≥ 1`.
* `le_log_card_of_hausdorffNet_convex`: **Lemma 2.7.12, lower bound**,
  `log N(ε) ≥ log 2 · (R/(4d√d ε))^{(d − 1)/2}` for `0 < ε ≤ R/(4d√d)`.
* `volume_thickening_diff_innerParallel_le`: the area bound `λ(C^ε ∖ εC) ≤ K₀ε` of the proof
  of Corollary 2.7.13, uniformly over the compact convex `C ⊆ B(0, R)`, every `d ≥ 1`.
* `lpBracketingNumber_convexBodies_le`: **Corollary 2.7.13 up to a logarithm**, every `d ≥ 1`
  and every `L_p(Q)`, `0 < p < ∞`, `Q ≤ κλ`; it gives, with `ε ≍ η^p`,
  `log N_[](η, 𝒞, L_p(Q)) ≲ η^{−(d − 1)p/2} log(1/η)`.

## Method

For a unit vector `u` and a point `w ∈ K` maximizing `⟪u, ·⟫`, the ray `w + tu` leaves the cube
`[−2R, 2R]^d` at some `t ≥ R` through its boundary, which is covered by `2d(m + 1)^{d − 1}` grid
points. If `z` is a grid point within `δ` of the exit point and `x'` the nearest point of `K`
to `z`, then `t⟪u, w − x'⟫ ≤ δ²/2`; so the nearest points of the boundary grid span a polytope
within `δ²/(2R)` of `K`. This gives `≍ ε^{−(d − 1)/2}` vertices; rounding each vertex to a grid
of mesh `≍ ε` gives the entropy bound with the factor `log(1/ε)`. The lower bound uses the convex
hulls of subsets of grid points on a paraboloid. The same boundary grid covers the layer
`C^ε ∖ εC` by `≲ ε^{−(d − 1)}` balls of radius `≍ ε`, which gives the area bound.

## Deviations from the book

* The upper bound of Lemma 2.7.12, and hence Corollary 2.7.13, carry an extra factor
  `log(1/ε)`. The sharp bound (Bronštein (1976); Dudley (2014), Theorem 8.25) is proved, by
  another method, in `Bracketing/BronsteinDistance.lean`. For the bound with the logarithm,
  `d = 2` and `r = 2`, the bracketing integral is still finite
  (`η^{−1} log(1/η)` is integrable after the square root); the planar Donsker theorem
  (Example 2.10.29) is proved separately with the weaker exponent `5/3`.
* All constants are explicit and the library's; `d ≥ 1` is allowed (for `d = 1` both bounds are
  of order `log(1/ε)` and `1`), and the measure in Corollary 2.7.13 need only satisfy
  `Q(A) ≤ κλ(A)`.
-/

namespace EmpiricalProcess

open Set Metric
open scoped ENNReal RealInnerProductSpace

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every point has a nearest point in a nonempty complete convex set, characterized by the
variational inequality `⟪z − v, y − v⟫ ≤ 0` for `y ∈ K`. -/
theorem exists_nearest_convex {K : Set E} (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) (z : E) : ∃ v ∈ K, ∀ y ∈ K, ⟪z - v, y - v⟫ ≤ 0 := by
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc hK z
  exact ⟨v, hv, (norm_eq_iInf_iff_real_inner_le_zero hK hv).1 hmin⟩

/-- The key inequality of the polytope approximation. Let `w ∈ K` maximize `⟪u, ·⟫` over `K`,
and let `x'` be the nearest point of `K` to `z`. Then `t ⟪u, w − x'⟫ ≤ ‖w + t u − z‖² / 2`. -/
theorem mul_inner_sub_le_of_nearest {K : Set E} {w x' z u : E} {t : ℝ}
    (hx' : ∀ y ∈ K, ⟪z - x', y - x'⟫ ≤ 0) (hw : w ∈ K) :
    t * ⟪u, w - x'⟫ ≤ ‖w + t • u - z‖ ^ 2 / 2 := by
  have h1 := hx' w hw
  have heq : w + t • u - z = (w - x') + (t • u - (z - x')) := by abel
  have h2 : ⟪w - x', t • u - (z - x')⟫ = t * ⟪u, w - x'⟫ - ⟪z - x', w - x'⟫ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm (z - x'),
      real_inner_comm u]
  rw [heq, norm_add_sq_real, h2]
  nlinarith [sq_nonneg ‖w - x'‖, sq_nonneg ‖t • u - (z - x')‖]

/-- **Polytope approximation of a convex body** (the Bronštein–Ivanov construction). Let `K` be a
nonempty compact convex set in a real inner product space and `Z` a nonempty finite set such
that, whenever `w ∈ K` maximizes `⟪u, ·⟫` over `K` for a unit vector `u`, some point `w + t u`
with `t ≥ t₀` lies within `δ` of `Z`. Let `F` be the set of nearest points in `K` of the points
of `Z`. Then `conv F ⊆ K` and every point of `K` lies within `δ² / (2 t₀)` of `conv F`; so the
Hausdorff distance between `K` and the polytope `conv F` with at most `#Z` vertices is at most
`δ² / (2 t₀)`. -/
theorem exists_polytope_hausdorffEDist_le {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hK : Convex ℝ K) (Z : Finset E) (hZ : Z.Nonempty) {δ t₀ : ℝ} (ht₀ : 0 < t₀)
    (hland : ∀ w ∈ K, ∀ u : E, ‖u‖ = 1 → (∀ y ∈ K, ⟪u, y⟫ ≤ ⟪u, w⟫) →
      ∃ t, t₀ ≤ t ∧ ∃ z ∈ Z, ‖w + t • u - z‖ ≤ δ) :
    ∃ F : Finset E, (F : Set E) ⊆ K ∧ F.card ≤ Z.card ∧ F.Nonempty ∧
      hausdorffEDist K (convexHull ℝ (F : Set E)) ≤ ENNReal.ofReal (δ ^ 2 / (2 * t₀)) := by
  classical
  have hcomp : IsComplete K := hcpt.isComplete
  choose π hπK hπ using exists_nearest_convex hne hcomp hK
  refine ⟨Z.image π, ?_, Finset.card_image_le, hZ.image _, ?_⟩
  · intro y hy
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
    exact hπK z
  set P := convexHull ℝ ((Z.image π : Finset E) : Set E) with hP
  have hPK : P ⊆ K := convexHull_min (fun y hy => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
    exact hπK z) hK
  have hPne : P.Nonempty := (convexHull_nonempty_iff (𝕜 := ℝ)).2 (by simpa using hZ.image π)
  have hPc : IsCompact P := (Finset.finite_toSet (Z.image π)).isCompact_convexHull (𝕜 := ℝ)
  have hPv : Convex ℝ P := convex_convexHull ℝ _
  refine hausdorffEDist_le_of_infEDist (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨p, hpP, hp⟩ := exists_nearest_convex hPne hPc.isComplete hPv x
    refine (infEDist_le_edist_of_mem hpP).trans ?_
    rw [edist_dist, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_ne x p with hxp | hxp
    · rw [hxp, sub_self, norm_zero]; positivity
    have hn : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp)
    set u := ‖x - p‖⁻¹ • (x - p) with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hux : ⟪u, x - p⟫ = ‖x - p‖ := by
      rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    obtain ⟨w, hwK, hwmax⟩ := hcpt.exists_isMaxOn hne
      ((innerSL ℝ u).continuous.continuousOn)
    have hwmax' : ∀ y ∈ K, ⟪u, y⟫ ≤ ⟪u, w⟫ := fun y hy => hwmax hy
    obtain ⟨t, ht, z, hz, hzd⟩ := hland w hwK u hu1 hwmax'
    have hkey := mul_inner_sub_le_of_nearest (u := u) (t := t) (hπ z) hwK
    have hx'P : π z ∈ P := subset_convexHull ℝ _ (by simp; exact ⟨z, hz, rfl⟩)
    have hpx' := hp (π z) hx'P
    -- `⟪u, π z − p⟫ ≤ 0`
    have hup : ⟪u, π z - p⟫ ≤ 0 := by
      rw [hu, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hpx'
    have hxw : ⟪u, x⟫ ≤ ⟪u, w⟫ := hwmax' x hx
    have hw0 : 0 ≤ ⟪u, w - π z⟫ := by
      rw [inner_sub_right]; linarith [hwmax' (π z) (hπK z)]
    have hsplit : ⟪u, x - p⟫ = ⟪u, x - π z⟫ + ⟪u, π z - p⟫ := by
      rw [← inner_add_right]; congr 1; abel
    have hxz : ⟪u, x - π z⟫ ≤ ⟪u, w - π z⟫ := by
      rw [inner_sub_right, inner_sub_right]; linarith
    have hδ2 : ‖w + t • u - z‖ ^ 2 ≤ δ ^ 2 := by
      have := norm_nonneg (w + t • u - z)
      nlinarith
    have hfin : t₀ * ⟪u, w - π z⟫ ≤ δ ^ 2 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right ht hw0]
    rw [← hux, hsplit]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · exact (infEDist_zero_of_mem (hPK hx)).le.trans bot_le

end Projection

section Euclidean

variable {d : ℕ}

/-- The grid point `(c + h k₁, …, c + h k_d)` of `ℝ^d`. -/
noncomputable def euclidGridPoint (c h : ℝ) {m : ℕ} (k : Fin d → Fin (m + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => c + h * ((k i : ℕ) : ℝ))

/-- Coordinates of a grid point. -/
@[simp] theorem euclidGridPoint_apply (c h : ℝ) {m : ℕ} (k : Fin d → Fin (m + 1)) (i : Fin d) :
    euclidGridPoint c h k i = c + h * ((k i : ℕ) : ℝ) := rfl

/-- The indices of the grid points on the boundary of the cube: some coordinate is extreme. -/
def cubeShellIdx (d m : ℕ) : Finset (Fin d → Fin (m + 1)) :=
  Finset.univ.filter fun k => ∃ i, k i = 0 ∨ k i = Fin.last m

/-- The boundary of the grid cube `{0, …, m}^d` has at most `2d(m + 1)^{d − 1}` points. -/
theorem card_cubeShellIdx_le (d m : ℕ) :
    (cubeShellIdx d m).card ≤ 2 * d * (m + 1) ^ (d - 1) := by
  classical
  set t : Fin d → Fin d → Finset (Fin (m + 1)) :=
    fun i j => if j = i then {0, Fin.last m} else Finset.univ with ht
  have hsub : cubeShellIdx d m ⊆ Finset.univ.biUnion fun i => Fintype.piFinset (t i) := by
    intro k hk
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hk).2
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Fintype.mem_piFinset.2 fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simp only [ht, ite_true]; rcases hi with h | h <;> simp [h]
    · simp [ht, hj]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hone : ∀ i, (Fintype.piFinset (t i)).card ≤ 2 * (m + 1) ^ (d - 1) := by
    intro i
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h1 : (t i i).card ≤ 2 := by
      simp only [ht, ite_true]; exact Finset.card_le_two
    have h2 : ∏ j ∈ Finset.univ.erase i, (t i j).card = (m + 1) ^ (d - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ => m + 1) fun j hj => by
        simp [ht, (Finset.mem_erase.1 hj).1]]
      simp [Finset.card_erase_of_mem]
    rw [h2]; exact Nat.mul_le_mul_right _ h1
  calc ∑ i, (Fintype.piFinset (t i)).card ≤ ∑ _i : Fin d, 2 * (m + 1) ^ (d - 1) :=
        Finset.sum_le_sum fun i _ => hone i
    _ = 2 * d * (m + 1) ^ (d - 1) := by simp; ring

/-- A unit vector in `ℝ^d` has a coordinate with `d u_i² ≥ 1`. -/
theorem exists_one_le_mul_sq_of_norm_eq_one {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∃ i, 1 ≤ (d : ℝ) * u i ^ 2 := by
  have hs : ∑ i, u i ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq u
    simp only [Real.norm_eq_abs, sq_abs] at this
    rw [← this, hu, one_pow]
  by_contra h
  push Not at h
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    rw [h0, Finset.sum_empty] at hs
    exact zero_ne_one hs
  have := Finset.sum_lt_sum_of_nonempty hne fun i _ => h i
  rw [← Finset.mul_sum, hs] at this
  simp at this

/-- **A ray leaves the cube through its boundary.** If `‖w‖ ≤ R < ρ` and `‖u‖ = 1` in `ℝ^d`,
then `w + t u` lies on the boundary of the cube `[−ρ, ρ]^d` for some `t ≥ ρ − R`. -/
theorem exists_ray_mem_cubeShell {R ρ : ℝ} (hRρ : R < ρ) {w u : EuclideanSpace ℝ (Fin d)}
    (hw : ‖w‖ ≤ R) (hu : ‖u‖ = 1) :
    ∃ t, ρ - R ≤ t ∧ (∀ j, |(w + t • u) j| ≤ ρ) ∧ ∃ i, |(w + t • u) i| = ρ := by
  obtain ⟨i, hi⟩ := exists_one_le_mul_sq_of_norm_eq_one hu
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hw
  have hρ0 : 0 < ρ := by linarith
  set g : ℝ → ℝ := fun t => ‖(WithLp.ofLp (w + t • u) : Fin d → ℝ)‖ with hg
  have hgc : Continuous g :=
    ((PiLp.continuous_ofLp 2 _).comp (continuous_const.add
      (continuous_id.smul continuous_const))).norm
  have hcoord : ∀ (t : ℝ) j, ‖(WithLp.ofLp (w + t • u) : Fin d → ℝ) j‖ = |(w + t • u) j| :=
    fun t j => Real.norm_eq_abs _
  set t₀ := ρ - R
  have hui1 : |u i| ≤ 1 := by
    have := PiLp.norm_apply_le u i
    rwa [hu, Real.norm_eq_abs] at this
  have hd1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]
    by_contra h; push Not at h
    have : (d : ℝ) * u i ^ 2 < 1 := by
      calc (d : ℝ) * u i ^ 2 ≤ (d : ℝ) * 1 := by
            gcongr
            nlinarith [abs_nonneg (u i), sq_abs (u i)]
        _ < 1 := by linarith
    linarith
  set t₁ := Real.sqrt d * (ρ + R)
  have ht01 : t₀ ≤ t₁ := by
    show ρ - R ≤ Real.sqrt d * (ρ + R)
    nlinarith
  have hg0 : g t₀ ≤ ρ := by
    refine pi_norm_le_iff_of_nonneg hρ0.le |>.2 fun j => ?_
    refine (PiLp.norm_apply_le (w + t₀ • u) j).trans ?_
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t₀)]
    show ‖w‖ + (ρ - R) ≤ ρ
    linarith
  have hg1 : ρ ≤ g t₁ := by
    refine le_trans ?_ (norm_le_pi_norm (WithLp.ofLp (w + t₁ • u)) i)
    rw [hcoord]
    have hui : 1 ≤ Real.sqrt d * |u i| := by
      have h2 : (Real.sqrt d * |u i|) ^ 2 = d * u i ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_abs]
      have hpos : 0 ≤ Real.sqrt d * |u i| := by positivity
      by_contra hc; push Not at hc
      nlinarith [mul_lt_mul_of_nonneg_of_pos' hc.le hc hpos zero_lt_one]
    have hwi : |w i| ≤ R := (Real.norm_eq_abs (w i) ▸ PiLp.norm_apply_le w i).trans hw
    have : (w + t₁ • u) i = w i + t₁ * u i := rfl
    rw [this]
    have h3 : |t₁ * u i| = t₁ * |u i| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t₁)]
    have h4 : ρ + R ≤ t₁ * |u i| := by
      show ρ + R ≤ Real.sqrt d * (ρ + R) * |u i|
      nlinarith
    have := abs_sub_abs_le_abs_sub (t₁ * u i) (-(w i))
    rw [abs_neg, sub_neg_eq_add, add_comm] at this
    linarith
  obtain ⟨t, ⟨ht0, -⟩, hgt⟩ := intermediate_value_Icc ht01 hgc.continuousOn ⟨hg0, hg1⟩
  refine ⟨t, ht0, fun j => ?_, ?_⟩
  · rw [← hcoord, ← hgt]; exact norm_le_pi_norm _ j
  · by_contra h
    push Not at h
    have hlt : g t < ρ := (pi_norm_lt_iff hρ0).2 fun j => by
      rw [hcoord]
      refine lt_of_le_of_ne ?_ (h j)
      rw [← hcoord, ← hgt]; exact norm_le_pi_norm _ j
    linarith

/-- **Rounding to the grid.** For `ρ > 0` and `m ≥ 1`, every point of the cube `[−ρ, ρ]^d` is
within `√d · 2ρ/m` of a grid point `−ρ + (2ρ/m) k`, `k ∈ {0, …, m}^d`, and coordinates equal
to `ρ` or `−ρ` are kept. -/
theorem exists_euclidGridPoint_near {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 0 < m)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j, |x j| ≤ ρ) :
    ∃ k : Fin d → Fin (m + 1), (∀ j, x j = ρ → k j = Fin.last m) ∧ (∀ j, x j = -ρ → k j = 0) ∧
      ‖x - euclidGridPoint (-ρ) (2 * ρ / m) k‖ ≤ Real.sqrt d * (2 * ρ / m) := by
  set h := 2 * ρ / m with hh
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hh0 : 0 < h := by positivity
  have hq : ∀ j, 0 ≤ (x j + ρ) / h := fun j =>
    div_nonneg (by linarith [neg_abs_le (x j), hx j]) hh0.le
  have hqm : ∀ j, (x j + ρ) / h ≤ m := fun j => by
    rw [div_le_iff₀ hh0, hh]; field_simp; linarith [le_abs_self (x j), hx j]
  have hlt : ∀ j, ⌊(x j + ρ) / h⌋₊ < m + 1 := fun j => by
    have := Nat.floor_le_floor (hqm j)
    rw [Nat.floor_natCast] at this
    omega
  set k : Fin d → Fin (m + 1) := fun j => ⟨⌊(x j + ρ) / h⌋₊, hlt j⟩ with hk
  refine ⟨k, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · ext; simp only [hk, Fin.val_last]
    rw [hj, show (ρ + ρ) / h = m by rw [hh]; field_simp; ring, Nat.floor_natCast]
  · ext; simp only [hk, Fin.val_zero]
    rw [hj, neg_add_cancel, zero_div, Nat.floor_zero]
  · rw [EuclideanSpace.norm_eq]
    have hb : ∀ j, ‖(x - euclidGridPoint (-ρ) h k) j‖ ^ 2 ≤ h ^ 2 := by
      intro j
      rw [Real.norm_eq_abs, sq_abs]
      have e : (x - euclidGridPoint (-ρ) h k) j = h * ((x j + ρ) / h - ⌊(x j + ρ) / h⌋₊) := by
        rw [PiLp.sub_apply, euclidGridPoint_apply]; simp only [hk]; field_simp; ring
      rw [e]
      have h1 := Nat.floor_le (hq j)
      have h2 := Nat.lt_floor_add_one ((x j + ρ) / h)
      have h3 : 0 ≤ (x j + ρ) / h - ⌊(x j + ρ) / h⌋₊ := by linarith
      have h4 : (x j + ρ) / h - ⌊(x j + ρ) / h⌋₊ ≤ 1 := by linarith
      rw [mul_pow]
      nlinarith [pow_le_one₀ h3 h4 (n := 2)]
    calc Real.sqrt (∑ j, ‖(x - euclidGridPoint (-ρ) h k) j‖ ^ 2)
        ≤ Real.sqrt (∑ _j : Fin d, h ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hb j)
      _ = Real.sqrt d * h := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hh0.le]

end Euclidean

section Net

variable {d : ℕ}

/-- **Polytope approximation in `ℝ^d`** (Bronštein–Ivanov). A nonempty compact convex subset
`K` of the Euclidean ball of radius `R > 0` in `ℝ^d`, `d ≥ 1`, is within Hausdorff distance
`8dR/m²` of the convex hull of at most `2d(m + 1)^{d − 1}` of its points, for every `m ≥ 1`.
The points are the nearest points in `K` of the grid points on the boundary of the cube
`[−2R, 2R]^d` with mesh `4R/m`. -/
theorem exists_polytope_euclidean {R : ℝ} (hR : 0 < R) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcpt : IsCompact K) (hK : Convex ℝ K) (hKR : K ⊆ closedBall 0 R)
    (hd : 0 < d) {m : ℕ} (hm : 0 < m) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin d)), (F : Set _) ⊆ K ∧
      F.card ≤ 2 * d * (m + 1) ^ (d - 1) ∧ F.Nonempty ∧
      hausdorffEDist K (convexHull ℝ (F : Set _)) ≤ ENNReal.ofReal (8 * d * R / m ^ 2) := by
  classical
  set Z := (cubeShellIdx d m).image (euclidGridPoint (-(2 * R)) (2 * (2 * R) / m)) with hZdef
  have hZ : Z.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2
    ⟨Finset.mem_univ (fun _ => (0 : Fin (m + 1))), ⟨⟨0, hd⟩, Or.inl rfl⟩⟩)⟩
  have hland : ∀ w ∈ K, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∀ y ∈ K, ⟪u, y⟫ ≤ ⟪u, w⟫) → ∃ t, R ≤ t ∧ ∃ z ∈ Z,
        ‖w + t • u - z‖ ≤ Real.sqrt d * (2 * (2 * R) / m) := by
    intro w hw u hu _
    obtain ⟨t, ht, hbox, i, hi⟩ := exists_ray_mem_cubeShell (R := R) (ρ := 2 * R) (by linarith)
      (mem_closedBall_zero_iff.1 (hKR hw)) hu
    obtain ⟨k, hk1, hk0, hkd⟩ := exists_euclidGridPoint_near (ρ := 2 * R) (by positivity) hm hbox
    refine ⟨t, by linarith, euclidGridPoint _ _ k, Finset.mem_image_of_mem _ ?_, hkd⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, i, ?_⟩
    rcases (abs_eq (by positivity)).1 hi with h | h
    · exact Or.inr (hk1 i h)
    · exact Or.inl (hk0 i h)
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_polytope_hausdorffEDist_le hne hcpt hK Z hZ hR hland
  refine ⟨F, h1, h2.trans (Finset.card_image_le.trans (card_cubeShellIdx_le d m)), h3,
    h4.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))⟩
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  norm_num

/-- Convex hulls of two families that are pointwise within `η` are within Hausdorff
distance `η`. -/
theorem hausdorffEDist_convexHull_range_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (f g : ι → E) {η : ℝ} (h : ∀ i, dist (f i) (g i) ≤ η) :
    hausdorffEDist (convexHull ℝ (range f)) (convexHull ℝ (range g)) ≤ ENNReal.ofReal η := by
  have key : ∀ f g : ι → E, (∀ i, dist (f i) (g i) ≤ η) →
      convexHull ℝ (range g) ⊆ cthickening η (convexHull ℝ (range f)) := fun f g h =>
    convexHull_min (range_subset_iff.2 fun i => mem_cthickening_of_dist_le (g i) (f i) η _
      (subset_convexHull ℝ _ (mem_range_self i)) (by rw [dist_comm]; exact h i))
      ((convex_convexHull ℝ _).cthickening η)
  refine hausdorffEDist_le_of_infEDist (fun x hx => ?_) (fun x hx => ?_)
  · exact mem_cthickening_iff.1 (key g f (fun i => by rw [dist_comm]; exact h i) hx)
  · exact mem_cthickening_iff.1 (key f g h hx)

/-- A point of the Euclidean ball of radius `R` has all coordinates in `[−R, R]`. -/
theorem abs_apply_le_of_mem_closedBall {R : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (j : Fin d) : |x j| ≤ R :=
  (Real.norm_eq_abs (x j) ▸ PiLp.norm_apply_le x j).trans (mem_closedBall_zero_iff.1 hx)

/-- The polytopes with `N` vertices, each a grid point of `[−R, R]^d` with mesh `2R/n`, together
with the empty set. -/
noncomputable def gridPolytopes (d N n : ℕ) (R : ℝ) : Finset (Set (EuclideanSpace ℝ (Fin d))) :=
  by classical exact insert ∅ ((Finset.univ : Finset (Fin N → Fin d → Fin (n + 1))).image
    fun φ => convexHull ℝ (range fun j => euclidGridPoint (-R) (2 * R / n) (φ j)))

/-- There are at most `(n + 1)^{dN} + 1` grid polytopes. -/
theorem card_gridPolytopes_le (d N n : ℕ) (R : ℝ) :
    (gridPolytopes d N n R).card ≤ (n + 1) ^ (d * N) + 1 := by
  classical
  unfold gridPolytopes
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-- Grid polytopes are compact and convex. -/
theorem isCompact_convex_of_mem_gridPolytopes {N n : ℕ} {R : ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : C ∈ gridPolytopes d N n R) : IsCompact C ∧ Convex ℝ C := by
  classical
  unfold gridPolytopes at hC
  rcases Finset.mem_insert.1 hC with rfl | hC
  · exact ⟨isCompact_empty, convex_empty⟩
  obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 hC
  exact ⟨(finite_range _).isCompact_convexHull (𝕜 := ℝ), convex_convexHull ℝ _⟩

/-- Grid points of `[−R, R]^d` lie in the Euclidean ball of radius `√d R`. -/
theorem euclidGridPoint_mem_closedBall {R : ℝ} (hR : 0 ≤ R) {n : ℕ} (hn : 0 < n)
    (k : Fin d → Fin (n + 1)) :
    euclidGridPoint (-R) (2 * R / n) k ∈ closedBall 0 (Real.sqrt d * R) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq,
    ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt d * R)]
  refine Real.sqrt_le_sqrt ?_
  have hb : ∀ j, ‖euclidGridPoint (-R) (2 * R / n) k j‖ ^ 2 ≤ R ^ 2 := by
    intro j
    rw [Real.norm_eq_abs, sq_abs, euclidGridPoint_apply]
    have h0 : (0 : ℝ) ≤ ((k j : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((k j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (k j).2
    have h2 : 0 ≤ 2 * R / n * ((k j : ℕ) : ℝ) := by positivity
    have h3 : 2 * R / n * ((k j : ℕ) : ℝ) ≤ 2 * R := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hnr]; nlinarith
    nlinarith
  calc ∑ j, ‖euclidGridPoint (-R) (2 * R / n) k j‖ ^ 2 ≤ ∑ _j : Fin d, R ^ 2 :=
        Finset.sum_le_sum fun j _ => hb j
    _ = (Real.sqrt d * R) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Grid polytopes lie in the Euclidean ball of radius `√d R`. -/
theorem subset_closedBall_of_mem_gridPolytopes {N n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : C ∈ gridPolytopes d N n R) :
    C ⊆ closedBall 0 (Real.sqrt d * R) := by
  classical
  unfold gridPolytopes at hC
  rcases Finset.mem_insert.1 hC with rfl | hC
  · exact empty_subset _
  obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 hC
  exact convexHull_min (range_subset_iff.2 fun j => euclidGridPoint_mem_closedBall hR hn _)
    (convex_closedBall _ _)

/-- **Hausdorff nets of convex bodies, explicit form** (Lemma 2.7.12, upper bound, with a
logarithmic factor). Let `d, m, n ≥ 1`, `R > 0` and `N = 2d(m + 1)^{d − 1}`. Every compact convex
subset of the Euclidean ball of radius `R` in `ℝ^d` is within Hausdorff distance
`8dR/m² + 2√d R/n` of one of at most `(n + 1)^{dN} + 1` compact convex sets: the empty set and
the convex hulls of `N` grid points of `[−R, R]^d` with mesh `2R/n`. -/
theorem exists_mem_gridPolytopes_hausdorffEDist_le (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcpt : IsCompact K) (hK : Convex ℝ K) (hKR : K ⊆ closedBall 0 R) :
    ∃ C ∈ gridPolytopes d (2 * d * (m + 1) ^ (d - 1)) n R,
      hausdorffEDist K C ≤ ENNReal.ofReal (8 * d * R / m ^ 2 + Real.sqrt d * (2 * R / n)) := by
  classical
  set N := 2 * d * (m + 1) ^ (d - 1)
  rcases K.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, ?_, by simp⟩
    unfold gridPolytopes; exact Finset.mem_insert_self _ _
  obtain ⟨F, hFK, hFN, hFne, hFd⟩ := exists_polytope_euclidean hR hne hcpt hK hKR hd hm
  obtain ⟨x₀, hx₀⟩ := hFne
  set e : Fin N → EuclideanSpace ℝ (Fin d) := fun j =>
    if h : (j : ℕ) < F.card then (F.equivFin.symm ⟨j, h⟩ : EuclideanSpace ℝ (Fin d)) else x₀
    with he
  have hrange : range e = (F : Set _) := by
    apply Subset.antisymm
    · rintro _ ⟨j, rfl⟩
      simp only [he]
      split_ifs
      · exact (F.equivFin.symm _).2
      · exact hx₀
    · intro y hy
      refine ⟨⟨F.equivFin ⟨y, hy⟩, lt_of_lt_of_le (F.equivFin ⟨y, hy⟩).2 hFN⟩, ?_⟩
      simp [he]
  have heR : ∀ j, ∀ i, |e j i| ≤ R := fun j i =>
    abs_apply_le_of_mem_closedBall (hKR (hFK (hrange ▸ mem_range_self j))) i
  choose φ _ _ hφ using fun j => exists_euclidGridPoint_near hR hn (heR j)
  refine ⟨convexHull ℝ (range fun j => euclidGridPoint (-R) (2 * R / n) (φ j)), ?_, ?_⟩
  · unfold gridPolytopes
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ φ))
  · refine (hausdorffEDist_triangle (t := convexHull ℝ (F : Set _))).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add hFd ?_
    rw [← hrange]
    exact hausdorffEDist_convexHull_range_le _ _ fun j => by rw [dist_eq_norm]; exact hφ j

end Net

section Entropy

variable {d : ℕ}

/-- **Lemma 2.7.12, upper bound with a logarithmic factor** (Bronštein's bound, p. 243). Let
`d ≥ 1`, `0 < ε ≤ R`. There is a finite family `S` of compact convex subsets of `ℝ^d` such that
every compact convex subset of the Euclidean ball of radius `R` is within Hausdorff distance
`< ε` of a member of `S`, and
`log #S ≤ 3d² (6√d)^{d − 1} (R/ε)^{(d − 1)/2} log(10√d R/ε)`
(with `(R/ε)^{(d − 1)/2}` written `√(R/ε)^{d − 1}`). Hence
`log N(ε, 𝒞, h) ≲ ε^{−(d − 1)/2} log(1/ε)` for the class `𝒞` of compact convex subsets of any
bounded set.

Deviation from the book: the book (citing Bronštein (1976) and Dudley) states the sharper
`log N(ε, 𝒞, h) ≍ ε^{−(d − 1)/2}`, without the factor `log(1/ε)`, and does not prove it. The
present bound comes from the polytope approximation `exists_polytope_euclidean` (at most
`≍ ε^{−(d − 1)/2}` vertices), with each vertex rounded to a grid of mesh `≍ ε`. The sharp
bound is `sharpHausdorffEntropyConvex_bronsteinConst` (another method). The lower bound of the
lemma is `le_log_card_of_hausdorffNet_convex`. The centers are compact convex sets (polytopes
with grid vertices and the empty set), and the bound holds for every `ε ≤ R`, with explicit
constants that are the library's. -/
theorem exists_hausdorffNet_convex (hd : 0 < d) {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    ∃ S : Finset (Set (EuclideanSpace ℝ (Fin d))),
      (∀ C ∈ S, IsCompact C ∧ Convex ℝ C ∧ C ⊆ closedBall 0 (Real.sqrt d * R)) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → Convex ℝ K → K ⊆ closedBall 0 R →
        ∃ C ∈ S, hausdorffEDist K C < ENNReal.ofReal ε) ∧
      Real.log S.card ≤ 3 * d ^ 2 * (6 * Real.sqrt d) ^ (d - 1) * Real.sqrt (R / ε) ^ (d - 1) *
        Real.log (10 * Real.sqrt d * R / ε) := by
  have hR : 0 < R := hε.trans_le hεR
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 hdr
  have hRε : 1 ≤ R / ε := (one_le_div hε).2 hεR
  have hsRε : 1 ≤ Real.sqrt (R / ε) := Real.one_le_sqrt.2 hRε
  set m := ⌈4 * Real.sqrt (d * R / ε)⌉₊ with hmdef
  set n := ⌈8 * Real.sqrt d * R / ε⌉₊ with hndef
  have hsq : Real.sqrt (d * R / ε) = Real.sqrt d * Real.sqrt (R / ε) := by
    rw [mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hm1 : 4 * Real.sqrt (d * R / ε) ≤ m := Nat.le_ceil _
  have hn1 : 8 * Real.sqrt d * R / ε ≤ n := Nat.le_ceil _
  have hm2 : (m : ℝ) < 4 * Real.sqrt (d * R / ε) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn2 : (n : ℝ) < 8 * Real.sqrt d * R / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm1
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have hm : 0 < m := by exact_mod_cast hmpos
  have hn : 0 < n := by exact_mod_cast hnpos
  set N := 2 * d * (m + 1) ^ (d - 1) with hN
  refine ⟨gridPolytopes d N n R, fun C hC => ⟨(isCompact_convex_of_mem_gridPolytopes hC).1,
    (isCompact_convex_of_mem_gridPolytopes hC).2,
    subset_closedBall_of_mem_gridPolytopes hn hR.le hC⟩,
    fun K hcpt hK hKR => ?_, ?_⟩
  · obtain ⟨C, hC, hKC⟩ := exists_mem_gridPolytopes_hausdorffEDist_le hd hR hm hn hcpt hK hKR
    refine ⟨C, hC, hKC.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 ?_)⟩
    have h1 : 8 * d * R / m ^ 2 ≤ ε / 2 := by
      have hm2' : 16 * (d * R / ε) ≤ (m : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hm1 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at this
        linarith
      rw [div_le_iff₀ (by positivity)]
      have : 16 * (d * R) ≤ ε * (m : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hm2' hε.le
        rwa [show ε * (16 * (d * R / ε)) = 16 * (d * R) by field_simp] at this
      nlinarith
    have h2 : Real.sqrt d * (2 * R / n) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_iff₀ hnpos]
      have := mul_le_mul_of_nonneg_left hn1 hε.le
      rw [show ε * (8 * Real.sqrt d * R / ε) = 8 * Real.sqrt d * R by field_simp] at this
      nlinarith
    linarith
  · -- the counting bound
    have hcard := card_gridPolytopes_le d N n R
    have hcpos : (0 : ℝ) < (gridPolytopes d N n R).card := by
      have : (∅ : Set (EuclideanSpace ℝ (Fin d))) ∈ gridPolytopes d N n R := by
        unfold gridPolytopes; exact Finset.mem_insert_self _ _
      exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
    have hcard' : ((gridPolytopes d N n R).card : ℝ) ≤ ((n : ℝ) + 1) ^ (d * N + 1) := by
      have h1 : (gridPolytopes d N n R).card ≤ (n + 1) ^ (d * N + 1) := by
        refine hcard.trans ?_
        rw [pow_succ]
        have : 1 ≤ (n + 1) ^ (d * N) := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith
      exact_mod_cast h1
    have hlog1 : Real.log (gridPolytopes d N n R).card ≤ (d * N + 1 : ℕ) * Real.log (n + 1) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hcpos hcard'
    have hlogn0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hlogn : Real.log ((n : ℝ) + 1) ≤ Real.log (10 * Real.sqrt d * R / ε) := by
      refine Real.log_le_log (by positivity) ?_
      have : 1 ≤ Real.sqrt d * R / ε := by
        rw [le_div_iff₀ hε]; nlinarith
      have e : 10 * Real.sqrt d * R / ε = 8 * Real.sqrt d * R / ε + 2 * (Real.sqrt d * R / ε) := by
        ring
      rw [e]; linarith
    have hmb : (m : ℝ) + 1 ≤ 6 * Real.sqrt d * Real.sqrt (R / ε) := by
      rw [hsq] at hm2
      nlinarith [mul_le_mul hsd hsRε zero_le_one (by positivity)]
    have hNb : ((d * N + 1 : ℕ) : ℝ) ≤
        3 * d ^ 2 * (6 * Real.sqrt d) ^ (d - 1) * Real.sqrt (R / ε) ^ (d - 1) := by
      have hp : ((m : ℝ) + 1) ^ (d - 1) ≤ (6 * Real.sqrt d) ^ (d - 1) * Real.sqrt (R / ε) ^ (d - 1)
          := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hmb _
      have hp1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ (d - 1) := one_le_pow₀ (by linarith)
      push_cast [hN]
      have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hdr
      nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 3 * (d : ℝ) ^ 2),
        mul_le_mul hd2 hp1 zero_le_one (by positivity)]
    calc Real.log (gridPolytopes d N n R).card ≤ (d * N + 1 : ℕ) * Real.log (n + 1) := hlog1
      _ ≤ (3 * d ^ 2 * (6 * Real.sqrt d) ^ (d - 1) * Real.sqrt (R / ε) ^ (d - 1)) *
          Real.log (10 * Real.sqrt d * R / ε) :=
        mul_le_mul hNb hlogn hlogn0 (by positivity)

end Entropy

section Lower

variable {d n : ℕ}

/-- The point `c (h²|k|²/2, h k)` of the paraboloid `x₀ = |x'|²/2` in `ℝ^{d+1}`, scaled by `c`. -/
noncomputable def paraboloidPoint (c h : ℝ) (k : Fin d → Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons (c * (h ^ 2 / 2 * ∑ i, ((k i : ℕ) : ℝ) ^ 2))
    fun i => c * (h * ((k i : ℕ) : ℝ)))

/-- The normal `(1, −h k)` of the paraboloid at the point indexed by `k`. -/
noncomputable def paraboloidNormal (h : ℝ) (k : Fin d → Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons 1 fun i => -(h * ((k i : ℕ) : ℝ)))

/-- The normal at `k` separates the paraboloid point `k'` from the point `k` by
`c h²|k' − k|²/2`. -/
theorem inner_paraboloidNormal_sub (c h : ℝ) (k k' : Fin d → Fin (n + 1)) :
    ⟪paraboloidNormal h k, paraboloidPoint c h k'⟫ - ⟪paraboloidNormal h k, paraboloidPoint c h k⟫
      = c * h ^ 2 / 2 * ∑ i, (((k' i : ℕ) : ℝ) - ((k i : ℕ) : ℝ)) ^ 2 := by
  simp only [paraboloidNormal, paraboloidPoint, PiLp.inner_apply, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  rw [mul_one, mul_one, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Distinct integer vectors are at squared distance at least `1`. -/
theorem one_le_sum_sq_sub_of_ne {k k' : Fin d → Fin (n + 1)} (hne : k' ≠ k) :
    1 ≤ ∑ i, (((k' i : ℕ) : ℝ) - ((k i : ℕ) : ℝ)) ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hi' : ((k' i : ℕ) : ℤ) ≠ ((k i : ℕ) : ℤ) := by
    intro h; exact hi (Fin.ext (by exact_mod_cast h))
  have h1 : (1 : ℝ) ≤ (((k' i : ℕ) : ℝ) - ((k i : ℕ) : ℝ)) ^ 2 := by
    have : (1 : ℤ) ≤ (((k' i : ℕ) : ℤ) - ((k i : ℕ) : ℤ)) ^ 2 := by
      have : ((k' i : ℕ) : ℤ) - ((k i : ℕ) : ℤ) ≠ 0 := sub_ne_zero.2 hi'
      nlinarith [Int.one_le_abs this, sq_abs (((k' i : ℕ) : ℤ) - ((k i : ℕ) : ℤ))]
    exact_mod_cast this
  exact h1.trans (Finset.single_le_sum (f := fun i => (((k' i : ℕ) : ℝ) - ((k i : ℕ) : ℝ)) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

/-- With `h = 1/n`, `n ≥ 1`, the coordinates `h kᵢ` lie in `[0, 1]`. -/
theorem one_div_mul_natCast_mem_Icc {n : ℕ} (hn : 0 < n) (k : Fin (n + 1)) :
    0 ≤ (1 / n : ℝ) * ((k : ℕ) : ℝ) ∧ (1 / n : ℝ) * ((k : ℕ) : ℝ) ≤ 1 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨by positivity, ?_⟩
  rw [one_div, inv_mul_le_one₀ hnr]
  exact_mod_cast Nat.lt_succ_iff.1 k.2

/-- With `h = 1/n`, the paraboloid normal has length at most `√(d + 1)`. -/
theorem norm_paraboloidNormal_le {n : ℕ} (hn : 0 < n) (k : Fin d → Fin (n + 1)) :
    ‖paraboloidNormal (1 / n) k‖ ≤ Real.sqrt (d + 1) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [paraboloidNormal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Real.norm_eq_abs, sq_abs, neg_sq, one_pow]
  have : ∑ i : Fin d, ((1 / n : ℝ) * ((k i : ℕ) : ℝ)) ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => by
      obtain ⟨h0, h1⟩ := one_div_mul_natCast_mem_Icc hn (k i)
      nlinarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    at this
  linarith

/-- With `h = 1/n` and `c ≥ 0`, the paraboloid points lie in the ball of radius `c(d + 1)`. -/
theorem norm_paraboloidPoint_le {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c)
    (k : Fin d → Fin (n + 1)) : ‖paraboloidPoint c (1 / n) k‖ ≤ c * (d + 1) := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (by positivity : 0 ≤ c * (d + 1))]
  refine Real.sqrt_le_sqrt ?_
  simp only [paraboloidPoint, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp]
  have hb : ∀ i, ((1 / n : ℝ) * ((k i : ℕ) : ℝ)) ^ 2 ≤ 1 := fun i => by
    obtain ⟨h0, h1⟩ := one_div_mul_natCast_mem_Icc hn (k i)
    nlinarith
  have hs : ∑ i, (1 / n : ℝ) ^ 2 * ((k i : ℕ) : ℝ) ^ 2 ≤ d := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hb i
    simp only [mul_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at this
    exact this
  have hs0 : 0 ≤ ∑ i, (1 / n : ℝ) ^ 2 * ((k i : ℕ) : ℝ) ^ 2 := by positivity
  have h2 : ∑ i : Fin d, (c * ((1 / n : ℝ) * ((k i : ℕ) : ℝ))) ^ 2 ≤ c ^ 2 * d := by
    have : ∑ i : Fin d, (c * ((1 / n : ℝ) * ((k i : ℕ) : ℝ))) ^ 2 =
        c ^ 2 * ∑ i, (1 / n : ℝ) ^ 2 * ((k i : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hs (by positivity)
  have h1 : (c * ((1 / n : ℝ) ^ 2 / 2 * ∑ i, ((k i : ℕ) : ℝ) ^ 2)) ^ 2 ≤ c ^ 2 * (d / 2) ^ 2 := by
    have e : (1 / n : ℝ) ^ 2 / 2 * ∑ i, ((k i : ℕ) : ℝ) ^ 2 =
        (∑ i, (1 / n : ℝ) ^ 2 * ((k i : ℕ) : ℝ) ^ 2) / 2 := by
      rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [e, mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (by positivity)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

/-- **Separation of the paraboloid points.** If `k ∉ B`, the point indexed by `k` is at
distance at least `c/(2n²√(d + 1))` from the convex hull of the points indexed by `B`. -/
theorem le_dist_paraboloidPoint_convexHull {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c)
    {B : Finset (Fin d → Fin (n + 1))} {k : Fin d → Fin (n + 1)} (hk : k ∉ B)
    {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ convexHull ℝ (paraboloidPoint c (1 / n) '' (B : Set (Fin d → Fin (n + 1))))) :
    c * (1 / n) ^ 2 / 2 ≤ Real.sqrt (d + 1) * dist (paraboloidPoint c (1 / n) k) x := by
  set v := paraboloidNormal (1 / n : ℝ) k
  set a := ⟪v, paraboloidPoint c (1 / n) k⟫
  have hlin : IsLinearMap ℝ fun y : EuclideanSpace ℝ (Fin (d + 1)) => ⟪v, y⟫ :=
    ⟨fun x y => inner_add_right _ _ _, fun r x => real_inner_smul_right _ _ _⟩
  have hsub : convexHull ℝ (paraboloidPoint c (1 / n) '' (B : Set (Fin d → Fin (n + 1)))) ⊆
      {y | a + c * (1 / n) ^ 2 / 2 ≤ ⟪v, y⟫} := by
    refine convexHull_min ?_ (convex_halfSpace_ge hlin _)
    rintro _ ⟨k', hk', rfl⟩
    have hne : k' ≠ k := fun h => hk (h ▸ hk')
    have e := inner_paraboloidNormal_sub c (1 / n) k k'
    have h1 := one_le_sum_sq_sub_of_ne hne
    show a + c * (1 / n) ^ 2 / 2 ≤ ⟪v, paraboloidPoint c (1 / n) k'⟫
    have : c * (1 / n : ℝ) ^ 2 / 2 ≤ c * (1 / n) ^ 2 / 2 *
        ∑ i, (((k' i : ℕ) : ℝ) - ((k i : ℕ) : ℝ)) ^ 2 :=
      le_mul_of_one_le_right (by positivity) h1
    linarith
  have h2 := hsub hx
  simp only [mem_ofPred_eq] at h2
  have h3 : c * (1 / n) ^ 2 / 2 ≤ ⟪v, x - paraboloidPoint c (1 / n) k⟫ := by
    rw [inner_sub_right]; linarith
  refine h3.trans ((real_inner_le_norm _ _).trans ?_)
  rw [dist_comm, dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (norm_paraboloidNormal_le hn k) (norm_nonneg _)

end Lower

section LowerBound

variable {d : ℕ}

/-- **Lemma 2.7.12, lower bound** (p. 243). Let `d ≥ 1`, `R > 0` and
`0 < ε ≤ R/(4d√d)`. If `S` is a finite family of sets such that every compact convex subset of
the Euclidean ball of radius `R` in `ℝ^d` is within Hausdorff distance `< ε` of a member of
`S`, then `log #S ≥ log 2 · (R/(4d√d ε))^{(d − 1)/2}` (written with `√(·)^{d − 1}`). Hence
`log N(ε, 𝒞, h) ≳ ε^{−(d − 1)/2}` for the class `𝒞` of compact convex subsets of a ball.

The proof uses the `2^{(n + 1)^{d − 1}}` convex hulls of subsets of the grid points
`c(|k|²/(2n²), k/n)`, `k ∈ {0, …, n}^{d − 1}`, on a paraboloid, which are pairwise at Hausdorff
distance `≥ 2ε` for `n² ≤ R/(4d√d ε)`. The book states the bound without proof (citing
Bronštein (1976) and Dudley); the members of `S` may be arbitrary sets. The lower bound needs the
bounded set to contain a ball; here the bounded set is the ball `B(0, R)` itself. -/
theorem le_log_card_of_hausdorffNet_convex (hd : 0 < d) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hεR : ε ≤ R / (4 * d * Real.sqrt d)) (S : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (hS : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → Convex ℝ K →
      K ⊆ closedBall 0 R → ∃ C ∈ S, hausdorffEDist K C < ENNReal.ofReal ε) :
    Real.log 2 * Real.sqrt (R / (4 * d * Real.sqrt d * ε)) ^ (d - 1) ≤ Real.log S.card := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  push_cast at hεR ⊢
  set D : ℝ := (d : ℝ) + 1 with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hsD : 1 ≤ Real.sqrt D := Real.one_le_sqrt.2 hD1
  set T := R / (4 * D * Real.sqrt D * ε) with hT
  have hT1 : 1 ≤ T := by
    rw [hT, le_div_iff₀ (by positivity), one_mul]
    rw [le_div_iff₀ (by positivity)] at hεR
    linarith
  set n := ⌊Real.sqrt T⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_sqrt.2 hT1)
  have hn0 : 0 < n := hn1
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnT : (n : ℝ) ^ 2 ≤ T := by
    have := Nat.floor_le (Real.sqrt_nonneg T)
    calc (n : ℝ) ^ 2 ≤ Real.sqrt T ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = T := Real.sq_sqrt (by linarith)
  set c := R / D with hc
  have hc0 : 0 ≤ c := by positivity
  set I := (Finset.univ : Finset (Fin d → Fin (n + 1))) with hI
  set P : (Fin d → Fin (n + 1)) → EuclideanSpace ℝ (Fin (d + 1)) := paraboloidPoint c (1 / n)
    with hP
  set Kf : Finset (Fin d → Fin (n + 1)) → Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    fun A => convexHull ℝ (P '' (A : Set (Fin d → Fin (n + 1)))) with hKf
  have hKcpt : ∀ A, IsCompact (Kf A) := fun A =>
    ((A.finite_toSet).image P).isCompact_convexHull (𝕜 := ℝ)
  have hKball : ∀ A, Kf A ⊆ closedBall 0 R := fun A =>
    convexHull_min (by
      rintro _ ⟨k, -, rfl⟩
      refine mem_closedBall_zero_iff.2 ((norm_paraboloidPoint_le hn0 hc0 k).trans_eq ?_)
      rw [hc]; field_simp; exact hD.symm) (convex_closedBall _ _)
  -- separation: points outside `B` are far from the hull of `B`
  have hsep : ∀ A B : Finset (Fin d → Fin (n + 1)), ∀ k ∈ A, k ∉ B →
      ENNReal.ofReal (2 * ε) ≤ hausdorffEDist (Kf A) (Kf B) := by
    intro A B k hkA hkB
    refine le_trans ?_ (infEDist_le_hausdorffEDist_of_mem
      (subset_convexHull ℝ _ (mem_image_of_mem P (Finset.mem_coe.2 hkA))))
    refine le_infEDist.2 fun y hy => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := le_dist_paraboloidPoint_convexHull hn0 hc0 hkB hy
    have h2 : 2 * ε * Real.sqrt D ≤ c * (1 / n) ^ 2 / 2 := by
      rw [hc, div_pow, one_pow]
      have hT' : (n : ℝ) ^ 2 * (4 * D * Real.sqrt D * ε) ≤ R := by
        rw [hT, le_div_iff₀ (by positivity)] at hnT; exact hnT
      rw [show R / D * (1 / (n : ℝ) ^ 2) / 2 = R / (2 * D * (n : ℝ) ^ 2) by
        field_simp, le_div_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg D]
    have hsD0 : 0 < Real.sqrt D := by positivity
    have h3 : 2 * ε * Real.sqrt D ≤ Real.sqrt D * dist (P k) y := h2.trans h1
    nlinarith
  choose! f hfS hf using fun A : Finset (Fin d → Fin (n + 1)) =>
    hS (Kf A) (hKcpt A) (convex_convexHull ℝ _) (hKball A)
  have hinj : Set.InjOn f (I.powerset : Set (Finset (Fin d → Fin (n + 1)))) := by
    intro A _ B _ hAB
    by_contra hne
    have hlt : hausdorffEDist (Kf A) (Kf B) < ENNReal.ofReal (2 * ε) := by
      calc hausdorffEDist (Kf A) (Kf B) ≤ hausdorffEDist (Kf A) (f A) +
            hausdorffEDist (f A) (Kf B) := hausdorffEDist_triangle
        _ < ENNReal.ofReal ε + ENNReal.ofReal ε := by
            refine ENNReal.add_lt_add (hf A) ?_
            rw [hAB, hausdorffEDist_comm]; exact hf B
        _ = ENNReal.ofReal (2 * ε) := by
            rw [← ENNReal.ofReal_add hε.le hε.le, two_mul]
    by_cases hsub : A ⊆ B
    · have : ¬ B ⊆ A := fun h => hne (Finset.Subset.antisymm hsub h)
      obtain ⟨k, hkB, hkA⟩ := Finset.not_subset.1 this
      have := hsep B A k hkB hkA
      rw [hausdorffEDist_comm] at this
      exact absurd hlt (not_lt.2 this)
    · obtain ⟨k, hkA, hkB⟩ := Finset.not_subset.1 hsub
      exact absurd hlt (not_lt.2 (hsep A B k hkA hkB))
  have hcard : 2 ^ ((n + 1) ^ d) ≤ S.card := by
    have := Finset.card_le_card_of_injOn f (fun A _ => hfS A) hinj
    rwa [Finset.card_powerset, hI, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at this
  have hcpos : (0 : ℝ) < S.card := by
    have : 0 < S.card := lt_of_lt_of_le (Nat.pow_pos two_pos) hcard
    exact_mod_cast this
  have hlog : Real.log ((2 : ℝ) ^ ((n + 1) ^ d)) ≤ Real.log S.card :=
    Real.log_le_log (by positivity) (by exact_mod_cast hcard)
  rw [Real.log_pow] at hlog
  refine le_trans ?_ hlog
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
  have h1 : Real.sqrt T ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  push_cast
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 _

end LowerBound

section Volume

variable {d : ℕ}

/-- The nearest point `v` of a convex set to `a` (variational form) is at least as close to
`a` as every point of the set. -/
theorem norm_sub_le_of_nearest {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {a v y : E} (hv : ∀ y ∈ C, ⟪a - v, y - v⟫ ≤ 0) (hy : y ∈ C) :
    ‖a - v‖ ≤ ‖a - y‖ := by
  have h := hv y hy
  have e : a - y = (a - v) - (y - v) := by abel
  have h2 : ‖a - y‖ ^ 2 = ‖a - v‖ ^ 2 - 2 * ⟪a - v, y - v⟫ + ‖y - v‖ ^ 2 := by
    rw [e, norm_sub_sq_real]
  have : ‖a - v‖ ^ 2 ≤ ‖a - y‖ ^ 2 := by nlinarith [sq_nonneg ‖y - v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- Nearest points (in the variational form) are `1`-Lipschitz in the base point. -/
theorem norm_sub_le_of_nearest_nearest {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {a b v w : E} (hv : ∀ y ∈ C, ⟪a - v, y - v⟫ ≤ 0)
    (hvC : v ∈ C) (hw : ∀ y ∈ C, ⟪b - w, y - w⟫ ≤ 0) (hwC : w ∈ C) :
    ‖v - w‖ ≤ ‖a - b‖ := by
  have h1 := hv w hwC
  have h2 := hw v hvC
  have h3 : ‖v - w‖ ^ 2 ≤ ⟪a - b, v - w⟫ := by
    have e : ⟪a - b, v - w⟫ = ‖v - w‖ ^ 2 - ⟪a - v, w - v⟫ - ⟪b - w, v - w⟫ := by
      have : a - b = (a - v) - (b - w) + (v - w) := by abel
      rw [this, inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]
      have : ⟪a - v, v - w⟫ = -⟪a - v, w - v⟫ := by
        rw [← inner_neg_right, neg_sub]
      rw [this]; ring
    linarith
  have h4 := real_inner_le_norm (a - b) (v - w)
  rcases eq_or_lt_of_le (norm_nonneg (v - w)) with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

/-- **The boundary layer of a convex body is covered by `≲ ε^{−(d − 1)}` balls of radius
`≍ ε`.** Let `C` be a compact convex subset of the Euclidean ball of radius `R > 0` in `ℝ^d`,
`ε > 0` and `m ≥ 1`. The layer `C^ε ∖ εC` between the open `ε`-neighbourhood and the inner
parallel set `{x : d(x, Cᶜ) > ε}` is covered by at most `2d(m + 1)^{d − 1}` closed balls of
radius `4ε + 4√d R/m`. Their centers are the nearest points in `C` of the grid points on the
boundary of the cube `[−2R, 2R]^d`. -/
theorem exists_cover_thickening_diff_innerParallel {R : ℝ} (hR : 0 < R)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hcpt : IsCompact C) (hC : Convex ℝ C)
    (hCR : C ⊆ closedBall 0 R) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin d)), F.card ≤ 2 * d * (m + 1) ^ (d - 1) ∧
      thickening ε C \ innerParallel ε C ⊆
        ⋃ y ∈ F, closedBall y (4 * ε + Real.sqrt d * (2 * (2 * R) / m)) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp⟩
  choose π hπC hπ using exists_nearest_convex hne hcpt.isComplete hC
  set δ := Real.sqrt d * (2 * (2 * R) / m)
  set Z := (cubeShellIdx d m).image (euclidGridPoint (-(2 * R)) (2 * (2 * R) / m))
  refine ⟨Z.image π, Finset.card_image_le.trans (Finset.card_image_le.trans
    (card_cubeShellIdx_le d m)), ?_⟩
  -- a point of `C` that is the nearest point of some outside point is near `π Z`
  have hnear : ∀ a p, p ∈ C → a ≠ p → (∀ y ∈ C, ⟪a - p, y - p⟫ ≤ 0) →
      ∃ z ∈ Z, ‖p - π z‖ ≤ δ := by
    intro a p hp hap hvar
    have hn : 0 < ‖a - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hap)
    set u := ‖a - p‖⁻¹ • (a - p) with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    obtain ⟨t, ht, hbox, i, hi⟩ := exists_ray_mem_cubeShell (R := R) (ρ := 2 * R) (by linarith)
      (mem_closedBall_zero_iff.1 (hCR hp)) hu1
    obtain ⟨k, hk1, hk0, hkd⟩ := exists_euclidGridPoint_near (ρ := 2 * R) (by positivity) hm hbox
    have hkZ : euclidGridPoint (-(2 * R)) (2 * (2 * R) / m) k ∈ Z := by
      refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, ?_⟩)
      rcases (abs_eq (by positivity)).1 hi with h | h
      · exact Or.inr (hk1 i h)
      · exact Or.inl (hk0 i h)
    refine ⟨_, hkZ, ?_⟩
    have hvar' : ∀ y ∈ C, ⟪p + t • u - p, y - p⟫ ≤ 0 := by
      intro y hy
      rw [add_sub_cancel_left, real_inner_smul_left, hu, real_inner_smul_left]
      have : 0 ≤ t := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos this
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hvar y hy))
    exact (norm_sub_le_of_nearest_nearest hvar' hp (hπ _) (hπC _)).trans hkd
  intro x ⟨hxt, hxi⟩
  simp only [innerParallel, mem_ofPred_eq, not_lt] at hxi
  refine mem_iUnion₂.2 ?_
  by_cases hxC : x ∈ C
  · -- `x` is within `ε` of the complement
    obtain ⟨z', hz'C, hz'⟩ := infEDist_lt_iff.1 (hxi.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith : ε < 2 * ε)))
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by linarith), dist_eq_norm] at hz'
    have hne' : z' ≠ π z' := fun h => hz'C (h ▸ hπC z')
    obtain ⟨z, hz, hzd⟩ := hnear z' (π z') (hπC z') hne' (hπ z')
    refine ⟨π z, Finset.mem_image_of_mem _ hz, mem_closedBall.2 ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖z' - π z'‖ ≤ ‖z' - x‖ := norm_sub_le_of_nearest (hπ z') hxC
    have h2 : ‖x - π z‖ ≤ ‖x - z'‖ + ‖z' - π z'‖ + ‖π z' - π z‖ := by
      have := norm_add₃_le (a := x - z') (b := z' - π z') (c := π z' - π z)
      simpa using this
    rw [norm_sub_rev z' x] at h1
    linarith
  · obtain ⟨y, hyC, hy⟩ := mem_thickening_iff.1 hxt
    have hne' : x ≠ π x := fun h => hxC (h ▸ hπC x)
    obtain ⟨z, hz, hzd⟩ := hnear x (π x) (hπC x) hne' (hπ x)
    refine ⟨π z, Finset.mem_image_of_mem _ hz, mem_closedBall.2 ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖x - π x‖ ≤ ‖x - y‖ := norm_sub_le_of_nearest (hπ x) hyC
    rw [← dist_eq_norm] at h1
    have h2 : ‖x - π z‖ ≤ ‖x - π x‖ + ‖π x - π z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [dist_eq_norm] at h1 hy
    linarith

/-- **Volume of the boundary layer of a convex body** (the bound `λ(C^ε ∖ εC) ≤ K₀ε` in the
proof of Corollary 2.7.13, p. 243, which the book states without proof). For `d ≥ 1`,
`0 < ε ≤ R` and every compact convex subset `C` of the Euclidean ball of radius `R` in `ℝ^d`,
`λ(C^ε ∖ εC) ≤ 2d · 5^d (6√d R)^{d − 1} λ(B(0, 1)) · ε`. The constant is uniform over `C`
(it depends only on `d` and `R`); `C^ε` is the open `ε`-neighbourhood and
`εC = {x : d(x, Cᶜ) > ε}`. -/
theorem volume_thickening_diff_innerParallel_le (hd : 0 < d) {R ε : ℝ} (hε : 0 < ε)
    (hεR : ε ≤ R) {C : Set (EuclideanSpace ℝ (Fin d))} (hcpt : IsCompact C) (hC : Convex ℝ C)
    (hCR : C ⊆ closedBall 0 R) :
    MeasureTheory.volume (thickening ε C \ innerParallel ε C) ≤
      ENNReal.ofReal (2 * d * 5 ^ d * (6 * Real.sqrt d * R) ^ (d - 1) * ε) *
        MeasureTheory.volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hR : 0 < R := hε.trans_le hεR
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 hdr
  set m := ⌈4 * Real.sqrt d * R / ε⌉₊ with hmdef
  have hm1 : 4 * Real.sqrt d * R / ε ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < 4 * Real.sqrt d * R / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm1
  have hm : 0 < m := by exact_mod_cast hmpos
  obtain ⟨F, hF, hsub⟩ := exists_cover_thickening_diff_innerParallel hR hcpt hC hCR hm hε
  have hδ : Real.sqrt d * (2 * (2 * R) / m) ≤ ε := by
    rw [show Real.sqrt d * (2 * (2 * R) / m) = 4 * Real.sqrt d * R / m by ring,
      div_le_iff₀ hmpos]
    have := mul_le_mul_of_nonneg_left hm1 hε.le
    rw [show ε * (4 * Real.sqrt d * R / ε) = 4 * Real.sqrt d * R by field_simp] at this
    linarith
  set r := 4 * ε + Real.sqrt d * (2 * (2 * R) / m)
  have hr0 : 0 ≤ r := by positivity
  have hr : r ≤ 5 * ε := by linarith
  have hball : ∀ y : EuclideanSpace ℝ (Fin d), MeasureTheory.volume (closedBall y r) ≤
      ENNReal.ofReal ((5 * ε) ^ d) *
        MeasureTheory.volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    intro y
    rw [MeasureTheory.Measure.addHaar_closedBall' _ _ hr0, finrank_euclideanSpace_fin]
    gcongr
  have hmb : (m : ℝ) + 1 ≤ 6 * Real.sqrt d * R / ε := by
    have : 1 ≤ Real.sqrt d * R / ε := by
      rw [le_div_iff₀ hε]; nlinarith
    have e : 6 * Real.sqrt d * R / ε = 4 * Real.sqrt d * R / ε + 2 * (Real.sqrt d * R / ε) := by
      ring
    rw [e]; linarith
  calc MeasureTheory.volume (thickening ε C \ innerParallel ε C)
      ≤ MeasureTheory.volume (⋃ y ∈ F, closedBall y r) := MeasureTheory.measure_mono hsub
    _ ≤ ∑ y ∈ F, MeasureTheory.volume (closedBall y r) :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ F, ENNReal.ofReal ((5 * ε) ^ d) *
          MeasureTheory.volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        Finset.sum_le_sum fun y _ => hball y
    _ = (F.card : ℝ≥0∞) * (ENNReal.ofReal ((5 * ε) ^ d) *
          MeasureTheory.volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (2 * d * 5 ^ d * (6 * Real.sqrt d * R) ^ (d - 1) * ε) *
          MeasureTheory.volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hFr : (F.card : ℝ) ≤ 2 * d * ((m : ℝ) + 1) ^ (d - 1) := by exact_mod_cast hF
        have hp : ((m : ℝ) + 1) ^ (d - 1) ≤ (6 * Real.sqrt d * R / ε) ^ (d - 1) :=
          pow_le_pow_left₀ (by positivity) hmb _
        have hεd : (5 * ε) ^ d = 5 ^ d * ε ^ (d - 1) * ε := by
          rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
        have hq : (6 * Real.sqrt d * R / ε) ^ (d - 1) * ε ^ (d - 1) =
            (6 * Real.sqrt d * R) ^ (d - 1) := by
          rw [← mul_pow, div_mul_cancel₀ _ hε.ne']
        calc (F.card : ℝ) * (5 * ε) ^ d ≤ 2 * d * ((m : ℝ) + 1) ^ (d - 1) * (5 * ε) ^ d :=
              mul_le_mul_of_nonneg_right hFr (by positivity)
          _ ≤ 2 * d * (6 * Real.sqrt d * R / ε) ^ (d - 1) * (5 * ε) ^ d := by gcongr
          _ = 2 * d * 5 ^ d * ((6 * Real.sqrt d * R / ε) ^ (d - 1) * ε ^ (d - 1)) * ε := by
              rw [hεd]; ring
          _ = 2 * d * 5 ^ d * (6 * Real.sqrt d * R) ^ (d - 1) * ε := by rw [hq]

end Volume

section Corollary

open MeasureTheory

variable {d : ℕ}

/-- **Corollary 2.7.13, all dimensions, with a logarithmic factor** (p. 243). Let `d ≥ 1`,
`0 < ε ≤ R`, `0 < p < ∞`, and let `Q` be a finite measure on `ℝ^d` with `Q(A) ≤ κ λ(A)` for
measurable `A` (for instance `Q` with a Lebesgue density bounded by `κ`). Let `𝒞` be the
class of indicators of the compact convex subsets of the Euclidean ball of radius `R`. Then
for every `η > (κ K₀ ε)^{1/p}`, with `K₀ = 2d · 5^d (6dR)^{d − 1} λ(B(0, 1))` (the area bound
at radius `√d R`, since the grid-polytope centers lie in `B(0, √d R)`), the bracketing number
`N_[](η, 𝒞, L_p(Q))` is finite and
`log N_[](η, 𝒞, L_p(Q)) ≤ 3d² (6√d)^{d − 1} (R/ε)^{(d − 1)/2} log(10√d R/ε)`.
Taking `ε ≍ η^p` gives `log N_[](η, 𝒞, L_p(Q)) ≲ η^{−(d − 1)p/2} log(1/η)`.

Deviations from the book. The book's bound is `≲ η^{−(d − 1)p/2}` (with `r` for `p`), without
the factor `log(1/η)`; the factor comes from the Hausdorff entropy bound used here
(`exists_hausdorffNet_convex`), which carries `log(1/ε)` in place of Bronštein's sharp bound.
The book's area bound `λ(C^ε ∖ εC) ≤ K₀ε` (stated there without proof) is proved here
(`volume_thickening_diff_innerParallel_le`), and the bracket construction is the book's
(`lpBracketingNumber_convexSets_le`). `Q` need not be a probability measure or absolutely
continuous beyond `Q ≤ κλ`; any bounded set lies in a ball `B(0, R)`. -/
theorem lpBracketingNumber_convexBodies_le (hd : 0 < d) {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure Q] {κ : ℝ≥0∞}
    (hQ : ∀ A, MeasurableSet A → Q A ≤ κ * volume A) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    {η : ℝ≥0∞}
    (hη : (κ * (ENNReal.ofReal (2 * d * 5 ^ d * (6 * d * R) ^ (d - 1) * ε) *
      volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))) ^ (1 / p.toReal) < η) :
    lpBracketingNumber Q p η ((fun K => K.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) ''
        {K | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 R}) ≠ ⊤ ∧
      Real.log (lpBracketingNumber Q p η
        ((fun K => K.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) ''
          {K | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 R})).toNat ≤
        3 * d ^ 2 * (6 * Real.sqrt d) ^ (d - 1) * Real.sqrt (R / ε) ^ (d - 1) *
          Real.log (10 * Real.sqrt d * R / ε) := by
  have hR : 0 < R := hε.trans_le hεR
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 hdr
  obtain ⟨S, hSC, hSnet, hSlog⟩ := exists_hausdorffNet_convex hd hε hεR
  have hb := lpBracketingNumber_convexSets_le
    (𝒞 := {K : Set (EuclideanSpace ℝ (Fin d)) | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 R})
    (Q := Q) (fun D hD => ⟨hD.2.1, hD.1.isComplete⟩) S hε
    (fun D hD => by
      obtain ⟨C, hC, hDC⟩ := hSnet D hD.1 hD.2.1 hD.2.2
      exact ⟨C, hC, by rw [hausdorffEDist_comm]; exact hDC⟩) hp0 hptop (η := η) (fun C hC => ?_)
  · refine ⟨ne_top_of_le_ne_top (by simp) hb, ?_⟩
    have hnat := ENat.toNat_le_toNat hb (by simp)
    rw [ENat.toNat_natCast] at hnat
    have hlog0 : 0 ≤ Real.log (10 * Real.sqrt d * R / ε) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hε]; nlinarith
    rcases Nat.eq_zero_or_pos (lpBracketingNumber Q p η
        ((fun K => K.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) ''
          {K | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 R})).toNat with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · refine le_trans (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hnat)) hSlog
  · obtain ⟨hCc, hCv, hCR⟩ := hSC C hC
    have hmeas : MeasurableSet (thickening ε C \ innerParallel ε C) :=
      isOpen_thickening.measurableSet.diff
        (measurableSet_lt measurable_const continuous_infEDist.measurable)
    have hvol := volume_thickening_diff_innerParallel_le hd hε
      (hεR.trans (le_mul_of_one_le_left hR.le hsd)) hCc hCv hCR
    have hK : (6 * Real.sqrt d * (Real.sqrt d * R)) = 6 * d * R := by
      rw [← mul_assoc, mul_assoc 6, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [hK] at hvol
    refine lt_of_le_of_lt (ENNReal.rpow_le_rpow ((hQ _ hmeas).trans ?_) (by positivity)) hη
    exact mul_le_mul_right hvol κ

end Corollary

section Examples

open MeasureTheory

/-- Non-vacuity of the polytope approximation: the closed unit disc is within Hausdorff
distance `16/m²` of a polygon with at most `4(m + 1)` vertices. -/
example (m : ℕ) (hm : 0 < m) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin 2)),
      (F : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 1 ∧
      F.card ≤ 2 * 2 * (m + 1) ^ (2 - 1) ∧ F.Nonempty ∧
      hausdorffEDist (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        ENNReal.ofReal (8 * (2 : ℕ) * 1 / m ^ 2) :=
  exists_polytope_euclidean one_pos ⟨0, mem_closedBall_self zero_le_one⟩
    (isCompact_closedBall _ _) (convex_closedBall _ _) subset_rfl two_pos hm

/-- Non-vacuity of Lemma 2.7.12: both bounds apply to one net in the plane, so the Hausdorff
`1/16`-entropy of the compact convex subsets of the unit disc is at least `log 2 · 2^{1/4}`
(written `√(1/(8√2 · (1/16)))`) and finite. -/
example : ∃ S : Finset (Set (EuclideanSpace ℝ (Fin 2))),
    (∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → Convex ℝ K → K ⊆ closedBall 0 1 →
      ∃ C ∈ S, hausdorffEDist K C < ENNReal.ofReal (1 / 16)) ∧
    Real.log 2 * Real.sqrt (1 / (4 * (2 : ℕ) * Real.sqrt (2 : ℕ) * (1 / 16))) ^ (2 - 1) ≤
      Real.log S.card := by
  obtain ⟨S, -, hS, -⟩ := exists_hausdorffNet_convex (d := 2) two_pos (R := 1) (ε := 1 / 16)
    (by norm_num) (by norm_num)
  refine ⟨S, hS, le_log_card_of_hausdorffNet_convex two_pos one_pos (by norm_num) ?_ S hS⟩
  have h2 : Real.sqrt (2 : ℕ) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [le_div_iff₀ (by positivity)]
  push_cast at h2 ⊢
  nlinarith [Real.sqrt_nonneg 2]

/-- Non-vacuity of the area bound: the closed unit disc. -/
example : volume (thickening (1 / 2) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) \
      innerParallel (1 / 2) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ≤
    ENNReal.ofReal (2 * (2 : ℕ) * 5 ^ 2 * (6 * Real.sqrt (2 : ℕ) * 1) ^ (2 - 1) * (1 / 2)) *
      volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  volume_thickening_diff_innerParallel_le two_pos (by norm_num) (by norm_num)
    (isCompact_closedBall _ _) (convex_closedBall _ _) subset_rfl

/-- Non-vacuity of Corollary 2.7.13 at a finite bracket size: for Lebesgue measure on the unit
disc (`κ = 1`, `p = 1`), the class of compact convex subsets of the disc has finite
`L₁`-bracketing number at `η = 1/2`. -/
example : lpBracketingNumber ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (closedBall 0 1)) 1 (ENNReal.ofReal (1 / 2))
      ((fun K => K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) ''
        {K | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 1}) ≠ ⊤ := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (closedBall 0 1)) := isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  refine (lpBracketingNumber_convexBodies_le (d := 2) two_pos (R := 1) (ε := 1 / 10000)
    (by norm_num) (by norm_num) (κ := 1)
    (fun A _ => by rw [one_mul]; exact Measure.restrict_le_self A) one_ne_zero
    ENNReal.one_ne_top ?_).1
  rw [EuclideanSpace.volume_closedBall_fin_two, one_mul, ENNReal.toReal_one, div_one,
    ENNReal.rpow_one, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_
  push_cast
  nlinarith [Real.pi_le_four]

end Examples

end EmpiricalProcess
