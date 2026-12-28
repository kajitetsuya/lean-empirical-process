/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MEstimators
import EmpiricalProcess.Weak.ProductSpaces
import EmpiricalProcess.DirectionalDelta.Basic

/-!
# M-estimators at a boundary: Theorem 3.2.16 with a tangent cone

van der Vaart and Wellner (2023), Theorem 3.2.16 (p. 407; proof p. 408) assumes that the
parameter set `Θ` is open. This file drops that assumption: `Θ` is an arbitrary set containing
`θ₀`, approximated near `θ₀` by a convex cone `Λ` in the sense of Chernoff (1954), and the
conclusion `rₙ(θ̂ₙ − θ₀) = −V⁻¹Zₙ + o*_P(1)` becomes `rₙ(θ̂ₙ − θ₀) = Ĥ(Zₙ) + o*_P(1)`, where
`Ĥ(z)` is the maximizer of `h ↦ h'z + ½ h'Vh` over `h ∈ Λ`. In the book's sign convention (`V`
negative definite), for symmetric `V`, `Ĥ(z)` is the projection of `−V⁻¹z` onto `Λ` in the norm
`h ↦ (−h'Vh)^{1/2}` (for non-symmetric `V`, replace `V` by its symmetric part `V_s`);
in the minimization convention of the classical boundary literature (Chernoff (1954),
Self and Liang (1987), Geyer (1994), Andrews (1999)) it is `argmin_{h ∈ Λ} (−h'Z + ½ h'(−V)h)`.
This boundary version is not in the book; it is the library's own generalization, and the
classical references enter only through the form of the conditions, not through any result.

## Setting and encodings (the library's own)

The conventions of `EmpiricalProcess/Statistics/MEstimators.lean` are kept: `BoundedOuterProb`,
`TendstoZeroOuterProb`, `LittleOOuterProb`, the remainder `linRem` and its rate `linRate`, and
near-maximization `P*(∃ θ ∈ Θ, Mₙ(θ̂ₙ) + η rₙ⁻² < Mₙ(θ)) → 0` for every `η > 0`.

* **The cone.** `Λ ⊆ E` is convex and closed under multiplication by positive scalars (it then
  contains `0` once a maximizer map exists). It need not be closed: closedness only matters for
  the existence of the maximizer `Ĥ`, which enters as a map `H : E → E` with `H z ∈ Λ`
  maximizing `quadCrit V z` over `Λ`. `exists_isMaxOn_quadCrit` supplies such a maximizer when
  `E` is complete and `Λ` closed.
* **Chernoff regularity** (Chernoff (1954), the two `o(·)` conditions of his definition of a set
  approximated by a cone), written without distance functions:
  `happrox`: every `θ ∈ Θ` near `θ₀` is within `ε‖θ − θ₀‖` of `θ₀ + Λ`;
  `hreach`: every `θ₀ + λ` with `λ ∈ Λ` small is within `ε‖λ‖` of `Θ`.
* **The quadratic criterion** is `quadCrit V z h = h'z + ½ h'Vh` (`⟪h, z⟫ + ½⟪V h, h⟫`).

## Main declarations

* `tendstoZero_linearization_cone`: Theorem 3.2.16 with `Θ` approximated by a cone.
* `tendstoZero_linearization_cone_of_rate`: its form when `rₙ(θ̂ₙ − θ₀)` is known to be
  `O*_P(1)` (the book's last assertion of Theorem 3.2.16).
* `weakConv_smul_sub_of_tendstoZero` (alias `weakConv_of_tendstoZero_cone`): with `Zₙ ⇝ L`
  and continuous `Ĥ`, `rₙ(θ̂ₙ − θ₀) ⇝ L ∘ Ĥ⁻¹` (via the library's perturbation form of
  Slutsky's lemma, `weakConv_of_dist_le`).
* Properties of the limit map `Ĥ`: separation (`quadCrit_add_sq_le_of_isMax`), uniqueness
  (`eq_of_isMax_quadCrit`), `‖Ĥ z‖ ≤ ‖z‖/c`, Lipschitz with constant `1/c`
  (`norm_sub_le_of_isMax_quadCrit`), positive homogeneity (`smul_of_isMax_quadCrit`),
  Hadamard directional differentiability at `0` with derivative `Ĥ` itself
  (`hadamardDirDiff_of_isMax_quadCrit`, in the sense of `HadamardDirDiff`,
  `DirectionalDelta/Basic.lean`), and nonlinearity: if `Ĥ` is odd (in particular if it is
  linear) then `Λ = −Λ`, so `Λ` is a subspace (`neg_mem_of_odd_isMax_quadCrit`, with
  `V` symmetric). Thus away from the interior case the limit is a nonlinear, directionally
  differentiable transformation of the limit of `Zₙ`, the setting in which Fang and Santos
  (2019) show that the standard bootstrap fails.
* Non-vacuity: `halfLine_isMax`, `halfLine_chernoff` and `halfLine_not_additive` for
  `θ₀ = 0`, `Θ = Λ = [0, ∞)`, `V = −v` (`v > 0`), where `Ĥ(z) = max(z/v, 0)`;
  for `v = 1` this is the derivative `maxZeroDeriv 0` of Fang and Santos (2019), Example 2.1
  (`halfLine_one_eq_maxZeroDeriv`).

## Deviations and generality

* The book's open `Θ` is replaced by any `Θ ∋ θ₀` satisfying Chernoff regularity with respect to
  a convex cone `Λ`; `Θ` open (or `θ₀` interior) is the case `Λ = E`, where `Ĥ(z) = −V⁻¹z` for
  symmetric `V` (`eq_of_isMax_quadCrit_univ`, via `quad_add_le_quad_max` of `MEstimators.lean`,
  Example 3.2.12, p. 402); for non-symmetric `V` it is `−V_s⁻¹z`, `V_s` the symmetric part.
* `V` need not be symmetric and no inverse of `V` is used: only `h'Vh ≤ −c‖h‖²` (`c > 0`) and
  continuity of `V` enter. Symmetry is used only in `neg_mem_of_odd_isMax_quadCrit` and
  `eq_of_isMax_quadCrit_univ`. In a Hilbert space (in particular in finite dimension) a
  symmetric coercive `V` is invertible (Lax–Milgram), so dropping invertibility is a gain only
  for incomplete `E` or non-symmetric `V`.
* `0 ∈ Λ` is not assumed in the main theorems: `Ĥ(0) = 0 ∈ Λ` follows from the cone property
  and coercivity (`map_zero_of_isMax_quadCrit`, `zero_mem_of_isMax_quadCrit`).
* The two-term expansion `M(θ₀ + h) = M(θ₀) + ½ h'Vh + o(‖h‖²)` (footnote, p. 407) is required
  only for `θ₀ + h ∈ Θ`; values of `M` off `Θ` are irrelevant. Internally `M` is replaced by
  its extension by the quadratic off `Θ`, so that the interior-case lemmas of
  `MEstimators.lean` apply verbatim.
* `rₙ → ∞` is explicit (as in `MEstimators.lean`), and the stochastic differentiability
  condition is required for `Θ`-valued sequences only.
* The comparison point `θ₀ − rₙ⁻¹V⁻¹Zₙ` of the book's proof is replaced by a point of `Θ` near
  `θ₀ + rₙ⁻¹Ĥ(Zₙ)`, constructed from `hreach`; the completing-the-square step is replaced by the
  separation inequality `h'z + ½h'Vh + (c/2)‖h − Ĥ(z)‖² ≤ Ĥ(z)'z + ½Ĥ(z)'VĤ(z)` on `Λ`
  (a variational inequality, which uses convexity of `Λ`).

## Not done

* A nonzero first derivative of `M` at `θ₀` (allowed in parts of the boundary literature, e.g.
  Andrews (1999)) is not treated: the expansion has no linear term.
* `Ĥ` is shown Hadamard directionally differentiable only at `0`; directional
  differentiability of metric projections onto convex cones at other points (Zarantonello) is
  not formalized, nor the failure of the bootstrap itself for this limit.
-/

namespace EmpiricalProcess.MEstimators

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

/-! ### The quadratic criterion and its maximizer over a convex cone -/

section Quad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The local criterion `h ↦ h'z + ½ h'Vh` of the proof of Theorem 3.2.16 (p. 408; Example 3.2.12,
p. 402). The library's own name. -/
noncomputable def quadCrit (V : E →L[ℝ] E) (z u : E) : ℝ := ⟪u, z⟫ + 1 / 2 * ⟪V u, u⟫

theorem quadCrit_zero_right (V : E →L[ℝ] E) (z : E) : quadCrit V z 0 = 0 := by
  simp [quadCrit]

theorem quadCrit_add_smul (V : E →L[ℝ] E) (z u d : E) (t : ℝ) :
    quadCrit V z (u + t • d) = quadCrit V z u +
      t * (⟪d, z⟫ + 1 / 2 * (⟪V u, d⟫ + ⟪V d, u⟫)) + t ^ 2 * (1 / 2 * ⟪V d, d⟫) := by
  simp only [quadCrit, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem quadCrit_smul (V : E →L[ℝ] E) (z u : E) (t : ℝ) :
    quadCrit V (t • z) (t • u) = t ^ 2 * quadCrit V z u := by
  simp only [quadCrit, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- **Separation of the maximizer over a convex set** (the library's own; it replaces the
completing-the-square step of the proof of Theorem 3.2.16, p. 408, and Example 3.2.12, p. 402):
if `u` maximizes `h ↦ h'z + ½h'Vh` over a convex `Λ ∋ u` and `h'Vh ≤ −c‖h‖²`, then for every
`h ∈ Λ`, `h'z + ½h'Vh + (c/2)‖h − u‖² ≤ u'z + ½u'Vu`. `V` need not be symmetric. -/
theorem quadCrit_add_sq_le_of_isMax (V : E →L[ℝ] E) {c : ℝ}
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) {Λ : Set E} (hΛ : Convex ℝ Λ) {z u : E}
    (hu : u ∈ Λ) (hmax : ∀ h ∈ Λ, quadCrit V z h ≤ quadCrit V z u) {h : E} (hh : h ∈ Λ) :
    quadCrit V z h + c / 2 * ‖h - u‖ ^ 2 ≤ quadCrit V z u := by
  set d := h - u with hd
  set g := ⟪d, z⟫ + 1 / 2 * (⟪V u, d⟫ + ⟪V d, u⟫) with hg
  set a := ⟪V d, d⟫ with ha
  have hstep : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * g + t ^ 2 * (1 / 2 * a) ≤ 0 := by
    intro t ht0 ht1
    have hmem : u + t • d ∈ Λ := by
      have := hΛ hu hh (sub_nonneg.2 ht1) ht0 (by ring)
      convert this using 1
      simp only [hd, smul_sub, sub_smul, one_smul]
      abel
    have := hmax _ hmem
    rw [quadCrit_add_smul] at this
    rw [hg, ha]
    linarith
  have hg0 : g ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set D := g + 2 * (|a| + 1) with hD_def
    have hD : 0 < D := by positivity
    set t := g / D with ht_def
    have htD : t * D = g := div_mul_cancel₀ g hD.ne'
    have ht0 : 0 < t := div_pos hpos hD
    have ht1 : t ≤ 1 := (div_le_one hD).2 (by linarith [abs_nonneg a])
    have h1 := hstep t ht0.le ht1
    have h2 : g + t * (1 / 2 * a) ≤ 0 := by
      by_contra h3
      push Not at h3
      have := mul_pos ht0 h3
      nlinarith
    have h4 : -|a| ≤ a := neg_abs_le a
    nlinarith [abs_nonneg a]
  have hq : quadCrit V z h = quadCrit V z u + g + 1 / 2 * a := by
    have := quadCrit_add_smul V z u d 1
    rw [one_smul, hd, add_sub_cancel] at this
    rw [this]
    ring
  have := hVneg d
  rw [hq]
  nlinarith

/-- Local Lipschitz bound for `quadCrit`: `|q(u) − q(u')| ≤ ‖u − u'‖ (‖z‖ + ‖V‖(‖u‖ + ‖u'‖)/2)`. -/
theorem abs_quadCrit_sub_le (V : E →L[ℝ] E) (z u u' : E) :
    |quadCrit V z u - quadCrit V z u'| ≤ ‖u - u'‖ * (‖z‖ + ‖V‖ * ((‖u‖ + ‖u'‖) / 2)) := by
  have heq : quadCrit V z u - quadCrit V z u' =
      ⟪u - u', z⟫ + 1 / 2 * (⟪V (u - u'), u⟫ + ⟪V u', u - u'⟫) := by
    simp only [quadCrit, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [heq]
  have h1 := abs_real_inner_le_norm (u - u') z
  have h2 : |⟪V (u - u'), u⟫| ≤ ‖V‖ * ‖u - u'‖ * ‖u‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (V.le_opNorm _) (norm_nonneg _))
  have h3 : |⟪V u', u - u'⟫| ≤ ‖V‖ * ‖u'‖ * ‖u - u'‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (V.le_opNorm _) (norm_nonneg _))
  have h4 : |⟪u - u', z⟫ + 1 / 2 * (⟪V (u - u'), u⟫ + ⟪V u', u - u'⟫)| ≤
      |⟪u - u', z⟫| + 1 / 2 * (|⟪V (u - u'), u⟫| + |⟪V u', u - u'⟫|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    gcongr
    exact abs_add_le _ _
  calc _ ≤ _ := h4
    _ ≤ ‖u - u'‖ * ‖z‖ + 1 / 2 * (‖V‖ * ‖u - u'‖ * ‖u‖ + ‖V‖ * ‖u'‖ * ‖u - u'‖) := by
        linarith
    _ = _ := by ring

theorem abs_quadCrit_sub_le_of_le (V : E →L[ℝ] E) {z u u' : E} {K R : ℝ} (hz : ‖z‖ ≤ K)
    (hu : ‖u‖ ≤ R) (hu' : ‖u'‖ ≤ R) :
    |quadCrit V z u - quadCrit V z u'| ≤ ‖u - u'‖ * (K + ‖V‖ * R) := by
  refine (abs_quadCrit_sub_le V z u u').trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have : (‖u‖ + ‖u'‖) / 2 ≤ R := by linarith
  have := mul_le_mul_of_nonneg_left this (norm_nonneg V)
  linarith

variable {V : E →L[ℝ] E} {c : ℝ} {Λ : Set E} {H : E → E}

/-- The maximizer is bounded: `c ‖Ĥ(z)‖ ≤ ‖z‖` (uses `0 ∈ Λ`). -/
theorem mul_norm_le_of_isMax_quadCrit (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2)
    (hΛ : Convex ℝ Λ) (hΛ0 : (0 : E) ∈ Λ) {z u : E} (hu : u ∈ Λ)
    (hmax : ∀ h ∈ Λ, quadCrit V z h ≤ quadCrit V z u) : c * ‖u‖ ≤ ‖z‖ := by
  have h1 := quadCrit_add_sq_le_of_isMax V hVneg hΛ hu hmax hΛ0
  rw [quadCrit_zero_right, zero_sub, norm_neg] at h1
  have h2 := hVneg u
  have h3 := real_inner_le_norm u z
  have h4 : c * ‖u‖ ^ 2 ≤ ‖u‖ * ‖z‖ := by
    unfold quadCrit at h1
    nlinarith
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · nlinarith

/-- **Uniqueness** of the maximizer over a convex set. -/
theorem eq_of_isMax_quadCrit (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (hc : 0 < c)
    (hΛ : Convex ℝ Λ) {z u w : E} (hu : u ∈ Λ) (hw : w ∈ Λ)
    (hmu : ∀ h ∈ Λ, quadCrit V z h ≤ quadCrit V z u)
    (hmw : ∀ h ∈ Λ, quadCrit V z h ≤ quadCrit V z w) : u = w := by
  have h1 := quadCrit_add_sq_le_of_isMax V hVneg hΛ hw hmw hu
  have h2 := hmu w hw
  have h3 : ‖u - w‖ ^ 2 ≤ 0 := by nlinarith
  have h4 : ‖u - w‖ = 0 := by nlinarith [norm_nonneg (u - w)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

/-- **The interior case** (Theorem 3.2.16 as stated, p. 407; Example 3.2.12, p. 402): for
symmetric `V` and `Λ = E`, the maximizer of `h ↦ h'z + ½h'Vh` is `−V⁻¹z`: if `V w = −z`, every
maximizer over `E` equals `w` (via `quad_add_le_quad_max` of `MEstimators.lean`). -/
theorem eq_of_isMax_quadCrit_univ (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (hc : 0 < c)
    (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {z w u : E} (hw : V w = -z)
    (hmax : ∀ h ∈ (univ : Set E), quadCrit V z h ≤ quadCrit V z u) : u = w := by
  refine eq_of_isMax_quadCrit hVneg hc convex_univ (mem_univ u) (mem_univ w) hmax
    fun h _ => ?_
  have hw' : V (-w) = z := by rw [map_neg, hw, neg_neg]
  have h1 := quad_add_le_quad_max V hV hVneg hw' h
  rw [neg_neg] at h1
  have h2 : 0 ≤ c / 2 * ‖h - w‖ ^ 2 := mul_nonneg (div_nonneg hc.le zero_le_two) (sq_nonneg _)
  unfold quadCrit
  linarith

variable (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (hc : 0 < c) (hΛ : Convex ℝ Λ)
  (hHmem : ∀ z, H z ∈ Λ) (hHmax : ∀ z, ∀ h ∈ Λ, quadCrit V z h ≤ quadCrit V z (H z))
include hVneg hΛ hHmem hHmax

/-- **The maximizer map is Lipschitz** with constant `1/c`: `c ‖Ĥ(z) − Ĥ(z')‖ ≤ ‖z − z'‖`. -/
theorem norm_sub_le_of_isMax_quadCrit (z z' : E) :
    c * ‖H z - H z'‖ ≤ ‖z - z'‖ := by
  have h1 := quadCrit_add_sq_le_of_isMax V hVneg hΛ (hHmem z) (hHmax z) (hHmem z')
  have h2 := quadCrit_add_sq_le_of_isMax V hVneg hΛ (hHmem z') (hHmax z') (hHmem z)
  have hn : ‖H z' - H z‖ = ‖H z - H z'‖ := norm_sub_rev _ _
  rw [hn] at h1
  have h3 : c * ‖H z - H z'‖ ^ 2 ≤ ⟪H z - H z', z - z'⟫ := by
    simp only [quadCrit, inner_sub_left, inner_sub_right] at h1 h2 ⊢
    linarith
  have h4 := real_inner_le_norm (H z - H z') (z - z')
  rcases (norm_nonneg (H z - H z')).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · nlinarith

include hc in
theorem lipschitzWith_of_isMax_quadCrit : LipschitzWith (Real.toNNReal c⁻¹) H := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), dist_eq_norm, dist_eq_norm,
    ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  exact norm_sub_le_of_isMax_quadCrit hVneg hΛ hHmem hHmax z z'

/-- **Positive homogeneity** of the maximizer map over a cone: `Ĥ(tz) = tĤ(z)` for `t > 0`. -/
theorem smul_of_isMax_quadCrit (hc : 0 < c) (hΛsmul : ∀ t : ℝ, 0 < t → ∀ l ∈ Λ, t • l ∈ Λ)
    {t : ℝ} (ht : 0 < t) (z : E) : H (t • z) = t • H z := by
  refine eq_of_isMax_quadCrit hVneg hc hΛ (hHmem _) (hΛsmul t ht _ (hHmem z)) (hHmax _) ?_
  intro h hh
  have h1 := hHmax z (t⁻¹ • h) (hΛsmul _ (inv_pos.2 ht) _ hh)
  have e1 : quadCrit V (t • z) h = t ^ 2 * quadCrit V z (t⁻¹ • h) := by
    rw [← quadCrit_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [e1, quadCrit_smul]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg t)

omit hΛ in
include hc in
/-- `Ĥ(0) = 0` over a cone (no convexity and no `0 ∈ Λ` needed): `½Ĥ(0) ∈ Λ` and maximality give
`Ĥ(0)'VĤ(0) ≥ 0`, which coercivity allows only at `0`. -/
theorem map_zero_of_isMax_quadCrit (hΛsmul : ∀ t : ℝ, 0 < t → ∀ l ∈ Λ, t • l ∈ Λ) :
    H 0 = 0 := by
  have h1 := hHmax 0 ((1 / 2 : ℝ) • H 0) (hΛsmul _ (by norm_num) _ (hHmem 0))
  have e : quadCrit V 0 ((1 / 2 : ℝ) • H 0) = (1 / 2) ^ 2 * quadCrit V 0 (H 0) := by
    rw [← quadCrit_smul, smul_zero]
  rw [e] at h1
  have h2 : quadCrit V 0 (H 0) = 1 / 2 * ⟪V (H 0), H 0⟫ := by simp [quadCrit]
  have h3 := hVneg (H 0)
  have h4 : ‖H 0‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖H 0‖]
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg (H 0)])

omit hΛ in
include hc in
/-- A cone carrying a maximizer map contains `0`. -/
theorem zero_mem_of_isMax_quadCrit (hΛsmul : ∀ t : ℝ, 0 < t → ∀ l ∈ Λ, t • l ∈ Λ) :
    (0 : E) ∈ Λ := by
  have := hHmem 0
  rwa [map_zero_of_isMax_quadCrit hVneg hc hHmem hHmax hΛsmul] at this

/-- **The limit map is Hadamard directionally differentiable at `0`** (tangentially to `E`,
Fang and Santos (2019), Definition 2.1 (ii), p. 383), with derivative `Ĥ` itself: it is
continuous and positively homogeneous. -/
theorem hadamardDirDiff_of_isMax_quadCrit (hc : 0 < c)
    (hΛsmul : ∀ t : ℝ, 0 < t → ∀ l ∈ Λ, t • l ∈ Λ) :
    HadamardDirDiff H univ 0 univ H where
  continuousOn :=
    (lipschitzWith_of_isMax_quadCrit hVneg hc hΛ hHmem hHmax).continuous.continuousOn
  tendsto := by
    intro t h h₀ _ ht _ hh _
    have hcont := (lipschitzWith_of_isMax_quadCrit hVneg hc hΛ hHmem hHmax).continuous
    refine ((hcont.tendsto h₀).comp hh).congr fun n => ?_
    simp only [Function.comp, zero_add, map_zero_of_isMax_quadCrit hVneg hc hHmem hHmax hΛsmul,
      sub_zero, smul_of_isMax_quadCrit hVneg hΛ hHmem hHmax hc hΛsmul (ht n), smul_smul,
      inv_mul_cancel₀ (ht n).ne', one_smul]

omit hΛ hHmem hHmax in
include hc in
/-- For symmetric `V` and any `λ`, the point `λ` maximizes `h ↦ quadCrit V (−Vλ) h` over all of
`E` (hence over any `Λ ∋ λ`). With uniqueness (`eq_of_isMax_quadCrit`) this gives `Ĥ(−Vλ) = λ`
for `λ ∈ Λ`, so `Λ` is the range of `Ĥ`. -/
theorem isMax_quadCrit_neg_apply (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) (l h : E) :
    quadCrit V (-V l) h ≤ quadCrit V (-V l) l := by
  have e : quadCrit V (-V l) h - quadCrit V (-V l) l = 1 / 2 * ⟪V (h - l), h - l⟫ := by
    simp only [quadCrit, map_sub, inner_neg_right, inner_sub_left, inner_sub_right]
    have h1 := hV h l
    have h2 := real_inner_comm (V l) h
    have h3 := real_inner_comm (V l) l
    linarith
  have := hVneg (h - l)
  nlinarith [sq_nonneg ‖h - l‖]

/-- **Nonlinearity away from subspaces**: for symmetric `V`, if the maximizer map `Ĥ` is odd
(in particular if it is linear), then `Λ = −Λ`, so the convex cone `Λ` is a subspace. Hence for
a proper cone (a boundary point) the limit `Ĥ(Z)` of Theorem 3.2.16 is a nonlinear map of `Z`. -/
theorem neg_mem_of_odd_isMax_quadCrit (hc : 0 < c) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫)
    (hodd : ∀ z, H (-z) = -H z) {l : E} (hl : l ∈ Λ) : -l ∈ Λ := by
  have h1 : H (-V l) = l := eq_of_isMax_quadCrit hVneg hc hΛ (hHmem _) hl (hHmax _)
    fun h _ => isMax_quadCrit_neg_apply hVneg hc hV l h
  have h2 := hodd (-V l)
  rw [neg_neg, h1] at h2
  rw [← h2]
  exact hHmem _

end Quad

/-! ### Existence of the maximizer over a closed convex set (complete spaces) -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The midpoint inequality for `quadCrit`: `q((a+b)/2) = (q(a)+q(b))/2 − ⅛(a−b)'V(a−b)`. -/
theorem quadCrit_midpoint (V : E →L[ℝ] E) (z a b : E) :
    quadCrit V z ((1 / 2 : ℝ) • (a + b)) =
      (quadCrit V z a + quadCrit V z b) / 2 - 1 / 8 * ⟪V (a - b), a - b⟫ := by
  simp only [quadCrit, map_smul, map_add, map_sub, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

/-- **Existence of the maximizer** of `h ↦ h'z + ½h'Vh` over a nonempty closed convex set in a
complete space, for coercive `V` (`h'Vh ≤ −c‖h‖²`, `c > 0`; `V` need not be symmetric). The
library's own (a projection theorem in the norm `(−h'Vh)^{1/2}`); in finite dimension every
convex cone's closure qualifies. -/
theorem exists_isMaxOn_quadCrit [CompleteSpace E] (V : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) {Λ : Set E} (hΛ : Convex ℝ Λ) (hΛc : IsClosed Λ)
    (hne : Λ.Nonempty) (z : E) : ∃ u ∈ Λ, ∀ h ∈ Λ, quadCrit V z h ≤ quadCrit V z u := by
  -- the supremum is finite
  have hbd : ∀ h, quadCrit V z h ≤ ‖z‖ ^ 2 / (2 * c) := by
    intro h
    have h1 := real_inner_le_norm h z
    have h2 := hVneg h
    unfold quadCrit
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (c * ‖h‖ - ‖z‖)]
  set s := sSup (quadCrit V z '' Λ) with hs_def
  have hne' : (quadCrit V z '' Λ).Nonempty := hne.image _
  have hbdd : BddAbove (quadCrit V z '' Λ) := ⟨_, by rintro _ ⟨h, _, rfl⟩; exact hbd h⟩
  have hle : ∀ h ∈ Λ, quadCrit V z h ≤ s := fun h hh => le_csSup hbdd ⟨h, hh, rfl⟩
  -- a maximizing sequence
  have hex : ∀ k : ℕ, ∃ h ∈ Λ, s - 1 / ((k : ℝ) + 1) < quadCrit V z h := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨h, hh, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne'
      (show s - 1 / ((k : ℝ) + 1) < s by linarith)
    exact ⟨h, hh, hlt⟩
  choose x hxΛ hxs using hex
  -- Cauchy: `(c/8)‖x_j − x_k‖² ≤ s − (q(x_j) + q(x_k))/2`
  have hpair : ∀ j k, c / 8 * ‖x j - x k‖ ^ 2 ≤
      1 / 2 * (1 / ((j : ℝ) + 1)) + 1 / 2 * (1 / ((k : ℝ) + 1)) := by
    intro j k
    have hm : (1 / 2 : ℝ) • (x j + x k) ∈ Λ := by
      have := hΛ (hxΛ j) (hxΛ k) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      simpa [smul_add] using this
    have h1 := hle _ hm
    rw [quadCrit_midpoint] at h1
    have h2 := hVneg (x j - x k)
    have h3 := hxs j
    have h4 := hxs k
    nlinarith
  have hcauchy : CauchySeq x := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (c * ε ^ 2))
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have h1 := hpair k N
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hN1 : 1 / ((N : ℝ) + 1) < c * ε ^ 2 / 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      rw [div_lt_iff₀ (by positivity)] at hN
      nlinarith
    by_contra hge
    push Not at hge
    have : ε ^ 2 ≤ ‖x k - x N‖ ^ 2 := pow_le_pow_left₀ hε.le hge 2
    nlinarith
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  have huΛ : u ∈ Λ := hΛc.mem_of_tendsto hu (Eventually.of_forall hxΛ)
  refine ⟨u, huΛ, fun h hh => (hle h hh).trans ?_⟩
  -- `q(u) = s` by continuity
  have hqc : Continuous (quadCrit V z) := by
    have e : quadCrit V z = fun u => ⟪u, z⟫ + 1 / 2 * ⟪V u, u⟫ := rfl
    have h1 : Continuous fun u : E => ⟪u, z⟫ := by fun_prop
    have h2 : Continuous fun u : E => ⟪V u, u⟫ := by fun_prop
    rw [e]
    exact h1.add (continuous_const.mul h2)
  have hq : Tendsto (fun k => quadCrit V z (x k)) atTop (𝓝 (quadCrit V z u)) :=
    (hqc.tendsto u).comp hu
  have hlow : Tendsto (fun k : ℕ => s - 1 / ((k : ℝ) + 1)) atTop (𝓝 s) := by
    have := (tendsto_const_nhds (x := s)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [sub_zero] at this
  exact le_of_tendsto_of_tendsto hlow hq (Eventually.of_forall fun k => (hxs k).le)

end Existence

/-! ### Theorem 3.2.16 at a boundary point -/

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- **Second half of the proof of Theorem 3.2.16 at a boundary point** (cf. p. 408), given the
rate: if `rₙ ‖θ̂ₙ − θ₀‖ = O*_P(1)`, `‖Zₙ‖ = O*_P(1)`, the remainders at `θ̂ₙ` and at a comparison
sequence `θ̄ₙ` are `o*_P(linRate)`, `rₙ(θ̄ₙ − θ₀) − Ĥ(Zₙ) → 0` in outer probability,
`Mₙ(θ̂ₙ) ≥ Mₙ(θ̄ₙ) − o_P(rₙ⁻²)`, and `Θ` is approximated by the cone `Λ` (`happrox`), then
`rₙ(θ̂ₙ − θ₀) − Ĥ(Zₙ) → 0` in outer probability. Here `Ĥ : E → E` is any map with
`c‖Ĥ(z)‖ ≤ ‖z‖` and the separation property on `Λ` (it need not map into `Λ`); a maximizer
over a convex `Λ` has both (`quadCrit_add_sq_le_of_isMax`, `mul_norm_le_of_isMax_quadCrit`). -/
theorem tendstoZero_linearization_cone_core {Θ Λ : Set E} {θ0 : E}
    (hΛsmul : ∀ t : ℝ, 0 < t → ∀ l ∈ Λ, t • l ∈ Λ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ ∈ Θ, ‖θ - θ0‖ < δ →
      ∃ l ∈ Λ, ‖θ - θ0 - l‖ ≤ ε * ‖θ - θ0‖)
    (Mn : ∀ n, Ω n → E → ℝ) (M : E → ℝ) (V : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (H : E → E) (hHnorm : ∀ z, c * ‖H z‖ ≤ ‖z‖)
    (hsep : ∀ z, ∀ h ∈ Λ, quadCrit V z h + c / 2 * ‖h - H z‖ ^ 2 ≤ quadCrit V z (H z))
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |M (θ0 + h) - M θ0 - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrtop : Tendsto r atTop atTop) (Z : ∀ n, Ω n → E)
    (hZ : BoundedOuterProb μ fun n ω => ‖Z n ω‖) (θh θb : ∀ n, Ω n → E)
    (hθhΘ : ∀ n ω, θh n ω ∈ Θ)
    (hrate : BoundedOuterProb μ fun n ω => r n * ‖θh n ω - θ0‖)
    (hRh : LittleOOuterProb μ (fun n ω => linRem (Mn n ω) M θ0 (Z n ω) (r n) (θh n ω))
      (fun n ω => linRate θ0 (r n) (θh n ω)))
    (hRb : LittleOOuterProb μ (fun n ω => linRem (Mn n ω) M θ0 (Z n ω) (r n) (θb n ω))
      (fun n ω => linRate θ0 (r n) (θb n ω)))
    (hcmp : TendstoZeroOuterProb μ fun n ω => ‖r n • (θb n ω - θ0) - H (Z n ω)‖)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n
      {ω | Mn n ω (θh n ω) + η / r n ^ 2 < Mn n ω (θb n ω)}) atTop (𝓝 0)) :
    TendstoZeroOuterProb μ fun n ω => ‖r n • (θh n ω - θ0) - H (Z n ω)‖ := by
  intro ε hε
  refine tendsto_of_forall_eventually_le fun e he => ?_
  set e' := e / 6 with he'_def
  have he' : 0 < e' := by positivity
  obtain ⟨K, hK⟩ := hZ e' he'
  obtain ⟨B, hB⟩ := hrate e' he'
  set K' := max K 0
  set B' := max B 0
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hB'0 : 0 ≤ B' := le_max_right _ _
  set Bb := K' / c + 1 with hBb_def
  have hBb0 : 0 ≤ Bb := by positivity
  set R := 2 * B' + Bb with hR_def
  set Lc := K' + ‖V‖ * R with hLc_def
  have hLc0 : 0 ≤ Lc := by positivity
  set T := c * ε ^ 2 / 8 with hT_def
  have hT : 0 < T := by positivity
  set η := T / (3 * (1 + (2 * B' ^ 2 + B' + 1) + (2 * Bb ^ 2 + Bb + 1))) with hη_def
  have hη : 0 < η := by positivity
  have hηA : η * (1 + (2 * B' ^ 2 + B' + 1) + (2 * Bb ^ 2 + Bb + 1)) = T / 3 := by
    rw [hη_def]; field_simp
  set η' := min 1 (T / (3 * (Lc + 1))) with hη'_def
  have hη' : 0 < η' := lt_min one_pos (by positivity)
  have hη'1 : η' ≤ 1 := min_le_left _ _
  have hη'L : η' * Lc ≤ T / 3 := by
    calc η' * Lc ≤ T / (3 * (Lc + 1)) * Lc :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hLc0
      _ ≤ T / 3 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  set εa := min 1 (min (ε / (2 * (B' + 1))) (T / (3 * (B' * Lc + 1)))) with hεa_def
  have hεa : 0 < εa := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hεa1 : εa ≤ 1 := min_le_left _ _
  have hεaB : εa * B' ≤ ε / 2 := by
    calc εa * B' ≤ ε / (2 * (B' + 1)) * B' :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hB'0
      _ ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hεaL : εa * B' * Lc ≤ T / 3 := by
    calc εa * B' * Lc = εa * (B' * Lc) := by ring
      _ ≤ T / (3 * (B' * Lc + 1)) * (B' * Lc) :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
            (by positivity)
      _ ≤ T / 3 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg hB'0 hLc0]
  obtain ⟨δT, hδT, hTy⟩ := hTaylor η hη
  obtain ⟨δa, hδa, hap⟩ := happrox εa hεa
  filter_upwards [hK, hB, eventually_le_ofReal_of_tendsto (hnear η hη) he',
    eventually_le_ofReal_of_tendsto (hRh η hη) he', eventually_le_ofReal_of_tendsto (hRb η hη) he',
    eventually_le_ofReal_of_tendsto (hcmp η' hη') he',
    hrtop.eventually_gt_atTop ((B' + Bb + 1) / δT), hrtop.eventually_gt_atTop ((B' + 1) / δa)]
    with n h1 h2 h3 h4 h5 h6 h7 h8
  have hrr := hr n
  have hδr : B' + Bb + 1 < r n * δT := by rwa [div_lt_iff₀ hδT] at h7
  have hδa' : B' + 1 < r n * δa := by rwa [div_lt_iff₀ hδa] at h8
  have hcover : {ω | ε < |‖r n • (θh n ω - θ0) - H (Z n ω)‖|} ⊆
      {ω | K < |‖Z n ω‖|} ∪ {ω | B < |r n * ‖θh n ω - θ0‖|} ∪
        {ω | Mn n ω (θh n ω) + η / r n ^ 2 < Mn n ω (θb n ω)} ∪
        {ω | η * linRate θ0 (r n) (θh n ω) < |linRem (Mn n ω) M θ0 (Z n ω) (r n) (θh n ω)|} ∪
        {ω | η * linRate θ0 (r n) (θb n ω) < |linRem (Mn n ω) M θ0 (Z n ω) (r n) (θb n ω)|} ∪
        {ω | η' < |‖r n • (θb n ω - θ0) - H (Z n ω)‖|} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, abs_norm] at hnot hω
    obtain ⟨⟨⟨⟨⟨hZ1, hB1⟩, hn1⟩, hR1⟩, hR2⟩, hb⟩ := hnot
    set z := Z n ω
    set th := θh n ω
    set tb := θb n ω
    set rr := r n
    have hx0 : 0 ≤ rr * ‖th - θ0‖ := by positivity
    rw [abs_of_nonneg hx0] at hB1
    have hxB : rr * ‖th - θ0‖ ≤ B' := hB1.trans (le_max_left _ _)
    have hzK : ‖z‖ ≤ K' := hZ1.trans (le_max_left _ _)
    have hsB : ‖H z‖ ≤ K' / c := by
      rw [le_div_iff₀ hc, mul_comm]; exact (hHnorm z).trans hzK
    have hnu : ‖rr • (th - θ0)‖ = rr * ‖th - θ0‖ := by
      rw [norm_smul, Real.norm_of_nonneg hrr.le]
    have hnb : ‖rr • (tb - θ0)‖ = rr * ‖tb - θ0‖ := by
      rw [norm_smul, Real.norm_of_nonneg hrr.le]
    have hubB : ‖rr • (tb - θ0)‖ ≤ Bb := by
      have := norm_le_insert' (rr • (tb - θ0)) (H z)
      linarith
    have hubB' : rr * ‖tb - θ0‖ ≤ Bb := hnb ▸ hubB
    have hdh : ‖th - θ0‖ < δT := by
      by_contra hge
      push Not at hge
      have := mul_le_mul_of_nonneg_left hge hrr.le
      linarith
    have hdb : ‖tb - θ0‖ < δT := by
      by_contra hge
      push Not at hge
      have := mul_le_mul_of_nonneg_left hge hrr.le
      linarith
    have hda : ‖th - θ0‖ < δa := by
      by_contra hge
      push Not at hge
      have := mul_le_mul_of_nonneg_left hge hrr.le
      linarith
    have hT1 := hTy (th - θ0) hdh
    have hT2 := hTy (tb - θ0) hdb
    rw [add_sub_cancel] at hT1 hT2
    have e1 := abs_expansion_le V (Mn n ω) M θ0 th z hrr hT1 hR1
    have e2 := abs_expansion_le V (Mn n ω) M θ0 tb z hrr hT2 hR2
    have b1 : η * (2 * (rr * ‖th - θ0‖) ^ 2 + rr * ‖th - θ0‖ + 1) ≤
        η * (2 * B' ^ 2 + B' + 1) := by gcongr
    have b2 : η * (2 * (rr * ‖tb - θ0‖) ^ 2 + rr * ‖tb - θ0‖ + 1) ≤
        η * (2 * Bb ^ 2 + Bb + 1) := by gcongr
    have hnear' : rr ^ 2 * (Mn n ω tb - Mn n ω θ0) ≤
        rr ^ 2 * (Mn n ω th - Mn n ω θ0) + η := by
      calc rr ^ 2 * (Mn n ω tb - Mn n ω θ0) ≤ rr ^ 2 * (Mn n ω th + η / rr ^ 2 - Mn n ω θ0) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg rr)
        _ = rr ^ 2 * (Mn n ω th - Mn n ω θ0) + η := by field_simp; ring
    have hq1 : quadCrit V z (rr • (tb - θ0)) ≤ quadCrit V z (rr • (th - θ0)) +
        (η + η * (2 * B' ^ 2 + B' + 1) + η * (2 * Bb ^ 2 + Bb + 1)) := by
      have a1 := (abs_le.1 e1)
      have a2 := (abs_le.1 e2)
      unfold quadCrit
      linarith
    -- the cone approximation of `θ̂ₙ − θ₀`
    obtain ⟨l, hl, hlb⟩ := hap th (hθhΘ n ω) hda
    have hul : rr • l ∈ Λ := hΛsmul rr hrr l hl
    have hdu : ‖rr • (th - θ0) - rr • l‖ ≤ εa * B' := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hrr.le]
      calc rr * ‖th - θ0 - l‖ ≤ rr * (εa * ‖th - θ0‖) := by gcongr
        _ = εa * (rr * ‖th - θ0‖) := by ring
        _ ≤ εa * B' := by gcongr
    have hεaB' : εa * B' ≤ B' := mul_le_of_le_one_left hB'0 hεa1
    have hnl : ‖rr • l‖ ≤ R := by
      have := norm_le_insert' (rr • l) (rr • (th - θ0))
      rw [norm_sub_rev] at this
      linarith
    have hKc : K' / c ≤ Bb := by linarith
    have L1 : |quadCrit V z (rr • (th - θ0)) - quadCrit V z (rr • l)| ≤
        ‖rr • (th - θ0) - rr • l‖ * Lc :=
      abs_quadCrit_sub_le_of_le V hzK (show ‖rr • (th - θ0)‖ ≤ R by linarith) hnl
    have L2 : |quadCrit V z (H z) - quadCrit V z (rr • (tb - θ0))| ≤
        ‖H z - rr • (tb - θ0)‖ * Lc :=
      abs_quadCrit_sub_le_of_le V hzK (show ‖H z‖ ≤ R by linarith)
        (show ‖rr • (tb - θ0)‖ ≤ R by linarith)
    have hηsum : η + η * (2 * B' ^ 2 + B' + 1) + η * (2 * Bb ^ 2 + Bb + 1) = T / 3 := by
      rw [← hηA]; ring
    have hL1 : ‖rr • (th - θ0) - rr • l‖ * Lc ≤ εa * B' * Lc :=
      mul_le_mul_of_nonneg_right hdu hLc0
    have hL2 : ‖H z - rr • (tb - θ0)‖ * Lc ≤ η' * Lc := by
      rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hb hLc0
    have hs : quadCrit V z (rr • l) + c / 2 * ‖rr • l - H z‖ ^ 2 ≤ quadCrit V z (H z) :=
      hsep z _ hul
    have a3 := (abs_le.1 L1).2
    have a4 := (abs_le.1 L2).2
    have hsum : c / 2 * ‖rr • l - H z‖ ^ 2 ≤ c / 2 * (ε / 2) ^ 2 := by
      have : c / 2 * (ε / 2) ^ 2 = T := by rw [hT_def]; ring
      rw [this]
      have s1 : quadCrit V z (rr • (th - θ0)) ≤ quadCrit V z (rr • l) + εa * B' * Lc := by
        linarith
      have s2 : quadCrit V z (H z) ≤ quadCrit V z (rr • (tb - θ0)) + η' * Lc := by
        linarith
      have s3 := hq1
      rw [hηsum] at s3
      linarith
    have hsq : ‖rr • l - H z‖ ^ 2 ≤ (ε / 2) ^ 2 := le_of_mul_le_mul_left hsum (by positivity)
    have hlz : ‖rr • l - H z‖ ≤ ε / 2 := by
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
      linarith
    have htri := norm_sub_le_norm_sub_add_norm_sub (rr • (th - θ0)) (rr • l) (H z)
    linarith
  calc μ n {ω | ε < |‖r n • (θh n ω - θ0) - H (Z n ω)‖|}
      ≤ _ := measure_mono hcover
    _ ≤ _ := measure_union6_le _ _ _ _ _ _ _
    _ ≤ ENNReal.ofReal e' + ENNReal.ofReal e' + ENNReal.ofReal e' + ENNReal.ofReal e' +
          ENNReal.ofReal e' + ENNReal.ofReal e' := by gcongr
    _ = ENNReal.ofReal e := by rw [ofReal_add6 he'.le, he'_def]; congr 1; ring

omit [InnerProductSpace ℝ E] in
/-- From Chernoff's second condition (`θ₀ + λ` is within `o(‖λ‖)` of `Θ` for `λ ∈ Λ`), a single
map `T : E → Θ` with `‖T(λ) − θ₀ − λ‖ = o(‖λ‖)` uniformly on `Λ`. -/
theorem exists_reach_map {Θ Λ : Set E} {θ0 : E} (h0 : θ0 ∈ Θ)
    (hreach : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Λ, ‖l‖ < δ →
      ∃ θ ∈ Θ, ‖θ - θ0 - l‖ ≤ ε * ‖l‖) :
    ∃ T : E → E, (∀ l, T l ∈ Θ) ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Λ, ‖l‖ < δ →
      ‖T l - θ0 - l‖ ≤ ε * ‖l‖ := by
  have hex : ∀ l : E, ∃ θ ∈ Θ, ‖θ - θ0 - l‖ ≤ 2 * Metric.infDist (θ0 + l) Θ + ‖l‖ ^ 2 := by
    intro l
    rcases eq_or_ne l 0 with rfl | hl
    · refine ⟨θ0, h0, ?_⟩
      rw [show θ0 - θ0 - 0 = (0 : E) by simp, norm_zero]
      exact add_nonneg (mul_nonneg zero_le_two Metric.infDist_nonneg) (sq_nonneg _)
    · have hlt : Metric.infDist (θ0 + l) Θ < 2 * Metric.infDist (θ0 + l) Θ + ‖l‖ ^ 2 := by
        have := Metric.infDist_nonneg (x := θ0 + l) (s := Θ)
        have : 0 < ‖l‖ := norm_pos_iff.2 hl
        nlinarith
      obtain ⟨θ, hθ, hd⟩ := (Metric.infDist_lt_iff ⟨θ0, h0⟩).1 hlt
      refine ⟨θ, hθ, ?_⟩
      rw [dist_eq_norm] at hd
      rw [show θ - θ0 - l = -(θ0 + l - θ) by abel, norm_neg]
      exact hd.le
  choose T hTΘ hTle using hex
  refine ⟨T, hTΘ, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hr⟩ := hreach (ε / 3) (by positivity)
  refine ⟨min δ (ε / 3), lt_min hδ (by positivity), fun l hl hlδ => ?_⟩
  obtain ⟨θ, hθ, hθl⟩ := hr l hl (hlδ.trans_le (min_le_left _ _))
  have hinf : Metric.infDist (θ0 + l) Θ ≤ ε / 3 * ‖l‖ := by
    refine (Metric.infDist_le_dist_of_mem hθ).trans ?_
    rw [dist_eq_norm, show θ0 + l - θ = -(θ - θ0 - l) by abel, norm_neg]
    exact hθl
  have hl3 : ‖l‖ < ε / 3 := hlδ.trans_le (min_le_right _ _)
  have := hTle l
  nlinarith [norm_nonneg l]

/-- **The comparison sequence** for Theorem 3.2.16 at a boundary point: a `Θ`-valued `θ̄ₙ` with
`rₙ‖θ̄ₙ − θ₀‖ = O*_P(1)` and `rₙ(θ̄ₙ − θ₀) − Ĥ(Zₙ) → 0` in outer probability (it replaces the
book's `θ₀ − rₙ⁻¹V⁻¹Zₙ`, p. 408). -/
theorem exists_cone_comparison {Θ Λ : Set E} {θ0 : E} (h0 : θ0 ∈ Θ)
    (hΛsmul : ∀ t : ℝ, 0 < t → ∀ l ∈ Λ, t • l ∈ Λ)
    (hreach : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Λ, ‖l‖ < δ →
      ∃ θ ∈ Θ, ‖θ - θ0 - l‖ ≤ ε * ‖l‖)
    {c : ℝ} (hc : 0 < c) (H : E → E) (hHmem : ∀ z, H z ∈ Λ) (hHnorm : ∀ z, c * ‖H z‖ ≤ ‖z‖)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrtop : Tendsto r atTop atTop) (Z : ∀ n, Ω n → E)
    (hZ : BoundedOuterProb μ fun n ω => ‖Z n ω‖) :
    ∃ θb : ∀ n, Ω n → E, (∀ n ω, θb n ω ∈ Θ) ∧
      BoundedOuterProb μ (fun n ω => r n * ‖θb n ω - θ0‖) ∧
      TendstoZeroOuterProb μ (fun n ω => ‖r n • (θb n ω - θ0) - H (Z n ω)‖) := by
  obtain ⟨T, hTΘ, hT⟩ := exists_reach_map h0 hreach
  have key : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (ρ : ℝ) (z : E), 0 < ρ → ‖z‖ < c * δ * ρ →
      ‖ρ • (T (ρ⁻¹ • H z) - θ0) - H z‖ ≤ ε * ‖H z‖ := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hT ε hε
    refine ⟨δ, hδ, fun ρ z hρ hz => ?_⟩
    have hl : ρ⁻¹ • H z ∈ Λ := hΛsmul _ (inv_pos.2 hρ) _ (hHmem z)
    have hnl : ‖ρ⁻¹ • H z‖ = ρ⁻¹ * ‖H z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
    have hlδ : ‖ρ⁻¹ • H z‖ < δ := by
      rw [hnl, inv_mul_lt_iff₀ hρ]
      have := hHnorm z
      have h2 : c * ‖H z‖ < c * (ρ * δ) := by nlinarith
      exact lt_of_mul_lt_mul_left h2 hc.le
    have h1 := h _ hl hlδ
    have heq : ρ • (T (ρ⁻¹ • H z) - θ0) - H z = ρ • (T (ρ⁻¹ • H z) - θ0 - ρ⁻¹ • H z) := by
      rw [smul_sub ρ (T _ - θ0), smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg hρ.le]
    calc ρ * ‖T (ρ⁻¹ • H z) - θ0 - ρ⁻¹ • H z‖ ≤ ρ * (ε * ‖ρ⁻¹ • H z‖) := by gcongr
      _ = ε * ‖H z‖ := by rw [hnl]; field_simp
  refine ⟨fun n ω => T ((r n)⁻¹ • H (Z n ω)), fun n ω => hTΘ _, ?_, ?_⟩
  · obtain ⟨δ, hδ, hk⟩ := key 1 one_pos
    intro e he
    obtain ⟨K, hK⟩ := hZ e he
    set K' := max K 0
    refine ⟨2 * (K' / c), ?_⟩
    filter_upwards [hK, hrtop.eventually_gt_atTop (K' / (c * δ))] with n h1 h2
    refine le_trans (measure_mono fun ω hω => ?_) h1
    simp only [mem_ofPred_eq, abs_norm] at hω ⊢
    by_contra hle
    push Not at hle
    have hzK : ‖Z n ω‖ ≤ K' := hle.trans (le_max_left _ _)
    have hrn := hr n
    have hz : ‖Z n ω‖ < c * δ * r n := by
      rw [div_lt_iff₀ (by positivity)] at h2
      nlinarith
    have hk' := hk (r n) (Z n ω) hrn hz
    rw [one_mul] at hk'
    have h3 := norm_le_insert' (r n • (T ((r n)⁻¹ • H (Z n ω)) - θ0)) (H (Z n ω))
    rw [norm_smul, Real.norm_of_nonneg hrn.le] at h3
    have h4 : ‖H (Z n ω)‖ ≤ K' / c := by
      rw [le_div_iff₀ hc, mul_comm]; linarith [hHnorm (Z n ω)]
    rw [abs_of_nonneg (by positivity)] at hω
    linarith
  · intro ε hε
    refine tendsto_of_forall_eventually_le fun e he => ?_
    obtain ⟨K, hK⟩ := hZ e he
    set K' := max K 0
    have hK'0 : 0 ≤ K' := le_max_right _ _
    obtain ⟨δ, hδ, hk⟩ := key (ε * c / (2 * (K' + 1))) (by positivity)
    filter_upwards [hK, hrtop.eventually_gt_atTop (K' / (c * δ))] with n h1 h2
    refine le_trans (measure_mono fun ω hω => ?_) h1
    simp only [mem_ofPred_eq, abs_norm] at hω ⊢
    by_contra hle
    push Not at hle
    have hzK : ‖Z n ω‖ ≤ K' := hle.trans (le_max_left _ _)
    have hrn := hr n
    have hz : ‖Z n ω‖ < c * δ * r n := by
      rw [div_lt_iff₀ (by positivity)] at h2
      nlinarith
    have hk' := hk (r n) (Z n ω) hrn hz
    have h4 : ‖H (Z n ω)‖ ≤ K' / c := by
      rw [le_div_iff₀ hc, mul_comm]; linarith [hHnorm (Z n ω)]
    have h5 : ε * c / (2 * (K' + 1)) * ‖H (Z n ω)‖ ≤ ε * c / (2 * (K' + 1)) * (K' / c) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : ε * c / (2 * (K' + 1)) * (K' / c) = ε / 2 * (K' / (K' + 1)) := by
      field_simp
    have h7 : K' / (K' + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h8 : ε / 2 * (K' / (K' + 1)) ≤ ε / 2 := mul_le_of_le_one_right (by positivity) h7
    linarith

/-- **Theorem 3.2.16 at a boundary point** (the library's generalization of van der Vaart and
Wellner (2023), Theorem 3.2.16, p. 407, proof p. 408, from an open `Θ` to a set `Θ ∋ θ₀`
approximated by a convex cone `Λ` in the sense of Chernoff (1954)).

Let `Λ ⊆ E` be a convex cone (convex, closed under positive scaling; `0 ∈ Λ` then follows from
the existence of `Ĥ`) with
* `happrox`: for every `ε > 0` and `θ ∈ Θ` near `θ₀` there is `λ ∈ Λ` with
  `‖θ − θ₀ − λ‖ ≤ ε‖θ − θ₀‖`;
* `hreach`: for every `ε > 0` and `λ ∈ Λ` near `0` there is `θ ∈ Θ` with `‖θ − θ₀ − λ‖ ≤ ε‖λ‖`.

Let `V` be continuous linear with `h'Vh ≤ −c‖h‖²`, `c > 0` (no symmetry needed), and let
`Ĥ(z) ∈ Λ` maximize `h ↦ h'z + ½h'Vh` over `Λ` (`H`, `hHmem`, `hHmax`; see
`exists_isMaxOn_quadCrit`). Assume the two-term expansion
`M(θ₀ + h) = M(θ₀) + ½h'Vh + o(‖h‖²)` for `θ₀ + h ∈ Θ`, `rₙ → ∞`, `‖Zₙ‖ = O*_P(1)`, the book's
stochastic differentiability condition for every `Θ`-valued `θ̃ₙ = θ₀ + o*_P(1)`, `θ̂ₙ ∈ Θ`,
`θ̂ₙ → θ₀` in outer probability, and `Mₙ(θ̂ₙ) ≥ sup_Θ Mₙ − o_P(rₙ⁻²)`. Then
`rₙ(θ̂ₙ − θ₀) = Ĥ(Zₙ) + o*_P(1)`.

The book's Theorem 3.2.16 is the case `Λ = E` (`θ₀` interior), where `Ĥ(z) = −V⁻¹z` for
symmetric `V` (by `quad_add_le_quad_max`); cf. `tendstoZero_linearization`. Dropped book
hypotheses: openness of `Θ`, symmetry and invertibility of `V`, and the expansion of `M` off
`Θ`. -/
theorem tendstoZero_linearization_cone (Θ : Set E) (θ0 : E) (h0 : θ0 ∈ Θ) (Λ : Set E)
    (hΛconv : Convex ℝ Λ) (hΛsmul : ∀ t : ℝ, 0 < t → ∀ l ∈ Λ, t • l ∈ Λ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ ∈ Θ, ‖θ - θ0‖ < δ →
      ∃ l ∈ Λ, ‖θ - θ0 - l‖ ≤ ε * ‖θ - θ0‖)
    (hreach : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Λ, ‖l‖ < δ →
      ∃ θ ∈ Θ, ‖θ - θ0 - l‖ ≤ ε * ‖l‖)
    (Mn : ∀ n, Ω n → E → ℝ) (M : E → ℝ) (V : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (H : E → E) (hHmem : ∀ z, H z ∈ Λ)
    (hHmax : ∀ z, ∀ h ∈ Λ, quadCrit V z h ≤ quadCrit V z (H z))
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, θ0 + h ∈ Θ → ‖h‖ < δ →
      |M (θ0 + h) - M θ0 - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrtop : Tendsto r atTop atTop) (Z : ∀ n, Ω n → E)
    (hZ : BoundedOuterProb μ fun n ω => ‖Z n ω‖)
    (hdiff : ∀ θt : ∀ n, Ω n → E, (∀ n ω, θt n ω ∈ Θ) →
      TendstoZeroOuterProb μ (fun n ω => ‖θt n ω - θ0‖) →
      LittleOOuterProb μ (fun n ω => linRem (Mn n ω) M θ0 (Z n ω) (r n) (θt n ω))
        (fun n ω => linRate θ0 (r n) (θt n ω)))
    (θh : ∀ n, Ω n → E) (hθhΘ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : TendstoZeroOuterProb μ fun n ω => ‖θh n ω - θ0‖)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n
      {ω | ∃ θ ∈ Θ, Mn n ω (θh n ω) + η / r n ^ 2 < Mn n ω θ}) atTop (𝓝 0)) :
    TendstoZeroOuterProb μ fun n ω => ‖r n • (θh n ω - θ0) - H (Z n ω)‖ := by
  classical
  -- extend `M` off `Θ` by the quadratic, so that the interior-case lemmas apply
  set M' : E → ℝ := fun θ => if θ ∈ Θ then M θ else M θ0 + 1 / 2 * ⟪V (θ - θ0), θ - θ0⟫
    with hM'
  have hT' : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |M' (θ0 + h) - M' θ0 - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2 := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hTaylor ε hε
    refine ⟨δ, hδ, fun h' hh' => ?_⟩
    by_cases hm : θ0 + h' ∈ Θ
    · simp only [M', hm, h0, ↓reduceIte]
      exact h h' hm hh'
    · simp only [M', hm, h0, ↓reduceIte, add_sub_cancel_left, sub_self, abs_zero]
      positivity
  have hrem : ∀ (f : E → ℝ) (z : E) (rr : ℝ) (θ : E), θ ∈ Θ →
      linRem f M' θ0 z rr θ = linRem f M θ0 z rr θ := by
    intro f z rr θ hθ
    simp only [linRem, M', hθ, h0, ↓reduceIte]
  have hdiff' : ∀ θt : ∀ n, Ω n → E, (∀ n ω, θt n ω ∈ Θ) →
      TendstoZeroOuterProb μ (fun n ω => ‖θt n ω - θ0‖) →
      LittleOOuterProb μ (fun n ω => linRem (Mn n ω) M' θ0 (Z n ω) (r n) (θt n ω))
        (fun n ω => linRate θ0 (r n) (θt n ω)) := by
    intro θt hθt hct
    have e : (fun n ω => linRem (Mn n ω) M' θ0 (Z n ω) (r n) (θt n ω)) =
        fun n ω => linRem (Mn n ω) M θ0 (Z n ω) (r n) (θt n ω) := by
      funext n ω
      exact hrem _ _ _ _ (hθt n ω)
    rw [e]
    exact hdiff θt hθt hct
  have hsep : ∀ z, ∀ h ∈ Λ, quadCrit V z h + c / 2 * ‖h - H z‖ ^ 2 ≤ quadCrit V z (H z) :=
    fun z h hh => quadCrit_add_sq_le_of_isMax V hVneg hΛconv (hHmem z) (hHmax z) hh
  have hΛ0 : (0 : E) ∈ Λ := zero_mem_of_isMax_quadCrit hVneg hc hHmem hHmax hΛsmul
  have hHnorm : ∀ z, c * ‖H z‖ ≤ ‖z‖ :=
    fun z => mul_norm_le_of_isMax_quadCrit hVneg hΛconv hΛ0 (hHmem z) (hHmax z)
  have hRh := hdiff' θh hθhΘ hcons
  have hrate := boundedOuterProb_rate_of_linearization Mn M' θ0 V hc hVneg hT' r hr Z hZ θh
    hcons hRh fun η hη => tendsto_of_forall_eventually_le fun e he =>
      (eventually_le_ofReal_of_tendsto (hnear η hη) he).mono fun n hn =>
        le_trans (measure_mono fun ω hω => by exact ⟨θ0, h0, hω⟩) hn
  obtain ⟨θb, hθbΘ, hbd, hcmp⟩ :=
    exists_cone_comparison h0 hΛsmul hreach hc H hHmem hHnorm r hr hrtop Z hZ (μ := μ)
  exact tendstoZero_linearization_cone_core hΛsmul happrox Mn M' V hc H hHnorm hsep hT' r hr
    hrtop Z hZ θh θb hθhΘ hrate hRh
    (hdiff' θb hθbΘ (tendstoZero_of_boundedOuterProb_mul hrtop (fun _ _ => norm_nonneg _) hbd))
    hcmp fun η hη => tendsto_of_forall_eventually_le fun e he =>
      (eventually_le_ofReal_of_tendsto (hnear η hη) he).mono fun n hn =>
        le_trans (measure_mono fun ω hω => by exact ⟨θb n ω, hθbΘ n ω, hω⟩) hn

/-- **Theorem 3.2.16 at a boundary point, given the rate** (the boundary form of the book's last
assertion of Theorem 3.2.16, p. 408): if `rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)`, the stochastic
differentiability condition is needed only for `Θ`-valued `θ̃ₙ = θ₀ + O*_P(rₙ⁻¹)`, and
consistency is not needed separately. Hypotheses otherwise as in
`tendstoZero_linearization_cone`. -/
theorem tendstoZero_linearization_cone_of_rate (Θ : Set E) (θ0 : E) (h0 : θ0 ∈ Θ) (Λ : Set E)
    (hΛconv : Convex ℝ Λ) (hΛsmul : ∀ t : ℝ, 0 < t → ∀ l ∈ Λ, t • l ∈ Λ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ ∈ Θ, ‖θ - θ0‖ < δ →
      ∃ l ∈ Λ, ‖θ - θ0 - l‖ ≤ ε * ‖θ - θ0‖)
    (hreach : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Λ, ‖l‖ < δ →
      ∃ θ ∈ Θ, ‖θ - θ0 - l‖ ≤ ε * ‖l‖)
    (Mn : ∀ n, Ω n → E → ℝ) (M : E → ℝ) (V : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (H : E → E) (hHmem : ∀ z, H z ∈ Λ)
    (hHmax : ∀ z, ∀ h ∈ Λ, quadCrit V z h ≤ quadCrit V z (H z))
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, θ0 + h ∈ Θ → ‖h‖ < δ →
      |M (θ0 + h) - M θ0 - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrtop : Tendsto r atTop atTop) (Z : ∀ n, Ω n → E)
    (hZ : BoundedOuterProb μ fun n ω => ‖Z n ω‖)
    (hdiff : ∀ θt : ∀ n, Ω n → E, (∀ n ω, θt n ω ∈ Θ) →
      BoundedOuterProb μ (fun n ω => r n * ‖θt n ω - θ0‖) →
      LittleOOuterProb μ (fun n ω => linRem (Mn n ω) M θ0 (Z n ω) (r n) (θt n ω))
        (fun n ω => linRate θ0 (r n) (θt n ω)))
    (θh : ∀ n, Ω n → E) (hθhΘ : ∀ n ω, θh n ω ∈ Θ)
    (hrate : BoundedOuterProb μ fun n ω => r n * ‖θh n ω - θ0‖)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n
      {ω | ∃ θ ∈ Θ, Mn n ω (θh n ω) + η / r n ^ 2 < Mn n ω θ}) atTop (𝓝 0)) :
    TendstoZeroOuterProb μ fun n ω => ‖r n • (θh n ω - θ0) - H (Z n ω)‖ := by
  classical
  set M' : E → ℝ := fun θ => if θ ∈ Θ then M θ else M θ0 + 1 / 2 * ⟪V (θ - θ0), θ - θ0⟫
    with hM'
  have hT' : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |M' (θ0 + h) - M' θ0 - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2 := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hTaylor ε hε
    refine ⟨δ, hδ, fun h' hh' => ?_⟩
    by_cases hm : θ0 + h' ∈ Θ
    · simp only [M', hm, h0, ↓reduceIte]
      exact h h' hm hh'
    · simp only [M', hm, h0, ↓reduceIte, add_sub_cancel_left, sub_self, abs_zero]
      positivity
  have hdiff' : ∀ θt : ∀ n, Ω n → E, (∀ n ω, θt n ω ∈ Θ) →
      BoundedOuterProb μ (fun n ω => r n * ‖θt n ω - θ0‖) →
      LittleOOuterProb μ (fun n ω => linRem (Mn n ω) M' θ0 (Z n ω) (r n) (θt n ω))
        (fun n ω => linRate θ0 (r n) (θt n ω)) := by
    intro θt hθt hct
    have e : (fun n ω => linRem (Mn n ω) M' θ0 (Z n ω) (r n) (θt n ω)) =
        fun n ω => linRem (Mn n ω) M θ0 (Z n ω) (r n) (θt n ω) := by
      funext n ω
      simp only [linRem, M', hθt n ω, h0, ↓reduceIte]
    rw [e]
    exact hdiff θt hθt hct
  have hsep : ∀ z, ∀ h ∈ Λ, quadCrit V z h + c / 2 * ‖h - H z‖ ^ 2 ≤ quadCrit V z (H z) :=
    fun z h hh => quadCrit_add_sq_le_of_isMax V hVneg hΛconv (hHmem z) (hHmax z) hh
  have hΛ0 : (0 : E) ∈ Λ := zero_mem_of_isMax_quadCrit hVneg hc hHmem hHmax hΛsmul
  have hHnorm : ∀ z, c * ‖H z‖ ≤ ‖z‖ :=
    fun z => mul_norm_le_of_isMax_quadCrit hVneg hΛconv hΛ0 (hHmem z) (hHmax z)
  obtain ⟨θb, hθbΘ, hbd, hcmp⟩ :=
    exists_cone_comparison h0 hΛsmul hreach hc H hHmem hHnorm r hr hrtop Z hZ (μ := μ)
  exact tendstoZero_linearization_cone_core hΛsmul happrox Mn M' V hc H hHnorm hsep hT' r hr
    hrtop Z hZ θh θb hθhΘ hrate (hdiff' θh hθhΘ hrate) (hdiff' θb hθbΘ hbd)
    hcmp fun η hη => tendsto_of_forall_eventually_le fun e he =>
      (eventually_le_ofReal_of_tendsto (hnear η hη) he).mono fun n hn =>
        le_trans (measure_mono fun ω hω => by exact ⟨θb n ω, hθbΘ n ω, hω⟩) hn

/-- **The limit law at a boundary point**: if `rₙ(θ̂ₙ − θ₀) = Ĥ(Zₙ) + o*_P(1)` (the conclusion of
`tendstoZero_linearization_cone`; any continuous `Ĥ` will do), `Ĥ` is continuous (it is Lipschitz,
`lipschitzWith_of_isMax_quadCrit`) and `Zₙ ⇝ L`, then `rₙ(θ̂ₙ − θ₀) ⇝ L ∘ Ĥ⁻¹`, the law of
`argmax_{h ∈ Λ} (h'Z + ½h'Vh)` for `Z ~ L`. For Gaussian `L` this is the classical boundary
limit (Chernoff (1954), Self and Liang (1987), Andrews (1999)). The proof is the library's
perturbation form of Slutsky's lemma, `weakConv_of_dist_le`. -/
theorem weakConv_smul_sub_of_tendstoZero [MeasurableSpace E] [BorelSpace E]
    [∀ n, IsProbabilityMeasure (μ n)] {L : Measure E} [IsProbabilityMeasure L]
    {Z : ∀ n, Ω n → E} (hZL : WeakConv μ Z atTop L) {H : E → E} (hH : Continuous H)
    {θ0 : E} {r : ℕ → ℝ} {θh : ∀ n, Ω n → E}
    (hlin : TendstoZeroOuterProb μ fun n ω => ‖r n • (θh n ω - θ0) - H (Z n ω)‖) :
    WeakConv μ (fun n ω => r n • (θh n ω - θ0)) atTop (L.map H) := by
  refine weakConv_of_dist_le hZL hH hH.measurable (R := fun n ω =>
    ‖r n • (θh n ω - θ0) - H (Z n ω)‖) ?_ fun n ω => (dist_eq_norm _ _).le
  refine (weakConv_dirac_iff (0 : ℝ)).2 fun ε hε => ?_
  simpa only [Real.dist_eq, sub_zero] using hlin ε hε

/-- The name used for `weakConv_smul_sub_of_tendstoZero` in the boundary setting. -/
alias weakConv_of_tendstoZero_cone := weakConv_smul_sub_of_tendstoZero

end Boundary

/-! ### Non-vacuity: the half-line `Θ = [0, ∞)` at `θ₀ = 0` -/

section HalfLine

/-- The limit map for `Θ = Λ = [0, ∞)`, `V = −v`: `Ĥ(z) = max(z/v, 0)`. The library's own. -/
noncomputable def halfLineArgmax (v z : ℝ) : ℝ := max (z / v) 0

/-- For `V = −v` (`v > 0`) on `ℝ` and `Λ = [0, ∞)`, `max(z/v, 0)` maximizes `hz − ½vh²` over
`h ≥ 0`, and `h'Vh ≤ −v‖h‖²`. -/
theorem halfLine_isMax {v : ℝ} (hv : 0 < v) :
    (∀ h : ℝ, ⟪(-(v • ContinuousLinearMap.id ℝ ℝ)) h, h⟫ ≤ -v * ‖h‖ ^ 2) ∧
    (∀ z, halfLineArgmax v z ∈ Ici (0 : ℝ)) ∧
    ∀ z, ∀ h ∈ Ici (0 : ℝ), quadCrit (-(v • ContinuousLinearMap.id ℝ ℝ)) z h ≤
      quadCrit (-(v • ContinuousLinearMap.id ℝ ℝ)) z (halfLineArgmax v z) := by
  refine ⟨fun h => ?_, fun z => (le_max_right _ _ : (0 : ℝ) ≤ max (z / v) 0), fun z h hh => ?_⟩
  · simp only [neg_apply, smul_apply, ContinuousLinearMap.id_apply, inner_neg_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  · simp only [quadCrit, halfLineArgmax, neg_apply, smul_apply, ContinuousLinearMap.id_apply,
      RCLike.inner_apply, conj_trivial, smul_eq_mul]
    have hh' : (0 : ℝ) ≤ h := hh
    rcases le_total 0 z with hz | hz
    · rw [max_eq_left (div_nonneg hz hv.le)]
      have e1 : z * (z / v) = v * (z / v) ^ 2 := by field_simp
      have e2 : z * h = v * (z / v) * h := by field_simp
      nlinarith [mul_nonneg hv.le (sq_nonneg (z / v - h))]
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hz hv.le)]
      nlinarith [mul_nonneg hv.le (mul_nonneg hh' hh'), mul_nonneg (neg_nonneg.2 hz) hh']

/-- Chernoff regularity holds trivially for `Θ = Λ = [0, ∞)` at `θ₀ = 0`, and `Λ` is a convex
cone containing `0`. -/
theorem halfLine_chernoff :
    ((0 : ℝ) ∈ Ici (0 : ℝ)) ∧ Convex ℝ (Ici (0 : ℝ)) ∧
    (∀ t : ℝ, 0 < t → ∀ l ∈ Ici (0 : ℝ), t • l ∈ Ici (0 : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ ∈ Ici (0 : ℝ), ‖θ - 0‖ < δ →
      ∃ l ∈ Ici (0 : ℝ), ‖θ - 0 - l‖ ≤ ε * ‖θ - 0‖) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Ici (0 : ℝ), ‖l‖ < δ →
      ∃ θ ∈ Ici (0 : ℝ), ‖θ - 0 - l‖ ≤ ε * ‖l‖) := by
  refine ⟨mem_Ici.2 le_rfl, convex_Ici 0, fun t ht l hl => ?_,
    fun ε hε => ⟨1, one_pos, fun θ hθ _ => ⟨θ, hθ, by simp; positivity⟩⟩,
    fun ε hε => ⟨1, one_pos, fun l hl _ => ⟨l, hl, by simp; positivity⟩⟩⟩
  simp only [mem_Ici, smul_eq_mul] at hl ⊢
  positivity

/-- The half-line limit map is not additive: `Ĥ(1) + Ĥ(−1) ≠ Ĥ(0)` (in accord with
`neg_mem_of_odd_isMax_quadCrit`: `[0, ∞)` is not a subspace). -/
theorem halfLine_not_additive {v : ℝ} (hv : 0 < v) :
    halfLineArgmax v (1 + -1) ≠ halfLineArgmax v 1 + halfLineArgmax v (-1) := by
  have h1 : max (1 / v) 0 = 1 / v := max_eq_left (by positivity)
  have h2 : max (-1 / v) 0 = 0 := max_eq_right (div_nonpos_of_nonpos_of_nonneg (by norm_num) hv.le)
  simp only [halfLineArgmax, add_neg_cancel, zero_div, max_self, h1, h2, add_zero]
  intro h
  have := one_div_pos.2 hv
  linarith

/-- For `v = 1` the half-line limit map is Fang and Santos's derivative (12) of `θ ↦ max(θ, 0)`
at `θ₀ = 0` (`maxZeroDeriv 0`, Example 2.1, p. 384). -/
theorem halfLine_one_eq_maxZeroDeriv : halfLineArgmax 1 = maxZeroDeriv 0 := by
  funext z
  simp [halfLineArgmax, maxZeroDeriv]

end HalfLine

end EmpiricalProcess.MEstimators
