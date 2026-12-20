/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesRockafellar
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Maximal monotonicity of subdifferentials and of their graphical limits

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951, prove the second and third assertions of
Theorem 2.6 (p. 934) from two facts of convex analysis: the subdifferential of a proper lower
semicontinuous convex function is maximal monotone, and a graphical limit of maximal monotone
maps is maximal monotone. In `EmpiricalProcess.Literature.DelBarrioLoubesSubdifferential` these
are stated as the `Prop`s `SubdiffMaxMonotone` and `GraphLimitMaxMonotone`. This file proves
the first in every real Hilbert space and the instance of the second that Theorem 2.6 uses, and
states the second and third assertions of Theorem 2.6 with no hypothesis beyond finite
dimension. The second is proved in full in finite dimension as `graphLimitMaxMonotone` in
`EmpiricalProcess.Literature.DelBarrioLoubesMinty`.

## Main declarations

* `IsProperLSCConvex.exists_sub_mul_norm_le` — a proper lower semicontinuous convex function is
  bounded below by `a − b ‖x‖` (separation of a point from the closed convex epigraph).
* `IsProperLSCConvex.exists_sub_mem_subdiffOn` — **the range condition**: in a real Hilbert
  space, every `c` has some `x` with `c − x ∈ ∂ψ(x)`; `x` minimizes `ψ + ‖· − c‖²/2`.
* `IsMonotoneOperator.isMaxMonotoneOperator` — a monotone map with the range condition is
  maximal monotone.
* `subdiffMaxMonotone` — `SubdiffMaxMonotone E` holds for every complete `E`.
* `exists_not_subdiffMaxMonotone` — without completeness `SubdiffMaxMonotone` can fail.
* `GraphConverges.exists_sub_mem`, `GraphConverges.isMaxMonotoneOperator` — in finite
  dimension, a graphical limit with nonempty graph of monotone maps with the range condition
  has the range condition and is maximal monotone.
* `graphLimitMaxMonotone_of_range` — `GraphLimitMaxMonotone E` follows from the range condition
  for all maximal monotone maps (Minty's theorem: G. J. Minty (1962), *Monotone (nonlinear)
  operators in Hilbert space*, Duke Math. J. 29, 341–346; locator not checked against a local
  copy).
* `GraphConverges.isMaxCyclicallyMonotone_of_nonempty`,
  `exists_strictMono_graphConverges_subdiffOn_of_isBounded` — **Theorem 2.6, second assertion
  (corrected) and third assertion**, with no literature hypothesis.
* Non-vacuity: `isMaxCyclicallyMonotone_id_of_graphConverges_example` (the non-constant sequence
  `Tₙ(x) = {x + v/(n+1)}`), `frequently_subdiffOn_halfSqNorm_add_inner`.

## Method

For the range condition, let `g = ψ + ‖· − c‖²/2` on the domain `D` of `ψ`. The lower bound
`ψ ≥ a − b ‖·‖` makes `g` bounded below. By the parallelogram law
`g((x + y)/2) ≤ (g x + g y)/2 − ‖x − y‖²/8`, so every minimizing sequence is Cauchy; its limit
`x̄` lies in `D` and minimizes `g` because the epigraph of `ψ` is closed. Comparing `g(x̄)` with
`g((1 − t) x̄ + t z)` and letting `t ↓ 0` gives `c − x̄ ∈ ∂ψ(x̄)`. If `(x₀, y₀)` is monotonically
related to the graph of a monotone `T` with the range condition, take `x` with
`x₀ + y₀ − x ∈ T x`; monotonicity gives `−‖x₀ − x‖² ≥ 0`, so `x = x₀` and `y₀ ∈ T x₀`.

For graphical limits, fix `(a, b)` in the limit graph and `(aₙ, bₙ) ∈ gph Tₙ` converging to it.
The points `xₙ` with `c − xₙ ∈ Tₙ xₙ` satisfy `‖xₙ − aₙ‖ ≤ ‖c − aₙ − bₙ‖` by monotonicity, so they
are bounded and a subsequence converges to some `x̄`; then `(x̄, c − x̄)` lies in the outer limit,
which is the limit graph. Each maximal cyclically monotone map is a subdifferential
(`rockafellarMaxCyclic`), so it is monotone with the range condition.

## Scope

* `SubdiffMaxMonotone` is proved for complete spaces only; it is false in general
  (`exists_not_subdiffMaxMonotone`: on the finitely supported square-summable sequences, the
  continuous linear functional `x ↦ ∑ₙ 2⁻ⁿ xₙ` has empty subdifferential everywhere).
* `GraphLimitMaxMonotone` itself (arbitrary maximal monotone `Tₙ`) is reduced to Minty's
  theorem (G. J. Minty (1962), *Monotone (nonlinear) operators in Hilbert space*, Duke Math.
  J. 29, 341–346; locator not checked against a local copy) in
  `graphLimitMaxMonotone_of_range`; Minty's theorem is not proved here. Theorem 2.6 only needs
  maximal cyclically monotone `Tₙ`, for which the range condition is proved. Minty's theorem in
  finite dimension, and with it `GraphLimitMaxMonotone E`, is proved in
  `EmpiricalProcess.Literature.DelBarrioLoubesMinty` (`graphLimitMaxMonotone`), and Minty's
  theorem in every real Hilbert space in `EmpiricalProcess.Literature.DelBarrioLoubesMintyHilbert`.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open Filter Set Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Minorant

/-- A proper lower semicontinuous convex function grows at most linearly downward:
`a − b ‖x‖ ≤ ψ x` on its domain, by separating a point below the graph from the closed convex
epigraph. -/
theorem IsProperLSCConvex.exists_sub_mul_norm_le {D : Set E} {ψ : E → ℝ}
    (hψ : IsProperLSCConvex D ψ) : ∃ a b : ℝ, 0 ≤ b ∧ ∀ x ∈ D, a - b * ‖x‖ ≤ ψ x := by
  obtain ⟨⟨x₁, hx₁⟩, hconv, hclosed⟩ := hψ
  have hnot : ((x₁, ψ x₁ - 1) : E × ℝ) ∉ {p : E × ℝ | p.1 ∈ D ∧ ψ p.1 ≤ p.2} :=
    fun h => by linarith [h.2]
  obtain ⟨L, u, hLu, hb⟩ :=
    geometric_hahn_banach_point_closed hconv.convex_epigraph hclosed hnot
  have hsplit : ∀ (x : E) (t : ℝ), L (x, t) = L (x, 0) + t * L ((0 : E), (1 : ℝ)) := by
    intro x t
    have : ((x, t) : E × ℝ) = (x, 0) + t • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  set c := L ((0 : E), (1 : ℝ)) with hc_def
  have h1 := hb (x₁, ψ x₁) ⟨hx₁, le_rfl⟩
  rw [hsplit] at hLu h1
  have hc : 0 < c := by linarith
  refine ⟨u / c, ‖L‖ / c, by positivity, fun x hx => ?_⟩
  have h2 := hb (x, ψ x) ⟨hx, le_rfl⟩
  rw [hsplit] at h2
  have h3 : L (x, 0) ≤ ‖L‖ * ‖x‖ := by
    have h4 := L.le_opNorm (x, 0)
    have hn : ‖((x, (0 : ℝ)) : E × ℝ)‖ = ‖x‖ := by simp [Prod.norm_def]
    rw [hn] at h4
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h4)
  have h5 : u - ‖L‖ * ‖x‖ ≤ c * ψ x := by nlinarith
  calc u / c - ‖L‖ / c * ‖x‖ = (u - ‖L‖ * ‖x‖) / c := by ring
    _ ≤ c * ψ x / c := div_le_div_of_nonneg_right h5 hc.le
    _ = ψ x := by field_simp

end Minorant

section Resolvent

variable {D : Set E} {ψ : E → ℝ}

/-- The midpoint inequality for `ψ + ‖· − c‖²/2` (strong convexity). -/
private theorem add_half_sq_norm_midpoint_le (hconv : ConvexOn ℝ D ψ) (c : E) {x y : E} (hx : x ∈ D)
    (hy : y ∈ D) :
    ψ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) + ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - c‖ ^ 2 / 2
      ≤ ((ψ x + ‖x - c‖ ^ 2 / 2) + (ψ y + ‖y - c‖ ^ 2 / 2)) / 2 - ‖x - y‖ ^ 2 / 8 := by
  have hψ := hconv.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hψ
  have e1 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - c = (1 / 2 : ℝ) • ((x - c) + (y - c)) := by
    module
  have e2 : (x - c) - (y - c) = x - y := by abel
  have hpar := parallelogram_law_with_norm ℝ (x - c) (y - c)
  rw [e2] at hpar
  rw [e1, norm_smul, mul_pow]
  norm_num
  nlinarith [hpar]

/-- **Resolvent of a subdifferential** (the range condition of Minty's theorem, G. J. Minty
(1962), Duke Math. J. 29, 341–346; locator not checked against a local copy): in a real
Hilbert space, for a proper lower semicontinuous convex `ψ` and every `c`, some `x` has
`c − x ∈ ∂ψ(x)`; `x` minimizes `ψ + ‖· − c‖²/2`. -/
theorem IsProperLSCConvex.exists_sub_mem_subdiffOn [CompleteSpace E]
    (hψ : IsProperLSCConvex D ψ) (c : E) : ∃ x, c - x ∈ subdiffOn D ψ x := by
  obtain ⟨a, b, hb, hab⟩ := hψ.exists_sub_mul_norm_le
  obtain ⟨⟨x₀, hx₀⟩, hconv, hclosed⟩ := hψ
  set g : E → ℝ := fun x => ψ x + ‖x - c‖ ^ 2 / 2 with hg
  have hlow : ∀ x ∈ D, a - b * ‖c‖ - b ^ 2 / 2 ≤ g x := by
    intro x hx
    have h1 := hab x hx
    have h2 : ‖x‖ ≤ ‖x - c‖ + ‖c‖ := by
      calc ‖x‖ = ‖(x - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
    have h3 := mul_le_mul_of_nonneg_left h2 hb
    simp only [hg]
    nlinarith [sq_nonneg (‖x - c‖ - b)]
  have hne : (g '' D).Nonempty := ⟨_, x₀, hx₀, rfl⟩
  have hbdd : BddBelow (g '' D) := ⟨a - b * ‖c‖ - b ^ 2 / 2, by
    rintro _ ⟨x, hx, rfl⟩; exact hlow x hx⟩
  set m := sInf (g '' D) with hm
  have hmle : ∀ x ∈ D, m ≤ g x := fun x hx => csInf_le hbdd ⟨x, hx, rfl⟩
  have hseq : ∀ n : ℕ, ∃ x ∈ D, g x < m + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
      (show sInf (g '' D) < m + 1 / ((n : ℝ) + 1) by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    exact ⟨x, hx, hlt⟩
  choose xs hxsD hxs using hseq
  -- the minimizing sequence is Cauchy
  have hdist : ∀ n k N : ℕ, N ≤ n → N ≤ k →
      dist (xs n) (xs k) ≤ Real.sqrt (8 * (1 / ((N : ℝ) + 1))) := by
    intro n k N hn hk
    have hmid := hmle _ (hconv.1 (hxsD n) (hxsD k) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    have hineq := add_half_sq_norm_midpoint_le hconv c (hxsD n) (hxsD k)
    have h1 := hxs n
    have h2 := hxs k
    have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    simp only [hg] at hmid h1 h2
    rw [dist_eq_norm]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hcauchy : CauchySeq xs := by
    refine cauchySeq_of_le_tendsto_0 _ hdist ?_
    have h0 : Tendsto (fun N : ℕ => 8 * (1 / ((N : ℝ) + 1))) atTop (𝓝 (8 * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 8
    rw [mul_zero] at h0
    have h1 := (Real.continuous_sqrt.tendsto 0).comp h0
    rwa [Real.sqrt_zero] at h1
  obtain ⟨xbar, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hglim : Tendsto (fun n => g (xs n)) atTop (𝓝 m) := by
    have hup : Tendsto (fun n : ℕ => m + 1 / ((n : ℝ) + 1)) atTop (𝓝 m) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add m
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => hmle _ (hxsD n)) (fun n => (hxs n).le)
  have hnlim : Tendsto (fun n => ‖xs n - c‖ ^ 2 / 2) atTop (𝓝 (‖xbar - c‖ ^ 2 / 2)) :=
    (((hlim.sub tendsto_const_nhds).norm).pow 2).div_const 2
  have hψlim : Tendsto (fun n => ψ (xs n)) atTop (𝓝 (m - ‖xbar - c‖ ^ 2 / 2)) := by
    have := hglim.sub hnlim
    refine this.congr fun n => ?_
    simp only [hg]
    ring
  have hmem := hclosed.mem_of_tendsto (hlim.prodMk_nhds hψlim)
    (Eventually.of_forall fun n => ⟨hxsD n, le_rfl⟩)
  obtain ⟨hxbar, hle⟩ := hmem
  have hmin : ∀ z ∈ D, g xbar ≤ g z := fun z hz => by
    have := hmle z hz
    simp only [hg] at this ⊢
    simp only at hle
    linarith
  refine ⟨xbar, hxbar, fun z hz => ?_⟩
  -- first-order condition at the minimizer
  set K := ψ xbar + ⟪c - xbar, z - xbar⟫ - ψ z with hK
  set Q := ‖z - xbar‖ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := sq_nonneg _
  have hKt : ∀ t : ℝ, 0 < t → t ≤ 1 → K ≤ t * Q / 2 := by
    intro t ht0 ht1
    have hw := hconv.1 hxbar hz (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
    have hψw := hconv.2 hxbar hz (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
    simp only [smul_eq_mul] at hψw
    have hgw := hmin _ hw
    simp only [hg] at hgw
    have e1 : (1 - t) • xbar + t • z - c = (xbar - c) + t • (z - xbar) := by module
    have e2 : ‖(xbar - c) + t • (z - xbar)‖ ^ 2 =
        ‖xbar - c‖ ^ 2 + 2 * t * ⟪xbar - c, z - xbar⟫ + t ^ 2 * Q := by
      rw [norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs,
        sq_abs]
      ring
    have e3 : ⟪xbar - c, z - xbar⟫ = -⟪c - xbar, z - xbar⟫ := by
      rw [← inner_neg_left, neg_sub]
    rw [e1, e2, e3] at hgw
    have : t * K ≤ t * (t * Q / 2) := by
      simp only [hK]
      nlinarith
    exact le_of_mul_le_mul_left this ht0
  by_contra hcon
  have hKpos : 0 < K := by simp only [hK]; linarith
  set t := min 1 (K / (Q + 1)) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htK : t ≤ K / (Q + 1) := min_le_right _ _
  have h1 := hKt t ht0 ht1
  have h2 : t * (Q + 1) ≤ K := (le_div_iff₀ (by positivity)).1 htK
  nlinarith

end Resolvent

section Maximal

/-- A monotone map `T` satisfying the range condition (`I + T` is onto: every `c` has some `x`
with `c − x ∈ T x`) is maximal monotone. -/
theorem IsMonotoneOperator.isMaxMonotoneOperator {T : E → Set E} (hT : IsMonotoneOperator T)
    (hrange : ∀ c, ∃ x, c - x ∈ T x) : IsMaxMonotoneOperator T := by
  refine ⟨hT, fun T' hT' hsub => funext fun x₀ => Subset.antisymm (fun y₀ hy₀ => ?_) (hsub x₀)⟩
  obtain ⟨x, hx⟩ := hrange (x₀ + y₀)
  have h := hT' x x₀ _ _ (hsub x hx) hy₀
  have e : y₀ - (x₀ + y₀ - x) = -(x₀ - x) := by abel
  rw [e, inner_neg_left, real_inner_self_eq_norm_sq] at h
  have h0 : x₀ - x = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg (x₀ - x)])
  have : x = x₀ := (sub_eq_zero.1 h0).symm
  subst this
  simpa using hx

variable (E) in
/-- **The subdifferential of a proper lower semicontinuous convex function is maximal
monotone**, in every real Hilbert space: the statement `SubdiffMaxMonotone E` holds when `E` is
complete. Proof: the subdifferential is monotone and satisfies the range condition
(`IsProperLSCConvex.exists_sub_mem_subdiffOn`). -/
theorem subdiffMaxMonotone [CompleteSpace E] : SubdiffMaxMonotone E := fun _ _ hψ =>
  (isCyclicallyMonotone_subdiffOn _ _).isMonotoneOperator.isMaxMonotoneOperator
    hψ.exists_sub_mem_subdiffOn

end Maximal

section GraphLimit

/-- **Graphical limits preserve the range condition** (finite dimension): if monotone maps `Tₙ`
satisfy the range condition and converge graphically to `T'` with nonempty graph, then every
`c` has some `x` with `c − x ∈ T' x`. The resolvent points `xₙ` (`c − xₙ ∈ Tₙ xₙ`) stay bounded
by monotonicity against points of `gph Tₙ` converging to a point of `gph T'`, and a cluster
point of them solves the limit inclusion. -/
theorem GraphConverges.exists_sub_mem [FiniteDimensional ℝ E] {T : ℕ → E → Set E}
    {T' : E → Set E} (h : GraphConverges T T') (hmono : ∀ n, IsMonotoneOperator (T n))
    (hrange : ∀ n c, ∃ x, c - x ∈ T n x) (hne : (setGraph T').Nonempty) (c : E) :
    ∃ x, c - x ∈ T' x := by
  obtain ⟨q, hq⟩ := hne
  have hq' : q ∈ innerLimit (fun n => setGraph (T n)) := by rw [h.2]; exact hq
  obtain ⟨p, hp, hplim⟩ := hq'
  choose xs hxs using fun n => hrange n c
  have hbound : ∀ᶠ n in atTop, ‖xs n‖ ≤ ‖c - (p n).1 - (p n).2‖ + ‖(p n).1‖ := by
    filter_upwards [hp] with n hpn
    have hm := hmono n _ _ _ _ hpn (hxs n)
    set u := xs n - (p n).1
    set v := c - (p n).1 - (p n).2
    have e : c - xs n - (p n).2 = v - u := by simp only [u, v]; abel
    rw [e, inner_sub_left, real_inner_self_eq_norm_sq] at hm
    have hcs := real_inner_le_norm v u
    have hu : ‖u‖ ≤ ‖v‖ := by nlinarith [norm_nonneg u, norm_nonneg v]
    calc ‖xs n‖ = ‖u + (p n).1‖ := by simp only [u, sub_add_cancel]
      _ ≤ ‖u‖ + ‖(p n).1‖ := norm_add_le _ _
      _ ≤ ‖v‖ + ‖(p n).1‖ := by linarith
  have hconv : Tendsto (fun n => ‖c - (p n).1 - (p n).2‖ + ‖(p n).1‖) atTop
      (𝓝 (‖c - q.1 - q.2‖ + ‖q.1‖)) := by
    have h1 : Tendsto (fun n => (p n).1) atTop (𝓝 q.1) :=
      (continuous_fst.tendsto _).comp hplim
    have h2 : Tendsto (fun n => (p n).2) atTop (𝓝 q.2) :=
      (continuous_snd.tendsto _).comp hplim
    exact ((tendsto_const_nhds.sub h1).sub h2).norm.add h1.norm
  have hev : ∀ᶠ n in atTop,
      xs n ∈ Metric.closedBall (0 : E) (‖c - q.1 - q.2‖ + ‖q.1‖ + 1) := by
    filter_upwards [hbound, hconv.eventually (gt_mem_nhds (lt_add_one _))] with n h1 h2
    rw [mem_closedBall_zero_iff]
    linarith
  obtain ⟨x, -, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hev.frequently
  have hmem : (x, c - x) ∈ outerLimit (fun n => setGraph (T n)) :=
    ⟨φ, hφ, fun j => (xs (φ j), c - xs (φ j)), fun j => hxs (φ j),
      hlim.prodMk_nhds (tendsto_const_nhds.sub hlim)⟩
  rw [h.1] at hmem
  exact ⟨x, hmem⟩

/-- **Graphical limits of monotone maps with the range condition** (finite dimension): if
monotone maps `Tₙ` satisfy the range condition (for instance, subdifferentials of proper lower
semicontinuous convex functions) and converge graphically to `T'` with nonempty graph, then
`T'` is maximal monotone. -/
theorem GraphConverges.isMaxMonotoneOperator [FiniteDimensional ℝ E] {T : ℕ → E → Set E}
    {T' : E → Set E} (h : GraphConverges T T') (hmono : ∀ n, IsMonotoneOperator (T n))
    (hrange : ∀ n c, ∃ x, c - x ∈ T n x) (hne : (setGraph T').Nonempty) :
    IsMaxMonotoneOperator T' :=
  (h.isMonotoneOperator hmono).isMaxMonotoneOperator (h.exists_sub_mem hmono hrange hne)

variable (E) in
/-- `GraphLimitMaxMonotone E` follows from the range condition for maximal monotone maps
(Minty's theorem: G. J. Minty (1962), *Monotone (nonlinear) operators in Hilbert space*, Duke
Math. J. 29, 341–346; locator not checked against a local copy; not proved here, but proved in
every real Hilbert space as `IsMaxMonotoneOperator.exists_sub_mem_of_completeSpace` in
`EmpiricalProcess.Literature.DelBarrioLoubesMintyHilbert`): if every
maximal monotone `T` on `E` has `I + T` onto, then graphical limits with nonempty graph of
maximal monotone maps are maximal monotone. -/
theorem graphLimitMaxMonotone_of_range [FiniteDimensional ℝ E]
    (hM : ∀ T : E → Set E, IsMaxMonotoneOperator T → ∀ c, ∃ x, c - x ∈ T x) :
    GraphLimitMaxMonotone E := fun T _ hT h hne =>
  h.isMaxMonotoneOperator (fun n => (hT n).1) (fun n => hM (T n) (hT n)) hne

end GraphLimit

section Theorem26

/-- **del Barrio and Loubes (2019), Theorem 2.6, second assertion** (p. 934), corrected and
without literature hypotheses: in a finite-dimensional real inner product space, a graphical
limit with nonempty graph of maximal cyclically monotone maps is maximal cyclically monotone.
Each `Tₙ` is a subdifferential (`rockafellarMaxCyclic`), hence monotone with the range
condition; the limit is maximal monotone (`GraphConverges.isMaxMonotoneOperator`) and
cyclically monotone. -/
theorem GraphConverges.isMaxCyclicallyMonotone_of_nonempty [FiniteDimensional ℝ E]
    {T : ℕ → E → Set E} {T' : E → Set E} (h : GraphConverges T T')
    (hT : ∀ n, IsMaxCyclicallyMonotone (T n)) (hne : (setGraph T').Nonempty) :
    IsMaxCyclicallyMonotone T' := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hrange : ∀ n c, ∃ x, c - x ∈ T n x := fun n c => by
    obtain ⟨D, ψ, hψ, hT'⟩ := rockafellarMaxCyclic E (T n) (hT n)
    rw [← hT']
    exact hψ.exists_sub_mem_subdiffOn c
  exact (h.isMaxMonotoneOperator (fun n => (hT n).1.isMonotoneOperator) hrange hne)
    |>.isMaxCyclicallyMonotone (h.isCyclicallyMonotone fun n => (hT n).1)

/-- **del Barrio and Loubes (2019), Theorem 2.6, third assertion** (p. 934), without
literature hypotheses: let `ψₙ` be proper lower semicontinuous convex functions on a
finite-dimensional real inner product space and `C`, `K` bounded sets such that, for
infinitely many `n`, some `xₙ ∈ C` has `∂ψₙ(xₙ) ∩ K ≠ ∅`. Then a subsequence of `∂ψₙ`
converges graphically to `∂ψ` for a proper lower semicontinuous convex `ψ` whose
subdifferential has nonempty domain. -/
theorem exists_strictMono_graphConverges_subdiffOn_of_isBounded [FiniteDimensional ℝ E]
    {D : ℕ → Set E} {ψ : ℕ → E → ℝ} (hψ : ∀ n, IsProperLSCConvex (D n) (ψ n)) {C K : Set E}
    (hC : Bornology.IsBounded C) (hK : Bornology.IsBounded K)
    (hfreq : ∃ᶠ n in atTop, ∃ x ∈ C, (subdiffOn (D n) (ψ n) x ∩ K).Nonempty) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (D' : Set E) (ψ' : E → ℝ), IsProperLSCConvex D' ψ' ∧
      (∃ x, (subdiffOn D' ψ' x).Nonempty) ∧
      GraphConverges (fun j => subdiffOn (D (φ j)) (ψ (φ j))) (subdiffOn D' ψ') := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨φ, hφ, T', ⟨x, y, hxy⟩, hconv⟩ :=
    exists_strictMono_graphConverges_nonempty_dom (T := fun n => subdiffOn (D n) (ψ n)) hC hK
      hfreq
  have hmax : IsMaxCyclicallyMonotone T' :=
    hconv.isMaxCyclicallyMonotone_of_nonempty
      (fun j => isMaxCyclicallyMonotone_subdiffOn (subdiffMaxMonotone E) (hψ (φ j)))
      ⟨(x, y), hxy⟩
  obtain ⟨D', ψ', hψ', hT'⟩ := rockafellarMaxCyclic E T' hmax
  exact ⟨φ, hφ, D', ψ', hψ', ⟨x, y, hT' ▸ hxy⟩, hT' ▸ hconv⟩

end Theorem26

section Examples

/-- `x ↦ ‖x‖²/2 + ⟪v, x⟫` on `E` is proper, lower semicontinuous and convex. -/
theorem isProperLSCConvex_halfSqNorm_add_inner (v : E) :
    IsProperLSCConvex (univ : Set E) (fun x => ‖x‖ ^ 2 / 2 + ⟪v, x⟫) := by
  refine ⟨univ_nonempty, (convexOn_halfSqNorm univ convex_univ).add
    ((innerSL ℝ v).isBoundedLinearMap.toLinearMap.convexOn convex_univ), ?_⟩
  have : {p : E × ℝ | p.1 ∈ (univ : Set E) ∧ ‖p.1‖ ^ 2 / 2 + ⟪v, p.1⟫ ≤ p.2} =
      {p : E × ℝ | ‖p.1‖ ^ 2 / 2 + ⟪v, p.1⟫ ≤ p.2} := by ext p; simp
  rw [this]
  exact isClosed_le (by fun_prop) continuous_snd

/-- The subdifferential of `‖·‖²/2 + ⟪v, ·⟫` is `x ↦ {x + v}`. -/
theorem subdiffOn_univ_halfSqNorm_add_inner (v x : E) :
    subdiffOn univ (fun x : E => ‖x‖ ^ 2 / 2 + ⟪v, x⟫) x = {x + v} := by
  have h : ∀ s, s ∈ subdiffOn univ (fun x : E => ‖x‖ ^ 2 / 2 + ⟪v, x⟫) x ↔
      s - v ∈ subdiffOn univ (fun x : E => ‖x‖ ^ 2 / 2) x := by
    intro s
    simp only [mem_subdiffOn, mem_univ, true_and, forall_const, inner_sub_left,
      inner_sub_right]
    constructor <;> intro h z <;> linarith [h z]
  ext s
  rw [h, subdiffOn_univ_halfSqNorm, mem_singleton_iff, mem_singleton_iff, sub_eq_iff_eq_add]

omit [InnerProductSpace ℝ E] in
/-- Translated identities `Tₙ(x) = {x + wₙ}` with `wₙ → 0` converge graphically to the
identity `x ↦ {x}`. -/
theorem graphConverges_add_of_tendsto_zero {w : ℕ → E} (hw : Tendsto w atTop (𝓝 0)) :
    GraphConverges (fun n x => ({x + w n} : Set E)) (fun x => {x}) := by
  have hout : outerLimit (fun n => setGraph (fun x => ({x + w n} : Set E))) ⊆
      setGraph (fun x : E => ({x} : Set E)) := by
    rintro ⟨x, y⟩ ⟨φ, hφ, p, hp, hlim⟩
    have h1 : Tendsto (fun j => (p j).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hlim
    have h2 : Tendsto (fun j => (p j).2) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hlim
    have h3 : Tendsto (fun j => (p j).1 + w (φ j)) atTop (𝓝 (x + 0)) :=
      h1.add (hw.comp hφ.tendsto_atTop)
    have e : (fun j => (p j).2) = fun j => (p j).1 + w (φ j) := funext fun j => hp j
    rw [e] at h2
    rw [add_zero] at h3
    exact tendsto_nhds_unique h2 h3
  have hin : setGraph (fun x : E => ({x} : Set E)) ⊆
      innerLimit (fun n => setGraph (fun x => ({x + w n} : Set E))) := by
    rintro ⟨x, y⟩ hxy
    have hy : y = x := hxy
    subst hy
    refine ⟨fun n => (y, y + w n), Eventually.of_forall fun n => rfl, ?_⟩
    have := (tendsto_const_nhds (x := y)).add hw
    rw [add_zero] at this
    exact tendsto_const_nhds.prodMk_nhds this
  exact ⟨hout.antisymm (hin.trans (innerLimit_subset_outerLimit _)),
    ((innerLimit_subset_outerLimit _).trans hout).antisymm hin⟩

/-- Non-vacuity of `GraphConverges.isMaxCyclicallyMonotone_of_nonempty`, with a non-constant
sequence: for `v ∈ E`, the maps `Tₙ(x) = {x + v/(n+1)}` (the subdifferentials of
`‖x‖²/2 + ⟪v/(n+1), x⟫`) are maximal cyclically monotone and converge graphically to the
identity, whose graph is nonempty; the theorem makes the identity maximal cyclically monotone. -/
theorem isMaxCyclicallyMonotone_id_of_graphConverges_example [FiniteDimensional ℝ E]
    (v : E) :
    (∀ n : ℕ, IsMaxCyclicallyMonotone (fun x : E => ({x + (1 / ((n : ℝ) + 1)) • v} : Set E))) ∧
      GraphConverges (fun (n : ℕ) (x : E) => ({x + (1 / ((n : ℝ) + 1)) • v} : Set E))
        (fun x => {x}) ∧
      (setGraph (fun x : E => ({x} : Set E))).Nonempty ∧
      IsMaxCyclicallyMonotone (fun x : E => ({x} : Set E)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hT : ∀ n : ℕ, IsMaxCyclicallyMonotone
      (fun x : E => ({x + (1 / ((n : ℝ) + 1)) • v} : Set E)) := fun n => by
    have h := isMaxCyclicallyMonotone_subdiffOn (subdiffMaxMonotone E)
      (isProperLSCConvex_halfSqNorm_add_inner ((1 / ((n : ℝ) + 1)) • v))
    have e : subdiffOn univ (fun x : E => ‖x‖ ^ 2 / 2 + ⟪(1 / ((n : ℝ) + 1)) • v, x⟫) =
        fun x => {x + (1 / ((n : ℝ) + 1)) • v} :=
      funext fun x => subdiffOn_univ_halfSqNorm_add_inner _ x
    rwa [e] at h
  have hw : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • v) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
    rwa [zero_smul] at this
  have hconv := graphConverges_add_of_tendsto_zero hw
  have hne : (setGraph (fun x : E => ({x} : Set E))).Nonempty := ⟨(0, 0), rfl⟩
  exact ⟨hT, hconv, hne, hconv.isMaxCyclicallyMonotone_of_nonempty hT hne⟩

/-- Non-vacuity of `exists_strictMono_graphConverges_subdiffOn_of_isBounded`: for `v ∈ E`, the
functions `ψₙ(x) = ‖x‖²/2 + ⟪v/(n+1), x⟫` are proper, lower semicontinuous and convex, and
`∂ψₙ(0) = {v/(n+1)}` meets the closed ball of radius `‖v‖` for every `n`. -/
theorem frequently_subdiffOn_halfSqNorm_add_inner (v : E) :
    (∀ n : ℕ, IsProperLSCConvex (univ : Set E)
      (fun x => ‖x‖ ^ 2 / 2 + ⟪(1 / ((n : ℝ) + 1)) • v, x⟫)) ∧
    ∃ᶠ n : ℕ in atTop, ∃ x ∈ ({0} : Set E),
      (subdiffOn univ (fun x : E => ‖x‖ ^ 2 / 2 + ⟪(1 / ((n : ℝ) + 1)) • v, x⟫) x ∩
        Metric.closedBall (0 : E) ‖v‖).Nonempty := by
  refine ⟨fun n => isProperLSCConvex_halfSqNorm_add_inner _,
    Frequently.of_forall fun n => ⟨0, rfl, (1 / ((n : ℝ) + 1)) • v, ?_, ?_⟩⟩
  · rw [subdiffOn_univ_halfSqNorm_add_inner, zero_add]
    rfl
  · rw [mem_closedBall_zero_iff, norm_smul]
    have h1 : ‖1 / ((n : ℝ) + 1)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
    nlinarith [norm_nonneg v, norm_nonneg (1 / ((n : ℝ) + 1))]

end Examples

section Incomplete

/-- The finitely supported square-summable real sequences, an incomplete inner product space. -/
private def finSuppEllTwo : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) where
  carrier := {f | (Function.support (f : ℕ → ℝ)).Finite}
  zero_mem' := by show (Function.support (0 : ℕ → ℝ)).Finite; simp
  add_mem' := fun {f g} hf hg => (hf.union hg).subset (by
    rw [FunLike.coe_add]; exact Function.support_add _ _)
  smul_mem' := fun c f hf => hf.subset (by
    rw [FunLike.coe_smul]; exact Function.support_const_smul_subset c _)

private theorem memℓp_half_pow : Memℓp (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
  refine memℓp_gen ?_
  have e : ∀ n : ℕ, ‖(1 / 2 : ℝ) ^ n‖ ^ (2 : ENNReal).toReal = (1 / 4 : ℝ) ^ n := by
    intro n
    rw [show (2 : ENNReal).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← pow_mul, mul_comm, pow_mul]
    norm_num
  simp only [e]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- **`SubdiffMaxMonotone` fails without completeness.** On the incomplete inner product space
of finitely supported square-summable sequences, the continuous linear functional
`x ↦ ∑ₙ 2⁻ⁿ xₙ` is proper, lower semicontinuous and convex, but its subdifferential is empty
everywhere (a subgradient would be the sequence `(2⁻ⁿ)`, which is not finitely supported), so
it is not maximal monotone. -/
theorem exists_not_subdiffMaxMonotone :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F),
      ¬ SubdiffMaxMonotone F := by
  classical
  refine ⟨finSuppEllTwo, inferInstance, inferInstance, fun h => ?_⟩
  set a : lp (fun _ : ℕ => ℝ) 2 := ⟨fun n => (1 / 2 : ℝ) ^ n, memℓp_half_pow⟩
  set L : finSuppEllTwo →L[ℝ] ℝ := (innerSL ℝ a).comp finSuppEllTwo.subtypeL
  have hprop : IsProperLSCConvex (univ : Set finSuppEllTwo) L := by
    refine ⟨univ_nonempty, L.toLinearMap.convexOn convex_univ, ?_⟩
    have : {p : finSuppEllTwo × ℝ | p.1 ∈ (univ : Set finSuppEllTwo) ∧ L p.1 ≤ p.2} =
        {p | L p.1 ≤ p.2} := by ext p; simp
    rw [this]
    exact isClosed_le (L.continuous.comp continuous_fst) continuous_snd
  have hempty : subdiffOn (univ : Set finSuppEllTwo) L = fun _ => ∅ := by
    funext x
    refine eq_empty_iff_forall_notMem.2 fun s hs => ?_
    have hcoord : ∀ n, (s : lp (fun _ : ℕ => ℝ) 2) n = (1 / 2 : ℝ) ^ n := by
      intro n
      let e : finSuppEllTwo := ⟨lp.single 2 n 1, (Set.finite_singleton n).subset (by
        intro j hj
        by_contra hjn
        exact hj (by simp [lp.single_apply, mem_singleton_iff.not.1 hjn]))⟩
      have h1 := hs.2 (x + e) trivial
      have h2 := hs.2 (x - e) trivial
      simp only [add_sub_cancel_left, sub_sub_cancel_left, map_add, map_sub,
        inner_neg_right] at h1 h2
      have h3 : ⟪s, e⟫ = L e := by linarith
      have h4 : ⟪s, e⟫ = (s : lp (fun _ : ℕ => ℝ) 2) n := by
        rw [Submodule.coe_inner]
        simp [e, lp.inner_single_right]
      have h5 : L e = (1 / 2 : ℝ) ^ n := by
        simp [L, e, lp.inner_single_right, a]
      rw [← h4, h3, h5]
    have hfin : (Function.support ((s : lp (fun _ : ℕ => ℝ) 2) : ℕ → ℝ)).Finite := s.2
    have huniv : Function.support ((s : lp (fun _ : ℕ => ℝ) 2) : ℕ → ℝ) = univ :=
      eq_univ_of_forall fun n => by
        rw [Function.mem_support, hcoord]
        positivity
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  have hmax := h univ L hprop
  rw [hempty] at hmax
  have hmono : IsMonotoneOperator
      (fun x : finSuppEllTwo => {y : finSuppEllTwo | x = 0 ∧ y = 0}) := by
    rintro x₀ x₁ t₀ t₁ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    simp
  have := hmax.2 _ hmono (fun _ => empty_subset _)
  have h0 : (0 : finSuppEllTwo) ∈ ({y : finSuppEllTwo | (0 : finSuppEllTwo) = 0 ∧ y = 0}) :=
    ⟨rfl, rfl⟩
  rw [congrFun this 0] at h0
  exact h0

end Incomplete

end EmpiricalProcess.DelBarrioLoubes
