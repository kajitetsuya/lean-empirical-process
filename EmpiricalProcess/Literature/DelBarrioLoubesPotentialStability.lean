/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesSubdifferential
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.Sequences

/-!
# del Barrio and Loubes (2019), Proposition 2.7 and Theorem 2.8: stability of potentials

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Theorem 2.8 (p. 935): if `Q` satisfies condition (3), `W₂(Pₙ, P) → 0`, `W₂(Qₙ, Q) → 0`, and
`ψₙ` (resp. `ψ`) are optimal transportation potentials from `Qₙ` to `Pₙ` (resp. from `Q` to
`P`), then there are constants `aₙ` with `ψₙ − aₙ → ψ` at every point of the interior of the
support of `Q`. Proposition 2.7 (p. 935) is the convex-analytic step: if `∂ψₙ → ∂ψ` graphically
and `ψₙ(xₙ) → ψ(x₀)` along graph points `(xₙ, tₙ) → (x₀, t₀)`, then `ψₙ(x̃ₙ) → ψ(x)` along graph
points `(x̃ₙ, yₙ) → (x, y)`.

Extended-valued convex functions are encoded as in
`EmpiricalProcess.Literature.DelBarrioLoubesSubdifferential`: a domain `D` and a real function
`ψ`, with subdifferential `subdiffOn D ψ`.

## Main declarations

* `tendsto_sub_of_forall_mem_innerLimit` — the **chain estimate**: let `ψ` be continuous on an
  open convex set `A`, and let a dense subset `Ã ⊆ A` carry subgradients `g z` of `ψ` (relative
  to `A`) such that every `(z, g z)` lies in the inner limit of the graphs of `∂ψₙ`. If
  `(uₙ, sₙ)` and `(vₙ, rₙ)` are points of the graphs of `∂ψₙ` converging to `(x₀, t₀)` and
  `(x, y)`, with `t₀`, `y` subgradients of `ψ` at `x₀, x ∈ A`, then
  `ψₙ(vₙ) − ψₙ(uₙ) → ψ(x) − ψ(x₀)`.
* `tendsto_of_graphConverges_subdiffOn` — **Proposition 2.7** (p. 935) for `x₀`, `x` in the
  interior of the domain of `ψ`; only the inclusion of the graph of `∂ψ` in the inner limit of
  the graphs of `∂ψₙ` and the membership `y ∈ ∂ψ(x)` are used
  (`tendsto_of_subset_innerLimit_subdiffOn`).
* `exists_tendsto_sub_of_forall_mem_innerLimit` — **Theorem 2.8, deterministic core**: under the
  assumptions of the chain estimate, if every `ψₙ` is convex on its domain `Dₙ`, there are
  constants `aₙ` such that every `x ∈ A` eventually lies in `Dₙ` and `ψₙ(x) − aₙ → ψ(x)`.
* `exists_tendsto_sub_of_tendsto_plan` — **Theorem 2.8** (p. 935): under condition (3)
  (`PosDensityOnConvex`), with `ψ` convex on the interior of `S`, optimal plans `πₙ`
  concentrated on the graphs of `∂ψₙ` converging weakly to the plan `π = (Id, ∇ψ)_# Q`, there
  are constants `aₙ` with `ψₙ(x) − aₙ → ψ(x)` for every `x` in the interior of `S`;
  `exists_ae_tendsto_sub_of_tendsto_plan` — hence `Q`-almost surely.
* `exists_forall_dist_gradient_lt` — the gradient of a convex function is continuous on its set
  of points of differentiability (Rockafellar (1970), *Convex Analysis*, Theorem 25.5, used on
  p. 935).
* `eventually_mem_convexHull_range`, `exists_finset_forall_inner_ge` — a point is eventually in
  the convex hull of finitely many moving points that surround it.
* Non-vacuity: `exists_tendsto_sub_halfSqNorm_add_nat` (deterministic core, with constants
  `aₙ = n` that must be subtracted) and `exists_tendsto_sub_of_tendsto_plan_uniformIcc01`
  (Theorem 2.8 for `Q` uniform on `[0, 1]` and the diagonal plan).

## Method and deviations

* **Route.** The paper extracts a graphically convergent subsequence of `∂ψ̃ₙ` (Theorem 2.6),
  identifies the limit with `∂ψ` up to a constant through Lemma 2.1 and Proposition 2.7, and
  concludes by Rockafellar and Wets (1998), *Variational Analysis*, Theorem 7.17. Here no
  subsequence is extracted. Values are propagated along a chain `x₀ = c₀, c₁, …, c_m = x` of
  points of `Ã` close to equally spaced points of the segment `[x₀, x]`: the increments of `ψₙ`
  and of `ψ` along each link lie (up to `o(1)`) between `⟪g(cₖ), c_{k+1} − cₖ⟫` and
  `⟪g(c_{k+1}), c_{k+1} − cₖ⟫`, and the total width
  `∑ ⟪g(c_{k+1}) − g(cₖ), c_{k+1} − cₖ⟫` is small for fine chains because subgradients are
  bounded near the segment. Convergence at an arbitrary `x ∈ A` then follows from convexity of
  `ψₙ`: `x` lies in the convex hull of finitely many graph points near it (upper bound), and a
  single nearby subgradient gives the lower bound.
* **Proposition 2.7** is proved for `x₀` and `x` in the interior of the domain of `ψ` (the case
  used in the proof of Theorem 2.8); the paper allows any `x` where `ψ` is finite. Lower
  semicontinuity of `ψ`, `ψₙ`, and convexity of `ψₙ` are not used.
* **Theorem 2.8, hypotheses.** The paper's hypotheses `W₂(Pₙ, P) → 0`, `W₂(Qₙ, Q) → 0` and
  optimality enter its proof only through three facts, which are the hypotheses here: the
  optimal plans `πₙ` converge weakly to `π` (the paper: "it is easy to see"; stability of optimal
  plans, Villani (2009), *Optimal Transport*, Theorem 5.20, with uniqueness of `π`), `πₙ` is
  concentrated on the graph of `∂ψₙ` and `π = (Id, ∇ψ)_# Q` (Villani (2003), *Topics in Optimal
  Transportation*, Theorem 2.12). These are not derived here; the weak convergence of the plans
  is derived from `W₂` convergence, optimality and uniqueness of the limit plan in
  `EmpiricalProcess.Literature.DelBarrioLoubesPlanStability`
  (`exists_tendsto_sub_of_tendsto_quadTransportCost'`, using the stability of optimal plans
  `quadPlanStabilityAt`, proved there with no moment condition). The potentials `ψₙ` are real
  valued on convex domains `Dₙ` (that every `x` in the interior of `S` eventually belongs to
  `Dₙ` is part of the conclusion), and `ψ` need only be convex on the interior of `S`.
* The deterministic core needs `ψ` continuous on `A` (not convex), subgradients only on a dense
  subset `Ã`, and only the inner-limit half of graphical convergence.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open Filter Set Topology Metric MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### One link of a chain -/

section Link

/-- One link of the chain estimate: if `(uₙ, sₙ) → (a, g)` and `(vₙ, rₙ) → (b, h)` are points of
the graphs of `∂ψₙ`, then eventually `⟪g, b − a⟫ − η ≤ ψₙ(vₙ) − ψₙ(uₙ) ≤ ⟪h, b − a⟫ + η`. -/
theorem eventually_le_sub_and_sub_le_of_subdiffOn {D : ℕ → Set E} {ψs : ℕ → E → ℝ}
    {u s v r : ℕ → E} {a g b h : E}
    (hus : ∀ᶠ n in atTop, s n ∈ subdiffOn (D n) (ψs n) (u n))
    (hvr : ∀ᶠ n in atTop, r n ∈ subdiffOn (D n) (ψs n) (v n))
    (hu : Tendsto u atTop (𝓝 a)) (hs : Tendsto s atTop (𝓝 g))
    (hv : Tendsto v atTop (𝓝 b)) (hr : Tendsto r atTop (𝓝 h)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ⟪g, b - a⟫ - η ≤ ψs n (v n) - ψs n (u n) ∧
      ψs n (v n) - ψs n (u n) ≤ ⟪h, b - a⟫ + η := by
  have h1 : Tendsto (fun n => ⟪s n, v n - u n⟫) atTop (𝓝 ⟪g, b - a⟫) := hs.inner (hv.sub hu)
  have h2 : Tendsto (fun n => ⟪r n, v n - u n⟫) atTop (𝓝 ⟪h, b - a⟫) := hr.inner (hv.sub hu)
  filter_upwards [hus, hvr, (tendsto_order.1 h1).1 _ (sub_lt_self _ hη),
    (tendsto_order.1 h2).2 _ (lt_add_of_pos_right _ hη)] with n hn1 hn2 hn3 hn4
  have i1 := hn1.2 (v n) hn2.1
  have i2 := hn2.2 (u n) hn1.1
  have e : ⟪r n, u n - v n⟫ = -⟪r n, v n - u n⟫ := by
    rw [← inner_neg_right, neg_sub]
  rw [e] at i2
  constructor <;> linarith

/-- Summing the links: if the increments of `a` lie in `[lo k − η, hi k + η]` and those of `b`
in `[lo k, hi k]`, then `|(a m − a 0) − (b m − b 0)| ≤ ∑ (hi k − lo k) + m η`. -/
theorem abs_sub_sub_le_sum_of_increments {a b lo hi : ℕ → ℝ} {η : ℝ} {m : ℕ}
    (ha : ∀ k < m, lo k - η ≤ a (k + 1) - a k ∧ a (k + 1) - a k ≤ hi k + η)
    (hb : ∀ k < m, lo k ≤ b (k + 1) - b k ∧ b (k + 1) - b k ≤ hi k) :
    |(a m - a 0) - (b m - b 0)| ≤ ∑ k ∈ Finset.range m, (hi k - lo k) + m * η := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih := ih (fun k hk => ha k (Nat.lt_succ_of_lt hk))
      (fun k hk => hb k (Nat.lt_succ_of_lt hk))
    obtain ⟨ha1, ha2⟩ := ha m (Nat.lt_succ_self m)
    obtain ⟨hb1, hb2⟩ := hb m (Nat.lt_succ_self m)
    rw [Finset.sum_range_succ, Nat.cast_succ]
    rw [abs_le] at ih ⊢
    constructor <;> linarith [ih.1, ih.2]

/-- The width of a chain: if `‖cₖ − (x₀ + kΔ)‖ ≤ ε` and `‖Gₖ‖ ≤ L` for `k ≤ m`, then
`∑_{k<m} ⟪G_{k+1} − Gₖ, c_{k+1} − cₖ⟫ ≤ 2 L ‖Δ‖ + 4 L ε m`. -/
theorem sum_inner_sub_le_of_near_progression {c G : ℕ → E} {x₀ Δ : E} {m : ℕ} {L ε : ℝ}
    (hc : ∀ k ≤ m, ‖c k - (x₀ + (k : ℝ) • Δ)‖ ≤ ε) (hG : ∀ k ≤ m, ‖G k‖ ≤ L) :
    ∑ k ∈ Finset.range m, ⟪G (k + 1) - G k, c (k + 1) - c k⟫ ≤ 2 * L * ‖Δ‖ + 4 * L * ε * m := by
  set e : ℕ → E := fun k => c k - (x₀ + (k : ℝ) • Δ) with he
  have hL : 0 ≤ L := (norm_nonneg _).trans (hG 0 (Nat.zero_le m))
  have hstep : ∀ k, c (k + 1) - c k = Δ + (e (k + 1) - e k) := fun k => by
    simp only [he, Nat.cast_succ, add_smul, one_smul]; abel
  simp_rw [hstep, inner_add_right]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ k ∈ Finset.range m, ⟪G (k + 1) - G k, Δ⟫ = ⟪G m - G 0, Δ⟫ := by
    simp_rw [inner_sub_left]
    rw [Finset.sum_range_sub (fun k => ⟪G k, Δ⟫)]
  have h1' : ⟪G m - G 0, Δ⟫ ≤ 2 * L * ‖Δ‖ := by
    refine (real_inner_le_norm _ _).trans ?_
    have := norm_sub_le (G m) (G 0)
    have := hG m le_rfl
    have := hG 0 (Nat.zero_le m)
    nlinarith [norm_nonneg Δ]
  have h2 : ∀ k ∈ Finset.range m, ⟪G (k + 1) - G k, e (k + 1) - e k⟫ ≤ 4 * L * ε := by
    intro k hk
    have hk' : k + 1 ≤ m := Finset.mem_range.1 hk
    refine (real_inner_le_norm _ _).trans ?_
    have a1 := norm_sub_le (G (k + 1)) (G k)
    have a2 := norm_sub_le (e (k + 1)) (e k)
    have a3 := hG (k + 1) hk'
    have a4 := hG k (by omega)
    have a5 : ‖e (k + 1)‖ ≤ ε := hc (k + 1) hk'
    have a6 : ‖e k‖ ≤ ε := hc k (by omega)
    have hGn : ‖G (k + 1) - G k‖ ≤ 2 * L := by linarith
    have hen : ‖e (k + 1) - e k‖ ≤ 2 * ε := by linarith
    calc ‖G (k + 1) - G k‖ * ‖e (k + 1) - e k‖ ≤ (2 * L) * (2 * ε) :=
          mul_le_mul hGn hen (norm_nonneg _) (by linarith)
      _ = 4 * L * ε := by ring
  have h2' := Finset.sum_le_sum h2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2'
  rw [h1]
  linarith

end Link

/-! ### Bounds on subgradients -/

section Bounds

/-- A subgradient of `ψ` at `c` (relative to `A ⊇ closedBall c r`) is bounded by `2M/r` when
`|ψ| ≤ M` on `closedBall c r`. -/
theorem norm_le_of_subgradient_of_abs_le {A : Set E} {ψ : E → ℝ} {c g : E} {r M : ℝ} (hr : 0 < r)
    (hg : ∀ y ∈ A, ψ c + ⟪g, y - c⟫ ≤ ψ y) (hball : closedBall c r ⊆ A)
    (hM : ∀ y ∈ closedBall c r, |ψ y| ≤ M) : ‖g‖ ≤ 2 * M / r := by
  have hMc := hM c (mem_closedBall_self hr.le)
  rcases eq_or_ne g 0 with rfl | hg0
  · rw [norm_zero]
    have : 0 ≤ M := (abs_nonneg _).trans hMc
    positivity
  have hgn : 0 < ‖g‖ := norm_pos_iff.2 hg0
  set y := c + (r / ‖g‖) • g
  have hy : y ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr hgn), div_mul_cancel₀ _ hgn.ne']
  have h1 := hg y (hball hy)
  have e : ⟪g, y - c⟫ = r * ‖g‖ := by
    rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [e] at h1
  have hMy := hM y hy
  rw [abs_le] at hMc hMy
  rw [le_div_iff₀ hr]
  linarith

/-- Near a compact subset `K` of an open set on which `ψ` is continuous, subgradients of `ψ`
relative to the open set are uniformly bounded. -/
theorem exists_forall_norm_le_of_isCompact [ProperSpace E] {A : Set E} (hAo : IsOpen A)
    {ψ : E → ℝ} (hψ : ContinuousOn ψ A) {K : Set E} (hK : IsCompact K) (hKA : K ⊆ A) :
    ∃ ρ > 0, ∃ L : ℝ, ∀ c ∈ cthickening ρ K, ∀ g : E,
      (∀ y ∈ A, ψ c + ⟪g, y - c⟫ ≤ ψ y) → ‖g‖ ≤ L := by
  obtain ⟨δ, hδ, hδA⟩ := hK.exists_cthickening_subset_open hAo hKA
  obtain ⟨C, hC⟩ := (hK.cthickening (r := δ)).exists_bound_of_continuousOn (hψ.mono hδA)
  refine ⟨δ / 2, by positivity, 2 * C / (δ / 2), fun c hc g hg => ?_⟩
  have hball : closedBall c (δ / 2) ⊆ cthickening δ K := by
    refine (closedBall_subset_cthickening hc _).trans ?_
    have := cthickening_cthickening_subset (by positivity : (0 : ℝ) ≤ δ / 2)
      (by positivity : (0 : ℝ) ≤ δ / 2) K
    rwa [add_halves] at this
  exact norm_le_of_subgradient_of_abs_le (by positivity) hg (hball.trans hδA)
    fun y hy => hC y (hball hy)

end Bounds

/-! ### The chain estimate -/

section ChainEstimate

variable [FiniteDimensional ℝ E]

/-- **The chain estimate** (the core of Proposition 2.7 and Theorem 2.8, pp. 935–936). Let `ψ`
be continuous on an open convex set `A`, `Ã ⊆ A` dense in `A`, and `g z` a subgradient of `ψ`
at `z ∈ Ã` relative to `A` such that `(z, g z)` lies in the inner limit of the graphs of the
subdifferentials `∂ψₙ = subdiffOn (D n) (ψs n)`. Let `(uₙ, sₙ) → (x₀, t₀)` and
`(vₙ, rₙ) → (x, y)` be points of these graphs, `x₀, x ∈ A`, with `t₀`, `y` subgradients of `ψ`
at `x₀`, `x` relative to `A`. Then `ψₙ(vₙ) − ψₙ(uₙ) → ψ(x) − ψ(x₀)`. -/
theorem tendsto_sub_of_forall_mem_innerLimit {A : Set E} (hAo : IsOpen A) (hAc : Convex ℝ A)
    {ψ : E → ℝ} (hψ : ContinuousOn ψ A) {Ã : Set E} (hÃ : Ã ⊆ A) (hdense : A ⊆ closure Ã)
    {g : E → E} (hg : ∀ z ∈ Ã, ∀ y ∈ A, ψ z + ⟪g z, y - z⟫ ≤ ψ y)
    {D : ℕ → Set E} {ψs : ℕ → E → ℝ}
    (hin : ∀ z ∈ Ã, (z, g z) ∈ innerLimit (fun n => setGraph (subdiffOn (D n) (ψs n))))
    {x₀ x t₀ y : E} (hx₀ : x₀ ∈ A) (hx : x ∈ A)
    (ht₀ : ∀ w ∈ A, ψ x₀ + ⟪t₀, w - x₀⟫ ≤ ψ w) (hy : ∀ w ∈ A, ψ x + ⟪y, w - x⟫ ≤ ψ w)
    {u s v r : ℕ → E} (hus : ∀ᶠ n in atTop, s n ∈ subdiffOn (D n) (ψs n) (u n))
    (hu : Tendsto u atTop (𝓝 x₀)) (hs : Tendsto s atTop (𝓝 t₀))
    (hvr : ∀ᶠ n in atTop, r n ∈ subdiffOn (D n) (ψs n) (v n))
    (hv : Tendsto v atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 y)) :
    Tendsto (fun n => ψs n (v n) - ψs n (u n)) atTop (𝓝 (ψ x - ψ x₀)) := by
  classical
  set K := segment ℝ x₀ x with hKdef
  have hK : IsCompact K := by
    rw [hKdef, segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  have hKA : K ⊆ A := hAc.segment_subset hx₀ hx
  obtain ⟨ρ, hρ, L₀, hL₀⟩ := exists_forall_norm_le_of_isCompact hAo hψ hK hKA
  set L := |L₀| + 1 with hLdef
  have hLpos : 0 < L := by positivity
  have hL : ∀ c ∈ cthickening ρ K, ∀ g : E, (∀ y ∈ A, ψ c + ⟪g, y - c⟫ ≤ ψ y) → ‖g‖ ≤ L :=
    fun c hc g hg => (hL₀ c hc g hg).trans ((le_abs_self _).trans (by linarith))
  rw [Metric.tendsto_nhds]
  intro η hη
  -- the number of links
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * L * ‖x - x₀‖ / η)
  set m : ℕ := N + 1 with hmdef
  have hm0 : m ≠ 0 := Nat.succ_ne_zero N
  have hmpos : (0 : ℝ) < m := by positivity
  have hmη : 8 * L * ‖x - x₀‖ ≤ η * m := by
    rw [div_lt_iff₀ hη] at hN
    have : (N : ℝ) ≤ m := by simp [hmdef]
    nlinarith
  set ε := min ρ (η / (16 * L * m)) with hεdef
  have hε : 0 < ε := lt_min hρ (by positivity)
  have hερ : ε ≤ ρ := min_le_left _ _
  have hεη : 4 * L * ε * m ≤ η / 4 := by
    have : ε ≤ η / (16 * L * m) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  set Δ : E := ((m : ℝ)⁻¹) • (x - x₀) with hΔ
  have hΔn : 2 * L * ‖Δ‖ ≤ η / 4 := by
    rw [hΔ, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    rw [show 2 * L * ((m : ℝ)⁻¹ * ‖x - x₀‖) = 2 * L * ‖x - x₀‖ / m by field_simp]
    rw [div_le_iff₀ hmpos]
    nlinarith
  set b : ℕ → E := fun k => x₀ + (k : ℝ) • Δ with hb
  have hbK : ∀ k ≤ m, b k ∈ K := by
    intro k hk
    rw [hKdef, segment_eq_image']
    refine ⟨(k : ℝ) / m, ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one hmpos]; exact_mod_cast hk
    · simp only [hb, hΔ, smul_smul, div_eq_mul_inv]
  have hbm : b m = x := by
    simp only [hb, hΔ, smul_smul, mul_inv_cancel₀ hmpos.ne', one_smul, add_sub_cancel]
  have hb0 : b 0 = x₀ := by simp [hb]
  -- intermediate points of `Ã`
  have hpick : ∀ k ≤ m, ∃ z ∈ Ã, dist (b k) z < ε := fun k hk =>
    Metric.mem_closure_iff.1 (hdense (hKA (hbK k hk))) ε hε
  choose! z hzÃ hzd using hpick
  set c : ℕ → E := fun k => if k = 0 then x₀ else if k = m then x else z k with hc
  set G : ℕ → E := fun k => if k = 0 then t₀ else if k = m then y else g (z k) with hG
  have hcA : ∀ k ≤ m, c k ∈ A := by
    intro k hk
    by_cases h0 : k = 0
    · simp [hc, h0, hx₀]
    by_cases hm : k = m
    · simp [hc, hm, hx]
    simp only [hc, h0, hm, ↓reduceIte]
    exact hÃ (hzÃ k hk)
  have hcG : ∀ k ≤ m, ∀ w ∈ A, ψ (c k) + ⟪G k, w - c k⟫ ≤ ψ w := by
    intro k hk
    by_cases h0 : k = 0
    · simpa [hc, hG, h0] using ht₀
    by_cases hm : k = m
    · simpa [hc, hG, h0, hm] using hy
    simp only [hc, hG, h0, hm, ↓reduceIte]
    exact hg _ (hzÃ k hk)
  have hcb : ∀ k ≤ m, ‖c k - b k‖ ≤ ε := by
    intro k hk
    by_cases h0 : k = 0
    · simp [hc, h0, hb0, hε.le]
    by_cases hm : k = m
    · simp [hc, hm, hbm, hε.le]
    simp only [hc, h0, hm, ↓reduceIte]
    rw [← dist_eq_norm, dist_comm]
    exact (hzd k hk).le
  have hGL : ∀ k ≤ m, ‖G k‖ ≤ L := fun k hk =>
    hL (c k) (mem_cthickening_of_dist_le (c k) (b k) ρ K (hbK k hk)
      (by rw [dist_eq_norm]; exact (hcb k hk).trans hερ)) _ (hcG k hk)
  -- approximating sequences in the graphs
  have hseq : ∀ k, k ≠ 0 → k ≠ m → k ≤ m → ∃ p : ℕ → E × E,
      (∀ᶠ n in atTop, (p n).2 ∈ subdiffOn (D n) (ψs n) (p n).1) ∧
        Tendsto (fun n => (p n).1) atTop (𝓝 (z k)) ∧
        Tendsto (fun n => (p n).2) atTop (𝓝 (g (z k))) := by
    intro k _ _ hk
    obtain ⟨p, hp, hlim⟩ := hin (z k) (hzÃ k hk)
    exact ⟨p, hp, (continuous_fst.tendsto _).comp hlim, (continuous_snd.tendsto _).comp hlim⟩
  choose! q hqgr hq1 hq2 using hseq
  set P : ℕ → ℕ → E × E := fun k => if k = 0 then (fun n => (u n, s n))
    else if k = m then (fun n => (v n, r n)) else q k with hP
  have hPprop : ∀ k ≤ m, (∀ᶠ n in atTop, (P k n).2 ∈ subdiffOn (D n) (ψs n) (P k n).1) ∧
      Tendsto (fun n => (P k n).1) atTop (𝓝 (c k)) ∧
      Tendsto (fun n => (P k n).2) atTop (𝓝 (G k)) := by
    intro k hk
    by_cases h0 : k = 0
    · simp only [hP, hc, hG, h0, ↓reduceIte]
      exact ⟨hus, hu, hs⟩
    by_cases hm : k = m
    · simp only [hP, hc, hG, hm, ↓reduceIte, hm0]
      exact ⟨hvr, hv, hr⟩
    simp only [hP, hc, hG, h0, hm, ↓reduceIte]
    exact ⟨hqgr k h0 hm hk, hq1 k h0 hm hk, hq2 k h0 hm hk⟩
  -- every link, eventually
  have hlinks : ∀ᶠ n in atTop, ∀ k ∈ Finset.range m,
      ⟪G k, c (k + 1) - c k⟫ - η / (4 * m) ≤ ψs n (P (k + 1) n).1 - ψs n (P k n).1 ∧
        ψs n (P (k + 1) n).1 - ψs n (P k n).1 ≤ ⟪G (k + 1), c (k + 1) - c k⟫ + η / (4 * m) := by
    rw [eventually_all_finset]
    intro k hk
    have hk' : k + 1 ≤ m := Finset.mem_range.1 hk
    obtain ⟨a1, a2, a3⟩ := hPprop k (by omega)
    obtain ⟨b1, b2, b3⟩ := hPprop (k + 1) hk'
    exact eventually_le_sub_and_sub_le_of_subdiffOn a1 b1 a2 a3 b2 b3 (by positivity)
  filter_upwards [hlinks] with n hn
  have hψinc : ∀ k < m, ⟪G k, c (k + 1) - c k⟫ ≤ ψ (c (k + 1)) - ψ (c k) ∧
      ψ (c (k + 1)) - ψ (c k) ≤ ⟪G (k + 1), c (k + 1) - c k⟫ := by
    intro k hk
    have i1 := hcG k hk.le (c (k + 1)) (hcA (k + 1) hk)
    have i2 := hcG (k + 1) hk (c k) (hcA k hk.le)
    have e : ⟪G (k + 1), c k - c (k + 1)⟫ = -⟪G (k + 1), c (k + 1) - c k⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [e] at i2
    constructor <;> linarith
  have hchain := abs_sub_sub_le_sum_of_increments (a := fun k => ψs n (P k n).1)
    (b := fun k => ψ (c k)) (lo := fun k => ⟪G k, c (k + 1) - c k⟫)
    (hi := fun k => ⟪G (k + 1), c (k + 1) - c k⟫) (η := η / (4 * m)) (m := m)
    (fun k hk => hn k (Finset.mem_range.2 hk)) hψinc
  have hwidth := sum_inner_sub_le_of_near_progression (c := c) (G := G) (x₀ := x₀) (Δ := Δ)
    (m := m) (L := L) (ε := ε) hcb hGL
  simp_rw [← inner_sub_left] at hchain
  have hPm : P m = fun n => (v n, r n) := by simp [hP, hm0]
  have hP0 : P 0 = fun n => (u n, s n) := by simp [hP]
  have hcm : c m = x := by simp [hc, hm0]
  have hc0 : c 0 = x₀ := by simp [hc]
  simp only [hPm, hP0, hcm, hc0] at hchain
  have hmη' : (m : ℝ) * (η / (4 * m)) = η / 4 := by field_simp
  rw [hmη'] at hchain
  rw [Real.dist_eq]
  have : |ψs n (v n) - ψs n (u n) - (ψ x - ψ x₀)| ≤ 3 * η / 4 := by
    refine hchain.trans ?_
    linarith
  linarith

end ChainEstimate

/-! ### Convex hulls of moving points -/

section Hull

variable [FiniteDimensional ℝ E]

/-- If finitely many points `q i` surround `x` in the sense that every direction `w` has some
`q i` with `ρ ‖w‖ ≤ ⟪w, q i − x⟫`, then `x` is eventually in the convex hull of any points
`Qₙ i → q i`. -/
theorem eventually_mem_convexHull_range {ι : Type*} [Finite ι] {x : E} {ρ : ℝ} (hρ : 0 < ρ)
    {q : ι → E} (hq : ∀ w : E, ∃ i, ρ * ‖w‖ ≤ ⟪w, q i - x⟫) {Q : ℕ → ι → E}
    (hQ : ∀ i, Tendsto (fun n => Q n i) atTop (𝓝 (q i))) :
    ∀ᶠ n in atTop, x ∈ convexHull ℝ (range (Q n)) := by
  have hev : ∀ᶠ n in atTop, ∀ i, dist (Q n i) (q i) < ρ :=
    eventually_all.2 fun i => (hQ i) (ball_mem_nhds _ hρ)
  filter_upwards [hev] with n hn
  by_contra hx
  obtain ⟨f, a, hfx, hfb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((Set.finite_range (Q n)).isCompact_convexHull (𝕜 := ℝ)).isClosed hx
  set w := (InnerProductSpace.toDual ℝ E).symm f
  have hfw : ∀ z, f z = ⟪w, z⟫ := fun z => InnerProductSpace.toDual_symm_apply.symm
  obtain ⟨i, hi⟩ := hq (-w)
  have h1 := hfb (Q n i) (subset_convexHull ℝ _ (mem_range_self i))
  rw [norm_neg, inner_neg_left, inner_sub_right, ← hfw, ← hfw] at hi
  have h2 : f (Q n i) - f (q i) ≤ ‖w‖ * ‖Q n i - q i‖ := by
    rw [hfw, hfw, ← inner_sub_right]
    exact real_inner_le_norm _ _
  have h3 : ‖Q n i - q i‖ ≤ ρ := by rw [← dist_eq_norm]; exact (hn i).le
  have h4 : ‖w‖ * ‖Q n i - q i‖ ≤ ‖w‖ * ρ := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  linarith

/-- Finitely many points of a set dense near `x` surround `x`: for `δ > 0` with
`closedBall x δ ⊆ closure Ã` there is a finite `t ⊆ Ã ∩ ball x δ` such that every direction `w`
has some `q ∈ t` with `δ/8 · ‖w‖ ≤ ⟪w, q − x⟫`. -/
theorem exists_finset_forall_inner_ge {Ã : Set E} {x : E} {δ : ℝ} (hδ : 0 < δ)
    (hdense : closedBall x δ ⊆ closure Ã) :
    ∃ t : Finset E, (∀ q ∈ t, q ∈ Ã ∧ dist q x < δ) ∧
      ∀ w : E, ∃ q ∈ t, δ / 8 * ‖w‖ ≤ ⟪w, q - x⟫ := by
  classical
  obtain ⟨t₀, ht₀s, ht₀f, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_sphere (0 : E) 1) (by norm_num : (0 : ℝ) < 1 / 2)
  have hpick : ∀ u ∈ sphere (0 : E) 1, ∃ q ∈ Ã, dist (x + (δ / 2) • u) q < δ / 8 := by
    intro u hu
    refine Metric.mem_closure_iff.1 (hdense ?_) (δ / 8) (by positivity)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), mem_sphere_zero_iff_norm.1 hu]
    linarith
  choose! q hqÃ hqd using hpick
  obtain ⟨q₀, hq₀Ã, hq₀d⟩ :=
    Metric.mem_closure_iff.1 (hdense (mem_closedBall_self hδ.le)) (δ / 8) (by positivity)
  refine ⟨insert q₀ (ht₀f.toFinset.image q), ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | ⟨u, hu, rfl⟩
    · exact ⟨hq₀Ã, by rw [dist_comm]; linarith⟩
    · rw [Set.Finite.mem_toFinset] at hu
      refine ⟨hqÃ u (ht₀s hu), ?_⟩
      have h1 := hqd u (ht₀s hu)
      have h2 : dist (x + (δ / 2) • u) x = δ / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity), mem_sphere_zero_iff_norm.1 (ht₀s hu), mul_one]
      calc dist (q u) x ≤ dist (q u) (x + (δ / 2) • u) + dist (x + (δ / 2) • u) x :=
            dist_triangle _ _ _
        _ < δ / 8 + δ / 2 := by rw [dist_comm] at h1; linarith
        _ < δ := by linarith
  · intro w
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨q₀, Finset.mem_insert_self _ _, by simp⟩
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    set u₀ := ‖w‖⁻¹ • w with hu₀
    have hu₀s : u₀ ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, hu₀, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hwn, inv_mul_cancel₀ hwn.ne']
    obtain ⟨u, hu, hdu⟩ := mem_iUnion₂.1 (hcover hu₀s)
    refine ⟨q u, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      ((Set.Finite.mem_toFinset _).2 hu)), ?_⟩
    have hus := ht₀s hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hus
    have hu₀1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.1 hu₀s
    have hdu' : ‖u₀ - u‖ < 1 / 2 := by rw [← dist_eq_norm]; exact hdu
    have hw' : w = ‖w‖ • u₀ := by
      rw [hu₀, smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
    -- `⟪u₀, u⟫ ≥ 1/2`
    have hinn : 1 / 2 ≤ ⟪u₀, u⟫ := by
      have e : ⟪u₀, u⟫ = ⟪u₀, u₀⟫ - ⟪u₀, u₀ - u⟫ := by rw [inner_sub_right]; ring
      have h1 : ⟪u₀, u₀ - u⟫ ≤ ‖u₀‖ * ‖u₀ - u‖ := real_inner_le_norm _ _
      rw [e, real_inner_self_eq_norm_sq, hu₀1]
      rw [hu₀1] at h1
      linarith
    have hsplit : ⟪w, q u - x⟫ =
        (δ / 2) * ⟪w, u⟫ + ⟪w, q u - (x + (δ / 2) • u)⟫ := by
      rw [← inner_smul_right, ← inner_add_right]
      congr 1
      abel
    have hwu : ⟪w, u⟫ = ‖w‖ * ⟪u₀, u⟫ := by
      conv_lhs => rw [hw']
      rw [inner_smul_left]
      simp
    have herr : -(‖w‖ * (δ / 8)) ≤ ⟪w, q u - (x + (δ / 2) • u)⟫ := by
      have h1 := abs_real_inner_le_norm w (q u - (x + (δ / 2) • u))
      have h2 : ‖q u - (x + (δ / 2) • u)‖ ≤ δ / 8 := by
        rw [← dist_eq_norm, dist_comm]; exact (hqd u hus).le
      have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg w)
      linarith [neg_abs_le ⟪w, q u - (x + (δ / 2) • u)⟫]
    rw [hsplit, hwu]
    have h5 := mul_le_mul_of_nonneg_left hinn (by positivity : (0 : ℝ) ≤ δ / 2 * ‖w‖)
    nlinarith

end Hull

/-! ### Theorem 2.8: deterministic core -/

section Core

variable [FiniteDimensional ℝ E]

/-- **Theorem 2.8, deterministic core** (p. 935). Let `ψ` be continuous on an open convex set
`A`, and let a dense subset `Ã ⊆ A` carry subgradients `g z` of `ψ` relative to `A` such that
every `(z, g z)`, `z ∈ Ã`, is in the inner limit of the graphs of `∂ψₙ = subdiffOn (D n) (ψs n)`,
with `ψₙ` convex on `Dₙ`. Then there are constants `aₙ` such that every `x ∈ A` eventually lies
in `Dₙ` and `ψₙ(x) − aₙ → ψ(x)`. -/
theorem exists_tendsto_sub_of_forall_mem_innerLimit {A : Set E} (hAo : IsOpen A)
    (hAc : Convex ℝ A) {ψ : E → ℝ} (hψ : ContinuousOn ψ A) {Ã : Set E} (hÃ : Ã ⊆ A)
    (hdense : A ⊆ closure Ã) {g : E → E} (hg : ∀ z ∈ Ã, ∀ y ∈ A, ψ z + ⟪g z, y - z⟫ ≤ ψ y)
    {D : ℕ → Set E} {ψs : ℕ → E → ℝ} (hconv : ∀ n, ConvexOn ℝ (D n) (ψs n))
    (hin : ∀ z ∈ Ã, (z, g z) ∈ innerLimit (fun n => setGraph (subdiffOn (D n) (ψs n)))) :
    ∃ a : ℕ → ℝ, ∀ x ∈ A, (∀ᶠ n in atTop, x ∈ D n) ∧
      Tendsto (fun n => ψs n x - a n) atTop (𝓝 (ψ x)) := by
  classical
  rcases Ã.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · refine ⟨0, fun x hx => ?_⟩
    have := hdense hx
    rw [hempty, closure_empty] at this
    exact this.elim
  have hseq : ∀ z ∈ Ã, ∃ p : ℕ → E × E,
      (∀ᶠ n in atTop, (p n).2 ∈ subdiffOn (D n) (ψs n) (p n).1) ∧
        Tendsto (fun n => (p n).1) atTop (𝓝 z) ∧ Tendsto (fun n => (p n).2) atTop (𝓝 (g z)) := by
    intro z hz
    obtain ⟨p, hp, hlim⟩ := hin z hz
    exact ⟨p, hp, (continuous_fst.tendsto _).comp hlim, (continuous_snd.tendsto _).comp hlim⟩
  choose! p hpgr hp1 hp2 using hseq
  set a : ℕ → ℝ := fun n => ψs n (p x₀ n).1 - ψ x₀ with ha
  refine ⟨a, fun x hx => ?_⟩
  -- convergence along the approximating sequences
  have hconvz : ∀ z ∈ Ã, Tendsto (fun n => ψs n (p z n).1 - a n) atTop (𝓝 (ψ z)) := by
    intro z hz
    have h := tendsto_sub_of_forall_mem_innerLimit hAo hAc hψ hÃ hdense hg hin (hÃ hx₀)
      (hÃ hz) (hg x₀ hx₀) (hg z hz) (hpgr x₀ hx₀) (hp1 x₀ hx₀) (hp2 x₀ hx₀) (hpgr z hz)
      (hp1 z hz) (hp2 z hz)
    convert h.add_const (ψ x₀) using 1
    · funext n; simp only [ha]; ring
    · rw [sub_add_cancel]
  -- local bounds near `x`
  obtain ⟨r, hr, hrA⟩ : ∃ r > 0, closedBall x (2 * r) ⊆ A := by
    obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 hAo x hx
    exact ⟨ε / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hεA⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (2 * r)).exists_bound_of_continuousOn
    (hψ.mono hrA)
  have hgb : ∀ z ∈ Ã, dist z x ≤ r → ‖g z‖ ≤ 2 * M / r := by
    intro z hz hzx
    have hball : closedBall z r ⊆ closedBall x (2 * r) := by
      intro w hw
      rw [mem_closedBall] at hw ⊢
      linarith [dist_triangle w z x]
    exact norm_le_of_subgradient_of_abs_le hr (hg z hz) (hball.trans hrA)
      fun w hw => by simpa using hM w (hball hw)
  have hcont : ContinuousAt ψ x := hψ.continuousAt (hAo.mem_nhds hx)
  -- the hull argument: for small `δ`, `x` is eventually a convex combination of graph points
  have hhull : ∀ δ, 0 < δ → δ ≤ r → ∃ t : Finset E, (∀ q ∈ t, q ∈ Ã ∧ dist q x < δ) ∧
      ∀ᶠ n in atTop, x ∈ D n ∧ ∃ q ∈ t, ψs n x ≤ ψs n (p q n).1 := by
    intro δ hδ hδr
    obtain ⟨t, ht, hdir⟩ := exists_finset_forall_inner_ge (Ã := Ã) (x := x) hδ
      ((closedBall_subset_closedBall (by linarith)).trans (hrA.trans hdense))
    refine ⟨t, ht, ?_⟩
    have hmem := eventually_mem_convexHull_range (ι := t) (x := x) (ρ := δ / 8)
      (by positivity) (q := fun i => (i : E))
      (fun w => by obtain ⟨q, hq, h⟩ := hdir w; exact ⟨⟨q, hq⟩, h⟩)
      (Q := fun n i => (p i n).1) (fun i => hp1 i (ht i i.2).1)
    have hgr : ∀ᶠ n in atTop, ∀ i : t, (p i n).2 ∈ subdiffOn (D n) (ψs n) (p i n).1 :=
      eventually_all.2 fun i => hpgr i (ht i i.2).1
    filter_upwards [hmem, hgr] with n hn hgrn
    have hsub : range (fun i : t => (p i n).1) ⊆ D n := by
      rintro _ ⟨i, rfl⟩
      exact (hgrn i).1
    have hxD : x ∈ D n := convexHull_min hsub (hconv n).1 hn
    obtain ⟨_, ⟨i, rfl⟩, hle⟩ := (hconv n).exists_ge_of_mem_convexHull hsub hn
    exact ⟨hxD, i, i.2, hle⟩
  obtain ⟨t₀, -, ht₀⟩ := hhull r hr le_rfl
  have hxD : ∀ᶠ n in atTop, x ∈ D n := ht₀.mono fun n h => h.1
  refine ⟨hxD, tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · -- lower bound
    set η := (ψ x - c) / 4 with hη
    have hηpos : 0 < η := by rw [hη]; linarith
    obtain ⟨δ, hδ, hδψ⟩ := Metric.continuousAt_iff.1 hcont η hηpos
    set δ' := min r (min δ (η / (2 * M / r + 1))) with hδ'
    have hMr : 0 ≤ 2 * M / r := by
      have := hM x (mem_closedBall_self (by linarith))
      have : 0 ≤ M := (norm_nonneg _).trans this
      positivity
    have hδ'pos : 0 < δ' := lt_min hr (lt_min hδ (by positivity))
    obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.1 (hdense hx) δ' hδ'pos
    rw [dist_comm] at hzx
    have hzr : dist z x ≤ r := hzx.le.trans (min_le_left _ _)
    have hzδ : dist z x < δ := hzx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hψz : |ψ z - ψ x| < η := by
      have := hδψ hzδ
      rwa [Real.dist_eq] at this
    have hgz : |⟪g z, x - z⟫| ≤ η := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h1 := hgb z hz hzr
      have h2 : ‖x - z‖ ≤ η / (2 * M / r + 1) := by
        rw [← dist_eq_norm, dist_comm]
        exact hzx.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc ‖g z‖ * ‖x - z‖ ≤ (2 * M / r + 1) * (η / (2 * M / r + 1)) :=
            mul_le_mul (by linarith) h2 (norm_nonneg _) (by positivity)
        _ = η := by rw [mul_comm]; exact div_mul_cancel₀ η (by positivity)
    have hlin : Tendsto (fun n => ⟪(p z n).2, x - (p z n).1⟫) atTop (𝓝 ⟪g z, x - z⟫) :=
      (hp2 z hz).inner (tendsto_const_nhds.sub (hp1 z hz))
    filter_upwards [hxD, hpgr z hz, (tendsto_order.1 (hconvz z hz)).1 _
      (show ψ z - η < ψ z by linarith), (tendsto_order.1 hlin).1 _
      (show ⟪g z, x - z⟫ - η < ⟪g z, x - z⟫ by linarith)] with n hn1 hn2 hn3 hn4
    have := hn2.2 x hn1
    rw [abs_lt] at hψz
    rw [abs_le] at hgz
    linarith
  · -- upper bound
    set η := (c - ψ x) / 2 with hη
    have hηpos : 0 < η := by rw [hη]; linarith
    obtain ⟨δ, hδ, hδψ⟩ := Metric.continuousAt_iff.1 hcont η hηpos
    obtain ⟨t, ht, hev⟩ := hhull (min δ r) (lt_min hδ hr) (min_le_right _ _)
    have hconvt : ∀ᶠ n in atTop, ∀ q ∈ t, ψs n (p q n).1 - a n < ψ q + η :=
      (eventually_all_finset t).2 fun q hq =>
        (tendsto_order.1 (hconvz q (ht q hq).1)).2 _ (by linarith)
    filter_upwards [hev, hconvt] with n hn1 hn2
    obtain ⟨-, q, hq, hle⟩ := hn1
    have h1 := hn2 q hq
    have h2 : |ψ q - ψ x| < η := by
      have := hδψ ((ht q hq).2.trans_le (min_le_left _ _))
      rwa [Real.dist_eq] at this
    rw [abs_lt] at h2
    linarith

omit [FiniteDimensional ℝ E] in
/-- Adding a constant does not change the subdifferential: `∂(‖·‖²/2 + c)(x) = {x}`. -/
theorem subdiffOn_univ_halfSqNorm_add (c : ℝ) (x : E) :
    subdiffOn univ (fun x : E => ‖x‖ ^ 2 / 2 + c) x = {x} := by
  rw [← subdiffOn_univ_halfSqNorm x]
  ext s
  simp only [mem_subdiffOn]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, fun z hz => by linarith [h2 z hz]⟩

/-- Non-vacuity of the deterministic core of Theorem 2.8: for `ψₙ(x) = ‖x‖²/2 + n` on `E` and
`ψ = ‖·‖²/2`, every `(z, z)` is in the inner limit of the graphs of `∂ψₙ = {x ↦ {x}}`; the
theorem gives constants `aₙ` (necessarily `n + O(1)`) with `ψₙ − aₙ → ψ`. -/
theorem exists_tendsto_sub_halfSqNorm_add_nat :
    ∃ a : ℕ → ℝ, ∀ x : E, Tendsto (fun n => (‖x‖ ^ 2 / 2 + n) - a n) atTop
      (𝓝 (‖x‖ ^ 2 / 2)) := by
  have hsub : ∀ (n : ℕ) (x : E), subdiffOn univ (fun x : E => ‖x‖ ^ 2 / 2 + n) x = {x} :=
    fun n x => subdiffOn_univ_halfSqNorm_add _ x
  obtain ⟨a, ha⟩ := exists_tendsto_sub_of_forall_mem_innerLimit (A := univ) isOpen_univ
    convex_univ (ψ := fun x : E => ‖x‖ ^ 2 / 2) (by fun_prop) (Ã := univ) subset_rfl
    (by simp) (g := id)
    (fun z _ y _ => by
      have := (subdiffOn_univ_halfSqNorm (E := E) z).symm ▸ mem_singleton z
      exact this.2 y (mem_univ _))
    (D := fun _ => univ) (ψs := fun n x => ‖x‖ ^ 2 / 2 + n)
    (fun n => (convexOn_halfSqNorm univ convex_univ).add_const _)
    (fun z _ => ⟨fun _ => (z, z), Eventually.of_forall fun n => by
      show z ∈ subdiffOn univ (fun x : E => ‖x‖ ^ 2 / 2 + n) z
      rw [hsub]; rfl, tendsto_const_nhds⟩)
  exact ⟨a, fun x => (ha x (mem_univ x)).2⟩

end Core

/-! ### Proposition 2.7 -/

section Proposition

variable [FiniteDimensional ℝ E]

/-- At a point of differentiability, the gradient of a convex function is a subgradient relative
to its domain. -/
theorem le_of_convexOn_of_differentiableAt {D : Set E} {ψ : E → ℝ} (hψ : ConvexOn ℝ D ψ)
    {z : E} (hz : z ∈ D) (hd : DifferentiableAt ℝ ψ z) :
    ∀ y ∈ D, ψ z + ⟪gradient ψ z, y - z⟫ ≤ ψ y := by
  intro y hy
  have := isSubgradientOn_fderiv_of_convexOn hψ hz hd y hy
  simpa [gradient, InnerProductSpace.toDual_symm_apply] using this

/-- Points of differentiability of a convex function on an open set are dense in it
(Rademacher's theorem for convex functions). -/
theorem subset_closure_setOf_differentiableAt {A : Set E} (hAo : IsOpen A) {ψ : E → ℝ}
    (hψ : ConvexOn ℝ A ψ) : A ⊆ closure {z | z ∈ A ∧ DifferentiableAt ℝ ψ z} := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hU : IsOpen (ball x ε ∩ A) := isOpen_ball.inter hAo
  have hpos : (Measure.addHaar : Measure E) (ball x ε ∩ A) ≠ 0 :=
    (hU.measure_pos _ ⟨x, mem_ball_self hε, hx⟩).ne'
  obtain ⟨z, hz, hzd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae (ae_differentiableAt_of_convexOn Measure.addHaar hAo hψ))
  exact ⟨z, ⟨hz.2, hzd hz.2⟩, by rw [dist_comm]; exact hz.1⟩

/-- **Proposition 2.7** (p. 935), inner-limit form: let `ψ` be convex on its domain `D`, and let
the graph of `∂ψ` lie in the inner limit of the graphs of `∂ψₙ`. If `(uₙ, sₙ) → (x₀, t₀)` and
`(vₙ, rₙ) → (x, y)` are points of the graphs of `∂ψₙ` with `t₀ ∈ ∂ψ(x₀)`, `y ∈ ∂ψ(x)`, `x₀` and
`x` in the interior of `D`, and `ψₙ(uₙ) → ψ(x₀)`, then `ψₙ(vₙ) → ψ(x)`. -/
theorem tendsto_of_subset_innerLimit_subdiffOn {D : Set E} {ψ : E → ℝ} (hψ : ConvexOn ℝ D ψ)
    {Ds : ℕ → Set E} {ψs : ℕ → E → ℝ}
    (hgr : setGraph (subdiffOn D ψ) ⊆ innerLimit (fun n => setGraph (subdiffOn (Ds n) (ψs n))))
    {x₀ x t₀ y : E} (hx₀ : x₀ ∈ interior D) (hx : x ∈ interior D)
    (ht₀ : t₀ ∈ subdiffOn D ψ x₀) (hy : y ∈ subdiffOn D ψ x)
    {u s v r : ℕ → E} (hus : ∀ᶠ n in atTop, s n ∈ subdiffOn (Ds n) (ψs n) (u n))
    (hu : Tendsto u atTop (𝓝 x₀)) (hs : Tendsto s atTop (𝓝 t₀))
    (hval : Tendsto (fun n => ψs n (u n)) atTop (𝓝 (ψ x₀)))
    (hvr : ∀ᶠ n in atTop, r n ∈ subdiffOn (Ds n) (ψs n) (v n))
    (hv : Tendsto v atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 y)) :
    Tendsto (fun n => ψs n (v n)) atTop (𝓝 (ψ x)) := by
  set A := interior D
  have hAo : IsOpen A := isOpen_interior
  have hAc : Convex ℝ A := hψ.1.interior
  have hψA : ConvexOn ℝ A ψ := hψ.subset interior_subset hAc
  have hrel : ∀ {c t : E}, t ∈ subdiffOn D ψ c → ∀ w ∈ A, ψ c + ⟪t, w - c⟫ ≤ ψ w :=
    fun ht w hw => ht.2 w (interior_subset hw)
  have h := tendsto_sub_of_forall_mem_innerLimit hAo hAc (hψA.continuousOn hAo)
    (Ã := {z | z ∈ A ∧ DifferentiableAt ℝ ψ z}) (fun z hz => hz.1)
    (subset_closure_setOf_differentiableAt hAo hψA) (g := gradient ψ)
    (fun z hz w hw => le_of_convexOn_of_differentiableAt hψA hz.1 hz.2 w hw)
    (fun z hz => hgr (show gradient ψ z ∈ subdiffOn D ψ z from
      ⟨interior_subset hz.1, le_of_convexOn_of_differentiableAt hψ (interior_subset hz.1) hz.2⟩))
    hx₀ hx (hrel ht₀) (hrel hy) hus hu hs hvr hv hr
  convert h.add hval using 1
  · funext n; ring
  · rw [sub_add_cancel]

/-- **Proposition 2.7** (p. 935): if `∂ψₙ → ∂ψ` graphically, `ψ` is convex on its domain `D`,
`(uₙ, sₙ) → (x₀, t₀)` with `sₙ ∈ ∂ψₙ(uₙ)`, `t₀ ∈ ∂ψ(x₀)` and `ψₙ(uₙ) → ψ(x₀)`, then for `x`
with `vₙ → x` and `rₙ ∈ ∂ψₙ(vₙ)` converging to some `y` (the paper: `lim inf ∂ψₙ(x̃ₙ) ≠ ∅`),
`ψₙ(vₙ) → ψ(x)`. Here `x₀` and `x` are in the interior of `D` (the paper: `ψ` finite at `x`);
lower semicontinuity of `ψ` and `ψₙ` and convexity of `ψₙ` are not used. -/
theorem tendsto_of_graphConverges_subdiffOn {D : Set E} {ψ : E → ℝ} (hψ : ConvexOn ℝ D ψ)
    {Ds : ℕ → Set E} {ψs : ℕ → E → ℝ}
    (hgr : GraphConverges (fun n => subdiffOn (Ds n) (ψs n)) (subdiffOn D ψ))
    {x₀ x t₀ y : E} (hx₀ : x₀ ∈ interior D) (hx : x ∈ interior D)
    (ht₀ : t₀ ∈ subdiffOn D ψ x₀)
    {u s v r : ℕ → E} (hus : ∀ᶠ n in atTop, s n ∈ subdiffOn (Ds n) (ψs n) (u n))
    (hu : Tendsto u atTop (𝓝 x₀)) (hs : Tendsto s atTop (𝓝 t₀))
    (hval : Tendsto (fun n => ψs n (u n)) atTop (𝓝 (ψ x₀)))
    (hvr : ∀ᶠ n in atTop, r n ∈ subdiffOn (Ds n) (ψs n) (v n))
    (hv : Tendsto v atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 y)) :
    Tendsto (fun n => ψs n (v n)) atTop (𝓝 (ψ x)) := by
  have hy : (x, y) ∈ setGraph (subdiffOn D ψ) := by
    rw [← hgr.1]
    exact innerLimit_subset_outerLimit _ ⟨fun n => (v n, r n), hvr, hv.prodMk_nhds hr⟩
  exact tendsto_of_subset_innerLimit_subdiffOn hψ hgr.2.symm.subset hx₀ hx ht₀ hy hus hu hs
    hval hvr hv hr

/-- Non-vacuity of Proposition 2.7 (`tendsto_of_graphConverges_subdiffOn`): for
`ψₙ = ψ = ‖·‖²/2` on `E`, the subdifferentials `x ↦ {x}` converge graphically (constant
sequence), the anchor `(0, 0)` and the target `(x, x)` are graph points, and the conclusion is
`ψₙ(x) → ψ(x)`. -/
theorem tendsto_of_graphConverges_subdiffOn_halfSqNorm (x : E) :
    Tendsto (fun _ : ℕ => ‖x‖ ^ 2 / 2) atTop (𝓝 (‖x‖ ^ 2 / 2)) := by
  have hgr : setGraph (subdiffOn (univ : Set E) (fun x => ‖x‖ ^ 2 / 2)) = {p | p.2 = p.1} := by
    ext p
    simp [subdiffOn_univ_halfSqNorm]
  have hconv : GraphConverges (fun _ : ℕ => subdiffOn (univ : Set E) (fun x => ‖x‖ ^ 2 / 2))
      (subdiffOn univ (fun x => ‖x‖ ^ 2 / 2)) := by
    show IsPKLimit (fun _ => setGraph (subdiffOn (univ : Set E) (fun x => ‖x‖ ^ 2 / 2)))
      (setGraph (subdiffOn (univ : Set E) (fun x => ‖x‖ ^ 2 / 2)))
    rw [hgr]
    exact isPKLimit_const (isClosed_eq continuous_snd continuous_fst)
  have hmem : ∀ z : E, z ∈ subdiffOn (univ : Set E) (fun x => ‖x‖ ^ 2 / 2) z := fun z => by
    rw [subdiffOn_univ_halfSqNorm]; rfl
  exact tendsto_of_graphConverges_subdiffOn (ψ := fun x : E => ‖x‖ ^ 2 / 2)
    (convexOn_halfSqNorm univ convex_univ) hconv (x₀ := 0) (x := x) (t₀ := 0) (y := x)
    (by simp) (by simp) (hmem 0) (u := fun _ => 0) (s := fun _ => 0)
    (Eventually.of_forall fun _ => hmem 0) tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds (v := fun _ => x) (r := fun _ => x)
    (Eventually.of_forall fun _ => hmem x) tendsto_const_nhds tendsto_const_nhds

end Proposition

/-! ### Theorem 2.8 -/

section Plans

variable [FiniteDimensional ℝ E]

/-- The gradient of a convex function is continuous on its set of points of differentiability
(Rockafellar (1970), *Convex Analysis*, Theorem 25.5; used on p. 935). -/
theorem exists_forall_dist_gradient_lt {A : Set E} (hAo : IsOpen A) {ψ : E → ℝ}
    (hψ : ConvexOn ℝ A ψ) {z : E} (hz : z ∈ A) (hd : DifferentiableAt ℝ ψ z) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ w ∈ A, dist w z < δ → DifferentiableAt ℝ ψ w →
      dist (gradient ψ w) (gradient ψ z) < ε := by
  by_contra hcon
  push Not at hcon
  have hψc : ContinuousOn ψ A := hψ.continuousOn hAo
  obtain ⟨r, hr, hrA⟩ : ∃ r > 0, closedBall z (2 * r) ⊆ A := by
    obtain ⟨ε', hε', hεA⟩ := Metric.isOpen_iff.1 hAo z hz
    exact ⟨ε' / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hεA⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall z (2 * r)).exists_bound_of_continuousOn
    (hψc.mono hrA)
  have hk : ∀ k : ℕ, ∃ w ∈ A, dist w z < min r (1 / ((k : ℝ) + 1)) ∧
      DifferentiableAt ℝ ψ w ∧ ε ≤ dist (gradient ψ w) (gradient ψ z) := fun k =>
    hcon _ (lt_min hr (by positivity))
  choose w hwA hwd hwdiff hwε using hk
  have hgb : ∀ k, gradient ψ (w k) ∈ closedBall (0 : E) (2 * M / r) := by
    intro k
    have hball : closedBall (w k) r ⊆ closedBall z (2 * r) := by
      intro v hv
      rw [mem_closedBall] at hv ⊢
      linarith [dist_triangle v (w k) z, (hwd k).trans_le (min_le_left _ _)]
    rw [mem_closedBall_zero_iff]
    exact norm_le_of_subgradient_of_abs_le hr
      (le_of_convexOn_of_differentiableAt hψ (hwA k) (hwdiff k)) (hball.trans hrA)
      fun v hv => by simpa using hM v (hball hv)
  obtain ⟨G, -, φ, hφ, hG⟩ := tendsto_subseq_of_bounded isBounded_closedBall hgb
  have hwz : Tendsto w atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ((hwd k).trans_le
      (min_le_right _ _)).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hwzφ := hwz.comp hφ.tendsto_atTop
  have hψw : Tendsto (fun k => ψ (w (φ k))) atTop (𝓝 (ψ z)) :=
    ((hψc.continuousAt (hAo.mem_nhds hz)).tendsto).comp hwzφ
  -- the limit `G` is a subgradient at `z`
  have hsub : ∀ y ∈ A, ψ z + ⟪G, y - z⟫ ≤ ψ y := by
    intro y hy
    have hlim : Tendsto (fun k => ψ (w (φ k)) + ⟪gradient ψ (w (φ k)), y - w (φ k)⟫) atTop
        (𝓝 (ψ z + ⟪G, y - z⟫)) := hψw.add (hG.inner (tendsto_const_nhds.sub hwzφ))
    exact le_of_tendsto' hlim fun k =>
      le_of_convexOn_of_differentiableAt hψ (hwA (φ k)) (hwdiff (φ k)) y hy
  have hGz : gradient ψ z = G := by
    have hf := fderiv_eq_of_isSubgradientOn (hAo.mem_nhds hz) hd (p := innerSL ℝ G)
      (fun y hy => by simpa using hsub y hy)
    refine ext_inner_right ℝ fun v => ?_
    simp [gradient, InnerProductSpace.toDual_symm_apply, hf]
  have hlim' : Tendsto (fun k => dist (gradient ψ (w (φ k))) (gradient ψ z)) atTop (𝓝 0) := by
    rw [hGz]
    exact (tendsto_iff_dist_tendsto_zero).1 hG
  obtain ⟨k, hk⟩ := (hlim'.eventually (gt_mem_nhds hε)).exists
  exact (hwε (φ k)).not_gt hk

variable [MeasurableSpace E] [BorelSpace E]

/-- Under (3) and `π = (Id, ∇ψ)_# Q`, every point `(z, ∇ψ(z))` with `z` in the interior of `S`
and `ψ` differentiable at `z` is in the inner limit of the graphs of `∂ψₙ`, when optimal plans
`πₙ` concentrated on these graphs converge weakly to `π` (the first part of the proof of
Theorem 2.8, pp. 935–936). -/
theorem mem_innerLimit_of_tendsto_plan (μ : Measure E) [μ.IsAddHaarMeasure] {Q : Measure E}
    {S : Set E} (hQ : PosDensityOnConvex μ Q S) {ψ : E → ℝ} (hψ : ConvexOn ℝ (interior S) ψ)
    {π : ProbabilityMeasure (E × E)} {πs : ℕ → ProbabilityMeasure (E × E)}
    (hlim : Tendsto πs atTop (𝓝 π)) (hfst : (π : Measure (E × E)).map Prod.fst = Q)
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {D : ℕ → Set E} {ψs : ℕ → E → ℝ}
    (hπs : ∀ n, ∀ᵐ p ∂(πs n : Measure (E × E)), p.2 ∈ subdiffOn (D n) (ψs n) p.1)
    {z : E} (hz : z ∈ interior S) (hd : DifferentiableAt ℝ ψ z) :
    (z, gradient ψ z) ∈ innerLimit (fun n => setGraph (subdiffOn (D n) (ψs n))) := by
  rw [mem_innerLimit_iff]
  intro V hV
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨δ, hδ, hδg⟩ := exists_forall_dist_gradient_lt isOpen_interior hψ hz hd hε
  set δ' := min δ ε with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ hε
  set O : Set (E × E) := ball z δ' ×ˢ ball (gradient ψ z) ε with hO
  have hOo : IsOpen O := isOpen_ball.prod isOpen_ball
  have hOV : O ⊆ V := by
    intro p hp
    apply hεV
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.1 hp.1).trans_le (min_le_right _ _), hp.2⟩
  -- `π(O) > 0`
  have hQae : ∀ᵐ x ∂Q, x ∈ interior S ∧ DifferentiableAt ℝ ψ x := by
    have h1 : ∀ᵐ x ∂Q, x ∈ interior S := by
      rw [ae_iff]
      exact hQ.measure_compl_interior
    have h2 := hQ.absolutelyContinuous.ae_le
      (ae_differentiableAt_of_convexOn μ isOpen_interior hψ)
    filter_upwards [h1, h2] with x hx1 hx2 using ⟨hx1, hx2 hx1⟩
  have hπae : ∀ᵐ p ∂(π : Measure (E × E)), p.1 ∈ interior S ∧ DifferentiableAt ℝ ψ p.1 := by
    rw [← hfst] at hQae
    exact ae_of_ae_map measurable_fst.aemeasurable hQae
  have hsubO : ∀ᵐ p ∂(π : Measure (E × E)), p ∈ Prod.fst ⁻¹' ball z δ' → p ∈ O := by
    filter_upwards [hπae, hgrad] with p hp1 hp2 hpb
    refine ⟨hpb, ?_⟩
    rw [mem_ball, hp2]
    exact hδg p.1 hp1.1 ((mem_ball.1 hpb).trans_le (min_le_left _ _)) hp1.2
  have hpos : 0 < (π : Measure (E × E)) O := by
    have h1 : (π : Measure (E × E)) (Prod.fst ⁻¹' ball z δ') ≤ (π : Measure (E × E)) O :=
      measure_mono_ae hsubO
    have h2 : (π : Measure (E × E)) (Prod.fst ⁻¹' ball z δ') = Q (ball z δ') := by
      rw [← hfst, Measure.map_apply measurable_fst measurableSet_ball]
    have h3 : 0 < Q (ball z δ' ∩ interior S) :=
      hQ.pos_of_isOpen (isOpen_ball.inter isOpen_interior) inter_subset_right
        ⟨z, mem_ball_self hδ'pos, hz⟩
    calc 0 < Q (ball z δ' ∩ interior S) := h3
      _ ≤ Q (ball z δ') := measure_mono inter_subset_left
      _ = _ := h2.symm
      _ ≤ _ := h1
  -- portmanteau
  have hlimO := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hOo
  have hev : ∀ᶠ n in atTop, 0 < (πs n : Measure (E × E)) O :=
    eventually_lt_of_lt_liminf (hpos.trans_le hlimO)
  filter_upwards [hev] with n hn
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hnull : (πs n : Measure (E × E)) O = 0 := by
    have hae := hπs n
    rw [ae_iff] at hae
    refine measure_mono_null (fun p hp => ?_) hae
    by_contra hp'
    simp only [Set.mem_ofPred_eq, not_not] at hp'
    have hmem : p ∈ setGraph (subdiffOn (D n) (ψs n)) ∩ V := ⟨hp', hOV hp⟩
    rw [hne] at hmem
    exact hmem
  exact hn.ne' hnull

/-- **Theorem 2.8** (p. 935). Let `Q` satisfy condition (3) relative to a convex set `S`
(`PosDensityOnConvex`) and let `ψ` be convex on the interior of `S`. Let `π = (Id, ∇ψ)_# Q`
(first marginal `Q`, concentrated on the graph of `∇ψ`) and let `πₙ` be probability measures on
`E × E` concentrated on the graphs of the subdifferentials `∂ψₙ = subdiffOn (D n) (ψs n)` of
functions `ψₙ` convex on `Dₙ`, with `πₙ → π` weakly. Then there are constants `aₙ` such that,
for every `x` in the interior of `S`, eventually `x ∈ Dₙ` and `ψₙ(x) − aₙ → ψ(x)`.

In the paper `πₙ` and `π` are optimal plans for `(Qₙ, Pₙ)` and `(Q, P)`, `ψₙ`, `ψ` optimal
potentials, and `πₙ → π` follows from `W₂(Pₙ, P) → 0` and `W₂(Qₙ, Q) → 0`; these transport
facts are hypotheses here (see the module docstring). -/
theorem exists_tendsto_sub_of_tendsto_plan (μ : Measure E) [μ.IsAddHaarMeasure]
    {Q : Measure E} {S : Set E} (hQ : PosDensityOnConvex μ Q S) {ψ : E → ℝ}
    (hψ : ConvexOn ℝ (interior S) ψ) {π : ProbabilityMeasure (E × E)}
    {πs : ℕ → ProbabilityMeasure (E × E)} (hlim : Tendsto πs atTop (𝓝 π))
    (hfst : (π : Measure (E × E)).map Prod.fst = Q)
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {D : ℕ → Set E} {ψs : ℕ → E → ℝ} (hconv : ∀ n, ConvexOn ℝ (D n) (ψs n))
    (hπs : ∀ n, ∀ᵐ p ∂(πs n : Measure (E × E)), p.2 ∈ subdiffOn (D n) (ψs n) p.1) :
    ∃ a : ℕ → ℝ, ∀ x ∈ interior S, (∀ᶠ n in atTop, x ∈ D n) ∧
      Tendsto (fun n => ψs n x - a n) atTop (𝓝 (ψ x)) :=
  exists_tendsto_sub_of_forall_mem_innerLimit isOpen_interior hQ.convex.interior
    (hψ.continuousOn isOpen_interior) (Ã := {z | z ∈ interior S ∧ DifferentiableAt ℝ ψ z})
    (fun _ hz => hz.1) (subset_closure_setOf_differentiableAt isOpen_interior hψ)
    (g := gradient ψ) (fun _ hz y hy => le_of_convexOn_of_differentiableAt hψ hz.1 hz.2 y hy)
    hconv (fun _ hz => mem_innerLimit_of_tendsto_plan μ hQ hψ hlim hfst hgrad hπs hz.1 hz.2)

/-- **Theorem 2.8**, almost-sure form (p. 935): under the hypotheses of
`exists_tendsto_sub_of_tendsto_plan`, `ψₙ − aₙ → ψ` `Q`-almost surely. -/
theorem exists_ae_tendsto_sub_of_tendsto_plan (μ : Measure E) [μ.IsAddHaarMeasure]
    {Q : Measure E} {S : Set E} (hQ : PosDensityOnConvex μ Q S) {ψ : E → ℝ}
    (hψ : ConvexOn ℝ (interior S) ψ) {π : ProbabilityMeasure (E × E)}
    {πs : ℕ → ProbabilityMeasure (E × E)} (hlim : Tendsto πs atTop (𝓝 π))
    (hfst : (π : Measure (E × E)).map Prod.fst = Q)
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {D : ℕ → Set E} {ψs : ℕ → E → ℝ} (hconv : ∀ n, ConvexOn ℝ (D n) (ψs n))
    (hπs : ∀ n, ∀ᵐ p ∂(πs n : Measure (E × E)), p.2 ∈ subdiffOn (D n) (ψs n) p.1) :
    ∃ a : ℕ → ℝ, ∀ᵐ x ∂Q, Tendsto (fun n => ψs n x - a n) atTop (𝓝 (ψ x)) := by
  obtain ⟨a, ha⟩ := exists_tendsto_sub_of_tendsto_plan μ hQ hψ hlim hfst hgrad hconv hπs
  refine ⟨a, ?_⟩
  have h1 : ∀ᵐ x ∂Q, x ∈ interior S := by
    rw [ae_iff]
    exact hQ.measure_compl_interior
  filter_upwards [h1] with x hx using (ha x hx).2

end Plans

section Example

variable [CompleteSpace E]

/-- The gradient of `‖x‖²/2` is `x`. -/
theorem gradient_halfSqNorm (x : E) : gradient (fun x : E => ‖x‖ ^ 2 / 2) x = x := by
  have h : HasFDerivAt (fun x : E => ‖x‖ ^ 2 / 2) (innerSL ℝ x) x := by
    have h2 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (1 / 2 : ℝ)
    convert h2 using 1
    · funext y; ring
    · ext v; simp
  refine ext_inner_right ℝ fun v => ?_
  simp [gradient, InnerProductSpace.toDual_symm_apply, h.fderiv]

/-- Non-vacuity of Theorem 2.8 (`exists_tendsto_sub_of_tendsto_plan`): `Q` uniform on `[0, 1]`
(condition (3) with `S = [0, 1]`), `ψ = x²/2`, `ψₙ = x²/2 + n` on `D = ℝ` (so the centring
constants `aₙ` are needed), and `π = πₙ` the diagonal plan `(Id, Id)_# Q = (Id, ∇ψ)_# Q`; all
hypotheses hold. -/
theorem exists_tendsto_sub_of_tendsto_plan_uniformIcc01 :
    ∃ a : ℕ → ℝ, ∀ x ∈ interior (Icc (0 : ℝ) 1), (∀ᶠ _n : ℕ in atTop, x ∈ (univ : Set ℝ)) ∧
      Tendsto (fun n => (‖x‖ ^ 2 / 2 + n) - a n) atTop (𝓝 (‖x‖ ^ 2 / 2)) := by
  have hmeas : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
  let π : ProbabilityMeasure (ℝ × ℝ) :=
    ⟨uniformIcc01.map (fun x => (x, x)), inferInstance⟩
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.2 = p.1} :=
    measurableSet_eq_fun measurable_snd measurable_fst
  have hgr : ∀ (n : ℕ) (p : ℝ × ℝ),
      p.2 ∈ subdiffOn univ (fun x : ℝ => ‖x‖ ^ 2 / 2 + n) p.1 ↔ p.2 = p.1 := by
    intro n p
    rw [subdiffOn_univ_halfSqNorm_add, mem_singleton_iff]
  have hdiagae : ∀ᵐ p ∂(π : Measure (ℝ × ℝ)), p.2 = p.1 := by
    show ∀ᵐ p ∂(uniformIcc01.map (fun x : ℝ => (x, x))), p.2 = p.1
    rw [ae_map_iff hmeas.aemeasurable hdiag]
    exact Eventually.of_forall fun x => rfl
  refine exists_tendsto_sub_of_tendsto_plan volume posDensityOnConvex_uniformIcc01
    (ψ := fun x : ℝ => ‖x‖ ^ 2 / 2) (convexOn_halfSqNorm _ (convex_Icc 0 1).interior) (π := π)
    (πs := fun _ => π)
    tendsto_const_nhds ?_ ?_ (D := fun _ => univ) (ψs := fun n x => ‖x‖ ^ 2 / 2 + n)
    (fun _ => (convexOn_halfSqNorm univ convex_univ).add_const _) ?_
  · show (uniformIcc01.map (fun x : ℝ => (x, x))).map Prod.fst = uniformIcc01
    rw [Measure.map_map measurable_fst hmeas]
    exact Measure.map_id
  · filter_upwards [hdiagae] with p hp
    rw [gradient_halfSqNorm]
    exact hp
  · intro n
    filter_upwards [hdiagae] with p hp
    exact (hgr n p).2 hp

end Example

end EmpiricalProcess.DelBarrioLoubes
