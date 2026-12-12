/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ConvexRegressionBracketing
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Kur, Gao, Guntuboyina and Sen (2024), Theorem 4.11: entropy in the discrete metric

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815, Theorem 4.11 (p. 2809): for a
polytope `Ω = {a_i ≤ v_iᵀ x ≤ b_i, i ≤ F}` satisfying (3), with design points the `δ`-grid
`S ∩ Ω` (`n` points) and the discrete metric `ℓ_S(f, Ω, p) = ((1/n) ∑_{s ∈ S ∩ Ω} |f(s)|^p)^{1/p}`
((51)), for every `ε, t > 0`

  `log N(ε, {f ∈ C(Ω) : ℓ_S(f, Ω, p) ≤ t}, ℓ_S(·, Ω, p)) ≤ c_{d,p} (log(1/δ))^F (t/ε)^{d/2}`  (52).

The functions are convex but not uniformly bounded. The proof (Supplement, Appendix C.7,
pp. 31–38) bounds a convex function on a core of a convex body by its discrete `ℓ_p` average
(Lemmas C.3, C.5), applies Bronštein's bound there (Proposition C.1), assembles pieces by an
allocation of levels (Proposition C.6) over a decomposition into slabs near the facets
(Lemma C.7), and then treats the boundary layer `Ω \ Ω₀`.

## Main results

* `HasHalfspaceDepth P c x`: every closed half-space through `x` contains at least `c` points
  of the finite set `P`.
* `abs_rpow_mul_le_sum_of_hasHalfspaceDepth`: the *discrete local bound*: for `g` convex,
  `|g(x)|^p c ≤ 4^p ∑_{y ∈ P} |g(y)|^p` when `x` and the reflections `2u − x` (`u ∈ U`) have
  depth `c` in `P` and `U` contains `c` points of `P` (shape-free Lemmas C.3, C.5).
* `exists_discreteNet_of_pieceNets`: Proposition C.6 in abstract form (any finite set, any
  piece-net bound `Φ`), with the level count kept as `m log(Mn + 1)`.
* `exists_pieceNet_of_hasHalfspaceDepth`: Proposition C.1 in shape-free form, with an arbitrary
  affine normalization of the piece.
* `exists_discreteNet_convexClass`: **Theorem 4.11 on a user-chosen interior core** `⋃ S_i`
  (strictly inside the paper's `Ω₀` in general, since the pieces within `O(d^{3/2} δ)` of a facet
  cannot satisfy `hdepth`/`hmid`):
  `log N ≤ m (log(Mn + 1) + discretePieceBound …) ≲ m (log n + (1 + t/ε)^{d/2} log(e + t/ε))`
  for pieces with the two counting properties.
* `not_forall_log_choose_le_const`: the last inequality of the proof of Proposition C.6 fails.
* Non-vacuity: `exists_discreteNet_convexClass_example` (`d = 1`, three design points).

No literature result enters as a hypothesis: Bronštein's bound is the library's
(`exists_innerLayerNet`, with an extra logarithm). The lattice-point counts of the paper
(Lemmas C.2, C.4) enter as hypotheses on the pieces (`hdepth`, `hmid`); they are geometric
properties of the given design, not results quoted from the literature.

## Paper findings

* **Proposition C.6, last step.** `log C(Mn + m, m) + γ (2M)^{d/(2p)} m (t/ε)^{d/2} ≤
  c m M^{d/(2p)} (t/ε)^{d/2}` (Supplement, p. 37) fails when `(t/ε)^{d/2} ≪ log n`
  (`not_forall_log_choose_le_const`: every `m ≥ 1`, `M ≥ 1`, at `t = ε`; this includes the
  paper's `m ≍ (log(1/δ))^F`, `M = 4^F`). The term `m log(Mn + 1)` is kept.
* **Proposition C.1 is applied outside its range (a gap).** It is stated for the domain `Ω`,
  which satisfies (3), under `δ ≤ r_d/(400 d^{3/2})`. Proposition C.6 applies it to the slabs
  `D_i` of Lemma C.7, which do not satisfy (3); this needs an affine-invariant restatement
  (normalizing by the John ellipsoid of `D_i`), which the paper does not give. Even that
  restatement needs the width of `D_i` to be at least about `400 d^{3/2} δ`, and the slabs
  nearest a facet (about `log₂(400 d^{3/2})` dyadic layers per facet, since `n_i` is the least
  integer with `2^{−n_i} b_i ≤ δ`) are thinner: there the lattice count of Lemma C.4 is not
  available (a slab of width below `δ` may contain no grid point on one side of a hyperplane
  through a point of its core).
* **The boundary step.** The final paragraph (p. 38) claims that the grid points of `Ω \ Ω₀`
  lie on `c F` hyperplanes by Khinchine's flatness theorem. For an irrational facet normal this
  is false: in `d = 2`, for the strip `{0 ≤ y − φ x ≤ w}`, `φ` the golden ratio, `w` of order
  `1` in grid units and `0 ≤ x ≤ N`, a line through two lattice points with primitive direction
  `(q, p)` meets the strip in at most `min(w/|p − qφ|, N/q) + 1 ≤ C √N` lattice points
  (`|p − qφ| ≥ c/q`), while the strip contains `≍ wN` of them. The induction on the dimension is
  not carried out either (the slices carry other lattices, with the normalization by the full
  `n`). The boundary step is not formalized.

## Not covered

The boundary step, the lattice counts (Lemmas C.2, C.4) for the decomposition of Lemma C.7,
the bounds (46) and (48) on all of `Ω`, and hence Theorems 3.3–3.6: their derivation through
Dudley's bound needs (46) or (48) in the full metric `ℓ_S(·, Ω, 2)`, which the core result does
not give. `ConvexRegressionBoundary.lean` proves (52) on all of `Ω` for any design with a
decomposition into flat pieces and single points (the boundary layer handled by
lower-dimensional pieces), derives (46) and (48) and the risk bounds from it, and constructs
the decomposition for the equispaced design on an interval (`d = 1`); the lattice counts for
`d ≥ 2` remain open.
-/

namespace EmpiricalProcess.ConvexRegression

open Set Metric Filter Topology

section LocalBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x` has *half-space depth* at least `c` in the finite set `P`: every closed half-space
`{y : φ x ≤ φ y}` through `x` contains at least `c` points of `P` (`φ = 0` included). -/
def HasHalfspaceDepth (P : Finset E) (c : ℝ) (x : E) : Prop :=
  ∀ φ : StrongDual ℝ E, c ≤ ((P.filter fun y => φ x ≤ φ y).card : ℝ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Counting bound: if `|g| ≥ b ≥ 0` on the points of `P` satisfying `q`, and there are at least
`c` of them, then `b^p c ≤ ∑_{y ∈ P} |g y|^p`. -/
theorem sum_filter_rpow_le {P : Finset E} {g : E → ℝ} {p : ℝ} (q : E → Prop) [DecidablePred q]
    {b : ℝ} (hb : 0 ≤ b) (hq : ∀ y ∈ P, q y → b ≤ |g y|) {c : ℝ}
    (hc : c ≤ ((P.filter q).card : ℝ)) (hp : 0 ≤ p) :
    b ^ p * c ≤ ∑ y ∈ P, |g y| ^ p := by
  have hbp : 0 ≤ b ^ p := Real.rpow_nonneg hb p
  calc b ^ p * c ≤ b ^ p * ((P.filter q).card : ℝ) := mul_le_mul_of_nonneg_left hc hbp
    _ = ∑ _y ∈ P.filter q, b ^ p := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ P.filter q, |g y| ^ p := Finset.sum_le_sum fun y hy => by
        rw [Finset.mem_filter] at hy
        exact Real.rpow_le_rpow hb (hq y hy.1 hy.2) hp
    _ ≤ ∑ y ∈ P, |g y| ^ p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) p

variable [FiniteDimensional ℝ E]

/-- **Upper half of the discrete local bound** (the step of Kur, Gao, Guntuboyina and Sen (2024),
Supplement, proof of Lemma C.5, p. 34, in a shape-free form). Let `g` be convex on a convex set
`S`, `P ⊆ S` finite, and `x` an interior point of `S` with half-space depth at least `c` in `P`.
Then `(g(x)₊)^p c ≤ ∑_{y ∈ P} |g(y)|^p` for every `p > 0`.

The paper obtains the depth `c ≳ n` from a lattice-point count (its Lemma C.4) for the grid
points of a polytope; here the depth is the hypothesis. -/
theorem max_rpow_mul_le_sum_of_hasHalfspaceDepth {S : Set E} {g : E → ℝ} (hg : ConvexOn ℝ S g)
    {P : Finset E} (hPS : ∀ y ∈ P, y ∈ S) {c : ℝ} {x : E} (hx : x ∈ interior S)
    (hdepth : HasHalfspaceDepth P c x) {p : ℝ} (hp : 0 < p) :
    max (g x) 0 ^ p * c ≤ ∑ y ∈ P, |g y| ^ p := by
  classical
  have hsum0 : 0 ≤ ∑ y ∈ P, |g y| ^ p :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p
  rcases le_or_gt (g x) 0 with hgx | hgx
  · rw [max_eq_right hgx, Real.zero_rpow hp.ne', zero_mul]
    exact hsum0
  rw [max_eq_left hgx.le]
  set a := g x
  -- for every `0 < η < a`, `(a − η)^p c ≤ ∑ |g|^p`
  have hη : ∀ η, 0 < η → η < a → (a - η) ^ p * c ≤ ∑ y ∈ P, |g y| ^ p := by
    intro η hη0 hηa
    have hcont : ContinuousAt g x :=
      hg.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
    have hev : ∀ᶠ y in 𝓝 x, a - η < g y :=
      hcont.eventually (lt_mem_nhds (by linarith : a - η < a))
    set C := {y ∈ S | g y < a - η}
    have hxC : x ∉ closure C := by
      rw [mem_closure_iff_nhds]
      push Not
      refine ⟨{y | a - η < g y}, hev, ?_⟩
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, C, mem_empty_iff_false, iff_false, not_and]
      intro h1 _ h2
      linarith
    obtain ⟨φ, u, hφC, hux⟩ := geometric_hahn_banach_closed_point (hg.convex_lt _).closure
      isClosed_closure hxC
    refine sum_filter_rpow_le (fun y => φ x ≤ φ y) (by linarith) (fun y hy hφy => ?_)
      (hdepth φ) hp.le
    have hyC : y ∉ C := fun h => by
      have := hφC y (subset_closure h)
      linarith
    have : ¬ g y < a - η := fun h => hyC ⟨hPS y hy, h⟩
    exact (not_lt.1 this).trans (le_abs_self _)
  -- let `η → 0`
  have htend : Tendsto (fun η : ℝ => (a - η) ^ p * c) (𝓝[>] 0) (𝓝 (a ^ p * c)) := by
    have : ContinuousAt (fun η : ℝ => (a - η) ^ p * c) 0 := by
      refine ContinuousAt.mul ?_ continuousAt_const
      exact (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hp.le)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hgx] with η hη'
  exact hη η hη'.1 hη'.2

open Classical in
/-- **Discrete local bound** (Kur, Gao, Guntuboyina and Sen (2024), Supplement, Lemmas C.3 and
C.5, p. 33–34, in a shape-free form). Let `g` be convex on a convex set `S`, `P ⊆ S` finite,
`p > 0`, and `x ∈ int S` with half-space depth at least `c` in `P`. Let `U` be a set such that
every reflected point `2u − x`, `u ∈ U`, lies in `int S` with depth at least `c`, and `U`
contains at least `c` points of `P`. Then

  `|g(x)|^p c ≤ 4^p ∑_{y ∈ P} |g(y)|^p`.

Method: if `g(x) ≥ 0` this is `max_rpow_mul_le_sum_of_hasHalfspaceDepth`. If `g(x) = −a < 0`,
either `g(2u − x) ≥ a/2` for some `u ∈ U`, and the upper bound at `2u − x` applies, or
`g < a/2` at every `2u − x`, and then by convexity `g(u) ≤ (g(x) + g(2u − x))/2 < −a/4` on `U`.

Deviation: the paper's Lemma C.3 bounds `inf f` from below by a volume argument for the
sublevel set and Lemma C.5 bounds `sup f` on a fixed core by the lattice count of Lemma C.4; here
both are reduced to the two counting hypotheses, which hold for the grid points of a
sufficiently fat convex body (Lemmas C.2 and C.4 of the paper). -/
theorem abs_rpow_mul_le_sum_of_hasHalfspaceDepth {S : Set E} {g : E → ℝ} (hg : ConvexOn ℝ S g)
    {P : Finset E} (hPS : ∀ y ∈ P, y ∈ S) {c : ℝ} {x : E} (hx : x ∈ interior S)
    (hdepth : HasHalfspaceDepth P c x) {U : Set E}
    (hU : ∀ u ∈ U, (2 : ℝ) • u - x ∈ interior S ∧ HasHalfspaceDepth P c ((2 : ℝ) • u - x))
    (hUc : c ≤ ((P.filter (· ∈ U)).card : ℝ)) {p : ℝ} (hp : 0 < p) :
    |g x| ^ p * c ≤ 4 ^ p * ∑ y ∈ P, |g y| ^ p := by
  classical
  have hsum0 : 0 ≤ ∑ y ∈ P, |g y| ^ p :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p
  have h1 : (1 : ℝ) ≤ 4 ^ p := Real.one_le_rpow (by norm_num) hp.le
  rcases le_or_gt c 0 with hc | hc
  · have : |g x| ^ p * c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) p) hc
    nlinarith
  rcases le_or_gt 0 (g x) with hgx | hgx
  · have := max_rpow_mul_le_sum_of_hasHalfspaceDepth hg hPS hx hdepth hp
    rw [max_eq_left hgx, ← abs_of_nonneg hgx] at this
    nlinarith
  set a := -g x with ha
  have ha0 : 0 < a := by linarith
  rw [abs_of_neg hgx, ← ha]
  by_cases hcase : ∃ u ∈ U, a / 2 ≤ g ((2 : ℝ) • u - x)
  · obtain ⟨u, hu, hgu⟩ := hcase
    have := max_rpow_mul_le_sum_of_hasHalfspaceDepth hg hPS (hU u hu).1 (hU u hu).2 hp
    have hle : (a / 2) ^ p * c ≤ ∑ y ∈ P, |g y| ^ p := by
      refine le_trans ?_ this
      gcongr
      exact hgu.trans (le_max_left _ _)
    have h2 : (2 : ℝ) ^ p ≤ 4 ^ p := Real.rpow_le_rpow (by norm_num) (by norm_num) hp.le
    have heq : a ^ p * c = 2 ^ p * ((a / 2) ^ p * c) := by
      rw [Real.div_rpow ha0.le (by norm_num)]
      field_simp
    rw [heq]
    calc 2 ^ p * ((a / 2) ^ p * c) ≤ 2 ^ p * ∑ y ∈ P, |g y| ^ p :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num) p)
      _ ≤ 4 ^ p * ∑ y ∈ P, |g y| ^ p := mul_le_mul_of_nonneg_right h2 hsum0
  · push Not at hcase
    have hle : (a / 4) ^ p * c ≤ ∑ y ∈ P, |g y| ^ p := by
      refine sum_filter_rpow_le (· ∈ U) (by positivity) (fun u _ hu => ?_) hUc hp.le
      have hw := hU u hu
      have hconv := hg.2 (interior_subset hx) (interior_subset hw.1)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • u - x) = u := by module
      rw [hmid, smul_eq_mul, smul_eq_mul] at hconv
      have := hcase u hu
      rw [abs_of_neg (by linarith)]
      linarith
    have heq : a ^ p * c = 4 ^ p * ((a / 4) ^ p * c) := by
      rw [Real.div_rpow ha0.le (by norm_num)]
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num) p)

end LocalBound

section Allocation

variable {α : Type*}

/-- **Overlap bound, discrete form.** If `G_i ⊆ P` and every point of `P` lies in at most `M` of
the `G_i`, then `∑_i ∑_{x ∈ G_i} h(x) ≤ M ∑_{x ∈ P} h(x)` for `h ≥ 0` on `P`. -/
theorem sum_sum_le_of_overlap [DecidableEq α] {ι : Type*} [Fintype ι] (P : Finset α)
    (G : ι → Finset α) (hGP : ∀ i, G i ⊆ P) {M : ℕ}
    (hover : ∀ x ∈ P, (Finset.univ.filter fun i => x ∈ G i).card ≤ M) (h : α → ℝ)
    (hh : ∀ x ∈ P, 0 ≤ h x) :
    ∑ i, ∑ x ∈ G i, h x ≤ M * ∑ x ∈ P, h x := by
  classical
  have h1 : ∀ i, ∑ x ∈ G i, h x = ∑ x ∈ P, if x ∈ G i then h x else 0 := by
    intro i
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hGP i)]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hover x hx) (hh x hx)

open Classical in
/-- The glued function: on `S_i` it is `h_i` (for disjoint `S_i`), and `0` off `⋃ S_i`. -/
noncomputable def glueOnPieces {ι : Type*} (S : ι → Finset α) (h : ι → α → ℝ) : α → ℝ :=
  fun x => if hx : ∃ i, x ∈ S i then h hx.choose x else 0

theorem glueOnPieces_of_mem {ι : Type*} {S : ι → Finset α}
    (hS : Pairwise fun i j => Disjoint (S i) (S j)) (h : ι → α → ℝ) {i : ι} {x : α}
    (hx : x ∈ S i) : glueOnPieces S h x = h i x := by
  classical
  have hex : ∃ i, x ∈ S i := ⟨i, hx⟩
  simp only [glueOnPieces, dite_eq_left hex]
  by_contra hne
  have hci : hex.choose ≠ i := fun he => hne (by rw [he])
  exact Finset.disjoint_left.1 (hS hci) hex.choose_spec hx

/-- **Covering a discrete `ℓ_p` ball by allocation over pieces** (Kur, Gao, Guntuboyina and Sen
(2024), Supplement, Proposition C.6, pp. 35–37, in abstract form). Let `P` be a finite set of
`n` points, `G_i ⊆ P` (`i ∈ ι`, `m = #ι` pieces) such that every point of `P` lies in at most
`M ≥ 1` of the `G_i`, and `S_i ⊆ G_i` pairwise disjoint. Let `F` be a class of functions with
`(1/n) ∑_{x ∈ P} |f(x)|^p ≤ t^p` (`p` real, `t, ε > 0`). Assume a *piece net*: for every
`a, e > 0` and every `i` there are at most `exp Φ(a/e)` functions such that each `f ∈ F` with
`(1/#G_i) ∑_{G_i} |f|^p ≤ a` has `|f − g|^p ≤ e` at every point of `S_i` for one of them. Then
there are `N` functions with

  `log N ≤ m (log(M n + 1) + Φ(2 M t^p/ε^p))`

such that every `f ∈ F` is within `ε` of one of them in the metric
`(1/n) ∑_{x ∈ ⋃ S_i} |f(x) − g(x)|^p ≤ ε^p`, the paper's `ℓ_S` ((51)) restricted to `⋃ S_i`.

Method as in the paper: levels `k_i(f)`, the smallest positive integers with
`∑_{G_i} |f|^p ≤ |G_i| k_i t^p`, satisfy `∑_i |G_i| (k_i − 1) ≤ M n` by the overlap bound; for
each level vector the piece nets at accuracies `e_i = k_i ε^p/(2M)` are glued.

Deviations: the accuracies are `e_i ∝ k_i` (no Hölder step), which gives the same ratio
`2M t^p/ε^p` on every piece; the count of level vectors is kept as the term `m log(Mn + 1)`.
The paper's final inequality `log C(Mn + m, m) + γ (2M)^{d/(2p)} m (t/ε)^{d/2} ≤
c m M^{d/(2p)} (t/ε)^{d/2}` is false when `(t/ε)^{d/2}` is small compared with `log n`, for every
`m, M ≥ 1` (`not_forall_log_choose_le_const`); the term cannot be absorbed. -/
theorem exists_discreteNet_of_pieceNets [DecidableEq α] (P : Finset α) {ι : Type*} [Fintype ι]
    (G S : ι → Finset α) (hGP : ∀ i, G i ⊆ P) (hSG : ∀ i, S i ⊆ G i)
    (hSdisj : Pairwise fun i j => Disjoint (S i) (S j)) {M : ℕ} (hM : 0 < M)
    (hover : ∀ x ∈ P, (Finset.univ.filter fun i => x ∈ G i).card ≤ M)
    {F : Set (α → ℝ)} {p t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hF : ∀ f ∈ F, ∑ x ∈ P, |f x| ^ p ≤ P.card * t ^ p) (Φ : ℝ → ℝ)
    (hpiece : ∀ i, ∀ a e : ℝ, 0 < a → 0 < e → ∃ N : Finset (α → ℝ),
      Real.log N.card ≤ Φ (a / e) ∧ ∀ f ∈ F, ∑ x ∈ G i, |f x| ^ p ≤ (G i).card * a →
        ∃ g ∈ N, ∀ x ∈ S i, |f x - g x| ^ p ≤ e) :
    ∃ N : Finset (α → ℝ), Real.log N.card ≤
        Fintype.card ι * (Real.log (M * P.card + 1) + Φ (2 * M * t ^ p / ε ^ p)) ∧
      ∀ f ∈ F, ∃ g ∈ N, ∑ x ∈ Finset.univ.biUnion S, |f x - g x| ^ p ≤ P.card * ε ^ p := by
  classical
  set n := P.card with hn
  set K := M * n with hK
  set r := 2 * M * t ^ p / ε ^ p with hr
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have habs : ∀ (f : α → ℝ) (x : α), 0 ≤ |f x| ^ p :=
    fun f x => Real.rpow_nonneg (abs_nonneg _) p
  -- levels
  have hex : ∀ i (f : α → ℝ), ∃ j : ℕ,
      ∑ x ∈ G i, |f x| ^ p ≤ (G i).card * (((j : ℝ) + 1) * t ^ p) := by
    intro i f
    rcases (G i).eq_empty_or_nonempty with h0 | hne
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨j, hj⟩ := exists_nat_ge ((∑ x ∈ G i, |f x| ^ p) / t ^ p)
      refine ⟨j, ?_⟩
      rw [div_le_iff₀ htp] at hj
      have hc : (1 : ℝ) ≤ (G i).card := by exact_mod_cast hne.card_pos
      have : (j : ℝ) * t ^ p ≤ ((j : ℝ) + 1) * t ^ p := by nlinarith
      have h0 : 0 ≤ ((j : ℝ) + 1) * t ^ p := by positivity
      nlinarith
  let lev : ι → (α → ℝ) → ℕ := fun i f => Nat.find (hex i f)
  have hlev_spec : ∀ i f,
      ∑ x ∈ G i, |f x| ^ p ≤ (G i).card * (((lev i f : ℝ) + 1) * t ^ p) :=
    fun i f => Nat.find_spec (hex i f)
  have hlev_lower : ∀ i f, (G i).card * (lev i f : ℝ) * t ^ p ≤ ∑ x ∈ G i, |f x| ^ p := by
    intro i f
    rcases Nat.eq_zero_or_pos (lev i f) with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero, zero_mul]
      exact Finset.sum_nonneg fun x _ => habs f x
    · have hmin := Nat.find_min (hex i f) (Nat.sub_lt hpos one_pos)
      push Not at hmin
      have hc : ((lev i f - 1 : ℕ) : ℝ) + 1 = lev i f := by
        rw [Nat.cast_sub hpos]; ring
      rw [hc] at hmin
      linarith
  have hlev_sum : ∀ f ∈ F, ∑ i, ((G i).card : ℝ) * lev i f ≤ M * n := by
    intro f hf
    have h1 : ∑ i, ((G i).card : ℝ) * lev i f * t ^ p ≤ M * n * t ^ p := by
      calc ∑ i, ((G i).card : ℝ) * lev i f * t ^ p ≤ ∑ i, ∑ x ∈ G i, |f x| ^ p :=
            Finset.sum_le_sum fun i _ => hlev_lower i f
        _ ≤ M * ∑ x ∈ P, |f x| ^ p :=
            sum_sum_le_of_overlap P G hGP hover _ fun x _ => habs f x
        _ ≤ M * (n * t ^ p) := mul_le_mul_of_nonneg_left (hF f hf) hMr.le
        _ = M * n * t ^ p := by ring
    rw [← Finset.sum_mul] at h1
    exact le_of_mul_le_mul_right h1 htp
  have hlev_le : ∀ f ∈ F, ∀ i, lev i f ≤ K := by
    intro f hf i
    rcases (G i).eq_empty_or_nonempty with h0 | hne
    · have : lev i f = 0 := (Nat.find_eq_zero (hex i f)).2 (by simp [h0])
      omega
    · have hc : (1 : ℝ) ≤ (G i).card := by exact_mod_cast hne.card_pos
      have h1 : ((G i).card : ℝ) * lev i f ≤ M * n :=
        (Finset.single_le_sum (f := fun i => ((G i).card : ℝ) * lev i f)
          (fun j _ => by positivity) (Finset.mem_univ i)).trans (hlev_sum f hf)
      have h2 : (lev i f : ℝ) ≤ M * n :=
        le_trans (by nlinarith [(Nat.cast_nonneg (lev i f) : (0 : ℝ) ≤ _)]) h1
      have h3 : ((lev i f : ℕ) : ℝ) ≤ ((M * n : ℕ) : ℝ) := by push_cast; exact h2
      exact_mod_cast h3
  -- per-piece nets for each level
  set a : ℕ → ℝ := fun j => ((j : ℝ) + 1) * t ^ p with ha
  set e : ℕ → ℝ := fun j => ((j : ℝ) + 1) * ε ^ p / (2 * M) with he
  have ha0 : ∀ j, 0 < a j := fun j => by simp only [ha]; positivity
  have he0 : ∀ j, 0 < e j := fun j => by simp only [he]; positivity
  have hratio : ∀ j, a j / e j = r := by
    intro j
    simp only [ha, he, hr]
    field_simp
  choose net hnet_card hnet using fun i j => hpiece i (a j) (e j) (ha0 j) (he0 j)
  have hnet_card' : ∀ i j, ((net i j).card : ℝ) ≤ Real.exp (Φ r) := by
    intro i j
    have h := hnet_card i j
    rw [hratio j] at h
    rcases Nat.eq_zero_or_pos (net i j).card with h0 | hpos
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · rw [← Real.exp_log (by exact_mod_cast hpos : (0 : ℝ) < (net i j).card)]
      exact Real.exp_le_exp.2 h
  have hΦ0 : Nonempty ι → 0 ≤ Φ r := by
    rintro ⟨i⟩
    have h := hnet_card i 0
    rw [hratio 0] at h
    exact (Real.log_natCast_nonneg _).trans h
  set T : Finset (α → ℝ) := Finset.univ.biUnion fun κ : ι → Fin (K + 1) =>
    (Fintype.piFinset fun i => net i (κ i)).image (glueOnPieces S) with hT
  refine ⟨T, ?_, ?_⟩
  · -- cardinality
    have hcard : (T.card : ℝ) ≤ ((K : ℝ) + 1) ^ Fintype.card ι *
        Real.exp (Φ r) ^ Fintype.card ι := by
      calc (T.card : ℝ) ≤ ∑ κ : ι → Fin (K + 1),
            (((Fintype.piFinset fun i => net i (κ i)).image (glueOnPieces S)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ κ : ι → Fin (K + 1), ∏ i, ((net i (κ i)).card : ℝ) := by
            refine Finset.sum_le_sum fun κ _ => ?_
            have := (Finset.card_image_le (s := Fintype.piFinset fun i => net i (κ i))
              (f := glueOnPieces S))
            rw [Fintype.card_piFinset] at this
            exact_mod_cast this
        _ ≤ ∑ _κ : ι → Fin (K + 1), ∏ _i : ι, Real.exp (Φ r) := by
            refine Finset.sum_le_sum fun κ _ => Finset.prod_le_prod₀
              (fun i _ => Nat.cast_nonneg _) fun i _ => hnet_card' i _
        _ = ((K : ℝ) + 1) ^ Fintype.card ι * Real.exp (Φ r) ^ Fintype.card ι := by
            rw [Finset.sum_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    have hK' : ((K : ℝ) + 1) = M * n + 1 := by rw [hK]; push_cast; ring
    rcases Nat.eq_zero_or_pos T.card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      rcases isEmpty_or_nonempty ι with hι | hι
      · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
      · have := hΦ0 hι
        have : 0 ≤ Real.log (M * n + 1) := Real.log_nonneg (by
          have : (0 : ℝ) ≤ M * n := by positivity
          linarith)
        positivity
    · refine (Real.log_le_log (by exact_mod_cast hpos) hcard).trans (le_of_eq ?_)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_exp, hK']
      ring
  · -- covering
    intro f hf
    let κ : ι → Fin (K + 1) := fun i => ⟨lev i f, Nat.lt_succ_of_le (hlev_le f hf i)⟩
    have hgex : ∀ i, ∃ g ∈ net i (κ i), ∀ x ∈ S i, |f x - g x| ^ p ≤ e (κ i) :=
      fun i => hnet i (κ i) f hf (hlev_spec i f)
    choose g hgmem hgerr using hgex
    refine ⟨glueOnPieces S g, Finset.mem_biUnion.2 ⟨κ, Finset.mem_univ _,
      Finset.mem_image.2 ⟨g, Fintype.mem_piFinset.2 hgmem, rfl⟩⟩, ?_⟩
    have hdisj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint S :=
      fun i _ j _ hij => hSdisj hij
    rw [Finset.sum_biUnion hdisj]
    have hGsum : ∑ i, ((G i).card : ℝ) ≤ M * n := by
      have := sum_sum_le_of_overlap P G hGP hover (fun _ => (1 : ℝ)) fun _ _ => zero_le_one
      simpa using this
    calc ∑ i, ∑ x ∈ S i, |f x - glueOnPieces S g x| ^ p
        ≤ ∑ i, ((G i).card : ℝ) * e (κ i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc ∑ x ∈ S i, |f x - glueOnPieces S g x| ^ p ≤ ∑ _x ∈ S i, e (κ i) :=
                Finset.sum_le_sum fun x hx => by
                  rw [glueOnPieces_of_mem hSdisj g hx]; exact hgerr i x hx
            _ = ((S i).card : ℝ) * e (κ i) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((G i).card : ℝ) * e (κ i) := mul_le_mul_of_nonneg_right
                (by exact_mod_cast Finset.card_le_card (hSG i)) (he0 _).le
      _ = ε ^ p / (2 * M) * (∑ i, ((G i).card : ℝ) * lev i f + ∑ i, ((G i).card : ℝ)) := by
          simp only [he, κ]
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ ε ^ p / (2 * M) * (M * n + M * n) := by
          gcongr
          exact hlev_sum f hf
      _ = n * ε ^ p := by field_simp; ring

/-- `C(a + m, m) ≥ a + 1` for `m ≥ 1`. -/
theorem add_one_le_choose_add {a m : ℕ} (hm : 1 ≤ m) : a + 1 ≤ (a + m).choose m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1 + 1) = (a + (k + 1)) + 1 by ring, Nat.choose_succ_succ']
    exact (ih (by omega)).trans (Nat.le_add_right _ _)

/-- The last inequality of the proof of Proposition C.6 (Supplement, p. 37),
`log C(Mn + m, m) + γ (2M)^{d/(2p)} m (t/ε)^{d/2} ≤ c m M^{d/(2p)} (t/ε)^{d/2}`, cannot hold
for all `n` at fixed `t/ε`: already `log C(Mn + m, m) ≤ c m M^{d/(2p)}` fails for every
`c`, `d`, `p`, every number of pieces `m ≥ 1` and every overlap `M ≥ 1` (take `t = ε`; the
`γ` term is nonnegative), since `C(Mn + m, m) ≥ Mn + 1`. This covers the decomposition of the
paper's Lemma C.7, with `m ≍ (log(1/δ))^F` and `M = 4^F`. -/
theorem not_forall_log_choose_le_const (c d p : ℝ) {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) :
    ¬ ∀ n : ℕ, Real.log ((M * n + m).choose m) ≤ c * m * (M : ℝ) ^ (d / (2 * p)) := by
  intro h
  set K := c * m * (M : ℝ) ^ (d / (2 * p))
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp K)
  have h1 := h n
  have h3 : ((n : ℕ) : ℝ) < ((M * n + m).choose m : ℕ) := by
    have := add_one_le_choose_add (a := M * n) hm
    have : n ≤ M * n := Nat.le_mul_of_pos_left n hM
    exact_mod_cast (show n < (M * n + m).choose m by omega)
  have h2 : Real.log (Real.exp K) < Real.log ((M * n + m).choose m : ℕ) :=
    Real.log_lt_log (Real.exp_pos K) (hn.trans h3)
  rw [Real.log_exp] at h2
  linarith

end Allocation

section PieceNet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}

/-- The piece-net bound at ratio `s = a/e`:
`bronsteinBound d (max (4 D (s/c₀)^{1/p}) 1)`, of order `(s/c₀)^{d/(2p)} log(s/c₀)` for
fixed `d`, `p` and `D`. -/
noncomputable def discretePieceBound (d : ℕ) (p c₀ D s : ℝ) : ℝ :=
  bronsteinBound d (max (4 * D * (s / c₀) ^ p⁻¹) 1)

theorem discretePieceBound_nonneg (d : ℕ) (p c₀ D s : ℝ) : 0 ≤ discretePieceBound d p c₀ D s :=
  bronsteinBound_nonneg d (le_max_right _ _)

omit [FiniteDimensional ℝ E] in
/-- A point at positive distance from the complement of `A` lies in `A`. -/
theorem mem_of_lt_infDist_compl {F : Type*} [PseudoMetricSpace F] {A : Set F} {z : F} {η : ℝ}
    (hη : 0 ≤ η) (h : η < infDist z Aᶜ) : z ∈ A := by
  by_contra hz
  rw [infDist_zero_of_mem (show z ∈ Aᶜ from hz)] at h
  linarith

open Classical in
/-- **Piece net in the discrete metric** (Kur, Gao, Guntuboyina and Sen (2024), Supplement,
Proposition C.1, p. 32 and its proof, p. 35, in a shape-free form). Let `f` range over the convex
functions on `Ω`, `G ⊆ Ω` finite, `S ⊆ G`, and `D' ⊆ int Ω` convex such that every `x ∈ D'`

* has half-space depth at least `c₀ #G` in `G` (`c₀ > 0`), and
* sees at least `c₀ #G` points `y ∈ G` with `2y − x ∈ D'`.

Let `T` be an affine bijection onto `ℝ^d` with `T(D')` compact, `T(D') ⊆ B̄(0, R)`, and every
`T y`, `y ∈ S`, at distance more than `η > 0` from the complement of `T(D')`. Then for
`p, a, e > 0` there are at most `exp(discretePieceBound d p c₀ D (a/e))`,
`D = 2(1 + 2/η)(R + 1)`, functions such that every convex `f` with
`(1/#G) ∑_G |f|^p ≤ a` is within `e^{1/p}` of one of them at every point of `S`.

Method as in the paper: the discrete local bound (`abs_rpow_mul_le_sum_of_hasHalfspaceDepth`)
gives `|f| ≤ Γ₀ = 4 (a/c₀)^{1/p}` on `D'`; in the coordinates `T` the function `f/Γ₀` is convex
and bounded by `1` on `T(D')`, hence `(2/η)`-Lipschitz at depth `η`, and Bronštein's bound in the
library's form (`exists_innerLayerNet`) applies.

Deviations: the paper normalizes by the John ellipsoid of `D'` and needs
`δ ≤ r_d/(400 d^{3/2})` to derive the two counting properties (its Lemmas C.2 and C.4); here they
are hypotheses, and any affine normalization `T` may be used. The library's Bronštein bound has
an extra factor `log(s/c₀)` compared with the paper's `κ_d (t/ε)^{d/2}`. -/
theorem exists_pieceNet_of_hasHalfspaceDepth {Ω : Set E} {G S : Finset E} (hSG : S ⊆ G)
    (hGΩ : ∀ y ∈ G, y ∈ Ω) {D' : Set E} (hD'c : Convex ℝ D') (hD'Ω : D' ⊆ interior Ω)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hdepth : ∀ x ∈ D', HasHalfspaceDepth G (c₀ * G.card) x)
    (hmid : ∀ x ∈ D', c₀ * G.card ≤ ((G.filter fun y => (2 : ℝ) • y - x ∈ D').card : ℝ))
    (T : E ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) (hTc : IsCompact (T '' D')) {R η : ℝ}
    (hR : 0 ≤ R) (hη : 0 < η) (hTR : T '' D' ⊆ closedBall 0 R)
    (hS : ∀ y ∈ S, η < infDist (T y) (T '' D')ᶜ) {p : ℝ} (hp : 0 < p) {a e : ℝ} (ha : 0 < a)
    (he : 0 < e) :
    ∃ N : Finset (E → ℝ),
      Real.log N.card ≤ discretePieceBound d p c₀ (2 * (1 + 2 / η) * (R + 1)) (a / e) ∧
      ∀ f, ConvexOn ℝ Ω f → ∑ x ∈ G, |f x| ^ p ≤ G.card * a →
        ∃ g ∈ N, ∀ x ∈ S, |f x - g x| ^ p ≤ e := by
  rcases G.eq_empty_or_nonempty with hG0 | hGne
  · refine ⟨{0}, ?_, fun f _ _ => ⟨0, Finset.mem_singleton_self _, fun x hx => ?_⟩⟩
    · rw [Finset.card_singleton, Nat.cast_one, Real.log_one]
      exact discretePieceBound_nonneg _ _ _ _ _
    · rw [hG0] at hSG
      exact absurd (hSG hx) (Finset.notMem_empty x)
  have hGpos : (0 : ℝ) < G.card := by exact_mod_cast hGne.card_pos
  have hpinv : 0 < p⁻¹ := inv_pos.2 hp
  set Γ₀ := 4 * (a / c₀) ^ p⁻¹ with hΓ₀
  have hΓ₀pos : 0 < Γ₀ := by rw [hΓ₀]; have := Real.rpow_pos_of_pos (div_pos ha hc₀) p⁻¹; positivity
  -- the local bound on `D'`
  have hbound : ∀ f, ConvexOn ℝ Ω f → ∑ x ∈ G, |f x| ^ p ≤ G.card * a →
      ∀ x ∈ D', |f x| ≤ Γ₀ := by
    intro f hf hfa x hx
    have hloc := abs_rpow_mul_le_sum_of_hasHalfspaceDepth hf hGΩ (hD'Ω hx) (hdepth x hx)
      (U := {u | (2 : ℝ) • u - x ∈ D'}) (fun u hu => ⟨hD'Ω hu, hdepth _ hu⟩) (hmid x hx) hp
    have h1 : |f x| ^ p * (c₀ * G.card) ≤ (4 ^ p * (a / c₀)) * (c₀ * G.card) := by
      calc |f x| ^ p * (c₀ * G.card) ≤ 4 ^ p * ∑ y ∈ G, |f y| ^ p := hloc
        _ ≤ 4 ^ p * (G.card * a) :=
            mul_le_mul_of_nonneg_left hfa (Real.rpow_nonneg (by norm_num) p)
        _ = (4 ^ p * (a / c₀)) * (c₀ * G.card) := by field_simp
    have h2 : |f x| ^ p ≤ 4 ^ p * (a / c₀) := le_of_mul_le_mul_right h1 (by positivity)
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) h2 hpinv.le
    rwa [Real.rpow_rpow_inv (abs_nonneg _) hp.ne',
      Real.mul_rpow (Real.rpow_nonneg (by norm_num) p) (div_pos ha hc₀).le,
      Real.rpow_rpow_inv (by norm_num) hp.ne'] at h3
  -- Bronštein's bound in the coordinates `T`, for `f / Γ₀`
  set ε' := e ^ p⁻¹ / Γ₀ with hε'
  have hε'0 : 0 < ε' := div_pos (Real.rpow_pos_of_pos he _) hΓ₀pos
  obtain ⟨Snet, -, hnet, hcard⟩ := exists_innerLayerNet hTc hTR hR zero_le_one hη hε'0
  have hpre : T '' D' = T.symm ⁻¹' D' := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hz
      exact ⟨T.symm z, hz, by simp⟩
  let lift : (T '' D' → ℝ) → E → ℝ := fun g x =>
    if hx : T x ∈ T '' D' then Γ₀ * g ⟨T x, hx⟩ else 0
  refine ⟨Snet.image lift, ?_, ?_⟩
  · have hD : max (2 * (1 + 2 * 1 / η) * (R + 1)) ε' / ε' =
        max (4 * (2 * (1 + 2 / η) * (R + 1)) * (a / e / c₀) ^ p⁻¹) 1 := by
      rw [← max_div_div_right hε'0.le, div_self hε'0.ne', hε', mul_one]
      congr 1
      have : (a / e / c₀) ^ p⁻¹ = (a / c₀) ^ p⁻¹ / e ^ p⁻¹ := by
        rw [show a / e / c₀ = (a / c₀) / e by ring,
          Real.div_rpow (div_pos ha hc₀).le he.le]
      rw [this, hΓ₀]
      have : 0 < e ^ p⁻¹ := Real.rpow_pos_of_pos he _
      field_simp
    rw [hD] at hcard
    refine le_trans ?_ hcard
    rcases Nat.eq_zero_or_pos (Snet.image lift).card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Finset.card_image_le)
  · intro f hf hfa
    have hfD : ConvexOn ℝ (T '' D') (fun z => Γ₀⁻¹ * f (T.symm z)) := by
      have h1 : ConvexOn ℝ (T.symm ⁻¹' D') (f ∘ T.symm) :=
        (hf.subset (hD'Ω.trans interior_subset) hD'c).comp_affineMap T.symm.toAffineMap
      rw [← hpre] at h1
      have h2 := h1.smul (inv_pos.2 hΓ₀pos).le
      convert h2 using 1
      ext z
      simp [smul_eq_mul]
    have hmem : (fun z => Γ₀⁻¹ * f (T.symm z)) ∈ boundedConvexClass (T '' D') 1 := by
      refine ⟨hfD, fun z hz => ?_⟩
      have hz' : T.symm z ∈ D' := by rw [hpre] at hz; exact hz
      rw [abs_mul, abs_of_pos (inv_pos.2 hΓ₀pos)]
      calc Γ₀⁻¹ * |f (T.symm z)| ≤ Γ₀⁻¹ * Γ₀ :=
            mul_le_mul_of_nonneg_left (hbound f hf hfa _ hz') (inv_pos.2 hΓ₀pos).le
        _ = 1 := inv_mul_cancel₀ hΓ₀pos.ne'
    obtain ⟨g, hg, hfg⟩ := hnet _ hmem
    refine ⟨lift g, Finset.mem_image_of_mem _ hg, fun x hx => ?_⟩
    have hTx : T x ∈ T '' D' := mem_of_lt_infDist_compl hη.le (hS x hx)
    have herr := hfg ⟨T x, hTx⟩ (hS x hx)
    simp only [AffineEquiv.symm_apply_apply] at herr
    have heq : f x - lift g x = Γ₀ * (Γ₀⁻¹ * f x - g ⟨T x, hTx⟩) := by
      simp only [lift, dite_eq_left hTx]
      field_simp
    have h1 : |f x - lift g x| ≤ e ^ p⁻¹ := by
      rw [heq, abs_mul, abs_of_pos hΓ₀pos]
      calc Γ₀ * |Γ₀⁻¹ * f x - g ⟨T x, hTx⟩| ≤ Γ₀ * ε' :=
            mul_le_mul_of_nonneg_left herr hΓ₀pos.le
        _ = e ^ p⁻¹ := by rw [hε']; field_simp
    have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 hp.le
    rwa [Real.rpow_inv_rpow he.le hp.ne'] at h2

open Classical in
/-- **Theorem 4.11 of Kur, Gao, Guntuboyina and Sen (2024) on the core** (Ann. Statist. 52,
p. 2809, display (52); Supplement, Appendix C.7, Propositions C.1 and C.6 and the first display of
the proof of Theorem 4.11, p. 38). Let `P` be a finite set of `n` design points in `Ω` (the
paper's `S ∩ Ω`, the points of the `δ`-grid in the polytope). Let pieces `i ∈ ι` (`m = #ι`) carry
grid-point sets `G_i ⊆ P` of overlap at most `M`, pairwise disjoint target sets `S_i ⊆ G_i`,
convex cores `D'_i ⊆ int Ω` with the two counting properties of
`exists_pieceNet_of_hasHalfspaceDepth` (constant `c₀`), and affine normalizations `T_i` with
`T_i(D'_i)` compact in `B̄(0, R)` and `T_i(S_i)` at depth more than `η` in `T_i(D'_i)`. Then for
`p, t, ε > 0` there are `N` functions with

  `log N ≤ m (log(M n + 1) + discretePieceBound d p c₀ (2(1 + 2/η)(R + 1)) (2 M t^p/ε^p))`

such that every convex `f` on `Ω` with `ℓ_S(f, Ω, p) ≤ t`, that is `(1/n) ∑_P |f|^p ≤ t^p`, is
within `ε` of one of them in `ℓ_S` restricted to the user-chosen interior core `⋃ S_i`
(strictly inside the paper's `Ω₀` in general, since the pieces within `O(d^{3/2} δ)` of a facet
cannot satisfy `hdepth`/`hmid`). For fixed `d, p, c₀, R, η, M` the bound is
`≲ m (log n + (1 + t/ε)^{d/2} log(e + t/ε))`, against the paper's
`c_{d,p} m M^{d/(2p)} (t/ε)^{d/2}` on `Ω₀`; with the decomposition of the paper's Lemma C.7,
`m ≍ (log(1/δ))^F`. Here `δ` is the grid spacing and `η` the depth margin of the targets.

What is not covered, and why:

* The counting properties of the pieces are hypotheses. In the paper they come from its
  Lemmas C.2 and C.4, proved for `Ω` itself under (3) and `δ ≤ r_d/(400 d^{3/2})`; applying them
  to the slabs of Lemma C.7 needs an affine-invariant restatement that the paper does not give,
  and even that fails for slabs of width below about `400 d^{3/2} δ` (about
  `log₂(400 d^{3/2})` dyadic layers per facet). This is a gap in the paper's proof. Here such
  pieces are simply not used, and their grid points lie outside `⋃ S_i`.
* The boundary step (from `Ω₀`, and a fortiori from `⋃ S_i`, to `Ω`, last paragraph of the
  proof, p. 38) is not formalized. It asserts that the grid points of `Ω \ Ω₀` lie on `c F`
  hyperplanes by Khinchine's flatness theorem; this fails for a facet normal of irrational
  slope (in `d = 2`, the lattice points of a strip of width of order `δ` and golden-ratio slope
  cannot be covered by a bounded number of lines as `δ → 0`, since each line meets at most
  `O(δ^{−1/2})` of the `≍ δ^{−1}` points), and the induction on the dimension is not carried
  out (the slices carry other lattices and the normalization by the full `n`).
* The term `m log(Mn + 1)` comes from the count of level vectors and is not absorbed
  (`not_forall_log_choose_le_const`); the factor `log(e + t/ε)` comes from the library's form of
  Bronštein's bound.
* The paper states (52) for every `t, ε > 0` with the constant `c_{d,p}`; the bound here is for
  the external covering (the centres need not be convex). -/
theorem exists_discreteNet_convexClass {Ω : Set E} (P : Finset E) (hPΩ : ∀ y ∈ P, y ∈ Ω)
    {ι : Type*} [Fintype ι] (G S : ι → Finset E) (D' : ι → Set E)
    (T : ι → E ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) (hGP : ∀ i, G i ⊆ P) (hSG : ∀ i, S i ⊆ G i)
    (hSdisj : Pairwise fun i j => Disjoint (S i) (S j)) {M : ℕ} (hM : 0 < M)
    (hover : ∀ x ∈ P, (Finset.univ.filter fun i => x ∈ G i).card ≤ M)
    (hD'c : ∀ i, Convex ℝ (D' i)) (hD'Ω : ∀ i, D' i ⊆ interior Ω) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hdepth : ∀ i, ∀ x ∈ D' i, HasHalfspaceDepth (G i) (c₀ * (G i).card) x)
    (hmid : ∀ i, ∀ x ∈ D' i,
      c₀ * (G i).card ≤ (((G i).filter fun y => (2 : ℝ) • y - x ∈ D' i).card : ℝ))
    (hTc : ∀ i, IsCompact (T i '' D' i)) {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (hTR : ∀ i, T i '' D' i ⊆ closedBall 0 R)
    (hS : ∀ i, ∀ y ∈ S i, η < infDist (T i y) (T i '' D' i)ᶜ) {p t ε : ℝ} (hp : 0 < p)
    (ht : 0 < t) (hε : 0 < ε) :
    ∃ N : Finset (E → ℝ), Real.log N.card ≤ Fintype.card ι * (Real.log (M * P.card + 1) +
        discretePieceBound d p c₀ (2 * (1 + 2 / η) * (R + 1)) (2 * M * t ^ p / ε ^ p)) ∧
      ∀ f, ConvexOn ℝ Ω f → ∑ x ∈ P, |f x| ^ p ≤ P.card * t ^ p →
        ∃ g ∈ N, ∑ x ∈ Finset.univ.biUnion S, |f x - g x| ^ p ≤ P.card * ε ^ p := by
  obtain ⟨N, hN, hcov⟩ := exists_discreteNet_of_pieceNets P G S hGP hSG hSdisj hM hover
    (F := {f | ConvexOn ℝ Ω f ∧ ∑ x ∈ P, |f x| ^ p ≤ P.card * t ^ p}) ht hε
    (fun f hf => hf.2) (discretePieceBound d p c₀ (2 * (1 + 2 / η) * (R + 1)))
    (fun i a e ha he => by
      obtain ⟨N, hN, hnet⟩ := exists_pieceNet_of_hasHalfspaceDepth (hSG i)
        (fun y hy => hPΩ y (hGP i hy)) (hD'c i) (hD'Ω i) hc₀ (hdepth i) (hmid i) (T i) (hTc i)
        hR hη (hTR i) (hS i) hp ha he
      exact ⟨N, hN, fun f hf => hnet f hf.1⟩)
  exact ⟨N, hN, fun f hf hft => hcov f ⟨hf, hft⟩⟩

end PieceNet

section Example

/-- The unit vector of `ℝ¹`. -/
noncomputable abbrev unitVecOne : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

theorem eq_smul_unitVecOne (x : EuclideanSpace ℝ (Fin 1)) : x = x 0 • unitVecOne := by
  ext j
  fin_cases j
  simp

theorem abs_apply_sub_le_of_mem_closedBall {x c : EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (hx : x ∈ closedBall c r) : |x 0 - c 0| ≤ r := by
  have h := PiLp.norm_apply_le (x - c) 0
  rw [mem_closedBall, dist_eq_norm] at hx
  simp only [PiLp.sub_apply, Real.norm_eq_abs] at h
  linarith

/-- The design `{0, 2, 4}` in `ℝ¹`. -/
noncomputable def threePointDesign : Finset (EuclideanSpace ℝ (Fin 1)) :=
  {0, (2 : ℝ) • unitVecOne, (4 : ℝ) • unitVecOne}

open Classical in
/-- **Non-vacuity of `exists_discreteNet_convexClass`.** In `ℝ¹` with the design
`P = {0, 2, 4}`, one piece with core `D' = [3/2, 5/2]`, `c₀ = 1/#P`, `M = 1`, `R = 3`,
`η = 1/4` and target set `S = {2}`, all hypotheses hold (with `p = 2`, `t = ε = 1`), so every
convex function on `ℝ` with `(1/3) ∑_P f² ≤ 1` is within `1` of one of finitely many functions
at the point `2`, with the stated bound on their number. -/
theorem exists_discreteNet_convexClass_example :
    ∃ N : Finset (EuclideanSpace ℝ (Fin 1) → ℝ),
      Real.log N.card ≤ Fintype.card Unit *
        (Real.log (((1 : ℕ) : ℝ) * (threePointDesign.card : ℝ) + 1) +
        discretePieceBound 1 2 (1 / (threePointDesign.card : ℝ)) (2 * (1 + 2 / (1 / 4)) * (3 + 1))
          (2 * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ (2 : ℝ) / (1 : ℝ) ^ (2 : ℝ))) ∧
      ∀ f, ConvexOn ℝ univ f →
        ∑ x ∈ threePointDesign, |f x| ^ (2 : ℝ) ≤ (threePointDesign.card : ℝ) * (1 : ℝ) ^ (2 : ℝ) →
        ∃ g ∈ N, ∑ x ∈ Finset.univ.biUnion (fun _ : Unit => {(2 : ℝ) • unitVecOne}),
          |f x - g x| ^ (2 : ℝ) ≤ (threePointDesign.card : ℝ) * (1 : ℝ) ^ (2 : ℝ) := by
  set P := threePointDesign with hP
  set c := (2 : ℝ) • unitVecOne with hc
  have hc0 : c 0 = 2 := by simp [hc]
  have hPpos : (0 : ℝ) < P.card := by
    exact_mod_cast (Finset.card_pos.2 ⟨0, by simp [hP, threePointDesign]⟩)
  have hc₀ : (1 / (P.card : ℝ)) * P.card = 1 := by field_simp
  have hD' : ∀ x ∈ closedBall c (1 / 2), 3 / 2 ≤ x 0 ∧ x 0 ≤ 5 / 2 := by
    intro x hx
    have := abs_apply_sub_le_of_mem_closedBall hx
    rw [hc0] at this
    constructor <;> linarith [abs_le.1 this]
  refine exists_discreteNet_convexClass (Ω := univ) P (fun _ _ => mem_univ _)
    (fun _ : Unit => P) (fun _ => {c}) (fun _ => closedBall c (1 / 2))
    (fun _ => AffineEquiv.refl ℝ _) (fun _ => subset_rfl)
    (fun _ => by simp [hP, hc, threePointDesign])
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    one_pos (fun x _ => (Finset.card_le_univ _).trans (by simp))
    (fun _ => convex_closedBall _ _) (fun _ => by simp) (c₀ := 1 / (P.card : ℝ))
    (div_pos one_pos hPpos)
    (fun _ x hx φ => ?_) (fun _ x hx => ?_) (fun _ => by simpa using isCompact_closedBall c _)
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 1 / 4) (fun _ => ?_) (fun _ y hy => ?_)
    (by norm_num) one_pos one_pos
  · -- depth
    rw [hc₀]
    obtain ⟨h1, h2⟩ := hD' x hx
    have hx' := eq_smul_unitVecOne x
    have hφx : φ x = x 0 * φ unitVecOne := by
      conv_lhs => rw [hx']
      rw [map_smul, smul_eq_mul]
    rcases le_total 0 (φ unitVecOne) with hφ | hφ
    · have hmem : (4 : ℝ) • unitVecOne ∈ P.filter fun y => φ x ≤ φ y := by
        rw [Finset.mem_filter, map_smul, smul_eq_mul, hφx]
        exact ⟨by simp [hP, threePointDesign], by nlinarith⟩
      exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
    · have hmem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ P.filter fun y => φ x ≤ φ y := by
        rw [Finset.mem_filter, map_zero, hφx]
        exact ⟨by simp [hP, threePointDesign], by nlinarith⟩
      exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
  · -- the reflected points
    rw [hc₀]
    have hmem : c ∈ P.filter fun y => (2 : ℝ) • y - x ∈ closedBall c (1 / 2) := by
      rw [Finset.mem_filter]
      refine ⟨by simp [hP, hc, threePointDesign], ?_⟩
      rw [mem_closedBall, dist_eq_norm] at hx ⊢
      rw [show (2 : ℝ) • c - x - c = -(x - c) by module, norm_neg]
      exact hx
    exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
  · -- the core lies in `B̄(0, 3)`
    intro z hz
    simp only [AffineEquiv.coe_refl, image_id] at hz
    rw [mem_closedBall, dist_zero_right]
    have hcn : ‖c‖ = 2 := by
      rw [hc, norm_smul, PiLp.norm_single]
      norm_num
    calc ‖z‖ ≤ ‖z - c‖ + ‖c‖ := norm_le_norm_sub_add z c
      _ ≤ 1 / 2 + 2 := by rw [hcn, ← dist_eq_norm]; linarith [mem_closedBall.1 hz]
      _ ≤ 3 := by norm_num
  · -- the target point is at depth `1/2 > 1/4`
    rw [Finset.mem_singleton] at hy
    subst hy
    simp only [AffineEquiv.coe_refl, id_eq, image_id]
    have hne : (closedBall c (1 / 2))ᶜ.Nonempty :=
      ⟨(4 : ℝ) • unitVecOne, by
        rw [mem_compl_iff, mem_closedBall, dist_eq_norm, hc, ← sub_smul,
          norm_smul, PiLp.norm_single]
        norm_num⟩
    have : (1 / 2 : ℝ) ≤ infDist c (closedBall c (1 / 2))ᶜ := by
      rw [le_infDist hne]
      intro y hy
      rw [mem_compl_iff, mem_closedBall, not_le, dist_comm] at hy
      exact hy.le
    linarith

end Example

end EmpiricalProcess.ConvexRegression
