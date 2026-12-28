/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.QuantileMap
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Multivariate trimming (van der Vaart and Wellner (2023), §3.10.5.6)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.6, pp. 540–543: Lemma 3.10.34 (Hadamard differentiability of the radius of the trimmed
region) and Example 3.10.35 (its empirical version), with Problem 3.10.11 (p. 547).

## Setting and encoding

`E` is a finite-dimensional real inner product space (the book: `ℝ^d`) and `S^{d−1}` its unit
sphere. The closed half-spaces `H(v, r) = {x : v'x ≤ r}` (`trimHalfSpace`) are indexed by
`(v, r) ∈ S^{d−1} × ℝ`, so `ℓ^∞(ℋ)` is `LInf (S^{d−1} × ℝ)`, and a probability measure `P` is the
element `(v, r) ↦ P(H(v, r))` (`halfSpaceProb`, `halfSpaceCdf`). For any `F` on
`S^{d−1} × ℝ` the trimmed region is `K = ⋂ {H(v, r) : F(v, r) ≥ 1 − α}` (`trimRegion`), its
radius in the direction `u` is `R(u) = inf {r ≥ 0 : ru ∉ K}` (`trimRadius`) and the directional
quantile is `Q(v) = inf {r : F(v, r) ≥ 1 − α}` (`trimQuantile`). The trimming map is
`φ(z) = R_z ∈ ℓ^∞(S^{d−1})` (`trimMap`, `0` when the radius is unbounded), on the domain of
probability measures (`trimDomain`).

## Main declarations

* Geometry of `K`: `isClosed_trimRegion`, `convex_trimRegion`, `trimRadius_smul_mem`
  (`R(u)u ∈ K`), `smul_notMem_trimRegion_of_lt`, `trimRadius_mul_inner_le`, and the first display
  of p. 541, `trimRadius_mul_inner_le_trimQuantile` (`R(u) v'u ≤ Q(v)`).
* The corrected normal (see below): `exists_trimNormal`, `trimNormal`, `trimNormal_spec`,
  `inner_le_of_trimNormal` (it supports `K` at `R(u)u`), the second display of p. 541,
  `trimQuantile_trimNormal` (`R(u) V(u)'u = Q(V(u))`), and the support-function identity
  `isGreatest_trimQuantile_trimNormal` (`Q(V(u)) = h_K(V(u))`).
* Problem 3.10.11: `le_inner_mul_diam`.
* Half-space probabilities: `eventually_halfSpaceProb_le` (upper semicontinuity of
  `(v, r) ↦ P(H(v, r))`), `isClosed_halfSpaceProb_superlevel`, `exists_smul_notMem_trimRegion`,
  `trimMap_halfSpaceCdf_apply`.
* The density condition: `HasDirSlopeAt`, `hasDirSlopeAt_of_hasDerivAt`,
  `continuous_of_hasDirSlopeAt`.
* Lemma 3.10.34: the hypotheses `TrimmingHyp`, the tangent set `trimTangent` (closed:
  `isClosed_trimTangent`), the derivative `trimDeriv` (`continuous_trimDeriv`,
  `isLinearOn_trimDeriv`), and `hadamardDirDiff_trimMap`, `hadamardDiff_trimMap`. Steps of the
  proof: `TrimmingHyp.tendsto_radius_normal` (consistency of `R_t` and of the corrected normals,
  p. 542), `TrimmingHyp.continuous_radius_normal`, `TrimmingHyp.tendsto_quot` (the expansion);
  `tendsto_norm_linf_of_forall_seq` reduces uniform convergence on `S^{d−1}` to sequences.
  The book's tangent set: `halfSpaceRho`, `halfSpaceRho_le`, `TrimmingHyp.measure_hyperplane`,
  `TrimmingHyp.tendsto_measure_symmDiff`, `TrimmingHyp.mem_trimTangent_of_rho`.
* Example 3.10.35: `weakConv_trimMap`.
* Non-vacuity: the uniform law on `[−1/2, 1/2]` with `α = 1/4` (`trimExample_hyp`), for both
  main theorems.

## The proof of Lemma 3.10.34

The book's proof (p. 541) takes for `V_t(u)` the normal of an arbitrary supporting hyperplane to
`K_t` at `R_t(u)u` and derives `R_t(u) V_t(u)'u = Q_t(V_t(u))` from the claim that
`H(v, Q_t(v))` is the smallest half-space with normal `v` containing `K_t`. A quantile
half-space need not touch `K_t` (e.g. for discrete `P_t`), so this can fail. Here `V_t(u)` is
chosen as a unit vector with `P_t(H(V_t(u), R_t(u) V_t(u)'u)) ≥ 1 − α` (`trimNormal`); it exists
for every probability measure with `0 ∈ K_t` (`exists_trimNormal`: half-spaces of mass
`≥ 1 − α` excluding `(R_t(u) + 1/(n+1))u` have a limit point by compactness, whose mass is
`≥ 1 − α` by upper semicontinuity, i.e. Fatou's lemma for the limsup of the indicators), and with
it both displays of p. 541 hold. The rest of the proof is reorganized along sequences
`u_n → u`: the upper bound for `R_t(u_n) − R(u_n)` uses the half-spaces `H(V(u_n), ·)`, the
lower bound the corrected normals of `P_t`; no quantile function `Q_t`, no uniform consistency
of quantiles on all of `S^{d−1}` (Problem 3.10.10) and no absence of atoms of `v'X_t` is needed.
The book applies its density expansion at the directions `V_t(u)`. Primitive compact-region
geometry proves that the regular normal map covers `S^{d−1}` and equal-normal fibers have the
same supporting level (`Statistics/TrimmingDensityGeometry.lean`). Compact proper-map descent
then passes the source's pullback density continuity at every graph point to joint density
continuity at each supporting normal and level; stronger joint continuity is not an input.

## Deviations and generality

* `E` is any finite-dimensional real inner product space; only `0 < α` is assumed (the book:
  `0 < α < 1/2`; `K_P` containing a ball forces `α < 1`).
* Continuity of `R_P` and `V_P` (assumed by the book) is derived
  (`TrimmingHyp.continuous_radius_normal`), as is continuity of `u ↦ p(R(u)u'V(u); V(u))`; the
  uniform bound on the densities is not used. Regularity is the uniqueness of the supporting
  normal at `R(u)u`, with `V(u)` that normal.
* The density condition is `HasDirSlopeAt` at `(V(u), R(u)V(u)'u)`: `r ↦ P(v'X ≤ r)` has slope
  `p(R(u)u'V(u); V(u)) > 0` there, locally uniformly in the direction `v` near `V(u)`. It is
  weaker than the book's hypothesis (`u'X` has a uniformly bounded density `p(·; u)` with
  `p(z; V(u))` positive and continuous in `u` and `z` near `R(u)u'V(u)`). The primitive
  projected-density frontend in `Statistics/TrimmingDensity.lean` derives this interface from
  actual density laws and the source pullback continuity, using proper CDF increment integrals.
  Its interior-form source wrapper retains the upper alpha bound, radius/normal continuity and
  global density bound; its more general core needs neither the upper alpha bound nor radius
  continuity nor the global bound. The empirical consumer preserves the same limit law and
  full finite double-surface covariance. `Statistics/TrimmingDensityExample.lean` supplies an
  actual indicator-density client with endpoint discontinuity and nonzero scalar normal limit.
* The tangent set `trimTangent` consists of the `h` continuous, as functions on
  `S^{d−1} × ℝ`, at the points `(V(u), R(u)V(u)'u)`; it contains every `h` continuous on
  `S^{d−1} × ℝ`, in particular the uniformly continuous ones of Problem 3.10.12. It contains
  the book's tangent set `UC(ℋ, ρ_P)` (`TrimmingHyp.mem_trimTangent_of_rho`, with `ρ_P` the
  standard deviation semimetric `halfSpaceRho`).
* `trimMap` is total on `ℓ^∞(ℋ)`; Problem 3.10.11 is stated as `ε ≤ u'v · diam K` and needs no
  convexity.

## Not formalized

* (Formalized elsewhere.) Problem 3.10.10, not needed by the proof above, is
  `eventually_abs_genInv_sub_genInv_le` in `Statistics/ProductIntegralTwoParam.lean`.
* In Example 3.10.35: the weak convergence `√n(ℙ_n − P) ⇝ 𝔾_P` in `ℓ^∞(ℋ)` (the half-spaces form
  a Vapnik–Červonenkis class), tightness of the limit and the path property are hypotheses of
  `weakConv_trimMap`; they are discharged in `Statistics/DeltaMethodExamplesCLT.lean`
  (`weakConv_trimMap_empirical`). The finite-dimensional laws and the covariance function of
  the limit are in `Statistics/DeltaMethodExamplesStopped.lean`
  (`weakConv_trimMap_empirical_marginals`, `covariance_trimInfl`, in the book's form
  `TrimmingHyp.covariance_trimInfl`); see there also `weakConv_trimmedMean_empirical_gaussian`.
  The derived double-surface covariance, its empirical Gaussian consumer and explicit nonzero
  uniform example are in `Statistics/TrimmedMeanCovariance.lean`,
  `Statistics/TrimmedMeanCovarianceLimit.lean` and
  `Statistics/TrimmedMeanCovarianceExample.lean`.

See also `Statistics/TrimmedMean.lean` for the multivariate trimmed mean `T(P)` of p. 543
(`trimmedMean`, its polar form `trimMeanFun_halfSpaceCdf`, `hadamardDiff_trimmedMeanCdf`,
`weakConv_trimmedMean`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace

section TrimGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option hygiene false in
/-- The unit sphere `S^{d−1}` of `E`, as a type. -/
local notation "𝕊" => ↥(Metric.sphere (0 : E) (1 : ℝ))

/-- The closed half-space `H(v, r) = {x : v'x ≤ r}` (p. 541). -/
def trimHalfSpace (v : E) (r : ℝ) : Set E := {x | ⟪v, x⟫ ≤ r}

theorem isClosed_trimHalfSpace (v : E) (r : ℝ) : IsClosed (trimHalfSpace v r) :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- The trimmed region `K = ⋂ {H(v, r) : F(v, r) ≥ 1 − α}` (p. 540) of a function `F` on the
parameters `(v, r) ∈ S^{d−1} × ℝ` of the closed half-spaces `H(v, r)`; for a probability measure
`P`, `F(v, r) = P(H(v, r))` and this is the book's `K_P`. -/
def trimRegion (α : ℝ) (F : 𝕊 × ℝ → ℝ) : Set E :=
  {x | ∀ q : 𝕊 × ℝ, 1 - α ≤ F q → ⟪(q.1 : E), x⟫ ≤ q.2}

/-- The radius `R(u) = inf {r ≥ 0 : ru ∉ K}` of the trimmed region in the direction `u`
(p. 540). -/
noncomputable def trimRadius (α : ℝ) (F : 𝕊 × ℝ → ℝ) (u : 𝕊) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ r • (u : E) ∉ trimRegion α F}

/-- The directional quantile `Q(v) = inf {r : F(v, r) ≥ 1 − α}` (p. 541; the book restricts to
`r ≥ 0`, which changes nothing when `0 ∈ K`). -/
noncomputable def trimQuantile (α : ℝ) (F : 𝕊 × ℝ → ℝ) (v : 𝕊) : ℝ :=
  sInf {r : ℝ | 1 - α ≤ F (v, r)}

variable {α : ℝ} {F : 𝕊 × ℝ → ℝ}

theorem isClosed_trimRegion : IsClosed (trimRegion α F) := by
  have : trimRegion α F = ⋂ q ∈ {q : 𝕊 × ℝ | 1 - α ≤ F q}, trimHalfSpace (q.1 : E) q.2 := by
    ext x; simp [trimRegion, trimHalfSpace]
  rw [this]
  exact isClosed_biInter fun q _ => isClosed_trimHalfSpace _ _

theorem convex_trimRegion : Convex ℝ (trimRegion α F) := by
  intro x hx y hy a b ha hb hab q hq
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc a * ⟪(q.1 : E), x⟫ + b * ⟪(q.1 : E), y⟫ ≤ a * q.2 + b * q.2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx q hq) ha)
          (mul_le_mul_of_nonneg_left (hy q hq) hb)
    _ = q.2 := by rw [← add_mul, hab, one_mul]

/-- Every half-space of mass at least `1 − α` contains `K`. -/
theorem inner_le_of_mem_trimRegion {x : E} (hx : x ∈ trimRegion α F) {v : 𝕊} {r : ℝ}
    (hv : 1 - α ≤ F (v, r)) : ⟪(v : E), x⟫ ≤ r :=
  hx (v, r) hv

omit [InnerProductSpace ℝ E] in
theorem norm_coe_sphere (v : 𝕊) : ‖(v : E)‖ = 1 := by
  simp

theorem inner_coe_sphere_le (v u : 𝕊) : ⟪(v : E), (u : E)⟫ ≤ 1 := by
  have := real_inner_le_norm (v : E) (u : E)
  rwa [norm_coe_sphere, norm_coe_sphere, one_mul] at this

/-- If `K` contains the closed ball of radius `ε`, then every half-space `H(v, r)` of mass at
least `1 − α` has `r ≥ ε`. -/
theorem le_of_closedBall_subset_trimRegion {ε : ℝ} (hε : 0 ≤ ε)
    (hball : closedBall (0 : E) ε ⊆ trimRegion α F) {v : 𝕊} {r : ℝ} (hv : 1 - α ≤ F (v, r)) :
    ε ≤ r := by
  have hmem : ε • (v : E) ∈ closedBall (0 : E) ε := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_coe_sphere, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hε]
  have := inner_le_of_mem_trimRegion (hball hmem) hv
  rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_coe_sphere, one_pow,
    mul_one] at this

section Radius

variable {u : 𝕊}

theorem trimRadius_nonneg (hne : {r : ℝ | 0 ≤ r ∧ r • (u : E) ∉ trimRegion α F}.Nonempty) :
    0 ≤ trimRadius α F u :=
  le_csInf hne fun _ hr => hr.1

theorem trimRadius_le {r : ℝ} (hr : 0 ≤ r) (hru : r • (u : E) ∉ trimRegion α F) :
    trimRadius α F u ≤ r :=
  csInf_le ⟨0, fun _ hs => hs.1⟩ ⟨hr, hru⟩

theorem smul_mem_trimRegion_of_lt {r : ℝ} (hr : 0 ≤ r) (hrR : r < trimRadius α F u) :
    r • (u : E) ∈ trimRegion α F := by
  by_contra h
  exact absurd (trimRadius_le hr h) (not_le.2 hrR)

/-- The boundary point `R(u)u` lies in `K` (closedness of `K`). -/
theorem trimRadius_smul_mem (h0 : (0 : E) ∈ trimRegion α F)
    (hne : {r : ℝ | 0 ≤ r ∧ r • (u : E) ∉ trimRegion α F}.Nonempty) :
    trimRadius α F u • (u : E) ∈ trimRegion α F := by
  set R := trimRadius α F u
  rcases (trimRadius_nonneg hne).eq_or_lt with h | h
  · rw [show R = 0 from h.symm, zero_smul]; exact h0
  · have ht : Tendsto (fun r : ℝ => r • (u : E)) (𝓝[<] R) (𝓝 (R • (u : E))) :=
      ((continuous_id.smul continuous_const).tendsto R).mono_left nhdsWithin_le_nhds
    refine isClosed_trimRegion.mem_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT h] with r hr
    exact smul_mem_trimRegion_of_lt hr.1.le hr.2

/-- Beyond the boundary point, the ray leaves `K` (convexity and `0 ∈ K`). -/
theorem smul_notMem_trimRegion_of_lt (h0 : (0 : E) ∈ trimRegion α F)
    (hne : {r : ℝ | 0 ≤ r ∧ r • (u : E) ∉ trimRegion α F}.Nonempty) {r : ℝ}
    (hr : trimRadius α F u < r) :
    r • (u : E) ∉ trimRegion α F := by
  intro hmem
  obtain ⟨s, ⟨hs0, hsK⟩, hsr⟩ := exists_lt_of_csInf_lt hne hr
  have hr0 : 0 < r := lt_of_le_of_lt hs0 hsr
  apply hsK
  have := convex_trimRegion.smul_mem_of_zero_mem h0 hmem
    ⟨div_nonneg hs0 hr0.le, (div_le_one hr0).2 hsr.le⟩
  rwa [smul_smul, div_mul_cancel₀ _ hr0.ne'] at this

/-- `R(u) v'u ≤ r` for every half-space `H(v, r)` of mass at least `1 − α`. -/
theorem trimRadius_mul_inner_le (h0 : (0 : E) ∈ trimRegion α F)
    (hne : {r : ℝ | 0 ≤ r ∧ r • (u : E) ∉ trimRegion α F}.Nonempty) {v : 𝕊} {r : ℝ}
    (hv : 1 - α ≤ F (v, r)) : trimRadius α F u * ⟪(v : E), (u : E)⟫ ≤ r := by
  have := inner_le_of_mem_trimRegion (trimRadius_smul_mem h0 hne) hv
  rwa [real_inner_smul_right] at this

/-- **The first display on p. 541**: `R(u) v'u ≤ Q(v)` for all `u, v`. -/
theorem trimRadius_mul_inner_le_trimQuantile (h0 : (0 : E) ∈ trimRegion α F)
    (hne : {r : ℝ | 0 ≤ r ∧ r • (u : E) ∉ trimRegion α F}.Nonempty) {v : 𝕊}
    (hQ : {r : ℝ | 1 - α ≤ F (v, r)}.Nonempty) :
    trimRadius α F u * ⟪(v : E), (u : E)⟫ ≤ trimQuantile α F v :=
  le_csInf hQ fun _ hr => trimRadius_mul_inner_le h0 hne hr

end Radius

/-- **The corrected choice of the normal** `V_t(u)` (proof of Lemma 3.10.34, p. 541): a unit
vector `v` such that `H(v, R(u) v'u)` has mass at least `1 − α` (`exists_trimNormal`; `u` itself
if there is none). -/
noncomputable def trimNormal (α : ℝ) (F : 𝕊 × ℝ → ℝ) (u : 𝕊) : 𝕊 := by
  classical
  exact if h : ∃ v : 𝕊, 1 - α ≤ F (v, trimRadius α F u * ⟪(v : E), (u : E)⟫) then h.choose
    else u

section Normal

variable [FiniteDimensional ℝ E]

/-- **Existence of a quantile supporting half-space** (the corrected choice of `V_t(u)` in the
proof of Lemma 3.10.34, p. 541): if the set of half-spaces of mass at least `1 − α` is closed in
`(v, r)` (true for probability measures, `isClosed_halfSpaceProb_superlevel`), `0 ∈ K` and `K` is
bounded in the direction `u`, then some half-space `H(v, R(u) v'u)` has mass at least `1 − α`. It
supports `K` at `R(u)u`. Proof: half-spaces `H(v_n, r_n)` of mass `≥ 1 − α` excluding
`(R(u) + 1/(n+1))u` have a limit point `(v, r)` by compactness; it has mass `≥ 1 − α` by
closedness and `r ≤ R(u) v'u`, while `R(u)u ∈ K` gives `r ≥ R(u) v'u`. -/
theorem exists_trimNormal (hcl : IsClosed {q : 𝕊 × ℝ | 1 - α ≤ F q})
    (h0 : (0 : E) ∈ trimRegion α F) {u : 𝕊}
    (hne : {r : ℝ | 0 ≤ r ∧ r • (u : E) ∉ trimRegion α F}.Nonempty) :
    ∃ v : 𝕊, 1 - α ≤ F (v, trimRadius α F u * ⟪(v : E), (u : E)⟫) := by
  set R := trimRadius α F u with hR
  have hR0 : 0 ≤ R := trimRadius_nonneg hne
  have hex : ∀ n : ℕ, ∃ q : 𝕊 × ℝ, 1 - α ≤ F q ∧
      q.2 < ⟪(q.1 : E), (R + 1 / ((n : ℝ) + 1)) • (u : E)⟫ := by
    intro n
    have hlt : R < R + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    have := smul_notMem_trimRegion_of_lt h0 hne hlt
    simp only [trimRegion, mem_ofPred_eq, not_forall, not_le, exists_prop] at this
    exact this
  choose q hqF hqlt using hex
  have hq0 : ∀ n, 0 ≤ (q n).2 := fun n => by
    have := inner_le_of_mem_trimRegion h0 (hqF n)
    rwa [inner_zero_right] at this
  have hq1 : ∀ n, (q n).2 ≤ R + 1 := fun n => by
    have h1 := hqlt n
    rw [real_inner_smul_right] at h1
    have h2 := inner_coe_sphere_le (q n).1 u
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    have h4 : 0 ≤ R + 1 / ((n : ℝ) + 1) := by positivity
    nlinarith
  have hK : IsCompact ((univ : Set 𝕊) ×ˢ Icc (0 : ℝ) (R + 1)) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨⟨v, r⟩, -, φ, hφ, hlim⟩ := hK.tendsto_subseq fun n => ⟨mem_univ _, hq0 n, hq1 n⟩
  have hvr : 1 - α ≤ F (v, r) :=
    hcl.mem_of_tendsto hlim (Eventually.of_forall fun n => hqF (φ n))
  have h1 : Tendsto (fun n => ((q (φ n)).1 : E)) atTop (𝓝 (v : E)) :=
    (continuous_subtypeVal.tendsto v).comp ((continuous_fst.tendsto _).comp hlim)
  have h2 : Tendsto (fun n => (q (φ n)).2) atTop (𝓝 r) :=
    (continuous_snd.tendsto _).comp hlim
  have h3 : Tendsto (fun n => R + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (R + 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  rw [add_zero] at h3
  have h4 : Tendsto (fun n => ⟪((q (φ n)).1 : E), (R + 1 / ((φ n : ℝ) + 1)) • (u : E)⟫) atTop
      (𝓝 ⟪(v : E), R • (u : E)⟫) := h1.inner (h3.smul_const _)
  have hle : r ≤ ⟪(v : E), R • (u : E)⟫ :=
    le_of_tendsto_of_tendsto' h2 h4 fun n => (hqlt (φ n)).le
  rw [real_inner_smul_right] at hle
  have hge : R * ⟪(v : E), (u : E)⟫ ≤ r := trimRadius_mul_inner_le h0 hne hvr
  exact ⟨v, by rwa [le_antisymm hle hge] at hvr⟩

theorem trimNormal_spec (hcl : IsClosed {q : 𝕊 × ℝ | 1 - α ≤ F q})
    (h0 : (0 : E) ∈ trimRegion α F) {u : 𝕊}
    (hne : {r : ℝ | 0 ≤ r ∧ r • (u : E) ∉ trimRegion α F}.Nonempty) :
    1 - α ≤ F (trimNormal α F u, trimRadius α F u * ⟪(trimNormal α F u : E), (u : E)⟫) := by
  have h := exists_trimNormal hcl h0 hne
  simp only [trimNormal, h, ↓reduceDIte]
  exact h.choose_spec

/-- `H(V(u), R(u) V(u)'u)` with the corrected normal `V(u) = trimNormal α F u` supports `K` at
`R(u)u`. -/
theorem inner_le_of_trimNormal (hcl : IsClosed {q : 𝕊 × ℝ | 1 - α ≤ F q})
    (h0 : (0 : E) ∈ trimRegion α F) {u : 𝕊}
    (hne : {r : ℝ | 0 ≤ r ∧ r • (u : E) ∉ trimRegion α F}.Nonempty) {x : E}
    (hx : x ∈ trimRegion α F) :
    ⟪(trimNormal α F u : E), x⟫ ≤ trimRadius α F u * ⟪(trimNormal α F u : E), (u : E)⟫ :=
  inner_le_of_mem_trimRegion hx (trimNormal_spec hcl h0 hne)

/-- **The second display on p. 541**, `R(u) V(u)'u = Q(V(u))`, for the corrected normal
`V(u) = trimNormal α F u`. -/
theorem trimQuantile_trimNormal (hcl : IsClosed {q : 𝕊 × ℝ | 1 - α ≤ F q})
    (h0 : (0 : E) ∈ trimRegion α F) {u : 𝕊}
    (hne : {r : ℝ | 0 ≤ r ∧ r • (u : E) ∉ trimRegion α F}.Nonempty) :
    trimQuantile α F (trimNormal α F u) =
      trimRadius α F u * ⟪(trimNormal α F u : E), (u : E)⟫ := by
  have hs := trimNormal_spec hcl h0 hne
  refine le_antisymm (csInf_le ⟨_, fun r hr => trimRadius_mul_inner_le h0 hne hr⟩ hs) ?_
  exact trimRadius_mul_inner_le_trimQuantile h0 hne ⟨_, hs⟩

/-- **The support-function identity** behind the proof of Lemma 3.10.34 (p. 541): with the
corrected normal `v = trimNormal α F u`, the quantile `Q(v)` is the maximum of `x ↦ v'x` over
`K`, attained at `R(u)u`; that is, `Q(v) = h_K(v)`. (For an arbitrary normal of a supporting
hyperplane this can fail.) -/
theorem isGreatest_trimQuantile_trimNormal (hcl : IsClosed {q : 𝕊 × ℝ | 1 - α ≤ F q})
    (h0 : (0 : E) ∈ trimRegion α F) {u : 𝕊}
    (hne : {r : ℝ | 0 ≤ r ∧ r • (u : E) ∉ trimRegion α F}.Nonempty) :
    IsGreatest ((fun x => ⟪(trimNormal α F u : E), x⟫) '' trimRegion α F)
      (trimQuantile α F (trimNormal α F u)) := by
  rw [trimQuantile_trimNormal hcl h0 hne]
  refine ⟨⟨_, trimRadius_smul_mem h0 hne, real_inner_smul_right _ _ _⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact inner_le_of_trimNormal hcl h0 hne hx

end Normal

/-- **Problem 3.10.11** (p. 547): if `K` is bounded, contains the closed ball of radius `ε > 0`
around the origin, and `H(v, ρ v'u)` (`v` a unit vector) contains `K` and supports it at the
point `ρu ∈ K` (`ρ ≥ 0`), then `u'v ≥ ε / diam K`, in the form `ε ≤ u'v · diam K`. No convexity
is needed. -/
theorem le_inner_mul_diam {K : Set E} (hK : Bornology.IsBounded K) {ε : ℝ} (hε : 0 < ε)
    (hball : closedBall (0 : E) ε ⊆ K) {u v : 𝕊} {ρ : ℝ} (hρ : 0 ≤ ρ) (hmem : ρ • (u : E) ∈ K)
    (hsupp : ∀ x ∈ K, ⟪(v : E), x⟫ ≤ ρ * ⟪(v : E), (u : E)⟫) :
    ε ≤ ⟪(u : E), (v : E)⟫ * diam K := by
  have hεv : ε • (v : E) ∈ K := hball (by
    rw [mem_closedBall_zero_iff, norm_smul, norm_coe_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos hε])
  have h1 := hsupp _ hεv
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_coe_sphere, one_pow,
    mul_one] at h1
  have h0 : (0 : E) ∈ K := hball (mem_closedBall_self hε.le)
  have hρd : ρ ≤ diam K := by
    have := dist_le_diam_of_mem hK hmem h0
    rwa [dist_zero_right, norm_smul, norm_coe_sphere, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hρ] at this
  have hpos : 0 < ⟪(v : E), (u : E)⟫ := by
    by_contra hc
    push Not at hc
    nlinarith
  rw [real_inner_comm]
  nlinarith

section Measure

variable [MeasurableSpace E] [BorelSpace E]

/-- The half-space probabilities `F_P(v, r) = P(H(v, r))`, `(v, r) ∈ S^{d−1} × ℝ`. -/
noncomputable def halfSpaceProb (μ : Measure E) (q : 𝕊 × ℝ) : ℝ :=
  (μ (trimHalfSpace (q.1 : E) q.2)).toReal

/-- A probability measure as an element of `ℓ^∞(ℋ)` (p. 540), with the closed half-spaces
`ℋ` indexed by `(v, r) ∈ S^{d−1} × ℝ`. -/
noncomputable def halfSpaceCdf (μ : Measure E) : LInf (𝕊 × ℝ) :=
  linfOfFun (halfSpaceProb μ)

variable (E) in
/-- The domain `𝓜 ⊂ ℓ^∞(ℋ)` of the trimming functional: the probability measures on `E`. -/
def trimDomain : Set (LInf (𝕊 × ℝ)) :=
  {z | ∃ μ : Measure E, IsProbabilityMeasure μ ∧ halfSpaceCdf μ = z}

variable {μ : Measure E}

omit [BorelSpace E] in
theorem halfSpaceProb_nonneg (μ : Measure E) (q : 𝕊 × ℝ) : 0 ≤ halfSpaceProb μ q :=
  ENNReal.toReal_nonneg

omit [BorelSpace E] in
theorem halfSpaceProb_le_one [IsProbabilityMeasure μ] (q : 𝕊 × ℝ) : halfSpaceProb μ q ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

omit [BorelSpace E] in
theorem coe_halfSpaceCdf [IsProbabilityMeasure μ] : ⇑(halfSpaceCdf μ) = halfSpaceProb μ :=
  funext fun q => linfOfFun_apply (M := 1) (fun q' => by
    rw [abs_of_nonneg (halfSpaceProb_nonneg μ q')]; exact halfSpaceProb_le_one q') q

omit [BorelSpace E] in
theorem halfSpaceCdf_mem_trimDomain [IsProbabilityMeasure μ] :
    halfSpaceCdf μ ∈ trimDomain E :=
  ⟨μ, inferInstance, rfl⟩

omit [BorelSpace E] in
theorem halfSpaceProb_mono [IsFiniteMeasure μ] (v : 𝕊) {r r' : ℝ} (h : r ≤ r') :
    halfSpaceProb μ (v, r) ≤ halfSpaceProb μ (v, r') :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ hx => le_trans hx h)

/-- **Upper semicontinuity** of `(v, r) ↦ P(H(v, r))` (the Fatou step of the corrected
argument): along `(v_n, r_n) → (v, r)`, eventually `P(H(v_n, r_n)) ≤ P(H(v, r)) + η`. The
`limsup` of the half-spaces is contained in `H(v, r)`. -/
theorem eventually_halfSpaceProb_le [IsFiniteMeasure μ] {q : ℕ → 𝕊 × ℝ} {q₀ : 𝕊 × ℝ}
    (hq : Tendsto q atTop (𝓝 q₀)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, halfSpaceProb μ (q n) ≤ halfSpaceProb μ q₀ + η := by
  set H : ℕ → Set E := fun n => trimHalfSpace ((q n).1 : E) (q n).2 with hH
  set A : ℕ → Set E := fun N => ⋃ n, ⋃ (_ : N ≤ n), H n with hA
  have hAm : ∀ N, NullMeasurableSet (A N) μ := fun N =>
    (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      (isClosed_trimHalfSpace _ _).measurableSet).nullMeasurableSet
  have hAanti : Antitone A := fun N M hNM x hx => by
    simp only [hA, mem_iUnion] at hx ⊢
    obtain ⟨n, hn, hx⟩ := hx
    exact ⟨n, hNM.trans hn, hx⟩
  have hlim := tendsto_measure_iInter_atTop hAm hAanti ⟨0, measure_ne_top _ _⟩
  have hsub : (⋂ N, A N) ⊆ trimHalfSpace (q₀.1 : E) q₀.2 := by
    intro x hx
    simp only [hA, hH, mem_iInter, mem_iUnion] at hx
    have hfr : ∃ᶠ n in atTop, ⟪((q n).1 : E), x⟫ ≤ (q n).2 :=
      frequently_atTop.2 fun N => by
        obtain ⟨n, hn, hx⟩ := hx N
        exact ⟨n, hn, hx⟩
    have ht : Tendsto (fun n => ⟪((q n).1 : E), x⟫ - (q n).2) atTop
        (𝓝 (⟪(q₀.1 : E), x⟫ - q₀.2)) :=
      (((continuous_subtypeVal.tendsto _).comp ((continuous_fst.tendsto _).comp hq)).inner
        tendsto_const_nhds).sub ((continuous_snd.tendsto _).comp hq)
    show ⟪(q₀.1 : E), x⟫ ≤ q₀.2
    by_contra hc
    push Not at hc
    have hev := ht.eventually (lt_mem_nhds (sub_pos.2 hc))
    obtain ⟨n, h1, h2⟩ := (hfr.and_eventually hev).exists
    linarith
  have hlt : μ (⋂ N, A N) < μ (trimHalfSpace (q₀.1 : E) q₀.2) + ENNReal.ofReal η :=
    lt_of_le_of_lt (measure_mono hsub)
      (ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hη).ne')
  filter_upwards [(tendsto_order.1 hlim).2 _ hlt] with N hN
  have h1 : μ (H N) ≤ μ (A N) := measure_mono fun x hx => mem_iUnion₂.2 ⟨N, le_rfl, hx⟩
  have h2 : μ (H N) ≤ μ (trimHalfSpace (q₀.1 : E) q₀.2) + ENNReal.ofReal η :=
    h1.trans (le_of_lt hN)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
    ENNReal.ofReal_ne_top⟩) h2
  rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hη.le] at this

/-- The half-spaces of mass at least `c` form a closed set of parameters `(v, r)`. -/
theorem isClosed_halfSpaceProb_superlevel [IsFiniteMeasure μ] (c : ℝ) :
    IsClosed {q : 𝕊 × ℝ | c ≤ halfSpaceProb μ q} := by
  refine IsSeqClosed.isClosed fun q q₀ hq hlim => ?_
  show c ≤ halfSpaceProb μ q₀
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨n, hn⟩ := (eventually_halfSpaceProb_le (μ := μ) hlim hη).exists
  exact (hq n).trans hn

omit [BorelSpace E] in
/-- For `α > 0` there is `M ≥ 0` with `P(H(v, M)) ≥ 1 − α` for every `v`, so the trimmed
region of a probability measure lies in the ball of radius `M`. -/
theorem exists_halfSpaceProb_ge [IsProbabilityMeasure μ] (hα : 0 < α) :
    ∃ M : ℕ, ∀ v : 𝕊, 1 - α ≤ halfSpaceProb μ (v, M) := by
  have hlim : Tendsto (fun n : ℕ => μ (closedBall (0 : E) n)) atTop
      (𝓝 (μ (⋃ n : ℕ, closedBall (0 : E) n))) :=
    tendsto_measure_iUnion_atTop fun n m hnm =>
      closedBall_subset_closedBall (by exact_mod_cast hnm)
  rw [iUnion_closedBall_nat, measure_univ] at hlim
  have h1 : ENNReal.ofReal (1 - α) < 1 := by
    rw [ENNReal.ofReal_lt_one]; linarith
  obtain ⟨M, hM⟩ := ((tendsto_order.1 hlim).1 _ h1).exists
  refine ⟨M, fun v => ?_⟩
  have hsub : closedBall (0 : E) M ⊆ trimHalfSpace (v : E) M := fun x hx => by
    have := real_inner_le_norm (v : E) x
    rw [norm_coe_sphere, one_mul] at this
    exact this.trans (mem_closedBall_zero_iff.1 hx)
  have := hM.le.trans (measure_mono hsub)
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 this

omit [BorelSpace E] in
/-- The trimmed region of a probability measure is bounded: some `B ≥ 0` has `Bu ∉ K` for all
`u` (for `α > 0`). -/
theorem exists_smul_notMem_trimRegion [IsProbabilityMeasure μ] (hα : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : 𝕊, B • (u : E) ∉ trimRegion α (halfSpaceProb μ) := by
  obtain ⟨M, hM⟩ := exists_halfSpaceProb_ge (μ := μ) hα
  refine ⟨M + 1, by positivity, fun u hu => ?_⟩
  have := inner_le_of_mem_trimRegion hu (hM u)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_coe_sphere, one_pow,
    mul_one] at this
  linarith

omit [BorelSpace E] in
theorem exists_trimRadius_ne [IsProbabilityMeasure μ] (hα : 0 < α) (u : 𝕊) :
    {r : ℝ | 0 ≤ r ∧ r • (u : E) ∉ trimRegion α (halfSpaceProb μ)}.Nonempty := by
  obtain ⟨B, hB, h⟩ := exists_smul_notMem_trimRegion (μ := μ) hα
  exact ⟨B, hB, h u⟩

/-- The trimming functional `φ(P)(u) = R_P(u)` (p. 540), as a map `ℓ^∞(ℋ) → ℓ^∞(S^{d−1})`
(`0` when the radius function is unbounded). -/
noncomputable def trimMap (α : ℝ) (z : LInf (𝕊 × ℝ)) : LInf 𝕊 :=
  linfOfFun (trimRadius α ⇑z)

omit [BorelSpace E] in
theorem trimMap_halfSpaceCdf_apply [IsProbabilityMeasure μ] (hα : 0 < α) (u : 𝕊) :
    trimMap α (halfSpaceCdf μ) u = trimRadius α (halfSpaceProb μ) u := by
  obtain ⟨B, hB, h⟩ := exists_smul_notMem_trimRegion (μ := μ) hα
  rw [trimMap, coe_halfSpaceCdf]
  refine linfOfFun_apply (M := B) (fun w => ?_) u
  rw [abs_of_nonneg (trimRadius_nonneg ⟨B, hB, h w⟩)]
  exact trimRadius_le hB (h w)

end Measure

section Slope

/-- **The density condition** of Lemma 3.10.34, in the form used by the proof: `r ↦ G(v, r)` has
slope `c` at `r₀`, locally uniformly in the direction `v` near `v₀`, in the strict sense
`|G(v, r') − G(v, r) − c(r' − r)| ≤ η|r' − r|` for `v` near `v₀` and `r, r'` near `r₀`. For
`G(v, r) = P(v'X ≤ r)` it holds with `c = p(r₀; v₀)` when `v'X` has a density `p(·; v)` that is
jointly continuous in `(v, z)` near `(v₀, r₀)` (`hasDirSlopeAt_of_hasDerivAt`). -/
def HasDirSlopeAt (G : 𝕊 × ℝ → ℝ) (v₀ : 𝕊) (r₀ c : ℝ) : Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ v : 𝕊, dist v v₀ < δ → ∀ r r' : ℝ, |r - r₀| < δ → |r' - r₀| < δ →
    |G (v, r') - G (v, r) - c * (r' - r)| ≤ η * |r' - r|

omit [InnerProductSpace ℝ E] in
theorem HasDirSlopeAt.eventually_le {G : 𝕊 × ℝ → ℝ} {v₀ : 𝕊} {r₀ c : ℝ}
    (hG : HasDirSlopeAt G v₀ r₀ c) {v : ℕ → 𝕊} {r r' : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 v₀))
    (hr : Tendsto r atTop (𝓝 r₀)) (hr' : Tendsto r' atTop (𝓝 r₀)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, |G (v n, r' n) - G (v n, r n) - c * (r' n - r n)| ≤ η * |r' n - r n| := by
  obtain ⟨δ, hδ, h⟩ := hG η hη
  filter_upwards [hv.eventually (ball_mem_nhds v₀ hδ), hr.eventually (ball_mem_nhds r₀ hδ),
    hr'.eventually (ball_mem_nhds r₀ hδ)] with n h1 h2 h3
  rw [Real.dist_eq] at h2 h3
  exact h _ h1 _ _ h2 h3

omit [InnerProductSpace ℝ E] in
/-- The slope in `HasDirSlopeAt` is continuous along a continuous curve `u ↦ (V(u), z(u))` on
which the condition holds (the book assumes this continuity, p. 541;
it follows from `HasDirSlopeAt`). -/
theorem continuous_of_hasDirSlopeAt {G : 𝕊 × ℝ → ℝ} {V : 𝕊 → 𝕊} {z P : 𝕊 → ℝ}
    (hV : Continuous V) (hz : Continuous z) (hG : ∀ u, HasDirSlopeAt G (V u) (z u) (P u)) :
    Continuous P := by
  refine Metric.continuous_iff.2 fun u₀ ε hε => ?_
  obtain ⟨δ₀, hδ₀, h₀⟩ := hG u₀ (ε / 3) (by positivity)
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuous_iff.1 hV u₀ δ₀ hδ₀
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuous_iff.1 hz u₀ (δ₀ / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha => ?_⟩
  have hVa := h₁ a (lt_of_lt_of_le ha (min_le_left _ _))
  have hza := h₂ a (lt_of_lt_of_le ha (min_le_right _ _))
  rw [Real.dist_eq] at hza
  have hz' := abs_lt.1 hza
  obtain ⟨δa, hδa, ha'⟩ := hG a (ε / 3) (by positivity)
  set κ := min δa (δ₀ / 2) / 2 with hκ
  have hm1 := min_le_left δa (δ₀ / 2)
  have hm2 := min_le_right δa (δ₀ / 2)
  have hm0 : 0 < min δa (δ₀ / 2) := lt_min hδa (by positivity)
  have hκ0 : 0 < κ := by positivity
  have e1 := ha' (V a) (by rw [dist_self]; exact hδa) (z a) (z a + κ) (by simpa using hδa)
    (by rw [add_sub_cancel_left, abs_of_pos hκ0]; linarith)
  have e2 := h₀ (V a) hVa (z a) (z a + κ) (abs_lt.2 ⟨by linarith, by linarith⟩)
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [add_sub_cancel_left, abs_of_pos hκ0] at e1 e2
  have f1 := abs_le.1 e1
  have f2 := abs_le.1 e2
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith


omit [InnerProductSpace ℝ E] in
/-- **The density condition from a continuous density**: if `r ↦ G(v, r)` has derivative
`g(v, r)` for `(v, r)` near `(v₀, r₀)` and `g` is continuous at `(v₀, r₀)`, then
`HasDirSlopeAt G v₀ r₀ (g (v₀, r₀))` (mean value theorem). For `G(v, r) = P(v'X ≤ r)` this is
the case of a density `p(·; v)` of `v'X` jointly continuous near `(v₀, r₀)`. -/
theorem hasDirSlopeAt_of_hasDerivAt {G g : 𝕊 × ℝ → ℝ} {v₀ : 𝕊} {r₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hd : ∀ v : 𝕊, dist v v₀ < δ₀ → ∀ r, |r - r₀| < δ₀ →
      HasDerivAt (fun s => G (v, s)) (g (v, r)) r)
    (hg : ContinuousAt g (v₀, r₀)) : HasDirSlopeAt G v₀ r₀ (g (v₀, r₀)) := by
  intro η hη
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.1 hg η hη
  set δ := min δ₀ (δ₁ / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hδ0 : δ ≤ δ₀ := min_le_left _ _
  have hδ1 : δ ≤ δ₁ / 2 := min_le_right _ _
  refine ⟨δ, hδ, fun v hv r r' hr hr' => ?_⟩
  have key : ∀ a b : ℝ, a < b → |a - r₀| < δ → |b - r₀| < δ →
      |G (v, b) - G (v, a) - g (v₀, r₀) * (b - a)| ≤ η * |b - a| := by
    intro a b hab ha hb
    have ha' := abs_lt.1 ha
    have hb' := abs_lt.1 hb
    have hIcc : ∀ x ∈ Icc a b, |x - r₀| < δ₀ := fun x hx =>
      abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun s => G (v, s)) (fun s => g (v, s))
      hab (fun x hx => (hd v (lt_of_lt_of_le hv hδ0) x (hIcc x hx)).continuousAt.continuousWithinAt)
      (fun x hx => hd v (lt_of_lt_of_le hv hδ0) x (hIcc x (Ioo_subset_Icc_self hx)))
    have hdist : dist (v, ξ) (v₀, r₀) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq]
      refine max_lt (by linarith) (abs_lt.2 ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
    have hgξ := h₁ hdist
    rw [Real.dist_eq] at hgξ
    have hba : 0 < b - a := sub_pos.2 hab
    have e : G (v, b) - G (v, a) = g (v, ξ) * (b - a) := by
      rw [hξeq]; field_simp
    rw [e, ← sub_mul, abs_mul, abs_of_pos hba]
    exact mul_le_mul_of_nonneg_right hgξ.le hba.le
  rcases lt_trichotomy r r' with hlt | heq | hgt
  · exact key r r' hlt hr hr'
  · subst heq; simp
  · have := key r' r hgt hr' hr
    have e : G (v, r') - G (v, r) - g (v₀, r₀) * (r' - r) =
        -(G (v, r) - G (v, r') - g (v₀, r₀) * (r - r')) := by ring
    rw [e, abs_neg, abs_sub_comm r' r]
    exact this

end Slope

/-- The level `R(u) V(u)'u` of the half-space `H_P(u) = H(V(u), R(u) V(u)'u)` (p. 541). -/
def trimLevel (R : 𝕊 → ℝ) (V : 𝕊 → 𝕊) (u : 𝕊) : ℝ := R u * ⟪(V u : E), (u : E)⟫

/-- The tangent set of Lemma 3.10.34: the `h ∈ ℓ^∞(ℋ)` continuous, as functions of
`(v, r) ∈ S^{d−1} × ℝ`, at the parameters `(V(u), R(u) V(u)'u)` of the half-spaces `H_P(u)`. It
contains the uniformly continuous `h` of Problem 3.10.12. -/
def trimTangent (R : 𝕊 → ℝ) (V : 𝕊 → 𝕊) : Submodule ℝ (LInf (𝕊 × ℝ)) where
  carrier := {h | ∀ u, ContinuousAt (⇑h) (V u, trimLevel R V u)}
  add_mem' := fun ha hb u => by rw [FunLike.coe_add]; exact (ha u).add (hb u)
  zero_mem' := fun u => by rw [FunLike.coe_zero]; exact continuousAt_const
  smul_mem' := fun c h hh u => by rw [FunLike.coe_smul]; exact (hh u).const_smul c

/-- **The derivative** of Lemma 3.10.34 (p. 541):
`φ'_P(h)(u) = −h(H_P(u)) / (u'V_P(u) p(u'V_P(u) R_P(u); V_P(u)))`. -/
noncomputable def trimDeriv (R : 𝕊 → ℝ) (V : 𝕊 → 𝕊) (p : 𝕊 → ℝ → ℝ) (h : LInf (𝕊 × ℝ)) :
    LInf 𝕊 :=
  linfOfFun fun u => -h (V u, trimLevel R V u) /
    (⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel R V u))

section Deriv

variable {R : 𝕊 → ℝ} {V : 𝕊 → 𝕊} {p : 𝕊 → ℝ → ℝ} {m : ℝ}

theorem trimDeriv_apply (hm : 0 < m)
    (hden : ∀ u, m ≤ ⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel R V u)) (h : LInf (𝕊 × ℝ))
    (u : 𝕊) :
    trimDeriv R V p h u = -h (V u, trimLevel R V u) /
      (⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel R V u)) := by
  refine linfOfFun_apply (M := ‖h‖ / m) (fun w => ?_) u
  have hd := hden w
  have hpos := lt_of_lt_of_le hm hd
  rw [abs_div, abs_neg, abs_of_pos hpos]
  calc |h (V w, trimLevel R V w)| / (⟪(V w : E), (w : E)⟫ * p (V w) (trimLevel R V w))
      ≤ ‖h‖ / (⟪(V w : E), (w : E)⟫ * p (V w) (trimLevel R V w)) := by
        gcongr; exact abs_apply_le_norm h _
    _ ≤ ‖h‖ / m := by gcongr

theorem trimDeriv_sub (hm : 0 < m)
    (hden : ∀ u, m ≤ ⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel R V u)) (h k : LInf (𝕊 × ℝ)) :
    trimDeriv R V p h - trimDeriv R V p k = trimDeriv R V p (h - k) := by
  refine lp.ext (funext fun u => ?_)
  rw [FunLike.coe_sub, Pi.sub_apply, trimDeriv_apply hm hden, trimDeriv_apply hm hden,
    trimDeriv_apply hm hden, FunLike.coe_sub, Pi.sub_apply]
  ring

theorem norm_trimDeriv_le (hm : 0 < m)
    (hden : ∀ u, m ≤ ⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel R V u)) (h : LInf (𝕊 × ℝ)) :
    ‖trimDeriv R V p h‖ ≤ ‖h‖ / m := by
  refine lp.norm_le_of_forall_le (by positivity) fun u => ?_
  have hd := hden u
  have hpos := lt_of_lt_of_le hm hd
  rw [trimDeriv_apply hm hden, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hpos]
  calc |h (V u, trimLevel R V u)| / (⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel R V u))
      ≤ ‖h‖ / (⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel R V u)) := by
        gcongr; exact abs_apply_le_norm h _
    _ ≤ ‖h‖ / m := by gcongr

/-- The derivative is Lipschitz, hence continuous, on all of `ℓ^∞(ℋ)`. -/
theorem continuous_trimDeriv (hm : 0 < m)
    (hden : ∀ u, m ≤ ⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel R V u)) :
    Continuous (trimDeriv R V p) := by
  refine (LipschitzWith.of_dist_le' (K := 1 / m) fun h k => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, trimDeriv_sub hm hden]
  calc ‖trimDeriv R V p (h - k)‖ ≤ ‖h - k‖ / m := norm_trimDeriv_le hm hden _
    _ = 1 / m * ‖h - k‖ := by ring

/-- The derivative is linear. -/
theorem isLinearOn_trimDeriv (hm : 0 < m)
    (hden : ∀ u, m ≤ ⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel R V u))
    (D₀ : Set (LInf (𝕊 × ℝ))) : IsLinearOn (trimDeriv R V p) D₀ := by
  refine ⟨fun h _ k _ => lp.ext (funext fun u => ?_), fun c h _ => lp.ext (funext fun u => ?_)⟩
  · rw [FunLike.coe_add, Pi.add_apply, trimDeriv_apply hm hden, trimDeriv_apply hm hden,
      trimDeriv_apply hm hden, FunLike.coe_add, Pi.add_apply]
    ring
  · rw [FunLike.coe_smul, Pi.smul_apply, trimDeriv_apply hm hden, trimDeriv_apply hm hden,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

end Deriv

/-- The tangent set is closed in `ℓ^∞(ℋ)` (uniform limits preserve continuity at a point). -/
theorem isClosed_trimTangent (R : 𝕊 → ℝ) (V : 𝕊 → 𝕊) :
    IsClosed (trimTangent R V : Set (LInf (𝕊 × ℝ))) := by
  refine IsSeqClosed.isClosed fun h h₀ hh hlim u => ?_
  refine Metric.continuousAt_iff.2 fun ε hε => ?_
  have hn : ∀ᶠ n in atTop, ‖h n - h₀‖ < ε / 3 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
  obtain ⟨n, hn⟩ := hn.exists
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 (hh n u) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have e1 := abs_apply_sub_le (h n) h₀ y
  have e2 := abs_apply_sub_le (h n) h₀ (V u, trimLevel R V u)
  have e3 := hδc hy
  rw [Real.dist_eq] at e3 ⊢
  have f1 := abs_le.1 e1
  have f2 := abs_le.1 e2
  have f3 := abs_lt.1 e3
  rw [abs_lt]
  constructor <;> linarith

/-- Convergence in `ℓ^∞(T)` from convergence along every sequence of points: if
`G_n(u_n) → 0` for every sequence `u_n ∈ T`, then `‖G_n‖ → 0`. -/
theorem tendsto_norm_linf_of_forall_seq {T : Type*} {G : ℕ → LInf T}
    (h : ∀ u : ℕ → T, Tendsto (fun n => G n (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖G n‖) atTop (𝓝 0) := by
  by_contra hcon
  obtain ⟨ε, hε, hfr⟩ : ∃ ε > 0, ∃ᶠ n in atTop, ε ≤ ‖G n‖ := by
    rw [Metric.tendsto_atTop] at hcon
    push Not at hcon
    obtain ⟨ε, hε, hfr⟩ := hcon
    refine ⟨ε, hε, frequently_atTop.2 fun N => ?_⟩
    obtain ⟨n, hn, h⟩ := hfr N
    refine ⟨n, hn, ?_⟩
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  have hpt : ∀ n, ε ≤ ‖G n‖ → ∃ t, ε / 2 < |G n t| := by
    intro n hn
    by_contra hc
    push Not at hc
    have := lp.norm_le_of_forall_le (by positivity : (0 : ℝ) ≤ ε / 2) fun t => by
      rw [Real.norm_eq_abs]; exact hc t
    linarith
  obtain ⟨n₀, hn₀⟩ := hfr.exists
  obtain ⟨t₀, -⟩ := hpt n₀ hn₀
  classical
  let u : ℕ → T := fun n => if hn : ε ≤ ‖G n‖ then (hpt n hn).choose else t₀
  have hfr' : ∃ᶠ n in atTop, ε / 2 < |G n (u n)| := hfr.mono fun n hn => by
    simp only [u, hn, ↓reduceDIte]
    exact (hpt n hn).choose_spec
  have hev : ∀ᶠ n in atTop, |G n (u n)| < ε / 2 := by
    have := (h u).abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨n, h1, h2⟩ := (hfr'.and_eventually hev).exists
  linarith

section Hadamard

variable [MeasurableSpace E] [BorelSpace E]

/-- The semimetric `ρ_P` on half-spaces of the book's tangent set `UC(ℋ, ρ_P)`: the standard
deviation of `1_{H(q)} − 1_{H(q')}` under `P`. -/
noncomputable def halfSpaceRho (μ : Measure E) (q q' : 𝕊 × ℝ) : ℝ :=
  Real.sqrt (ProbabilityTheory.variance ((trimHalfSpace (q.1 : E) q.2).indicator 1 -
    (trimHalfSpace (q'.1 : E) q'.2).indicator 1) μ)

/-- `ρ_P(H, H')² ≤ P(H Δ H')`. -/
theorem halfSpaceRho_le {μ : Measure E} [IsProbabilityMeasure μ] (q q' : 𝕊 × ℝ) :
    halfSpaceRho μ q q' ≤ Real.sqrt (μ (symmDiff (trimHalfSpace (q.1 : E) q.2)
      (trimHalfSpace (q'.1 : E) q'.2))).toReal := by
  set A := trimHalfSpace (q.1 : E) q.2
  set B := trimHalfSpace (q'.1 : E) q'.2
  have hA : MeasurableSet A := (isClosed_trimHalfSpace _ _).measurableSet
  have hB : MeasurableSet B := (isClosed_trimHalfSpace _ _).measurableSet
  refine Real.sqrt_le_sqrt ?_
  have hm : AEStronglyMeasurable (A.indicator (1 : E → ℝ) - B.indicator 1) μ :=
    ((measurable_const.indicator hA).sub (measurable_const.indicator hB)).aestronglyMeasurable
  refine (ProbabilityTheory.variance_le_expectation_sq hm).trans (le_of_eq ?_)
  have e : (A.indicator (1 : E → ℝ) - B.indicator 1) ^ 2 = (symmDiff A B).indicator 1 := by
    funext x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      simp [ha, hb, Set.mem_symmDiff, Pi.pow_apply, Pi.sub_apply]
  rw [e, integral_indicator_one (hA.symmDiff hB)]
  rfl

/-- **The hypotheses of Lemma 3.10.34** (pp. 540–541) on a probability measure `P = μ`, in the
form used here (see the module docstring for the comparison with the book):

* `0 < α` (the book: `0 < α < 1/2`);
* `K_P` contains the closed ball of radius `ε > 0` around the origin;
* regularity: for every `u`, `V(u)` is the only unit vector `w` with `K_P ⊆ H(w, R(u) w'u)`,
  i.e. the only outward normal of a supporting hyperplane at `R(u)u`;
* the density condition: `r ↦ P(H(v, r))` has slope `p(R(u)V(u)'u; V(u)) > 0` at
  `R(u)V(u)'u`, locally uniformly in `v` near `V(u)` (`HasDirSlopeAt`).

Continuity of `R_P` and `V_P`, assumed by the book, follows (`continuous_radius_normal`), as does
continuity of `u ↦ p(R(u)V(u)'u; V(u))`; no global bound on the densities is needed. -/
structure TrimmingHyp (μ : Measure E) (α ε : ℝ) (V : 𝕊 → 𝕊) (p : 𝕊 → ℝ → ℝ) : Prop where
  alpha_pos : 0 < α
  eps_pos : 0 < ε
  ball_subset : closedBall (0 : E) ε ⊆ trimRegion α (halfSpaceProb μ)
  regular : ∀ u w : 𝕊, (∀ x ∈ trimRegion α (halfSpaceProb μ),
    ⟪(w : E), x⟫ ≤ trimRadius α (halfSpaceProb μ) u * ⟪(w : E), (u : E)⟫) → w = V u
  density_pos : ∀ u, 0 < p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)
  slope : ∀ u, HasDirSlopeAt (halfSpaceProb μ) (V u)
    (trimLevel (trimRadius α (halfSpaceProb μ)) V u)
    (p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u))

namespace TrimmingHyp

variable [FiniteDimensional ℝ E] {μ : Measure E} [IsProbabilityMeasure μ] {α ε : ℝ}
  {V : 𝕊 → 𝕊} {p : 𝕊 → ℝ → ℝ}

omit [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
theorem zero_mem (H : TrimmingHyp μ α ε V p) : (0 : E) ∈ trimRegion α (halfSpaceProb μ) :=
  H.ball_subset (mem_closedBall_self H.eps_pos.le)

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ne (H : TrimmingHyp μ α ε V p) (u : 𝕊) :
    {r : ℝ | 0 ≤ r ∧ r • (u : E) ∉ trimRegion α (halfSpaceProb μ)}.Nonempty :=
  exists_trimRadius_ne H.alpha_pos u

/-- At `P` the corrected normal is the unique normal `V(u)`. -/
theorem trimNormal_eq (H : TrimmingHyp μ α ε V p) (u : 𝕊) :
    trimNormal α (halfSpaceProb μ) u = V u :=
  H.regular u _ fun _ hx =>
    inner_le_of_trimNormal (isClosed_halfSpaceProb_superlevel _) H.zero_mem (H.ne u) hx

/-- `P(H_P(u)) ≥ 1 − α`: the half-space `H(V(u), R(u)V(u)'u)` is a quantile half-space. -/
theorem level_mem (H : TrimmingHyp μ α ε V p) (u : 𝕊) :
    1 - α ≤ halfSpaceProb μ (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u) := by
  have := trimNormal_spec (isClosed_halfSpaceProb_superlevel (μ := μ) _) H.zero_mem (H.ne u)
  rwa [H.trimNormal_eq u] at this

theorem inner_pos (H : TrimmingHyp μ α ε V p) (u : 𝕊) : 0 < ⟪(V u : E), (u : E)⟫ := by
  have h1 := le_of_closedBall_subset_trimRegion H.eps_pos.le H.ball_subset (H.level_mem u)
  have h2 := trimRadius_nonneg (H.ne u)
  unfold trimLevel at h1
  by_contra hc
  push Not at hc
  have := mul_nonpos_of_nonneg_of_nonpos h2 hc
  linarith [H.eps_pos]

theorem grow (H : TrimmingHyp μ α ε V p) (u : 𝕊) {δ : ℝ} (hδ : 0 < δ) :
    1 - α < halfSpaceProb μ (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u + δ) := by
  have hsl := H.slope u
  have hlev := H.level_mem u
  have hp := H.density_pos u
  generalize trimLevel (trimRadius α (halfSpaceProb μ)) V u = z at hsl hlev hp ⊢
  generalize p (V u) z = p₀ at hsl hp
  obtain ⟨δ', hδ', h⟩ := hsl (p₀ / 2) (by positivity)
  set κ := min δ (δ' / 2) with hκdef
  have hκ : 0 < κ := lt_min hδ (by positivity)
  have hκδ' : κ < δ' := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have e := h (V u) (by rw [dist_self]; exact hδ') z (z + κ) (by simpa using hδ')
    (by rw [add_sub_cancel_left, abs_of_pos hκ]; exact hκδ')
  rw [add_sub_cancel_left, abs_of_pos hκ] at e
  have e' := (abs_le.1 e).1
  have hm := halfSpaceProb_mono (μ := μ) (V u)
    (show z + κ ≤ z + δ by linarith [min_le_left δ (δ' / 2)])
  have := mul_pos hp hκ
  linarith

/-- A uniform gap: `P(H(v, 0)) ≤ 1 − α − c` for all `v` (since `K_P` contains a ball). -/
theorem exists_gap (H : TrimmingHyp μ α ε V p) :
    ∃ c > 0, ∀ v : 𝕊, halfSpaceProb μ (v, 0) + c ≤ 1 - α := by
  by_contra hcon
  push Not at hcon
  have hex : ∀ n : ℕ, ∃ v : 𝕊, 1 - α < halfSpaceProb μ (v, 0) + 1 / ((n : ℝ) + 1) :=
    fun n => hcon _ (by positivity)
  choose v hv using hex
  obtain ⟨v₀, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq v
  have hq : Tendsto (fun n => ((v ∘ φ) n, (0 : ℝ))) atTop (𝓝 (v₀, 0)) :=
    hlim.prodMk_nhds tendsto_const_nhds
  have hge : 1 - α ≤ halfSpaceProb μ (v₀, 0) := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have h1 := eventually_halfSpaceProb_le (μ := μ) hq (half_pos hη)
    have h2 : ∀ᶠ n in atTop, 1 / ((φ n : ℝ) + 1) < η / 2 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually
        (gt_mem_nhds (half_pos hη))
    obtain ⟨n, h1, h2⟩ := (h1.and h2).exists
    have h3 := hv (φ n)
    simp only [Function.comp] at h1
    linarith
  have := le_of_closedBall_subset_trimRegion H.eps_pos.le H.ball_subset hge
  linarith [H.eps_pos]

/-- Along measures `μ_n` uniformly close to `μ` on half-spaces, eventually `0 ∈ K_{μ_n}`. -/
theorem eventually_zero_mem (H : TrimmingHyp μ α ε V p) {μn : ℕ → Measure E}
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hdF : ∀ n q, |halfSpaceProb (μn n) q - halfSpaceProb μ q| ≤ d n) :
    ∀ᶠ n in atTop, (0 : E) ∈ trimRegion α (halfSpaceProb (μn n)) := by
  obtain ⟨c, hc, hgap⟩ := H.exists_gap
  filter_upwards [hd.eventually (gt_mem_nhds hc)] with n hn
  rintro ⟨v, r⟩ hq
  rw [inner_zero_right]
  by_contra hneg
  push Not at hneg
  have h1 := (abs_le.1 (hdF n (v, r))).2
  have h2 := halfSpaceProb_mono (μ := μ) v hneg.le
  have h3 := hgap v
  linarith

/-- **Consistency** (proof of Lemma 3.10.34, p. 542, corrected): for probability measures `μ_n`
with `sup_ℋ |μ_n − μ| → 0`, directions `u_n → u` and unit vectors `w_n` such that
`H(w_n, R_n(u_n) w_n'u_n)` has `μ_n`-mass at least `1 − α` (e.g. the corrected normals), one has
`R_n(u_n) → R(u)` and `w_n → V(u)`. -/
theorem tendsto_radius_normal (H : TrimmingHyp μ α ε V p) {μn : ℕ → Measure E}
    (hμn : ∀ n, IsProbabilityMeasure (μn n)) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hdF : ∀ n q, |halfSpaceProb (μn n) q - halfSpaceProb μ q| ≤ d n)
    {u : ℕ → 𝕊} {u₀ : 𝕊} (hu : Tendsto u atTop (𝓝 u₀)) {w : ℕ → 𝕊}
    (hw : ∀ᶠ n in atTop, 1 - α ≤ halfSpaceProb (μn n) (w n,
      trimRadius α (halfSpaceProb (μn n)) (u n) * ⟪(w n : E), (u n : E)⟫)) :
    Tendsto (fun n => trimRadius α (halfSpaceProb (μn n)) (u n)) atTop
        (𝓝 (trimRadius α (halfSpaceProb μ) u₀)) ∧ Tendsto w atTop (𝓝 (V u₀)) := by
  set R := trimRadius α (halfSpaceProb μ) with hRdef
  set s : ℕ → ℝ := fun n => trimRadius α (halfSpaceProb (μn n)) (u n) with hs
  have hne_n : ∀ n, {r : ℝ | 0 ≤ r ∧ r • (u n : E) ∉
      trimRegion α (halfSpaceProb (μn n))}.Nonempty := fun n => by
    have := hμn n; exact exists_trimRadius_ne H.alpha_pos (u n)
  have hs0 : ∀ n, 0 ≤ s n := fun n => trimRadius_nonneg (hne_n n)
  have h0n := H.eventually_zero_mem hd hdF
  have hc₀ := H.inner_pos u₀
  have hin : Tendsto (fun n => ⟪(V u₀ : E), (u n : E)⟫) atTop
      (𝓝 ⟪(V u₀ : E), (u₀ : E)⟫) :=
    tendsto_const_nhds.inner ((continuous_subtypeVal.tendsto _).comp hu)
  have hup : ∀ η > 0, ∀ᶠ n in atTop, s n < R u₀ + η := by
    intro η hη
    have hδ : 0 < η * ⟪(V u₀ : E), (u₀ : E)⟫ / 2 := by positivity
    have hgrow := H.grow u₀ hδ
    have hlimq : Tendsto (fun n => (trimLevel R V u₀ + η * ⟪(V u₀ : E), (u₀ : E)⟫ / 2) /
        ⟪(V u₀ : E), (u n : E)⟫) atTop (𝓝 ((trimLevel R V u₀ +
          η * ⟪(V u₀ : E), (u₀ : E)⟫ / 2) / ⟪(V u₀ : E), (u₀ : E)⟫)) :=
      tendsto_const_nhds.div hin hc₀.ne'
    have hval : (trimLevel R V u₀ + η * ⟪(V u₀ : E), (u₀ : E)⟫ / 2) /
        ⟪(V u₀ : E), (u₀ : E)⟫ < R u₀ + η := by
      rw [div_lt_iff₀ hc₀, trimLevel]
      nlinarith [mul_pos hη hc₀]
    filter_upwards [h0n, hd.eventually (gt_mem_nhds (sub_pos.2 hgrow)),
      hin.eventually (lt_mem_nhds hc₀), hlimq.eventually (gt_mem_nhds hval)]
      with n h0 hdn hcn hq
    have hF : 1 - α ≤ halfSpaceProb (μn n) (V u₀,
        trimLevel R V u₀ + η * ⟪(V u₀ : E), (u₀ : E)⟫ / 2) := by
      have := (abs_le.1 (hdF n (V u₀, trimLevel R V u₀ +
        η * ⟪(V u₀ : E), (u₀ : E)⟫ / 2))).1
      linarith
    have h1 := trimRadius_mul_inner_le h0 (hne_n n) hF
    have h2 : s n ≤ (trimLevel R V u₀ + η * ⟪(V u₀ : E), (u₀ : E)⟫ / 2) /
        ⟪(V u₀ : E), (u n : E)⟫ := by
      rw [le_div_iff₀ hcn]; exact h1
    linarith
  have hpair : Tendsto (fun n => (s n, w n)) atTop (𝓝 (R u₀, V u₀)) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    have hfr : ∃ᶠ k in atTop,
        (s (ns k), w (ns k)) ∈ Icc (0 : ℝ) (R u₀ + 1) ×ˢ (univ : Set 𝕊) :=
      (hns.eventually (hup 1 one_pos)).frequently.mono fun k hk =>
        ⟨⟨hs0 _, hk.le⟩, mem_univ _⟩
    obtain ⟨⟨s', w'⟩, -, ψ, hψ, hlim⟩ :=
      (isCompact_Icc.prod isCompact_univ).tendsto_subseq' hfr
    have hm : Tendsto (fun k => ns (ψ k)) atTop atTop := hns.comp hψ.tendsto_atTop
    have hs' : Tendsto (fun k => s (ns (ψ k))) atTop (𝓝 s') :=
      (continuous_fst.tendsto _).comp hlim
    have hw' : Tendsto (fun k => w (ns (ψ k))) atTop (𝓝 w') :=
      (continuous_snd.tendsto _).comp hlim
    have hum : Tendsto (fun k => u (ns (ψ k))) atTop (𝓝 u₀) := hu.comp hm
    have hs'le : s' ≤ R u₀ := le_of_forall_pos_le_add fun η hη =>
      le_of_tendsto hs' ((hm.eventually (hup η hη)).mono fun k hk => hk.le)
    have hs'0 : 0 ≤ s' := ge_of_tendsto hs' (Eventually.of_forall fun k => hs0 _)
    have hq : Tendsto (fun k => (w (ns (ψ k)), s (ns (ψ k)) *
        ⟪(w (ns (ψ k)) : E), (u (ns (ψ k)) : E)⟫)) atTop
        (𝓝 (w', s' * ⟪(w' : E), (u₀ : E)⟫)) :=
      hw'.prodMk_nhds (hs'.mul (((continuous_subtypeVal.tendsto _).comp hw').inner
        ((continuous_subtypeVal.tendsto _).comp hum)))
    have hF' : 1 - α ≤ halfSpaceProb μ (w', s' * ⟪(w' : E), (u₀ : E)⟫) := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      obtain ⟨k, h1, h2, h3⟩ := ((eventually_halfSpaceProb_le (μ := μ) hq (half_pos hη)).and
        ((hm.eventually hw).and ((hd.comp hm).eventually (gt_mem_nhds (half_pos hη))))).exists
      have := (abs_le.1 (hdF (ns (ψ k)) (w (ns (ψ k)), s (ns (ψ k)) *
        ⟪(w (ns (ψ k)) : E), (u (ns (ψ k)) : E)⟫))).2
      have h2' : 1 - α ≤ halfSpaceProb (μn (ns (ψ k))) (w (ns (ψ k)), s (ns (ψ k)) *
        ⟪(w (ns (ψ k)) : E), (u (ns (ψ k)) : E)⟫) := h2
      simp only [Function.comp] at h3
      have key : ∀ a b c dd : ℝ, 1 - α ≤ a → a - b ≤ dd → b ≤ c + η / 2 → dd < η / 2 →
          1 - α ≤ c + η := fun _ _ _ _ h1 h2 h3 h4 => by linarith
      exact key _ _ _ _ h2' this h1 h3
    have hR' := trimRadius_mul_inner_le H.zero_mem (H.ne u₀) hF'
    have hpos : 0 < ⟪(w' : E), (u₀ : E)⟫ := by
      have hε' := le_of_closedBall_subset_trimRegion H.eps_pos.le H.ball_subset hF'
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos hs'0 hc
      linarith [H.eps_pos]
    have hseq : s' = R u₀ := le_antisymm hs'le (le_of_mul_le_mul_right hR' hpos)
    have hweq : w' = V u₀ := H.regular u₀ w' fun x hx => by
      have := inner_le_of_mem_trimRegion hx hF'
      rw [hseq] at this
      exact this
    refine ⟨ψ, ?_⟩
    rw [hseq, hweq] at hlim
    exact hlim
  exact ⟨(continuous_fst.tendsto _).comp hpair, (continuous_snd.tendsto _).comp hpair⟩

/-- **Continuity of `R_P` and `V_P`** (assumed in the book, p. 541): it follows from the other
hypotheses, by `tendsto_radius_normal` with `μ_n = μ`. -/
theorem continuous_radius_normal (H : TrimmingHyp μ α ε V p) :
    Continuous (trimRadius α (halfSpaceProb μ)) ∧ Continuous V := by
  have key : ∀ (u : ℕ → 𝕊) (u₀ : 𝕊), Tendsto u atTop (𝓝 u₀) →
      Tendsto (fun n => trimRadius α (halfSpaceProb μ) (u n)) atTop
        (𝓝 (trimRadius α (halfSpaceProb μ) u₀)) ∧
      Tendsto (fun n => V (u n)) atTop (𝓝 (V u₀)) := fun u u₀ hu =>
    H.tendsto_radius_normal (μn := fun _ => μ) (fun _ => inferInstance) (d := fun _ => 0)
      tendsto_const_nhds (fun n q => by simp) hu (w := fun n => V (u n))
      (Eventually.of_forall fun n => H.level_mem (u n))
  exact ⟨continuous_iff_seqContinuous.2 fun u u₀ hu => (key u u₀ hu).1,
    continuous_iff_seqContinuous.2 fun u u₀ hu => (key u u₀ hu).2⟩

theorem continuous_level (H : TrimmingHyp μ α ε V p) :
    Continuous (trimLevel (trimRadius α (halfSpaceProb μ)) V) :=
  H.continuous_radius_normal.1.mul
    ((continuous_subtypeVal.comp H.continuous_radius_normal.2).inner continuous_subtypeVal)

theorem continuous_density (H : TrimmingHyp μ α ε V p) :
    Continuous fun u => p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u) :=
  continuous_of_hasDirSlopeAt H.continuous_radius_normal.2 H.continuous_level H.slope

/-- The denominators `V(u)'u · p(R(u)V(u)'u; V(u))` are bounded away from zero. -/
theorem exists_denom_lower (H : TrimmingHyp μ α ε V p) :
    ∃ m > 0, ∀ u, m ≤ ⟪(V u : E), (u : E)⟫ *
      p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u) := by
  have hc : Continuous fun u : 𝕊 => ⟪(V u : E), (u : E)⟫ *
      p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u) :=
    ((continuous_subtypeVal.comp H.continuous_radius_normal.2).inner
      continuous_subtypeVal).mul H.continuous_density
  rcases isEmpty_or_nonempty 𝕊 with hE | hE
  · exact ⟨1, one_pos, fun u => (IsEmpty.false u).elim⟩
  · obtain ⟨u₁, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
    exact ⟨_, mul_pos (H.inner_pos u₁) (H.density_pos u₁),
      fun u => isMinOn_iff.1 hmin u (mem_univ u)⟩

/-- **The expansion** (proof of Lemma 3.10.34, pp. 541–542, corrected): along `t_n ↓ 0`,
`h_n → h₀` in `ℓ^∞(ℋ)`, probability measures `μ_n = μ + t_n h_n` on `ℋ`, and directions
`u_n → u₀`, with `h₀` continuous at the parameters of `H_P(u₀)`,
`(R_n(u_n) − R(u_n))/t_n → −h₀(H_P(u₀)) / (V(u₀)'u₀ · p(R(u₀)V(u₀)'u₀; V(u₀)))`. The upper bound
uses the half-space `H(V(u_n), ·)`, the lower bound the corrected normal of `μ_n` at `u_n`. -/
theorem tendsto_quot (H : TrimmingHyp μ α ε V p) {μn : ℕ → Measure E}
    (hμn : ∀ n, IsProbabilityMeasure (μn n)) {t : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto t atTop (𝓝 0)) {h : ℕ → LInf (𝕊 × ℝ)} {h₀ : LInf (𝕊 × ℝ)}
    (hh : Tendsto h atTop (𝓝 h₀))
    (hF : ∀ n q, halfSpaceProb (μn n) q = halfSpaceProb μ q + t n * h n q)
    {u : ℕ → 𝕊} {u₀ : 𝕊} (hu : Tendsto u atTop (𝓝 u₀))
    (hc : ContinuousAt (⇑h₀) (V u₀, trimLevel (trimRadius α (halfSpaceProb μ)) V u₀)) :
    Tendsto (fun n => (t n)⁻¹ * (trimRadius α (halfSpaceProb (μn n)) (u n) -
        trimRadius α (halfSpaceProb μ) (u n))) atTop
      (𝓝 (-h₀ (V u₀, trimLevel (trimRadius α (halfSpaceProb μ)) V u₀) /
        (⟪(V u₀ : E), (u₀ : E)⟫ *
          p (V u₀) (trimLevel (trimRadius α (halfSpaceProb μ)) V u₀)))) := by
  set F := halfSpaceProb μ with hFdef
  set R := trimRadius α F with hRdef
  set z := trimLevel R V with hz
  set s : ℕ → ℝ := fun n => trimRadius α (halfSpaceProb (μn n)) (u n) with hs
  have hVc := H.continuous_radius_normal.2
  have hzc : Continuous z := H.continuous_level
  set c₀ := ⟪(V u₀ : E), (u₀ : E)⟫ with hc₀def
  set p₀ := p (V u₀) (z u₀) with hp₀def
  set h₁ := h₀ (V u₀, z u₀) with hh₁def
  have hc₀ : 0 < c₀ := H.inner_pos u₀
  have hp₀ : 0 < p₀ := H.density_pos u₀
  have hc₀' := hc₀.ne'
  have hp₀' := hp₀.ne'
  set d : ℕ → ℝ := fun n => t n * ‖h n‖ with hd
  have hdt : Tendsto d atTop (𝓝 0) := by simpa using ht0.mul hh.norm
  have hdF : ∀ n q, |halfSpaceProb (μn n) q - F q| ≤ d n := fun n q => by
    rw [hF, add_sub_cancel_left, abs_mul, abs_of_pos (ht n)]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_norm _ _) (ht n).le
  have hmov : ∀ a : ℕ → 𝕊 × ℝ, Tendsto a atTop (𝓝 (V u₀, z u₀)) →
      Tendsto (fun n => h n (a n)) atTop (𝓝 h₁) := by
    intro a ha
    have h1 : Tendsto (fun n => h₀ (a n)) atTop (𝓝 h₁) := hc.tendsto.comp ha
    have h2 : Tendsto (fun n => h n (a n) - h₀ (a n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hh)
      rw [Real.norm_eq_abs]
      exact abs_apply_sub_le (h n) h₀ (a n)
    simpa using h2.add h1
  have hVu : Tendsto (fun n => V (u n)) atTop (𝓝 (V u₀)) := (hVc.tendsto _).comp hu
  have hzu : Tendsto (fun n => z (u n)) atTop (𝓝 (z u₀)) := (hzc.tendsto _).comp hu
  have hcu : Tendsto (fun n => ⟪(V (u n) : E), (u n : E)⟫) atTop (𝓝 c₀) :=
    (((continuous_subtypeVal.comp hVc).inner continuous_subtypeVal).tendsto u₀).comp hu
  have hne_n : ∀ n, {r : ℝ | 0 ≤ r ∧ r • (u n : E) ∉
      trimRegion α (halfSpaceProb (μn n))}.Nonempty := fun n => by
    have := hμn n; exact exists_trimRadius_ne H.alpha_pos (u n)
  have h0n := H.eventually_zero_mem hdt hdF
  set w : ℕ → 𝕊 := fun n => trimNormal α (halfSpaceProb (μn n)) (u n) with hwdef
  have hw : ∀ᶠ n in atTop,
      1 - α ≤ halfSpaceProb (μn n) (w n, s n * ⟪(w n : E), (u n : E)⟫) :=
    h0n.mono fun n h0 => by
      have := hμn n
      exact trimNormal_spec (isClosed_halfSpaceProb_superlevel _) h0 (hne_n n)
  obtain ⟨hsR, hwV⟩ := H.tendsto_radius_normal hμn hdt hdF hu hw
  have hwu : Tendsto (fun n => ⟪(w n : E), (u n : E)⟫) atTop (𝓝 c₀) :=
    ((continuous_subtypeVal.tendsto _).comp hwV).inner
      ((continuous_subtypeVal.tendsto _).comp hu)
  -- upper bound, through the half-spaces `H(V(u_n), ·)`
  have hupper : ∀ η > 0, ∀ᶠ n in atTop,
      (t n)⁻¹ * (s n - R (u n)) ≤ (-h₁ / p₀ + η) / ⟪(V (u n) : E), (u n : E)⟫ := by
    intro η hη
    set a := -h₁ / p₀ + η with ha
    have hη' : 0 < p₀ * η / (2 * (|a| + 1)) := by positivity
    set q : ℕ → ℝ := fun n => z (u n) + t n * a with hq
    have hqt : Tendsto q atTop (𝓝 (z u₀)) := by simpa using hzu.add (ht0.mul_const a)
    have hsl := (H.slope u₀).eventually_le hVu hzu hqt hη'
    have hhq := hmov (fun n => (V (u n), q n)) (hVu.prodMk_nhds hqt)
    have hlt : h₁ - p₀ * η / 2 < h₁ := by linarith [mul_pos hp₀ hη]
    filter_upwards [hsl, hhq.eventually (lt_mem_nhds hlt), h0n] with n hsln hhn h0
    have hqz : q n - z (u n) = t n * a := by simp only [hq]; ring
    rw [hqz, abs_mul, abs_of_pos (ht n)] at hsln
    have f0 := (abs_le.1 hsln).1
    have hlev := H.level_mem (u n)
    have f1 : p₀ * a = -h₁ + p₀ * η := by rw [ha]; field_simp
    have f2 : p₀ * η / (2 * (|a| + 1)) * (t n * |a|) ≤ t n * (p₀ * η / 2) := by
      have h1 : |a| / (|a| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have e : p₀ * η / (2 * (|a| + 1)) * (t n * |a|) =
          t n * (p₀ * η / 2) * (|a| / (|a| + 1)) := by field_simp
      rw [e]
      have : 0 ≤ t n * (p₀ * η / 2) := by have := ht n; positivity
      nlinarith
    have f3 : t n * (h₁ - p₀ * η / 2) ≤ t n * h n (V (u n), q n) :=
      mul_le_mul_of_nonneg_left hhn.le (ht n).le
    have f4 : p₀ * (t n * a) = t n * (-h₁ + p₀ * η) := by rw [mul_left_comm, f1]
    have hFn : 1 - α ≤ halfSpaceProb (μn n) (V (u n), q n) := by
      rw [hF]
      nlinarith
    have htrim := trimRadius_mul_inner_le h0 (hne_n n) hFn
    have hcn := H.inner_pos (u n)
    rw [inv_mul_le_iff₀ (ht n), ← mul_div_assoc, le_div_iff₀ hcn]
    have hzdef : z (u n) = R (u n) * ⟪(V (u n) : E), (u n : E)⟫ := rfl
    simp only [hq] at htrim
    nlinarith
  -- lower bound, through the corrected normals `w_n`
  have hlower : ∀ η > 0, ∀ᶠ n in atTop,
      -(h₁ / p₀ + η) / ⟪(w n : E), (u n : E)⟫ ≤ (t n)⁻¹ * (s n - R (u n)) := by
    intro η hη
    set b := h₁ / p₀ + η with hb
    have hη' : 0 < p₀ * η / (2 * (|b| + 1)) := by positivity
    set r : ℕ → ℝ := fun n => s n * ⟪(w n : E), (u n : E)⟫ with hr
    have hrt : Tendsto r atTop (𝓝 (z u₀)) := hsR.mul hwu
    set q : ℕ → ℝ := fun n => r n + t n * b with hq
    have hqt : Tendsto q atTop (𝓝 (z u₀)) := by simpa using hrt.add (ht0.mul_const b)
    have hsl := (H.slope u₀).eventually_le hwV hrt hqt hη'
    have hhr := hmov (fun n => (w n, r n)) (hwV.prodMk_nhds hrt)
    have hlt : h₁ < h₁ + p₀ * η / 2 := by linarith [mul_pos hp₀ hη]
    filter_upwards [hsl, hhr.eventually (gt_mem_nhds hlt), hw,
      hwu.eventually (lt_mem_nhds hc₀)] with n hsln hhn hwn hcn
    have hqr : q n - r n = t n * b := by simp only [hq]; ring
    rw [hqr, abs_mul, abs_of_pos (ht n)] at hsln
    have f0 := (abs_le.1 hsln).1
    have f1 : p₀ * b = h₁ + p₀ * η := by rw [hb]; field_simp
    have f2 : p₀ * η / (2 * (|b| + 1)) * (t n * |b|) ≤ t n * (p₀ * η / 2) := by
      have h1 : |b| / (|b| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have e : p₀ * η / (2 * (|b| + 1)) * (t n * |b|) =
          t n * (p₀ * η / 2) * (|b| / (|b| + 1)) := by field_simp
      rw [e]
      have : 0 ≤ t n * (p₀ * η / 2) := by have := ht n; positivity
      nlinarith
    have f3 : t n * h n (w n, r n) ≤ t n * (h₁ + p₀ * η / 2) :=
      mul_le_mul_of_nonneg_left hhn.le (ht n).le
    have f4 : p₀ * (t n * b) = t n * (h₁ + p₀ * η) := by rw [mul_left_comm, f1]
    have hwn' : 1 - α ≤ F (w n, r n) + t n * h n (w n, r n) := by rw [← hF]; exact hwn
    have hFq : 1 - α ≤ F (w n, q n) := by nlinarith
    have htrim := trimRadius_mul_inner_le H.zero_mem (H.ne (u n)) hFq
    rw [le_inv_mul_iff₀ (ht n), mul_div_assoc', div_le_iff₀ hcn]
    simp only [hq, hr] at htrim
    nlinarith
  -- squeeze
  rw [tendsto_order]
  refine ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · have hη : 0 < (-h₁ / (c₀ * p₀) - a') * c₀ / 2 := by
      have : 0 < -h₁ / (c₀ * p₀) - a' := sub_pos.2 ha'
      positivity
    have hlim : Tendsto (fun n => -(h₁ / p₀ + (-h₁ / (c₀ * p₀) - a') * c₀ / 2) /
        ⟪(w n : E), (u n : E)⟫) atTop
        (𝓝 (-(h₁ / p₀ + (-h₁ / (c₀ * p₀) - a') * c₀ / 2) / c₀)) :=
      tendsto_const_nhds.div hwu hc₀'
    have hval : a' < -(h₁ / p₀ + (-h₁ / (c₀ * p₀) - a') * c₀ / 2) / c₀ := by
      have e : -(h₁ / p₀ + (-h₁ / (c₀ * p₀) - a') * c₀ / 2) / c₀ =
          (-h₁ / (c₀ * p₀) + a') / 2 := by field_simp; ring
      rw [e]; linarith
    filter_upwards [hlower _ hη, hlim.eventually (lt_mem_nhds hval)] with n h1 h2
    exact lt_of_lt_of_le h2 h1
  · have hη : 0 < (a' - -h₁ / (c₀ * p₀)) * c₀ / 2 := by
      have : 0 < a' - -h₁ / (c₀ * p₀) := sub_pos.2 ha'
      positivity
    have hlim : Tendsto (fun n => (-h₁ / p₀ + (a' - -h₁ / (c₀ * p₀)) * c₀ / 2) /
        ⟪(V (u n) : E), (u n : E)⟫) atTop
        (𝓝 ((-h₁ / p₀ + (a' - -h₁ / (c₀ * p₀)) * c₀ / 2) / c₀)) :=
      tendsto_const_nhds.div hcu hc₀'
    have hval : (-h₁ / p₀ + (a' - -h₁ / (c₀ * p₀)) * c₀ / 2) / c₀ < a' := by
      have e : (-h₁ / p₀ + (a' - -h₁ / (c₀ * p₀)) * c₀ / 2) / c₀ =
          (-h₁ / (c₀ * p₀) + a') / 2 := by field_simp; ring
      rw [e]; linarith
    filter_upwards [hupper _ hη, hlim.eventually (gt_mem_nhds hval)] with n h1 h2
    exact lt_of_le_of_lt h1 h2

omit [FiniteDimensional ℝ E] in
/-- The boundary hyperplane `{x : V(u)'x = R(u)V(u)'u}` of `H_P(u)` is `P`-null (the density
condition makes `r ↦ P(V(u)'X ≤ r)` continuous at the level). -/
theorem measure_hyperplane (H : TrimmingHyp μ α ε V p) (u : 𝕊) :
    μ {x : E | ⟪(V u : E), x⟫ = trimLevel (trimRadius α (halfSpaceProb μ)) V u} = 0 := by
  have hsl := H.slope u
  generalize trimLevel (trimRadius α (halfSpaceProb μ)) V u = z at hsl ⊢
  generalize p (V u) z = p₀ at hsl
  obtain ⟨δ', hδ', h⟩ := hsl 1 one_pos
  have key : ∀ δ, 0 < δ → δ < δ' →
      (μ {x : E | ⟪(V u : E), x⟫ = z}).toReal ≤ (|p₀| + 1) * δ := by
    intro δ hδ hδδ
    have hdis : Disjoint {x : E | ⟪(V u : E), x⟫ = z} (trimHalfSpace (V u : E) (z - δ)) :=
      Set.disjoint_left.2 fun x h1 h2 => by
        have h1' : ⟪(V u : E), x⟫ = z := h1
        have h2' : ⟪(V u : E), x⟫ ≤ z - δ := h2
        linarith
    have hsub : {x : E | ⟪(V u : E), x⟫ = z} ∪ trimHalfSpace (V u : E) (z - δ) ⊆
        trimHalfSpace (V u : E) z := by
      rintro x (hx | hx)
      · exact le_of_eq hx
      · have hx' : ⟪(V u : E), x⟫ ≤ z - δ := hx
        exact show ⟪(V u : E), x⟫ ≤ z by linarith
    have hu := measure_mono (μ := μ) hsub
    rw [measure_union hdis (isClosed_trimHalfSpace _ _).measurableSet] at hu
    have ht := ENNReal.toReal_mono (measure_ne_top _ _) hu
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at ht
    have e := h (V u) (by rw [dist_self]; exact hδ') (z - δ) z
      (by rw [show z - δ - z = -δ by ring, abs_neg, abs_of_pos hδ]; exact hδδ)
      (by rw [sub_self, abs_zero]; exact hδ')
    rw [show z - (z - δ) = δ by ring, abs_of_pos hδ] at e
    have e' := (abs_le.1 e).2
    have hp := le_abs_self p₀
    unfold halfSpaceProb at e'
    nlinarith
  have h0 : (μ {x : E | ⟪(V u : E), x⟫ = z}).toReal ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hpos : 0 < |p₀| + 1 := by positivity
    have hm := key (min (δ' / 2) (η / (|p₀| + 1))) (lt_min (by positivity) (by positivity))
      (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have : (|p₀| + 1) * min (δ' / 2) (η / (|p₀| + 1)) ≤ η := by
      calc (|p₀| + 1) * min (δ' / 2) (η / (|p₀| + 1)) ≤ (|p₀| + 1) * (η / (|p₀| + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
        _ = η := by field_simp
    linarith
  have := (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm h0 ENNReal.toReal_nonneg)
  exact this.resolve_right (measure_ne_top _ _)

omit [FiniteDimensional ℝ E] in
/-- `P(H(v, r) Δ H_P(u)) → 0` as `(v, r) → (V(u), R(u)V(u)'u)`. -/
theorem tendsto_measure_symmDiff (H : TrimmingHyp μ α ε V p) (u : 𝕊) {q : ℕ → 𝕊 × ℝ}
    (hq : Tendsto q atTop (𝓝 (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u))) :
    Tendsto (fun n => μ (symmDiff (trimHalfSpace ((q n).1 : E) (q n).2)
      (trimHalfSpace (V u : E) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)))) atTop
      (𝓝 0) := by
  have hnull := H.measure_hyperplane u
  set z := trimLevel (trimRadius α (halfSpaceProb μ)) V u with hz
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
    (A := ∅) MeasurableSet.empty (As := fun n => symmDiff (trimHalfSpace ((q n).1 : E) (q n).2)
      (trimHalfSpace (V u : E) z))
    (fun n => (isClosed_trimHalfSpace _ _).measurableSet.symmDiff
      (isClosed_trimHalfSpace _ _).measurableSet) ?_
  · simpa using h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
  have hx' : ⟪(V u : E), x⟫ ≠ z := hx
  have ht : Tendsto (fun n => ⟪((q n).1 : E), x⟫ - (q n).2) atTop
      (𝓝 (⟪(V u : E), x⟫ - z)) :=
    (((continuous_subtypeVal.tendsto _).comp ((continuous_fst.tendsto _).comp hq)).inner
      tendsto_const_nhds).sub ((continuous_snd.tendsto _).comp hq)
  rcases lt_or_gt_of_ne hx' with hlt | hgt
  · filter_upwards [ht.eventually (gt_mem_nhds (sub_neg.2 hlt))] with n hn
    have h1 : x ∈ trimHalfSpace ((q n).1 : E) (q n).2 :=
      show ⟪((q n).1 : E), x⟫ ≤ (q n).2 by linarith
    have h2 : x ∈ trimHalfSpace (V u : E) z := show ⟪(V u : E), x⟫ ≤ z from hlt.le
    simp only [Set.mem_symmDiff, mem_empty_iff_false, iff_false]
    tauto
  · filter_upwards [ht.eventually (lt_mem_nhds (sub_pos.2 hgt))] with n hn
    have h1 : x ∉ trimHalfSpace ((q n).1 : E) (q n).2 := fun h1 => by
      have : ⟪((q n).1 : E), x⟫ ≤ (q n).2 := h1
      linarith
    have h2 : x ∉ trimHalfSpace (V u : E) z := fun h2 => by
      have : ⟪(V u : E), x⟫ ≤ z := h2
      linarith
    simp only [Set.mem_symmDiff, mem_empty_iff_false, iff_false]
    tauto

omit [FiniteDimensional ℝ E] in
/-- **The book's tangent set is contained in `trimTangent`**: under `TrimmingHyp`, every `h`
that is uniformly continuous for `ρ_P` (`halfSpaceRho`), i.e. every `h ∈ UC(ℋ, ρ_P)` (p. 541),
lies in `trimTangent`. Only `ρ_P`-continuity at the half-spaces `H_P(u)` is used. -/
theorem mem_trimTangent_of_rho (H : TrimmingHyp μ α ε V p) {h : LInf (𝕊 × ℝ)}
    (hh : ∀ ε' > 0, ∃ δ > 0, ∀ q q', halfSpaceRho μ q q' < δ → |h q - h q'| < ε') :
    h ∈ trimTangent (trimRadius α (halfSpaceProb μ)) V := by
  show ∀ u, ContinuousAt (⇑h) (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)
  intro u
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro q hq
  have hs := H.tendsto_measure_symmDiff u hq
  have h1 : Tendsto (fun n => Real.sqrt (μ (symmDiff (trimHalfSpace ((q n).1 : E) (q n).2)
      (trimHalfSpace (V u : E) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)))).toReal)
      atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs)
    simpa only [Function.comp_def, ENNReal.toReal_zero, Real.sqrt_zero] using this
  have hρ : Tendsto (fun n => halfSpaceRho μ (q n)
      (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)) atTop (𝓝 0) :=
    squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => halfSpaceRho_le _ _) h1
  rw [Metric.tendsto_atTop]
  intro ε' hε'
  obtain ⟨δ, hδ, hδh⟩ := hh ε' hε'
  obtain ⟨N, hN⟩ := (hρ.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact hδh _ _ (hN n hn)⟩

end TrimmingHyp

variable [FiniteDimensional ℝ E] {μ : Measure E} [IsProbabilityMeasure μ] {α ε : ℝ}
  {V : 𝕊 → 𝕊} {p : 𝕊 → ℝ → ℝ}

/-- **Lemma 3.10.34** (pp. 540–541), directional form: under `TrimmingHyp`, the trimming map
`φ : 𝓜 ⊂ ℓ^∞(ℋ) → ℓ^∞(S^{d−1})`, `φ(P) = R_P`, is Hadamard directionally differentiable at `P`
tangentially to `trimTangent`, with derivative `trimDeriv`. -/
theorem hadamardDirDiff_trimMap (H : TrimmingHyp μ α ε V p) :
    HadamardDirDiff (trimMap α) (trimDomain E) (halfSpaceCdf μ)
      (trimTangent (trimRadius α (halfSpaceProb μ)) V)
      (trimDeriv (trimRadius α (halfSpaceProb μ)) V p) := by
  obtain ⟨m, hm, hden⟩ := H.exists_denom_lower
  refine ⟨(continuous_trimDeriv hm hden).continuousOn, ?_⟩
  intro t h h₀ h₀D ht ht0 hh hdom
  choose μn hμn hμeq using hdom
  have hFn : ∀ n q, halfSpaceProb (μn n) q = halfSpaceProb μ q + t n * h n q := fun n q => by
    have := hμn n
    have e1 := congrFun (coe_halfSpaceCdf (μ := μn n)) q
    have e2 := congrFun (coe_halfSpaceCdf (μ := μ)) q
    rw [← e1, hμeq n, linf_add_smul_apply, e2]
  have hcoord : ∀ n u, ((t n)⁻¹ • (trimMap α (halfSpaceCdf μ + t n • h n) -
      trimMap α (halfSpaceCdf μ)) - trimDeriv (trimRadius α (halfSpaceProb μ)) V p h₀) u =
      (t n)⁻¹ * (trimRadius α (halfSpaceProb (μn n)) u - trimRadius α (halfSpaceProb μ) u) -
        trimDeriv (trimRadius α (halfSpaceProb μ)) V p h₀ u := by
    intro n u
    have := hμn n
    rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply,
      ← hμeq n, trimMap_halfSpaceCdf_apply H.alpha_pos,
      trimMap_halfSpaceCdf_apply H.alpha_pos, smul_eq_mul]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_norm_linf_of_forall_seq fun u => ?_
  refine (tendsto_congr fun n => hcoord n (u n)).2 ?_
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨u₀, ψ, hψ, hlim⟩ := CompactSpace.tendsto_subseq (u ∘ ns)
  refine ⟨ψ, ?_⟩
  have hm' : Tendsto (fun k => ns (ψ k)) atTop atTop := hns.comp hψ.tendsto_atTop
  have h1 := H.tendsto_quot (μn := fun k => μn (ns (ψ k))) (fun k => hμn _)
    (t := fun k => t (ns (ψ k))) (fun k => ht _) (ht0.comp hm') (hh.comp hm')
    (fun k q => hFn _ q) hlim (h₀D u₀)
  have hcont : ContinuousAt (⇑(trimDeriv (trimRadius α (halfSpaceProb μ)) V p h₀)) u₀ := by
    have e : ⇑(trimDeriv (trimRadius α (halfSpaceProb μ)) V p h₀) = fun u =>
        -h₀ (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u) /
          (⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)) :=
      funext (trimDeriv_apply hm hden h₀)
    rw [e]
    have hg : ContinuousAt
        (fun u : 𝕊 => (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)) u₀ :=
      (H.continuous_radius_normal.2.prodMk H.continuous_level).continuousAt
    have hden_c : Continuous fun u : 𝕊 => ⟪(V u : E), (u : E)⟫ *
        p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u) :=
      ((continuous_subtypeVal.comp H.continuous_radius_normal.2).inner
        continuous_subtypeVal).mul H.continuous_density
    exact (ContinuousAt.comp (g := ⇑h₀)
      (f := fun u : 𝕊 => (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)) (h₀D u₀) hg).neg.div
      hden_c.continuousAt
      (lt_of_lt_of_le hm (hden u₀)).ne'
  have h2 := hcont.tendsto.comp hlim
  have := h1.sub h2
  rw [trimDeriv_apply hm hden, sub_self] at this
  exact this

/-- **Lemma 3.10.34** (vdV&W (2023), pp. 540–541): under `TrimmingHyp`, the trimming map
`φ(P) = R_P`, `φ : 𝓜 ⊂ ℓ^∞(ℋ) → ℓ^∞(S^{d−1})`, is Hadamard differentiable at `P` tangentially to
the closed subspace `trimTangent`, with derivative
`φ'_P(h)(u) = −h(H_P(u)) / (u'V_P(u) p(u'V_P(u)R_P(u); V_P(u)))` (`trimDeriv`), through Fang and
Santos (2019), Proposition 2.1. -/
theorem hadamardDiff_trimMap (H : TrimmingHyp μ α ε V p) :
    HadamardDiff (trimMap α) (trimDomain E) (halfSpaceCdf μ)
      (trimTangent (trimRadius α (halfSpaceProb μ)) V)
      (trimDeriv (trimRadius α (halfSpaceProb μ)) V p) := by
  obtain ⟨m, hm, hden⟩ := H.exists_denom_lower
  exact (hadamardDirDiff_and_isLinearOn_iff _).1
    ⟨hadamardDirDiff_trimMap H, isLinearOn_trimDeriv hm hden _⟩

/-- **Example 3.10.35** (vdV&W (2023), pp. 542–543) for a general estimator: under the hypotheses
of Lemma 3.10.34 (`TrimmingHyp`), if `r_n(ℙ_n − P) ⇝ L` in `ℓ^∞(ℋ)` for some `r_n → ∞` and random
probability measures `ℙ_n` (for the empirical measure of an i.i.d. sample, `r_n = √n` and `L`
is the law of the `P`-Brownian bridge `𝔾_P` on the Vapnik–Červonenkis class of half-spaces), with
`L` tight and almost all its paths in the tangent set, then
`r_n(R_{ℙ_n} − R_P) − φ'_P(r_n(ℙ_n − P)) → 0` in outer probability and
`r_n(R_{ℙ_n} − R_P) ⇝ L ∘ φ'_P⁻¹` in `ℓ^∞(S^{d−1})`, i.e. the law of
`−𝔾_P(H_P(u)) / (u'V_P(u) p(u'V_P(u)R_P(u); V_P(u)))`. The weak convergence of the input, its
tightness and the path property are hypotheses. -/
theorem weakConv_trimMap (H : TrimmingHyp μ α ε V p) {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {μn : ∀ n, Ω n → Measure E}
    (hμn : ∀ n ω, IsProbabilityMeasure (μn n ω)) {L : Measure (LInf (𝕊 × ℝ))}
    [IsProbabilityMeasure L]
    (hconv : WeakConv P (fun n ω => r n • (halfSpaceCdf (μn n ω) - halfSpaceCdf μ)) atTop L)
    (htight : ∀ η : ℝ, 0 < η → ∃ K : Set (LInf (𝕊 × ℝ)), IsCompact K ∧
      ENNReal.ofReal (1 - η) ≤ L K)
    (hpath : ∀ᵐ h ∂L, h ∈ trimTangent (trimRadius α (halfSpaceProb μ)) V) :
    (∀ η : ℝ, 0 < η → Tendsto (fun n => P n {ω | η < ‖r n • (trimMap α (halfSpaceCdf (μn n ω)) -
      trimMap α (halfSpaceCdf μ)) - trimDeriv (trimRadius α (halfSpaceProb μ)) V p
        (r n • (halfSpaceCdf (μn n ω) - halfSpaceCdf μ))‖}) atTop (𝓝 0)) ∧
    WeakConv P (fun n ω => r n • (trimMap α (halfSpaceCdf (μn n ω)) -
      trimMap α (halfSpaceCdf μ))) atTop
      (L.map (trimDeriv (trimRadius α (halfSpaceProb μ)) V p)) := by
  obtain ⟨m, hm, hden⟩ := H.exists_denom_lower
  exact (hadamardDiff_trimMap H).deltaMethod (continuous_trimDeriv hm hden) hr
    (fun n ω => ⟨μn n ω, hμn n ω, rfl⟩) hconv
    (exists_isCompact_subset_measure_compl_le (isClosed_trimTangent _ _) htight hpath)

end Hadamard

end TrimGeometry

section TrimExample

/-! ### Non-vacuity: the uniform law on `[−1/2, 1/2]` with `α = 1/4`

In dimension one (`E = ℝ`, `S⁰ = {−1, 1}`), `P(H(±1, r)) = r + 1/2` on `[−1/2, 1/2]`, the
trimmed region is `K_P = [−1/4, 1/4]`, `R_P ≡ 1/4`, `V_P(u) = u` and the density is `1`. -/

/-- The uniform law on `[−1/2, 1/2]`. -/
noncomputable def trimExampleMeasure : Measure ℝ := volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))

instance : IsProbabilityMeasure trimExampleMeasure :=
  ⟨by rw [trimExampleMeasure, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

theorem trimExample_inner (a b : ℝ) : ⟪a, b⟫ = a * b := by
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

theorem trimExample_sphere (v : sphere (0 : ℝ) 1) : (v : ℝ) = 1 ∨ (v : ℝ) = -1 := by
  have h := v.2
  rw [mem_sphere_zero_iff_norm, Real.norm_eq_abs] at h
  exact (abs_eq zero_le_one).1 h

theorem trimExample_prob (v : sphere (0 : ℝ) 1) {r : ℝ} (hr : r ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    halfSpaceProb trimExampleMeasure (v, r) = r + 1 / 2 := by
  obtain ⟨hr1, hr2⟩ := hr
  unfold halfSpaceProb trimExampleMeasure
  rw [Measure.restrict_apply (isClosed_trimHalfSpace _ _).measurableSet]
  rcases trimExample_sphere v with hv | hv
  · have e : trimHalfSpace (v : ℝ) r ∩ Icc (-1 / 2) (1 / 2) = Icc (-1 / 2) r := by
      ext x
      simp only [trimHalfSpace, mem_inter_iff, mem_ofPred_eq, mem_Icc, hv, trimExample_inner,
        one_mul]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [e, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  · have e : trimHalfSpace (v : ℝ) r ∩ Icc (-1 / 2) (1 / 2) = Icc (-r) (1 / 2) := by
      ext x
      simp only [trimHalfSpace, mem_inter_iff, mem_ofPred_eq, mem_Icc, hv, trimExample_inner,
        neg_mul, one_mul]
      constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨by linarith, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith, h2⟩
    rw [e, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring

theorem trimExample_prob_ge_iff (v : sphere (0 : ℝ) 1) (r : ℝ) :
    1 - 1 / 4 ≤ halfSpaceProb trimExampleMeasure (v, r) ↔ 1 / 4 ≤ r := by
  constructor
  · intro h
    by_contra hr
    push Not at hr
    rcases le_or_gt (-1 / 2) r with h1 | h1
    · rw [trimExample_prob v ⟨h1, by linarith⟩] at h
      linarith
    · have := halfSpaceProb_mono (μ := trimExampleMeasure) v h1.le
      rw [trimExample_prob v ⟨le_rfl, by norm_num⟩] at this
      linarith
  · intro h
    have := halfSpaceProb_mono (μ := trimExampleMeasure) v h
    rw [trimExample_prob v ⟨by norm_num, by norm_num⟩] at this
    linarith

theorem trimExample_region :
    trimRegion (1 / 4) (halfSpaceProb trimExampleMeasure) = Icc (-1 / 4 : ℝ) (1 / 4) := by
  ext x
  simp only [trimRegion, mem_ofPred_eq, mem_Icc]
  constructor
  · intro h
    have h1 := h (⟨1, by simp⟩, 1 / 4) ((trimExample_prob_ge_iff _ _).2 le_rfl)
    have h2 := h (⟨-1, by simp⟩, 1 / 4) ((trimExample_prob_ge_iff _ _).2 le_rfl)
    simp only [trimExample_inner] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ ⟨v, r⟩ hq
    have hr := (trimExample_prob_ge_iff v r).1 hq
    simp only [trimExample_inner]
    rcases trimExample_sphere v with hv | hv <;> rw [hv] <;> linarith

theorem trimExample_radius (u : sphere (0 : ℝ) 1) :
    trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure) u = 1 / 4 := by
  have hset : {r : ℝ | 0 ≤ r ∧ r • (u : ℝ) ∉
      trimRegion (1 / 4) (halfSpaceProb trimExampleMeasure)} = Ioi (1 / 4) := by
    ext r
    rw [trimExample_region]
    simp only [mem_ofPred_eq, mem_Icc, mem_Ioi, smul_eq_mul, not_and_or, not_le]
    rcases trimExample_sphere u with hu | hu <;> rw [hu] <;> constructor
    · rintro ⟨h0, h | h⟩ <;> linarith
    · intro h; exact ⟨by linarith, Or.inr (by linarith)⟩
    · rintro ⟨h0, h | h⟩ <;> linarith
    · intro h; exact ⟨by linarith, Or.inl (by linarith)⟩
  unfold trimRadius
  rw [hset, csInf_Ioi]

theorem trimExample_level (u : sphere (0 : ℝ) 1) :
    trimLevel (trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure)) id u = 1 / 4 := by
  rw [trimLevel, trimExample_radius, id, real_inner_self_eq_norm_sq, norm_coe_sphere]
  norm_num

/-- The uniform law on `[−1/2, 1/2]` satisfies the hypotheses of Lemma 3.10.34 with `α = 1/4`,
`ε = 1/4`, `V(u) = u` and density `1`. -/
theorem trimExample_hyp :
    TrimmingHyp trimExampleMeasure (1 / 4) (1 / 4) id fun _ _ => 1 where
  alpha_pos := by norm_num
  eps_pos := by norm_num
  ball_subset := by
    rw [trimExample_region]
    intro x hx
    rw [mem_closedBall, Real.dist_eq, sub_zero] at hx
    have := abs_le.1 hx
    exact ⟨by linarith, by linarith⟩
  regular := by
    intro u w h
    have hx : (1 / 4 : ℝ) * w ∈ trimRegion (1 / 4) (halfSpaceProb trimExampleMeasure) := by
      rw [trimExample_region]
      rcases trimExample_sphere w with hw | hw <;> rw [hw] <;> norm_num
    have := h _ hx
    rw [trimExample_radius] at this
    simp only [trimExample_inner] at this
    apply Subtype.ext
    rcases trimExample_sphere w with hw | hw <;> rcases trimExample_sphere u with hu | hu <;>
      simp only [id, hw, hu] at this ⊢ <;> norm_num at this
  density_pos := fun _ => one_pos
  slope := by
    intro u
    rw [trimExample_level]
    intro η hη
    refine ⟨1 / 8, by norm_num, fun v _ r r' hr hr' => ?_⟩
    have h1 := abs_lt.1 hr
    have h2 := abs_lt.1 hr'
    rw [trimExample_prob v ⟨by linarith, by linarith⟩, trimExample_prob v ⟨by linarith,
      by linarith⟩]
    have e : r' + 1 / 2 - (r + 1 / 2) - 1 * (r' - r) = 0 := by ring
    rw [e, abs_zero]
    positivity

/-- Non-vacuity of Lemma 3.10.34 (`hadamardDiff_trimMap`): the uniform law on `[−1/2, 1/2]`. -/
example : HadamardDiff (trimMap (1 / 4)) (trimDomain ℝ) (halfSpaceCdf trimExampleMeasure)
    (trimTangent (trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure)) id)
    (trimDeriv (trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure)) id fun _ _ => 1) :=
  hadamardDiff_trimMap trimExample_hyp

/-- Non-vacuity of Example 3.10.35 (`weakConv_trimMap`): the degenerate estimator `ℙ_n = P`,
limit `0`. -/
example : WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun n (_ : Unit) => (n : ℝ) • (trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure) -
      trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure))) atTop
    ((Measure.dirac (0 : LInf (sphere (0 : ℝ) 1 × ℝ))).map
      (trimDeriv (trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure)) id fun _ _ => 1)) := by
  refine (weakConv_trimMap trimExample_hyp (P := fun _ : ℕ => Measure.dirac ())
    tendsto_natCast_atTop_atTop (μn := fun _ _ => trimExampleMeasure) (fun _ _ => inferInstance)
    ?_ ?_ ?_).2
  · simp only [sub_self, smul_zero]
    exact weakConv_const_dirac 0
  · intro η _
    refine ⟨{0}, isCompact_singleton, ?_⟩
    rw [Measure.dirac_apply_of_mem (mem_singleton 0)]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  · exact (ae_dirac_iff (isClosed_trimTangent _ _).measurableSet).2
      (by exact (trimTangent _ _).zero_mem)

end TrimExample


end EmpiricalProcess
