/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootBootstrap
import EmpiricalProcess.Statistics.MEstimators

/-!
# Limit distributions of M-estimators through the argmax theorem

van der Vaart and Wellner (2023), §3.2, Theorem 3.2.10 (M-estimator, asymptotic distribution,
pp. 400–401) and the cube-root Examples 3.2.13–3.2.14 (pp. 402–405). The book's route is: a rate
`rₙ(θ̂ₙ − θ₀) = O*_P(1)` (Theorem 3.2.5, `MEstimators.boundedOuterProb_rate_mul_dist`), weak
convergence of the rescaled criterion `h ↦ rₙ²(ℙₙ m_{θ₀+h/rₙ} − ℙₙ m_{θ₀})` in `ℓ^∞(K)` for
every compact `K`, uniqueness of the maximizer of the limit, and the argmax continuous mapping
theorem (Theorem 3.2.2, `weakConv_argmax` in `EmpiricalProcess/Weak/Argmax.lean`). This file
proves the general form of that route; the inputs the book takes from Theorems 2.11.24/2.11.25
and Proposition A.2.25 are hypotheses here (see "Not formalized"). Under a uniform entropy
condition the convergence `hconv` is derived from Theorem 2.11.24 in
`EmpiricalProcess.Statistics.ArgmaxChangingClasses`, and under a bracketing condition from
Theorem 2.11.25 in `EmpiricalProcess.Statistics.ArgmaxChangingClassesBracketing`.

## Main declarations

* `weakConv_argmax_of_dominated`: **the general argmax-limit theorem.** Criteria `Mₙ` on an
  arbitrary set `Θ` (with feasible sets `Sₙ ⊆ Θ` that may depend on `n`), local criteria `Zₙ` on a
  topological space `H`, and local estimators `ĥₙ`, linked only by
  `Zₙ(ĥₙ) = aₙ(Mₙ(θ̂ₙ) − cₙ)` and the domination `Zₙ(h) ≤ aₙ(Mₙ(θ) − cₙ)` for some `θ ∈ Sₙ`
  (`aₙ > 0` deterministic, `cₙ` random). If `Zₙ ⇝ Z` in `ℓ^∞(K)` for compact `K`, the paths of
  `Z` are upper semicontinuous with a unique maximum at a tight `ĥ`, `ĥₙ` is tight and
  `Mₙ(θ̂ₙ) ≥ sup_{Sₙ} Mₙ − o_P(aₙ⁻¹)`, then `ĥₙ ⇝ ĥ`. Its deterministic core is
  `exists_lt_of_exists_lt_of_dominated`.
* `weakConv_argmax_of_eventually`, `weakConv_argmax_add_drift_of_uniform`: Theorem 3.2.2 with
  restrictions agreeing with the process only eventually, and its process-plus-drift form
  without boundedness of the drift for every `n` (generalizing
  `CubeRoot.weakConv_argmax_add_drift`).
* `localCrit`: the localized criterion `h ↦ a (f(θc + h/r) − f(θc)) 1{θc + h/r ∈ Θ}` on a normed
  space, with separate scales `a` (criterion) and `r` (parameter); the library's
  `CubeRoot.localize` is the case `a = r²` (`localize_eq_localCrit`).
* `weakConv_localCrit_argmax`: `rₙ(θ̂ₙ − θₙ) ⇝ argmax Z` when the localized criteria converge.
* `weakConv_localCrit_argmax_add_drift`: **Theorem 3.2.10, general form** (centred process plus
  deterministic drift): `aₙ`, `rₙ`, deterministic centres `θₙ`, deterministic centring criteria
  `M̄ₙ` and drift limit `q` all general.
* `eventually_abs_localCrit_sub_le`, `tendsto_localCrit_of_expansion`: the drift converges
  uniformly on compacta when `M(θ₀ + k) = M(θ₀) + q(k) + o(‖k‖^β)` with `q` positively
  homogeneous of degree `β ≥ 0` and `aₙ = rₙ^β` (the book: `β = 2`, `q(h) = ½h′Vh`, p. 401,
  "By the two-times differentiability …"). The quadratic case is
  `tendsto_localCrit_of_quadExpansion`.
* `weakConv_argmax_of_expansion`, `weakConv_argmax_of_quadExpansion`: Theorem 3.2.10 with the
  drift from the expansion.
* `tight_of_boundedOuterProb_norm`, `weakConv_argmax_of_rate_of_quadExpansion`: the tightness
  step of the proof ("By the discussion preceding the theorem … uniformly tight", p. 401) from
  the `O*_P` rate of Theorem 3.2.5 in a proper space, and Theorem 3.2.10 with the rate as input.
* `weakConv_cubeRoot_argmax`: the cube-root case `rₙ = n^{1/3}`, `aₙ = n^{2/3}` of
  Example 3.2.13 (pp. 402–403). Example 3.2.14 (pp. 403–405) has an `n`-dependent centring
  (the slope `f(t) + xn^{−1/3}`) and the drift `½f′(t)h² − xh`; it is an instance of
  `weakConv_localCrit_argmax_add_drift` with `n`-dependent `M̄ₙ` and the drift convergence as the
  hypothesis `hq`, not of the corollaries with a fixed quadratic drift (`hq` and the convergence
  of the localized processes are derived in `EmpiricalProcess.Statistics.ArgmaxMonotoneDensity`).

## Generality and deviations (the library's own conventions)

* The parameter set of the abstract theorem is an arbitrary type and the local parameter space an
  arbitrary topological space; the localization `θ ↦ h` is not fixed. The book: an open subset
  of Euclidean space, `h = rₙ(θ − θ₀)`.
* Criterion scale `aₙ` and parameter scale `rₙ` are independent (the book: `aₙ = rₙ²`, forced by
  its quadratic drift); with the expansion of degree `β` the scale is `aₙ = rₙ^β`. Nonsmooth
  drifts (for instance `β = 1`, `q(h) = −|h|`) are covered.
* Centres `θₙ` and centring criteria `M̄ₙ` may depend on `n` (e.g. a bootstrap centred at
  `θ̂ₙ` along a fixed sample, as in `CubeRoot.weakConv_reshapedBootstrap_argmax_of_fixedSample`).
* Near maximization `Mₙ(θ̂ₙ) ≥ sup Mₙ − o_P(aₙ⁻¹)` is the event form of `Argmax.lean`:
  `P*(∃ θ ∈ Sₙ, Mₙ(θ̂ₙ) + ε/aₙ < Mₙ(θ)) → 0` for every `ε > 0`. The book requires near
  maximization and consistency, then derives the rate; here tightness of `rₙ(θ̂ₙ − θ₀)` (in the
  `limsup` form of `Argmax.lean`) is the input, and `weakConv_argmax_of_rate_of_quadExpansion`
  takes the `O*_P` conclusion of Theorem 3.2.5 instead.
* The "twice continuously differentiable with nonsingular `V`" of Theorem 3.2.10 is replaced by the
  two-term expansion, which the book's footnote ♯ (p. 400) says suffices; nonsingularity of `V`
  is used in the book only for the rate and the uniqueness of the maximizer, which are inputs
  here. `V` is a continuous bilinear form (as in `CubeRootBootstrap.lean`); the book's `½h′Vh`
  is `½ V h h`.
* Restrictions to compacta are given as data, as in `Argmax.lean`. The drift
  `aₙ(M̄ₙ(θₙ + h/rₙ) − M̄ₙ(θₙ))1{·}` need not be bounded on compacta for every `n`: uniform
  convergence to a limit bounded on compacta makes it eventually bounded on each compact
  (`weakConv_argmax_add_drift_of_uniform`). The membership `θₙ, θ̂ₙ ∈ Θ` and the sign of `rₙ` are
  required only eventually.
* Outside the localized parameter set the localized criterion is `0` (its value at `h = 0`), as in
  `CubeRoot.localize`; the conclusion does not depend on this choice, only the domination does.

## Not formalized

* The weak convergence of the centred process `h ↦ (rₙ²/√n)𝔾ₙ(m_{θ₀+h/rₙ} − m_{θ₀})` in
  `ℓ^∞(K)` is the hypothesis `hconv` here; its limit `G` is arbitrary (the book: zero-mean
  Gaussian). Under the hypotheses of Theorem 2.11.24 for the localized classes it is derived in
  `EmpiricalProcess.Statistics.ArgmaxChangingClasses` (`weakConv_localCrit_of_changingClass`,
  `weakConv_localCrit_argmax_of_changingClass`), and under those of Theorem 2.11.25 in
  `EmpiricalProcess.Statistics.ArgmaxChangingClassesBracketing`
  (`weakConv_localCrit_argmax_of_changingClassBracketing`). The derivation of those hypotheses
  from (3.2.8)/(3.2.9) and the conditions on `φ` is missing in general; for the localized classes
  of Examples 3.2.13–3.2.14 the hypotheses of Theorem 2.11.25 are verified directly
  (`WindowEstimator.changingClassBracketing_localCritClass_windowCrit`,
  `MonotoneDensity.changingClassBracketing_localCritClass_halfLine`).
* The theorems here take the uniqueness of the maximizer and the existence of a version of `G`
  with continuous paths as the hypotheses `hpath`, `hltight`. Proposition A.2.25 (a.s. unique
  maximizers of Gaussian processes) is proved in `Probability/GaussianArgmax.lean`
  (`GaussianArgmax.ae_eq_of_isMax_add`). `Statistics/ArgmaxGaussian.lean` derives `hpath` from
  it for a Gaussian `G` in `weakConv_localCrit_argmax_add_drift`,
  `weakConv_argmax_of_quadExpansion`, `weakConv_cubeRoot_argmax` and
  `weakConv_localCrit_argmax_of_changingClass`. There, continuity of the covariance of `G` is a
  hypothesis, and so are existence and measurability of a maximizer (`hl`, almost surely a
  maximizer). `Statistics/ArgmaxMaximizer.lean` constructs a measurable, tight maximizer when the
  limit paths are almost surely continuous with at most one point of maximum, on a
  second-countable σ-compact space with its Borel σ-algebra and along a nontrivial filter
  (`ArgmaxMaximizer.exists_weakConv_localCrit_argmax_add_drift`, the `exists_` counterparts of
  the theorems here, and the Gaussian corollaries).
* Examples 3.2.13–3.2.14 are not proved here. Example 3.2.13 is
  `WindowEstimator.weakConv_windowEstimator` in `EmpiricalProcess.Statistics.ArgmaxIntegralMode`,
  with every input derived (the localized criterion through Theorem 2.11.25, the rate, the
  consistency, the drift, and a two-sided Brownian motion with an a.s. unique maximizer as the
  limit). For Example 3.2.14, `MonotoneDensity.weakConv_switchingArgmax` in
  `EmpiricalProcess.Statistics.ArgmaxMonotoneDensity` derives the convergence of the localized
  processes and of the drift, and `MonotoneDensity.weakConv_switchingArgmax_of_antitoneOn_Ici`
  in `EmpiricalProcess.Statistics.ArgmaxMonotoneDensityGlobal` derives the tightness as well.
  Example 3.2.15 is `CurrentStatus.weakConv_currentStatusArgmax_prod` in
  `EmpiricalProcess.Statistics.ArgmaxCurrentStatusProduct`, with every input of the argmax
  argument derived. The law of
  `argmax_h (Z(h) − h²)` (Problem 3.2.5) and the switching relations of Examples 3.2.14–3.2.15
  are not formalized (in `EmpiricalProcess.Statistics.ArgmaxMonotoneDensitySwitching` the
  relation of Example 3.2.14 is a hypothesis).
* Theorems 3.2.20, 3.2.22 and Corollary 3.2.24 (pp. 410–413) are asymptotic-normality results
  obtained through Theorem 3.2.16 (linearization), not through the argmax theorem; they are not
  in this file. Their final step is `MEstimators.tendstoZero_linearization_of_rate`.
-/

namespace EmpiricalProcess

namespace ArgmaxLimits

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

/-! ### The general argmax-limit theorem -/

/-- **Deterministic core of the rescaling.** If `Z(ĥ) = a(M(θ̂) − c)`, every value of `Z` is
dominated by `a(M(θ) − c)` for some `θ ∈ S`, and `a > 0`, then a failure of near maximization of
`Z` by `ε` is a failure of near maximization of `M` over `S` by `ε / a`. -/
theorem exists_lt_of_exists_lt_of_dominated {H Θ : Type*} {Z : H → ℝ} {M : Θ → ℝ} {S : Set Θ}
    {a c ε : ℝ} (ha : 0 < a) {hh : H} {θh : Θ} (hcomp : Z hh = a * (M θh - c))
    (hdom : ∀ h, ∃ θ ∈ S, Z h ≤ a * (M θ - c)) (h : ∃ h, Z hh + ε < Z h) :
    ∃ θ ∈ S, M θh + ε / a < M θ := by
  obtain ⟨h, hlt⟩ := h
  obtain ⟨θ, hθS, hle⟩ := hdom h
  refine ⟨θ, hθS, ?_⟩
  rw [hcomp] at hlt
  have h1 : ε < (M θ - M θh) * a := by nlinarith
  have h2 : ε / a < M θ - M θh := (div_lt_iff₀ ha).2 h1
  linarith

section Abstract

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- Near maximization of `Mₙ` over `Sₙ` up to `o_P(aₙ⁻¹)` gives near maximization of the local
criterion `Zₙ` up to `o_P(1)` (the rescaling step of the proof of Theorem 3.2.10, p. 401, in the
abstract form of `exists_lt_of_exists_lt_of_dominated`). -/
theorem tendsto_measure_exists_lt_of_dominated {H Θ : Type*} {Z : ∀ i, Ω i → H → ℝ}
    {M : ∀ i, Ω i → Θ → ℝ} {S : ι → Set Θ} {a : ι → ℝ} {c : ∀ i, Ω i → ℝ}
    {hn : ∀ i, Ω i → H} {θn : ∀ i, Ω i → Θ} (ha : ∀ᶠ i in l, 0 < a i)
    (hcomp : ∀ᶠ i in l, ∀ ω, Z i ω (hn i ω) = a i * (M i ω (θn i ω) - c i ω))
    (hdom : ∀ᶠ i in l, ∀ ω h, ∃ θ ∈ S i, Z i ω h ≤ a i * (M i ω θ - c i ω))
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ S i,
      M i ω (θn i ω) + ε / a i < M i ω θ}) l (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => μ i {ω | ∃ h, Z i ω (hn i ω) + ε < Z i ω h}) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hnear ε hε)
    (Eventually.of_forall fun i => zero_le) ?_
  filter_upwards [ha, hcomp, hdom] with i hai hci hdi
  exact measure_mono fun ω hω => exists_lt_of_exists_lt_of_dominated hai (hci ω) (hdi ω) hω

/-- **The general argmax-limit theorem** (the scheme of Theorem 3.2.10, pp. 400–401, and of
Examples 3.2.13–3.2.14, at the level of generality of Theorem 3.2.2). Let `Mₙ` be criteria on an
arbitrary set `Θ`, `Sₙ ⊆ Θ` feasible sets, `θ̂ₙ` estimators with
`Mₙ(θ̂ₙ) ≥ sup_{Sₙ} Mₙ − o_P(aₙ⁻¹)` for deterministic `aₙ > 0`, and let `Zₙ` be local criteria on a
topological space `H` with local estimators `ĥₙ`, related by
`Zₙ(ĥₙ) = aₙ(Mₙ(θ̂ₙ) − cₙ)` and `∀ h, ∃ θ ∈ Sₙ, Zₙ(h) ≤ aₙ(Mₙ(θ) − cₙ)` (random `cₙ`). If
`Zₙ ⇝ Z` in `ℓ^∞(K)` for every compact `K`, almost all paths of `Z` are upper semicontinuous with
a unique maximum at a measurable, tight `ĥ`, and `ĥₙ` is tight (`limsup` form), then `ĥₙ ⇝ ĥ`.

The book's case: `Θ` open in `ℝᵏ`, `Sₙ = Θ`, `H = ℝᵏ`, `ĥₙ = rₙ(θ̂ₙ − θ₀)`,
`Zₙ(h) = rₙ²(Mₙ(θ₀ + h/rₙ) − Mₙ(θ₀))`, `aₙ = rₙ²`, `cₙ = Mₙ(θ₀)` (`weakConv_localCrit_argmax`).
The proof is `weakConv_argmax` (Theorem 3.2.2, p. 394) after
`tendsto_measure_exists_lt_of_dominated`. -/
theorem weakConv_argmax_of_dominated {H Θ : Type*} [TopologicalSpace H] [MeasurableSpace H]
    [OpensMeasurableSpace H]
    {M : ∀ i, Ω i → Θ → ℝ} {S : ι → Set Θ} {θn : ∀ i, Ω i → Θ}
    {a : ι → ℝ} {c : ∀ i, Ω i → ℝ}
    {Z : ∀ i, Ω i → H → ℝ} {ZK : ∀ K : Set H, ∀ i, Ω i → LInf K}
    (hZK : ∀ K : Set H, IsCompact K → ∀ i ω (h : K), ZK K i ω h = Z i ω h)
    {Z' : Ω' → H → ℝ} {ZK' : ∀ K : Set H, Ω' → LInf K}
    (hZK' : ∀ K : Set H, IsCompact K → ∀ ω (h : K), ZK' K ω h = Z' ω h)
    (hZK'm : ∀ K, IsCompact K → AEMeasurable (ZK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (ZK K) l (P.map (ZK' K)))
    {hn : ∀ i, Ω i → H} {hl : Ω' → H} (hlm : Measurable hl)
    (hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (Z' ω) ∧ ∀ h, h ≠ hl ω → Z' ω h < Z' ω (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε)
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | hn i ω ∉ K}) l ≤ ENNReal.ofReal ε)
    (ha : ∀ᶠ i in l, 0 < a i)
    (hcomp : ∀ᶠ i in l, ∀ ω, Z i ω (hn i ω) = a i * (M i ω (θn i ω) - c i ω))
    (hdom : ∀ᶠ i in l, ∀ ω h, ∃ θ ∈ S i, Z i ω h ≤ a i * (M i ω θ - c i ω))
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ S i,
      M i ω (θn i ω) + ε / a i < M i ω θ}) l (𝓝 0)) :
    WeakConv μ hn l (P.map hl) :=
  weakConv_argmax hZK hZK' hZK'm hconv hlm hpath hltight hntight
    (tendsto_measure_exists_lt_of_dominated ha hcomp hdom hnear)

/-- **Theorem 3.2.2 with eventual restrictions.** As `weakConv_argmax`, but the restriction
`MK K` need agree with `M` on the compact `K` only for eventually all `i` (for each `K`
separately). This is what a criterion plus a deterministic drift needs when the drift is bounded
on `K` only eventually. The proof is that of `weakConv_argmax`, applied for each `K` to the
process equal to `MK K` on `K` and to `M` off `K`, which eventually equals `M`. -/
theorem weakConv_argmax_of_eventually {H : Type*} [TopologicalSpace H] [MeasurableSpace H]
    [OpensMeasurableSpace H]
    {M : ∀ i, Ω i → H → ℝ} {MK : ∀ K : Set H, ∀ i, Ω i → LInf K}
    (hMK : ∀ K : Set H, IsCompact K → ∀ᶠ i in l, ∀ ω (h : K), MK K i ω h = M i ω h)
    {M' : Ω' → H → ℝ} {MK' : ∀ K : Set H, Ω' → LInf K}
    (hMK' : ∀ K : Set H, IsCompact K → ∀ ω (h : K), MK' K ω h = M' ω h)
    (hMK'm : ∀ K, IsCompact K → AEMeasurable (MK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (MK K) l (P.map (MK' K)))
    {hn : ∀ i, Ω i → H} {hl : Ω' → H} (hlm : Measurable hl)
    (hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (M' ω) ∧ ∀ h, h ≠ hl ω → M' ω h < M' ω (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε)
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | hn i ω ∉ K}) l ≤ ENNReal.ofReal ε)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ i {ω | ∃ h, M i ω (hn i ω) + ε < M i ω h}) l (𝓝 0)) :
    WeakConv μ hn l (P.map hl) := by
  classical
  have : IsProbabilityMeasure (P.map hl) :=
    (Measure.isProbabilityMeasure_map_iff hlm.aemeasurable).2 inferInstance
  refine weakConv_of_forall_isClosed fun F hF => ?_
  rw [Measure.map_apply hlm hF.measurableSet]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ) < ε / 2 := by positivity
  obtain ⟨K₁, hK₁, hP₁⟩ := hltight _ hε2
  obtain ⟨K₂, hK₂, hP₂⟩ := hntight _ hε2
  set K := K₁ ∪ K₂
  have hK : IsCompact K := hK₁.union hK₂
  -- the process equal to `MK K` on `K` and to `M` off `K`
  set Mt : ∀ i, Ω i → H → ℝ := fun i ω h =>
    if hh : h ∈ K then MK K i ω ⟨h, hh⟩ else M i ω h with hMt
  have hMtK : ∀ i ω (h : K), MK K i ω h = Mt i ω h := fun i ω h => by
    simp [hMt, h.2]
  have hMtev : ∀ᶠ i in l, Mt i = M i := by
    filter_upwards [hMK K hK] with i hi
    funext ω h
    by_cases hh : h ∈ K
    · simp only [hMt, hh, dite_true]
      exact hi ω ⟨h, hh⟩
    · simp [hMt, hh]
  have hnearK : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ i {ω | ∃ h, Mt i ω (hn i ω) + ε < Mt i ω h}) l (𝓝 0) := by
    intro e he
    refine (hnear e he).congr' ?_
    filter_upwards [hMtev] with i hi
    rw [hi]
  have hsep : ∀ᵐ ω ∂P, ∀ G : Set H, IsOpen G → hl ω ∈ G →
      ∃ δ > 0, ∀ h ∈ K, h ∉ G → M' ω h ≤ M' ω (hl ω) - δ :=
    hpath.mono fun ω hω G hG hx => exists_sep_of_upperSemicontinuous hω.1 hω.2 hK hG hx
  have hlem := limsup_measure_argmax_le (A := K) (B := K) (S := K) (union_self K).subset
    hMtK (hMK' K hK) (hMK'm K hK) (hconv K hK) hnearK hsep hF
  have hout : limsup (fun i => μ i {ω | hn i ω ∉ K}) l ≤ ENNReal.ofReal (ε / 2) :=
    (limsup_mono_ennreal fun i => measure_mono (s := {ω | hn i ω ∉ K})
      (t := {ω | hn i ω ∉ K₂}) fun ω hω h => hω (Or.inr h)).trans hP₂
  have hlK : P {ω | hl ω ∉ K} ≤ ENNReal.ofReal (ε / 2) :=
    (measure_mono (s := {ω | hl ω ∉ K}) (t := {ω | hl ω ∉ K₁})
      fun ω hω h => hω (Or.inl h)).trans hP₁
  calc limsup (fun i => μ i {ω | hn i ω ∈ F}) l
      ≤ limsup (fun i => μ i {ω | hn i ω ∈ F ∩ K} + μ i {ω | hn i ω ∉ K}) l := by
        refine limsup_mono_ennreal fun i => (measure_mono fun ω hω => ?_).trans
          (measure_union_le _ _)
        by_cases h : hn i ω ∈ K
        · exact Or.inl ⟨hω, h⟩
        · exact Or.inr h
    _ ≤ limsup (fun i => μ i {ω | hn i ω ∈ F ∩ K}) l +
          limsup (fun i => μ i {ω | hn i ω ∉ K}) l := limsup_add_le_ennreal _ _
    _ ≤ P {ω | hl ω ∈ F ∪ Kᶜ} + ENNReal.ofReal (ε / 2) := add_le_add hlem hout
    _ ≤ P (hl ⁻¹' F) + P {ω | hl ω ∉ K} + ENNReal.ofReal (ε / 2) := by
        gcongr
        exact (measure_mono fun ω hω => hω).trans (measure_union_le _ _)
    _ ≤ P (hl ⁻¹' F) + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by gcongr
    _ = P (hl ⁻¹' F) + ε := by
        rw [add_assoc, ← ENNReal.ofReal_add hε2.le hε2.le, add_halves, ENNReal.ofReal_coe_nnreal]

omit [∀ i, MeasurableSpace (Ω i)] [∀ i, IsProbabilityMeasure (μ i)] [MeasurableSpace Ω']
  [IsProbabilityMeasure P] in
/-- A drift converging uniformly on a set `K` to a function bounded on `K` is eventually bounded
on `K`. -/
theorem eventually_bddAbove_of_uniform {T : Type*} {K : Set T} {q : ι → T → ℝ} {q' : T → ℝ}
    (hq'b : BddAbove (range fun t : K => ‖q' t‖))
    (hq : ∀ᶠ i in l, ∀ t ∈ K, |q i t - q' t| ≤ 1) :
    ∀ᶠ i in l, BddAbove (range fun t : K => ‖q i t‖) := by
  obtain ⟨C, hC⟩ := hq'b
  filter_upwards [hq] with i hi
  refine ⟨C + 1, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 := hi t t.2
  have h2 := hC ⟨t, rfl⟩
  simp only [Real.norm_eq_abs] at h2 ⊢
  have := abs_sub_abs_le_abs_sub (q i t) (q' t)
  linarith

/-- **Theorem 3.2.2 for a process plus a deterministic drift**, without boundedness of the drift
for every `i`: as `CubeRoot.weakConv_argmax_add_drift`, whose hypothesis that each `qᵢ` is
bounded on compacta is dropped (it holds eventually on each compact, by uniform convergence to
the bounded `q'`; `eventually_bddAbove_of_uniform`). The proof follows that of
`CubeRoot.weakConv_argmax_add_drift` with `weakConv_argmax_of_eventually` in place of
`weakConv_argmax`. -/
theorem weakConv_argmax_add_drift_of_uniform {T : Type*} [TopologicalSpace T]
    [MeasurableSpace T] [OpensMeasurableSpace T]
    {G : ∀ i, Ω i → T → ℝ} {GK : ∀ K : Set T, ∀ i, Ω i → LInf K}
    (hGK : ∀ K : Set T, IsCompact K → ∀ i ω (t : K), GK K i ω t = G i ω t)
    {G' : Ω' → T → ℝ} {GK' : ∀ K : Set T, Ω' → LInf K}
    (hGK' : ∀ K : Set T, IsCompact K → ∀ ω (t : K), GK' K ω t = G' ω t)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P.map (GK' K)))
    {q : ι → T → ℝ} {q' : T → ℝ}
    (hq'b : ∀ K : Set T, IsCompact K → BddAbove (range fun t : K => ‖q' t‖))
    (hq : ∀ K : Set T, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ t ∈ K, |q i t - q' t| ≤ ε)
    {sn : ∀ i, Ω i → T} {sl : Ω' → T} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (fun t => G' ω t + q' t) ∧
      ∀ t, t ≠ sl ω → G' ω t + q' t < G' ω (sl ω) + q' (sl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω | sl ω ∉ K} ≤ ENNReal.ofReal ε)
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | sn i ω ∉ K}) l ≤ ENNReal.ofReal ε)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ t,
      G i ω (sn i ω) + q i (sn i ω) + ε < G i ω t + q i t}) l (𝓝 0)) :
    WeakConv μ sn l (P.map sl) := by
  have hqb : ∀ K : Set T, IsCompact K → ∀ᶠ i in l, BddAbove (range fun t : K => ‖q i t‖) :=
    fun K hK => eventually_bddAbove_of_uniform (hq'b K hK) (hq K hK 1 one_pos)
  refine weakConv_argmax_of_eventually (M := fun i ω t => G i ω t + q i t)
    (M' := fun ω t => G' ω t + q' t)
    (MK := fun K i ω => GK K i ω + CubeRoot.toLInf (fun t : K => q i t))
    (MK' := fun K ω => GK' K ω + CubeRoot.toLInf (fun t : K => q' t)) ?_ ?_ ?_ ?_ hslm hpath
    hltight hntight hnear
  · intro K hK
    filter_upwards [hqb K hK] with i hi ω t
    rw [lp.coeFn_add, Pi.add_apply, hGK K hK, CubeRoot.toLInf_apply hi]
  · intro K hK ω t
    rw [lp.coeFn_add, Pi.add_apply, hGK' K hK, CubeRoot.toLInf_apply (hq'b K hK)]
  · intro K hK
    exact (continuous_id.add continuous_const).measurable.comp_aemeasurable (hGK'm K hK)
  · intro K hK
    set c' : LInf K := CubeRoot.toLInf fun t : K => q' t
    have hc : Continuous fun x : LInf K => x + c' := continuous_id.add continuous_const
    have h1 := (hconv K hK).map hc
    rw [AEMeasurable.map_map_of_aemeasurable hc.measurable.aemeasurable (hGK'm K hK)] at h1
    have : IsProbabilityMeasure (P.map ((fun x => x + c') ∘ GK' K)) :=
      (Measure.isProbabilityMeasure_map_iff
        (hc.measurable.comp_aemeasurable (hGK'm K hK))).2 inferInstance
    refine CubeRoot.weakConv_of_eventually_dist_le h1 fun δ hδ => ?_
    filter_upwards [hq K hK δ hδ, hqb K hK] with i hi hib ω
    rw [dist_eq_norm, add_sub_add_left_eq_sub]
    exact CubeRoot.norm_toLInf_sub_le hib (hq'b K hK) hδ.le fun t => hi t t.2

end Abstract

/-! ### Localized criteria on a normed space -/

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The localized criterion `h ↦ a (f(θc + r⁻¹h) − f(θc)) 1{θc + r⁻¹h ∈ Θ}`, with criterion scale
`a` and parameter scale `r` (the library's own device; the book uses `a = r²` and `Θ` open, so
that the indicator is eventually `1` on compacta). -/
noncomputable def localCrit (Θ : Set E) (a r : ℝ) (θc : E) (f : E → ℝ) (h : E) : ℝ :=
  Θ.indicator (fun θ => a * (f θ - f θc)) (θc + r⁻¹ • h)

/-- `CubeRoot.localize` is the localized criterion with `a = r²`. -/
theorem localize_eq_localCrit (Θ : Set E) (r : ℝ) (θc : E) (f : E → ℝ) :
    CubeRoot.localize Θ r θc f = localCrit Θ (r ^ 2) r θc f := rfl

theorem localCrit_add (Θ : Set E) (a r : ℝ) (θc : E) (f g : E → ℝ) (h : E) :
    localCrit Θ a r θc (f + g) h = localCrit Θ a r θc f h + localCrit Θ a r θc g h := by
  unfold localCrit
  by_cases hm : θc + r⁻¹ • h ∈ Θ
  · simp only [indicator_of_mem hm, Pi.add_apply]
    ring
  · simp only [indicator_of_notMem hm, add_zero]

theorem localCrit_smul_sub {Θ : Set E} {a r : ℝ} (hr : r ≠ 0) {θc θ : E} (hθ : θ ∈ Θ)
    (f : E → ℝ) : localCrit Θ a r θc f (r • (θ - θc)) = a * (f θ - f θc) := by
  unfold localCrit
  rw [smul_smul, inv_mul_cancel₀ hr, one_smul, add_sub_cancel, indicator_of_mem hθ]

/-- Domination: every value of the localized criterion is `a (f(θ) − f(θc))` for some `θ ∈ Θ`
(`θ = θc` outside the localized parameter set). -/
theorem exists_localCrit_le {Θ : Set E} (a r : ℝ) {θc : E} (hθc : θc ∈ Θ) (f : E → ℝ) (h : E) :
    ∃ θ ∈ Θ, localCrit Θ a r θc f h ≤ a * (f θ - f θc) := by
  unfold localCrit
  by_cases hm : θc + r⁻¹ • h ∈ Θ
  · exact ⟨_, hm, le_of_eq (indicator_of_mem hm _)⟩
  · exact ⟨θc, hθc, by rw [indicator_of_notMem hm, sub_self, mul_zero]⟩

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- Near maximization of `Mₙ` over `Θ` up to `o_P(aₙ⁻¹)` is near maximization of the localized
criterion up to `o_P(1)`. -/
theorem tendsto_measure_exists_localCrit_lt {Θ : Set E} {θc : ι → E} (hθc : ∀ᶠ i in l, θc i ∈ Θ)
    {r a : ι → ℝ} (hr : ∀ᶠ i in l, r i ≠ 0) (ha : ∀ᶠ i in l, 0 < a i)
    {M : ∀ i, Ω i → E → ℝ} {θn : ∀ i, Ω i → E} (hθnΘ : ∀ᶠ i in l, ∀ ω, θn i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      M i ω (θn i ω) + ε / a i < M i ω θ}) l (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => μ i {ω | ∃ h,
      localCrit Θ (a i) (r i) (θc i) (M i ω) (r i • (θn i ω - θc i)) + ε <
        localCrit Θ (a i) (r i) (θc i) (M i ω) h}) l (𝓝 0) :=
  tendsto_measure_exists_lt_of_dominated (S := fun _ => Θ) (c := fun i ω => M i ω (θc i))
    (Z := fun i ω => localCrit Θ (a i) (r i) (θc i) (M i ω))
    (hn := fun i ω => r i • (θn i ω - θc i)) ha
    ((hr.and hθnΘ).mono fun _ hri ω => localCrit_smul_sub hri.1 (hri.2 ω) _)
    (hθc.mono fun i hi ω h => exists_localCrit_le (a i) (r i) hi (M i ω) h) hnear ε hε

/-- **Rescaled M-estimators converge to the argmax of the limit criterion.** For `Θ` a subset of
a normed space, centres `θₙ ∈ Θ`, scales `rₙ ≠ 0`, `aₙ > 0` and `θ̂ₙ ∈ Θ` (all eventually) with
`Mₙ(θ̂ₙ) ≥ sup_Θ Mₙ − o_P(aₙ⁻¹)`: if the localized criteria
`Zₙ(h) = aₙ(Mₙ(θₙ + h/rₙ) − Mₙ(θₙ))1{θₙ + h/rₙ ∈ Θ}` converge to `Z` in `ℓ^∞(K)` for every compact
`K`, almost all paths of `Z` are upper semicontinuous with a unique maximum at a tight `ĥ`, and
`rₙ(θ̂ₙ − θₙ)` is tight, then `rₙ(θ̂ₙ − θₙ) ⇝ ĥ` (the last step of the proof of Theorem 3.2.10,
p. 401, with general scales and centres). -/
theorem weakConv_localCrit_argmax [MeasurableSpace E] [OpensMeasurableSpace E]
    {Θ : Set E} {θc : ι → E} (hθc : ∀ᶠ i in l, θc i ∈ Θ)
    {r a : ι → ℝ} (hr : ∀ᶠ i in l, r i ≠ 0) (ha : ∀ᶠ i in l, 0 < a i)
    {M : ∀ i, Ω i → E → ℝ} {ZK : ∀ K : Set E, ∀ i, Ω i → LInf K}
    (hZK : ∀ K : Set E, IsCompact K → ∀ i ω (h : K),
      ZK K i ω h = localCrit Θ (a i) (r i) (θc i) (M i ω) h)
    {Z' : Ω' → E → ℝ} {ZK' : ∀ K : Set E, Ω' → LInf K}
    (hZK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), ZK' K ω h = Z' ω h)
    (hZK'm : ∀ K, IsCompact K → AEMeasurable (ZK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (ZK K) l (P.map (ZK' K)))
    {θn : ∀ i, Ω i → E} (hθnΘ : ∀ᶠ i in l, ∀ ω, θn i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      M i ω (θn i ω) + ε / a i < M i ω θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θn i ω - θc i) ∉ K}) l ≤ ENNReal.ofReal ε)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (Z' ω) ∧ ∀ h, h ≠ hl ω → Z' ω h < Z' ω (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv μ (fun i ω => r i • (θn i ω - θc i)) l (P.map hl) :=
  weakConv_argmax hZK hZK' hZK'm hconv hlm hpath hltight hntight
    (tendsto_measure_exists_localCrit_lt hθc hr ha hθnΘ hnear)

/-- **Theorem 3.2.10, general form** (M-estimator, asymptotic distribution; pp. 400–401): the
centred localized process
`Gₙ(h) = aₙ((Mₙ − M̄ₙ)(θₙ + h/rₙ) − (Mₙ − M̄ₙ)(θₙ))1{θₙ + h/rₙ ∈ Θ}` converges to `G` in `ℓ^∞(K)`
for every compact `K` (the book: Theorems 2.11.24/2.11.25 and the Lindeberg–Feller theorem;
derived from Theorem 2.11.24 in `weakConv_localCrit_argmax_of_changingClass` and from
Theorem 2.11.25 in `weakConv_localCrit_argmax_of_changingClassBracketing`), the
deterministic drift `aₙ(M̄ₙ(θₙ + h/rₙ) − M̄ₙ(θₙ))1{·}` converges to `q` uniformly on compacta (the
book: `½h′Vh`, from the two-term expansion; see `tendsto_localCrit_of_expansion`), almost all
paths of `G + q` are upper semicontinuous with a unique maximum at a tight `ĥ` (the book:
Proposition A.2.25), `rₙ(θ̂ₙ − θₙ)` is tight (the book: Theorem 3.2.5) and
`Mₙ(θ̂ₙ) ≥ sup_Θ Mₙ − o_P(aₙ⁻¹)`. Then `rₙ(θ̂ₙ − θₙ) ⇝ ĥ`.

Generalizations: `aₙ`, `rₙ`, `θₙ`, `M̄ₙ` arbitrary (the book: `aₙ = rₙ²` with
`rₙ²φ(1/rₙ) = √n`, `θₙ = θ₀`, `Mₙ = ℙₙ m_θ`, `M̄ₙ = P m_θ`), `G` arbitrary (the book: Gaussian),
`Θ` any subset of a normed space containing the centres eventually. No boundedness of the drift
for each `n` is assumed (it follows eventually on each compact from `hq` and `hq'b`). The proof
is `weakConv_argmax_add_drift_of_uniform` (Theorem 3.2.2 for a process plus a deterministic
drift). -/
theorem weakConv_localCrit_argmax_add_drift [MeasurableSpace E] [OpensMeasurableSpace E]
    {Θ : Set E} {θc : ι → E} (hθc : ∀ᶠ i in l, θc i ∈ Θ)
    {r a : ι → ℝ} (hr : ∀ᶠ i in l, r i ≠ 0) (ha : ∀ᶠ i in l, 0 < a i)
    {M : ∀ i, Ω i → E → ℝ} {Mbar : ι → E → ℝ}
    {GK : ∀ K : Set E, ∀ i, Ω i → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ i ω (h : K),
      GK K i ω h = localCrit Θ (a i) (r i) (θc i) (M i ω - Mbar i) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P.map (GK' K)))
    {q : E → ℝ}
    (hq'b : ∀ K : Set E, IsCompact K → BddAbove (range fun h : K => ‖q h‖))
    (hq : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ h ∈ K, |localCrit Θ (a i) (r i) (θc i) (Mbar i) h - q h| ≤ ε)
    {θn : ∀ i, Ω i → E} (hθnΘ : ∀ᶠ i in l, ∀ ω, θn i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      M i ω (θn i ω) + ε / a i < M i ω θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θn i ω - θc i) ∉ K}) l ≤ ENNReal.ofReal ε)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (fun h => G ω h + q h) ∧
      ∀ h, h ≠ hl ω → G ω h + q h < G ω (hl ω) + q (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv μ (fun i ω => r i • (θn i ω - θc i)) l (P.map hl) := by
  refine weakConv_argmax_add_drift_of_uniform
    (G := fun i ω => localCrit Θ (a i) (r i) (θc i) (M i ω - Mbar i))
    (q := fun i => localCrit Θ (a i) (r i) (θc i) (Mbar i)) (q' := q)
    hGK hGK' hGK'm hconv hq'b hq hlm hpath hltight hntight fun ε hε => ?_
  have hsum : ∀ i ω t, localCrit Θ (a i) (r i) (θc i) (M i ω - Mbar i) t +
      localCrit Θ (a i) (r i) (θc i) (Mbar i) t = localCrit Θ (a i) (r i) (θc i) (M i ω) t :=
    fun i ω t => by rw [← localCrit_add, sub_add_cancel]
  simp only [hsum]
  exact tendsto_measure_exists_localCrit_lt hθc hr ha hθnΘ hnear ε hε

/-! ### The drift from a two-term expansion -/

/-- **Uniform convergence of the drift** (p. 401, "By the two-times differentiability of the map
`θ ↦ P m_θ`, `rₙ² P(m_{θ₀+h/rₙ} − m_{θ₀}) → ½h′Vh` uniformly in `h` ranging over bounded sets"),
for a general degree: if `Θ` is a neighborhood of `θ₀`, `rₙ → ∞`, `q` is positively homogeneous
of degree `β ≥ 0` (`q(t h) = t^β q(h)` for `t > 0`) and
`M(θ₀ + k) = M(θ₀) + q(k) + o(‖k‖^β)`, then
`rₙ^β (M(θ₀ + h/rₙ) − M(θ₀))1{θ₀ + h/rₙ ∈ Θ} → q(h)` uniformly on `{‖h‖ ≤ R}`. The book's case is
`β = 2`, `q(h) = ½h′Vh` (`tendsto_localCrit_of_quadExpansion`). -/
theorem eventually_abs_localCrit_sub_le {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {r : ι → ℝ}
    (hr : Tendsto r l atTop) {M q : E → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hq : ∀ t : ℝ, 0 < t → ∀ h, q (t • h) = t ^ β * q h)
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - q k| ≤ η * ‖k‖ ^ β)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ h : E, ‖h‖ ≤ R → |localCrit Θ (r i ^ β) (r i) θ0 M h - q h| ≤ ε := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hΘ
  set R' := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hRβ : 0 ≤ R' ^ β := Real.rpow_nonneg hR'0 β
  set η := ε / (R' ^ β + 1) with hηdef
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hδexp⟩ := hexp η hη
  set ρ' := min δ ρ
  have hρ' : 0 < ρ' := lt_min hδ hρ
  filter_upwards [hr.eventually_gt_atTop (R' / ρ')] with i hri h hh
  have hRρ : R' < r i * ρ' := by rwa [div_lt_iff₀ hρ'] at hri
  have hrpos : 0 < r i := by
    by_contra hneg
    have := not_lt.1 hneg
    nlinarith
  set k := (r i)⁻¹ • h with hk
  have hhk : h = r i • k := by rw [hk, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
  have hknorm : ‖k‖ = (r i)⁻¹ * ‖h‖ := by
    rw [hk, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrpos]
  have hhR' : ‖h‖ ≤ R' := hh.trans (le_max_left _ _)
  have hkρ' : ‖k‖ < ρ' := by
    rw [hknorm, inv_mul_lt_iff₀ hrpos]
    linarith
  have hmem : θ0 + k ∈ Θ := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hkρ'.trans_le (min_le_right _ _)
  have hloc : localCrit Θ (r i ^ β) (r i) θ0 M h = r i ^ β * (M (θ0 + k) - M θ0) := by
    unfold localCrit
    rw [← hk, indicator_of_mem hmem]
  have hqk : q h = r i ^ β * q k := by rw [hhk, hq _ hrpos]
  have hrk : r i ^ β * ‖k‖ ^ β = ‖h‖ ^ β := by
    rw [← Real.mul_rpow hrpos.le (norm_nonneg _), hknorm, ← mul_assoc,
      mul_inv_cancel₀ hrpos.ne', one_mul]
  have hrβ : 0 ≤ r i ^ β := Real.rpow_nonneg hrpos.le β
  have he := hδexp k (hkρ'.trans_le (min_le_left _ _))
  have hhβ : ‖h‖ ^ β ≤ R' ^ β := Real.rpow_le_rpow (norm_nonneg _) hhR' hβ
  rw [hloc, hqk, ← mul_sub, abs_mul, abs_of_nonneg hrβ]
  calc r i ^ β * |M (θ0 + k) - M θ0 - q k| ≤ r i ^ β * (η * ‖k‖ ^ β) :=
        mul_le_mul_of_nonneg_left he hrβ
    _ = η * ‖h‖ ^ β := by rw [← hrk]; ring
    _ ≤ η * R' ^ β := mul_le_mul_of_nonneg_left hhβ hη.le
    _ ≤ ε := by
        rw [hηdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith

/-- The drift converges uniformly on compacta (`eventually_abs_localCrit_sub_le`). -/
theorem tendsto_localCrit_of_expansion {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {r : ι → ℝ}
    (hr : Tendsto r l atTop) {M q : E → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hq : ∀ t : ℝ, 0 < t → ∀ h, q (t • h) = t ^ β * q h)
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - q k| ≤ η * ‖k‖ ^ β)
    (K : Set E) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ h ∈ K, |localCrit Θ (r i ^ β) (r i) θ0 M h - q h| ≤ ε := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  filter_upwards [eventually_abs_localCrit_sub_le hΘ hr hβ hq hexp R hε] with i hi h hh
  exact hi h (hR h hh)

/-- The quadratic case `β = 2`, `q(h) = ½ V h h` of `tendsto_localCrit_of_expansion`, with the
scale `rₙ²`: the two-term expansion `M(θ₀ + k) = M(θ₀) + ½ V k k + o(‖k‖²)` (footnote ♯, p. 400)
gives `rₙ²(M(θ₀ + h/rₙ) − M(θ₀))1{·} → ½ V h h` uniformly on compacta. -/
theorem tendsto_localCrit_of_quadExpansion {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {r : ι → ℝ}
    (hr : Tendsto r l atTop) {M : E → ℝ} {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    (K : Set E) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ h ∈ K, |localCrit Θ (r i ^ 2) (r i) θ0 M h - 1 / 2 * V h h| ≤ ε := by
  have h := tendsto_localCrit_of_expansion (q := fun h => 1 / 2 * V h h) (β := 2) hΘ hr
    zero_le_two (fun t _ h => by
      simp only [map_smul, smul_apply, smul_eq_mul, Real.rpow_two]
      ring)
    (fun η hη => by
      obtain ⟨δ, hδ, hδe⟩ := hexp η hη
      exact ⟨δ, hδ, fun k hk => by rw [Real.rpow_two]; exact hδe k hk⟩) K hK ε hε
  simpa only [Real.rpow_two] using h

/-- **Theorem 3.2.10 with the drift from an expansion of degree `β`**: `θ₀` an interior point of
`Θ`, `rₙ → ∞`, `aₙ = rₙ^β`, `M(θ₀ + k) = M(θ₀) + q(k) + o(‖k‖^β)` with `q` positively homogeneous
of degree `β ≥ 0` and bounded on compacta; the centred localized process
`rₙ^β((Mₙ − M)(θ₀ + h/rₙ) − (Mₙ − M)(θ₀))1{·}` converges to `G` in `ℓ^∞(K)` for every compact `K`;
almost all paths of `G + q` are upper semicontinuous with a unique maximum at a tight `ĥ`;
`rₙ(θ̂ₙ − θ₀)` is tight and `Mₙ(θ̂ₙ) ≥ sup_Θ Mₙ − o_P(rₙ^{−β})`. Then `rₙ(θ̂ₙ − θ₀) ⇝ ĥ`. -/
theorem weakConv_argmax_of_expansion [MeasurableSpace E] [OpensMeasurableSpace E]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {r : ι → ℝ} (hr : Tendsto r l atTop)
    {Mn : ∀ i, Ω i → E → ℝ} {M q : E → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hq : ∀ t : ℝ, 0 < t → ∀ h, q (t • h) = t ^ β * q h)
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - q k| ≤ η * ‖k‖ ^ β)
    (hq'b : ∀ K : Set E, IsCompact K → BddAbove (range fun h : K => ‖q h‖))
    {GK : ∀ K : Set E, ∀ i, Ω i → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ i ω (h : K),
      GK K i ω h = localCrit Θ (r i ^ β) (r i) θ0 (Mn i ω - M) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P.map (GK' K)))
    {θn : ∀ i, Ω i → E} (hθnΘ : ∀ᶠ i in l, ∀ ω, θn i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      Mn i ω (θn i ω) + ε / r i ^ β < Mn i ω θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θn i ω - θ0) ∉ K}) l ≤ ENNReal.ofReal ε)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (fun h => G ω h + q h) ∧
      ∀ h, h ≠ hl ω → G ω h + q h < G ω (hl ω) + q (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv μ (fun i ω => r i • (θn i ω - θ0)) l (P.map hl) := by
  have hrpos : ∀ᶠ i in l, 0 < r i := hr.eventually_gt_atTop 0
  exact weakConv_localCrit_argmax_add_drift (θc := fun _ => θ0) (Mbar := fun _ => M)
    (Eventually.of_forall fun _ => mem_of_mem_nhds hΘ) (hrpos.mono fun i hi => hi.ne')
    (hrpos.mono fun i hi => Real.rpow_pos_of_pos hi β) hGK hGK' hGK'm hconv hq'b
    (tendsto_localCrit_of_expansion hΘ hr hβ hq hexp) hθnΘ hnear hntight hlm hpath hltight

/-- **Theorem 3.2.10** (p. 400) in the book's quadratic form, with the convergence of the centred
process (from Theorems 2.11.24/2.11.25; see `Statistics/ArgmaxChangingClasses.lean` for the
uniform entropy case and `Statistics/ArgmaxChangingClassesBracketing.lean` for the bracketing
case), uniqueness of the maximizer (Proposition A.2.25) and
tightness of `rₙ(θ̂ₙ − θ₀)` (Theorem 3.2.5) as inputs: if `θ₀` is an interior point of `Θ`,
`rₙ → ∞`, `M(θ₀ + k) = M(θ₀) + ½ V k k + o(‖k‖²)`, the centred process
`rₙ²((Mₙ − M)(θ₀ + h/rₙ) − (Mₙ − M)(θ₀))1{·}` converges to `G` in `ℓ^∞(K)` for every compact `K`,
almost all paths of `h ↦ G(h) + ½ V h h` are upper semicontinuous with a unique maximum at a
tight `ĥ`, `rₙ(θ̂ₙ − θ₀)` is tight and `Mₙ(θ̂ₙ) ≥ sup_Θ Mₙ − o_P(rₙ⁻²)`, then
`rₙ(θ̂ₙ − θ₀) ⇝ ĥ`. -/
theorem weakConv_argmax_of_quadExpansion [MeasurableSpace E] [OpensMeasurableSpace E]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {r : ι → ℝ} (hr : Tendsto r l atTop)
    {Mn : ∀ i, Ω i → E → ℝ} {M : E → ℝ} {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    {GK : ∀ K : Set E, ∀ i, Ω i → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ i ω (h : K),
      GK K i ω h = localCrit Θ (r i ^ 2) (r i) θ0 (Mn i ω - M) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P.map (GK' K)))
    {θn : ∀ i, Ω i → E} (hθnΘ : ∀ᶠ i in l, ∀ ω, θn i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      Mn i ω (θn i ω) + ε / r i ^ 2 < Mn i ω θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θn i ω - θ0) ∉ K}) l ≤ ENNReal.ofReal ε)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (fun h => G ω h + 1 / 2 * V h h) ∧
      ∀ h, h ≠ hl ω → G ω h + 1 / 2 * V h h < G ω (hl ω) + 1 / 2 * V (hl ω) (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv μ (fun i ω => r i • (θn i ω - θ0)) l (P.map hl) := by
  have hrpos : ∀ᶠ i in l, 0 < r i := hr.eventually_gt_atTop 0
  refine weakConv_localCrit_argmax_add_drift (θc := fun _ => θ0) (Mbar := fun _ => M)
    (q := fun h => 1 / 2 * V h h) (Eventually.of_forall fun _ => mem_of_mem_nhds hΘ)
    (hrpos.mono fun i hi => hi.ne') (hrpos.mono fun i hi => by positivity) hGK hGK' hGK'm hconv
    (fun K hK => ?_) (tendsto_localCrit_of_quadExpansion hΘ hr hexp) hθnΘ hnear hntight
    hlm hpath hltight
  refine CubeRoot.bddAbove_quad_of_isCompact (c := 1 / 2 * ‖V‖) (q := fun h => 1 / 2 * V h h) hK
    fun h => ?_
  have := CubeRoot.abs_quad_le V h
  rwa [neg_mul, abs_neg] at this

end Local

/-! ### Tightness from the rate theorem, and the cube-root case -/

section Rate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

omit [NormedSpace ℝ E] in
/-- In a proper space, `‖Xₙ‖ = O*_P(1)` gives tightness in the `limsup` form of `Argmax.lean`
(closed balls are compact). -/
theorem tight_of_boundedOuterProb_norm [ProperSpace E] {X : ∀ n, Ω n → E}
    (hX : MEstimators.BoundedOuterProb μ fun n ω => ‖X n ω‖) (ε : ℝ) (hε : 0 < ε) :
    ∃ K, IsCompact K ∧ limsup (fun n => μ n {ω | X n ω ∉ K}) atTop ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC⟩ := hX ε hε
  refine ⟨closedBall 0 |C|, isCompact_closedBall _ _, ?_⟩
  refine limsup_le_of_le (by isBoundedDefault)
    (hC.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn)
  have hω' : |C| < ‖X n ω‖ := by simpa [mem_closedBall, dist_zero_right] using hω
  show C < |‖X n ω‖|
  rw [abs_norm]
  exact (le_abs_self C).trans_lt hω'

/-- **The tightness step of Theorem 3.2.10** (p. 401, "By the discussion preceding the theorem
… the sequence `rₙ(θ̂ₙ − θ₀)` is uniformly tight"): the conclusion `rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)` of
Theorem 3.2.5 (`MEstimators.boundedOuterProb_rate_mul_dist` with `d(θ) = ‖θ − θ₀‖`) gives
tightness of `rₙ(θ̂ₙ − θ₀)` in a proper space. -/
theorem tight_smul_sub_of_boundedOuterProb [ProperSpace E] {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 ≤ r n)
    {θn : ∀ n, Ω n → E} {θ0 : E}
    (hrate : MEstimators.BoundedOuterProb μ fun n ω => r n * ‖θn n ω - θ0‖)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K, IsCompact K ∧
      limsup (fun n => μ n {ω | r n • (θn n ω - θ0) ∉ K}) atTop ≤ ENNReal.ofReal ε := by
  refine tight_of_boundedOuterProb_norm (X := fun n ω => r n • (θn n ω - θ0)) ?_ ε hε
  intro e he
  obtain ⟨C, hC⟩ := hrate e he
  refine ⟨C, (hC.and hr).mono fun n hn => ?_⟩
  have : {ω | C < |‖r n • (θn n ω - θ0)‖|} = {ω | C < |r n * ‖θn n ω - θ0‖|} := by
    ext ω
    simp only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn.2]
  rw [this]
  exact hn.1

variable [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

/-- **Theorem 3.2.10 with the rate as input** (pp. 400–401): as
`weakConv_argmax_of_quadExpansion`, in a proper space, with tightness of `rₙ(θ̂ₙ − θ₀)` replaced
by the conclusion `rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)` of Theorem 3.2.5. -/
theorem weakConv_argmax_of_rate_of_quadExpansion [ProperSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hr0 : ∀ᶠ n in atTop, 0 ≤ r n)
    {Mn : ∀ n, Ω n → E → ℝ} {M : E → ℝ} {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    {GK : ∀ K : Set E, ∀ n, Ω n → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n ω (h : K),
      GK K n ω h = localCrit Θ (r n ^ 2) (r n) θ0 (Mn n ω - M) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) atTop (P.map (GK' K)))
    {θn : ∀ n, Ω n → E} (hθnΘ : ∀ᶠ n in atTop, ∀ ω, θn n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ,
      Mn n ω (θn n ω) + ε / r n ^ 2 < Mn n ω θ}) atTop (𝓝 0))
    (hrate : MEstimators.BoundedOuterProb μ fun n ω => r n * ‖θn n ω - θ0‖)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (fun h => G ω h + 1 / 2 * V h h) ∧
      ∀ h, h ≠ hl ω → G ω h + 1 / 2 * V h h < G ω (hl ω) + 1 / 2 * V (hl ω) (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv μ (fun n ω => r n • (θn n ω - θ0)) atTop (P.map hl) :=
  weakConv_argmax_of_quadExpansion hΘ hr hexp hGK hGK' hGK'm hconv hθnΘ hnear
    (tight_smul_sub_of_boundedOuterProb hr0 hrate) hlm hpath hltight

/-- **The cube-root case** (Example 3.2.13, pp. 402–403): with `rₙ = n^{1/3}` and
criterion scale `rₙ² = n^{2/3}`, the conclusion of `weakConv_argmax_of_rate_of_quadExpansion`:
`n^{1/3}(θ̂ₙ − θ₀) ⇝ argmax_h {G(h) + ½ V h h}`. In Example 3.2.13 (`m_θ = 1_{[θ−1, θ+1]}`)
the book identifies `G` as a multiple of two-sided Brownian motion and `V` as
`p′(θ₀ + 1) − p′(θ₀ − 1)`; this identification, which needs Theorems 2.11.24/2.11.25, is not
formalized (`hconv`, `hpath`, `hltight` are inputs). Example 3.2.14 (monotone densities,
pp. 403–405) is not an instance: its centring depends on `n` and its drift `½f′(t)h² − xh` is
not a fixed quadratic form; it fits `weakConv_localCrit_argmax_add_drift` with the drift
convergence as a hypothesis. -/
theorem weakConv_cubeRoot_argmax [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0)
    {Mn : ∀ n, Ω n → E → ℝ} {M : E → ℝ} {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    {GK : ∀ K : Set E, ∀ n, Ω n → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n ω (h : K), GK K n ω h =
      localCrit Θ (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) ((n : ℝ) ^ (1 / 3 : ℝ)) θ0 (Mn n ω - M) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) atTop (P.map (GK' K)))
    {θn : ∀ n, Ω n → E} (hθnΘ : ∀ᶠ n in atTop, ∀ ω, θn n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ n {ω | ∃ θ ∈ Θ,
      Mn n ω (θn n ω) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < Mn n ω θ}) atTop (𝓝 0))
    (hrate : MEstimators.BoundedOuterProb μ fun n ω => (n : ℝ) ^ (1 / 3 : ℝ) * ‖θn n ω - θ0‖)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (fun h => G ω h + 1 / 2 * V h h) ∧
      ∀ h, h ≠ hl ω → G ω h + 1 / 2 * V h h < G ω (hl ω) + 1 / 2 * V (hl ω) (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv μ (fun n ω => (n : ℝ) ^ (1 / 3 : ℝ) • (θn n ω - θ0)) atTop (P.map hl) :=
  weakConv_argmax_of_rate_of_quadExpansion hΘ
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _) hexp hGK hGK' hGK'm
    hconv hθnΘ hnear hrate hlm hpath hltight

end Rate

end ArgmaxLimits

end EmpiricalProcess
