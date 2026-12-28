/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianArgmax
import EmpiricalProcess.Probability.GaussianLimits
import EmpiricalProcess.Statistics.ArgmaxLimits
import EmpiricalProcess.Statistics.ArgmaxChangingClasses

/-!
# Argmax limits with a Gaussian limit process

van der Vaart and Wellner (2023), Theorem 3.2.10 (pp. 400–401) and Example 3.2.13
(pp. 402–403), with the uniqueness of the maximizer of the limit derived from
Proposition A.2.25 (p. 616) as in the book's proof of Theorem 3.2.10 (p. 401, "By
Proposition A.2.25, almost all sample paths of this process attain their supremum at a unique
point"). The theorems of `Statistics/ArgmaxLimits.lean` and
`Statistics/ArgmaxChangingClasses.lean` take this uniqueness as the hypothesis `hpath`; here
`hpath` is derived by `GaussianArgmax.ae_upperSemicontinuous_and_lt_of_isMax`
(`Probability/GaussianArgmax.lean`).

## Main declarations

* `weakConv_localCrit_argmax_add_drift_of_gaussian`: the general-drift form of Theorem 3.2.10
  (`ArgmaxLimits.weakConv_localCrit_argmax_add_drift`).
* `weakConv_argmax_of_quadExpansion_of_gaussian`: Theorem 3.2.10 in the book's quadratic form
  (`ArgmaxLimits.weakConv_argmax_of_quadExpansion`).
* `weakConv_cubeRoot_argmax_of_gaussian`: the cube-root case, Example 3.2.13
  (`ArgmaxLimits.weakConv_cubeRoot_argmax`).
* `weakConv_localCrit_argmax_of_changingClass_of_gaussian`: Theorem 3.2.10 through
  Theorem 2.11.24 (`weakConv_localCrit_argmax_of_changingClass`).
* `weakConv_localCrit_argmax_add_drift_of_gaussian'`,
  `weakConv_argmax_of_quadExpansion_of_gaussian'`, `weakConv_cubeRoot_argmax_of_gaussian'`,
  `weakConv_localCrit_argmax_of_changingClass_of_gaussian'`: the four theorems above without the
  covariance hypothesis `hGcov`, derived from almost sure continuity of the paths.

## Hypotheses replacing `hpath` (the library's own conventions)

* `G` is a Gaussian process (Mathlib's `IsGaussianProcess`, not necessarily centered) with almost
  surely continuous paths (of `G + q` in the general-drift form).
* `h ↦ cov(G(h), G(g))` is continuous for every `g` (unprimed theorems only). This follows from
  almost sure path continuity, which is formalized as
  `GaussianLimits.continuous_covariance_of_ae_continuous_add` (`Probability/GaussianLimits.lean`)
  and used by the primed theorems, which drop the hypothesis. In Theorem 3.2.10 it also follows
  from the book's `L²`-continuity condition (the second display of (3.2.11), p. 400); that
  route is not formalized.
* `var(G(g) − G(h)) ≠ 0` for `g ≠ h`. For the book's zero-mean `G` this is its condition
  "`G(g) = G(h)` almost surely only if `h = g`" (p. 401); for non-centered `G` it is stronger.
* `hl` is almost surely a point of maximum of the limit path, measurable and tight. These
  inputs are not needed in `Statistics/ArgmaxMaximizer.lean`, which constructs `hl` from the
  tightness of the estimators and the almost sure uniqueness (for instance
  `ArgmaxMaximizer.exists_weakConv_argmax_of_quadExpansion_of_gaussian`). In the book,
  Theorem 3.2.2 assumes them; the proof of Theorem 3.2.10 asserts attainment, p. 401.
* The parameter space `E` is second countable; this is automatic for finite-dimensional `E`
  (the book's Euclidean parameter), and for proper `E` (the rate and cube-root forms).
-/

namespace EmpiricalProcess

namespace ArgmaxGaussian

open MeasureTheory ProbabilityTheory Filter Topology Set ArgmaxLimits

section Local

variable {ι : Type*} {Ωn : ι → Type*} [∀ i, MeasurableSpace (Ωn i)]
  {μ : ∀ i, Measure (Ωn i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 3.2.10, general form, Gaussian limit** (pp. 400–401):
`ArgmaxLimits.weakConv_localCrit_argmax_add_drift` with `hpath` derived from
Proposition A.2.25 (p. 616) for the Gaussian process `G` plus the drift `q`: almost sure
continuity of `G + q`, continuous covariance, `var(G(g) − G(h)) ≠ 0` for `g ≠ h`, and `hl`
almost surely a point of maximum of `G + q`. -/
theorem weakConv_localCrit_argmax_add_drift_of_gaussian [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E]
    {Θ : Set E} {θc : ι → E} (hθc : ∀ᶠ i in l, θc i ∈ Θ)
    {r a : ι → ℝ} (hr : ∀ᶠ i in l, r i ≠ 0) (ha : ∀ᶠ i in l, 0 < a i)
    {M : ∀ i, Ωn i → E → ℝ} {Mbar : ι → E → ℝ}
    {GK : ∀ K : Set E, ∀ i, Ωn i → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ i ω (h : K),
      GK K i ω h = localCrit Θ (a i) (r i) (θc i) (M i ω - Mbar i) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P')
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P'.map (GK' K)))
    {q : E → ℝ}
    (hq'b : ∀ K : Set E, IsCompact K → BddAbove (range fun h : K => ‖q h‖))
    (hq : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ h ∈ K, |localCrit Θ (a i) (r i) (θc i) (Mbar i) h - q h| ≤ ε)
    {θn : ∀ i, Ωn i → E} (hθnΘ : ∀ᶠ i in l, ∀ ω, θn i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      M i ω (θn i ω) + ε / a i < M i ω θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θn i ω - θc i) ∉ K}) l ≤ ENNReal.ofReal ε)
    (hG : IsGaussianProcess (fun h ω => G ω h) P')
    (hcont : ∀ᵐ ω ∂P', Continuous fun h => G ω h + q h)
    (hGcov : ∀ g, Continuous fun h => cov[fun ω => G ω h, fun ω => G ω g; P'])
    (hGvar : ∀ g h, g ≠ h → Var[fun ω => G ω g - G ω h; P'] ≠ 0)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hmax : ∀ᵐ ω ∂P', ∀ h, G ω h + q h ≤ G ω (hl ω) + q (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv μ (fun i ω => r i • (θn i ω - θc i)) l (P'.map hl) :=
  weakConv_localCrit_argmax_add_drift hθc hr ha hGK hGK' hGK'm hconv hq'b hq hθnΘ hnear hntight
    hlm (GaussianArgmax.ae_upperSemicontinuous_and_lt_of_isMax hG q hcont hGcov hGvar hmax)
    hltight

/-- Continuity of `h ↦ ½ V h h` for a continuous bilinear form `V`. -/
theorem continuous_half_quad (V : E →L[ℝ] E →L[ℝ] ℝ) : Continuous fun h : E => 1 / 2 * V h h :=
  continuous_const.mul (V.continuous₂.comp (continuous_id.prodMk continuous_id))

/-- **Theorem 3.2.10** (pp. 400–401) in the book's quadratic form
(`ArgmaxLimits.weakConv_argmax_of_quadExpansion`) with the uniqueness of the maximizer derived
from Proposition A.2.25 as in the book's proof (p. 401): the limit `G` is a Gaussian process
with almost surely continuous paths, continuous covariance and `var(G(g) − G(h)) ≠ 0` for
`g ≠ h`, and `hl` is almost surely a point of maximum of `h ↦ G(h) + ½ V h h`. -/
theorem weakConv_argmax_of_quadExpansion_of_gaussian [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {r : ι → ℝ} (hr : Tendsto r l atTop)
    {Mn : ∀ i, Ωn i → E → ℝ} {M : E → ℝ} {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    {GK : ∀ K : Set E, ∀ i, Ωn i → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ i ω (h : K),
      GK K i ω h = localCrit Θ (r i ^ 2) (r i) θ0 (Mn i ω - M) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P')
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P'.map (GK' K)))
    {θn : ∀ i, Ωn i → E} (hθnΘ : ∀ᶠ i in l, ∀ ω, θn i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      Mn i ω (θn i ω) + ε / r i ^ 2 < Mn i ω θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θn i ω - θ0) ∉ K}) l ≤ ENNReal.ofReal ε)
    (hG : IsGaussianProcess (fun h ω => G ω h) P')
    (hGcont : ∀ᵐ ω ∂P', Continuous (G ω))
    (hGcov : ∀ g, Continuous fun h => cov[fun ω => G ω h, fun ω => G ω g; P'])
    (hGvar : ∀ g h, g ≠ h → Var[fun ω => G ω g - G ω h; P'] ≠ 0)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hmax : ∀ᵐ ω ∂P', ∀ h, G ω h + 1 / 2 * V h h ≤ G ω (hl ω) + 1 / 2 * V (hl ω) (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv μ (fun i ω => r i • (θn i ω - θ0)) l (P'.map hl) :=
  weakConv_argmax_of_quadExpansion hΘ hr hexp hGK hGK' hGK'm hconv hθnΘ hnear hntight hlm
    (GaussianArgmax.ae_upperSemicontinuous_and_lt_of_isMax hG (fun h => 1 / 2 * V h h)
      (hGcont.mono fun _ hω => hω.add (continuous_half_quad V)) hGcov hGvar hmax)
    hltight

end Local

section Rate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {μ : ∀ n, Measure (Ωn n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **The cube-root case with a Gaussian limit** (Example 3.2.13, pp. 402–403):
`ArgmaxLimits.weakConv_cubeRoot_argmax` with the uniqueness of the maximizer of
`h ↦ G(h) + ½ V h h` derived from Proposition A.2.25 (p. 616). The book's limit in
Example 3.2.13 is a multiple of two-sided Brownian motion, a centered Gaussian process with
continuous paths, continuous covariance and nondegenerate increments; that identification is
not formalized. A proper space is second countable, so no extra assumption on `E` is needed. -/
theorem weakConv_cubeRoot_argmax_of_gaussian [ProperSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0)
    {Mn : ∀ n, Ωn n → E → ℝ} {M : E → ℝ} {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    {GK : ∀ K : Set E, ∀ n, Ωn n → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n ω (h : K), GK K n ω h =
      localCrit Θ (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) ((n : ℝ) ^ (1 / 3 : ℝ)) θ0 (Mn n ω - M) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P')
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) atTop (P'.map (GK' K)))
    {θn : ∀ n, Ωn n → E} (hθnΘ : ∀ᶠ n in atTop, ∀ ω, θn n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ n {ω | ∃ θ ∈ Θ,
      Mn n ω (θn n ω) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < Mn n ω θ}) atTop (𝓝 0))
    (hrate : MEstimators.BoundedOuterProb μ fun n ω => (n : ℝ) ^ (1 / 3 : ℝ) * ‖θn n ω - θ0‖)
    (hG : IsGaussianProcess (fun h ω => G ω h) P')
    (hGcont : ∀ᵐ ω ∂P', Continuous (G ω))
    (hGcov : ∀ g, Continuous fun h => cov[fun ω => G ω h, fun ω => G ω g; P'])
    (hGvar : ∀ g h, g ≠ h → Var[fun ω => G ω g - G ω h; P'] ≠ 0)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hmax : ∀ᵐ ω ∂P', ∀ h, G ω h + 1 / 2 * V h h ≤ G ω (hl ω) + 1 / 2 * V (hl ω) (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv μ (fun n ω => (n : ℝ) ^ (1 / 3 : ℝ) • (θn n ω - θ0)) atTop (P'.map hl) :=
  weakConv_cubeRoot_argmax hΘ hexp hGK hGK' hGK'm hconv hθnΘ hnear hrate hlm
    (GaussianArgmax.ae_upperSemicontinuous_and_lt_of_isMax hG (fun h => 1 / 2 * V h h)
      (hGcont.mono fun _ hω => hω.add (continuous_half_quad V)) hGcov hGvar hmax)
    hltight

end Rate

section Localized

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 3.2.10 (i.i.d., uniform entropy) with a Gaussian limit** (pp. 400–401):
`weakConv_localCrit_argmax_of_changingClass` with the uniqueness of the maximizer of `G + q`
derived from Proposition A.2.25 (p. 616). The Gaussianity of `G` as a process
(`IsGaussianProcess`) is an input alongside its finite-dimensional marginals on compacta
(`hGK'marg`); it is not derived from them here. -/
theorem weakConv_localCrit_argmax_of_changingClass_of_gaussian [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {a r : ℕ → ℝ} {θc : ℕ → E} {m : E → 𝒳 → ℝ}
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    (hθc : ∀ᶠ n in atTop, θc n ∈ Θ) (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hcond : ∀ K : Set E, IsCompact K →
      ChangingClassUniformEntropy P (localCritClass Θ a r θc m K)) {Kc : E → E → ℝ}
    (hcov : ∀ K : Set E, IsCompact K → ∀ s t : K, Tendsto (fun n =>
      ∫ z, (localCritClass Θ a r θc m K n s z - ∫ z', localCritClass Θ a r θc m K n s z' ∂P) *
        (localCritClass Θ a r θc m K n t z - ∫ z', localCritClass Θ a r θc m K n t z' ∂P) ∂P)
      atTop (𝓝 (Kc s t)))
    {GK : ∀ K : Set E, ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n x (h : K), GK K n x h =
      ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) h)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P')
    (hGK'tight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K),
      IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ P'.map (GK' K) C)
    (hGK'marg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (GK' K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => Kc (c j) (c l)))
    {q : E → ℝ}
    (hq'b : ∀ K : Set E, IsCompact K → BddAbove (range fun h : K => ‖q h‖))
    (hq : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ h ∈ K, |ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
        (fun θ => ∫ z, m θ z ∂P) h - q h| ≤ ε)
    {θn : ∀ n, (Fin n → 𝒳) → E} (hθnΘ : ∀ᶠ n in atTop, ∀ x, θn n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, m (θn n x) (x i) + ε / a n <
        (n : ℝ)⁻¹ * ∑ i, m θ (x i)}) atTop (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun n => Measure.pi (fun _ : Fin n => P)
        {x | r n • (θn n x - θc n) ∉ K}) atTop ≤ ENNReal.ofReal ε)
    (hG : IsGaussianProcess (fun h ω => G ω h) P')
    (hcont : ∀ᵐ ω ∂P', Continuous fun h => G ω h + q h)
    (hGcov : ∀ g, Continuous fun h => cov[fun ω => G ω h, fun ω => G ω g; P'])
    (hGvar : ∀ g h, g ≠ h → Var[fun ω => G ω g - G ω h; P'] ≠ 0)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hmax : ∀ᵐ ω ∂P', ∀ h, G ω h + q h ≤ G ω (hl ω) + q (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n x => r n • (θn n x - θc n)) atTop
      (P'.map hl) :=
  weakConv_localCrit_argmax_of_changingClass P hmint hθc hr ha hcond hcov hGK hGK' hGK'm
    hGK'tight hGK'marg hq'b hq hθnΘ hnear hntight hlm
    (GaussianArgmax.ae_upperSemicontinuous_and_lt_of_isMax hG q hcont hGcov hGvar hmax)
    hltight

end Localized

/-! ### Versions without the covariance hypothesis

Continuity of `h ↦ cov(G(h), G(g))` follows from almost sure continuity of the paths
(`GaussianLimits.continuous_covariance_of_ae_continuous_add`, `Probability/GaussianLimits.lean`),
so the hypothesis `hGcov` of the four theorems above is dropped. -/

section NoCov

variable {ι : Type*} {Ωn : ι → Type*} [∀ i, MeasurableSpace (Ωn i)]
  {μ : ∀ i, Measure (Ωn i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 3.2.10, general form, Gaussian limit** (pp. 400–401), without the covariance
hypothesis: `weakConv_localCrit_argmax_add_drift_of_gaussian` with `hGcov` derived from almost
sure continuity of `G + q`. -/
theorem weakConv_localCrit_argmax_add_drift_of_gaussian' [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E]
    {Θ : Set E} {θc : ι → E} (hθc : ∀ᶠ i in l, θc i ∈ Θ)
    {r a : ι → ℝ} (hr : ∀ᶠ i in l, r i ≠ 0) (ha : ∀ᶠ i in l, 0 < a i)
    {M : ∀ i, Ωn i → E → ℝ} {Mbar : ι → E → ℝ}
    {GK : ∀ K : Set E, ∀ i, Ωn i → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ i ω (h : K),
      GK K i ω h = localCrit Θ (a i) (r i) (θc i) (M i ω - Mbar i) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P')
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P'.map (GK' K)))
    {q : E → ℝ}
    (hq'b : ∀ K : Set E, IsCompact K → BddAbove (range fun h : K => ‖q h‖))
    (hq : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ h ∈ K, |localCrit Θ (a i) (r i) (θc i) (Mbar i) h - q h| ≤ ε)
    {θn : ∀ i, Ωn i → E} (hθnΘ : ∀ᶠ i in l, ∀ ω, θn i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      M i ω (θn i ω) + ε / a i < M i ω θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θn i ω - θc i) ∉ K}) l ≤ ENNReal.ofReal ε)
    (hG : IsGaussianProcess (fun h ω => G ω h) P')
    (hcont : ∀ᵐ ω ∂P', Continuous fun h => G ω h + q h)
    (hGvar : ∀ g h, g ≠ h → Var[fun ω => G ω g - G ω h; P'] ≠ 0)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hmax : ∀ᵐ ω ∂P', ∀ h, G ω h + q h ≤ G ω (hl ω) + q (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv μ (fun i ω => r i • (θn i ω - θc i)) l (P'.map hl) :=
  weakConv_localCrit_argmax_add_drift_of_gaussian hθc hr ha hGK hGK' hGK'm hconv hq'b hq hθnΘ
    hnear hntight hG hcont
    (GaussianLimits.continuous_covariance_of_ae_continuous_add hG q hcont) hGvar hlm hmax
    hltight

/-- **Theorem 3.2.10** (pp. 400–401) in the book's quadratic form with a Gaussian limit, without
the covariance hypothesis: `weakConv_argmax_of_quadExpansion_of_gaussian` with `hGcov` derived
from almost sure continuity of the paths of `G`. -/
theorem weakConv_argmax_of_quadExpansion_of_gaussian' [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {r : ι → ℝ} (hr : Tendsto r l atTop)
    {Mn : ∀ i, Ωn i → E → ℝ} {M : E → ℝ} {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    {GK : ∀ K : Set E, ∀ i, Ωn i → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ i ω (h : K),
      GK K i ω h = localCrit Θ (r i ^ 2) (r i) θ0 (Mn i ω - M) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P')
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P'.map (GK' K)))
    {θn : ∀ i, Ωn i → E} (hθnΘ : ∀ᶠ i in l, ∀ ω, θn i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      Mn i ω (θn i ω) + ε / r i ^ 2 < Mn i ω θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θn i ω - θ0) ∉ K}) l ≤ ENNReal.ofReal ε)
    (hG : IsGaussianProcess (fun h ω => G ω h) P')
    (hGcont : ∀ᵐ ω ∂P', Continuous (G ω))
    (hGvar : ∀ g h, g ≠ h → Var[fun ω => G ω g - G ω h; P'] ≠ 0)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hmax : ∀ᵐ ω ∂P', ∀ h, G ω h + 1 / 2 * V h h ≤ G ω (hl ω) + 1 / 2 * V (hl ω) (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv μ (fun i ω => r i • (θn i ω - θ0)) l (P'.map hl) :=
  weakConv_argmax_of_quadExpansion_of_gaussian hΘ hr hexp hGK hGK' hGK'm hconv hθnΘ hnear
    hntight hG hGcont
    (GaussianLimits.continuous_covariance_of_ae_continuous hG hGcont) hGvar hlm hmax hltight

end NoCov

section NoCovRate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {μ : ∀ n, Measure (Ωn n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **The cube-root case with a Gaussian limit** (Example 3.2.13, pp. 402–403), without the
covariance hypothesis: `weakConv_cubeRoot_argmax_of_gaussian` with `hGcov` derived from almost
sure continuity of the paths of `G`. -/
theorem weakConv_cubeRoot_argmax_of_gaussian' [ProperSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0)
    {Mn : ∀ n, Ωn n → E → ℝ} {M : E → ℝ} {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    {GK : ∀ K : Set E, ∀ n, Ωn n → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n ω (h : K), GK K n ω h =
      localCrit Θ (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) ((n : ℝ) ^ (1 / 3 : ℝ)) θ0 (Mn n ω - M) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P')
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) atTop (P'.map (GK' K)))
    {θn : ∀ n, Ωn n → E} (hθnΘ : ∀ᶠ n in atTop, ∀ ω, θn n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ n {ω | ∃ θ ∈ Θ,
      Mn n ω (θn n ω) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < Mn n ω θ}) atTop (𝓝 0))
    (hrate : MEstimators.BoundedOuterProb μ fun n ω => (n : ℝ) ^ (1 / 3 : ℝ) * ‖θn n ω - θ0‖)
    (hG : IsGaussianProcess (fun h ω => G ω h) P')
    (hGcont : ∀ᵐ ω ∂P', Continuous (G ω))
    (hGvar : ∀ g h, g ≠ h → Var[fun ω => G ω g - G ω h; P'] ≠ 0)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hmax : ∀ᵐ ω ∂P', ∀ h, G ω h + 1 / 2 * V h h ≤ G ω (hl ω) + 1 / 2 * V (hl ω) (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv μ (fun n ω => (n : ℝ) ^ (1 / 3 : ℝ) • (θn n ω - θ0)) atTop (P'.map hl) :=
  weakConv_cubeRoot_argmax_of_gaussian hΘ hexp hGK hGK' hGK'm hconv hθnΘ hnear hrate hG hGcont
    (GaussianLimits.continuous_covariance_of_ae_continuous hG hGcont) hGvar hlm hmax hltight

end NoCovRate

section NoCovLocalized

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 3.2.10 (i.i.d., uniform entropy) with a Gaussian limit** (pp. 400–401), without
the covariance hypothesis on `G`: `weakConv_localCrit_argmax_of_changingClass_of_gaussian` with
`hGcov` derived from almost sure continuity of `G + q`. (The hypothesis `hcov` here is the
convergence of the covariance functions of the criterion, not the continuity of the covariance
of `G`.) -/
theorem weakConv_localCrit_argmax_of_changingClass_of_gaussian' [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {a r : ℕ → ℝ} {θc : ℕ → E} {m : E → 𝒳 → ℝ}
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    (hθc : ∀ᶠ n in atTop, θc n ∈ Θ) (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hcond : ∀ K : Set E, IsCompact K →
      ChangingClassUniformEntropy P (localCritClass Θ a r θc m K)) {Kc : E → E → ℝ}
    (hcov : ∀ K : Set E, IsCompact K → ∀ s t : K, Tendsto (fun n =>
      ∫ z, (localCritClass Θ a r θc m K n s z - ∫ z', localCritClass Θ a r θc m K n s z' ∂P) *
        (localCritClass Θ a r θc m K n t z - ∫ z', localCritClass Θ a r θc m K n t z' ∂P) ∂P)
      atTop (𝓝 (Kc s t)))
    {GK : ∀ K : Set E, ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n x (h : K), GK K n x h =
      ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) h)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P')
    (hGK'tight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K),
      IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ P'.map (GK' K) C)
    (hGK'marg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (GK' K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => Kc (c j) (c l)))
    {q : E → ℝ}
    (hq'b : ∀ K : Set E, IsCompact K → BddAbove (range fun h : K => ‖q h‖))
    (hq : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ h ∈ K, |ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
        (fun θ => ∫ z, m θ z ∂P) h - q h| ≤ ε)
    {θn : ∀ n, (Fin n → 𝒳) → E} (hθnΘ : ∀ᶠ n in atTop, ∀ x, θn n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, m (θn n x) (x i) + ε / a n <
        (n : ℝ)⁻¹ * ∑ i, m θ (x i)}) atTop (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun n => Measure.pi (fun _ : Fin n => P)
        {x | r n • (θn n x - θc n) ∉ K}) atTop ≤ ENNReal.ofReal ε)
    (hG : IsGaussianProcess (fun h ω => G ω h) P')
    (hcont : ∀ᵐ ω ∂P', Continuous fun h => G ω h + q h)
    (hGvar : ∀ g h, g ≠ h → Var[fun ω => G ω g - G ω h; P'] ≠ 0)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hmax : ∀ᵐ ω ∂P', ∀ h, G ω h + q h ≤ G ω (hl ω) + q (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n x => r n • (θn n x - θc n)) atTop
      (P'.map hl) :=
  weakConv_localCrit_argmax_of_changingClass_of_gaussian P hmint hθc hr ha hcond hcov hGK hGK'
    hGK'm hGK'tight hGK'marg hq'b hq hθnΘ hnear hntight hG hcont
    (GaussianLimits.continuous_covariance_of_ae_continuous_add hG q hcont) hGvar hlm hmax
    hltight

end NoCovLocalized

end ArgmaxGaussian

end EmpiricalProcess
