/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DistortionBootstrap

/-!
# Distortion risk measures under dependent data

E. Beutner and H. Zähle, *Functional delta-method for the bootstrap of quasi-Hadamard
differentiable functionals*, Electron. J. Stat. 10 (2016), 1181–1222 (BZ16), Example 4.4
(p. 1192), Section 5.2 (pp. 1197–1200, Theorem 5.4, p. 1198) and Section 5.3 item 1)
(pp. 1200–1201); E. Beutner and H. Zähle, *Bootstrapping Average Value at Risk of single and
collective risks*, Risks 6 (2018), 96 (BZ18), Section 2.2 (Theorem 3, p. 5) and Example A2
(pp. 25–26). Definitions and encodings as in
`EmpiricalProcess.Literature.WeightedEmpiricalDF` (`empiricalCDF`, `weightedIndicator`,
`weightedIndicatorClass`, `weightedEmpProc`, `BoundedMeasurable`, `boundedMeasurableEval`,
`weightedEmbedOf`) and `EmpiricalProcess.Literature.DistortionBootstrap` (`bootEmpiricalCDF`,
`weightedBootProc`, `unifLaw`, `dBL`).

## Setting

The data are the coordinates of `ℝ^ℕ` under an arbitrary probability measure `μ` (the law of a
possibly dependent sequence `X₁, X₂, …`), `F` is the distribution function of a probability `P`
on `ℝ` (in the applications the common marginal of the `Xᵢ`) and `𝔽ₙ` the empirical distribution
function of the first `n` coordinates. Nothing below uses independence: the quasi-Hadamard delta
method only needs the weighted functional central limit theorem
`Zₙ = φ √n (𝔽ₙ − F) ⇝ L` in `B_m(ℝ)` (`weightedEmpProc`), for a tight Borel law `L`, which for
dependent data is the content of BZ16, Example 4.4 (β-mixing data, derived there from Arcones and
Yu (1994), Theorem 2.1), and BZ18, Example A2.

## Main declarations

**1. Delta method under dependence.** `QuasiHadamardDirDiff.empiricalCDF_deltaMethod_of_weakConv`
(any functional with a continuous quasi-Hadamard directional derivative along `h ↦ h/φ`),
`distortionOfCDF_empiricalCDF_deltaMethod_of_weakConv` (Lipschitz `g`, directional derivative),
`avar_empiricalCDF_deltaMethod_of_weakConv`,
`distortionOfCDF_empiricalCDF_concave_deltaMethod_of_weakConv` (concave `g`, derivative possibly
unbounded at `0`): given `Zₙ ⇝ L` under `μ`, the
remainder `√n (ρ(𝔽ₙ) − ρ(F)) − ρ̇(Zₙ)` tends to `0` in outer probability and
`√n (ρ(𝔽ₙ) − ρ(F)) ⇝ L ∘ ρ̇⁻¹`. This is the limit part of BZ16, Corollary 4.2 (i), with
Example 4.4 and Examples 4.5–4.6, and of BZ18, Theorem 3, (10), for data of any dependence
structure. `isPointwiseCentredBounded_weightedIndicatorClass`: an integrable envelope makes
`Zₙ` the genuine weighted empirical process.

**2. Block bootstrap.** `circBlockSample n ℓ k ω I` lists the `k` circular blocks
`ω_{Iⱼ}, …, ω_{Iⱼ+ℓ−1}` (indices mod `n`) of length `ℓ`; `circBlockEmpiricalCDF` is BZ16's
`𝔽*ₙ`, (26)–(27), p. 1197, `n⁻¹ Σᵢ Wₙᵢ 1_{[Xᵢ, ∞)}` with `Wₙᵢ` the number of blocks containing
`i` (written as a sum over the `kℓ` resampled values); `blockBootEmpiricalCDF` is its normalized
form, the empirical distribution function of the `kℓ` resampled values (a probability
distribution function); `weightedBlockBootProc φ n ℓ k ω I = φ √n (𝔽̃*ₙ − 𝔽ₙ) ∈ B_m(ℝ)`.
* `QuasiHadamardDiff.empiricalCDF_blockBootstrap`: any functional `ρ` quasi-Hadamard differentiable
  at `F` (two-sided, linear derivative) along `h ↦ h/φ`, tangentially to `B_m(ℝ)`: if
  `Zₙ ⇝ L` under `μ` and the block bootstrap of the weighted empirical process is consistent in
  outer probability (the analogue of BZ16, Theorem 5.4, condition (f′), (22), p. 1191), then
  `√n (ρ(𝔽ₙ) − ρ(F)) ⇝ L ∘ ρ̇⁻¹` and the block bootstrap of `ρ(𝔽ₙ)` is consistent in outer
  probability for the same limit (BZ16, Corollary 4.2 (iii)).
* `distortionOfCDF_empiricalCDF_blockBootstrap` (Lipschitz `g`, derivative `g′(F(x))` for a.e.
  `x`) and `distortionOfCDF_empiricalCDF_concave_blockBootstrap` (concave `g`): BZ16, Section 5.3
  item 1), second half (dependent data), p. 1201.

**3. Source error.** `circBlockEmpiricalCDF_of_forall_le`,
`circBlockEmpiricalCDF_sub_empiricalCDF_ne_zero` (and `..._ne_zero_of_prime`): BZ16 take
`kₙ = ⌊n/ℓₙ⌋` blocks (p. 1197), so `𝔽*ₙ` has total mass `kₙℓₙ/n`, and to the right of all data
`√n (𝔽*ₙ − 𝔽ₙ) = √n (kₙℓₙ/n − 1)`. Whenever `ℓₙ ∤ n` (e.g. every prime `n` with `2 ≤ ℓₙ < n`)
this is a nonzero constant, so `√n (𝔽*ₙ − 𝔽ₙ)` does not tend to `0` at `+∞` and is not in
BZ16's `D_φ` (p. 1189 requires `lim_{|t|→∞} v(t) = 0`). Hence BZ16, Lemma 5.3 (p. 1197;
"`a_n(𝔽*ₙ − 𝔽ₙ)` takes values only in `D_φ`") fails at every `n` with `ℓₙ ∤ n`, in particular
for infinitely many `n` under the conditions `ℓₙ ↗ ∞`, `ℓₙ < n` of Section 5.2. In the proof of
Theorem 5.4 (p. 1198), `x ↦ φ(x) √n (𝔽*ₙ(x) − 𝔽ₙ(x))` is identified with the empirical process
indexed by `f_x`; for `x > 0`, `f_x = −φ(x) 1_{(x, ∞)}`, the former equals the latter plus
`φ(x) √n (kₙℓₙ/n − 1)`, a nonpositive offset. Severity: since `n − kₙℓₙ < ℓₙ`, the constant
`√n (1 − kₙℓₙ/n)` is less than `ℓₙ/√n → 0` under the block-length condition (c). For bounded
`φ` only the `D_φ` membership fails, and the offset vanishes asymptotically; for unbounded `φ`,
`‖√n (𝔽*ₙ − 𝔽ₙ)‖_φ = ∞` whenever `ℓₙ ∤ n`, so the convergence (22) is not well posed. The repair
is easy: normalize by `kₙℓₙ` (as here) or take `ℓₙ ∣ n`. For a strictly increasing
concave `g` (e.g. `g(u) = √u`) also `f_g(𝔽*ₙ) = −∞` in (1), p. 1182, so `𝔽*ₙ ∉ D(f_g)`,
against the standing assumption of Section 4 (p. 1190) used in Section 5.3 item 1). Here the
normalized resample distribution function `blockBootEmpiricalCDF` is used instead (for AVaR at
a fixed level, `g(1) = g(kₙℓₙ/n)` eventually, so the second issue does not arise there). BZ18,
Section 2.2 (p. 4), avoid the issue differently: `kₙ − 1` blocks of length `ℓₙ` and one of length
`n − (kₙ − 1) ℓₙ` (total mass one), centred at `Cₙ = E′[𝔽*ₙ]`.

**4. Dependence notions and the `m`-dependent FCLT.** `IsStationarySeq μ` (strict
stationarity of the coordinate process: `μ` is shift invariant), `IsMDependentSeq μ m`
(`σ(Xᵢ : i ≤ n)` and `σ(Xᵢ : i ≥ n + m + 1)` are independent for every `n`), and
`MDependentWeightedFCLT`, the weighted functional central limit theorem for stationary
`m`-dependent sequences, stated here as a `Prop` (the case `βᵢ = 0` for `i > m` of BZ16,
Example 4.4) and proved in `EmpiricalProcess.Literature.DistortionDependentFCLT`
(`mDependentWeightedFCLT`).

**5. Non-vacuity.**
* `isStationarySeq_maxPairLaw`, `isMDependentSeq_maxPairLaw`: `Xᵢ = max(ξᵢ, ξᵢ₊₁)` with `ξ`
  i.i.d. is stationary and `1`-dependent (proved).
* `avar_empiricalCDF_deltaMethod_maxPair`: under `MDependentWeightedFCLT`, the delta method for
  the empirical `AVaR_{1/2}` of the `1`-dependent sequence `max(ξᵢ, ξᵢ₊₁)`, `ξᵢ` uniform on
  `[0, 1]`, weight `φ(t) = (1 + |t|)²`: every other hypothesis is verified.
* `blockBootEmpiricalCDF_one`, `weightedBlockBootProc_one`: block length `1` with `n` blocks is
  Efron's bootstrap; `avar_empiricalCDF_blockBootstrap_unitUniform`: the block-bootstrap theorem
  with every hypothesis verified, for i.i.d. uniform data and block length `1` (a degenerate
  case: no dependent instance of the block-bootstrap hypothesis is proved here; for stationary
  `m`-dependent data it is proved in `EmpiricalProcess.Literature.DistortionDependentBlockOsc`,
  `mDependentCircBlockBootstrap`, a class-indexed form of BZ16, Theorem 5.4).

## Conventions and deviations

* The weighted functional central limit theorem and the consistency of the block bootstrap of
  the weighted empirical process are hypotheses on the given `μ` (in the examples they are
  supplied by `MDependentWeightedFCLT` and by the library's Efron bootstrap theorem). BZ16,
  Theorem 5.4 (derived there from Radulovic (1996), Theorem 1) and BZ18, Theorem A5 (from
  Bühlmann (1995), Theorem 1) are not formalized; neither source is available locally.
* As in `EmpiricalProcess.Literature.DistortionBootstrap`: weights `φ` without zeros (positive
  in the distortion results), measurable, with an envelope `G` of the weighted class; tangent space
  `B_m(ℝ)` instead of `C_{φ,F}`; outer probabilities, so BZ16's measurability conditions (b),
  (e) and the measurability part of (f′) are not needed. The bootstrap index vector
  `I : Fin k → Fin n` (block start points) is uniform, i.e. BZ16's i.i.d. uniform `Iₙⱼ`.
* `k` and `ℓ` are arbitrary sequences with `k n ≤ n` and `0 < k n * ℓ n` for large `n` (BZ16:
  `kₙ = ⌊n/ℓₙ⌋`, `ℓₙ < n`); rates on `ℓₙ` enter only through the bootstrap hypothesis.

## Not formalized

β-mixing coefficients and the general β-mixing results (Arcones and Yu (1994); Radulovic
(1996); Bühlmann (1995)); the almost sure form (A14) of BZ18's blockwise bootstrap centred at
`Cₙ = E′[𝔽*ₙ]` (that bootstrap is proved consistent in outer probability for stationary
`m`-dependent data in `EmpiricalProcess.Literature.DistortionDependentMovingBlock`:
`tendsto_measure_dBL_movBlockBootProc_of_mDep`,
`QuasiHadamardDiff.empiricalCDF_movBlockBootstrap_of_mDep`); a
proof of block-bootstrap consistency for a genuinely dependent sequence in this file (for
stationary `m`-dependent data it is proved in
`EmpiricalProcess.Literature.DistortionDependentBlockOsc`: `mDependentCircBlockBootstrap` and
`mDependentCircBlockBootOsc`; `MDependentWeightedFCLT` is proved in
`EmpiricalProcess.Literature.DistortionDependentFCLT`, `mDependentWeightedFCLT`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Delta method under dependence -/

section DependentDeltaMethod

variable (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ] (P : Measure ℝ) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- An envelope `G ∈ L₁(P)` of the weighted class gives pointwise finiteness
`sup_t |f_t(x) − P f_t| ≤ G(x) + P G`. -/
theorem isPointwiseCentredBounded_weightedIndicatorClass {φ G : ℝ → ℝ}
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) (hGi : Integrable G P) :
    IsPointwiseCentredBounded P (weightedIndicatorClass φ) := by
  intro x
  refine ⟨G x + ∫ z, G z ∂P, ?_⟩
  rintro _ ⟨⟨_, t, rfl⟩, rfl⟩
  have h1 : |∫ z, weightedIndicator φ t z ∂P| ≤ ∫ z, G z ∂P :=
    (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) hGi (Eventually.of_forall fun z => hG t z))
  exact (abs_sub _ _).trans (add_le_add (hG t x) h1)

/-- **The quasi-Hadamard delta method at the empirical distribution function of dependent data.**
Let `μ` be any probability measure on `ℝ^ℕ` (the law of the observations `X₁, X₂, …`, of any
dependence structure), `φ` a measurable weight without zeros with `Zₙ = φ √n (𝔽ₙ − F)` the
weighted empirical process (`hB`), and suppose `Zₙ ⇝ L` in `B_m(ℝ)` under `μ` for a tight law
`L` (for β-mixing data: Beutner and Zähle (2016), Example 4.4, p. 1192). If `ρ` is
quasi-Hadamard directionally differentiable at `F` along `h ↦ h/φ`, tangentially to `B_m(ℝ)`,
with a continuous derivative `ρ̇`, on a domain containing every empirical distribution function,
then the remainder tends to `0` in outer probability and `√n (ρ(𝔽ₙ) − ρ(F)) ⇝ L ∘ ρ̇⁻¹`. -/
theorem QuasiHadamardDirDiff.empiricalCDF_deltaMethod_of_weakConv {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ0 : ∀ t, φ t ≠ 0)
    (hB : IsPointwiseCentredBounded P (weightedIndicatorClass φ))
    {L : Measure (BoundedMeasurable ℝ)}
    (hconv : WeakConv (fun _ : ℕ => μ) (weightedEmpProc P φ) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η)
    {ρ : (ℝ → ℝ) → ℝ} {Vρ : Set (ℝ → ℝ)} {ρ' : BoundedMeasurable ℝ → ℝ}
    (hρ : QuasiHadamardDirDiff ρ Vρ (cdf P)
      (weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)) univ ρ')
    (hcont : Continuous ρ') (hV : ∀ n ω, empiricalCDF n ω ∈ Vρ) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
        ‖Real.sqrt n * (ρ (empiricalCDF n ω) - ρ (cdf P)) - ρ' (weightedEmpProc P φ n ω)‖})
        atTop (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => Real.sqrt n * (ρ (empiricalCDF n ω) - ρ (cdf P)))
        atTop (L.map ρ') :=
  hρ.deltaMethod_sub (fun _ _ => hcont.continuousAt) tendsto_sqrt_natCast_atTop_atTop
    (T := fun n ω => empiricalCDF n ω) (Eventually.of_forall fun n ω => hV n ω)
    (Eventually.of_forall fun n ω => weightedEmbedOf_weightedEmpProc P hφ hφ0 hB n ω) hconv
    fun η hη => let ⟨C, hC, hLC⟩ := hcpt η hη; ⟨C, hC, subset_univ _, hLC⟩

/-- **Distortion risk measures of dependent data, Lipschitz distortion** (the limit part of
Beutner and Zähle (2016), Corollary 4.2 (i) with Example 4.4, p. 1192, and Examples 4.5–4.6,
pp. 1192–1193; cf. Beutner and Zähle (2018), Theorem 3, (10), p. 5, for AVaR). For any data law
`μ` on `ℝ^ℕ` under which `Zₙ = φ √n (𝔽ₙ − F) ⇝ L` in `B_m(ℝ)`, `L` tight: with `φ > 0`
measurable, `∫ 1/φ < ∞`, `g` `K`-Lipschitz with `g ∘ F − 1_{[0,∞)}` integrable and one-sided
directional derivatives `D(x, ·)` at `F(x)` for a.e. `x`, the remainder tends to `0` in outer
probability and `√n (ρ_g(𝔽ₙ) − ρ_g(F)) ⇝ L ∘ ρ̇⁻¹`, `ρ̇(h) = ∫ D(x, h(x)/φ(x)) dx`. -/
theorem distortionOfCDF_empiricalCDF_deltaMethod_of_weakConv {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ t, 0 < φ t) (hB : IsPointwiseCentredBounded P (weightedIndicatorClass φ))
    {L : Measure (BoundedMeasurable ℝ)}
    (hconv : WeakConv (fun _ : ℕ => μ) (weightedEmpProc P φ) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {D : ℝ → ℝ → ℝ}
    (hD : ∀ᵐ x, ∀ v, Tendsto (fun s => s⁻¹ * (g (cdf P x + s * v) - g (cdf P x))) (𝓝[>] 0)
      (𝓝 (D x v))) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
        ‖Real.sqrt n * (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P)) -
          ∫ x, D x ((φ x)⁻¹ * boundedMeasurableEval ℝ (weightedEmpProc P φ n ω) x)‖})
        atTop (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
        (L.map fun h => ∫ x, D x ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) :=
  distortionFunctional_deltaMethod_eval (isBoundedEval_boundedMeasurableEval volume) hg
    hw (monotone_cdf P).measurable.aestronglyMeasurable hF hD tendsto_sqrt_natCast_atTop_atTop
    (T := fun n ω => empiricalCDF n ω) (Eventually.of_forall fun n ω =>
      weightedEmbedOf_weightedEmpProc P hφ (fun t => (hφ0 t).ne') hB n ω) hconv hcpt

/-- **AVaR of dependent data** (BZ18, Theorem 3, (10), p. 5, in the library's lower-tail form
`AVaR_p = distortionOfCDF (avarDistortion p)`; BZ16, Example 4.4 with Example 4.5): given
`Zₙ ⇝ L` under the data law `μ`, `√n (AVaR_p(𝔽ₙ) − AVaR_p(F)) ⇝ L ∘ ρ̇⁻¹` with the directional
derivative `ρ̇(h) = ∫ avarDeriv p (F x) (h(x)/φ(x)) dx`, nonlinear when `F` is flat at level `p`
(BZ18 assume that `F` takes the value `α` only once, which makes it linear). -/
theorem avar_empiricalCDF_deltaMethod_of_weakConv {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ0 : ∀ t, 0 < φ t)
    (hB : IsPointwiseCentredBounded P (weightedIndicatorClass φ))
    {L : Measure (BoundedMeasurable ℝ)}
    (hconv : WeakConv (fun _ : ℕ => μ) (weightedEmpProc P φ) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η)
    (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => avarDistortion p (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t) :
    WeakConv (fun _ : ℕ => μ) (fun n ω => Real.sqrt n *
      (distortionOfCDF (avarDistortion p) (empiricalCDF n ω) -
        distortionOfCDF (avarDistortion p) (cdf P))) atTop
      (L.map fun h => ∫ x, avarDeriv p (cdf P x) ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) :=
  (distortionOfCDF_empiricalCDF_deltaMethod_of_weakConv μ P hφ hφ0 hB hconv hcpt
    (lipschitzWith_avarDistortion hp) hw hF
    (Eventually.of_forall fun x v => tendsto_avarDistortion_quot hp (cdf P x) v)).2

/-- **Concave distortion risk measures of dependent data** (BZ16, Corollary 4.2 (i) with
Example 4.4 and Examples 4.5–4.6, the derivative of Krätschmer, Schied and Zähle (2015),
Theorem 2.7, p. 29): as `distortionOfCDF_empiricalCDF_concave_deltaMethod`, for any data law `μ`
under which `Zₙ ⇝ L` in `B_m(ℝ)`, `L` tight. Deviation as there: `F > 0` a.e. (BZ16, Example
4.6, ask `0 < F < 1`). -/
theorem distortionOfCDF_empiricalCDF_concave_deltaMethod_of_weakConv {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ0 : ∀ t, 0 < φ t)
    (hB : IsPointwiseCentredBounded P (weightedIndicatorClass φ))
    {L : Measure (BoundedMeasurable ℝ)}
    (hconv : WeakConv (fun _ : ℕ => μ) (weightedEmpProc P φ) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hFpos : ∀ᵐ x, cdf P x ≠ 0)
    (hint : Integrable fun x => |(φ x)⁻¹| * distortionSlope g γ (cdf P x)) {d : ℝ → ℝ}
    (hd : ∀ᵐ x, HasDerivWithinAt g (d x) (Icc 0 1) (cdf P x))
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
        ‖Real.sqrt n * (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P)) -
          ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ (weightedEmpProc P φ n ω) x)‖})
        atTop (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
        (L.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) :=
  distortionFunctional_concave_deltaMethod_eval (b := (Ici (0 : ℝ)).indicator fun _ => 1)
    (isBoundedEval_boundedMeasurableEval volume) hg hm hγ0 hγ1
    (Eventually.of_forall fun x => ⟨cdf_nonneg P x, cdf_le_one P x⟩)
    (monotone_cdf P).measurable.aestronglyMeasurable hφ.inv.aestronglyMeasurable
    (hFpos.mono fun _ hx h0 => absurd h0 hx) hint (hd.mono fun _ hx _ => hx) hF
    (Vφ := {G | ∀ x, G x ∈ Icc (0 : ℝ) 1}) (fun _ hG => Eventually.of_forall hG)
    tendsto_sqrt_natCast_atTop_atTop (T := fun n ω => empiricalCDF n ω)
    (Eventually.of_forall fun n ω => empiricalCDF_mem_Icc n ω) (Eventually.of_forall fun n ω =>
      weightedEmbedOf_weightedEmpProc P hφ (fun t => (hφ0 t).ne') hB n ω) hconv hcpt

end DependentDeltaMethod

/-! ### The circular block bootstrap -/

section BlockBootstrap

/-- **The circular block resample**: for block start points `I : Fin k → Fin n` and block length
`ℓ`, the value number `m < kℓ` is `ω_{(I_j + r) mod n}` with `j = ⌊m/ℓ⌋`, `r = m mod ℓ`; that is,
the blocks `ω_{I_j}, …, ω_{I_j + ℓ − 1}` of the circularly extended sample
`ω₀, …, ω_{n−1}, ω₀, ω₁, …` (BZ16, p. 1197, with indices from `0`), concatenated; padded with `0`
beyond `kℓ` (the library's encoding, so that `empiricalCDF` applies). -/
noncomputable def circBlockSample (n ℓ k : ℕ) (ω : ℕ → ℝ) (I : Fin k → Fin n) (m : ℕ) : ℝ :=
  if h : m < k * ℓ then
    ω (((I ⟨m / ℓ, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)⟩ : ℕ) + m % ℓ) % n)
  else 0

/-- **BZ16's circular bootstrap distribution function** (26)–(27), p. 1197:
`𝔽*ₙ = n⁻¹ Σᵢ Wₙᵢ 1_{[Xᵢ, ∞)}` with `Wₙᵢ` the number of blocks containing `i`, written as
`n⁻¹` times the number of resampled values `≤ t`. Its total mass is `kℓ/n`
(`circBlockEmpiricalCDF_of_forall_le`), not `1` unless `kℓ = n`. -/
noncomputable def circBlockEmpiricalCDF (n ℓ k : ℕ) (ω : ℕ → ℝ) (I : Fin k → Fin n)
    (t : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ m : Fin (k * ℓ), (Iic t).indicator (fun _ => (1 : ℝ)) (circBlockSample n ℓ k ω I m)

/-- **The normalized block bootstrap distribution function**: the empirical distribution
function of the `kℓ` resampled values, `(kℓ)⁻¹ Σᵢ Wₙᵢ 1_{[Xᵢ, ∞)}` (the library's repair of
BZ16's `𝔽*ₙ`; it is `(n/(kℓ)) 𝔽*ₙ`). -/
noncomputable def blockBootEmpiricalCDF (n ℓ k : ℕ) (ω : ℕ → ℝ) (I : Fin k → Fin n) :
    ℝ → ℝ :=
  empiricalCDF (k * ℓ) (circBlockSample n ℓ k ω I)

/-- The weighted block bootstrap process `t ↦ φ(t) √n (𝔽̃*ₙ(t) − 𝔽ₙ(t))` as a function. -/
noncomputable def weightedBlockBootProcFun (φ : ℝ → ℝ) (n ℓ k : ℕ) (ω : ℕ → ℝ)
    (I : Fin k → Fin n) (t : ℝ) : ℝ :=
  φ t * (Real.sqrt n * (blockBootEmpiricalCDF n ℓ k ω I t - empiricalCDF n ω t))

open Classical in
/-- **The weighted block bootstrap process** `φ √n (𝔽̃*ₙ − 𝔽ₙ)` as an element of `B_m(ℝ)` (when it
is bounded and measurable, which holds for measurable `φ` given an envelope of the weighted class,
`boundedMeasurableEval_weightedBlockBootProc`; `0` otherwise, the library's encoding as for
`weightedBootProc`). -/
noncomputable def weightedBlockBootProc (φ : ℝ → ℝ) (n ℓ k : ℕ) (ω : ℕ → ℝ)
    (I : Fin k → Fin n) : BoundedMeasurable ℝ :=
  if h : Measurable (⇑(linfOfFun (weightedBlockBootProcFun φ n ℓ k ω I)) : ℝ → ℝ) then
    ⟨_, h⟩ else 0

/-- The empirical distribution function of a sample of size `p > 0`, centred by `1_{[0,∞)}` and
weighted: `φ(t) (𝔽_p(t) − 1_{0 ≤ t}) = p⁻¹ Σ_{i < p} f_t(aᵢ)`. -/
private theorem mul_empiricalCDF_sub_indicator (φ : ℝ → ℝ) {p : ℕ} (hp : 0 < p) (a : ℕ → ℝ)
    (t : ℝ) :
    φ t * (empiricalCDF p a t - (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) =
      (p : ℝ)⁻¹ * ∑ i : Fin p, weightedIndicator φ t (a i) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [empiricalCDF, weightedIndicator, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem abs_inv_mul_sum_weightedIndicator_le {φ G : ℝ → ℝ}
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) (p : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    |(p : ℝ)⁻¹ * ∑ i : Fin p, weightedIndicator φ t (a i)| ≤
      (p : ℝ)⁻¹ * ∑ i : Fin p, G (a i) := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hG t (a i))) (by positivity)

variable {φ G : ℝ → ℝ}

/-- For measurable `φ`, an envelope `G` of the weighted class, `n > 0` and `kℓ > 0`, the weighted
block bootstrap process has the values `φ(t) √n (𝔽̃*ₙ(t) − 𝔽ₙ(t))`. -/
theorem boundedMeasurableEval_weightedBlockBootProc (hφ : Measurable φ)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {n ℓ k : ℕ} (hn : 0 < n) (hkℓ : 0 < k * ℓ)
    (ω : ℕ → ℝ) (I : Fin k → Fin n) (t : ℝ) :
    boundedMeasurableEval ℝ (weightedBlockBootProc φ n ℓ k ω I) t =
      weightedBlockBootProcFun φ n ℓ k ω I t := by
  set c := fun t : ℝ => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t
  set y := circBlockSample n ℓ k ω I
  have he : ∀ s, weightedBlockBootProcFun φ n ℓ k ω I s = Real.sqrt n *
      (((k * ℓ : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k * ℓ), weightedIndicator φ s (y i) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, weightedIndicator φ s (ω i)) := fun s => by
    rw [← mul_empiricalCDF_sub_indicator φ hkℓ, ← mul_empiricalCDF_sub_indicator φ hn,
      weightedBlockBootProcFun, blockBootEmpiricalCDF]
    ring
  set M := Real.sqrt n * (((k * ℓ : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k * ℓ), G (y i) +
    (n : ℝ)⁻¹ * ∑ i : Fin n, G (ω i))
  have hbd : ∀ s, |weightedBlockBootProcFun φ n ℓ k ω I s| ≤ M := fun s => by
    rw [he, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (abs_inv_mul_sum_weightedIndicator_le hG _ _ s)
      (abs_inv_mul_sum_weightedIndicator_le hG _ _ s))) (Real.sqrt_nonneg _)
  have hfun : (⇑(linfOfFun (weightedBlockBootProcFun φ n ℓ k ω I)) : ℝ → ℝ) =
      weightedBlockBootProcFun φ n ℓ k ω I := funext fun s => linfOfFun_apply hbd s
  have hm : Measurable (⇑(linfOfFun (weightedBlockBootProcFun φ n ℓ k ω I)) : ℝ → ℝ) := by
    rw [hfun]
    exact hφ.mul (measurable_const.mul ((measurable_empiricalCDF _ _).sub
      (measurable_empiricalCDF n ω)))
  unfold weightedBlockBootProc
  simp only [hm, ↓reduceDIte]
  rw [boundedMeasurableEval_apply]
  exact congrFun hfun t

/-- `√n (𝔽̃*ₙ − 𝔽ₙ) = w Ẑₙ` with `w = 1/φ`, for a measurable weight without zeros, `n > 0` and
`kℓ > 0`. -/
theorem weightedEmbedOf_weightedBlockBootProc (hφ : Measurable φ) (hφ0 : ∀ t, φ t ≠ 0)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {n ℓ k : ℕ} (hn : 0 < n) (hkℓ : 0 < k * ℓ)
    (ω : ℕ → ℝ) (I : Fin k → Fin n) :
    weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)
      (weightedBlockBootProc φ n ℓ k ω I) =
      Real.sqrt n • (blockBootEmpiricalCDF n ℓ k ω I - empiricalCDF n ω) := by
  funext t
  rw [weightedEmbedOf_apply, boundedMeasurableEval_weightedBlockBootProc hφ hG hn hkℓ,
    weightedBlockBootProcFun, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (hφ0 t), one_mul]

/-- Block length `1` with `n` blocks resamples single observations: the circular block resample
is Efron's resample. -/
theorem circBlockSample_one (n : ℕ) (ω : ℕ → ℝ) (I : Fin n → Fin n) :
    circBlockSample n 1 n ω I = bootSample n ω I := by
  funext m
  unfold circBlockSample bootSample
  by_cases h : m < n
  · have h' : m < n * 1 := by rwa [Nat.mul_one]
    simp only [h', h, ↓reduceDIte]
    have hI : (⟨m / 1, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h')⟩ : Fin n) = ⟨m, h⟩ :=
      Fin.ext (Nat.div_one m)
    rw [hI, Nat.mod_one, add_zero, Nat.mod_eq_of_lt (I ⟨m, h⟩).2]
  · have h' : ¬ m < n * 1 := by rwa [Nat.mul_one]
    simp only [h', h, ↓reduceDIte]

/-- Block length `1` with `n` blocks is Efron's bootstrap. -/
theorem blockBootEmpiricalCDF_one (n : ℕ) (ω : ℕ → ℝ) (I : Fin n → Fin n) :
    blockBootEmpiricalCDF n 1 n ω I = bootEmpiricalCDF n ω I := by
  rw [blockBootEmpiricalCDF, circBlockSample_one, Nat.mul_one, bootEmpiricalCDF]

/-- Block length `1` with `n` blocks: the weighted block bootstrap process is the weighted Efron
bootstrap process. -/
theorem weightedBlockBootProc_one (φ : ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ) (I : Fin n → Fin n) :
    weightedBlockBootProc φ n 1 n ω I = weightedBootProc φ n ω I := by
  have e : weightedBlockBootProcFun φ n 1 n ω I = weightedBootProcFun φ n ω I := by
    funext t
    rw [weightedBlockBootProcFun, weightedBootProcFun, blockBootEmpiricalCDF_one]
  rw [weightedBlockBootProc, e]
  rfl

/-- To the right of all data, BZ16's `𝔽*ₙ` equals its total mass `kℓ/n`. -/
theorem circBlockEmpiricalCDF_of_forall_le {n ℓ k : ℕ} (hn : 0 < n) (ω : ℕ → ℝ)
    (I : Fin k → Fin n) {t : ℝ} (ht : ∀ i < n, ω i ≤ t) :
    circBlockEmpiricalCDF n ℓ k ω I t = ((k * ℓ : ℕ) : ℝ) / n := by
  have h1 : ∀ m : Fin (k * ℓ),
      (Iic t).indicator (fun _ => (1 : ℝ)) (circBlockSample n ℓ k ω I m) = 1 := fun m => by
    refine indicator_of_mem ?_ _
    simp only [mem_Iic, circBlockSample, m.2, ↓reduceDIte]
    exact ht _ (Nat.mod_lt _ hn)
  rw [circBlockEmpiricalCDF, Finset.sum_congr rfl fun m _ => h1 m]
  simp [div_eq_inv_mul]

/-- To the right of all data the empirical distribution function is `1`. -/
private theorem empiricalCDF_of_forall_le {n : ℕ} (hn : 0 < n) (ω : ℕ → ℝ) {t : ℝ}
    (ht : ∀ i < n, ω i ≤ t) : empiricalCDF n ω t = 1 := by
  have h1 : ∀ i : Fin n, (Iic t).indicator (fun _ => (1 : ℝ)) (ω i) = 1 := fun i =>
    indicator_of_mem (mem_Iic.2 (ht i i.2)) _
  rw [empiricalCDF, Finset.sum_congr rfl fun i _ => h1 i]
  simp [inv_mul_cancel₀ (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')]

/-- **BZ16, Lemma 5.3, fails whenever `ℓ ∤ n`.** With `kₙ = ⌊n/ℓₙ⌋` blocks (BZ16, p. 1197) and
`ℓₙ ∤ n`, to the right of all data `𝔽*ₙ − 𝔽ₙ` is the nonzero constant `kₙℓₙ/n − 1`
(`circBlockEmpiricalCDF_of_forall_le`): so `√n (𝔽*ₙ − 𝔽ₙ)` does not vanish at `+∞` and is not in
BZ16's `D_φ` (p. 1189), contrary to Lemma 5.3. -/
theorem circBlockEmpiricalCDF_sub_empiricalCDF_ne_zero {n ℓ : ℕ} (hn0 : 0 < n) (hdvd : ¬ ℓ ∣ n)
    (ω : ℕ → ℝ) (I : Fin (n / ℓ) → Fin n) {t : ℝ} (ht : ∀ i < n, ω i ≤ t) :
    circBlockEmpiricalCDF n ℓ (n / ℓ) ω I t - empiricalCDF n ω t ≠ 0 := by
  rw [circBlockEmpiricalCDF_of_forall_le hn0 ω I ht, empiricalCDF_of_forall_le hn0 ω ht,
    sub_ne_zero, Ne, div_eq_one_iff_eq (by exact_mod_cast hn0.ne')]
  intro h
  have h' : n / ℓ * ℓ = n := by exact_mod_cast h
  exact hdvd ⟨n / ℓ, by rw [Nat.mul_comm]; exact h'.symm⟩

/-- The prime case: for `n` prime and `2 ≤ ℓ < n`, `ℓ ∤ n`, so
`circBlockEmpiricalCDF_sub_empiricalCDF_ne_zero` applies; under BZ16's conditions `ℓₙ ↗ ∞`,
`ℓₙ < n` this happens at every prime `n` with `ℓₙ ≥ 2`, hence infinitely often. -/
theorem circBlockEmpiricalCDF_sub_empiricalCDF_ne_zero_of_prime {n ℓ : ℕ} (hn : n.Prime)
    (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ < n) (ω : ℕ → ℝ) (I : Fin (n / ℓ) → Fin n) {t : ℝ}
    (ht : ∀ i < n, ω i ≤ t) :
    circBlockEmpiricalCDF n ℓ (n / ℓ) ω I t - empiricalCDF n ω t ≠ 0 :=
  circBlockEmpiricalCDF_sub_empiricalCDF_ne_zero hn.pos
    (fun hd => by rcases hn.eq_one_or_self_of_dvd ℓ hd with h1 | h1 <;> omega) ω I ht

end BlockBootstrap

/-! ### The block bootstrap delta method -/

section BlockBootstrapDeltaMethod

variable (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ] (P : Measure ℝ) [IsProbabilityMeasure P]
  {φ G : ℝ → ℝ}

private theorem nonempty_fin_fun {k n : ℕ} (hk : k ≤ n) : Nonempty (Fin k → Fin n) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact ⟨fun i => absurd i.2 (by omega)⟩
  · exact ⟨fun _ => ⟨0, h⟩⟩

/-- **Block bootstrap consistency for quasi-Hadamard differentiable functionals of the empirical
distribution function of dependent data** (Beutner and Zähle (2016), Corollary 4.2 (i) and (iii),
pp. 1190–1191, in the setting of Section 5.2 and Section 5.3 item 1), pp. 1197–1201, with the
normalized block resample `blockBootEmpiricalCDF`; see the module docstring for why BZ16's
`𝔽*ₙ` is not used). Let `μ` be the law of the data, `φ` a measurable weight without zeros, `G` an
envelope of `weightedIndicatorClass φ`, `ℓ, k` block lengths and block numbers with `k n ≤ n` and
`0 < k n ℓ n` for large `n`, and `ρ` quasi-Hadamard differentiable at `F` (two-sided, linear
derivative `ρ̇`) along `h ↦ h/φ`, tangentially to `B_m(ℝ)`, on a domain containing every empirical
distribution function. If `Zₙ = φ √n (𝔽ₙ − F) ⇝ L` under `μ` (`L` tight; BZ16, Example 4.4)
and the block bootstrap of `Zₙ` is consistent in outer probability for `d_BL` (the analogue of
BZ16, Theorem 5.4, (22)), then `√n (ρ(𝔽ₙ) − ρ(F)) ⇝ L ∘ ρ̇⁻¹` and
`μ*(d_BL(law_I √n (ρ(𝔽̃*ₙ) − ρ(𝔽ₙ)), L ∘ ρ̇⁻¹) > ε) → 0` for every `ε > 0`. -/
theorem QuasiHadamardDiff.empiricalCDF_blockBootstrap (hφ : Measurable φ) (hφ0 : ∀ t, φ t ≠ 0)
    (hB : IsPointwiseCentredBounded P (weightedIndicatorClass φ))
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {ℓ k : ℕ → ℕ} (hkn : ∀ n, k n ≤ n)
    (hkℓ : ∀ᶠ n in atTop, 0 < k n * ℓ n) {ρ : (ℝ → ℝ) → ℝ} {Vρ : Set (ℝ → ℝ)}
    {ρ' : BoundedMeasurable ℝ → ℝ}
    (hρ : QuasiHadamardDiff ρ Vρ (cdf P)
      (weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)) univ ρ')
    (hV : ∀ n ω, empiricalCDF n ω ∈ Vρ) {L : Measure (BoundedMeasurable ℝ)}
    (hconv : WeakConv (fun _ : ℕ => μ) (weightedEmpProc P φ) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
      dBL (unifLaw fun I : Fin (k n) → Fin n => weightedBlockBootProc φ n (ℓ n) (k n) ω I) L})
      atTop (𝓝 0)) :
    WeakConv (fun _ : ℕ => μ)
      (fun n ω => Real.sqrt n * (ρ (empiricalCDF n ω) - ρ (cdf P))) atTop (L.map ρ') ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
      dBL (unifLaw fun I : Fin (k n) → Fin n => Real.sqrt n *
        (ρ (blockBootEmpiricalCDF n (ℓ n) (k n) ω I) - ρ (empiricalCDF n ω))) (L.map ρ')})
      atTop (𝓝 0) := by
  have : ∀ n, Nonempty (Fin (k n) → Fin n) := fun n => nonempty_fin_fun (hkn n)
  have hcont : Continuous ρ' := continuousOn_univ.1 hρ.continuousOn
  have hcpt' : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ C ⊆ univ ∧ L Cᶜ ≤ ENNReal.ofReal η :=
    fun η hη => let ⟨C, hC, hLC⟩ := hcpt η hη; ⟨C, hC, subset_univ _, hLC⟩
  have hZn : ∀ᶠ n in atTop, ∀ ω, weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)
      (weightedEmpProc P φ n ω) = Real.sqrt n • (empiricalCDF n ω - cdf P) :=
    Eventually.of_forall fun n ω => weightedEmbedOf_weightedEmpProc P hφ hφ0 hB n ω
  have hZh : ∀ᶠ n in atTop, ∀ ω (I : Fin (k n) → Fin n),
      weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)
        (weightedBlockBootProc φ n (ℓ n) (k n) ω I) =
      Real.sqrt n • (blockBootEmpiricalCDF n (ℓ n) (k n) ω I - empiricalCDF n ω) := by
    filter_upwards [hkℓ, eventually_gt_atTop 0] with n hn hn0 ω I
    exact weightedEmbedOf_weightedBlockBootProc hφ hφ0 hG hn0 hn ω I
  have key := hρ.conditionalDeltaMethod_of_continuous hcont (fun _ _ _ _ => trivial)
    tendsto_sqrt_natCast_atTop_atTop (Ω := fun _ => ℕ → ℝ) (μ := fun _ => μ)
    (W := fun n => Fin (k n) → Fin n) (Pn := fun n ω => empiricalCDF n ω)
    (Ph := fun n ω I => blockBootEmpiricalCDF n (ℓ n) (k n) ω I)
    (Eventually.of_forall fun n ω => hV n ω)
    (Eventually.of_forall fun n ω I => hV (k n * ℓ n) _) (Zn := weightedEmpProc P φ)
    (Zh := fun n ω I => weightedBlockBootProc φ n (ℓ n) (k n) ω I) hZn hZh hconv hcpt' hboot
  have hdm := (hρ.quasiHadamardDirDiff.deltaMethod_sub (fun x _ => hcont.continuousAt)
    tendsto_sqrt_natCast_atTop_atTop (T := fun n ω => empiricalCDF n ω)
    (Eventually.of_forall fun n ω => hV n ω) hZn hconv hcpt').2
  exact ⟨hdm, key⟩

/-- **Block bootstrap consistency for Lipschitz distortion risk measures of dependent data**
(BZ16, Section 5.3 item 1), p. 1201, dependent case, here for Lipschitz `g` with a linear
derivative; BZ18, Theorem 3, (11), p. 5, for AVaR with BZ18's blockwise scheme and almost sure
consistency, whose in-probability form for stationary `m`-dependent data is
`QuasiHadamardDiff.empiricalCDF_movBlockBootstrap_of_mDep` in
`EmpiricalProcess.Literature.DistortionDependentMovingBlock`; the almost sure form is not
formalized). Hypotheses of `QuasiHadamardDiff.empiricalCDF_blockBootstrap`, with
`ρ = ρ_g = distortionOfCDF g`, `φ > 0`, `∫ 1/φ < ∞`, `g` `K`-Lipschitz with `g ∘ F − 1_{[0,∞)}`
integrable and `g′(F(x)) = d(x)` for a.e. `x`; limit `L ∘ ρ̇⁻¹`, `ρ̇(h) = ∫ d(x) h(x)/φ(x) dx`. -/
theorem distortionOfCDF_empiricalCDF_blockBootstrap (hφ : Measurable φ) (hφ0 : ∀ t, 0 < φ t)
    (hB : IsPointwiseCentredBounded P (weightedIndicatorClass φ))
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {ℓ k : ℕ → ℕ} (hkn : ∀ n, k n ≤ n)
    (hkℓ : ∀ᶠ n in atTop, 0 < k n * ℓ n) {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {d : ℝ → ℝ} (hd : ∀ᵐ x, HasDerivAt g (d x) (cdf P x)) {L : Measure (BoundedMeasurable ℝ)}
    (hconv : WeakConv (fun _ : ℕ => μ) (weightedEmpProc P φ) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
      dBL (unifLaw fun I : Fin (k n) → Fin n => weightedBlockBootProc φ n (ℓ n) (k n) ω I) L})
      atTop (𝓝 0)) :
    WeakConv (fun _ : ℕ => μ) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
        (L.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
        dBL (unifLaw fun I : Fin (k n) → Fin n => Real.sqrt n *
          (distortionOfCDF g (blockBootEmpiricalCDF n (ℓ n) (k n) ω I) -
            distortionOfCDF g (empiricalCDF n ω)))
          (L.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x))}) atTop (𝓝 0) :=
  QuasiHadamardDiff.empiricalCDF_blockBootstrap μ P hφ (fun t => (hφ0 t).ne') hB hG hkn hkℓ
    (quasiHadamardDiff_distortionFunctional_eval (isBoundedEval_boundedMeasurableEval volume) hg
      hw (monotone_cdf P).measurable.aestronglyMeasurable hF hd univ univ)
    (fun _ _ => mem_univ _) hconv hcpt hboot

/-- **Block bootstrap consistency for concave distortion risk measures of dependent data** (BZ16,
Section 5.3 item 1), p. 1201, dependent case, with Examples 4.5–4.6, pp. 1192–1193; derivative of
Krätschmer, Schied and Zähle (2015), Theorem 2.7, p. 29). As
`distortionOfCDF_empiricalCDF_blockBootstrap` for `g` concave and nondecreasing on `[0, 1]`,
possibly with unbounded derivative at `0`, under BZ16's (24) (`hint`) and `F > 0` a.e. (BZ16
ask `0 < F < 1`). -/
theorem distortionOfCDF_empiricalCDF_concave_blockBootstrap (hφ : Measurable φ)
    (hφ0 : ∀ t, 0 < φ t) (hB : IsPointwiseCentredBounded P (weightedIndicatorClass φ))
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {ℓ k : ℕ → ℕ} (hkn : ∀ n, k n ≤ n)
    (hkℓ : ∀ᶠ n in atTop, 0 < k n * ℓ n) {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hFpos : ∀ᵐ x, cdf P x ≠ 0)
    (hint : Integrable fun x => |(φ x)⁻¹| * distortionSlope g γ (cdf P x)) {d : ℝ → ℝ}
    (hd : ∀ᵐ x, HasDerivWithinAt g (d x) (Icc 0 1) (cdf P x))
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {L : Measure (BoundedMeasurable ℝ)}
    (hconv : WeakConv (fun _ : ℕ => μ) (weightedEmpProc P φ) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
      dBL (unifLaw fun I : Fin (k n) → Fin n => weightedBlockBootProc φ n (ℓ n) (k n) ω I) L})
      atTop (𝓝 0)) :
    WeakConv (fun _ : ℕ => μ) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
        (L.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
        dBL (unifLaw fun I : Fin (k n) → Fin n => Real.sqrt n *
          (distortionOfCDF g (blockBootEmpiricalCDF n (ℓ n) (k n) ω I) -
            distortionOfCDF g (empiricalCDF n ω)))
          (L.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x))}) atTop (𝓝 0) :=
  QuasiHadamardDiff.empiricalCDF_blockBootstrap μ P hφ (fun t => (hφ0 t).ne') hB hG hkn hkℓ
    (quasiHadamardDiff_distortionFunctional_concave_eval
      (b := (Ici (0 : ℝ)).indicator fun _ => 1)
      (isBoundedEval_boundedMeasurableEval volume) hg hm hγ0 hγ1
      (Eventually.of_forall fun x => ⟨cdf_nonneg P x, cdf_le_one P x⟩)
      (monotone_cdf P).measurable.aestronglyMeasurable hφ.inv.aestronglyMeasurable
      (hFpos.mono fun _ hx h0 => absurd h0 hx) hint (hd.mono fun _ hx _ => hx) hF
      (Vφ := {F | ∀ x, F x ∈ Icc (0 : ℝ) 1}) (fun _ hF => Eventually.of_forall hF) univ)
    (fun n ω => empiricalCDF_mem_Icc n ω) hconv hcpt hboot

end BlockBootstrapDeltaMethod


/-! ### Stationary `m`-dependent sequences -/

section MDependent

/-- **Strict stationarity** of the coordinate process `(ωᵢ)` of `ℝ^ℕ` under `μ`: the shift
`(ωᵢ)ᵢ ↦ (ωᵢ₊₁)ᵢ` preserves `μ` (so all finite-dimensional laws are shift invariant). -/
def IsStationarySeq (μ : Measure (ℕ → ℝ)) : Prop :=
  μ.map (fun ω i => ω (i + 1)) = μ

/-- **`m`-dependence** of the coordinate process of `ℝ^ℕ` under `μ`: for every `n`, the past
`σ(ωᵢ : i ≤ n)` and the future `σ(ωᵢ : i ≥ n + m + 1)` are independent. An `m`-dependent
sequence is β-mixing with `βᵢ = 0` for `i > m`. -/
def IsMDependentSeq (μ : Measure (ℕ → ℝ)) (m : ℕ) : Prop :=
  ∀ n : ℕ, Indep (⨆ i ∈ Iic n, MeasurableSpace.comap (fun ω : ℕ → ℝ => ω i) inferInstance)
    (⨆ i ∈ Ici (n + m + 1), MeasurableSpace.comap (fun ω : ℕ → ℝ => ω i) inferInstance) μ

/-- **The weighted functional central limit theorem for stationary `m`-dependent sequences**
(stated as a `Prop`; proved as `mDependentWeightedFCLT` in
`EmpiricalProcess.Literature.DistortionDependentFCLT`, under an `L₂` envelope only): for a strictly
stationary `m`-dependent sequence with marginal `P`, a continuous weight `φ ≥ 1`, nonincreasing
on `(−∞, 0]` and nondecreasing on `[0, ∞)`, with `∫ φ^p dP < ∞` for some `p > 2`, the weighted
empirical process `φ √n (𝔽ₙ − F)` converges weakly (Hoffmann-Jørgensen) in `B_m(ℝ)` to a tight
Borel probability law. Source for the statement: Beutner and Zähle (2016), Example 4.4, p. 1192,
for strictly stationary β-mixing sequences with `E[φ(X₁)^p] < ∞`, `p > 2`, and
`βₙ = o(n^{−p/(p−2)} (log n)^{2(p−1)/(p−2)})`, which `m`-dependent sequences satisfy
(`βₙ = 0` for `n > m`); there the limit is a centred Gaussian process with covariance
`F(t₀ ∧ t₁)(1 − F(t₀ ∨ t₁)) + Σ_{i=0}^{1} Σ_{k≥2} Cov(1_{X₁ ≤ tᵢ}, 1_{X_k ≤ t_{1−i}})`, and
convergence is stated in `(D_φ, 𝒟_φ, ‖·‖_φ)` for BZ16's `⇝∘` (pp. 1183–1184), convergence in
law for the open-ball σ-algebra. BZ16's own route, described here for provenance only, derives
the result from Arcones and Yu (1994), Theorem 2.1 (weak convergence in `ℓ^∞` of empirical
processes over VC-subgraph classes with an `L_p` envelope, of stationary β-mixing sequences;
not available locally, locator not checked), via the VC-subgraph property of `{f_x}` proved on
pp. 1198–1200. The proof of `mDependentWeightedFCLT` does not use Arcones and Yu (1994) or any
comparison of the two modes of convergence: it thins the sequence into `m + 1` i.i.d. residue
classes and uses the library's i.i.d. weighted Donsker theorem and the `m`-dependent
finite-dimensional central limit theorem. -/
def MDependentWeightedFCLT : Prop :=
  ∀ (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ] (m : ℕ) (φ : ℝ → ℝ) (p : ℝ),
    IsStationarySeq μ → IsMDependentSeq μ m → 2 < p → Continuous φ → (∀ t, 1 ≤ φ t) →
    AntitoneOn φ (Iic 0) → MonotoneOn φ (Ici 0) →
    Integrable (fun x => φ x ^ p) (μ.map fun ω => ω 0) →
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => μ) (weightedEmpProc (μ.map fun ω => ω 0) φ) atTop L

/-- `ξ ↦ (max(ξᵢ, ξᵢ₊₁))ᵢ`. -/
def maxPairMap (ξ : ℕ → ℝ) (i : ℕ) : ℝ := max (ξ i) (ξ (i + 1))

theorem measurable_maxPairMap : Measurable maxPairMap :=
  measurable_pi_iff.2 fun i => show Measurable fun ξ : ℕ → ℝ => max (ξ i) (ξ (i + 1)) from
    (measurable_pi_apply i).max (measurable_pi_apply (i + 1))

/-- The law of `Xᵢ = max(ξᵢ, ξᵢ₊₁)`, `ξ₀, ξ₁, …` i.i.d. with law `Q`: a stationary `1`-dependent
sequence (`isStationarySeq_maxPairLaw`, `isMDependentSeq_maxPairLaw`), in general not
independent (`X₀` and `X₁` share `ξ₁`; for `Q` uniform on `[0, 1]`,
`not_indepFun_maxPairLaw_unitUniform` in
`EmpiricalProcess.Literature.DistortionDependentFCLT`; for a Dirac `Q` the sequence is constant,
hence independent). -/
noncomputable def maxPairLaw (Q : Measure ℝ) [IsProbabilityMeasure Q] : Measure (ℕ → ℝ) :=
  (canonLaw Q).map maxPairMap

instance (Q : Measure ℝ) [IsProbabilityMeasure Q] : IsProbabilityMeasure (maxPairLaw Q) :=
  (Measure.isProbabilityMeasure_map_iff measurable_maxPairMap.aemeasurable).2 inferInstance

/-- `max(ξᵢ, ξᵢ₊₁)` is strictly stationary. -/
theorem isStationarySeq_maxPairLaw (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    IsStationarySeq (maxPairLaw Q) := by
  have hs : Measurable (fun ω : ℕ → ℝ => fun i => ω (i + 1)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (i + 1)
  have hν : (canonLaw Q).map (fun ω : ℕ → ℝ => fun i => ω (i + 1)) = canonLaw Q :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => Q) (f := fun i => i + 1)
      fun _ _ h => Nat.succ_injective h
  unfold IsStationarySeq maxPairLaw
  rw [Measure.map_map hs measurable_maxPairMap]
  have hc : (fun ω : ℕ → ℝ => fun i => ω (i + 1)) ∘ maxPairMap =
      maxPairMap ∘ (fun ω : ℕ → ℝ => fun i => ω (i + 1)) := rfl
  rw [hc, ← Measure.map_map measurable_maxPairMap hs, hν]

/-- `max(ξᵢ, ξᵢ₊₁)` is `1`-dependent. -/
theorem isMDependentSeq_maxPairLaw (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    IsMDependentSeq (maxPairLaw Q) 1 := by
  intro n
  set c : ℕ → MeasurableSpace (ℕ → ℝ) :=
    fun i => MeasurableSpace.comap (fun ω : ℕ → ℝ => ω i) inferInstance with hc
  have hcle : ∀ i, c i ≤ MeasurableSpace.pi := fun i => (measurable_pi_apply i).comap_le
  have hiI : iIndep c (canonLaw Q) := by
    have h := iIndepFun_infinitePi (P := fun _ : ℕ => Q) (X := fun _ (x : ℝ) => x)
      (fun _ => measurable_id)
    rwa [iIndepFun_iff_iIndep] at h
  have hind : Indep (⨆ i ∈ Iic (n + 1), c i) (⨆ i ∈ Ici (n + 2), c i) (canonLaw Q) :=
    indep_iSup_of_disjoint hcle hiI (Set.disjoint_left.2 fun i hi hj => by
      simp only [mem_Iic, mem_Ici] at hi hj; omega)
  have hmeas : ∀ S T : Set ℕ, (∀ i ∈ S, i ∈ T ∧ i + 1 ∈ T) →
      @Measurable _ _ (⨆ i ∈ T, c i) (⨆ i ∈ S, c i) maxPairMap := by
    intro S T hST
    refine Measurable.of_comap_le ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hi => ?_
    rw [hc]
    dsimp only
    rw [MeasurableSpace.comap_comp]
    have h1 : @Measurable _ ℝ (⨆ i ∈ T, c i) _ (fun ω : ℕ → ℝ => ω i) :=
      Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ T) => c j) i (hST i hi).1)
    have h2 : @Measurable _ ℝ (⨆ i ∈ T, c i) _ (fun ω : ℕ → ℝ => ω (i + 1)) :=
      Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ T) => c j) (i + 1) (hST i hi).2)
    exact (h1.max h2).comap_le
  have hA := hmeas (Iic n) (Iic (n + 1)) fun i hi => by
    simp only [mem_Iic] at hi ⊢; omega
  have hB := hmeas (Ici (n + 1 + 1)) (Ici (n + 2)) fun i hi => by
    simp only [mem_Ici] at hi ⊢; omega
  have hle : ∀ S : Set ℕ, (⨆ i ∈ S, c i) ≤ MeasurableSpace.pi :=
    fun S => iSup₂_le fun i _ => hcle i
  rw [Indep_iff] at hind ⊢
  intro t1 t2 h1 h2
  have m1 : MeasurableSet t1 := hle _ t1 h1
  have m2 : MeasurableSet t2 := hle _ t2 h2
  rw [maxPairLaw, Measure.map_apply measurable_maxPairMap (m1.inter m2),
    Measure.map_apply measurable_maxPairMap m1, Measure.map_apply measurable_maxPairMap m2,
    preimage_inter]
  exact hind _ _ (hA h1) (hB h2)

/-- The marginal of `max(ξ₀, ξ₁)`, `ξᵢ` uniform on `[0, 1]`, is carried by `[0, 1]`. -/
theorem maxPairLaw_map_zero_compl_Icc :
    ((maxPairLaw unitUniform).map fun ω : ℕ → ℝ => ω 0) (Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hev : Measurable (fun ω : ℕ → ℝ => ω 0) := measurable_pi_apply 0
  rw [Measure.map_apply hev measurableSet_Icc.compl, maxPairLaw,
    Measure.map_apply measurable_maxPairMap (hev measurableSet_Icc.compl)]
  have hU : ∀ i, canonLaw unitUniform ((fun ξ : ℕ → ℝ => ξ i) ⁻¹' (Icc (0 : ℝ) 1)ᶜ) = 0 :=
    fun i => by
      rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl, canonLaw,
        Measure.infinitePi_map_eval, unitUniform, Measure.restrict_apply measurableSet_Icc.compl,
        compl_inter_self, measure_empty]
  refine measure_mono_null (fun ξ hξ => ?_) (measure_union_null (hU 0) (hU 1))
  simp only [mem_preimage, mem_compl_iff, mem_Icc, maxPairMap, zero_add] at hξ
  simp only [mem_union, mem_preimage, mem_compl_iff, mem_Icc]
  by_contra h
  simp only [not_or, not_not] at h
  exact hξ ⟨le_max_of_le_left h.1.1, max_le h.1.2 h.2.2⟩

end MDependent

/-! ### Non-vacuity -/

section Witnesses

private theorem cdf_of_compl_Icc_null {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P (Icc (0 : ℝ) 1)ᶜ = 0) {t : ℝ} :
    (t < 0 → cdf P t = 0) ∧ (1 ≤ t → cdf P t = 1) := by
  constructor
  · intro ht
    have h0 : P (Iic t) = 0 :=
      measure_mono_null (show Iic t ⊆ (Icc (0 : ℝ) 1)ᶜ from
        fun x (hx : x ≤ t) hx' => (not_le.2 ht) (hx'.1.trans hx)) hP
    rw [cdf_eq_real, measureReal_def, h0, ENNReal.toReal_zero]
  · intro ht
    have h1 : P (Iic t) = 1 := by
      rw [← prob_compl_eq_zero_iff measurableSet_Iic]
      exact measure_mono_null (show (Iic t)ᶜ ⊆ (Icc (0 : ℝ) 1)ᶜ from
        fun x hx hx' => hx (mem_Iic.2 (hx'.2.trans ht))) hP
    rw [cdf_eq_real, measureReal_def, h1, ENNReal.toReal_one]

private theorem integrable_of_compl_Icc_null {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P (Icc (0 : ℝ) 1)ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C) : Integrable f P := by
  refine Integrable.mono' (integrable_const C) hf.aestronglyMeasurable ?_
  have hae : ∀ᵐ x ∂P, x ∈ Icc (0 : ℝ) 1 := ae_iff.2 hP
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs]
  exact hC x hx

private theorem integrable_avar_of_compl_Icc_null {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P (Icc (0 : ℝ) 1)ᶜ = 0) :
    Integrable fun t => avarDistortion (1 / 2) (cdf P t) -
      (Ici (0 : ℝ)).indicator (fun _ => 1) t := by
  refine Integrable.mono' ((integrable_indicator_iff (s := Icc (0 : ℝ) 1) measurableSet_Icc).2
      (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc])))
      ((((continuous_id.div_const _).min continuous_const).measurable.comp
        (monotone_cdf _).measurable).sub
        (measurable_const.indicator measurableSet_Ici)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨h0, h1⟩ := cdf_of_compl_Icc_null hP (t := t)
  unfold avarDistortion
  by_cases ht0 : t < 0
  · rw [h0 ht0, indicator_of_notMem (show t ∉ Ici (0 : ℝ) from not_le.2 ht0),
      indicator_of_notMem (show t ∉ Icc (0 : ℝ) 1 from fun h => not_le.2 ht0 h.1)]
    norm_num
  by_cases ht1 : 1 < t
  · have h0t : (0 : ℝ) ≤ t := by linarith
    rw [h1 ht1.le, indicator_of_mem (show t ∈ Ici (0 : ℝ) from h0t),
      indicator_of_notMem (show t ∉ Icc (0 : ℝ) 1 from fun h => not_le.2 ht1 h.2)]
    norm_num
  rw [indicator_of_mem (show t ∈ Icc (0 : ℝ) 1 from ⟨not_lt.1 ht0, not_lt.1 ht1⟩),
    indicator_of_mem (show t ∈ Ici (0 : ℝ) from not_lt.1 ht0)]
  have hF0 := cdf_nonneg P t
  have hm : min (cdf P t / (1 / 2)) 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  rw [abs_le]
  constructor <;> linarith [hm.1, hm.2]

/-- **Non-vacuity of the delta method under dependence, `1`-dependent data**: under
`MDependentWeightedFCLT` (proved as `mDependentWeightedFCLT`), for the stationary `1`-dependent
sequence `Xᵢ = max(ξᵢ, ξᵢ₊₁)`, `ξᵢ` i.i.d. uniform on `[0, 1]` (`maxPairLaw unitUniform`,
marginal `P` with `F(t) = t²` on `[0, 1]`, not used), the weight `φ(t) = (1 + |t|)²` (`p = 3`)
and the level `1/2`: every other hypothesis of `avar_empiricalCDF_deltaMethod_of_weakConv` is
verified (stationarity, `1`-dependence, moment and weight conditions, integrability, pointwise
finiteness), so
`√n (AVaR_{1/2}(𝔽ₙ) − AVaR_{1/2}(F)) ⇝ L ∘ ρ̇⁻¹`. -/
theorem avar_empiricalCDF_deltaMethod_maxPair (hFCLT : MDependentWeightedFCLT) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => maxPairLaw unitUniform)
        (weightedEmpProc ((maxPairLaw unitUniform).map fun ω => ω 0) fun t => (1 + |t|) ^ 2)
        atTop L ∧
      WeakConv (fun _ : ℕ => maxPairLaw unitUniform) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion (1 / 2))
            (cdf ((maxPairLaw unitUniform).map fun ω => ω 0)))) atTop
        (L.map fun h => ∫ x, avarDeriv (1 / 2)
          (cdf ((maxPairLaw unitUniform).map fun ω => ω 0) x)
          (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x)) := by
  have hP := maxPairLaw_map_zero_compl_Icc
  have : IsProbabilityMeasure ((maxPairLaw unitUniform).map fun ω : ℕ → ℝ => ω 0) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  obtain ⟨hφc, hpos, hanti, hmono, hw⟩ := polySqWeight_props
  have hbd : ∀ x ∈ Icc (0 : ℝ) 1, (1 + |x|) ^ 2 ≤ 4 := fun x hx => by
    rw [abs_of_nonneg hx.1]; nlinarith [hx.1, hx.2]
  have hint : Integrable (fun x : ℝ => ((1 + |x|) ^ 2) ^ (3 : ℝ))
      ((maxPairLaw unitUniform).map fun ω => ω 0) :=
    integrable_of_compl_Icc_null hP (hφc.measurable.pow_const _) (C := 4 ^ (3 : ℝ))
      fun x hx => by
        rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact Real.rpow_le_rpow (by positivity) (hbd x hx) (by norm_num)
  obtain ⟨L, hL, hcpt, hconv⟩ := hFCLT (maxPairLaw unitUniform) 1 (fun t => (1 + |t|) ^ 2) 3
    (isStationarySeq_maxPairLaw _) (isMDependentSeq_maxPairLaw _) (by norm_num) hφc
    (fun t => one_le_pow₀ (by linarith [abs_nonneg t])) hanti hmono hint
  have hφi : Integrable (fun x : ℝ => (1 + |x|) ^ 2)
      ((maxPairLaw unitUniform).map fun ω => ω 0) :=
    integrable_of_compl_Icc_null hP hφc.measurable (C := 4) fun x hx => by
      rw [abs_of_nonneg (by positivity)]; exact hbd x hx
  have hB := isPointwiseCentredBounded_weightedIndicatorClass _
    (abs_weightedIndicator_le (fun t => (hpos t).le) hanti hmono) hφi
  exact ⟨L, hL, hcpt, hconv, avar_empiricalCDF_deltaMethod_of_weakConv _ _ (by norm_num)
    hφc.measurable hpos hB hconv hcpt hw (integrable_avar_of_compl_Icc_null hP)⟩

/-- **Non-vacuity of the block-bootstrap theorems (degenerate case)**: for i.i.d. data with the
uniform law on `[0, 1]`, block length `ℓₙ = 1` and `kₙ = n` blocks (Efron's bootstrap,
`weightedBlockBootProc_one`), the weight `φ(t) = (1 + |t|)²` and `AVaR_{1/2}`, every hypothesis of
`distortionOfCDF_empiricalCDF_blockBootstrap` is verified (the weighted central limit theorem and
the bootstrap hypothesis from `exists_weakConv_weightedEmpProc_and_bootstrap`). No genuinely
dependent instance of the bootstrap hypothesis is proved in this file (for one see
`avar_empiricalCDF_blockBootstrap_maxPair_of_mDep` in
`EmpiricalProcess.Literature.DistortionDependentBlockOsc`). -/
theorem avar_empiricalCDF_blockBootstrap_unitUniform :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw unitUniform) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion (1 / 2)) (cdf unitUniform))) atTop
        (L.map fun h => ∫ x, (if cdf unitUniform x < 1 / 2 then (1 / 2 : ℝ)⁻¹ else 0) *
          (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw unitUniform {ω | ε <
        dBL (unifLaw fun I : Fin n → Fin n => Real.sqrt n *
          (distortionOfCDF (avarDistortion (1 / 2)) (blockBootEmpiricalCDF n 1 n ω I) -
            distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω)))
          (L.map fun h => ∫ x, (if cdf unitUniform x < 1 / 2 then (1 / 2 : ℝ)⁻¹ else 0) *
            (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x))}) atTop (𝓝 0) := by
  obtain ⟨hφc, hpos, hanti, hmono, hw⟩ := polySqWeight_props
  obtain ⟨hF, hFp⟩ := unitUniform_avar_data
  have hG := abs_weightedIndicator_le (fun t => (hpos t).le) hanti hmono
  have hDon := isDonsker_weightedIndicatorClass unitUniform (fun t => (hpos t).le)
    (fun _ => hφc.continuousWithinAt) hφc.measurable memLp_polySqWeight_unitUniform hG
  obtain ⟨L, hL, hcpt, hconv, hboot⟩ := exists_weakConv_weightedEmpProc_and_bootstrap
    unitUniform (fun _ => hφc.continuousWithinAt) hDon memLp_polySqWeight_unitUniform hG
  refine ⟨L, hL, distortionOfCDF_empiricalCDF_blockBootstrap (canonLaw unitUniform) unitUniform
    hφc.measurable hpos hDon.1 hG (ℓ := fun _ => 1) (k := fun n => n) (fun _ => le_rfl)
    ((eventually_gt_atTop 0).mono fun n hn => by simpa using hn)
    (lipschitzWith_avarDistortion (by norm_num : (0 : ℝ) < 1 / 2)) hw hF
    ((measure_eq_zero_iff_ae_notMem.1 hFp).mono fun _ hx => hasDerivAt_avarDistortion
      (by norm_num) hx) hconv hcpt fun ε hε => ?_⟩
  simpa only [weightedBlockBootProc_one] using hboot ε hε

end Witnesses

end EmpiricalProcess
