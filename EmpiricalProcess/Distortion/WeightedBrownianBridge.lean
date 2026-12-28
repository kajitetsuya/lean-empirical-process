/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Distortion.AsymptoticVariance
import EmpiricalProcess.Statistics.DeltaMethodLimitProcess
import EmpiricalProcess.Probability.BrownianBridgeExists
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelope

/-!
# The weak limit of the weighted empirical process is the weighted Brownian bridge

V. Krätschmer, A. Schied and H. Zähle, *Quasi-Hadamard differentiability of general risk
functionals and its application*, Statistics & Risk Modeling 32 (2015), 25–47 (KSZ15);
E. Beutner and H. Zähle, *Functional delta-method for the bootstrap of quasi-Hadamard
differentiable functionals*, Electron. J. Stat. 10 (2016), 1181–1222 (BZ16); E. Beutner and
H. Zähle, *Bootstrapping Average Value at Risk of single and collective risks*, Risks 6 (2018), 96
(BZ18). Definitions and encodings as in `Distortion/WeightedEmpiricalDF.lean` (`weightedEmpProc`,
`weightedIndicatorClass`, `BoundedMeasurable`, `boundedMeasurableEval`, `empiricalCDF`),
`Distortion/AsymptoticVariance.lean` (`cdfBridgeCov`, `distortionAsymVar`) and
`Statistics/DeltaMethodLimitProcess.lean` (`IsCenteredGaussianProcess`).

## The problem

Let `X₁, X₂, …` be i.i.d. with law `P` on `ℝ` and distribution function `F`, `𝔽ₙ` the empirical
distribution function and `φ > 0` a weight. KSZ15 (Example 3.3, p. 32) and BZ16 (Example 4.3,
p. 1192), citing Shorack and Wellner (1986), Theorem 6.2.1, and BZ18 (Example A1, pp. 24–25,
via BZ16, §5.1; `Γ` on p. 3) state that `√n (𝔽ₙ − F) ⇝ B_F` in the weighted sup norm
`‖v‖_φ = ‖v φ‖_∞`, with `B_F` an `F`-Brownian bridge: a centered Gaussian process with covariance
`Γ(s, t) = F(s ∧ t)(1 − F(s ∨ t))`. In the library's encoding the weighted process
`Zₙ = φ √n (𝔽ₙ − F)` converges in `B_m(ℝ)` (bounded measurable functions, sup norm) to a tight
Borel law `L` (`exists_weakConv_weightedEmpProc`), which the delta methods of the sibling files use
abstractly. This file identifies `L` as the law of `φ B_F` and restates the distortion-risk limits
as images of that law.

## Main declarations

* `weightedBridgeCov P φ s t = φ(s) φ(t) Γ(s, t)`; `covariance_weightedIndicator`: it is
  `cov_P(f_s, f_t)` for the weighted half-line indicators `f_t`; `posSemidef_weightedBridgeCov`.
* **Identification.** `map_coordVec_eq_of_weakConv_weightedEmpProc`: every weak limit `L` of `Zₙ`
  in `B_m(ℝ)` has the finite-dimensional laws `N(0, (φ(tⱼ) φ(tₗ) Γ(tⱼ, tₗ))_{j,l})`;
  **`isCenteredGaussianProcess_of_weakConv_weightedEmpProc`**: the coordinate process under `L` is
  centered Gaussian with kernel `weightedBridgeCov P φ` (only measurability of `φ` and the pointwise
  finiteness part of the Donsker property are used; tightness is not needed);
  `isCenteredGaussianProcess_map_val_of_weakConv_weightedEmpProc` (the same on `ℓ^∞(ℝ)`).
* **Uniqueness.** `eq_of_isCenteredGaussianProcess_weightedBridgeCov`: two tight laws on `B_m(ℝ)`
  with this Gaussian coordinate process are equal (van der Vaart and Wellner (2023), Lemma 1.5.3,
  p. 34, via `eq_of_isCenteredGaussianProcess_coord`, and injectivity of the image under the
  measurable embedding `B_m(ℝ) ⊆ ℓ^∞(ℝ)`); `eq_of_weakConv_weightedEmpProc`.
* **Existence.** **`exists_weakConv_weightedEmpProc_weightedBridge`**: under the Donsker property
  there is a tight law `W` on `B_m(ℝ)` with Gaussian coordinate process of kernel
  `weightedBridgeCov P φ`, `Zₙ ⇝ W`, and every weak limit of `Zₙ` is `W`. So `W` is the tight
  law on `B_m(ℝ)` whose finite-dimensional laws are those of `φ B_F` (it exists and is unique).
* **Brownian bridge representation.** `IsCenteredGaussianProcess.comp_cdfIcc` (`U ∘ F` is an
  `F`-Brownian bridge for a standard Brownian bridge `U` on `[0, 1]`),
  `IsCenteredGaussianProcess.weightedBridge` (`φ B` has kernel `weightedBridgeCov P φ`),
  `map_coordVec_eq_map_weightedCdfBridge`, `map_coordVec_eq_map_weightedStdBridge` and
  `exists_stdBridge_map_coordVec_eq`: the finite-dimensional laws of `W` are those of
  `t ↦ φ(t) B_F(t)` for every `F`-Brownian bridge `B_F`, and of `t ↦ φ(t) U(F(t))` for a standard
  Brownian bridge `U` with continuous paths, which exists.
* **Distortion risk measures.** With `ρ̇(h) = ∫ D(x, h(x)/φ(x)) dx` the derivative of
  `ρ_g = distortionOfCDF g` (so `ρ̇(φ B_F) = ∫ D(x, B_F(x)) dx`):
  `distortionOfCDF_empiricalCDF_weakConv_map_weightedBridge` (Lipschitz `g`, directional
  derivative), `distortionOfCDF_empiricalCDF_concave_weakConv_map_weightedBridge` (concave `g`,
  KSZ15, Theorem 2.7, p. 29), `distortionOfCDF_empiricalCDF_bootstrap_map_weightedBridge` (Efron's
  bootstrap in outer probability, BZ16, Corollary 4.2 (iii), pp. 1190–1191) and
  `distortionOfCDF_empiricalCDF_bootstrap_ae_map_weightedBridge` (almost surely, BZ18, Theorem 1,
  (5), p. 3): the limit is `W ∘ ρ̇⁻¹` for every tight `W` with the weighted bridge coordinate
  process. **`map_weightedBridge_distortionDeriv_eq_gaussianReal`**: for Lipschitz `g`
  differentiable at `F(x)` for a.e. `x` and `∫ y² dP < ∞`, `W ∘ ρ̇⁻¹ = N(0, σ_F²)`,
  `σ_F² = distortionAsymVar g F` (BZ18, p. 3), consistent with
  `distortionOfCDF_empiricalCDF_weakConv_asymVar`.
* **Non-degenerate examples**, every hypothesis verified:
  `avar_empiricalCDF_weightedBridge_unitUniform` (uniform law on `[0, 1]`, `φ(t) = (1 + |t|)²`,
  `AVaR_{1/2}`: `W ∘ ρ̇⁻¹ = N(0, 5/48)`, and `Var W(1/2) = 81/64`) and
  `concave_empiricalCDF_weightedBridge_negExpLaw` (law of `−E`, `E` standard exponential,
  `F(x) = e^{min(x, 0)}`, `φ(t) = e^{|t|/3}`, concave `g(u) = u^{3/4}` with unbounded derivative at
  `0`; the variance of the weighted bridge at `t = −1` is positive).

## Method

The marginals of `Zₙ` at `t₁, …, t_k` are those of the empirical process `𝔾ₙ` at
`f_{t₁}, …, f_{t_k}` (`coe_weightedEmpProc`), which converge to the centered normal law with the
covariance matrix of the `f_{tⱼ}` (multivariate central limit theorem,
`weakConv_coordVec_empProcLInfOf`); by the continuous mapping theorem they also converge to the
marginals of `L`, and weak limits are unique. The covariance of the indicators is computed in
`covariance_weightedIndicator`. Normal marginals with a positive semidefinite kernel give a
centered Gaussian coordinate process (`isCenteredGaussianProcess_coord_of_map_coordVec_eq`), which
is pulled back from `ℓ^∞(ℝ)` to `B_m(ℝ)` (`IsCenteredGaussianProcess.comp_of_map`). The distortion
corollaries replace the abstract limit `L` of each existing delta method or bootstrap theorem by
`W` through `eq_of_weakConv_weightedEmpProc`.

## Conventions and deviations

* The papers state the convergence in a weighted càdlàg space with a σ-field smaller than the
  Borel σ-field; here it is Hoffmann-Jørgensen convergence of `φ √n (𝔽ₙ − F)`
  in `B_m(ℝ)` with the sup norm, as in `Distortion/WeightedEmpiricalDF.lean`. The identification is
  proved, not cited: no literature result enters as a hypothesis.
* "Law of the weighted `F`-Brownian bridge" means a tight Borel law on `B_m(ℝ)` whose coordinate
  process is centered Gaussian with kernel `φ(s) φ(t) Γ(s, t)`; such a law is unique. Its
  relation to a given Brownian bridge is at the level of all finite-dimensional laws (the paths of
  `φ B_F` need not be measurable as a map into `B_m(ℝ)`, so no pathwise statement is made).
* The bridge kernel is written `F(s ∧ t) − F(s) F(t)`, which equals `F(s ∧ t)(1 − F(s ∨ t))`
  (`sub_mul_eq_cdfBridgeCov`).

## Not formalized

* A closed form of `W ∘ ρ̇⁻¹` for concave `g` with unbounded derivative (it is identified as the
  image of the weighted bridge law, not computed as a normal law), and for nonlinear directional
  derivatives in general (where the limit is not Gaussian); the two-point law with `AVaR_{1/2}`
  is computed in `Distortion/WeightedBrownianBridgeBootstrap.lean`
  (`avar_empiricalCDF_weightedBridge_twoPoint`).
* The variance of `W ∘ ρ̇⁻¹` computed directly from the kernel by Fubini under `W`; it is obtained
  instead from the uniqueness of weak limits and `distortionOfCDF_empiricalCDF_weakConv_asymVar`.
* The exchangeable and Bayesian bootstrap limits are restated in
  `Distortion/WeightedBrownianBridgeBootstrap.lean` (for `τ² ≠ 1` the almost sure limit is the
  image of `W` under `h ↦ √τ² h` followed by `ρ̇`).
* Dependent data (BZ16, Example 4.4, p. 1192), where the limit has a different kernel.
-/
namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-! ### Centred Gaussian processes under an image measure -/

section ImageMeasure

variable {T Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
  {g : Ω → Ω'} {Y : T → Ω' → ℝ} {K : T → T → ℝ}

/-- The finite-dimensional vector `(Y_t)_{t ∈ I}` is measurable for measurable coordinates. -/
theorem measurable_finsetRestrict_of_measurable (hY : ∀ t, Measurable (Y t)) (I : Finset T) :
    Measurable fun z : Ω' => I.restrict fun t => Y t z :=
  Measurable.of_eval fun i => hY i

/-- **Pulling back a centered Gaussian process along a measurable map.** If `(Y_t)` is a centered
Gaussian process with kernel `K` under the image measure `μ ∘ g⁻¹`, then `(Y_t ∘ g)` is a centered
Gaussian process with kernel `K` under `μ`. -/
theorem IsCenteredGaussianProcess.comp_of_map (hg : Measurable g) (hY : ∀ t, Measurable (Y t))
    (h : IsCenteredGaussianProcess Y K (μ.map g)) :
    IsCenteredGaussianProcess (fun t ω => Y t (g ω)) K μ where
  isGaussianProcess := ⟨fun I =>
    { aemeasurable := ((measurable_finsetRestrict_of_measurable hY I).comp hg).aemeasurable
      isGaussian_map := by
        have := (h.isGaussianProcess.hasGaussianLaw I).isGaussian_map
        rwa [Measure.map_map (measurable_finsetRestrict_of_measurable hY I) hg] at this }⟩
  integral_eq_zero t := by
    have := h.integral_eq_zero t
    rwa [integral_map hg.aemeasurable (hY t).aestronglyMeasurable] at this
  covariance_eq s t := by
    have := h.covariance_eq s t
    rwa [covariance_map (hY s).aestronglyMeasurable (hY t).aestronglyMeasurable
      hg.aemeasurable] at this

/-- **Pushing a centered Gaussian process forward**: the converse of
`IsCenteredGaussianProcess.comp_of_map`. -/
theorem IsCenteredGaussianProcess.map_of_comp (hg : Measurable g) (hY : ∀ t, Measurable (Y t))
    (h : IsCenteredGaussianProcess (fun t ω => Y t (g ω)) K μ) :
    IsCenteredGaussianProcess Y K (μ.map g) where
  isGaussianProcess := ⟨fun I =>
    { aemeasurable := (measurable_finsetRestrict_of_measurable hY I).aemeasurable
      isGaussian_map := by
        have := (h.isGaussianProcess.hasGaussianLaw I).isGaussian_map
        rw [Measure.map_map (measurable_finsetRestrict_of_measurable hY I) hg]
        exact this }⟩
  integral_eq_zero t := by
    rw [integral_map hg.aemeasurable (hY t).aestronglyMeasurable]
    exact h.integral_eq_zero t
  covariance_eq s t := by
    rw [covariance_map (hY s).aestronglyMeasurable (hY t).aestronglyMeasurable hg.aemeasurable]
    exact h.covariance_eq s t

end ImageMeasure

/-! ### The weighted `F`-Brownian bridge kernel -/

section Kernel

/-- **The covariance kernel of the weighted `F`-Brownian bridge** `t ↦ φ(t) B_F(t)`:
`φ(s) φ(t) Γ(s, t)` with `Γ(s, t) = F(s ∧ t)(1 − F(s ∨ t)) = F(s ∧ t) − F(s) F(t)`
(`cdfBridgeCov`), `F` the distribution function of `P`. -/
noncomputable def weightedBridgeCov (P : Measure ℝ) (φ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  φ s * φ t * cdfBridgeCov (cdf P) s t

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- `|1_{x ≤ t} − 1_{0 ≤ t}| ≤ 1`. -/
theorem abs_indicator_Iic_sub_indicator_Ici_le (t x : ℝ) :
    |(Iic t).indicator (fun _ => (1 : ℝ)) x - (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t|
      ≤ 1 := by
  by_cases h1 : x ≤ t <;> by_cases h2 : 0 ≤ t <;> simp [indicator, h1, h2]

/-- Each weighted half-line indicator `f_t` is bounded by `|φ(t)|`, hence in `L₂(P)`. -/
theorem memLp_weightedIndicator (φ : ℝ → ℝ) (t : ℝ) : MemLp (weightedIndicator φ t) 2 P := by
  refine MemLp.of_bound (measurable_weightedIndicator φ t).aestronglyMeasurable |φ t|
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, weightedIndicator, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_indicator_Iic_sub_indicator_Ici_le t x)

/-- **The covariance of the weighted half-line indicators**:
`cov_P(f_s, f_t) = φ(s) φ(t) (F(s ∧ t) − F(s) F(t))`. -/
theorem covariance_weightedIndicator (φ : ℝ → ℝ) (s t : ℝ) :
    cov[weightedIndicator φ s, weightedIndicator φ t; P] = weightedBridgeCov P φ s t := by
  have hi : ∀ u : ℝ, Integrable ((Iic u).indicator fun _ => (1 : ℝ)) P := fun u =>
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have e : ∀ u, weightedIndicator φ u = fun x => φ u * ((Iic u).indicator (fun _ => (1 : ℝ)) x -
      (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) u) := fun u => rfl
  rw [e, e, covariance_const_mul_left, covariance_const_mul_right,
    covariance_sub_const_left (hi s), covariance_sub_const_right (hi t)]
  have h := covariance_iicFn P s t
  have hs : ((iicFn s : iicIndicatorClass) : ℝ → ℝ) = (Iic s).indicator fun _ => (1 : ℝ) := rfl
  have ht : ((iicFn t : iicIndicatorClass) : ℝ → ℝ) = (Iic t).indicator fun _ => (1 : ℝ) := rfl
  rw [hs, ht] at h
  rw [h, sub_mul_eq_cdfBridgeCov, weightedBridgeCov]
  ring

/-- The weighted bridge kernel is positive semidefinite (it is a covariance kernel). -/
theorem posSemidef_weightedBridgeCov (φ : ℝ → ℝ) {k : ℕ} (c : Fin k → ℝ) :
    (Matrix.of fun j l => weightedBridgeCov P φ (c j) (c l)).PosSemidef := by
  have h := posSemidef_of_covariance (P := P) (f := weightedIndicator φ)
    (memLp_weightedIndicator P φ) c
  simpa only [covariance_weightedIndicator] using h

end Kernel


/-! ### Identification of the weak limit -/

section Identification

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- The weighted half-line indicators are measurable members of the class. -/
theorem measurable_of_mem_weightedIndicatorClass {φ : ℝ → ℝ} :
    ∀ f ∈ weightedIndicatorClass φ, Measurable f := by
  rintro _ ⟨t, rfl⟩
  exact measurable_weightedIndicator φ t

theorem memLp_of_mem_weightedIndicatorClass {φ : ℝ → ℝ} :
    ∀ f ∈ weightedIndicatorClass φ, MemLp f 2 P := by
  rintro _ ⟨t, rfl⟩
  exact memLp_weightedIndicator P φ t

/-- **The finite-dimensional laws of the limit.** If the weighted empirical process
`Zₙ = φ √n (𝔽ₙ − F)` converges weakly in `B_m(ℝ)` to a Borel probability law `L`, then for all
`t₁, …, t_k` the law of `(z(t₁), …, z(t_k))` under `L` is the centered normal law with covariance
matrix `(φ(tⱼ) φ(tₗ) (F(tⱼ ∧ tₗ) − F(tⱼ) F(tₗ)))_{j,l}`. Only measurability of `φ` and the pointwise
finiteness `sup_t |f_t(x) − P f_t| < ∞` (part of the Donsker property) are used. -/
theorem map_coordVec_eq_of_weakConv_weightedEmpProc {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hB : IsPointwiseCenteredBounded P (weightedIndicatorClass φ))
    {L : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L)
    {k : ℕ} (c : Fin k → ℝ) :
    (L.map Subtype.val).map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => weightedBridgeCov P φ (c j) (c l)) := by
  have h1 := (hL.map continuous_subtypeVal).map (continuous_coordVec c)
  have h2 := weakConv_coordVec_empProcLInfOf hB measurable_of_mem_weightedIndicatorClass
    (memLp_of_mem_weightedIndicatorClass P) (fun j => weightedIndicatorFn φ (c j))
  have heq : (fun n ω => coordVec (fun j => weightedIndicatorFn φ (c j))
      (empProcLInfOf P hB (fun i : Fin n => canonSample i ω))) =
      fun n ω => coordVec c ((weightedEmpProc P φ n ω : BoundedMeasurable ℝ) : LInf ℝ) := by
    funext n ω
    rw [coe_weightedEmpProc P hφ hB]
    rfl
  rw [heq] at h2
  have hcov : empiricalCovMatrix (canonLaw P) canonSample
      (fun j => ((weightedIndicatorFn φ (c j) : weightedIndicatorClass φ) : ℝ → ℝ)) =
      Matrix.of fun j l => weightedBridgeCov P φ (c j) (c l) := by
    ext j l
    simp only [empiricalCovMatrix, Matrix.of_apply]
    have hm := (measurable_canonSample (𝒳 := ℝ) 0).aemeasurable (μ := canonLaw P)
    show cov[weightedIndicator φ (c j) ∘ canonSample 0, weightedIndicator φ (c l) ∘ canonSample 0;
      canonLaw P] = _
    rw [← covariance_map (measurable_weightedIndicator φ (c j)).aestronglyMeasurable
      (measurable_weightedIndicator φ (c l)).aestronglyMeasurable hm, map_canonSample]
    exact covariance_weightedIndicator P φ (c j) (c l)
  rw [hcov] at h2
  exact h1.unique h2

/-- **Identification of the weak limit as the weighted `F`-Brownian bridge (process form).**
If `Zₙ = φ √n (𝔽ₙ − F) ⇝ L` in `B_m(ℝ)` (for measurable `φ` and the pointwise finiteness part of
the Donsker property), then under `L` the coordinate process `t ↦ z(t)` is a centered Gaussian
process with covariance `φ(s) φ(t) (F(s ∧ t) − F(s) F(t))` (`weightedBridgeCov`), i.e. `L` is a
law whose finite-dimensional laws are those of `φ B_F`, `B_F` an `F`-Brownian bridge. In the
papers' formulation: `√n (𝔽ₙ − F) ⇝ B_F` in the weighted sup norm `‖v‖_φ = ‖v φ‖_∞`. -/
theorem isCenteredGaussianProcess_of_weakConv_weightedEmpProc {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hB : IsPointwiseCenteredBounded P (weightedIndicatorClass φ))
    {L : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L) :
    IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) L := by
  have h := isCenteredGaussianProcess_coord_of_map_coordVec_eq
    (fun _ c => posSemidef_weightedBridgeCov P φ c)
    (fun _ c => map_coordVec_eq_of_weakConv_weightedEmpProc P hφ hB hL c)
  exact h.comp_of_map measurable_subtypeVal fun t => (continuous_apply_linf t).measurable

/-- The same identification on `ℓ^∞(ℝ)`: under the image `L ∘ ι⁻¹` of `L` by the inclusion
`ι : B_m(ℝ) → ℓ^∞(ℝ)`, the coordinate process is centered Gaussian with kernel
`weightedBridgeCov P φ`. -/
theorem isCenteredGaussianProcess_map_val_of_weakConv_weightedEmpProc {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hB : IsPointwiseCenteredBounded P (weightedIndicatorClass φ))
    {L : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L) :
    IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t) (weightedBridgeCov P φ)
      (L.map Subtype.val) :=
  isCenteredGaussianProcess_coord_of_map_coordVec_eq
    (fun _ c => posSemidef_weightedBridgeCov P φ c)
    (fun _ c => map_coordVec_eq_of_weakConv_weightedEmpProc P hφ hB hL c)

/-- Tightness in the complement form passes to the image under the inclusion into `ℓ^∞(ℝ)`. -/
theorem isTight_map_val_of_compl {L : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure L]
    (hLt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ℝ), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ L.map Subtype.val K := by
  refine isTight_map_of_continuous (fun ε hε => ?_) continuous_subtypeVal
  obtain ⟨C, hC, hLC⟩ := hLt ε hε
  exact ⟨C, hC, ofReal_one_sub_le_of_compl_le L hC.isClosed.measurableSet hε.le hLC⟩

omit [IsProbabilityMeasure P] in
/-- **Uniqueness of the weighted bridge law on `B_m(ℝ)`** (van der Vaart and Wellner (2023),
Lemma 1.5.3, p. 34): two tight Borel probability laws on `B_m(ℝ)` under which the coordinate
process is centered Gaussian with kernel `weightedBridgeCov P φ` are equal. The finite-dimensional
laws determine a tight law. -/
theorem eq_of_isCenteredGaussianProcess_weightedBridgeCov {φ : ℝ → ℝ}
    {W₁ W₂ : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure W₁] [IsProbabilityMeasure W₂]
    (ht₁ : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W₁ Cᶜ ≤ ENNReal.ofReal η)
    (ht₂ : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W₂ Cᶜ ≤ ENNReal.ofReal η)
    (h₁ : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W₁)
    (h₂ : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W₂) :
    W₁ = W₂ := by
  have hY : ∀ t, Measurable fun z : LInf ℝ => z t := fun t => (continuous_apply_linf t).measurable
  have e := eq_of_isCenteredGaussianProcess_coord
    (h₁.map_of_comp (Y := fun t (z : LInf ℝ) => z t) measurable_subtypeVal hY)
    (h₂.map_of_comp (Y := fun t (z : LInf ℝ) => z t) measurable_subtypeVal hY)
    (isTight_map_val_of_compl ht₁) (isTight_map_val_of_compl ht₂)
  have hE : MeasurableEmbedding (Subtype.val : BoundedMeasurable ℝ → LInf ℝ) :=
    MeasurableEmbedding.subtypeVal isClosed_boundedMeasurableSubmodule.measurableSet
  rw [← hE.comap_map W₁, ← hE.comap_map W₂, e]

/-- **Uniqueness, statement for the limit**: if `Zₙ ⇝ L` with `L` tight and `W` is any tight
Borel probability law on `B_m(ℝ)` whose coordinate process is centered Gaussian with kernel
`weightedBridgeCov P φ`, then `L = W`. -/
theorem eq_of_weakConv_weightedEmpProc {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hB : IsPointwiseCenteredBounded P (weightedIndicatorClass φ))
    {L : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure L]
    (hLt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η)
    (hL : WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L)
    {W : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure W]
    (hWt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η)
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W) :
    L = W :=
  eq_of_isCenteredGaussianProcess_weightedBridgeCov P hLt hWt
    (isCenteredGaussianProcess_of_weakConv_weightedEmpProc P hφ hB hL) hW

/-- **The weighted Donsker theorem with the limit identified** (KSZ15, Example 3.3, p. 32, and
BZ16, Example 4.3, p. 1192, citing Shorack and Wellner (1986), Theorem 6.2.1, and BZ18,
Example A1, pp. 24–25, via BZ16, §5.1; `Γ` on p. 3): if `φ` is measurable and
`weightedIndicatorClass φ` is `P`-Donsker, there is a tight Borel probability law `W` on
`B_m(ℝ)` whose finite-dimensional laws are those of the weighted `F`-Brownian bridge `φ B_F`
(coordinate process centered Gaussian with covariance
`φ(s) φ(t) (F(s ∧ t) − F(s) F(t))`), with `Zₙ = φ √n (𝔽ₙ − F) ⇝ W`; and every weak limit of
`Zₙ` in `B_m(ℝ)` equals `W`. -/
theorem exists_weakConv_weightedEmpProc_weightedBridge {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hDon : IsDonsker P (weightedIndicatorClass φ)) :
    ∃ W : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure W ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η) ∧
      IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
        (weightedBridgeCov P φ) W ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop W ∧
      ∀ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L →
        WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L → L = W := by
  obtain ⟨W, hW, hWt, hconv⟩ := exists_weakConv_weightedEmpProc P hφ hDon
  refine ⟨W, hW, hWt, isCenteredGaussianProcess_of_weakConv_weightedEmpProc P hφ hDon.1 hconv,
    hconv, fun L hL hLc => hLc.unique hconv⟩

end Identification

/-! ### Representation through Brownian bridges -/

section Representation

variable (P : Measure ℝ) [IsProbabilityMeasure P] {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}

/-- `F(t) ∈ [0, 1]` as an element of `Icc 0 1`. -/
noncomputable def cdfIcc (t : ℝ) : Icc (0 : ℝ) 1 := ⟨cdf P t, cdf_nonneg P t, cdf_le_one P t⟩

omit [IsProbabilityMeasure P] in
/-- **`U ∘ F` is an `F`-Brownian bridge**: if `U` is a standard Brownian bridge on `[0, 1]`
(centered Gaussian with covariance `u ∧ v − u v`), then `t ↦ U(F(t))` is centered Gaussian with
covariance `F(s ∧ t) − F(s) F(t)`. -/
theorem IsCenteredGaussianProcess.comp_cdfIcc {U : Icc (0 : ℝ) 1 → Ω → ℝ}
    (hU : IsCenteredGaussianProcess U (fun u v => min (u : ℝ) v - u * v) Q) :
    IsCenteredGaussianProcess (fun t => U (cdfIcc P t))
      (fun s t => cdf P (min s t) - cdf P s * cdf P t) Q where
  isGaussianProcess := hU.isGaussianProcess.comp_right (cdfIcc P)
  integral_eq_zero t := hU.integral_eq_zero _
  covariance_eq s t := by
    rw [hU.covariance_eq]
    simp only [cdfIcc]
    rw [(monotone_cdf P).map_min]

omit [IsProbabilityMeasure P] in
/-- **The weighted `F`-Brownian bridge**: if `B` is an `F`-Brownian bridge (centered Gaussian with
covariance `F(s ∧ t) − F(s) F(t)`), then `t ↦ φ(t) B(t)` is centered Gaussian with kernel
`weightedBridgeCov P φ`. -/
theorem IsCenteredGaussianProcess.weightedBridge {B : ℝ → Ω → ℝ}
    (hB : IsCenteredGaussianProcess B (fun s t => cdf P (min s t) - cdf P s * cdf P t) Q)
    (φ : ℝ → ℝ) :
    IsCenteredGaussianProcess (fun t ω => φ t * B t ω) (weightedBridgeCov P φ) Q where
  isGaussianProcess := hB.isGaussianProcess.smul φ
  integral_eq_zero t := by
    show ∫ ω, φ t * B t ω ∂Q = 0
    rw [integral_const_mul, hB.integral_eq_zero t, mul_zero]
  covariance_eq s t := by
    show cov[fun ω => φ s * B s ω, fun ω => φ t * B t ω; Q] = _
    rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eq,
      sub_mul_eq_cdfBridgeCov, weightedBridgeCov]
    ring

omit [IsProbabilityMeasure P] in
/-- **The finite-dimensional laws of the limit are those of `φ B_F`**: if the coordinate process
under `W` is centered Gaussian with kernel `weightedBridgeCov P φ` (for instance any weak limit of
`Zₙ`, `isCenteredGaussianProcess_of_weakConv_weightedEmpProc`) and `B` is any `F`-Brownian bridge,
then `(z(t₁), …, z(t_k))` under `W` has the law of `(φ(t₁) B(t₁), …, φ(t_k) B(t_k))`. -/
theorem map_coordVec_eq_map_weightedCdfBridge {φ : ℝ → ℝ}
    {W : Measure (BoundedMeasurable ℝ)}
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W)
    {B : ℝ → Ω → ℝ}
    (hB : IsCenteredGaussianProcess B (fun s t => cdf P (min s t) - cdf P s * cdf P t) Q)
    {k : ℕ} (c : Fin k → ℝ) :
    W.map (fun h => (WithLp.toLp 2 fun j => boundedMeasurableEval ℝ h (c j) :
        EuclideanSpace ℝ (Fin k))) =
      Q.map fun ω => (WithLp.toLp 2 fun j => φ (c j) * B (c j) ω : EuclideanSpace ℝ (Fin k)) :=
  (hW.map_toLp_eq c).trans ((hB.weightedBridge P φ).map_toLp_eq c).symm

omit [IsProbabilityMeasure P] in
/-- The same with `B = U ∘ F` for a standard Brownian bridge `U` on `[0, 1]`:
`(z(t₁), …, z(t_k))` under `W` has the law of `(φ(tⱼ) U(F(tⱼ)))_j`. -/
theorem map_coordVec_eq_map_weightedStdBridge {φ : ℝ → ℝ}
    {W : Measure (BoundedMeasurable ℝ)}
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W)
    {U : Icc (0 : ℝ) 1 → Ω → ℝ}
    (hU : IsCenteredGaussianProcess U (fun u v => min (u : ℝ) v - u * v) Q)
    {k : ℕ} (c : Fin k → ℝ) :
    W.map (fun h => (WithLp.toLp 2 fun j => boundedMeasurableEval ℝ h (c j) :
        EuclideanSpace ℝ (Fin k))) =
      Q.map fun ω => (WithLp.toLp 2 fun j => φ (c j) * U (cdfIcc P (c j)) ω :
        EuclideanSpace ℝ (Fin k)) :=
  map_coordVec_eq_map_weightedCdfBridge P hW (hU.comp_cdfIcc P) c

omit [IsProbabilityMeasure P] in
/-- **A standard Brownian bridge exists and represents the limit**: there is a probability space
carrying a standard Brownian bridge `U` on `[0, 1]` with continuous paths, and for every law `W`
on `B_m(ℝ)` whose coordinate process is centered Gaussian with kernel `weightedBridgeCov P φ`, the
finite-dimensional laws of `W` are those of `t ↦ φ(t) U(F(t))`. -/
theorem exists_stdBridge_map_coordVec_eq {φ : ℝ → ℝ} :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (U : Icc (0 : ℝ) 1 → Ω → ℝ),
      IsProbabilityMeasure Q ∧ (∀ u, Measurable (U u)) ∧ (∀ ω, Continuous fun u => U u ω) ∧
      ∀ W : Measure (BoundedMeasurable ℝ),
        IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
          (weightedBridgeCov P φ) W →
        ∀ {k : ℕ} (c : Fin k → ℝ),
          W.map (fun h => (WithLp.toLp 2 fun j => boundedMeasurableEval ℝ h (c j) :
            EuclideanSpace ℝ (Fin k))) =
          Q.map fun ω => (WithLp.toLp 2 fun j => φ (c j) * U (cdfIcc P (c j)) ω :
            EuclideanSpace ℝ (Fin k)) := by
  obtain ⟨Ω, _, Q, U, hQ, hUm, hUc, hU⟩ := exists_isCenteredGaussianProcess_brownianBridge
  exact ⟨Ω, inferInstance, Q, U, hQ, hUm, hUc, fun W hW k c =>
    map_coordVec_eq_map_weightedStdBridge P hW hU c⟩

end Representation

/-! ### Distortion risk measures: the limits as images of the weighted bridge law -/

section Distortion

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **The delta-method limit as the image of the weighted bridge law** (Lipschitz `g`, directional
derivative `D`): under the hypotheses of `distortionOfCDF_empiricalCDF_deltaMethod`, for every
tight law `W` on `B_m(ℝ)` whose coordinate process is centered Gaussian with kernel
`weightedBridgeCov P φ` (the law of `φ B_F`),
`√n (ρ_g(𝔽ₙ) − ρ_g(F)) ⇝ W ∘ ρ̇⁻¹`, `ρ̇(h) = ∫ D(x, h(x)/φ(x)) dx`; informally (in law), the
limit is `ρ̇_F(B_F) = ∫ D(x, B_F(x)) dx`. -/
theorem distortionOfCDF_empiricalCDF_weakConv_map_weightedBridge {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ0 : ∀ t, 0 < φ t) (hDon : IsDonsker P (weightedIndicatorClass φ))
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {D : ℝ → ℝ → ℝ}
    (hD : ∀ᵐ x, ∀ v, Tendsto (fun s => s⁻¹ * (g (cdf P x + s * v) - g (cdf P x))) (𝓝[>] 0)
      (𝓝 (D x v)))
    {W : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure W]
    (hWt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η)
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W) :
    WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
      (W.map fun h => ∫ x, D x ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) := by
  obtain ⟨L, hL, hLt, hconv, -, hstat⟩ :=
    distortionOfCDF_empiricalCDF_deltaMethod P hφ hφ0 hDon hg hw hF hD
  rwa [eq_of_weakConv_weightedEmpProc P hφ hDon.1 hLt hconv hWt hW] at hstat

/-- **The image of the weighted bridge law under the linear derivative is `N(0, σ_F²)`**: for a
Lipschitz `g` differentiable at `F(x)` for a.e. `x`, `∫ y² dP < ∞`, and the hypotheses of the
delta method, `W ∘ ρ̇⁻¹ = N(0, σ_F²)` with `ρ̇(h) = ∫ g′(F(x)) h(x)/φ(x) dx` and
`σ_F² = ∫∫ g′(F(x₀)) Γ(x₀, x₁) g′(F(x₁)) dx₁ dx₀` (`distortionAsymVar`, BZ18, p. 3); informally, the
law of `∫ g′(F(x)) B_F(x) dx` is `N(0, σ_F²)`. Proof: both are limits of
`√n (ρ_g(𝔽ₙ) − ρ_g(F))` (`distortionOfCDF_empiricalCDF_weakConv_map_weightedBridge`,
`distortionOfCDF_empiricalCDF_weakConv_asymVar`), and weak limits are unique. -/
theorem map_weightedBridge_distortionDeriv_eq_gaussianReal {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ t, 0 < φ t) (hDon : IsDonsker P (weightedIndicatorClass φ)) {g : ℝ → ℝ}
    {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (hd : ∀ᵐ x, DifferentiableAt ℝ g (cdf P x)) (hX2 : MemLp id 2 P)
    {W : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure W]
    (hWt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η)
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W) :
    W.map (fun h => ∫ x, deriv g (cdf P x) * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) =
      gaussianReal 0 (distortionAsymVar g (cdf P)).toNNReal := by
  have hD : ∀ᵐ x, ∀ v, Tendsto (fun s => s⁻¹ * (g (cdf P x + s * v) - g (cdf P x))) (𝓝[>] 0)
      (𝓝 (deriv g (cdf P x) * v)) := hd.mono fun x hx v =>
    (tendsto_distortion_quot_of_hasDerivAt hx.hasDerivAt v).mono_left
      (nhdsWithin_mono _ fun s (hs : 0 < s) => hs.ne')
  exact (distortionOfCDF_empiricalCDF_weakConv_map_weightedBridge P hφ hφ0 hDon hg hw hF hD
    hWt hW).unique
    (distortionOfCDF_empiricalCDF_weakConv_asymVar P hφ hφ0 hDon hg hw hF hd hX2)

/-- **The concave delta-method limit as the image of the weighted bridge law** (KSZ15,
Theorem 2.7, p. 29, with Theorem 3.1, p. 31): under the hypotheses of
`distortionOfCDF_empiricalCDF_concave_deltaMethod`, `√n (ρ_g(𝔽ₙ) − ρ_g(F)) ⇝ W ∘ ρ̇⁻¹`,
`ρ̇(h) = ∫ d(x) h(x)/φ(x) dx`, for the weighted bridge law `W`; informally (in law), the limit
is `∫ g′(F(x)) B_F(x) dx`. -/
theorem distortionOfCDF_empiricalCDF_concave_weakConv_map_weightedBridge {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ0 : ∀ t, 0 < φ t) (hDon : IsDonsker P (weightedIndicatorClass φ))
    {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hFpos : ∀ᵐ x, cdf P x ≠ 0)
    (hint : Integrable fun x => |(φ x)⁻¹| * distortionSlope g γ (cdf P x)) {d : ℝ → ℝ}
    (hd : ∀ᵐ x, HasDerivWithinAt g (d x) (Icc 0 1) (cdf P x))
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {W : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure W]
    (hWt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η)
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W) :
    WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
      (W.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) := by
  obtain ⟨L, hL, hLt, hconv, -, hstat⟩ := distortionOfCDF_empiricalCDF_concave_deltaMethod P hφ
    hφ0 hDon hg hm hγ0 hγ1 hFpos hint hd hF
  rwa [eq_of_weakConv_weightedEmpProc P hφ hDon.1 hLt hconv hWt hW] at hstat

/-- **Efron's bootstrap with the limit identified** (BZ16, Corollary 4.2 (iii), pp. 1190–1191,
with Example 4.3, p. 1192; BZ18, Theorem 1, p. 3, states the bootstrap for AVaR and almost
surely; here in outer probability for Lipschitz `g`): under the hypotheses of
`distortionOfCDF_empiricalCDF_bootstrap`, for the weighted bridge law `W`, both
`√n (ρ_g(𝔽ₙ) − ρ_g(F))` and, conditionally on the data in outer probability (bounded-Lipschitz
distance), `√n (ρ_g(𝔽*ₙ) − ρ_g(𝔽ₙ))` converge to `W ∘ ρ̇⁻¹`, `ρ̇(h) = ∫ d(x) h(x)/φ(x) dx`. -/
theorem distortionOfCDF_empiricalCDF_bootstrap_map_weightedBridge {φ : ℝ → ℝ}
    (hφ0 : ∀ t, 0 < φ t) (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {d : ℝ → ℝ} (hd : ∀ᵐ x, HasDerivAt g (d x) (cdf P x))
    {W : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure W]
    (hWt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η)
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W) :
    WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
        (W.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        dBL (unifLaw fun I : Fin n → Fin n => Real.sqrt n *
          (distortionOfCDF g (bootEmpiricalCDF n ω I) - distortionOfCDF g (empiricalCDF n ω)))
          (W.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x))}) atTop (𝓝 0) := by
  have hφ := measurable_of_continuousWithinAt_Ioi hφr
  have hB := (isDonsker_weightedIndicatorClass P (fun t => (hφ0 t).le) hφr hGm hG2 hG).1
  obtain ⟨L, hL, hLt, hconv, hstat, hboot⟩ :=
    distortionOfCDF_empiricalCDF_bootstrap P hφ0 hφr hGm hG2 hG hg hw hF hd
  rw [eq_of_weakConv_weightedEmpProc P hφ hB hLt hconv hWt hW] at hstat hboot
  exact ⟨hstat, hboot⟩

/-- **Efron's bootstrap almost surely with the limit identified** (BZ18, Theorem 1, (5), p. 3,
scheme S1, there for AVaR; here for Lipschitz `g` strictly differentiable at `F(x)` for a.e.
`x`): under the hypotheses of `distortionOfCDF_empiricalCDF_bootstrap_ae`, for
`P^ℕ`-a.e. data sequence the conditional law of `√n (ρ_g(𝔽*ₙ) − ρ_g(𝔽ₙ))` converges to
`W ∘ ρ̇⁻¹` for the weighted bridge law `W`. -/
theorem distortionOfCDF_empiricalCDF_bootstrap_ae_map_weightedBridge {φ : ℝ → ℝ}
    (hφ0 : ∀ t, 0 < φ t) (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {d : ℝ → ℝ} (hd : ∀ᵐ x, HasStrictDerivAt g (d x) (cdf P x))
    {W : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure W]
    (hWt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η)
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W) :
    ∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ => dBL (unifLaw fun I : Fin n → Fin n =>
      Real.sqrt n * (distortionOfCDF g (bootEmpiricalCDF n ω I) -
        distortionOfCDF g (empiricalCDF n ω)))
      (W.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x))) atTop (𝓝 0) := by
  have hφ := measurable_of_continuousWithinAt_Ioi hφr
  have hB := (isDonsker_weightedIndicatorClass P (fun t => (hφ0 t).le) hφr hGm hG2 hG).1
  obtain ⟨L, hL, hLt, hconv, hae⟩ :=
    distortionOfCDF_empiricalCDF_bootstrap_ae P hφ0 hφr hGm hG2 hG hg hw hF hd
  rwa [eq_of_weakConv_weightedEmpProc P hφ hB hLt hconv hWt hW] at hae

end Distortion

/-! ### Non-degenerate examples -/

section Examples

/-- For the uniform law on `[0, 1]` and `φ(t) = (1 + |t|)²`, the weighted bridge has variance
`φ(1/2)² F(1/2)(1 − F(1/2)) = 81/64` at `t = 1/2`. -/
theorem weightedBridgeCov_unitUniform_half :
    weightedBridgeCov unitUniform (fun t : ℝ => (1 + |t|) ^ 2) (1 / 2) (1 / 2) = 81 / 64 := by
  simp only [weightedBridgeCov, cdfBridgeCov, min_self, max_self, cdf_unitUniform, uniformCDF]
  norm_num [abs_of_pos]

/-- **Uniform example**: for `P` the uniform law on `[0, 1]` and `φ(t) = (1 + |t|)²`, every
hypothesis is verified, and there is a tight law `W` on `B_m(ℝ)` (the weighted bridge law,
non-degenerate: variance `81/64` at `t = 1/2`) with `Zₙ ⇝ W`, and for `AVaR_{1/2}`
(`g = avarDistortion (1/2)`) the limit of `√n (ρ_g(𝔽ₙ) − ρ_g(F))` is the image
`W ∘ ρ̇⁻¹`, `ρ̇(h) = ∫ g′(F(x)) h(x)/φ(x) dx`, which equals `N(0, 5/48)`. -/
theorem avar_empiricalCDF_weightedBridge_unitUniform :
    ∃ W : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure W ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η) ∧
      IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
        (weightedBridgeCov unitUniform fun t : ℝ => (1 + |t|) ^ 2) W ∧
      WeakConv (fun _ : ℕ => canonLaw unitUniform)
        (weightedEmpProc unitUniform fun t : ℝ => (1 + |t|) ^ 2) atTop W ∧
      WeakConv (fun _ : ℕ => canonLaw unitUniform) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion (1 / 2)) (cdf unitUniform))) atTop
        (W.map fun h => ∫ x, deriv (avarDistortion (1 / 2)) (cdf unitUniform x) *
          (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      W.map (fun h => ∫ x, deriv (avarDistortion (1 / 2)) (cdf unitUniform x) *
          (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x)) =
        gaussianReal 0 (5 / 48 : ℝ).toNNReal ∧
      weightedBridgeCov unitUniform (fun t : ℝ => (1 + |t|) ^ 2) (1 / 2) (1 / 2) = 81 / 64 := by
  obtain ⟨hφc, hpos, hanti, hmono, hw⟩ := polySqWeight_props
  obtain ⟨hF, hFp⟩ := unitUniform_avar_data
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hG := abs_weightedIndicator_le (fun t => (hpos t).le) hanti hmono
  have hDon := isDonsker_weightedIndicatorClass unitUniform (fun t => (hpos t).le)
    (fun _ => hφc.continuousWithinAt) hφc.measurable memLp_polySqWeight_unitUniform hG
  obtain ⟨W, hW, hWt, hWG, hconv, -⟩ :=
    exists_weakConv_weightedEmpProc_weightedBridge unitUniform hφc.measurable hDon
  have hae := measure_eq_zero_iff_ae_notMem.1 hFp
  have hd : ∀ᵐ x, DifferentiableAt ℝ (avarDistortion (1 / 2)) (cdf unitUniform x) :=
    hae.mono fun _ hx => (hasDerivAt_avarDistortion hp hx).differentiableAt
  have hD : ∀ᵐ x, ∀ v, Tendsto (fun s => s⁻¹ * (avarDistortion (1 / 2) (cdf unitUniform x + s * v)
      - avarDistortion (1 / 2) (cdf unitUniform x))) (𝓝[>] 0)
      (𝓝 (deriv (avarDistortion (1 / 2)) (cdf unitUniform x) * v)) := hd.mono fun x hx v =>
    (tendsto_distortion_quot_of_hasDerivAt hx.hasDerivAt v).mono_left
      (nhdsWithin_mono _ fun s (hs : 0 < s) => hs.ne')
  have hX2 : MemLp id 2 unitUniform := by
    refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
    unfold unitUniform
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_le, id]
    exact ⟨by linarith [hx.1], hx.2⟩
  have h1 := distortionOfCDF_empiricalCDF_weakConv_map_weightedBridge unitUniform hφc.measurable
    hpos hDon (lipschitzWith_avarDistortion hp) hw hF hD hWt hWG
  have h2 := map_weightedBridge_distortionDeriv_eq_gaussianReal unitUniform hφc.measurable hpos
    hDon (lipschitzWith_avarDistortion hp) hw hF hd hX2 hWt hWG
  rw [distortionAsymVar_avar_unitUniform] at h2
  exact ⟨W, hW, hWt, hWG, hconv, h1, h2, weightedBridgeCov_unitUniform_half⟩

/-- For the law of `−E` (`E` standard exponential, `F(x) = e^{min(x, 0)}`) and
`φ(t) = e^{|t|/3}`, the weighted bridge has positive variance at `t = −1`. -/
theorem weightedBridgeCov_negExpLaw_pos :
    0 < weightedBridgeCov negExpLaw (fun t : ℝ => Real.exp (|t| / 3)) (-1) (-1) := by
  simp only [weightedBridgeCov, cdfBridgeCov, min_self, max_self, cdf_negExpLaw]
  have h1 : Real.exp (min (-1) 0) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  have h2 : 0 < 1 - Real.exp (min (-1 : ℝ) 0) := by linarith
  positivity

/-- **Non-uniform example with a concave distortion**: for `P` the law of `−E` (`E` standard
exponential), `φ(t) = e^{|t|/3}` and `g(u) = u^{3/4}` (derivative unbounded at `0`), every
hypothesis is verified; there is a tight law `W` on `B_m(ℝ)` (the weighted bridge law,
non-degenerate at `t = −1`) with `Zₙ ⇝ W`, and `√n (ρ_g(𝔽ₙ) − ρ_g(F)) ⇝ W ∘ ρ̇⁻¹`,
`ρ̇(h) = ∫ (3/4) F(x)^{−1/4} h(x)/φ(x) dx`; informally (in law), the limit is
`∫ (3/4) F(x)^{−1/4} B_F(x) dx`. -/
theorem concave_empiricalCDF_weightedBridge_negExpLaw :
    ∃ W : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure W ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η) ∧
      IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
        (weightedBridgeCov negExpLaw fun t : ℝ => Real.exp (|t| / 3)) W ∧
      WeakConv (fun _ : ℕ => canonLaw negExpLaw)
        (weightedEmpProc negExpLaw fun t : ℝ => Real.exp (|t| / 3)) atTop W ∧
      WeakConv (fun _ : ℕ => canonLaw negExpLaw) (fun n ω => Real.sqrt n *
        (distortionOfCDF (fun u => u ^ (3 / 4 : ℝ)) (empiricalCDF n ω) -
          distortionOfCDF (fun u => u ^ (3 / 4 : ℝ)) (cdf negExpLaw))) atTop
        (W.map fun h => ∫ x, (3 / 4 * cdf negExpLaw x ^ (3 / 4 - 1 : ℝ)) *
          ((Real.exp (|x| / 3))⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      0 < weightedBridgeCov negExpLaw (fun t : ℝ => Real.exp (|t| / 3)) (-1) (-1) := by
  obtain ⟨hφc, hφpos, hanti, hmono, -, hφ2, hF0, hg, hm, hd, hint, hF⟩ :=
    negExpLaw_concave_data
  have hDon := isDonsker_weightedIndicatorClass_of_integrable_sq negExpLaw hφc
    (fun t => (hφpos t).le) hanti hmono hφ2
  obtain ⟨W, hW, hWt, hWG, hconv, -⟩ :=
    exists_weakConv_weightedEmpProc_weightedBridge negExpLaw hφc.measurable hDon
  have h1 := distortionOfCDF_empiricalCDF_concave_weakConv_map_weightedBridge negExpLaw
    hφc.measurable hφpos hDon hg hm (by norm_num) (by norm_num)
    (Eventually.of_forall fun x => (hF0 x).ne') hint hd hF hWt hWG
  exact ⟨W, hW, hWt, hWG, hconv, h1, weightedBridgeCov_negExpLaw_pos⟩

end Examples

end EmpiricalProcess
