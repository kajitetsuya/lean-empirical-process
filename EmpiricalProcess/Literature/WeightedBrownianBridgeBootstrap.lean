/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.WeightedBrownianBridge
import EmpiricalProcess.Literature.DistortionBootstrapExchangeable
import EmpiricalProcess.Statistics.KaplanMeierLimit
import EmpiricalProcess.Statistics.DeltaMethodExamplesCov

/-!
# Exchangeable and Bayesian bootstrap limits as images of the weighted Brownian bridge

E. Beutner and H. Zähle, *Functional delta-method for the bootstrap of quasi-Hadamard
differentiable functionals*, Electron. J. Stat. 10 (2016), 1181–1222 (BZ16): (25), p. 1194;
Theorem 5.2 (b), p. 1195; Corollary 4.2, pp. 1190–1191 (conditions (f), (21), and (f′), (22),
assertion (iii)). E. Beutner and H. Zähle, *Bootstrapping Average Value at Risk of single and
collective risks*, Risks 6 (2018), 96 (BZ18): settings S1–S2 and Theorem 1, (5), p. 3;
Theorem A4, pp. 22–23; Example A1, pp. 24–25. Definitions and encodings as in
`Literature/WeightedBrownianBridge.lean` (`weightedBridgeCov`, the weighted `F`-Brownian bridge
law), `Literature/DistortionBootstrapExchangeable.lean` (`exchEmpiricalCDF`, `weightedExchProc`,
`bayesWeightLaw`) and `Literature/DistortionAsymptoticVariance.lean` (`distortionAsymVar`).

## The problem

Let `X₁, X₂, …` be i.i.d. with law `P` and distribution function `F`, `𝔽ₙ` the empirical
distribution function, `φ > 0` a weight, and `𝔽*ₙ = 𝔽ₙ + n⁻¹ ∑ (wᵢ − w̄) 1_{Xᵢ ≤ ·}` the bootstrap
distribution function for exchangeable weights `w` independent of the data (BZ16's (25),
`n⁻¹ ∑ wᵢ 1_{[Xᵢ, ∞)}`, when `∑ wᵢ = n`). The weights satisfy the library's form of the
exchangeable-bootstrap conditions (layer, maximum, and `n⁻¹ ∑ (wᵢ − w̄)² → τ²` in probability);
the Bayesian weights `Yᵢ/Ȳ` (`Y ≥ 0` i.i.d. with law `R`) satisfy them with
`τ² = E Y²/(E Y)² − 1`. BZ16 (Theorem 5.2 (b)) and BZ18 (S2) state the bootstrap limit as the
`F`-Brownian bridge `B_F` (their normalization `τ² = 1`) and the distortion-risk limit as
`ρ̇_F(B_F)`. The sibling file `Literature/DistortionBootstrapExchangeable.lean` proves these
limits with an abstract limit law `L` of `φ √n (𝔽ₙ − F)`, and identifies the distortion limit
only as `N(0, τ² σ_F²)` for linear derivatives. This file restates them with `L` replaced by the
law `W` of the weighted Brownian bridge `φ B_F` (`Literature/WeightedBrownianBridge.lean`):
every limit is the image of `W` under an explicit map (almost surely, for every `τ² ≥ 0`).

## Main declarations

* **The scaled bridge.** `IsCenteredGaussianProcess.map_const_smul_weightedBridge`: if `W` is
  the weighted bridge law, `W ∘ (c ·)⁻¹` has Gaussian coordinates with kernel
  `c² φ(s) φ(t) Γ(s, t)` (the law of `c φ B_F`); `tight_map_const_smul_boundedMeasurable`.
* **The bootstrap of the weighted empirical process.**
  `exchBootstrap_weightedEmpProc_weightedBridge`: for every tight `W` with the weighted bridge
  coordinate process, `φ √n (𝔽ₙ − F) ⇝ W`, and the conditional law of `φ √n (𝔽*ₙ − 𝔽ₙ)`
  converges to `W ∘ (√τ² ·)⁻¹` in outer probability and almost surely (BZ16's (f′) and (f) with
  `B = √τ² B_F`).
* **General functionals.** `QuasiHadamardDiff.empiricalCDF_exchBootstrap_weightedBridge`
  (outer probability, `τ² = 1`, BZ16, Corollary 4.2 (i), (iii)): limits `W ∘ ρ̇⁻¹`;
  `UniformQuasiHadamardDirDiff.empiricalCDF_exchBootstrap_ae_weightedBridge` (almost surely,
  any `τ²`, BZ18, Theorem A4): limit `(W ∘ (√τ² ·)⁻¹) ∘ ρ̇⁻¹`, the image of the law of
  `√τ² φ B_F`.
* **Distortion risk measures.** With `ρ̇(h) = ∫ d(x) h(x)/φ(x) dx`, `d(x) = g′(F(x))`:
  `distortionOfCDF_empiricalCDF_exchBootstrap_map_weightedBridge` (outer probability, `τ² = 1`),
  `distortionOfCDF_empiricalCDF_exchBootstrap_ae_map_weightedBridge` (almost surely, limit
  `W ∘ (√τ² ρ̇)⁻¹`), `distortionOfCDF_empiricalCDF_bayesBootstrap_map_weightedBridge` (Bayesian
  weights, BZ18, Theorem 1, (5), scheme S2, for every Lipschitz `g` strictly differentiable at
  `F(x)` for a.e. `x`), and `map_weightedBridge_sqrt_mul_distortionDeriv_eq_gaussianReal`
  (`W ∘ (√τ² ρ̇)⁻¹ = N(0, τ² σ_F²)`).
* **Non-degenerate examples.** `avar_bayesBootstrap_weightedBridge_unitUniform` (uniform law,
  `φ(t) = (1 + |t|)²`, `AVaR_{1/2}`): Rubin's weights give `W ∘ ρ̇⁻¹ = N(0, 5/48)` in outer
  probability and almost surely; with weights `Y ∼ (δ₁ + δ₃)/2` (`τ² = 1/4`) the unrescaled
  Bayesian bootstrap converges almost surely to `W ∘ (ρ̇/2)⁻¹ = N(0, 5/192) ≠ N(0, 5/48)` (it is
  consistent after multiplying by `1/√τ² = 2`).
* **A nonlinear derivative with a closed-form limit.**
  `avar_empiricalCDF_weightedBridge_twoPoint`: for `P = (δ₀ + δ₁)/2`, `F` is flat at the AVaR
  level `1/2` (outside BZ18, Theorem 1, which assumes `F` takes the level only once), the
  derivative `ρ̇(h) = ∫ avarDeriv (1/2) (F x) (h(x)/φ(x)) dx` is nonlinear, and
  `W ∘ ρ̇⁻¹ = N(0, 1) ∘ (z ↦ min(z, 0))⁻¹`; `integral_and_variance_map_min_zero_gaussianReal`:
  this law has mean `−(2π)^{−1/2}` and variance `1/2 − 1/(2π)`.

## Method

Every limit theorem of the sibling files produces some tight weak limit `L` of
`φ √n (𝔽ₙ − F)` in `B_m(ℝ)`; `eq_of_weakConv_weightedEmpProc` identifies `L` with any tight `W`
whose coordinate process is centred Gaussian with kernel `weightedBridgeCov P φ`. For the
two-point example the statistic equals `2 min(Zₙ(0), 0)` for data in `{0, 1}` (almost surely),
so its limit is also the image of `W` under the continuous map `h ↦ 2 min(h(0), 0)`; uniqueness
of weak limits and `h(0) ∼ N(0, 1/4)` under `W` give the closed form. The moments of `min(Z, 0)`
are computed from the Gaussian density (`integral_min_zero_gaussianReal`) and the symmetry
`Z ↦ −Z` (`integral_min_zero_sq_gaussianReal`).

## Conventions and deviations

* No literature result enters as a hypothesis: all statements are proved from the library's
  bootstrap theorems and the identification of the weighted Brownian bridge law. The papers
  are cited for the statements being restated.
* Weights: exchangeable laws with the library's conditions; nonnegativity is not needed. At
  process level (`exchBootstrap_weightedEmpProc_weightedBridge`) outer-probability and almost
  sure convergence hold for every `τ² ≥ 0`. The outer-probability theorems for functionals
  assume `τ² = 1`: this is a restriction of the route (BZ16, Corollary 4.2 (iii), compares the
  bootstrap with the limit of the statistic), not of the result; for linear `ρ̇` the
  outer-probability limit `W ∘ (√τ² ρ̇)⁻¹` would follow in the same way (not formalized). Almost
  surely any `τ² ≥ 0` is allowed. On `Ȳ = 0` the library's Bayesian weights are `0` (BZ16's
  `Yᵢ/Ȳ` is undefined there).
* "Law of `φ B_F`" means a tight Borel law on `B_m(ℝ)` with the weighted bridge coordinate
  process; it exists under the Donsker property and is unique
  (`exists_weakConv_weightedEmpProc_weightedBridge`).

## Not formalized

* A closed form of `W ∘ ρ̇⁻¹` for general laws with a flat piece of `F` at the AVaR level, where
  the image is the law of `X + c min(Z, 0)` with `(X, Z)` centred jointly Gaussian (`Z` the
  bridge on the flat piece); a direct computation, not formalized, gives the variance
  `Var X + c Cov(X, Z) + c² Var Z (1/2 − 1/(2π))`. Only the case `X = 0` (the two-point law) is
  formalized; computing `Cov(X, Z)` under `W` would need a Fubini argument on `B_m(ℝ)`.
* The bootstrap with a nonlinear derivative (not covered by the uniform differentiability
  route of the almost sure theorems); concave distortions with unbounded derivative under
  exchangeable weights.
* Dependent data (BZ16, Theorem 5.4; BZ18, Example A2), where the limit has a different kernel.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

section Scaled

variable (P : Measure ℝ)

/-- Evaluation at a point is measurable on `B_m(ℝ)`. -/
theorem measurable_eval_boundedMeasurable (t : ℝ) :
    Measurable fun h : BoundedMeasurable ℝ => boundedMeasurableEval ℝ h t :=
  (continuous_apply_linf t).measurable.comp measurable_subtypeVal

/-- **The scaled weighted bridge.** If the coordinate process under `W` is centred Gaussian
with kernel `weightedBridgeCov P φ` (the law of `φ B_F`), then under `W ∘ (c ·)⁻¹` it is centred
Gaussian with kernel `c² φ(s) φ(t) Γ(s, t)` (the law of `c φ B_F`). -/
theorem IsCenteredGaussianProcess.map_const_smul_weightedBridge {φ : ℝ → ℝ}
    {W : Measure (BoundedMeasurable ℝ)}
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W) (c : ℝ) :
    IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (fun s t => c ^ 2 * weightedBridgeCov P φ s t) (W.map fun h => c • h) := by
  refine IsCenteredGaussianProcess.map_of_comp (continuous_const_smul c).measurable
    (measurable_eval_boundedMeasurable) ?_
  have e : (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ (c • h) t) =
      fun t h => (fun _ => c) t • boundedMeasurableEval ℝ h t := by
    funext t h
    simp [map_smul]
  rw [e]
  refine ⟨hW.isGaussianProcess.smul _, fun t => ?_, fun s t => ?_⟩
  · show ∫ h, c • boundedMeasurableEval ℝ h t ∂W = 0
    rw [integral_smul, hW.integral_eq_zero t, smul_zero]
  · show cov[fun h => c * boundedMeasurableEval ℝ h s, fun h => c * boundedMeasurableEval ℝ h t;
      W] = _
    rw [covariance_const_mul_left, covariance_const_mul_right, hW.covariance_eq]
    ring

/-- Tightness (complement form) passes to the image under `h ↦ c h`. -/
theorem tight_map_const_smul_boundedMeasurable {W : Measure (BoundedMeasurable ℝ)}
    (hWt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η) (c : ℝ) :
    ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ (W.map fun h => c • h) Cᶜ ≤ ENNReal.ofReal η := by
  intro η hη
  obtain ⟨C, hC, hWC⟩ := hWt η hη
  have hf : Continuous fun h : BoundedMeasurable ℝ => c • h := continuous_const_smul c
  refine ⟨_, hC.image hf, ?_⟩
  rw [Measure.map_apply hf.measurable (hC.image hf).isClosed.measurableSet.compl]
  refine le_trans (measure_mono ?_) hWC
  intro h hh hhC
  exact hh ⟨h, hhC, rfl⟩

end Scaled
section ExchBridge

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **Exchangeable bootstrap of the weighted empirical process, limit identified** (BZ16,
(25), p. 1194, conditions (f), (21), and (f′), (22), of Corollary 4.2, pp. 1190–1191; Theorem
5.2 (b), p. 1195, states (f) for the Bayesian weights with `B = B_F`). For exchangeable weight
laws with the library's conditions and `n⁻¹ ∑ (wᵢ − w̄)² → τ²` in probability, and every tight
law `W` on `B_m(ℝ)` with the weighted bridge coordinate process: `φ √n (𝔽ₙ − F) ⇝ W`, and the
conditional law of `φ √n (𝔽*ₙ − 𝔽ₙ)` converges to `W ∘ (√τ² ·)⁻¹` (the law of `√τ² φ B_F`,
`IsCenteredGaussianProcess.map_const_smul_weightedBridge`) in outer probability and almost
surely (bounded-Lipschitz distance). -/
theorem exchBootstrap_weightedEmpProc_weightedBridge {φ : ℝ → ℝ}
    (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) (hDon : IsDonsker P (weightedIndicatorClass φ))
    {G : ℝ → ℝ} (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * K)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centredWeights w i ^ 2 - τ2|}) atTop (𝓝 0))
    {W : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure W]
    (hWt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η)
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W) :
    WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop W ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        dBL ((Q n).map (weightedExchProc φ n ω)) (W.map fun h => √τ2 • h)}) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ =>
        dBL ((Q n).map (weightedExchProc φ n ω)) (W.map fun h => √τ2 • h)) atTop (𝓝 0) := by
  have hφ := measurable_of_continuousWithinAt_Ioi hφr
  obtain ⟨L, hL, hLt, hconv, hboot⟩ := exists_weakConv_weightedEmpProc_and_exchBootstrap P hφr
    hDon hG2 hG Q hQ hK hlay hmax hW2
  obtain ⟨L', hL', hLt', hconv', hae⟩ := exists_weakConv_weightedEmpProc_and_ae_exchBootstrap P
    hφr hDon hG2 hG Q hQ hK hlay hmax hW2
  have : IsProbabilityMeasure L := hL
  have : IsProbabilityMeasure L' := hL'
  have e := eq_of_weakConv_weightedEmpProc P hφ hDon.1 hLt hconv hWt hW
  have e' := eq_of_weakConv_weightedEmpProc P hφ hDon.1 hLt' hconv' hWt hW
  rw [e] at hconv hboot
  rw [e'] at hae
  exact ⟨hconv, hboot, hae⟩

/-- **Exchangeable bootstrap of quasi-Hadamard differentiable functionals, limit identified**
(BZ16, Corollary 4.2 (i) and (iii), pp. 1190–1191, with (25), p. 1194). Under the hypotheses of
`QuasiHadamardDiff.empiricalCDF_exchBootstrap` (`τ² = 1`) and for every tight law `W` with the
weighted bridge coordinate process, `√n (ρ(𝔽ₙ) − ρ(F)) ⇝ W ∘ ρ̇⁻¹` and
`P*(d_BL(law(√n (ρ(𝔽*ₙ) − ρ(𝔽ₙ)) | data), W ∘ ρ̇⁻¹) > ε) → 0`; informally the limit is
`ρ̇(φ B_F)`. -/
theorem QuasiHadamardDiff.empiricalCDF_exchBootstrap_weightedBridge {φ : ℝ → ℝ}
    (hφ0 : ∀ t, φ t ≠ 0) (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t)
    (hDon : IsDonsker P (weightedIndicatorClass φ)) {G : ℝ → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {ρ : (ℝ → ℝ) → ℝ} {Vρ : Set (ℝ → ℝ)}
    {ρ' : BoundedMeasurable ℝ → ℝ}
    (hρ : QuasiHadamardDiff ρ Vρ (cdf P)
      (weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)) univ ρ')
    (hV : ∀ n ω, empiricalCDF n ω ∈ Vρ)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * K)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centredWeights w i‖ₑ ∂Q n) atTop (𝓝 0))
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centredWeights w i ^ 2 - 1|}) atTop (𝓝 0))
    (hVh : ∀ n ω, ∀ᵐ w ∂Q n, exchEmpiricalCDF n ω w ∈ Vρ)
    (hρm : ∀ n ω, AEMeasurable (fun w => ρ (exchEmpiricalCDF n ω w)) (Q n))
    {W : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure W]
    (hWt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η)
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W) :
    WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n * (ρ (empiricalCDF n ω) - ρ (cdf P))) atTop (W.map ρ') ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        dBL ((Q n).map fun w => Real.sqrt n * (ρ (exchEmpiricalCDF n ω w) - ρ (empiricalCDF n ω)))
          (W.map ρ')}) atTop (𝓝 0) := by
  have hφ := measurable_of_continuousWithinAt_Ioi hφr
  obtain ⟨L, hL, hLt, hconv, hstat, hboot⟩ := QuasiHadamardDiff.empiricalCDF_exchBootstrap P hφ0
    hφr hDon hG2 hG hρ hV Q hQ hK hlay hmax hW2 hVh hρm
  have : IsProbabilityMeasure L := hL
  rw [eq_of_weakConv_weightedEmpProc P hφ hDon.1 hLt hconv hWt hW] at hstat hboot
  exact ⟨hstat, hboot⟩

/-- **Almost sure exchangeable bootstrap of uniformly quasi-Hadamard differentiable functionals,
limit identified** (BZ18, Theorem A4, pp. 22–23, with Example A1, pp. 24–25, for exchangeable
weights). Under the hypotheses of `UniformQuasiHadamardDirDiff.empiricalCDF_exchBootstrap_ae`
(any `τ²`) and for every tight law `W` with the weighted bridge coordinate process, for
`P^ℕ`-a.e. data sequence the conditional law of `√n (ρ(𝔽*ₙ) − ρ(𝔽ₙ))` converges to
`(W ∘ (√τ² ·)⁻¹) ∘ ρ̇⁻¹`, the image of the law of `√τ² φ B_F` under `ρ̇`. -/
theorem UniformQuasiHadamardDirDiff.empiricalCDF_exchBootstrap_ae_weightedBridge {φ : ℝ → ℝ}
    (hφ0 : ∀ t, φ t ≠ 0) (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t)
    (hDon : IsDonsker P (weightedIndicatorClass φ)) {G : ℝ → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) {ρ : (ℝ → ℝ) → ℝ} {Vρ : Set (ℝ → ℝ)}
    {S : Set (ℕ → ℝ → ℝ)} {ρ' : BoundedMeasurable ℝ → ℝ}
    (hρ : UniformQuasiHadamardDirDiff ρ Vρ S
      (weightedEmbedOf (fun t => (φ t)⁻¹) (boundedMeasurableEval ℝ)) univ ρ')
    (hS : ∀ᵐ ω ∂canonLaw P, (fun n => empiricalCDF (n + 1) ω) ∈ S)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * K)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centredWeights w i ^ 2 - τ2|}) atTop (𝓝 0))
    (hV : ∀ (n : ℕ) ω w, exchEmpiricalCDF (n + 1) ω w ∈ Vρ)
    (hρm : ∀ n ω, Measurable fun w => ρ (exchEmpiricalCDF n ω w))
    {W : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure W]
    (hWt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η)
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W) :
    ∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ => dBL ((Q n).map fun w =>
      Real.sqrt n * (ρ (exchEmpiricalCDF n ω w) - ρ (empiricalCDF n ω)))
      ((W.map fun h => √τ2 • h).map ρ')) atTop (𝓝 0) := by
  have hφ := measurable_of_continuousWithinAt_Ioi hφr
  obtain ⟨L, hL, hLt, hconv, hae⟩ := UniformQuasiHadamardDirDiff.empiricalCDF_exchBootstrap_ae P
    hφ0 hφr hDon hG2 hG hρ hS Q hQ hK hlay hmax hW2 hV hρm
  have : IsProbabilityMeasure L := hL
  rw [eq_of_weakConv_weightedEmpProc P hφ hDon.1 hLt hconv hWt hW] at hae
  have hc : Continuous ρ' := continuousOn_univ.1 hρ.continuousOn
  rwa [Measure.map_map hc.measurable (continuous_const_smul _).measurable]

end ExchBridge
section ExchDistortionBridge

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **Exchangeable bootstrap of Lipschitz distortion risk measures in outer probability, limit
identified** (BZ16, Corollary 4.2 (iii), with (25), p. 1194; an outer-probability analogue of
BZ18, Theorem 1, (5), p. 3, which is stated almost surely). Under the hypotheses of
`distortionOfCDF_empiricalCDF_exchBootstrap_asymVar` with `g` differentiable at `F(x)` with
derivative `d(x)` for a.e. `x`, and for every tight law `W` with the weighted bridge coordinate
process, both `√n (ρ_g(𝔽ₙ) − ρ_g(F))` and (in outer probability,
conditionally on the data) `√n (ρ_g(𝔽*ₙ) − ρ_g(𝔽ₙ))` converge to `W ∘ ρ̇⁻¹`,
`ρ̇(h) = ∫ d(x) h(x)/φ(x) dx`; informally, to `∫ g′(F(x)) B_F(x) dx`. -/
theorem distortionOfCDF_empiricalCDF_exchBootstrap_map_weightedBridge {φ : ℝ → ℝ}
    (hφ0 : ∀ t, 0 < φ t) (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {d : ℝ → ℝ} (hd : ∀ᵐ x, HasDerivAt g (d x) (cdf P x))
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * M)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centredWeights w i‖ₑ ∂Q n) atTop (𝓝 0))
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centredWeights w i ^ 2 - 1|}) atTop (𝓝 0))
    {W : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure W]
    (hWt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η)
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W) :
    WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
        (W.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        dBL ((Q n).map fun w => Real.sqrt n *
          (distortionOfCDF g (exchEmpiricalCDF n ω w) - distortionOfCDF g (empiricalCDF n ω)))
          (W.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x))}) atTop (𝓝 0) :=
  QuasiHadamardDiff.empiricalCDF_exchBootstrap_weightedBridge P (fun t => (hφ0 t).ne') hφr
    (isDonsker_weightedIndicatorClass P (fun t => (hφ0 t).le) hφr hGm hG2 hG) hG2 hG
    (quasiHadamardDiff_distortionFunctional_eval (isBoundedEval_boundedMeasurableEval volume) hg
      hw (monotone_cdf P).measurable.aestronglyMeasurable hF hd univ univ)
    (fun _ _ => mem_univ _) Q hQ hM hlay hmax hW2 (fun _ _ => ae_of_all _ fun _ => mem_univ _)
    (fun n ω => (measurable_distortionOfCDF_exchEmpiricalCDF hg.continuous n ω).aemeasurable)
    hWt hW

/-- **Almost sure exchangeable bootstrap of Lipschitz distortion risk measures, limit
identified for every `τ²`** (generalizing BZ18, Theorem 1, (5), p. 3 (schemes S1–S2), to
exchangeable weights). Under
the hypotheses of `distortionOfCDF_empiricalCDF_exchBootstrap_ae_asymVar` and for every tight law
`W` with the weighted bridge coordinate process, for `P^ℕ`-a.e. data sequence the conditional law
of `√n (ρ_g(𝔽*ₙ) − ρ_g(𝔽ₙ))` converges to the image of `W` under `h ↦ √τ² ρ̇(h)`,
`ρ̇(h) = ∫ d(x) h(x)/φ(x) dx`; informally, to the law of `√τ² ∫ g′(F(x)) B_F(x) dx`. -/
theorem distortionOfCDF_empiricalCDF_exchBootstrap_ae_map_weightedBridge {φ : ℝ → ℝ}
    (hφ0 : ∀ t, 0 < φ t) (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {d : ℝ → ℝ} (hd : ∀ᵐ x, HasStrictDerivAt g (d x) (cdf P x))
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * M)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centredWeights w i ^ 2 - τ2|}) atTop (𝓝 0))
    {W : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure W]
    (hWt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η)
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W) :
    ∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ => dBL ((Q n).map fun w => Real.sqrt n *
      (distortionOfCDF g (exchEmpiricalCDF n ω w) - distortionOfCDF g (empiricalCDF n ω)))
      (W.map fun h => √τ2 * ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x))) atTop
      (𝓝 0) := by
  have hDon := isDonsker_weightedIndicatorClass P (fun t => (hφ0 t).le) hφr hGm hG2 hG
  have hU := (uniformQuasiHadamardDiff_distortionFunctional_eval
    (isBoundedEval_boundedMeasurableEval volume) hg hw
    (monotone_cdf P).measurable.aestronglyMeasurable hF hd univ univ).uniformQuasiHadamardDirDiff
  have hS := ae_empiricalCDF_succ_mem_distortionSeqs P hφ0 hφr hGm hG2 hG hg hw hF
  have key := UniformQuasiHadamardDirDiff.empiricalCDF_exchBootstrap_ae_weightedBridge P
    (fun t => (hφ0 t).ne') hφr hDon hG2 hG hU hS Q hQ hM hlay hmax hW2
    (fun _ _ _ => mem_univ _)
    (fun n ω => measurable_distortionOfCDF_exchEmpiricalCDF hg.continuous n ω) hWt hW
  set ρ' : BoundedMeasurable ℝ → ℝ := fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)
    with hρ'
  have hρc : Continuous ρ' := continuousOn_univ.1 hU.continuousOn
  have e : ((W.map fun h => √τ2 • h).map ρ') = W.map fun h => √τ2 * ρ' h := by
    rw [Measure.map_map hρc.measurable (continuous_const_smul _).measurable]
    congr 1
    funext h
    simp only [Function.comp_apply, hρ', map_smul, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  rw [e] at key
  exact key

/-- **The scaled image is `N(0, τ² σ_F²)`**: under the hypotheses of
`map_weightedBridge_distortionDeriv_eq_gaussianReal` and `τ² ≥ 0`, the image of the weighted
bridge law under `h ↦ √τ² ∫ g′(F(x)) h(x)/φ(x) dx` is `N(0, τ² σ_F²)`,
`σ_F² = distortionAsymVar g F` (BZ18, p. 3). -/
theorem map_weightedBridge_sqrt_mul_distortionDeriv_eq_gaussianReal {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ0 : ∀ t, 0 < φ t) (hDon : IsDonsker P (weightedIndicatorClass φ))
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (hd : ∀ᵐ x, DifferentiableAt ℝ g (cdf P x)) (hX2 : MemLp id 2 P) {τ2 : ℝ} (hτ : 0 ≤ τ2)
    {W : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure W]
    (hWt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η)
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W) :
    W.map (fun h => √τ2 * ∫ x, deriv g (cdf P x) * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) =
      gaussianReal 0 (τ2 * distortionAsymVar g (cdf P)).toNNReal := by
  set ρ' : BoundedMeasurable ℝ → ℝ :=
    fun h => ∫ x, deriv g (cdf P x) * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x) with hρ'
  have hq := quasiHadamardDiff_distortionFunctional_eval (b := (Ici (0 : ℝ)).indicator fun _ => 1)
    (isBoundedEval_boundedMeasurableEval volume) hg hw
    (monotone_cdf P).measurable.aestronglyMeasurable hF (hd.mono fun _ hx => hx.hasDerivAt)
    univ univ
  have hρc : Continuous ρ' := continuousOn_univ.1 hq.continuousOn
  have hσ := distortionAsymVar_nonneg P hg hX2
  have e : (fun h => √τ2 * ρ' h) = (fun y => √τ2 * y) ∘ ρ' := rfl
  rw [e, ← Measure.map_map (continuous_const_mul _).measurable hρc.measurable,
    map_weightedBridge_distortionDeriv_eq_gaussianReal P hφ hφ0 hDon hg hw hF hd hX2 hWt hW,
    gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt hτ, Real.coe_toNNReal _ hσ,
    Real.coe_toNNReal _ (mul_nonneg hτ hσ)]

/-- **The Bayesian bootstrap of Lipschitz distortion risk measures, limit identified** (BZ18,
Theorem 1, (5), p. 3, scheme S2; BZ16, Theorem 5.2 (b), p. 1195, with Corollary 4.2). Weights
`wᵢ = Yᵢ/Ȳ` (`bayesWeightLaw R`) for i.i.d. `Yᵢ ≥ 0` with law `R`, `E Y > 0` and
`∫₀^∞ R(Y > t)^{1/2} dt < ∞`; `τ² = E Y²/(E Y)² − 1`. For a Lipschitz `g` strictly
differentiable at `F(x)` with derivative `d(x)` for a.e. `x` (BZ18 treat AVaR) and every tight
law `W` with the weighted bridge coordinate process: almost surely the conditional law of
`√n (ρ_g(𝔽*ₙ) − ρ_g(𝔽ₙ))` converges to the image of `W` under `h ↦ √τ² ρ̇(h)`; when the
standard deviation of `Y` equals its mean (`E Y² = 2 (E Y)²`, `τ² = 1`, BZ's normalization),
the statistic and the bootstrap (in outer probability and almost surely) all converge to
`W ∘ ρ̇⁻¹`. -/
theorem distortionOfCDF_empiricalCDF_bayesBootstrap_map_weightedBridge {φ : ℝ → ℝ}
    (hφ0 : ∀ t, 0 < φ t) (hφr : ∀ t, ContinuousWithinAt φ (Ioi t) t) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG2 : MemLp G 2 P) (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hw : Integrable fun t => (φ t)⁻¹)
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {d : ℝ → ℝ} (hd : ∀ᵐ x, HasStrictDerivAt g (d x) (cdf P x))
    (R : Measure ℝ) [IsProbabilityMeasure R] (hR0 : ∀ᵐ y ∂R, 0 ≤ y) (hm : 0 < ∫ x, x ∂R)
    (hR : lorentzNorm R 2 ≠ ∞)
    {W : Measure (BoundedMeasurable ℝ)} [IsProbabilityMeasure W]
    (hWt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η)
    (hW : IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
      (weightedBridgeCov P φ) W) :
    (∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ => dBL ((bayesWeightLaw R n).map fun w =>
      Real.sqrt n * (distortionOfCDF g (exchEmpiricalCDF n ω w) -
        distortionOfCDF g (empiricalCDF n ω)))
      (W.map fun h => √((∫ x, x ^ 2 ∂R) / (∫ x, x ∂R) ^ 2 - 1) *
        ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x))) atTop (𝓝 0)) ∧
    ((∫ x, x ^ 2 ∂R) = 2 * (∫ x, x ∂R) ^ 2 →
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
        (W.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        dBL ((bayesWeightLaw R n).map fun w => Real.sqrt n *
          (distortionOfCDF g (exchEmpiricalCDF n ω w) - distortionOfCDF g (empiricalCDF n ω)))
          (W.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x))}) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n : ℕ => dBL ((bayesWeightLaw R n).map fun w =>
        Real.sqrt n * (distortionOfCDF g (exchEmpiricalCDF n ω w) -
          distortionOfCDF g (empiricalCDF n ω)))
        (W.map fun h => ∫ x, d x * ((φ x)⁻¹ * boundedMeasurableEval ℝ h x))) atTop (𝓝 0)) := by
  obtain ⟨hQ, M, hM, hlay, hmax, hW2⟩ := bayesWeightLaw_conditions R hR0 hm hR
  have hae := distortionOfCDF_empiricalCDF_exchBootstrap_ae_map_weightedBridge P hφ0 hφr hGm hG2
    hG hg hw hF hd (bayesWeightLaw R) hQ hM hlay hmax hW2 hWt hW
  refine ⟨hae, fun h2 => ?_⟩
  have hτ : (∫ x, x ^ 2 ∂R) / (∫ x, x ∂R) ^ 2 - 1 = 1 := by
    rw [h2, mul_div_assoc, div_self (pow_pos hm 2).ne']
    norm_num
  rw [hτ] at hW2 hae
  simp only [Real.sqrt_one, one_mul] at hae
  obtain ⟨h1, h2⟩ := distortionOfCDF_empiricalCDF_exchBootstrap_map_weightedBridge P hφ0 hφr hGm
    hG2 hG hg hw hF (hd.mono fun _ hx => hx.hasDerivAt) (bayesWeightLaw R) hQ hM hlay hmax hW2
    hWt hW
  exact ⟨h1, h2, hae⟩

end ExchDistortionBridge

section NegPartGaussian

open Real

/-- `E[min(Z, 0)] = −(2π)^{−1/2}` for a standard normal `Z`. -/
theorem integral_min_zero_gaussianReal :
    ∫ z, min z 0 ∂gaussianReal 0 1 = -(√(2 * π))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : (fun z => gaussianPDFReal 0 1 z • min z 0) =
      (Iic (0 : ℝ)).indicator (fun z => z * ((√(2 * π))⁻¹ * Real.exp (-z ^ 2 / 2))) := by
    funext z
    rw [gaussianPDFReal_def, smul_eq_mul]
    by_cases hz : z ≤ 0
    · rw [indicator_of_mem (show z ∈ Iic (0 : ℝ) from hz), min_eq_left hz]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      ring
    · rw [indicator_of_notMem (show z ∉ Iic (0 : ℝ) from hz),
        min_eq_right (le_of_not_ge hz), mul_zero]
  rw [e, integral_indicator measurableSet_Iic]
  have hderiv : ∀ x ∈ Iio (0 : ℝ),
      HasDerivAt (fun z => -((√(2 * π))⁻¹ * Real.exp (-z ^ 2 / 2)))
        (x * ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun z : ℝ => -z ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      convert this using 1
      ring
    have h2 := (h1.exp.const_mul (√(2 * π))⁻¹).neg
    convert h2 using 1
    ring
  have hint : IntegrableOn (fun z => z * ((√(2 * π))⁻¹ * Real.exp (-z ^ 2 / 2))) (Iic 0) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (√(2 * π))⁻¹
    refine (this.congr (Eventually.of_forall fun z => ?_)).integrableOn
    simp only
    ring_nf
  have hsq : Tendsto (fun z : ℝ => z * z) atBot atTop := tendsto_id.atBot_mul_atBot₀ tendsto_id
  have hlim : Tendsto (fun z : ℝ => -((√(2 * π))⁻¹ * Real.exp (-z ^ 2 / 2))) atBot (𝓝 0) := by
    have h3 : Tendsto (fun z : ℝ => -z ^ 2 / 2) atBot atBot := by
      have := (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by norm_num : (0 : ℝ) < 2)
      refine this.congr fun z => ?_
      simp only [Function.comp_apply]
      ring
    have h4 := (Real.tendsto_exp_atBot.comp h3).const_mul (√(2 * π))⁻¹
    simpa using h4.neg
  rw [integral_Iic_of_hasDerivAt_of_tendsto (by fun_prop) hderiv hint hlim]
  simp

/-- `E[min(Z, 0)²] = 1/2` for a standard normal `Z`. -/
theorem integral_min_zero_sq_gaussianReal :
    ∫ z, min z 0 ^ 2 ∂gaussianReal 0 1 = 1 / 2 := by
  have hZ2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hle : ∀ z : ℝ, ‖min z 0 ^ 2‖ ≤ z ^ 2 := fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_sq]
    rcases le_total z 0 with hz | hz
    · rw [min_eq_left hz]
    · rw [min_eq_right hz, abs_zero]; exact abs_nonneg z
  have hle' : ∀ z : ℝ, ‖max z 0 ^ 2‖ ≤ z ^ 2 := fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_sq]
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right hz, abs_zero]; exact abs_nonneg z
    · rw [max_eq_left hz]
  have hm : Integrable (fun z : ℝ => min z 0 ^ 2) (gaussianReal 0 1) :=
    hZ2.mono' (by fun_prop) (Eventually.of_forall hle)
  have hM : Integrable (fun z : ℝ => max z 0 ^ 2) (gaussianReal 0 1) :=
    hZ2.mono' (by fun_prop) (Eventually.of_forall hle')
  have hsym : ∫ z, min z 0 ^ 2 ∂gaussianReal 0 1 = ∫ z, max z 0 ^ 2 ∂gaussianReal 0 1 := by
    have hneg : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    conv_lhs => rw [← hneg]
    rw [integral_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    rcases le_total z 0 with hz | hz
    · rw [min_eq_right (neg_nonneg.2 hz), max_eq_right hz]
    · rw [min_eq_left (neg_nonpos.2 hz), max_eq_left hz]; ring
  have hsum : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    rw [variance_id_gaussianReal] at h
    have h0 : ∫ x, id x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
    rw [h0] at h
    simp only [Pi.pow_apply, id] at h
    norm_num at h
    linarith
  have hadd : ∫ z, z ^ 2 ∂gaussianReal 0 1 =
      ∫ z, min z 0 ^ 2 ∂gaussianReal 0 1 + ∫ z, max z 0 ^ 2 ∂gaussianReal 0 1 := by
    rw [← integral_add hm hM]
    congr 1
    funext z
    rcases le_total z 0 with hz | hz
    · rw [min_eq_left hz, max_eq_right hz]; ring
    · rw [min_eq_right hz, max_eq_left hz]; ring
  linarith

end NegPartGaussian

section TwoPointData

attribute [local instance] isProbabilityMeasure_twoPointLaw_half_zero_one

/-- The two-point law `p δ_x + (1 − p) δ_y` is carried by `{x, y}`. -/
theorem ae_eq_or_eq_twoPointLaw (p x y : ℝ) : ∀ᵐ z ∂twoPointLaw p x y, z = x ∨ z = y := by
  have hS : MeasurableSet {z : ℝ | ¬(z = x ∨ z = y)} :=
    ((measurableSet_singleton x).union (measurableSet_singleton y)).compl
  rw [ae_iff, twoPointLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS]
  simp [indicator]

/-- The distribution function of `(δ₀ + δ₁)/2`: `0` on `(−∞, 0)`, `1/2` on `[0, 1)`, `1` on
`[1, ∞)`. -/
theorem cdf_twoPointLaw_half_zero_one (t : ℝ) :
    cdf (twoPointLaw (1 / 2) 0 1) t = if t < 0 then 0 else if t < 1 then 1 / 2 else 1 := by
  have := isProbabilityMeasure_twoPointLaw (p := 1 / 2) (by norm_num) (by norm_num) 0 1
  rw [cdf_eq_real, measureReal_twoPointLaw (by norm_num) (by norm_num) 0 1 measurableSet_Iic]
  by_cases h0 : t < 0
  · have h1 : t < 1 := h0.trans one_pos
    simp [indicator, h0, not_le.2 h0, not_le.2 h1]
  · by_cases h1 : t < 1
    · simp [indicator, h0, h1, not_le.2 h1, not_lt.1 h0]
    · simp [indicator, h0, h1, not_lt.1 h1, (zero_le_one.trans (not_lt.1 h1))]

variable {n : ℕ} {ω : ℕ → ℝ}

/-- For data in `{0, 1}`, `𝔽ₙ(t) = 0` for `t < 0`. -/
private theorem empiricalCDF_eq_zero_of_mem_pair (hω : ∀ i, ω i = 0 ∨ ω i = 1) {t : ℝ}
    (ht : t < 0) :
    empiricalCDF n ω t = 0 := by
  rw [empiricalCDF, Finset.sum_eq_zero, mul_zero]
  intro i _
  rcases hω i with h | h <;> rw [h] <;> simp [indicator] <;> linarith

/-- For data in `{0, 1}`, `𝔽ₙ(t) = 𝔽ₙ(0)` for `0 ≤ t < 1`. -/
private theorem empiricalCDF_eq_empiricalCDF_zero_of_mem_pair (hω : ∀ i, ω i = 0 ∨ ω i = 1) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : empiricalCDF n ω t = empiricalCDF n ω 0 := by
  rw [empiricalCDF, empiricalCDF]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hω i with h | h <;> rw [h]
  · simp [indicator, ht.1]
  · simp [indicator, not_le.2 ht.2]

/-- For data in `{0, 1}` and `n ≥ 1`, `𝔽ₙ(t) = 1` for `t ≥ 1`. -/
private theorem empiricalCDF_eq_one_of_mem_pair (hω : ∀ i, ω i = 0 ∨ ω i = 1) (hn : 1 ≤ n) {t : ℝ}
    (ht : 1 ≤ t) : empiricalCDF n ω t = 1 := by
  have h1 : ∀ i : Fin n, (Iic t).indicator (fun _ => (1 : ℝ)) (ω i) = 1 := fun i => by
    rcases hω i with h | h <;> rw [h]
    · simp [indicator, zero_le_one.trans ht]
    · simp [indicator, ht]
  rw [empiricalCDF, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀]
  exact_mod_cast (by omega : n ≠ 0)

/-- **AVaR at level `1/2` of the empirical distribution function of data in `{0, 1}`**:
`ρ(𝔽ₙ) = min(2 𝔽ₙ(0) − 1, 0)` for `n ≥ 1`. -/
theorem distortionOfCDF_avar_half_empiricalCDF_of_mem_pair (hω : ∀ i, ω i = 0 ∨ ω i = 1)
    (hn : 1 ≤ n) :
    distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω) =
      min (2 * empiricalCDF n ω 0 - 1) 0 := by
  have e : (fun t => avarDistortion (1 / 2) (empiricalCDF n ω t) -
      (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) =
      (Ico (0 : ℝ) 1).indicator fun _ => min (2 * empiricalCDF n ω 0 - 1) 0 := by
    funext t
    by_cases h0 : t < 0
    · rw [empiricalCDF_eq_zero_of_mem_pair hω h0]
      simp [avarDistortion, indicator, not_le.2 h0]
    · push Not at h0
      by_cases h1 : t < 1
      · rw [empiricalCDF_eq_empiricalCDF_zero_of_mem_pair hω (show t ∈ Ico (0 : ℝ) 1 from ⟨h0, h1⟩),
          indicator_of_mem (show t ∈ Ico (0 : ℝ) 1 from ⟨h0, h1⟩),
          indicator_of_mem (show t ∈ Ici (0 : ℝ) from h0), avarDistortion, ← min_sub_sub_right]
        congr 1 <;> ring
      · push Not at h1
        rw [empiricalCDF_eq_one_of_mem_pair hω hn h1,
          indicator_of_notMem (show t ∉ Ico (0 : ℝ) 1 from fun h => not_lt.2 h1 h.2),
          indicator_of_mem (show t ∈ Ici (0 : ℝ) from h0)]
        norm_num [avarDistortion]
  rw [distortionOfCDF, distortionFunctional, e, integral_indicator_const _ measurableSet_Ico,
    Real.volume_real_Ico_of_le zero_le_one, smul_eq_mul]
  ring

/-- `ρ(F) = 0` for `F` the distribution function of `(δ₀ + δ₁)/2` and AVaR at level `1/2`; the
integrand `g ∘ F − 1_{[0,∞)}` vanishes identically. -/
theorem avarDistortion_half_cdf_twoPointLaw_sub_eq_zero (t : ℝ) :
    avarDistortion (1 / 2) (cdf (twoPointLaw (1 / 2) 0 1) t) -
      (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t = 0 := by
  rw [cdf_twoPointLaw_half_zero_one]
  by_cases h0 : t < 0
  · simp [h0, avarDistortion, indicator, not_le.2 h0]
  · by_cases h1 : t < 1
    · simp [h0, h1, avarDistortion, indicator, not_lt.1 h0]
    · simp [h0, h1, avarDistortion, indicator, not_lt.1 h0]

end TwoPointData

/-! ### The non-normal limit at a flat distribution function -/

section NonNormalLimit

open Real

attribute [local instance] isProbabilityMeasure_twoPointLaw_half_zero_one

/-- **The negative part of a standard normal variable: law, mean and variance**:
for `ν = N(0, 1) ∘ (z ↦ min(z, 0))⁻¹`, `∫ y dν = −(2π)^{−1/2}` and
`Var_ν = 1/2 − 1/(2π)`. -/
theorem integral_and_variance_map_min_zero_gaussianReal :
    ∫ y, y ∂((gaussianReal 0 1).map fun z => min z 0) = -(√(2 * π))⁻¹ ∧
      Var[fun y => y; (gaussianReal 0 1).map fun z => min z 0] = 1 / 2 - 1 / (2 * π) := by
  have hm : Measurable fun z : ℝ => min z 0 := by fun_prop
  have hmean : ∫ y, y ∂((gaussianReal 0 1).map fun z => min z 0) = -(√(2 * π))⁻¹ := by
    rw [integral_map hm.aemeasurable (by fun_prop)]
    exact integral_min_zero_gaussianReal
  refine ⟨hmean, ?_⟩
  have hL : MemLp (fun y : ℝ => y) 2 ((gaussianReal 0 1).map fun z => min z 0) := by
    rw [memLp_map_measure_iff (by fun_prop) hm.aemeasurable]
    refine (memLp_id_gaussianReal (μ := 0) (v := 1) 2).of_le hm.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, id, Real.norm_eq_abs]
    rcases le_total z 0 with hz | hz
    · rw [min_eq_left hz]
    · rw [min_eq_right hz, abs_zero]; exact abs_nonneg z
  have : IsProbabilityMeasure ((gaussianReal 0 1).map fun z : ℝ => min z 0) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [variance_eq_sub hL]
  have h2 : ∫ y, ((fun y : ℝ => y) ^ 2) y ∂((gaussianReal 0 1).map fun z => min z 0) = 1 / 2 := by
    rw [integral_map hm.aemeasurable (by fun_prop)]
    exact integral_min_zero_sq_gaussianReal
  rw [h2, hmean, neg_sq, inv_pow, Real.sq_sqrt (by positivity)]
  ring

variable {φ : ℝ → ℝ}

/-- **Non-degenerate example with a nonlinear derivative and a closed-form non-normal limit.**
Let `P = (δ₀ + δ₁)/2` (so `F = 1/2` on `[0, 1)`: `F` is flat at the AVaR level `p = 1/2`),
`φ(t) = (1 + |t|)²` and `g = avarDistortion (1/2)`. Every hypothesis of
`avar_empiricalCDF_deltaMethod` is verified; there is a tight law `W` on `B_m(ℝ)` (the weighted
`F`-Brownian bridge law, with `Var W(0) = 1/4`) with `φ √n (𝔽ₙ − F) ⇝ W`, and
`√n (AVaR_{1/2}(𝔽ₙ) − AVaR_{1/2}(F)) ⇝ W ∘ ρ̇⁻¹` with the one-sided directional derivative
`ρ̇(h) = ∫ avarDeriv (1/2) (F x) (h(x)/φ(x)) dx` (nonlinear: `min(v, 0)/p` on the flat piece). The
image is computed in closed form: `W ∘ ρ̇⁻¹ = N(0, 1) ∘ (z ↦ min(z, 0))⁻¹`, the law of the negative
part `min(Z, 0)` of a standard normal `Z`, with mean `−(2π)^{−1/2}` and variance `1/2 − 1/(2π)`
(the limit is not a normal law: it has an atom of mass `1/2` at `0` and mean `−(2π)^{−1/2}`).
Proof: for data in `{0, 1}` (almost surely), `√n (ρ(𝔽ₙ) − ρ(F)) = 2 min(Zₙ(0), 0)` exactly,
so the limit is also the image of `W` under `h ↦ 2 min(h(0), 0)` (continuous mapping); weak
limits are unique, and `h(0) ∼ N(0, 1/4)` under `W`. -/
theorem avar_empiricalCDF_weightedBridge_twoPoint :
    ∃ W : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure W ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η) ∧
      IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
        (weightedBridgeCov (twoPointLaw (1 / 2) 0 1) fun t : ℝ => (1 + |t|) ^ 2) W ∧
      weightedBridgeCov (twoPointLaw (1 / 2) 0 1) (fun t : ℝ => (1 + |t|) ^ 2) 0 0 = 1 / 4 ∧
      WeakConv (fun _ : ℕ => canonLaw (twoPointLaw (1 / 2) 0 1))
        (weightedEmpProc (twoPointLaw (1 / 2) 0 1) fun t : ℝ => (1 + |t|) ^ 2) atTop W ∧
      WeakConv (fun _ : ℕ => canonLaw (twoPointLaw (1 / 2) 0 1)) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion (1 / 2)) (cdf (twoPointLaw (1 / 2) 0 1)))) atTop
        (W.map fun h => ∫ x, avarDeriv (1 / 2) (cdf (twoPointLaw (1 / 2) 0 1) x)
          (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      (W.map fun h => ∫ x, avarDeriv (1 / 2) (cdf (twoPointLaw (1 / 2) 0 1) x)
          (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x)) =
        (gaussianReal 0 1).map (fun z => min z 0) := by
  set P2 := twoPointLaw (1 / 2) 0 1 with hP2
  have : IsProbabilityMeasure P2 :=
    isProbabilityMeasure_twoPointLaw (p := 1 / 2) (by norm_num) (by norm_num) 0 1
  obtain ⟨hφc, hpos, hanti, hmono, hw⟩ := polySqWeight_props
  have hG := abs_weightedIndicator_le (fun t => (hpos t).le) hanti hmono
  have hG2 : MemLp (fun t : ℝ => (1 + |t|) ^ 2) 2 P2 := by
    refine MemLp.of_bound hφc.aestronglyMeasurable 4 ?_
    filter_upwards [ae_eq_or_eq_twoPointLaw (1 / 2) 0 1] with z hz
    rcases hz with rfl | rfl <;> norm_num
  have hDon := isDonsker_weightedIndicatorClass P2 (fun t => (hpos t).le)
    (fun _ => hφc.continuousWithinAt) hφc.measurable hG2 hG
  have hF : Integrable fun t => avarDistortion (1 / 2) (cdf P2 t) -
      (Ici (0 : ℝ)).indicator (fun _ => 1) t :=
    (integrable_zero ℝ ℝ volume).congr (Eventually.of_forall fun t =>
      (avarDistortion_half_cdf_twoPointLaw_sub_eq_zero t).symm)
  obtain ⟨L, hL, -, hZ, hstat⟩ := avar_empiricalCDF_deltaMethod P2 (p := 1 / 2) (by norm_num)
    hφc.measurable hpos hDon hw hF
  obtain ⟨W, hW, hWt, hWG, hconv, huniq⟩ :=
    exists_weakConv_weightedEmpProc_weightedBridge P2 hφc.measurable hDon
  rw [huniq L hL hZ] at hstat
  have hF0 : cdf P2 0 = 1 / 2 := by rw [hP2, cdf_twoPointLaw_half_zero_one]; norm_num
  have hcov : weightedBridgeCov P2 (fun t : ℝ => (1 + |t|) ^ 2) 0 0 = 1 / 4 := by
    simp only [weightedBridgeCov, cdfBridgeCov, min_self, max_self, hF0]
    norm_num
  -- the statistic is `ψ(Zₙ)` almost surely, eventually
  set ψ : BoundedMeasurable ℝ → ℝ := fun h => 2 * min (boundedMeasurableEval ℝ h 0) 0 with hψ
  have hψc : Continuous ψ :=
    continuous_const.mul (((continuous_apply_linf 0).comp continuous_subtypeVal).min
      continuous_const)
  have hdata : ∀ᵐ ω ∂canonLaw P2, ∀ i, ω i = 0 ∨ ω i = 1 := by
    rw [ae_all_iff]
    intro i
    have h := ae_eq_or_eq_twoPointLaw (1 / 2) 0 1
    rw [← hP2, ← map_canonSample P2 i] at h
    exact ae_of_ae_map (measurable_canonSample i).aemeasurable h
  have hρF : distortionOfCDF (avarDistortion (1 / 2)) (cdf P2) = 0 := by
    rw [distortionOfCDF, distortionFunctional, hP2]
    simp only [avarDistortion_half_cdf_twoPointLaw_sub_eq_zero, integral_zero]
  have hev : ∀ᶠ n in atTop, ∀ᵐ ω ∂canonLaw P2, ψ (weightedEmpProc P2 (fun t : ℝ => (1 + |t|) ^ 2)
      n ω) = Real.sqrt n * (distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω) -
        distortionOfCDF (avarDistortion (1 / 2)) (cdf P2)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    filter_upwards [hdata] with ω hω
    show 2 * min (boundedMeasurableEval ℝ (weightedEmpProc P2 _ n ω) 0) 0 = _
    have e2 : (1 + |(0 : ℝ)|) ^ 2 = 1 := by norm_num
    rw [weightedEmpProc_apply P2 hφc.measurable hDon.1, weightedEmpProcFun, hF0, hρF,
      distortionOfCDF_avar_half_empiricalCDF_of_mem_pair hω hn, sub_zero, e2, one_mul,
      mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      mul_min_of_nonneg _ _ (Real.sqrt_nonneg _), mul_zero, mul_zero]
    congr 1
    ring
  have : IsProbabilityMeasure (W.map ψ) :=
    (Measure.isProbabilityMeasure_map_iff hψc.aemeasurable).2 hW
  have hψconv := (hconv.map hψc).congr_ae_eventually hev
  have hlaw := hstat.unique hψconv
  refine ⟨W, hW, hWt, hWG, hcov, hconv, hstat, hlaw.trans ?_⟩
  -- the law of `ψ` under `W`
  have hY : Measurable fun h : BoundedMeasurable ℝ => boundedMeasurableEval ℝ h 0 :=
    measurable_eval_boundedMeasurable 0
  have hg0 := (hWG.isGaussianProcess.hasGaussianLaw_eval 0).map_eq_gaussianReal
  have hmean : W[fun h : BoundedMeasurable ℝ => boundedMeasurableEval ℝ h 0] = 0 :=
    hWG.integral_eq_zero 0
  have hvar : Var[fun h : BoundedMeasurable ℝ => boundedMeasurableEval ℝ h 0; W] = 1 / 4 := by
    rw [← covariance_self hY.aemeasurable, hWG.covariance_eq, hcov]
  rw [hmean, hvar] at hg0
  have e1 : ψ = (fun z : ℝ => min z 0) ∘ (fun z => 2 * z) ∘
      fun h : BoundedMeasurable ℝ => boundedMeasurableEval ℝ h 0 := by
    funext h
    simp only [hψ, Function.comp_apply, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      mul_zero]
  rw [e1, ← Measure.map_map (by fun_prop) ((measurable_const_mul 2).comp hY),
    ← Measure.map_map (measurable_const_mul 2) hY, hg0, gaussianReal_map_const_mul, mul_zero]
  congr 2
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by norm_num)]
  norm_num

end NonNormalLimit

section BayesExamples

/-- The weight law `(δ₁ + δ₃)/2` is a probability measure. -/
private theorem isProbabilityMeasure_twoPointLaw_half_one_three :
    IsProbabilityMeasure (twoPointLaw (1 / 2) 1 3) :=
  isProbabilityMeasure_twoPointLaw (by norm_num) (by norm_num) 1 3

attribute [local instance] isProbabilityMeasure_twoPointLaw_half_one_three

/-- The Bayesian weight hypotheses for `Y ∼ (δ₁ + δ₃)/2`: `Y ≥ 0`, `E Y = 2`, `E Y² = 5`,
`‖Y‖_{2,1} < ∞`, so `τ² = E Y²/(E Y)² − 1 = 1/4` and `√τ² = 1/2`. -/
private theorem twoPointLaw_half_one_three_bayes_data :
    (∀ᵐ y ∂twoPointLaw (1 / 2) 1 3, 0 ≤ y) ∧ ∫ x, x ∂twoPointLaw (1 / 2) 1 3 = 2 ∧
      lorentzNorm (twoPointLaw (1 / 2) 1 3) 2 ≠ ∞ ∧
      √((∫ x, x ^ 2 ∂twoPointLaw (1 / 2) 1 3) / (∫ x, x ∂twoPointLaw (1 / 2) 1 3) ^ 2 - 1) =
        1 / 2 := by
  have h1 : ∫ x, x ∂twoPointLaw (1 / 2) 1 3 = 2 := by
    rw [integral_twoPointLaw (p := 1 / 2) (by norm_num) (by norm_num) 1 3 fun x => x]
    norm_num
  have h2 : ∫ x, x ^ 2 ∂twoPointLaw (1 / 2) 1 3 = 5 := by
    rw [integral_twoPointLaw (p := 1 / 2) (by norm_num) (by norm_num) 1 3 fun x => x ^ 2]
    norm_num
  refine ⟨(ae_eq_or_eq_twoPointLaw (1 / 2) 1 3).mono fun y hy => ?_, h1, ?_, ?_⟩
  · rcases hy with rfl | rfl <;> norm_num
  · refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lorentzNorm_le_of_ae_abs_le (c := 3) ?_)
    filter_upwards [ae_eq_or_eq_twoPointLaw (1 / 2) 1 3] with y hy
    rcases hy with rfl | rfl <;> norm_num
  · rw [h1, h2, show (5 : ℝ) / 2 ^ 2 - 1 = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)

/-- **Non-degenerate non-vacuity of the image form under Bayesian weights**, for the uniform law
on `[0, 1]`, `φ(t) = (1 + |t|)²`, `AVaR_{1/2}` and `ρ̇(h) = ∫ g′(F(x)) h(x)/φ(x) dx`: there is a
tight law `W` on `B_m(ℝ)` (the weighted bridge law) such that
(i) with Rubin's weights (standard exponential `Yᵢ`, `τ² = 1`) the conditional law of
`√n (AVaR_{1/2}(𝔽*ₙ) − AVaR_{1/2}(𝔽ₙ))` converges to `W ∘ ρ̇⁻¹` in outer probability and almost
surely, as does `√n (AVaR_{1/2}(𝔽ₙ) − AVaR_{1/2}(F))`, and `W ∘ ρ̇⁻¹ = N(0, 5/48)`;
(ii) with `Yᵢ ∼ (δ₁ + δ₃)/2` (`τ² = 1/4`) it converges almost surely to the image of `W` under
`h ↦ ρ̇(h)/2`, which is `N(0, 5/192)`, and `N(0, 5/192) ≠ N(0, 5/48)`: the unrescaled Bayesian
bootstrap with these weights is not consistent for the limit `N(0, 5/48)` of the statistic (it is
consistent after multiplying by `1/√τ² = 2`). -/
theorem avar_bayesBootstrap_weightedBridge_unitUniform :
    ∃ W : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure W ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ W Cᶜ ≤ ENNReal.ofReal η) ∧
      IsCenteredGaussianProcess (fun t (h : BoundedMeasurable ℝ) => boundedMeasurableEval ℝ h t)
        (weightedBridgeCov unitUniform fun t : ℝ => (1 + |t|) ^ 2) W ∧
      WeakConv (fun _ : ℕ => canonLaw unitUniform) (fun n ω => Real.sqrt n *
        (distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω) -
          distortionOfCDF (avarDistortion (1 / 2)) (cdf unitUniform))) atTop
        (W.map fun h => ∫ x, deriv (avarDistortion (1 / 2)) (cdf unitUniform x) *
          (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw unitUniform {ω | ε <
        dBL ((bayesWeightLaw (expMeasure 1) n).map fun w => Real.sqrt n *
          (distortionOfCDF (avarDistortion (1 / 2)) (exchEmpiricalCDF n ω w) -
            distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω)))
          (W.map fun h => ∫ x, deriv (avarDistortion (1 / 2)) (cdf unitUniform x) *
            (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x))}) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂canonLaw unitUniform, Tendsto (fun n : ℕ =>
        dBL ((bayesWeightLaw (expMeasure 1) n).map fun w => Real.sqrt n *
          (distortionOfCDF (avarDistortion (1 / 2)) (exchEmpiricalCDF n ω w) -
            distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω)))
          (W.map fun h => ∫ x, deriv (avarDistortion (1 / 2)) (cdf unitUniform x) *
            (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x))) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂canonLaw unitUniform, Tendsto (fun n : ℕ =>
        dBL ((bayesWeightLaw (twoPointLaw (1 / 2) 1 3) n).map fun w => Real.sqrt n *
          (distortionOfCDF (avarDistortion (1 / 2)) (exchEmpiricalCDF n ω w) -
            distortionOfCDF (avarDistortion (1 / 2)) (empiricalCDF n ω)))
          (W.map fun h => 1 / 2 * ∫ x, deriv (avarDistortion (1 / 2)) (cdf unitUniform x) *
            (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x))) atTop (𝓝 0)) ∧
      (W.map fun h => ∫ x, deriv (avarDistortion (1 / 2)) (cdf unitUniform x) *
          (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x)) =
        gaussianReal 0 (5 / 48 : ℝ).toNNReal ∧
      (W.map fun h => 1 / 2 * ∫ x, deriv (avarDistortion (1 / 2)) (cdf unitUniform x) *
          (((1 + |x|) ^ 2)⁻¹ * boundedMeasurableEval ℝ h x)) =
        gaussianReal 0 (5 / 192 : ℝ).toNNReal ∧
      gaussianReal 0 (5 / 192 : ℝ).toNNReal ≠ gaussianReal 0 (5 / 48 : ℝ).toNNReal := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨hφc, hpos, hanti, hmono, hw⟩ := polySqWeight_props
  obtain ⟨hF, hFp⟩ := unitUniform_avar_data
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hG := abs_weightedIndicator_le (fun t => (hpos t).le) hanti hmono
  have hDon := isDonsker_weightedIndicatorClass unitUniform (fun t => (hpos t).le)
    (fun _ => hφc.continuousWithinAt) hφc.measurable memLp_polySqWeight_unitUniform hG
  obtain ⟨W, hW, hWt, hWG, -, -, hgauss, -⟩ := avar_empiricalCDF_weightedBridge_unitUniform
  have hae := measure_eq_zero_iff_ae_notMem.1 hFp
  have hd : ∀ᵐ x, HasStrictDerivAt (avarDistortion (1 / 2))
      (deriv (avarDistortion (1 / 2)) (cdf unitUniform x)) (cdf unitUniform x) :=
    hae.mono fun x hx => by
      have h := hasStrictDerivAt_avarDistortion hp hx
      rwa [← h.hasDerivAt.deriv] at h
  have hX2 : MemLp id 2 unitUniform :=
    memLp_id_of_weightedIndicator_le unitUniform hpos hw memLp_polySqWeight_unitUniform hG
  have hexp := distortionOfCDF_empiricalCDF_bayesBootstrap_map_weightedBridge unitUniform hpos
    (fun _ => hφc.continuousWithinAt) hφc.measurable memLp_polySqWeight_unitUniform hG
    (lipschitzWith_avarDistortion hp) hw hF hd (expMeasure 1) ae_nonneg_expMeasure_one
    (by rw [integral_id_expMeasure_one]; norm_num) lorentzNorm_expMeasure_one_ne_top hWt hWG
  obtain ⟨hstat, hout, has⟩ := hexp.2
    (by rw [integral_sq_expMeasure_one, integral_id_expMeasure_one]; norm_num)
  obtain ⟨hR0, hRm, hRl, hτ⟩ := twoPointLaw_half_one_three_bayes_data
  have htwo := (distortionOfCDF_empiricalCDF_bayesBootstrap_map_weightedBridge unitUniform hpos
    (fun _ => hφc.continuousWithinAt) hφc.measurable memLp_polySqWeight_unitUniform hG
    (lipschitzWith_avarDistortion hp) hw hF hd (twoPointLaw (1 / 2) 1 3) hR0
    (by rw [hRm]; norm_num) hRl hWt hWG).1
  rw [hτ] at htwo
  have hg4 := map_weightedBridge_sqrt_mul_distortionDeriv_eq_gaussianReal unitUniform
    hφc.measurable hpos hDon (lipschitzWith_avarDistortion hp) hw hF
    (hd.mono fun _ hx => hx.hasDerivAt.differentiableAt) hX2 (τ2 := 1 / 4) (by norm_num) hWt hWG
  rw [show √(1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num),
    distortionAsymVar_avar_unitUniform] at hg4
  refine ⟨W, hW, hWt, hWG, hstat, hout, has, htwo, hgauss, hg4.trans (by norm_num), fun h => ?_⟩
  have h' := congrArg (fun v : ℝ≥0 => (v : ℝ)) (gaussianReal_ext_iff.1 h).2
  simp only [Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 5 / 192),
    Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 5 / 48)] at h'
  norm_num at h'

end BayesExamples

end EmpiricalProcess
