/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.Anderson
import EmpiricalProcess.Statistics.ConvolutionInfinite

/-!
# Anderson's lemma and the asymptotic risk bound of §3.12

van der Vaart and Wellner (2023), Lemma 3.12.4 (p. 562) and the display on p. 563.

## Main declarations

* `andersonLemmaStatement`: the library's `Prop` `AndersonLemmaStatement B`
  (`EmpiricalProcess.Statistics.Convolution`) holds for every real normed space `B` with its
  Borel σ-field. It is the specialization to `Subconvex` losses of `anderson_lintegral_le`
  (`EmpiricalProcess.Probability.Anderson`), which also shows that the tightness of `W` is not
  needed.
* `liminf_risk_ge_of_measurable_general'`: the display on p. 563
  (`liminf E_{0*} ℓ(rₙ(Tₙ − κₙ(0))) ≥ E ℓ(G)` for regular estimators and subconvex `ℓ`) for
  arbitrary `H` and separable Banach `B`, with no hypothesis beyond the book's except the
  measurability of `rₙ(Tₙ − κₙ(0))`; it discharges Anderson's lemma in
  `liminf_risk_ge_of_measurable_general` (`EmpiricalProcess.Statistics.ConvolutionInfinite`).
* `liminf_risk_ge_of_regular_of_convolution`, `liminf_risk_ge_of_regular_outer_of_convolution`:
  `liminf_risk_ge_of_regular'` and `liminf_risk_ge_of_regular_outer'`
  (`EmpiricalProcess.Statistics.ContiguityBridge`) with Anderson's lemma discharged; the
  convolution theorem (`ConvolutionTheoremStatement`) is a hypothesis here and is discharged in
  `liminf_risk_ge_of_regular_general` and `liminf_risk_ge_of_regular_outer_general`
  (`EmpiricalProcess.Statistics.ConvolutionGeneral`).

The minimax theorem (Theorem 3.12.5, `MinimaxTheoremStatement`) is proved in
`EmpiricalProcess.Statistics.LocalMinimaxAsymptotic` (`minimaxTheoremStatement`).
-/

universe u v

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

/-- **Lemma 3.12.4 (Anderson's lemma)** (p. 562): `AndersonLemmaStatement B` holds for every
real normed space `B` with its Borel σ-field. The hypothesis that `W` is tight is not used
(see `EmpiricalProcess.anderson_lintegral_le` in `EmpiricalProcess.Probability.Anderson`, of
which this is the specialization to `Subconvex` losses). -/
theorem andersonLemmaStatement {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] : AndersonLemmaStatement B := by
  intro Ω' _ μ _ G W ℓ hℓ hG hGt hGauss hW _ hind
  exact anderson_lintegral_le hℓ.1 (fun c => hℓ.2 c) hG hGt hGauss hW hind

/-! ### Corollaries: the asymptotic risk bound of §3.12 -/

section Corollaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]

/-- **The display on p. 563** with only the convolution theorem (Theorem 3.12.2) as a
hypothesis: `liminf_risk_ge_of_regular'` with Anderson's lemma discharged. -/
theorem liminf_risk_ge_of_regular_of_convolution {𝒳 : ℕ → Type v} [∀ n, MeasurableSpace (𝒳 n)]
    (hconv : ConvolutionTheoremStatement H B 𝒳)
    {P : ∀ n, H → Measure (𝒳 n)} (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B}
    {L : Measure B} (hAN : AsymptoticallyNormal P) (hRP : RegularParameter κ κdot r)
    (hRE : RegularEstimator P κ r T L) {ℓ : B → ℝ} (hℓ : Subconvex ℓ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ : Measure Ω') (G : Ω' → B),
      IsProbabilityMeasure μ ∧ IsKappaGaussian κdot G μ ∧
      ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ liminf (fun n =>
        ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n 0))) ∂P n 0) atTop :=
  liminf_risk_ge_of_regular' hconv andersonLemmaStatement hP hAN hRP hRE hℓ

/-- `liminf_risk_ge_of_regular_of_convolution` with the outer risk `E*_0`. -/
theorem liminf_risk_ge_of_regular_outer_of_convolution {𝒳 : ℕ → Type v}
    [∀ n, MeasurableSpace (𝒳 n)] (hconv : ConvolutionTheoremStatement H B 𝒳)
    {P : ∀ n, H → Measure (𝒳 n)} (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B}
    {L : Measure B} (hAN : AsymptoticallyNormal P) (hRP : RegularParameter κ κdot r)
    (hRE : RegularEstimator P κ r T L) {ℓ : B → ℝ} (hℓ : Subconvex ℓ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ : Measure Ω') (G : Ω' → B),
      IsProbabilityMeasure μ ∧ IsKappaGaussian κdot G μ ∧
      ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ liminf (fun n =>
        outerLIntegral (P n 0) fun x => ENNReal.ofReal (ℓ (r n (T n x - κ n 0)))) atTop :=
  liminf_risk_ge_of_regular_outer' hconv andersonLemmaStatement hP hAN hRP hRE hℓ

/-- **The display on p. 563 for arbitrary `H`, unconditionally**: for asymptotically normal
experiments, a regular parameter, a regular estimator sequence with measurable
`rₙ(Tₙ − κₙ(0))` into a separable Banach space `B`, and subconvex `ℓ`,
`liminf E_{0*} ℓ(rₙ(Tₙ − κₙ(0))) ≥ E ℓ(G)` for the Gaussian `G` of the convolution theorem.
This is `liminf_risk_ge_of_measurable_general` with Anderson's lemma discharged; the
convolution and portmanteau theorems are already proved there. -/
theorem liminf_risk_ge_of_measurable_general' [SecondCountableTopology B] [CompleteSpace B]
    {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
    {P : ∀ n, H → Measure (𝒳 n)} [∀ n h, IsProbabilityMeasure (P n h)]
    (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0))
    {ℓ : B → ℝ} (hℓ : Subconvex ℓ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ : Measure Ω') (G : Ω' → B),
      IsProbabilityMeasure μ ∧ IsKappaGaussian κdot G μ ∧
      ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ liminf (fun n =>
        ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n 0))) ∂P n 0) atTop :=
  liminf_risk_ge_of_measurable_general andersonLemmaStatement hAN hRP hRE hZ hℓ

end Corollaries

end EmpiricalProcess
