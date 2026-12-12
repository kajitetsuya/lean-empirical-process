/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootWeightedIndexTheorem

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.2: panel maximum score

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 4.2 (pp. 2212–2213), Theorem 1,
displays (9) and (10) (p. 2210), and its Supplemental Material, Section A.3 (Condition PMS and
Corollary PMS, p. 21).

In the panel binary response model `Y_t = 1(X_t′β₀ + α + u_t ≥ 0)`, `t = 1, 2`, with
`β₀ = (1, θ₀′)′`, the data are `z = (Y₁, Y₂, x₁, x₂)` with `x₁ = X₁₂ − X₁₁ ∈ ℝ` and
`x₂ = X₂₂ − X₂₁` in a finite-dimensional real inner product space `E` (the paper: `ℝᵈ`), and the
panel maximum score estimator of Manski (1987) approximately maximizes `M̂ₙ` for

`m_PMS(z, θ) = y 1(x₁ + ⟪x₂, θ⟫ ≥ 0)`, `y = Y₂ − Y₁ ∈ {−1, 0, 1}` (`pmsCrit`).

It is the weighted single-index criterion `indexCrit` with the weight `w = y` (`|y| ≤ 1`), so
Theorem 1 follows from `weakConv_indexEstimator_argmax` and
`condWeakConvOuterProb_indexBootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootWeightedIndexTheorem`), which verify Condition CRA with
`qₙ = 1` as stated in Corollary PMS, with
`H₀ = H_PMS = −D²M_PMS(θ₀)` and `C₀ = C_PMS`,
`C_PMS(s, t) = E[ψ_PMS(x₂) min(|⟪x₂, s⟫|, |⟪x₂, t⟫|) 1(sgn ⟪x₂, s⟫ = sgn ⟪x₂, t⟫)]`,
`ψ_PMS(x₂) = E[y² | x₁, x₂] f_{x₁|x₂}(x₁ | x₂)` at `x₁ = −⟪x₂, θ₀⟫` (`indexCov` with the weighted
density `ψ` of `HasIndexWeightDensity`).

## Main declarations

* `pmsY`, `pmsX1`, `pmsX2`, `pmsCrit`.
* `weakConv_pmsEstimator_argmax`: **Theorem 1, display (9), for the panel maximum score
  estimator** (Corollary PMS with Theorem 1).
* `condWeakConvOuterProb_pmsBootstrap_argmax`: **Theorem 1, display (10), for the panel maximum
  score estimator**, for every `H̃ₙ →_P H_PMS`.

## Condition PMS in the form used

* (ii), density part: the law of `(x₁, x₂)` has a bounded conditional density `f(x₂, ·)` of `x₁`
  given `x₂`; `E‖x₂‖ < ∞`.
* (i): replaced by the weighted conditional density `ψ(v, t) = E[y² | x₁ = t, x₂ = v] f(v, t)`,
  bounded and continuous in `t` at `t = −⟪v, θ₀⟫` for almost every `x₂` (Condition PMS (i) asks
  for `E[y² | x₁, x₂]` continuous in `x₁`, which with a continuous density gives this).
* (iii): `Θ` compact and convex with `ball θ₀ η ⊆ Θ`.
* (iv): `M_PMS(θ) = E m_PMS(z, θ)` twice differentiable on `ball θ₀ η`, `D²M_PMS` continuous at
  `θ₀`, `H_PMS = −D²M_PMS(θ₀)` positive definite; `θ₀` the unique maximizer of `M_PMS` on `Θ`.

## Deviations

* The theorem is incomparable with the paper's: the density conditions are
  weaker than Condition PMS (no positivity of the density, no support condition,
  `E‖x₂‖ < ∞` instead of `E‖x₂‖² < ∞`, no differentiability of `E[y | x₁, x₂]`), but `Θ` is
  assumed convex (for the library's separability route), the identification of `θ₀` (from
  Manski (1987) in the paper, via the stationarity condition of Condition PMS (i)) is a
  hypothesis (`huniq`), and the limit process enters through its properties. The paper's
  representation `H_PMS = E[φ_PMS(x₂) x₂x₂′]`, `φ_PMS(x₂) = ∂_{x₁}E(y | x₁, x₂) f(x₁ | x₂)` at
  `x₁ = −⟪x₂, θ₀⟫`, is `indexHess_apply` (`EmpiricalProcess.Literature.CubeRootIndexCriterion`)
  under the regularity conditions there; it is not used here.
* The paper writes the observation as `z = (y, x₁, x₂)` with `y = Y₂ − Y₁`; here the binary
  outcomes `Y₁, Y₂` are kept in the data and `y` is computed (`pmsY`), which makes the bound
  `|y| ≤ 1` hold pointwise.
* Display (10) here holds for every consistent `H̃ₙ`. The example-specific kernel estimator
  `H̃ₙ^PMS` (p. 2213), its consistency and display (10) with it are
  `tendstoOuterProb_pmsKernelHess` and `condWeakConvOuterProb_pmsBootstrap_argmax_pmsKernelHess`
  (`EmpiricalProcess.Literature.CubeRootPanelMaxScoreKernelHessian`).
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The criterion -/

section Criterion

/-- The outcome difference `y = Y₂ − Y₁ ∈ {−1, 0, 1}` of a panel observation
`z = (Y₁, Y₂, x₁, x₂)`. -/
def pmsY (z : Bool × Bool × ℝ × E) : ℝ := (if z.2.1 then 1 else 0) - if z.1 then 1 else 0

/-- The regressor difference `x₁ = X₁₂ − X₁₁`. -/
def pmsX1 (z : Bool × Bool × ℝ × E) : ℝ := z.2.2.1

/-- The regressor difference `x₂ = X₂₂ − X₂₁`. -/
def pmsX2 (z : Bool × Bool × ℝ × E) : E := z.2.2.2

/-- **The panel maximum score criterion** `m_PMS(z, θ) = y 1(x₁ + ⟪x₂, θ⟫ ≥ 0)`
(Section 4.2, p. 2213). -/
noncomputable def pmsCrit (θ : E) (z : Bool × Bool × ℝ × E) : ℝ :=
  indexCrit pmsY pmsX1 pmsX2 θ z

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem abs_pmsY_le_one (z : Bool × Bool × ℝ × E) : |pmsY z| ≤ 1 := by
  unfold pmsY
  split_ifs <;> norm_num

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_pmsY : Measurable (pmsY (E := E)) := by
  unfold pmsY
  exact (Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
      measurable_const) measurable_const measurable_const).sub
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
      measurable_const)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_pmsX1 : Measurable (pmsX1 (E := E)) :=
  measurable_fst.comp (measurable_snd.comp measurable_snd)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_pmsX2 : Measurable (pmsX2 (E := E)) :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)

end Criterion

variable [MeasurableSpace E] [BorelSpace E]

/-! ### Theorem 1 for the panel maximum score estimator -/

section Theorem1

/-- **Theorem 1, display (9), for the panel maximum score estimator** (Cattaneo, Jansson and
Nagasawa (2020), Section 4.2, p. 2213, and Corollary PMS of the Supplemental Material, p. 21;
`qₙ = 1`, `rₙ = n^{1/3}`): for any approximate maximizer `θ̂ₙ ∈ Θ` of
`M̂ₙ(θ) = n⁻¹∑ᵢ yᵢ 1(x₁ᵢ + ⟪x₂ᵢ, θ⟫ ≥ 0)` (up to `o_P(rₙ⁻²)`), `n^{1/3}(θ̂ₙ − θ₀) ⇝ ŝ`, the almost
surely unique maximizer of `s ↦ G₀(s) − ½ s′H_PMS s`, with `G₀` a centred Gaussian process with
covariance `C_PMS = indexCov P pmsX2 ψ θ₀` and continuous paths. Conditions: Condition PMS in the
form of the module docstring.

**Literature input.** None.

**Non-vacuity.** `weakConv_pmsExample_argmax`
(`EmpiricalProcess.Literature.CubeRootPanelMaxScoreExample`): a concrete panel law with `d = 2`
in which `y = 0` with probability `1/2`, with a constructed limit process. -/
theorem weakConv_pmsEstimator_argmax (P : Measure (Bool × Bool × ℝ × E))
    [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt pmsX1 pmsX2)) f)
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    {ψ : E → ℝ → ℝ} (hψ : HasIndexWeightDensity P pmsY pmsX1 pmsX2 ψ)
    (hψm : Measurable (Function.uncurry ψ)) {Bψ : ℝ} (hψ0 : ∀ v t, 0 ≤ ψ v t)
    (hψB : ∀ v t, ψ v t ≤ Bψ) (hx2i : Integrable (fun z => ‖pmsX2 z‖) P)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ) (hψc : ∀ᵐ z ∂P, ContinuousAt (ψ (pmsX2 z)) (-⟪pmsX2 z, θ0⟫))
    {DM : E → E →L[ℝ] ℝ} {D2M : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, pmsCrit θ z ∂P) (DM θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) (hD2c : ContinuousAt D2M θ0)
    (hpd : ∀ h : E, h ≠ 0 → D2M θ0 h h < 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, pmsCrit θ z ∂P < ∫ z, pmsCrit θ0 z ∂P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (indexCov P pmsX2 ψ θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2M θ0 s s / 2 < G0 ω (sl ω) + D2M θ0 (sl ω) (sl ω) / 2)
    {θhat : ∀ n, (Fin n → Bool × Bool × ℝ × E) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, pmsCrit (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, pmsCrit θ (x i)}) atTop (𝓝 0)) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (P'.map sl) :=
  weakConv_indexEstimator_argmax P measurable_pmsY measurable_pmsX1 measurable_pmsX2
    abs_pmsY_le_one hd hf0 hfB hψ hψm hψ0 hψB hx2i hΘ hΘc hη hint hψc hDM hD2M hD2c hpd huniq
    hG0m hG0c hG0 hslm hsl hθhatΘ hnear

/-- **Theorem 1, display (10), for the panel maximum score estimator** (Cattaneo, Jansson and
Nagasawa (2020), p. 2210 and Section 4.2, and Corollary PMS of the Supplemental Material,
p. 21; `qₙ = 1`, `rₙ = n^{1/3}`): for i.i.d. panel data `Xᵢ ∼ P` on `(Ω, μ)`, a measurable
`θ̂ₙ ∈ Θ` maximizing `M̂ₙ` up to `o_P(rₙ⁻²)`, any `H̃ₙ →_P H_PMS = −D²M_PMS(θ₀)`, Efron's
resampling and a jointly measurable `θ̃*ₙ ∈ Θ` maximizing the reshaped bootstrap criterion
`M̃*ₙ(θ) = M̂*ₙ(θ) − M̂ₙ(θ) − ½(θ − θ̂ₙ)′H̃ₙ(θ − θ̂ₙ)` up to `o_P(rₙ⁻²)`,
`n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P ŝ` conditionally on the data, with `ŝ` the limit of display (9)
(`weakConv_pmsEstimator_argmax`). Conditions: those of display (9), the i.i.d. model, the
measurability of `θ̂ₙ` and `θ̃*ₙ`, and near maximization.

**Literature input.** None.

**Non-vacuity.** `condWeakConvOuterProb_pmsExample_bootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootPanelMaxScoreExample`). -/
theorem condWeakConvOuterProb_pmsBootstrap_argmax (P : Measure (Bool × Bool × ℝ × E))
    [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt pmsX1 pmsX2)) f)
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    {ψ : E → ℝ → ℝ} (hψ : HasIndexWeightDensity P pmsY pmsX1 pmsX2 ψ)
    (hψm : Measurable (Function.uncurry ψ)) {Bψ : ℝ} (hψ0 : ∀ v t, 0 ≤ ψ v t)
    (hψB : ∀ v t, ψ v t ≤ Bψ) (hx2i : Integrable (fun z => ‖pmsX2 z‖) P)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ) (hψc : ∀ᵐ z ∂P, ContinuousAt (ψ (pmsX2 z)) (-⟪pmsX2 z, θ0⟫))
    {DM : E → E →L[ℝ] ℝ} {D2M : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, pmsCrit θ z ∂P) (DM θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) (hD2c : ContinuousAt D2M θ0)
    (hpd : ∀ h : E, h ≠ 0 → D2M θ0 h h < 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, pmsCrit θ z ∂P < ∫ z, pmsCrit θ0 z ∂P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (indexCov P pmsX2 ψ θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2M θ0 s s / 2 < G0 ω (sl ω) + D2M θ0 (sl ω) (sl ω) / 2)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n)) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, pmsCrit (θhat n ω) (X i ω) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, pmsCrit θ (X i ω)}) atTop (𝓝 0))
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} (hH : TendstoOuterProb μ Ht atTop fun _ => -D2M θ0)
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω v, θt n ω v ∈ Θ)
    (hnearb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => pmsCrit θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => pmsCrit θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => pmsCrit θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => pmsCrit θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) θ}) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun v =>
        (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω v - θhat n ω)) atTop (P'.map sl) :=
  condWeakConvOuterProb_indexBootstrap_argmax P measurable_pmsY measurable_pmsX1
    measurable_pmsX2 abs_pmsY_le_one hd hf0 hfB hψ hψm hψ0 hψB hx2i hΘ hΘc hη hint hψc hDM
    hD2M hD2c hpd huniq hG0m hG0c hG0 hslm hsl hX hlawn hθhatm hθhatΘ hnear hH hθtm hθtΘ hnearb

end Theorem1

end CubeRoot

end EmpiricalProcess
