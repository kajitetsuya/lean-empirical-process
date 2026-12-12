/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.Contiguity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Convolution and minimax theorems

van der Vaart and Wellner (2023), §3.12, pp. 559–568.

The set-up (p. 559): `H` is a real inner product space (a linear subspace of a Hilbert space),
`Pₙ,ₕ` (`P n h`) probability measures on `𝒳 n`, parameters `κₙ(h)` (`κ n h`) in a Banach space
`B`, norming operators `rₙ : B → B` (linear maps `r n`), the derivative `κ̇ : H → B` (a continuous
linear map `κdot`), and estimators `Tₙ : 𝒳 n → B` (`T n`). Sequences are indexed by `n : ℕ` along
`atTop`. Laws on `B` are measures for the σ-field on `B`; the statements of the book's theorems
(`ConvolutionTheoremStatement`, `AndersonLemmaStatement`, `MinimaxTheoremStatement`) assume it is
the Borel σ-field (`BorelSpace B`), as the book does. Tightness of a law `L` is Mathlib's
`IsTightMeasureSet {L}`.

## Main declarations

* `AsymptoticallyNormal`, `RegularParameter`, `RegularEstimator`: the definitions on pp. 559–560.
* `IsKappaGaussian κdot G μ`: `G` is tight, Borel measurable and `b*G ~ N(0, ‖κ̇*b*‖²)` for every
  `b* ∈ B*`; here `‖κ̇*b*‖` is written as the operator norm of `b* ∘ κ̇ : H → ℝ`, which equals the
  norm of the adjoint `κ̇*b* ∈ H̄` (p. 560).
* `ConvolutionTheoremStatement` (Theorem 3.12.2, p. 561), `AndersonLemmaStatement`
  (Lemma 3.12.4, p. 562) and `MinimaxTheoremStatement` (Theorem 3.12.5, p. 563): the book's
  statements as `Prop`s. The convolution theorem is proved for arbitrary `H`, separable Banach
  `B` and measurable `rₙ(Tₙ − κₙ(0))` in `EmpiricalProcess.Statistics.ConvolutionInfinite`
  (`convolutionConclusion_of_asymptoticallyNormal_general`,
  `convolutionConclusion_of_measurable_general`); the finite-dimensional case is in
  `EmpiricalProcess.Statistics.ConvolutionProof`; `ConvolutionTheoremStatement` itself is proved
  (`convolutionTheoremStatement`, `EmpiricalProcess.Statistics.ConvolutionGeneral`), for every
  normed `B` and non-measurable `Tₙ`. `AndersonLemmaStatement` is proved (`andersonLemmaStatement`,
  `EmpiricalProcess.Statistics.AndersonRisk`, from `anderson_lintegral_le` in
  `EmpiricalProcess.Probability.Anderson`). `MinimaxTheoremStatement` is proved
  (`minimaxTheoremStatement`, `EmpiricalProcess.Statistics.LocalMinimaxAsymptotic`).
* `PortmanteauLSCStatement`: Theorem 1.3.4 (i) ⇒ (iv) (p. 17) for `[0, ∞]`-valued lower
  semicontinuous `f`, as a `Prop`; it is proved in `EmpiricalProcess.Statistics.ContiguityBridge`
  (`portmanteauLSCStatement`), which also gives the unconditional `liminf_risk_ge_of_regular'`.
* `Subconvex`, `WeakSubconvex B'` (`τ(B')`-subconvex, p. 563), `AsymptoticallyMeasurableFor B'`
  (asymptotically `B'`-measurable, p. 563), `weakTopology B'` (`τ(B')`).
* Proved: `Subconvex.lowerSemicontinuous` (p. 563); `WeakSubconvex.subconvex`;
  `weakSubconvex_top_iff_subconvex` (Problem 3.12.3 and Example 3.12.6: `τ(B*)`-subconvex is
  subconvex); `liminf_risk_ge_of_regular` (the display on p. 563: for regular `Tₙ` and
  subconvex `ℓ`, `liminf E_{0*} ℓ(rₙ(Tₙ − κₙ(0))) ≥ E ℓ(G)` with inner risks, from the
  convolution theorem, Anderson's lemma and the portmanteau theorem as hypotheses; the latter
  two are discharged in `liminf_risk_ge_of_regular_of_convolution`,
  `EmpiricalProcess.Statistics.AndersonRisk`) and its outer-risk form
  `liminf_risk_ge_of_regular_outer`; `MinimaxTheoremStatement.outer` (the
  minimax bound with outer risks from the one with inner risks);
  `asymptoticallyNormal_of_ae_eq_exp`; `dyadicLoss_le`,
  `tendsto_dyadicLoss` (the approximation `0 ≤ 2⁻ʳ ∑ᵢ₌₁^{2²ʳ} 1{ℓ > i2⁻ʳ} → ℓ` in step (b) of
  the proof of Theorem 3.12.5, p. 564); `integral_centered_mul` (the identity
  `P(κ̇*π_f)h = Pfh = P(f − Pf)h` of §3.12.1, p. 567).

## Related results

* Theorem 3.12.2 as stated: `convolutionTheoremStatement` in
  `EmpiricalProcess.Statistics.ConvolutionGeneral`. Part (a):
  `EmpiricalProcess.Statistics.ConvolutionProof`, by analytic continuation of the tilted identity
  (3.12.3) in place of the book's averaging over `a ~ N_k(0, λ⁻¹I)`. Part (b), for arbitrary
  `H`, separable Banach `B` and measurable `rₙ(Tₙ − κₙ(0))`:
  `convolutionConclusion_of_asymptoticallyNormal_general` in
  `EmpiricalProcess.Statistics.ConvolutionInfinite`. The book's form of part (b), in which every
  weak limit point of the net of finite-dimensional stages satisfies the conclusion, in the same
  setting: `tendsto_convolutionStages` in `EmpiricalProcess.Statistics.ConvolutionLimitPoints`,
  which also shows that the net converges.
* Theorem 3.12.5 as stated (asymptotically `B'`-measurable estimators, arbitrary `H`, any
  normed `B`): `minimaxTheoremStatement` in `EmpiricalProcess.Statistics.LocalMinimaxAsymptotic`;
  the measurable cases are `lintegral_le_minimaxRisk_general` in
  `EmpiricalProcess.Statistics.LocalMinimaxIncomplete` and `minimax_of_isTight` in
  `EmpiricalProcess.Statistics.LocalMinimaxNonsep`.
* Lemma 3.12.4: `andersonLemmaStatement` in `EmpiricalProcess.Statistics.AndersonRisk`.
* Example 3.12.8, for `q` bounded below by a positive constant:
  `EmpiricalProcess.Statistics.LocalMinimaxBoundedFunctions`.
* The "every limit point" form of part (b) of Theorem 3.12.2 for nonseparable Banach `B` and
  non-measurable `Tₙ`: `convolution_everyLimitPoint` in
  `EmpiricalProcess.Statistics.ConvolutionLimitPointsGeneral`.
* Example 3.12.1 and Problem 3.12.2: `EmpiricalProcess.Statistics.ConvolutionIID`, with a
  regular estimator in `EmpiricalProcess.Statistics.ConvolutionParametricEstimator`.
* Problem 3.12.1: the convolution half in `EmpiricalProcess.Statistics.ConvolutionCone`, the
  minimax half in `EmpiricalProcess.Statistics.LocalMinimaxCone`.
* Convergence of the whole net of stages in part (b) of Theorem 3.12.2 for nonseparable `B`:
  `EmpiricalProcess.Statistics.ConvolutionStageNet`.
* Example 3.12.7: `EmpiricalProcess.Statistics.LocalMinimaxSkorokhod` (the representation of the
  dual of `D[a, b]`, which the book cites, is a hypothesis there).

## Not formalized

The monotonicity `ℓ_r ↑` in step (b) of the proof of Theorem 3.12.5; §3.12.1 beyond the
covariance identity (regularity and efficiency of the empirical distribution need
Theorem 3.11.12). Problem 3.12.4 is formalized in the book's form, for uniformly tight families
in any topological additive group, in `EmpiricalProcess.Statistics.ConvolutionFactorTight`; that
`W = 0` for optimal regular estimators (p. 562), with the sample mean as an example, is in
`EmpiricalProcess.Statistics.ConvolutionEfficiency`.
-/

universe u v w w'

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

section Setup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Asymptotically (shift) normal experiments** (p. 559): there are processes `Δₙ,ₕ` with
`log dPₙ,ₕ/dPₙ,₀ = Δₙ,ₕ − ½‖h‖²` and `Δₙ,ₕ ⇝ Δₕ` marginally under `Pₙ,₀`, where `Δ` is the
iso-Gaussian process (`EΔₕ₁Δₕ₂ = ⟨h₁, h₂⟩`).

In the book `Δₙ,ₕ` is extended-real, with `Δₙ,ₕ = −∞` where `dPₙ,ₕ/dPₙ,₀ = 0`. Here `Δₙ,ₕ` is
real: the identity (written with `exp`) is required `Pₙ,₀`-almost surely on `{dPₙ,ₕ/dPₙ,₀ > 0}`,
and `Pₙ,₀(dPₙ,ₕ/dPₙ,₀ = 0) → 0` for every `h`. Since the marginal limits are real, this is
equivalent to the book's definition (an extended-real net converging weakly to a real limit puts
vanishing mass on `−∞`, and changing `Δₙ,ₕ` on sets of vanishing probability does not affect weak
convergence). The stronger form with the identity everywhere is
`asymptoticallyNormal_of_ae_eq_exp`.

The marginal limits are written as: for every finite family `h₁, …, hₖ`, `(Δₙ,ₕⱼ)ⱼ` converges
weakly in `ℝᵏ` to a law whose every linear combination `∑ aⱼ yⱼ` is `N(0, ‖∑ aⱼ hⱼ‖²)` (the
Cramér–Wold description of the centered Gaussian law with covariance `⟨hᵢ, hⱼ⟩`). -/
def AsymptoticallyNormal (P : ∀ n, H → Measure (𝒳 n)) : Prop :=
  ∃ Δ : ∀ n, H → 𝒳 n → ℝ,
    (∀ n h, ∀ᵐ x ∂P n 0, 0 < likelihoodRatio (P n h) (P n 0) x →
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2)) ∧
    (∀ h, Tendsto (fun n => P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0}) atTop (𝓝 0)) ∧
    ∀ (k : ℕ) (hs : Fin k → H), ∃ ν : Measure (Fin k → ℝ), IsProbabilityMeasure ν ∧
      WeakConv (fun n => P n 0) (fun n x j => Δ n (hs j) x) atTop ν ∧
      ∀ a : Fin k → ℝ, ν.map (fun y => ∑ j, a j * y j) = gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2)

/-- The real-valued form of asymptotic normality, with `dPₙ,ₕ/dPₙ,₀ = exp(Δₙ,ₕ − ½‖h‖²)`
`Pₙ,₀`-almost surely (so `dPₙ,ₕ/dPₙ,₀ > 0` almost surely), implies `AsymptoticallyNormal`. -/
theorem asymptoticallyNormal_of_ae_eq_exp {P : ∀ n, H → Measure (𝒳 n)} (Δ : ∀ n, H → 𝒳 n → ℝ)
    (hLR : ∀ n h, ∀ᵐ x ∂P n 0,
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
    (hΔ : ∀ (k : ℕ) (hs : Fin k → H), ∃ ν : Measure (Fin k → ℝ), IsProbabilityMeasure ν ∧
      WeakConv (fun n => P n 0) (fun n x j => Δ n (hs j) x) atTop ν ∧
      ∀ a : Fin k → ℝ, ν.map (fun y => ∑ j, a j * y j) = gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2)) :
    AsymptoticallyNormal P := by
  refine ⟨Δ, fun n h => (hLR n h).mono fun x hx _ => hx, fun h => ?_, hΔ⟩
  have h0 : ∀ n, P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0} = 0 := fun n =>
    measure_mono_null (fun x (hx : likelihoodRatio (P n h) (P n 0) x = 0) =>
      show ¬ likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2) from
        fun hx' => by rw [hx] at hx'; exact (Real.exp_pos _).ne hx') (ae_iff.1 (hLR n h))
  simp only [h0]
  exact tendsto_const_nhds

/-- **Regular parameters** (p. 559): `rₙ(κₙ(h) − κₙ(0)) → κ̇(h)` for every `h`. -/
def RegularParameter (κ : ∀ _ : ℕ, H → B) (κdot : H →L[ℝ] B) (r : ℕ → B →ₗ[ℝ] B) : Prop :=
  ∀ h, Tendsto (fun n => r n (κ n h - κ n 0)) atTop (𝓝 (κdot h))

/-- **Regular estimators** (p. 560): `rₙ(Tₙ − κₙ(h)) ⇝ L` under `Pₙ,ₕ` for every `h`, for a fixed
tight Borel probability measure `L`. The definition makes sense for any σ-field on `B`; it is
the book's when `B` carries its Borel σ-field (`BorelSpace B`). -/
def RegularEstimator (P : ∀ n, H → Measure (𝒳 n)) (κ : ∀ _ : ℕ, H → B) (r : ℕ → B →ₗ[ℝ] B)
    (T : ∀ n, 𝒳 n → B) (L : Measure B) : Prop :=
  IsProbabilityMeasure L ∧ IsTightMeasureSet {L} ∧
    ∀ h, WeakConv (fun n => P n h) (fun n x => r n (T n x - κ n h)) atTop L

/-- `G` is a tight Borel measurable Gaussian element with `b*G ~ N(0, ‖κ̇*b*‖²)` for every
`b* ∈ B*` (Theorem 3.12.2, p. 561). `‖κ̇*b*‖` is the operator norm of `b* ∘ κ̇`. "Borel
measurable" is the book's when `B` carries its Borel σ-field (`BorelSpace B`). -/
def IsKappaGaussian {Ω' : Type*} [MeasurableSpace Ω'] (κdot : H →L[ℝ] B) (G : Ω' → B)
    (μ : Measure Ω') : Prop :=
  Measurable G ∧ IsTightMeasureSet {μ.map G} ∧
    ∀ b : B →L[ℝ] ℝ, μ.map (fun ω => b (G ω)) = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2)

/-- The conclusion of the **convolution theorem** (Theorem 3.12.2, p. 561): `L` is the law of
`G + W` for independent, tight, Borel measurable `G` and `W` with `G` as in
`IsKappaGaussian`, and the law of `G` concentrates on the closure of `κ̇(H)`. That `G + W` is
measurable (it is, as a sum of tight Borel elements) is made explicit. -/
def ConvolutionConclusion (κdot : H →L[ℝ] B) (L : Measure B) : Prop :=
  ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ : Measure Ω') (G W : Ω' → B),
    IsProbabilityMeasure μ ∧ IsKappaGaussian κdot G μ ∧ Measurable W ∧
    IsTightMeasureSet {μ.map W} ∧ IndepFun G W μ ∧ AEMeasurable (fun ω => G ω + W ω) μ ∧
    μ.map (fun ω => G ω + W ω) = L ∧ ∀ᵐ ω ∂μ, G ω ∈ closure (range κdot)

variable (H B 𝒳) in
/-- **Theorem 3.12.2 (convolution theorem)** (p. 561), as a `Prop`: for asymptotically normal
experiments and regular parameters and estimators, the limit law `L` of `rₙ(Tₙ − κₙ(0))` is the
law of `G + W` as in `ConvolutionConclusion`. Proved: `convolutionTheoremStatement`
(`EmpiricalProcess.Statistics.ConvolutionGeneral`). -/
def ConvolutionTheoremStatement [BorelSpace B] : Prop :=
  ∀ (P : ∀ n, H → Measure (𝒳 n)), (∀ n h, IsProbabilityMeasure (P n h)) →
    ∀ (κ : ∀ _ : ℕ, H → B) (κdot : H →L[ℝ] B) (r : ℕ → B →ₗ[ℝ] B) (T : ∀ n, 𝒳 n → B)
      (L : Measure B), AsymptoticallyNormal P → RegularParameter κ κdot r →
      RegularEstimator P κ r T L → ConvolutionConclusion κdot L

/-- **Subconvex** maps (p. 562): `ℓ ≥ 0` and every sublevel set `{y : ℓ(y) ≤ c}` is closed, convex
and symmetric. -/
def Subconvex (ℓ : B → ℝ) : Prop :=
  (∀ y, 0 ≤ ℓ y) ∧ ∀ c : ℝ, IsClosed {y | ℓ y ≤ c} ∧ Convex ℝ {y | ℓ y ≤ c} ∧
    ∀ y, ℓ y ≤ c → ℓ (-y) ≤ c

omit [MeasurableSpace B] in
/-- A subconvex map is lower semicontinuous (p. 563). -/
theorem Subconvex.lowerSemicontinuous {ℓ : B → ℝ} (h : Subconvex ℓ) : LowerSemicontinuous ℓ :=
  lowerSemicontinuous_iff_isClosed_preimage.2 fun c => (h.2 c).1

variable (B) in
/-- **Lemma 3.12.4 (Anderson's lemma)** (p. 562), as a `Prop`: for subconvex `ℓ`, a tight,
zero-mean, Borel measurable Gaussian `G` and a tight Borel measurable `W` independent of `G`,
`E ℓ(G + W) ≥ E ℓ(G)`. Gaussianity of `G` is: every `b*G` is `N(0, σ²)` for some `σ²`. The
expectations are lower integrals (`∫⁻` of a possibly non-measurable integrand). -/
def AndersonLemmaStatement [BorelSpace B] : Prop :=
  ∀ (Ω' : Type u) [MeasurableSpace Ω'] (μ : Measure Ω') [IsProbabilityMeasure μ] (G W : Ω' → B)
    (ℓ : B → ℝ), Subconvex ℓ → Measurable G → IsTightMeasureSet {μ.map G} →
    (∀ b : B →L[ℝ] ℝ, ∃ σ : ℝ≥0, μ.map (fun ω => b (G ω)) = gaussianReal 0 σ) →
    Measurable W → IsTightMeasureSet {μ.map W} → IndepFun G W μ →
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (ℓ (G ω + W ω)) ∂μ

end Setup

section Portmanteau

variable (D : Type v) [PseudoMetricSpace D] [MeasurableSpace D]

/-- **Theorem 1.3.4 (portmanteau), (i) ⇒ (iv)** (p. 17), as a `Prop` (a Part 1 result not yet in
the library): if `Xα ⇝ L` with `L` a Borel probability measure on a metric space, then
`liminf E_* f(Xα) ≥ ∫ f dL` for every lower semicontinuous `f` bounded below. It is stated for
`[0, ∞]`-valued `f` (a real `f` bounded below is such a map after adding a constant); the inner
expectation `E_*` is the lower integral `∫⁻` of a possibly non-measurable integrand. -/
def PortmanteauLSCStatement : Prop :=
  ∀ {ι : Type w} {Ω : ι → Type w'} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → D) (l : Filter ι) (L : Measure D), (∀ i, IsProbabilityMeasure (μ i)) →
    IsProbabilityMeasure L → BorelSpace D → WeakConv μ X l L →
    ∀ f : D → ℝ≥0∞, LowerSemicontinuous f →
      ∫⁻ x, f x ∂L ≤ liminf (fun i => ∫⁻ ω, f (X i ω) ∂μ i) l

end Portmanteau

section Minimax

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]
  {𝒳 : ℕ → Type v} [∀ n, MeasurableSpace (𝒳 n)]

/-- The weak topology `τ(B')` on `B` induced by the maps `b' ∈ B'` (p. 563). -/
@[instance_reducible]
def weakTopology (B' : Submodule ℝ (B →L[ℝ] ℝ)) : TopologicalSpace B :=
  ⨅ (b : B →L[ℝ] ℝ) (_ : b ∈ B'), TopologicalSpace.induced b inferInstance

/-- **`τ(B')`-subconvex** maps (p. 563): `ℓ ≥ 0` and every sublevel set is `τ(B')`-closed,
convex and symmetric. The book's definition on p. 563 does not repeat `ℓ ≥ 0` (its subconvex maps
on p. 562 are nonnegative). The requirement is no loss of generality: the sublevel set
`{ℓ ≤ ℓ(y)}` is convex, symmetric and contains `y`, hence `0`, so `ℓ ≥ ℓ(0)`, and replacing `ℓ` by
`ℓ − ℓ(0)` shifts both sides of the minimax inequality by the constant `ℓ(0)`. -/
def WeakSubconvex (B' : Submodule ℝ (B →L[ℝ] ℝ)) (ℓ : B → ℝ) : Prop :=
  (∀ y, 0 ≤ ℓ y) ∧ ∀ c : ℝ, IsClosed[weakTopology B'] {y | ℓ y ≤ c} ∧
    Convex ℝ {y | ℓ y ≤ c} ∧ ∀ y, ℓ y ≤ c → ℓ (-y) ≤ c

/-- **Asymptotically `B'`-measurable** maps (p. 563): `E* f(Zₙ) − E_* f(Zₙ) → 0` for every
`f(y) = g(b'₁y, …, b'ₖy)` with `b'ⱼ ∈ B'` and `g : ℝᵏ → ℝ` bounded and continuous. In the
minimax theorem `Zₙ = rₙ(Tₙ − κₙ(0))` under `Pₙ,₀`. -/
def AsymptoticallyMeasurableFor (B' : Submodule ℝ (B →L[ℝ] ℝ)) (μ : ∀ n, Measure (𝒳 n))
    (Z : ∀ n, 𝒳 n → B) : Prop :=
  ∀ (k : ℕ) (b : Fin k → B →L[ℝ] ℝ), (∀ j, b j ∈ B') → ∀ g : (Fin k → ℝ) →ᵇ ℝ,
    Tendsto (fun n => outerExp (μ n) (fun x => g fun j => b j (Z n x)) -
      innerExp (μ n) (fun x => g fun j => b j (Z n x))) atTop (𝓝 0)

variable (H B 𝒳) in
/-- **Theorem 3.12.5 (minimax theorem)** (p. 563), as a `Prop`. Let the experiments be
asymptotically normal and the parameters regular, and suppose a tight Borel measurable Gaussian
`G` as in the convolution theorem exists. Let `B'` be a subspace of `B*` separating the points
of `B`. Then for every asymptotically `B'`-measurable estimator sequence `Tₙ` and every
`τ(B')`-subconvex `ℓ`,
`sup_{I ⊆ H finite} liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h))) ≥ E ℓ(G)`.
Risks are inner integrals `E_{h*}` in `[0, ∞]`: the lower integral `∫⁻` of the possibly
non-measurable integrand, so that unbounded `ℓ` is allowed. The weaker form with outer risks
`E*_h` is `MinimaxTheoremStatement.outer`. The laws on `B` are Borel (`BorelSpace B`). Proved:
`minimaxTheoremStatement` (`EmpiricalProcess.Statistics.LocalMinimaxAsymptotic`). -/
def MinimaxTheoremStatement [BorelSpace B] : Prop :=
  ∀ (P : ∀ n, H → Measure (𝒳 n)), (∀ n h, IsProbabilityMeasure (P n h)) →
    ∀ (κ : ∀ _ : ℕ, H → B) (κdot : H →L[ℝ] B) (r : ℕ → B →ₗ[ℝ] B) (T : ∀ n, 𝒳 n → B)
      (B' : Submodule ℝ (B →L[ℝ] ℝ)), (∀ y : B, y ≠ 0 → ∃ b ∈ B', b y ≠ 0) →
    ∀ (Ω' : Type u) [MeasurableSpace Ω'] (μ : Measure Ω') (G : Ω' → B) (ℓ : B → ℝ),
      AsymptoticallyNormal P → RegularParameter κ κdot r → IsProbabilityMeasure μ →
      IsKappaGaussian κdot G μ →
      AsymptoticallyMeasurableFor B' (fun n => P n 0) (fun n x => r n (T n x - κ n 0)) →
      WeakSubconvex B' ℓ →
      ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ ⨆ I : Finset H, liminf (fun n => ⨆ h ∈ I,
        ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n h))) ∂P n h) atTop

/-- The minimax theorem with outer risks `E*_h` follows from the one with inner risks, since
`E_{h*} ≤ E*_h`. -/
theorem MinimaxTheoremStatement.outer [BorelSpace B] (hmm : MinimaxTheoremStatement H B 𝒳)
    {P : ∀ n, H → Measure (𝒳 n)} (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B}
    {B' : Submodule ℝ (B →L[ℝ] ℝ)} (hB' : ∀ y : B, y ≠ 0 → ∃ b ∈ B', b y ≠ 0)
    {Ω' : Type u} [MeasurableSpace Ω'] {μ : Measure Ω'} {G : Ω' → B} {ℓ : B → ℝ}
    (hAN : AsymptoticallyNormal P) (hRP : RegularParameter κ κdot r) (hμ : IsProbabilityMeasure μ)
    (hG : IsKappaGaussian κdot G μ)
    (hAM : AsymptoticallyMeasurableFor B' (fun n => P n 0) (fun n x => r n (T n x - κ n 0)))
    (hℓ : WeakSubconvex B' ℓ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ ⨆ I : Finset H, liminf (fun n => ⨆ h ∈ I,
      outerLIntegral (P n h) fun x => ENNReal.ofReal (ℓ (r n (T n x - κ n h)))) atTop := by
  refine (hmm P hP κ κdot r T B' hB' Ω' μ G ℓ hAN hRP hμ hG hAM hℓ).trans ?_
  refine iSup_mono fun I => liminf_le_liminf (Eventually.of_forall fun n => ?_)
  exact iSup₂_mono fun h _ => lintegral_le_outerLIntegral _ _

omit [MeasurableSpace B] in
theorem le_weakTopology (B' : Submodule ℝ (B →L[ℝ] ℝ)) :
    (inferInstance : TopologicalSpace B) ≤ weakTopology B' :=
  le_iInf₂ fun b _ => continuous_iff_le_induced.1 b.continuous

omit [MeasurableSpace B] in
/-- A `τ(B')`-subconvex map is subconvex, since `τ(B')` is coarser than the norm topology. -/
theorem WeakSubconvex.subconvex {B' : Submodule ℝ (B →L[ℝ] ℝ)} {ℓ : B → ℝ}
    (h : WeakSubconvex B' ℓ) : Subconvex ℓ :=
  ⟨h.1, fun c => ⟨(h.2 c).1.mono (le_weakTopology B'), (h.2 c).2⟩⟩

omit [MeasurableSpace B] in
/-- **Problem 3.12.3 and Example 3.12.6** (pp. 565, 568): a convex set is norm closed iff it is
weakly closed, so `τ(B*)`-subconvex is the same as subconvex. The proof is the Hahn–Banach
separation the book's hint suggests. -/
theorem weakSubconvex_top_iff_subconvex {ℓ : B → ℝ} : WeakSubconvex ⊤ ℓ ↔ Subconvex ℓ := by
  refine ⟨WeakSubconvex.subconvex, fun h => ⟨h.1, fun c => ⟨?_, (h.2 c).2⟩⟩⟩
  set C := {y | ℓ y ≤ c}
  refine @IsClosed.mk B (weakTopology ⊤) C ?_
  refine (@isOpen_iff_forall_mem_open B (weakTopology ⊤) Cᶜ).2 fun x hx => ?_
  obtain ⟨f, u, hfC, hfx⟩ := geometric_hahn_banach_closed_point (h.2 c).2.1 (h.2 c).1 hx
  have hf : Continuous[weakTopology ⊤, _] f :=
    continuous_iInf_dom (i := f) (continuous_iInf_dom (i := Submodule.mem_top)
      continuous_induced_dom)
  refine ⟨f ⁻¹' Ioi u, fun z (hz : u < f z) hzC => (hfC z hzC).not_gt hz, ?_, hfx⟩
  exact @Continuous.isOpen_preimage B ℝ (weakTopology ⊤) _ _ hf _ isOpen_Ioi

end Minimax

section Corollary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {𝒳 : ℕ → Type v} [∀ n, MeasurableSpace (𝒳 n)]

/-- **The display on p. 563**: for a regular estimator sequence and a subconvex `ℓ`,
`liminf E_{0*} ℓ(rₙ(Tₙ − κₙ(0))) ≥ E ℓ(G)`, with `G` the Gaussian component of the convolution
theorem. The risk `E_{0*}` is the inner integral (the lower integral `∫⁻`). The book combines the
portmanteau theorem, Anderson's lemma and the convolution theorem; here these three enter as
hypotheses. The portmanteau hypothesis is discharged in `liminf_risk_ge_of_regular'`
(`EmpiricalProcess.Statistics.ContiguityBridge`); the outer-risk form is
`liminf_risk_ge_of_regular_outer`. -/
theorem liminf_risk_ge_of_regular (hconv : ConvolutionTheoremStatement H B 𝒳)
    (hand : AndersonLemmaStatement B) (hport : PortmanteauLSCStatement.{u, 0, v} B)
    {P : ∀ n, H → Measure (𝒳 n)} (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B}
    {L : Measure B} (hAN : AsymptoticallyNormal P) (hRP : RegularParameter κ κdot r)
    (hRE : RegularEstimator P κ r T L) {ℓ : B → ℝ} (hℓ : Subconvex ℓ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ : Measure Ω') (G : Ω' → B),
      IsProbabilityMeasure μ ∧ IsKappaGaussian κdot G μ ∧
      ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ liminf (fun n =>
        ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n 0))) ∂P n 0) atTop := by
  obtain ⟨Ω', mΩ, μ, G, W, hμ, hG, hW, hWt, hind, hGW, hlaw, -⟩ :=
    hconv P hP κ κdot r T L hAN hRP hRE
  refine ⟨Ω', mΩ, μ, G, hμ, hG, ?_⟩
  have hf : LowerSemicontinuous fun y => ENNReal.ofReal (ℓ y) :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous hℓ.lowerSemicontinuous
      fun _ _ h => ENNReal.ofReal_le_ofReal h
  have hL : IsProbabilityMeasure L := hRE.1
  have h1 := hport (fun n => P n 0) (fun n x => r n (T n x - κ n 0)) atTop L (fun n => hP n 0)
    hL inferInstance (hRE.2.2 0) _ hf
  calc ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (ℓ (G ω + W ω)) ∂μ :=
        hand Ω' μ G W ℓ hℓ hG.1 hG.2.1 (fun b => ⟨_, hG.2.2 b⟩) hW hWt hind
    _ = ∫⁻ y, ENNReal.ofReal (ℓ y) ∂L := by
        rw [← hlaw, lintegral_map' hf.measurable.aemeasurable hGW]
    _ ≤ _ := h1

/-- `liminf_risk_ge_of_regular` with the outer risk `E*_0`, which is larger than `E_{0*}`. -/
theorem liminf_risk_ge_of_regular_outer (hconv : ConvolutionTheoremStatement H B 𝒳)
    (hand : AndersonLemmaStatement B) (hport : PortmanteauLSCStatement.{u, 0, v} B)
    {P : ∀ n, H → Measure (𝒳 n)} (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B}
    {L : Measure B} (hAN : AsymptoticallyNormal P) (hRP : RegularParameter κ κdot r)
    (hRE : RegularEstimator P κ r T L) {ℓ : B → ℝ} (hℓ : Subconvex ℓ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ : Measure Ω') (G : Ω' → B),
      IsProbabilityMeasure μ ∧ IsKappaGaussian κdot G μ ∧
      ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ liminf (fun n =>
        outerLIntegral (P n 0) fun x => ENNReal.ofReal (ℓ (r n (T n x - κ n 0)))) atTop := by
  obtain ⟨Ω', mΩ, μ, G, hμ, hG, h⟩ :=
    liminf_risk_ge_of_regular hconv hand hport hP hAN hRP hRE hℓ
  exact ⟨Ω', mΩ, μ, G, hμ, hG, h.trans
    (liminf_le_liminf (Eventually.of_forall fun n => lintegral_le_outerLIntegral _ _))⟩

end Corollary

section Dyadic

/-- The dyadic approximation of step (b) of the proof of Theorem 3.12.5 (p. 564):
`2⁻ʳ ∑_{i=1}^{2^{2r}} 1{x > i 2⁻ʳ}`, written with the equivalent condition `i < 2ʳ x`. Applied to
`x = ℓ(y)` it is `ℓ_r(y)`. -/
noncomputable def dyadicStep (r : ℕ) (x : ℝ) : ℝ :=
  (2 ^ r : ℝ)⁻¹ * ((Finset.Icc 1 (4 ^ r)).filter fun i : ℕ => (i : ℝ) < 2 ^ r * x).card

theorem dyadicStep_nonneg (r : ℕ) (x : ℝ) : 0 ≤ dyadicStep r x := by
  unfold dyadicStep; positivity

theorem natCeil_sub_one_le {w : ℝ} (hw : 0 ≤ w) : ((⌈w⌉₊ - 1 : ℕ) : ℝ) ≤ w := by
  rcases Nat.eq_zero_or_pos ⌈w⌉₊ with h0 | h0
  · rw [h0]; simpa using hw
  · rw [Nat.cast_sub h0, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hw]

/-- `0 ≤ ℓ_r ≤ ℓ` (p. 564). -/
theorem dyadicStep_le (r : ℕ) {x : ℝ} (hx : 0 ≤ x) : dyadicStep r x ≤ x := by
  unfold dyadicStep
  set w := (2 ^ r : ℝ) * x
  have hsub : (Finset.Icc 1 (4 ^ r)).filter (fun i : ℕ => (i : ℝ) < w) ⊆
      Finset.Icc 1 (⌈w⌉₊ - 1) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    have : i < ⌈w⌉₊ := Nat.lt_ceil.2 hi.2
    omega
  have hcard : (((Finset.Icc 1 (4 ^ r)).filter fun i : ℕ => (i : ℝ) < w).card : ℝ) ≤ w := by
    refine le_trans ?_ (natCeil_sub_one_le (by positivity))
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  calc (2 ^ r : ℝ)⁻¹ * (((Finset.Icc 1 (4 ^ r)).filter fun i : ℕ => (i : ℝ) < w).card : ℝ)
      ≤ (2 ^ r : ℝ)⁻¹ * w := by gcongr
    _ = x := by rw [← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul]

/-- `x − 2⁻ʳ ≤ ℓ_r` once `x ≤ 2ʳ`. -/
theorem sub_le_dyadicStep (r : ℕ) {x : ℝ} (hxr : x ≤ 2 ^ r) :
    x - (2 ^ r : ℝ)⁻¹ ≤ dyadicStep r x := by
  unfold dyadicStep
  set w := (2 ^ r : ℝ) * x
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  have hw4 : w ≤ ((4 ^ r : ℕ) : ℝ) := by
    rw [Nat.cast_pow, show ((4 : ℕ) : ℝ) = 2 * 2 by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_left hxr h2.le
  have hsub : Finset.Icc 1 (⌈w⌉₊ - 1) ⊆
      (Finset.Icc 1 (4 ^ r)).filter (fun i : ℕ => (i : ℝ) < w) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    have hc : ⌈w⌉₊ ≤ 4 ^ r := Nat.ceil_le.2 hw4
    exact ⟨⟨hi.1, by omega⟩, Nat.lt_ceil.1 (by omega)⟩
  have hcard : w - 1 ≤ (((Finset.Icc 1 (4 ^ r)).filter fun i : ℕ => (i : ℝ) < w).card : ℝ) := by
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    have h' : ((⌈w⌉₊ - 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 (4 ^ r)).filter fun i : ℕ => (i : ℝ) < w).card : ℝ) := by
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos ⌈w⌉₊ with h0 | h0
    · have : w ≤ 0 := Nat.ceil_eq_zero.1 h0
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
        (((Finset.Icc 1 (4 ^ r)).filter fun i : ℕ => (i : ℝ) < w).card : ℝ))]
    · rw [Nat.cast_sub h0, Nat.cast_one] at h'
      linarith [Nat.le_ceil w]
  calc x - (2 ^ r : ℝ)⁻¹ = (2 ^ r : ℝ)⁻¹ * (w - 1) := by
        rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul, mul_one]
    _ ≤ _ := by gcongr

/-- `ℓ_r → ℓ` pointwise (p. 564, "`ℓ_r ↑ ℓ`"; the monotonicity in `r` is not formalized). -/
theorem tendsto_dyadicStep {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun r => dyadicStep r x) atTop (𝓝 x) := by
  have hlim : Tendsto (fun r : ℕ => x - (2 ^ r : ℝ)⁻¹) atTop (𝓝 (x - 0)) := by
    refine tendsto_const_nhds.sub ?_
    simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num)
  rw [sub_zero] at hlim
  have hev : ∀ᶠ r : ℕ in atTop, x ≤ 2 ^ r :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (Eventually.of_forall fun r => dyadicStep_le r hx)
  filter_upwards [hev] with r hr
  exact sub_le_dyadicStep r hr

end Dyadic

section EmpiricalEfficiency

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **§3.12.1** (p. 567): for `h` with `Ph = 0`, `P(f − Pf)h = Pfh`, the identity by which
`κ̇*π_f = f − Pf` and the covariance of `G` is that of the Brownian bridge. -/
theorem integral_centered_mul (P : Measure 𝒳) [IsProbabilityMeasure P] {f h : 𝒳 → ℝ}
    (hfh : Integrable (fun x => f x * h x) P) (hh : Integrable h P) (h0 : ∫ x, h x ∂P = 0) :
    ∫ x, (f x - ∫ y, f y ∂P) * h x ∂P = ∫ x, f x * h x ∂P := by
  simp_rw [sub_mul]
  rw [integral_sub hfh (hh.const_mul _), integral_const_mul, h0, mul_zero, sub_zero]

end EmpiricalEfficiency

end EmpiricalProcess
