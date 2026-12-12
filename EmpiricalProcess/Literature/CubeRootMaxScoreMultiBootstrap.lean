/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootBootstrapBalls
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrapCRA

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.1 with `d ≥ 1`: display (10)

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Theorem 1, display (10) (p. 2210), for the
maximum score estimator of Section 4.1 (pp. 2211–2212) with `d` free coefficients, and its
Supplemental Material, Section A.2 (Condition MS and Corollary MS, pp. 14–17).

The data are i.i.d. copies of `z = (y, x₁, x₂)` with `x₂` in a finite-dimensional real inner
product space `E` (the paper: `ℝᵈ`), and `m_MS(z, θ) = (2y − 1) 1(x₁ + ⟪x₂, θ⟫ ≥ 0)`
(`msCritVec`), `qₙ = 1`, `rₙ = n^{1/3}`. The bootstrap of the paper draws `z*₁, …, z*ₙ` from the
empirical distribution (here `z*_j = z_{w_j}` with `w ∼ efronMeasure n`, Efron's resampling)
and approximately maximizes the reshaped criterion
`M̃*ₙ(θ) = M̂*ₙ(θ) − M̂ₙ(θ) − ½(θ − θ̂ₙ)′H̃ₙ(θ − θ̂ₙ)` (`reshape`). Display (10) states
`rₙ(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) − ½ s′H_MS s}`.

## Main declarations

* `condWeakConvOuterProb_msVecBootstrap_argmax`: **Theorem 1, display (10), for the maximum score
  estimator with `d ≥ 1`**, with no literature hypothesis, for every limit process with the
  stated properties, and for every estimator `H̃ₙ →_P H_MS`.

Non-vacuity: `condWeakConvOuterProb_msVecExample_bootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrapExample`).

## Method

Condition CRA is carried by the tie-broken criterion `m̃ = msTiltCrit θ₀`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiCrit`), equal to `m_MS` almost surely, as in
display (9) (`weakConv_msVecEstimator_argmax`). The general display (10) theorem with the
measurability hypotheses on closed balls
(`condWeakConvOuterProb_reshapedBootstrap_argmax_of_locallyUniformCovariance_closedBall`,
`EmpiricalProcess.Literature.CubeRootBootstrapBalls`) applies to `m̃`, with Condition CRA (iv)
locally uniform in `θ` from `locallyUniformCovariance_msTilt`, the bootstrap maximal inequality
from `exists_pollard_msTilt_boot`, the consistency and rate of `θ̂ₙ` (Lemmas A.1 and A.3) from
`tendstoOuterProb_and_boundedOuterProb_of_CRA_iid`, and the transfer of near maximization from
`m_MS` to `m̃` for the sample and the bootstrap sample
(`tendsto_near_msTilt_of_msCritVec_iid`, `tendsto_near_reshape_msTilt_of_msCritVec`;
`EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrapCRA`).

## Deviations

As for `weakConv_msVecEstimator_argmax`: the density and moment conditions are weaker than
Condition MS, `Θ` is assumed convex, `θ₀` is assumed to be the unique maximizer of `M_MS` on `Θ`,
and the limit process enters through its properties. In addition:

* `H̃ₙ` is any estimator with `H̃ₙ →_P H_MS = −D²M_MS(θ₀)`, the hypothesis of Theorem 1. For
  the numerical derivative estimator of Section 3.1 built from the tilted criterion `m̃` (which
  depends on `θ₀`, so this estimator is not feasible) the matrix form follows from
  `tendstoOuterProb_ndHessianMatrix` (Lemma 1, all `d`). The feasible estimator built from
  `m_MS` (ties contribute `O(1/(nεₙ²)) = o(1)`), as a bilinear `H̃ₙ`, is
  `tendstoOuterProb_ndHessianForm_msVec`, and this theorem with it is
  `condWeakConvOuterProb_msVecBootstrap_argmax_ndHessian`
  (`EmpiricalProcess.Literature.CubeRootMaxScoreNumericalHessian`).
  For the example-specific estimator `H̃ₙ^MS`, Lemma MS (i) is `tendstoOuterProb_msKernelHess`
  (under a bandwidth condition stronger than the paper's), and this theorem with `H̃ₙ^MS` is
  `condWeakConvOuterProb_msVecBootstrap_argmax_msKernelHess`
  (`EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessianBootstrap`).
* `θ̂ₙ` and `θ̃*ₙ` are assumed measurable (jointly in the data and the resampling for `θ̃*ₙ`); the
  paper leaves measurability implicit.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

section Display10

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 1, display (10), for the maximum score estimator with `d ≥ 1`** (Cattaneo, Jansson
and Nagasawa (2020), pp. 2210–2212, and Corollary MS of the Supplemental Material, p. 15;
`qₙ = 1`, `rₙ = n^{1/3}`): for i.i.d. data `Xᵢ ∼ P` on `(Ω, μ)`, a measurable `θ̂ₙ ∈ Θ`
maximizing `M̂ₙ(θ) = n⁻¹∑ᵢ (2yᵢ − 1) 1(x₁ᵢ + ⟪x₂ᵢ, θ⟫ ≥ 0)` up to `o_P(rₙ⁻²)`, any `H̃ₙ` with
`H̃ₙ →_P H_MS = −D²M_MS(θ₀)`, Efron's resampling `w ∼ efronMeasure n` and a jointly measurable
`θ̃*ₙ ∈ Θ` maximizing the paper's reshaped bootstrap criterion
`M̃*ₙ(θ) = M̂*ₙ(θ) − M̂ₙ(θ) − ½(θ − θ̂ₙ)′H̃ₙ(θ − θ̂ₙ)` (with `m_MS` throughout) up to
`o_P(rₙ⁻²)`, `n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P ŝ` conditionally on the data, in outer probability
(`CondWeakConvOuterProb`), where `ŝ` is the almost surely unique maximizer of
`s ↦ G₀(s) − ½ s′H_MS s` and `G₀` is a centred Gaussian process with covariance `C_MS`
(`msCov`) and continuous paths. By `weakConv_msVecEstimator_argmax`, the same law is the limit of
`n^{1/3}(θ̂ₙ − θ₀)` (display (9)).

**Conditions**: those of `weakConv_msVecEstimator_argmax` (a bounded, jointly measurable
conditional density `f(x₂, ·)` of `x₁` given `x₂`, continuous at `−⟪x₂, θ₀⟫` for almost every
`x₂`; `E‖x₂‖ < ∞`; `Θ` compact and convex with `ball θ₀ η ⊆ Θ`; `M_MS` twice differentiable on
`ball θ₀ η`, `D²M_MS` continuous at `θ₀`, `H_MS` positive definite; `θ₀` the unique maximizer of
`M_MS` on `Θ`; the limit process), the i.i.d. model `hX`, `hlawn`, measurability of `θ̂ₙ` and
`θ̃*ₙ`, `H̃ₙ →_P H_MS` (`hH`), and near maximization (`hnear`, `hnearb`). The almost sure
uniqueness of the maximizer `ŝ` (`hsl`) is the content of Kim and Pollard (1990), *Cube root
asymptotics*, Ann. Statist. 18, Lemma 2.6, which the paper uses implicitly.

**Derived here**: Condition CRA (i)–(v) for `m̃` with (iv) locally uniform in `θ`
(`locallyUniformCovariance_msTilt`), the separability and measurability conditions on balls,
Pollard's maximal inequality for the sample and the bootstrap sample (`exists_pollard_msTilt`,
`exists_pollard_msTilt_boot`), Lemmas A.1 and A.3 for `θ̂ₙ`, and the passage from near
maximizers of the paper's criteria to near maximizers of the tilted ones.

**Literature input.** None. The limit process is a hypothesis (`hG0m`, `hG0c`, `hG0`, `hslm`,
`hsl`), as in `weakConv_msVecEstimator_argmax`.

**Non-vacuity.** `condWeakConvOuterProb_msVecExample_bootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrapExample`) verifies every hypothesis
for a concrete law with `d = 2`, with a constructed limit process and measurable near maximizers
(and the constant estimator `H̃ₙ = H_MS`). -/
theorem condWeakConvOuterProb_msVecBootstrap_argmax (P : Measure (Bool × ℝ × E))
    [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) (hfm : Measurable (Function.uncurry f))
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ) (hfc : ∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫))
    {DM : E → E →L[ℝ] ℝ} {D2M : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂P) (DM θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) (hD2c : ContinuousAt D2M θ0)
    (hpd : ∀ h : E, h ≠ 0 → D2M θ0 h h < 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, msCritVec θ z ∂P < ∫ z, msCritVec θ0 z ∂P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (msCov P f θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2M θ0 s s / 2 < G0 ω (sl ω) + D2M θ0 (sl ω) (sl ω) / 2)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n)) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (θhat n ω) (X i ω) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (X i ω)}) atTop (𝓝 0))
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} (hH : TendstoOuterProb μ Ht atTop fun _ => -D2M θ0)
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnearb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) θ}) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun w =>
        (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω w - θhat n ω)) atTop (P'.map sl) := by
  set m : E → Bool × ℝ × E → ℝ := msTiltCrit θ0 with hmdef
  have hm : ∀ θ, Measurable (m θ) := measurable_msTiltCrit θ0
  have hmi : ∀ θ, Integrable (m θ) P := integrable_msTiltCrit θ0
  have hB : 0 ≤ B := (hf0 0 0).trans (hfB 0 0)
  have hEx : 0 ≤ ∫ z, ‖z.2.2‖ ∂P := integral_nonneg fun z => norm_nonneg _
  set L := 2 * B * ∫ z, ‖z.2.2‖ ∂P with hLdef
  set r : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  set M0 : E → ℝ := fun θ => ∫ z, m θ z ∂P with hM0
  have hM0eq : M0 = fun θ => ∫ z, msCritVec θ z ∂P := funext fun θ =>
    integral_msTiltCrit_eq hd hfB θ0 θ
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hη2 : 0 < η / 2 := by linarith
  have hball2 : ball θ0 (η / 2) ⊆ ball θ0 η := ball_subset_ball (by linarith)
  have hint2 : ball θ0 (η / 2) ⊆ Θ := hball2.trans hint
  have hr0 : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * 1 = r n ^ 3 := Eventually.of_forall fun n => by
    simp only [hrdef, mul_one]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hnull : ∀ θ : E, P {z | msIndex θ z = 0} = 0 := measure_msIndex_eq_zero hd hfB
  -- Condition CRA (i)–(ii)
  have hM0cont : Continuous M0 := by
    rw [hM0eq]; exact continuous_integral_msCritVec hd hf0 hfB hx2
  have huniq' : ∀ θ ∈ Θ, θ ≠ θ0 → M0 θ < M0 θ0 := by
    rw [hM0eq]; exact huniq
  have hlocmax : IsLocalMax (fun θ => ∫ z, msCritVec θ z ∂P) θ0 := by
    filter_upwards [ball_mem_nhds θ0 hη] with θ hθ
    rcases eq_or_ne θ θ0 with h | hne
    · rw [h]
    · exact (huniq θ (hint hθ) hne).le
  have hDM0 : DM θ0 = 0 := hlocmax.hasFDerivAt_eq_zero (hDM θ0 (mem_ball_self hη))
  obtain ⟨κ, hκ, hcoer⟩ := exists_coercive_of_posDef (-D2M θ0) fun h hh => by
    simp only [neg_apply]; linarith [hpd h hh]
  have hDMm : ∀ n : ℕ, ∀ θ ∈ ball θ0 (η / 2),
      HasFDerivAt (fun θ => ∫ z, (fun _ : ℕ => m) n θ z ∂P) (DM θ) θ := by
    intro n θ hθ
    have := hDM θ (hball2 hθ)
    rwa [← hM0eq] at this
  have hD2Mm : ∀ n : ℕ, ∀ θ ∈ ball θ0 (η / 2), HasFDerivAt ((fun _ : ℕ => DM) n) (D2M θ) θ :=
    fun n θ hθ => hD2M θ (hball2 hθ)
  have hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ θ ∈ ball θ0 (η / 2),
      ‖(fun _ : ℕ => D2M) n θ - D2M θ‖ ≤ ε := fun ε hε =>
    Eventually.of_forall fun _ θ _ => by
      show ‖D2M θ - D2M θ‖ ≤ ε
      rw [sub_self, norm_zero]; exact hε.le
  have hD1 : Tendsto (fun n => r n * ‖(fun _ : ℕ => DM) n θ0‖) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => by simp [hDM0]
  -- Condition CRA (iii)
  obtain ⟨a, b, ha, hb, hJ1, hJ2⟩ := exists_uniformEntropyIntegral_msTilt_le θ0
  have hJ0 : Tendsto (fun x : ℝ => ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcn : Continuous fun x : ℝ => a * max x 0 + b * Real.sqrt (max x 0) := by fun_prop
    have := ENNReal.tendsto_ofReal (hcn.tendsto 0)
    simp only [max_self, Real.sqrt_zero, mul_zero, add_zero, ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hmom : ∀ᶠ n : ℕ in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      (1 : ℝ) * ∫ z, msEnv θ0 δ z ^ 2 ∂P ≤ L * δ :=
    Eventually.of_forall fun n δ hδ _ => by
      rw [one_mul]
      have := integral_msEnv_sq_le hd hf0 hfB hx2 θ0 hδ.le
      rw [hLdef]; linarith
  -- separability and measurability on closed balls
  have hΘcl : IsClosed Θ := hΘ.isClosed
  have happrox := fun (R : ℝ) (hR : 0 < R) (n : ℕ) =>
    exists_countable_approx_cubeRootClass_msTilt θ0 hΘc hΘcl hη hint r hR n (hr0 n)
  have hpsep : ∀ R : ℝ, 0 < R → ∀ n, ∃ 𝓖 : Set (Bool × ℝ × E → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 (fun _ => m) (closedBall 0 R) n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → Bool × ℝ × E → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop
          (𝓝 (cubeRootClass Θ r θ0 (fun _ => m) (closedBall 0 R) n s z)) := by
    intro R hR n
    obtain ⟨S, hSc, hS⟩ := happrox R hR n
    refine ⟨cubeRootClass Θ r θ0 (fun _ => m) (closedBall 0 R) n '' S, image_subset_range _ _,
      hSc.image _, fun s => ?_⟩
    obtain ⟨w, hwS, -, hwz⟩ := hS s
    exact ⟨fun k => cubeRootClass Θ r θ0 (fun _ => m) (closedBall 0 R) n (w k),
      fun k => mem_image_of_mem _ (hwS k), fun z => tendsto_const_nhds.congr' (by
        filter_upwards [hwz z] with k hk; exact hk.symm)⟩
  have hclassm : ∀ (K : Set E) (n : ℕ) (s : K),
      Measurable (cubeRootClass Θ r θ0 (fun _ => m) K n s) := fun K n s =>
    measurable_cubeRootClass (fun _ θ => hm θ) n s
  have hsmeas : ∀ R : ℝ, 0 < R → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (cubeRootClass Θ r θ0 (fun _ => m) (closedBall 0 R)) n) δ) (x, e) := by
    intro R hR n δ _ e
    obtain ⟨S, hSc, hS⟩ := happrox R hR n
    refine measurable_indepSignedSup_of_approx (fun i u => (hclassm _ n u).const_mul _) hSc
      (fun u => ?_) δ e
    obtain ⟨w, hwS, hw, hwz⟩ := hS u
    exact ⟨w, hwS, hw, fun i y => (tendsto_const_nhds.congr' (by
      filter_upwards [hwz y] with k hk; exact hk.symm)).const_mul _⟩
  -- Pollard's maximal inequality for the sample; Lemmas A.1 and A.3
  obtain ⟨Cp, -, hCp⟩ := exists_pollard_msTilt θ0
  have hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P|) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((fun _ : ℕ => (1 : ℝ)) n / n)) :=
    eventually_atTop.2 ⟨1, fun n hn => (hCp P (by omega)).1 Θ hΘc η hη hint⟩
  have hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((∫ z, msEnv θ0 δ z ^ 2 ∂P) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ hδ _ => (hCp P (by omega)).2 δ hδ⟩
  have hnear' := tendsto_near_msTilt_of_msCritVec_iid hnull θ0 hX hlawn hnear
  obtain ⟨hθhat, hrate⟩ := tendstoOuterProb_and_boundedOuterProb_of_CRA_iid P hX hlawn hη2
    hint2 hr hrq (Eventually.of_forall fun _ => one_pos) (m := fun _ => m) (M0 := M0)
    (fun ε hε => Eventually.of_forall fun n θ _ => by simp [hM0, hε.le])
    (fun δ hδ => exists_gap_of_isCompact hΘ hM0cont.continuousOn huniq' hδ) hDMm hD2Mm
    hD2unif hD2c hD1 hκ hcoer (e0 := fun _ => 1) (A0 := 1) hmax0
    (Eventually.of_forall fun _ => by norm_num) hmax hmom hθhatΘ hnear'
  -- Condition CRA (iv), locally uniform
  have hcovU := locallyUniformCovariance_msTilt hd hfm hf0 hfB hx2 θ0 hfc hθ0 hr (Θ := Θ)
  -- Pollard's maximal inequality for the bootstrap sample
  obtain ⟨Cb, -, hCb⟩ := exists_pollard_msTilt_boot θ0
  have hmax0b : ∀ᶠ n in atTop, outerLIntegral (μ.prod (efronMeasure n))
      (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => m θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m θ z) (fun i : Fin n => X i p.1) θ|) ≤
        ENNReal.ofReal (Cb * Real.sqrt ((fun _ : ℕ => (1 : ℝ)) n / n)) :=
    eventually_atTop.2 ⟨1, fun n hn => (outerLIntegral_comp_bootSample_le hX (hlawn n)
      (efronMeasure n) (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => m θ z) p.1 θ|)).trans
      ((hCb P (by omega)).1 Θ hΘc η hη hint)⟩
  have hmaxb : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      outerLIntegral (μ.prod (efronMeasure n)) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m θ z) (fun i : Fin n => X i p.1) θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cb * Real.sqrt ((∫ z, msEnv θ0 δ z ^ 2 ∂P) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ hδ _ => (outerLIntegral_comp_bootSample_le hX (hlawn n)
      (efronMeasure n) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => m θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ)).trans
      ((hCb P (by omega)).2 δ hδ)⟩
  -- near maximization of the tilted reshaped bootstrap criterion
  have hnearb' := tendsto_near_reshape_msTilt_of_msCritVec hnull θ0 hX hlawn hnearb
  -- the limit process
  set H : E →L[ℝ] E →L[ℝ] ℝ := D2M θ0
  have hquad : ∀ s : E, -(1 / 2) * (-H) s s = H s s / 2 := fun s => by
    simp only [neg_apply]; ring
  have hpath' : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s + -(1 / 2) * (-H) s s) ∧
      ∀ s, s ≠ sl ω → G0 ω s + -(1 / 2) * (-H) s s <
        G0 ω (sl ω) + -(1 / 2) * (-H) (sl ω) (sl ω) := by
    filter_upwards [hsl] with ω hω
    simp only [hquad]
    refine ⟨((hG0c ω).add ?_).upperSemicontinuous, hω⟩
    have : Continuous fun s : E => H s s := by fun_prop
    exact this.div_const 2
  have hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | sl ω ∉ K} ≤ ENNReal.ofReal ε := by
    intro ε hε
    have : IsFiniteMeasure (P'.map sl) := Measure.isFiniteMeasure_map _ _
    obtain ⟨K, hK, hKc⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := P'.map sl)) (ENNReal.ofReal ε) (by simpa using hε)
    refine ⟨K, hK, ?_⟩
    have h := hKc _ rfl
    rwa [Measure.map_apply hslm hK.isClosed.measurableSet.compl] at h
  have hXG : ∀ s, Measurable ((fun s ω => G0 ω s) s) := hG0m
  have hXc : ∀ ω, Continuous fun s => (fun s ω => G0 ω s) s ω := hG0c
  exact condWeakConvOuterProb_reshapedBootstrap_argmax_of_locallyUniformCovariance_closedBall P
    hX hlawn hη2 hint2 hr hrq (Eventually.of_forall fun _ => one_pos) (m := fun _ => m)
    (fun _ θ => hm θ) (fun _ θ _ => hmi θ) hDMm hD2Mm hD2unif hD2c hD1
    (dbar := fun _ δ => msEnv θ0 δ) (fun _ δ => measurable_msEnv θ0 δ)
    (fun _ δ θ _ hθ z => abs_msTiltCrit_sub_le_msEnv θ0 hθ z)
    (fun _ δ => MemLp.of_bound (measurable_msEnv θ0 δ).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (msEnv_nonneg _ _ _)]
        exact msEnv_le_one _ _ _))
    hmom hJ0 (Eventually.of_forall fun n δ _ _ x => hJ2 Θ δ x)
    (fun R _ ε hε => ⟨1, Eventually.of_forall fun n => by
      have : {z : Bool × ℝ × E | (1 : ℝ) < 1 * msEnv θ0 (R / r n) z} = ∅ := by
        ext z; simp only [mem_ofPred_eq, one_mul, mem_empty_iff_false, iff_false, not_lt]
        exact msEnv_le_one _ _ _
      rw [this, indicator_empty, integral_zero, mul_zero, zero_div]; exact hε.le⟩)
    (fun R _ => ⟨L, Eventually.of_forall fun n θ θ' _ _ =>
      integral_abs_msTiltCrit_sub_le hd hf0 hfB hx2 θ0 θ θ'⟩)
    hcovU hpsep hsmeas hθhatm hθhat hθhatΘ hrate hH hκ hcoer (e0 := fun _ => 1) (A0 := 1)
    hmax0b (Eventually.of_forall fun _ => by norm_num) hmaxb hmom
    (G0K := fun K ω => restrictLInf (hG0c ω) K)
    (fun K hK ω s => restrictLInf_apply (hG0c ω) hK s)
    (fun K hK => (measurable_restrictLInf_path (X := fun s ω => G0 ω s) hXG hXc hK).aemeasurable)
    (fun K hK ε hε => exists_isCompact_le_map_restrictLInf_path (X := fun s ω => G0 ω s)
      hXG hXc hK ε hε)
    (fun K hK k u => map_coordVec_map_restrictLInf_path hG0 hXG hXc hK u)
    hθtm hθtΘ hnearb' hslm hpath' hltight

end Display10

end CubeRoot

end EmpiricalProcess
