/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessian
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrapExample

/-!
# Cattaneo, Jansson and Nagasawa (2020): display (10) with the kernel Hessian estimator

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Theorem 1, display (10) (p. 2210), for the
maximum score estimator of Section 4.1 (pp. 2211–2212) with the example-specific Hessian
estimator `H̃ₙ^MS` (p. 2212), and its Supplemental Material, Condition K and Lemma MS
(pp. 15–18).

`condWeakConvOuterProb_msVecBootstrap_argmax` takes any `H̃ₙ →_P H_MS` as a hypothesis, as
Theorem 1 does. Here the reshaped bootstrap criterion is built from the feasible estimator
`H̃ₙ^MS = −n⁻¹ ∑ᵢ (2yᵢ − 1) K̇ₕₙ(x₁ᵢ + ⟪x₂ᵢ, θ̂ₙ⟫) x₂ᵢx₂ᵢ′`, whose consistency is Lemma MS (i)
(`tendstoOuterProb_msKernelHess`), with the cube-root rate of `θ̂ₙ` it needs derived from
Condition CRA.

## Main declarations

* `tendstoOuterProb_and_boundedOuterProb_msVec`: Lemmas A.1 and A.3 for the maximum score
  estimator with `d ≥ 1`: `θ̂ₙ →_P θ₀` and `n^{1/3}‖θ̂ₙ − θ₀‖ = O*_P(1)`.
* `condWeakConvOuterProb_msVecBootstrap_argmax_msKernelHess`: **Theorem 1, display (10), with the
  feasible estimator `H̃ₙ^MS`**, no consistency hypothesis on the Hessian estimator.
* `biweightDeriv`, `biweightLip`: the derivative `K̇(u) = (15/4)(u³ − u) 1(|u| ≤ 1)` of the
  biweight kernel and a square-integrable `K̄`, with Condition K (i)–(iii) in the form used
  (`abs_biweightDeriv_sub_le`, `integral_biweightDeriv`, `integral_mul_biweightDeriv`).
* `tendstoOuterProb_msKernelHess_msVecExample`: non-vacuity of Lemma MS (i).
* `condWeakConvOuterProb_msVecExample_bootstrap_argmax_msKernelHess`: non-vacuity of display (10)
  with `H̃ₙ^MS`: the law with `d = 2` of
  `EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample`, the biweight kernel,
  `hₙ = n^{−1/16}`, measurable near maximizers, and no hypotheses.

## Deviations

Those of `condWeakConvOuterProb_msVecBootstrap_argmax` and of `tendstoOuterProb_msKernelHess`:
in particular the bandwidth condition `n^{1/3}hₙ^{5/2} → ∞` (`hₙ ≫ n^{−2/15}`, excluding the
AMSE-optimal `hₙ ∝ n^{−1/7}`) is stronger than the paper's `nhₙ³ → ∞`, and `E‖x₂‖⁴ < ∞`
replaces `E‖x₂‖ < ∞` (stronger than display (10) needs, but weaker than the `E‖x₂‖⁶ < ∞` of the
paper's Lemma MS (i)). The derivatives of `M_MS` are derived from
the signed conditional density `κ` (`IndexRegular`), as in
`weakConv_msVecEstimator_argmax_of_signedDensity`; positive definiteness of `H_MS` and the
uniqueness of `θ₀` are assumed, as in Condition MS (iii)–(iv). The example law is not an
instance of Condition MS (its conditional density of `x₁` is discontinuous at `0` and `1`); it
satisfies the hypotheses of the theorems here, which only need differentiability of `κ(v, ·)`
on a band around `−⟪v, θ₀⟫`.

## Literature input

None.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### The cube-root rate of the maximum score estimator -/

section Rate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lemmas A.1 and A.3 for the maximum score estimator with `d ≥ 1`** (online appendix,
pp. 1–3; Corollary MS, p. 15): under the conditions of `condWeakConvOuterProb_msVecBootstrap_argmax`
on the law and the population criterion, every `θ̂ₙ ∈ Θ` maximizing
`M̂ₙ(θ) = n⁻¹∑ᵢ (2yᵢ − 1) 1(x₁ᵢ + ⟪x₂ᵢ, θ⟫ ≥ 0)` up to `o_P(n^{−2/3})` satisfies `θ̂ₙ →_P θ₀` and
`n^{1/3}‖θ̂ₙ − θ₀‖ = O*_P(1)`. The proof is that of `condWeakConvOuterProb_msVecBootstrap_argmax`
(Condition CRA for the tie-broken criterion `msTiltCrit`, Pollard's inequality from
`exists_pollard_msTilt`). Measurability of `θ̂ₙ` is not needed. -/
theorem tendstoOuterProb_and_boundedOuterProb_msVec (P : Measure (Bool × ℝ × E))
    [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f)
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ)
    {DM : E → E →L[ℝ] ℝ} {D2M : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂P) (DM θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) (hD2c : ContinuousAt D2M θ0)
    (hpd : ∀ h : E, h ≠ 0 → D2M θ0 h h < 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, msCritVec θ z ∂P < ∫ z, msCritVec θ0 z ∂P)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (θhat n ω) (X i ω) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (X i ω)}) atTop (𝓝 0)) :
    TendstoOuterProb μ θhat atTop (fun _ => θ0) ∧
      MEstimators.BoundedOuterProb (fun _ : ℕ => μ)
        fun n ω => (n : ℝ) ^ (1 / 3 : ℝ) * ‖θhat n ω - θ0‖ := by
  set m : E → Bool × ℝ × E → ℝ := msTiltCrit θ0 with hmdef
  have hB : 0 ≤ B := (hf0 0 0).trans (hfB 0 0)
  set L := 2 * B * ∫ z, ‖z.2.2‖ ∂P with hLdef
  set r : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  set M0 : E → ℝ := fun θ => ∫ z, m θ z ∂P with hM0
  have hM0eq : M0 = fun θ => ∫ z, msCritVec θ z ∂P := funext fun θ =>
    integral_msTiltCrit_eq hd hfB θ0 θ
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hη2 : 0 < η / 2 := by linarith
  have hball2 : ball θ0 (η / 2) ⊆ ball θ0 η := ball_subset_ball (by linarith)
  have hint2 : ball θ0 (η / 2) ⊆ Θ := hball2.trans hint
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * 1 = r n ^ 3 := Eventually.of_forall fun n => by
    simp only [hrdef, mul_one]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hnull : ∀ θ : E, P {z | msIndex θ z = 0} = 0 := measure_msIndex_eq_zero hd hfB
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
    simp only [_root_.neg_apply]; linarith [hpd h hh]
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
  have hmom : ∀ᶠ n : ℕ in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      (1 : ℝ) * ∫ z, msEnv θ0 δ z ^ 2 ∂P ≤ L * δ :=
    Eventually.of_forall fun n δ hδ _ => by
      rw [one_mul]
      have := integral_msEnv_sq_le hd hf0 hfB hx2 θ0 hδ.le
      rw [hLdef]; linarith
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
  exact tendstoOuterProb_and_boundedOuterProb_of_CRA_iid P hX hlawn hη2
    hint2 hr hrq (Eventually.of_forall fun _ => one_pos) (m := fun _ => m) (M0 := M0)
    (fun ε hε => Eventually.of_forall fun n θ _ => by simp [hM0, hε.le])
    (fun δ hδ => exists_gap_of_isCompact hΘ hM0cont.continuousOn huniq' hδ) hDMm hD2Mm
    hD2unif hD2c hD1 hκ hcoer (e0 := fun _ => 1) (A0 := 1) hmax0
    (Eventually.of_forall fun _ => by norm_num) hmax hmom hθhatΘ hnear'

end Rate

/-! ### Display (10) with the feasible estimator `H̃ₙ^MS` -/

section Display10

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `n hₙ³ → ∞` follows from `n^{1/3} hₙ^{5/2} → ∞` and `hₙ → 0`. -/
theorem tendsto_natCast_mul_pow_three_of_rpow {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n)
    (hh : Tendsto h atTop (𝓝 0))
    (hrh : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * (h n ^ 2 * Real.sqrt (h n))) atTop
      atTop) :
    Tendsto (fun n : ℕ => (n : ℝ) * h n ^ 3) atTop atTop := by
  have h3 := (tendsto_pow_atTop (n := 3) (by norm_num)).comp hrh
  refine tendsto_atTop_mono' atTop ?_ h3
  filter_upwards [hh.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn1
  have hr3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  simp only [Function.comp_apply]
  set s := Real.sqrt (h n) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by
    rw [hs, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1.le
  have hhs : h n = s ^ 2 := (Real.sq_sqrt (hh0 n).le).symm
  rw [mul_pow, hr3]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  rw [hhs]
  calc ((s ^ 2) ^ 2 * s) ^ 3 = s ^ 15 := by ring
    _ ≤ s ^ 6 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
    _ = (s ^ 2) ^ 3 := by ring

/-- **Theorem 1, display (10), for the maximum score estimator with the feasible kernel Hessian
estimator `H̃ₙ^MS`** (Cattaneo, Jansson and Nagasawa (2020), pp. 2210–2212; Lemma MS of the
Supplemental Material, p. 16): as `condWeakConvOuterProb_msVecBootstrap_argmax`, with the
reshaped bootstrap criterion built from
`H̃ₙ^MS = −n⁻¹ ∑ᵢ (2yᵢ − 1) K̇ₕₙ(x₁ᵢ + ⟪x₂ᵢ, θ̂ₙ⟫) x₂ᵢx₂ᵢ′` (`msKernelHess`) instead of an
abstract consistent estimator: `n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) − ½ s′H_MS s}`
conditionally on the data, in outer probability, with `H_MS = −indexHess Q κ′ θ₀`.

**Conditions.** As `condWeakConvOuterProb_msVecBootstrap_argmax`, with the derivatives of
`M_MS` derived from the signed conditional density `κ` as in
`weakConv_msVecEstimator_argmax_of_signedDensity` (`hκ`, `hreg`, `hκc`; positive
definiteness `hpd` of `H_MS` and uniqueness `huniq` of `θ₀` assumed as in Condition MS (iii)–(iv)),
`E‖x₂‖⁴ < ∞` in place of `E‖x₂‖ < ∞` (weaker than the `E‖x₂‖⁶ < ∞` of the paper's Lemma MS
(i)), a global bound `|κ| ≤ B_g` (it holds with `B_g = B` for the version
`κ = E[2y − 1 | x₁, x₂] f`, as `|κ| ≤ f`; `HasSignedIndexDensity` fixes `κ` only a.e.), the
kernel conditions of `tendstoOuterProb_msKernelHess` (Condition K), and
bandwidths `hₙ > 0`, `hₙ → 0`, `n^{1/3} hₙ^{5/2} → ∞` (stronger than the paper's `nhₙ³ → ∞`;
it requires `hₙ ≫ n^{−2/15}`; see `tendstoOuterProb_msKernelHess`). The consistency
`H̃ₙ^MS →_P H_MS` (Lemma MS (i)) and the
rate `n^{1/3}‖θ̂ₙ − θ₀‖ = O*_P(1)` it needs (`tendstoOuterProb_and_boundedOuterProb_msVec`) are
derived.

**Literature input.** None (the limit process enters through its properties, as in
`condWeakConvOuterProb_msVecBootstrap_argmax`).

**Non-vacuity.** `condWeakConvOuterProb_msVecExample_bootstrap_argmax_msKernelHess`. -/
theorem condWeakConvOuterProb_msVecBootstrap_argmax_msKernelHess (P : Measure (Bool × ℝ × E))
    [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) (hfm : Measurable (Function.uncurry f))
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx4 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 4) P)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ) (hfc : ∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫))
    {κ κ' : E → ℝ → ℝ} {Bκ Bκ' Bg : ℝ}
    (hκ : HasSignedIndexDensity P (fun z => boolSign z.1) (fun z => z.2.1) (fun z => z.2.2) κ)
    (hreg : IndexRegular (P.map fun z : Bool × ℝ × E => z.2.2) κ κ' θ0 η Bκ Bκ')
    (hκB : ∀ v t, |κ v t| ≤ Bg)
    (hκc : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2), ContinuousAt (κ' v) (-⟪v, θ0⟫))
    (hpd : ∀ h : E, h ≠ 0 → indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0 h h < 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, msCritVec θ z ∂P < ∫ z, msCritVec θ0 z ∂P)
    {Kd Kbar : ℝ → ℝ} (hKd1 : Integrable Kd) (hKdu : Integrable fun s => s * Kd s)
    (hKd2 : Integrable fun s => Kd s ^ 2) (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    (hKbar : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|) (hKbarm : Measurable Kbar)
    (hKbar2 : Integrable fun s => Kbar s ^ 2)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hrh : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * (h n ^ 2 * Real.sqrt (h n))) atTop
      atTop)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (msCov P f θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0 s s / 2 <
        G0 ω (sl ω) + indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0 (sl ω) (sl ω) / 2)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n)) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (θhat n ω) (X i ω) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (X i ω)}) atTop (𝓝 0))
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnearb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (msKernelHess Kd (h n) (θhat n p.1) fun i : Fin n => X i p.1)
          (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (msKernelHess Kd (h n) (θhat n p.1) fun i : Fin n => X i p.1) θ}) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun w =>
        (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω w - θhat n ω)) atTop (P'.map sl) := by
  set Q := P.map fun z : Bool × ℝ × E => z.2.2 with hQ
  have hx2m : Measurable fun z : Bool × ℝ × E => z.2.2 := measurable_snd.comp measurable_snd
  have hB : 0 ≤ B := (hf0 0 0).trans (hfB 0 0)
  have hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P := by
    refine (hx4.add (integrable_const 1)).mono' (hx2m.norm).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_norm]
    show ‖z.2.2‖ ≤ ‖z.2.2‖ ^ 4 + 1
    rcases le_total ‖z.2.2‖ 1 with h1 | h1
    · have : 0 ≤ ‖z.2.2‖ ^ 4 := by positivity
      linarith
    · nlinarith [pow_le_pow_left₀ (zero_le_one) h1 3, norm_nonneg z.2.2]
  have hM : ∀ θ, ∫ z, msCritVec θ z ∂P = ∫ v, indexTail κ v ⟪v, θ⟫ ∂Q := fun θ => by
    rw [msCritVec_eq_indexCrit]
    exact integral_indexCrit_eq hκ hx2m hreg.measurable θ
  have hMfun : (fun θ => ∫ z, msCritVec θ z ∂P) = fun θ => ∫ v, indexTail κ v ⟪v, θ⟫ ∂Q :=
    funext hM
  have hDM : ∀ θ ∈ ball θ0 η,
      HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂P) (indexGrad Q κ θ) θ := fun θ hθ => by
    rw [hMfun]; exact hasFDerivAt_integral_indexTail hreg hθ
  have hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt (indexGrad Q κ) (indexHess Q κ' θ) θ :=
    fun θ hθ => hasFDerivAt_indexGrad hreg hθ
  have hD2c : ContinuousAt (indexHess Q κ') θ0 := continuousAt_indexHess hreg hη hκc
  obtain ⟨-, hrate⟩ := tendstoOuterProb_and_boundedOuterProb_msVec P hd hf0 hfB hx2 hΘ hΘc
    hη hint hDM hD2M hD2c hpd huniq hX hlawn hθhatΘ hnear
  have hnh := tendsto_natCast_mul_pow_three_of_rpow hh0 hh hrh
  have hH := tendstoOuterProb_msKernelHess P hd hB hfB hx4 hη hκ hreg.measurable
    hreg.measurable' hκB hreg.hasDerivAt hreg.bound' hKd1 hKdu hKd2 hK0 hK1 hKbar hKbarm hKbar2
    hh0 hh hnh hrh hX hlawn hrate
  exact condWeakConvOuterProb_msVecBootstrap_argmax P hd hfm hf0 hfB hx2 hΘ hΘc hη hint hfc
    hDM hD2M hD2c hpd huniq hG0m hG0c hG0 hslm hsl hX hlawn hθhatm hθhatΘ hnear hH hθtm hθtΘ
    hnearb

end Display10

/-! ### A kernel satisfying Condition K: the biweight kernel -/

section Biweight

/-- The clamp `max (−1) (min u 1)` of `u` to `[−1, 1]`. -/
noncomputable def unitClamp (u : ℝ) : ℝ := max (-1) (min u 1)

theorem unitClamp_cases (u : ℝ) : (u ≤ -1 ∧ unitClamp u = -1) ∨
    (-1 ≤ u ∧ u ≤ 1 ∧ unitClamp u = u) ∨ (1 ≤ u ∧ unitClamp u = 1) := by
  unfold unitClamp
  rcases le_total u (-1) with h | h
  · left; refine ⟨h, ?_⟩; rw [min_eq_left (by linarith), max_eq_left h]
  · rcases le_total u 1 with h' | h'
    · right; left; exact ⟨h, h', by rw [min_eq_left h', max_eq_right h]⟩
    · right; right; refine ⟨h', ?_⟩; rw [min_eq_right h', max_eq_right (by norm_num)]

theorem continuous_unitClamp : Continuous unitClamp :=
  continuous_const.max (continuous_id.min continuous_const)

theorem abs_unitClamp_le (u : ℝ) : |unitClamp u| ≤ 1 := by
  rcases unitClamp_cases u with ⟨_, h⟩ | ⟨h1, h2, h⟩ | ⟨_, h⟩ <;> rw [h, abs_le] <;>
    constructor <;> linarith

theorem unitClamp_neg (u : ℝ) : unitClamp (-u) = -unitClamp u := by
  rcases unitClamp_cases u with ⟨hu, h⟩ | ⟨h1, h2, h⟩ | ⟨hu, h⟩ <;>
  rcases unitClamp_cases (-u) with ⟨hv, h'⟩ | ⟨h1', h2', h'⟩ | ⟨hv, h'⟩ <;>
  rw [h, h'] <;> linarith

/-- `|c(v) − c(u)|(1 + |u|) ≤ 3|v − u|` for the clamp `c`. -/
theorem abs_unitClamp_sub_mul_le (u v : ℝ) :
    |unitClamp v - unitClamp u| * (1 + |u|) ≤ 3 * |v - u| := by
  have key : ∀ A c d : ℝ, A * c ≤ d → -A * c ≤ d → |A| * c ≤ d := by
    intro A c d h1 h2
    rcases abs_cases A with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  rcases unitClamp_cases u with ⟨hu, hcu⟩ | ⟨hu1, hu2, hcu⟩ | ⟨hu, hcu⟩ <;>
  rcases unitClamp_cases v with ⟨hv, hcv⟩ | ⟨hv1, hv2, hcv⟩ | ⟨hv, hcv⟩ <;>
  rw [hcu, hcv] <;>
  refine key _ _ _ ?_ ?_ <;>
  rcases abs_cases u with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases (v - u) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rw [h1, h2] <;> nlinarith

/-- The derivative `K̇(u) = (15/4)(c³ − c)`, `c = max (−1) (min u 1)`, of the biweight kernel
`K(u) = (15/16)(1 − u²)² 1(|u| ≤ 1)`. -/
noncomputable def biweightDeriv (u : ℝ) : ℝ := 15 / 4 * (unitClamp u ^ 3 - unitClamp u)

/-- A square-integrable `K̄` for `biweightDeriv` in Condition K (iii). -/
noncomputable def biweightLip (u : ℝ) : ℝ := 45 / 2 / (1 + |u|)

theorem continuous_biweightDeriv : Continuous biweightDeriv := by
  unfold biweightDeriv
  exact continuous_const.mul ((continuous_unitClamp.pow 3).sub continuous_unitClamp)

theorem biweightDeriv_eq_zero {u : ℝ} (hu : u ∉ Icc (-1 : ℝ) 1) : biweightDeriv u = 0 := by
  unfold biweightDeriv
  rw [mem_Icc, not_and_or, not_le, not_le] at hu
  rcases unitClamp_cases u with ⟨_, h⟩ | ⟨h1, h2, h⟩ | ⟨_, h⟩
  · rw [h]; norm_num
  · rcases hu with hu | hu <;> linarith
  · rw [h]; norm_num

theorem biweightDeriv_neg (u : ℝ) : biweightDeriv (-u) = -biweightDeriv u := by
  unfold biweightDeriv
  rw [unitClamp_neg]
  ring

/-- **Condition K (iii) for the biweight kernel**:
`|K̇(v) − K̇(u)| ≤ (45/2)(1 + |u|)⁻¹ |v − u|`. -/
theorem abs_biweightDeriv_sub_le (u v : ℝ) :
    |biweightDeriv v - biweightDeriv u| ≤ biweightLip u * |v - u| := by
  set a := unitClamp v with ha
  set b := unitClamp u with hb
  have ha1 := abs_le.1 (abs_unitClamp_le v)
  have hb1 := abs_le.1 (abs_unitClamp_le u)
  have e : biweightDeriv v - biweightDeriv u = 15 / 4 * (a - b) * (a ^ 2 + a * b + b ^ 2 - 1) := by
    simp only [biweightDeriv, ← ha, ← hb]
    ring
  have hq : |a ^ 2 + a * b + b ^ 2 - 1| ≤ 2 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
    · nlinarith [mul_le_mul_of_nonneg_left ha1.2 (by linarith : (0 : ℝ) ≤ 1 - b),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - a) (by linarith : (0 : ℝ) ≤ 1 - b),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + a) (by linarith : (0 : ℝ) ≤ 1 + b)]
  have hc := abs_unitClamp_sub_mul_le u v
  have hpos : 0 < 1 + |u| := by positivity
  rw [e]
  unfold biweightLip
  rw [show 45 / 2 / (1 + |u|) * |v - u| = 45 / 2 * |v - u| / (1 + |u|) by ring,
    le_div_iff₀ hpos]
  calc |15 / 4 * (a - b) * (a ^ 2 + a * b + b ^ 2 - 1)| * (1 + |u|)
      = 15 / 4 * |a - b| * |a ^ 2 + a * b + b ^ 2 - 1| * (1 + |u|) := by
        rw [abs_mul, abs_mul]; norm_num
    _ ≤ 15 / 4 * |a - b| * 2 * (1 + |u|) := by gcongr
    _ = 15 / 2 * (|a - b| * (1 + |u|)) := by ring
    _ ≤ 15 / 2 * (3 * |v - u|) := by gcongr
    _ = 45 / 2 * |v - u| := by ring

theorem hasCompactSupport_of_eq_zero_off_Icc {g : ℝ → ℝ}
    (hg : ∀ u, u ∉ Icc (-1 : ℝ) 1 → g u = 0) : HasCompactSupport g :=
  HasCompactSupport.intro isCompact_Icc hg

theorem integrable_biweightDeriv : Integrable biweightDeriv := by
  have hs : HasCompactSupport biweightDeriv :=
    hasCompactSupport_of_eq_zero_off_Icc fun _ hu => biweightDeriv_eq_zero hu
  exact continuous_biweightDeriv.integrable_of_hasCompactSupport hs

theorem integrable_mul_biweightDeriv : Integrable fun s => s * biweightDeriv s := by
  have hc : Continuous fun s => s * biweightDeriv s := continuous_id.mul continuous_biweightDeriv
  have hs : HasCompactSupport fun s => s * biweightDeriv s :=
    hasCompactSupport_of_eq_zero_off_Icc fun _ hu => by
      rw [biweightDeriv_eq_zero hu, mul_zero]
  exact hc.integrable_of_hasCompactSupport hs

theorem integrable_biweightDeriv_sq : Integrable fun s => biweightDeriv s ^ 2 := by
  have hc : Continuous fun s => biweightDeriv s ^ 2 := continuous_biweightDeriv.pow 2
  have hs : HasCompactSupport fun s => biweightDeriv s ^ 2 :=
    hasCompactSupport_of_eq_zero_off_Icc fun _ hu => by
      rw [biweightDeriv_eq_zero hu]; norm_num
  exact hc.integrable_of_hasCompactSupport hs

theorem unitClamp_of_mem {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : unitClamp s = s := by
  rcases unitClamp_cases s with ⟨h1, h⟩ | ⟨_, _, h⟩ | ⟨h1, h⟩
  · rw [h]; linarith [hs.1]
  · exact h
  · rw [h]; linarith [hs.2]

theorem integral_biweightDeriv : ∫ s, biweightDeriv s = 0 := by
  have e : biweightDeriv = (Icc (-1 : ℝ) 1).indicator fun s => 15 / 4 * (s ^ 3 - s ^ 1) := by
    funext s
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hs]
      simp only [biweightDeriv, unitClamp_of_mem hs, pow_one]
    · rw [indicator_of_notMem hs, biweightDeriv_eq_zero hs]
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((continuous_pow 3).intervalIntegrable _ _)
      ((continuous_pow 1).intervalIntegrable _ _), integral_pow, integral_pow]
  norm_num

theorem integral_mul_biweightDeriv : ∫ s, s * biweightDeriv s = -1 := by
  have e : (fun s => s * biweightDeriv s) =
      (Icc (-1 : ℝ) 1).indicator fun s => 15 / 4 * (s ^ 4 - s ^ 2) := by
    funext s
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hs]
      simp only [biweightDeriv, unitClamp_of_mem hs]
      ring
    · rw [indicator_of_notMem hs, biweightDeriv_eq_zero hs, mul_zero]
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((continuous_pow 4).intervalIntegrable _ _)
      ((continuous_pow 2).intervalIntegrable _ _), integral_pow, integral_pow]
  norm_num

theorem continuous_biweightLip : Continuous biweightLip := by
  unfold biweightLip
  exact continuous_const.div (continuous_const.add continuous_abs)
    fun u => (show 0 < 1 + |u| by positivity).ne'

theorem integrable_biweightLip_sq : Integrable fun s => biweightLip s ^ 2 := by
  have h := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)).const_mul
    ((45 / 2 : ℝ) ^ 2)
  refine h.congr (Eventually.of_forall fun s => ?_)
  simp only [biweightLip, Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity), Real.rpow_two]
  field_simp

end Biweight

/-! ### Non-vacuity: the law with `d = 2` and the biweight kernel -/

section Example

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The bandwidth `hₙ = n^{−1/16}` (and `h₀ = 1`): `hₙ → 0` and
`n^{1/3} hₙ^{5/2} = n^{17/96} → ∞`. -/
noncomputable def msExampleBandwidth (n : ℕ) : ℝ :=
  if n = 0 then 1 else (n : ℝ) ^ (-(1 / 16 : ℝ))

theorem msExampleBandwidth_pos (n : ℕ) : 0 < msExampleBandwidth n := by
  unfold msExampleBandwidth
  split_ifs with h
  · norm_num
  · exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero h) _

theorem tendsto_msExampleBandwidth : Tendsto msExampleBandwidth atTop (𝓝 0) := by
  have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
    tendsto_natCast_atTop_atTop
  refine this.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp [msExampleBandwidth, hn]

theorem tendsto_msExampleBandwidth_rate :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) *
      (msExampleBandwidth n ^ 2 * Real.sqrt (msExampleBandwidth n))) atTop atTop := by
  have := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 17 / 96)).comp
    tendsto_natCast_atTop_atTop
  refine this.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [Function.comp_apply, msExampleBandwidth, hn, ite_false]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le,
    ← Real.rpow_add hn', ← Real.rpow_add hn']
  norm_num

theorem integrable_norm_x2_pow_four_msVecExample :
    Integrable (fun z : Bool × ℝ × E2 => ‖z.2.2‖ ^ 4) msVecExample := by
  have hm : Measurable fun z : Bool × ℝ × E2 => ‖z.2.2‖ ^ 4 :=
    (measurable_snd.comp measurable_snd).norm.pow_const 4
  have hint : ∀ j : Fin 2, Integrable (fun z : Bool × ℝ × E2 => ‖z.2.2‖ ^ 4)
      (ermExample.map (msVecEmbed (msVecBasis j))) := fun j =>
    (integrable_map_measure hm.aestronglyMeasurable
      (measurable_msVecEmbed _).aemeasurable).2 (by
        simp only [Function.comp_def, msVecEmbed]; exact integrable_const _)
  exact (hint 0).smul_measure_nnreal.add_measure (hint 1).smul_measure_nnreal

/-- **Non-vacuity of Lemma MS (i)** (`tendstoOuterProb_msKernelHess`): for the law
`msVecExample` (`d = 2`; `x₂` a standard basis vector of `ℝ²` with probability `1/2` each,
`x₁ ~ Uniform[0, 1]` independent, `P(y = 1 | x) = x₁`, `θ₀ = −(b₀ + b₁)/2`), the biweight
kernel derivative `biweightDeriv` with `K̄ = biweightLip`, the bandwidth `hₙ = n^{−1/16}`
(`msExampleBandwidth`) and the estimator `θ̂ₙ = θ₀`, every hypothesis holds and
`H̃ₙ^MS →_P H_MS = −indexHess Q κ′ θ₀` (here `H_MS(s, s) = ‖s‖²` by `indexHess_msVecExample`). The
data are the coordinates of the canonical i.i.d. sequence. With `θ̂ₙ = θ₀` the remainder step
(`H̃^MS(θ̂ₙ) − H̃^MS(θ₀)`) is trivial; the full statement, with a genuine near maximizer `θ̂ₙ` of
the sample criterion, is exercised inside
`condWeakConvOuterProb_msVecExample_bootstrap_argmax_msKernelHess`, whose proof applies
`tendstoOuterProb_msKernelHess` to that estimator. -/
theorem tendstoOuterProb_msKernelHess_msVecExample :
    TendstoOuterProb (Measure.infinitePi fun _ : ℕ => msVecExample)
      (fun n ω => msKernelHess biweightDeriv (msExampleBandwidth n) msVecTheta0
        fun i : Fin n => ω i) atTop
      fun _ => -indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2) (fun _ _ => 2)
        msVecTheta0 := by
  have hreg := indexRegular_msVecExample
  have hrh := tendsto_msExampleBandwidth_rate
  exact tendstoOuterProb_msKernelHess msVecExample hasMsCondDensity_msVecExample
    zero_le_one msVecDensity_le_one integrable_norm_x2_pow_four_msVecExample
    (by norm_num : (0 : ℝ) < 2⁻¹) hasSignedIndexDensity_msVecExample hreg.measurable
    hreg.measurable' abs_msVecSignedDensity_le hreg.hasDerivAt hreg.bound'
    integrable_biweightDeriv integrable_mul_biweightDeriv integrable_biweightDeriv_sq
    integral_biweightDeriv integral_mul_biweightDeriv abs_biweightDeriv_sub_le
    continuous_biweightLip.measurable integrable_biweightLip_sq msExampleBandwidth_pos
    tendsto_msExampleBandwidth
    (tendsto_natCast_mul_pow_three_of_rpow msExampleBandwidth_pos tendsto_msExampleBandwidth hrh)
    hrh (fun i => measurable_pi_apply i) (fun n => Measure.map_infinitePi_fin_eq_pi msVecExample n)
    (θhat := fun _ _ => msVecTheta0)
    (fun ε hε => ⟨0, Eventually.of_forall fun n => by simp⟩)

theorem measurable_msKernelWeight_uncurry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (h : ℝ) :
    Measurable fun q : E × (Bool × ℝ × E) => msKernelWeight Kd h q.1 q.2 := by
  have hi : Measurable fun q : E × (Bool × ℝ × E) => ⟪q.2.2.2, q.1⟫ :=
    (continuous_inner.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk
      continuous_fst)).measurable
  unfold msKernelWeight
  exact ((measurable_of_countable boolSign).comp (measurable_fst.comp measurable_snd)).mul
    ((hKdm.comp (((measurable_fst.comp (measurable_snd.comp measurable_snd)).add hi).div_const
      h)).div_const _)

/-- `|quadDrift θ̂ H θ| ≤ ‖H‖/2` when `‖θ − θ̂‖ ≤ 1`. -/
theorem abs_quadDrift_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θh θ : E) (H : E →L[ℝ] E →L[ℝ] ℝ) (h1 : ‖θ - θh‖ ≤ 1) :
    |quadDrift θh H θ| ≤ ‖H‖ / 2 := by
  unfold quadDrift
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := H.le_opNorm₂ (θ - θh) (θ - θh)
  rw [Real.norm_eq_abs] at this
  have h2 : ‖H‖ * ‖θ - θh‖ * ‖θ - θh‖ ≤ ‖H‖ := by
    have := mul_le_mul h1 h1 (norm_nonneg _) zero_le_one
    nlinarith [norm_nonneg H]
  linarith

private lemma measurable_biweight_drift
    (θhat : ℕ → (ℕ → Bool × ℝ × E2) → E2) (hθhatm : ∀ n, Measurable (θhat n))
    (d : ℕ → E2) (n k : ℕ) :
    Measurable fun p : (ℕ → Bool × ℝ × E2) × (Fin n → Fin n) =>
      quadDrift (θhat n p.1)
        (msKernelHess biweightDeriv (msExampleBandwidth n) (θhat n p.1)
          (fun i : Fin n => p.1 i)) (d k) := by
  let Z := Bool × ℝ × E2
  have hKdm : Measurable biweightDeriv := continuous_biweightDeriv.measurable
  have hθm : Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => θhat n p.1 :=
    (hθhatm n).comp measurable_fst
  have hWm : ∀ i : Fin n, Measurable fun p : (ℕ → Z) × (Fin n → Fin n) =>
      msKernelWeight biweightDeriv (msExampleBandwidth n) (θhat n p.1) (p.1 i) :=
    fun i => by
      have hpair : Measurable (fun p : (ℕ → Z) × (Fin n → Fin n) =>
          (θhat n p.1, p.1 i)) :=
        hθm.prodMk ((measurable_pi_apply (i : ℕ)).comp measurable_fst)
      have h := (measurable_msKernelWeight_uncurry hKdm (msExampleBandwidth n)).comp hpair
      exact h
  have hIm : ∀ i : Fin n, Measurable fun p : (ℕ → Z) × (Fin n → Fin n) =>
      ⟪(p.1 i).2.2, d k - θhat n p.1⟫ := fun i => by
    have h1 : Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => (p.1 i).2.2 :=
      (measurable_snd.comp measurable_snd).comp
        ((measurable_pi_apply (i : ℕ)).comp measurable_fst)
    have h2 : Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => d k - θhat n p.1 :=
      measurable_const.sub hθm
    exact h1.inner h2
  simp only [quadDrift, msKernelHess_apply]
  exact measurable_const.mul (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
    (hWm i).mul ((hIm i).mul (hIm i)))).neg

/-- **Non-vacuity of display (10) with the feasible kernel Hessian estimator**
(`condWeakConvOuterProb_msVecBootstrap_argmax_msKernelHess`): for the law `msVecExample`
(`d = 2`; see `tendstoOuterProb_msKernelHess_msVecExample`), `Θ = {‖θ − θ₀‖ ≤ 1/2}`, the
canonical i.i.d. data, the biweight kernel derivative (`biweightDeriv`) and the bandwidth
`hₙ = n^{−1/16}`, there are measurable `θ̂ₙ ∈ Θ` and jointly measurable `θ̃*ₙ ∈ Θ` maximizing the
paper's sample criterion and the paper's reshaped bootstrap criterion **built from
`H̃ₙ^MS(θ̂ₙ)`** up to `o_P(n^{−2/3})`, and a limit `ŝ` (the a.s. unique maximizer of
`G₀(s) − ½‖s‖²` for the constructed Gaussian process of `exists_msVecLimit`), such that
`n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P ŝ` conditionally on the data. No hypotheses. -/
theorem condWeakConvOuterProb_msVecExample_bootstrap_argmax_msKernelHess :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (sl : Ω' → E2)
      (θhat : ℕ → (ℕ → Bool × ℝ × E2) → E2)
      (θt : ∀ n, (ℕ → Bool × ℝ × E2) → (Fin n → Fin n) → E2),
      IsProbabilityMeasure P' ∧ Measurable sl ∧
      (∀ n, Measurable (θhat n)) ∧ (∀ n, Measurable (Function.uncurry (θt n))) ∧
      (∀ n ω, θhat n ω ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ n ω w, θt n ω w ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => msVecExample)
        {ω | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (θhat n ω) (ω i) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (ω i)})
        atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
        ((Measure.infinitePi fun _ : ℕ => msVecExample).prod (efronMeasure n))
        {p | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
            (msKernelHess biweightDeriv (msExampleBandwidth n) (θhat n p.1)
              fun i : Fin n => p.1 i) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
            (msKernelHess biweightDeriv (msExampleBandwidth n) (θhat n p.1)
              fun i : Fin n => p.1 i) θ}) atTop (𝓝 0)) ∧
      CondWeakConvOuterProb (Measure.infinitePi fun _ : ℕ => msVecExample)
        (fun n ω => (efronMeasure n).map fun w =>
          (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω w - θhat n ω)) atTop (P'.map sl) := by
  obtain ⟨Ω', _, P', G0, sl, hP', hG0m, hG0c, hG0, hslm, hsl⟩ := exists_msVecLimit
  set θ0 := msVecTheta0
  set Θ : Set E2 := closedBall θ0 2⁻¹
  set Z := Bool × ℝ × E2
  set μ : Measure (ℕ → Z) := Measure.infinitePi fun _ : ℕ => msVecExample with hμdef
  set Ht : ∀ n, (ℕ → Z) → E2 → E2 →L[ℝ] E2 →L[ℝ] ℝ := fun n ω θ =>
    msKernelHess biweightDeriv (msExampleBandwidth n) θ fun i : Fin n => ω i with hHt
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
  have hΘc : Convex ℝ Θ := convex_closedBall θ0 2⁻¹
  have hball : ball θ0 2⁻¹ ⊆ Θ := ball_subset_closedBall
  have hnull : ∀ θ : E2, msVecExample {z | msIndex θ z = 0} = 0 :=
    measure_msIndex_eq_zero hasMsCondDensity_msVecExample msVecDensity_le_one
  have hX : ∀ i, Measurable fun ω : ℕ → Z => ω i := fun i => measurable_pi_apply i
  have hlawn : ∀ n, μ.map (fun (ω : ℕ → Z) (i : Fin n) => ω i) =
      Measure.pi fun _ => msVecExample :=
    fun n => Measure.map_infinitePi_fin_eq_pi msVecExample n
  obtain ⟨d, hdΘ, hdapprox⟩ := exists_msTilt_candidates θ0 hΘc hη hball
  have hdist : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ‖θ - θ'‖ ≤ 1 := fun θ hθ θ' hθ' => by
    rw [← dist_eq_norm]
    have := dist_triangle_right θ θ' θ0
    rw [mem_closedBall] at hθ hθ'
    linarith
  -- the tilted sample criterion and a measurable near maximizer
  have hsel1 : ∀ n : ℕ, ∃ g : (ℕ → Z) → E2, Measurable g ∧ (∀ ω, g ω ∈ Θ) ∧
      ∀ ω, ∀ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 θ (ω i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 (g ω) (ω i) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ => d k)
      (f := fun (ω : ℕ → Z) θ => (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 θ (ω i))
      (fun k => measurable_const) (fun k _ => hdΘ k) (fun k => ?_) (fun ω θ hθ τ hτ => ?_)
      (fun ω => ⟨1, ?_⟩) (ermBootTol_pos n)
    · exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
        (measurable_msTiltCrit θ0 (d k)).comp (measurable_pi_apply (i : ℕ)))
    · obtain ⟨u, -, hu⟩ := hdapprox θ hθ
      obtain ⟨j, hj⟩ := (eventually_all.2 fun i : Fin n => hu (ω i)).exists
      refine ⟨u j, ?_⟩
      simp only [hj]
      linarith
    · rintro _ ⟨k, rfl⟩
      exact (le_abs_self _).trans (abs_inv_mul_sum_le_one
        (fun z => abs_msTiltCrit_le_one θ0 (d k) z) fun i : Fin n => ω i)
  choose θhat hθhatm hθhatΘ hθhatmax using hsel1
  -- the tilted reshaped bootstrap criterion with `H̃ₙ^MS` and a measurable near maximizer
  have hboot : ∀ n (j : Fin n), Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => p.1 (p.2 j) :=
    fun n j => measurable_from_prod_countable_left fun w => by
      exact measurable_pi_apply ((w j : Fin n) : ℕ)
  have hqm : ∀ n k, Measurable fun p : (ℕ → Z) × (Fin n → Fin n) =>
      quadDrift (θhat n p.1) (Ht n p.1 (θhat n p.1)) (d k) :=
    measurable_biweight_drift θhat hθhatm d
  have hsel2 : ∀ n : ℕ, ∃ g : (ℕ → Z) × (Fin n → Fin n) → E2, Measurable g ∧ (∀ p, g p ∈ Θ) ∧
      ∀ p, ∀ θ ∈ Θ,
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (Ht n p.1 (θhat n p.1)) θ ≤
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (Ht n p.1 (θhat n p.1)) (g p) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ => d k)
      (f := fun (p : (ℕ → Z) × (Fin n → Fin n)) θ =>
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (Ht n p.1 (θhat n p.1)) θ)
      (fun k => measurable_const) (fun k _ => hdΘ k) (fun k => ?_) (fun p θ hθ τ hτ => ?_)
      (fun p => ⟨2 + ‖Ht n p.1 (θhat n p.1)‖ / 2, ?_⟩) (ermBootTol_pos n)
    · simp only [reshape, sampleMean]
      exact ((measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ =>
        (measurable_msTiltCrit θ0 (d k)).comp (hboot n j))).sub
        (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
          (measurable_msTiltCrit θ0 (d k)).comp ((measurable_pi_apply (i : ℕ)).comp
            measurable_fst)))).add (hqm n k)
    · obtain ⟨u, hut, hu⟩ := hdapprox θ hθ
      have hev : ∀ᶠ j in atTop, (∀ i : Fin n, msTiltCrit θ0 (d (u j)) (p.1 (p.2 i)) =
          msTiltCrit θ0 θ (p.1 (p.2 i))) ∧ ∀ i : Fin n, msTiltCrit θ0 (d (u j)) (p.1 i) =
          msTiltCrit θ0 θ (p.1 i) :=
        (eventually_all.2 fun i => hu _).and (eventually_all.2 fun i => hu _)
      have hcq : Continuous fun θ' : E2 => quadDrift (θhat n p.1) (Ht n p.1 (θhat n p.1)) θ' := by
        simp only [quadDrift]; fun_prop
      have hql := (hcq.tendsto θ).comp hut
      have hlt := hql.eventually (lt_mem_nhds (show
        quadDrift (θhat n p.1) (Ht n p.1 (θhat n p.1)) θ - τ <
          quadDrift (θhat n p.1) (Ht n p.1 (θhat n p.1)) θ by linarith))
      obtain ⟨j, hj1, hj2⟩ := (hev.and hlt).exists
      refine ⟨u j, ?_⟩
      simp only [reshape, sampleMean, hj1.1, hj1.2]
      simp only [Function.comp_apply] at hj2
      linarith
    · rintro _ ⟨k, rfl⟩
      simp only [reshape, sampleMean]
      have h1 := (le_abs_self _).trans (abs_inv_mul_sum_le_one
        (fun z => abs_msTiltCrit_le_one θ0 (d k) z) fun j : Fin n => p.1 (p.2 j))
      have h2 := neg_abs_le ((n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 (d k) (p.1 i))
      have h3 := abs_inv_mul_sum_le_one (fun z => abs_msTiltCrit_le_one θ0 (d k) z)
        fun i : Fin n => p.1 i
      have h4 := (le_abs_self _).trans (abs_quadDrift_le (θhat n p.1) (d k)
        (Ht n p.1 (θhat n p.1)) (hdist _ (hdΘ k) _ (hθhatΘ n p.1)))
      linarith
  choose g hgm hgΘ hgmax using hsel2
  set θt : ∀ n, (ℕ → Z) → (Fin n → Fin n) → E2 := fun n ω w => g n (ω, w) with hθtdef
  -- near maximization of the tilted criteria, then of the paper's criteria
  have hnearT : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 (θhat n ω) (ω i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 θ (ω i)})
      atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le hε] with n hn
    symm
    refine measure_mono_null (fun ω ⟨θ, hθ, hlt⟩ => ?_) measure_empty
    have := hθhatmax n ω θ hθ
    linarith
  have hnearbT : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (Ht n p.1 (θhat n p.1)) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (Ht n p.1 (θhat n p.1)) θ}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le hε] with n hn
    symm
    refine measure_mono_null (fun p ⟨θ, hθ, hlt⟩ => ?_) measure_empty
    have := hgmax n p θ hθ
    simp only [hθtdef] at hlt
    linarith
  have hnear := tendsto_near_msCritVec_of_msTilt_iid (μ := μ) (P := msVecExample) hnull θ0
    (Θ := Θ) (X := fun i (ω : ℕ → Z) => ω i) hX hlawn (θhat := θhat) hnearT
  have hnearb := tendsto_near_reshape_msCritVec_of_msTilt (μ := μ) (P := msVecExample) hnull θ0
    (Θ := Θ) (X := fun i (ω : ℕ → Z) => ω i) hX hlawn (θhat := θhat)
    (Ht := fun n ω => Ht n ω (θhat n ω)) (θt := θt) hnearbT
  refine ⟨Ω', inferInstance, P', sl, θhat, θt, hP', hslm, hθhatm, fun n => hgm n, hθhatΘ,
    fun n ω w => hgΘ n (ω, w), hnear, hnearb, ?_⟩
  -- the hypotheses of the general theorem
  have hreg := indexRegular_msVecExample
  have hhess : ∀ v : E2, indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2)
      (fun _ _ => 2) θ0 v v = -‖v‖ ^ 2 := indexHess_msVecExample
  have hpd : ∀ v : E2, v ≠ 0 →
      indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2) (fun _ _ => 2) θ0 v v < 0 := by
    intro v hv
    rw [hhess, neg_lt_zero]
    exact pow_pos (norm_pos_iff.2 hv) 2
  have huniq : ∀ θ ∈ Θ, θ ≠ θ0 →
      ∫ z, msCritVec θ z ∂msVecExample < ∫ z, msCritVec θ0 z ∂msVecExample := by
    intro θ hθ hne
    rw [integral_msCritVec_msVecExample hθ,
      integral_msCritVec_msVecExample (mem_closedBall_self hη.le), sub_self, norm_zero]
    have : 0 < ‖θ - θ0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  have hfc : ∀ᵐ z ∂msVecExample, ContinuousAt (msVecDensity z.2.2) (-⟪z.2.2, θ0⟫) := by
    have hS : MeasurableSet {z : Bool × ℝ × E2 | z.2.2 ∉ ({msVecBasis 0, msVecBasis 1} :
        Set E2)} :=
      ((measurableSet_insert.2 (measurableSet_singleton _)).compl).preimage
        (measurable_snd.comp measurable_snd)
    have hnull' : msVecExample {z : Bool × ℝ × E2 | z.2.2 ∉ ({msVecBasis 0, msVecBasis 1} :
        Set E2)} = 0 := by
      rw [msVecExample, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.map_apply (measurable_msVecEmbed _) hS,
        Measure.map_apply (measurable_msVecEmbed _) hS]
      have e : ∀ j : Fin 2, msVecEmbed (msVecBasis j) ⁻¹' {z : Bool × ℝ × E2 |
          z.2.2 ∉ ({msVecBasis 0, msVecBasis 1} : Set E2)} = ∅ := fun j => by
        ext w; fin_cases j <;> simp [msVecEmbed]
      rw [e, e]; simp
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) hnull'
    simp only [mem_ofPred_eq] at hz ⊢
    intro hmem
    apply hz
    have hval : -⟪z.2.2, θ0⟫ = 2⁻¹ := by
      rcases hmem with h | h <;> rw [h, inner_basis_msVecTheta0] <;> norm_num
    rw [hval]
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 (2⁻¹ : ℝ) := isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hIoo] with t ht
    simp [msVecDensity, indicator_of_mem (Ioo_subset_Icc_self ht)]
  have hcov : msCov msVecExample msVecDensity θ0 = fun s t =>
      ∑ j : Fin 2, twoSidedBrownianCov 2⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫ :=
    funext fun s => funext fun t => msCov_msVecExample s t
  have hsl' : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2) (fun _ _ => 2) θ0
        s s / 2 < G0 ω (sl ω) + indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2)
          (fun _ _ => 2) θ0 (sl ω) (sl ω) / 2 := by
    filter_upwards [hsl] with ω h s hs
    rw [hhess, hhess]
    have := h s hs
    linarith
  have hrh := tendsto_msExampleBandwidth_rate
  exact condWeakConvOuterProb_msVecBootstrap_argmax_msKernelHess msVecExample
    hasMsCondDensity_msVecExample measurable_msVecDensity msVecDensity_nonneg
    msVecDensity_le_one integrable_norm_x2_pow_four_msVecExample (isCompact_closedBall θ0 2⁻¹)
    hΘc hη hball hfc hasSignedIndexDensity_msVecExample hreg abs_msVecSignedDensity_le
    (Eventually.of_forall fun v => continuousAt_const) hpd huniq integrable_biweightDeriv
    integrable_mul_biweightDeriv integrable_biweightDeriv_sq integral_biweightDeriv
    integral_mul_biweightDeriv abs_biweightDeriv_sub_le continuous_biweightLip.measurable
    integrable_biweightLip_sq msExampleBandwidth_pos tendsto_msExampleBandwidth hrh hG0m hG0c
    (hcov ▸ hG0) hslm hsl' hX hlawn hθhatm hθhatΘ hnear (θt := θt) (fun n => hgm n)
    (fun n ω w => hgΘ n (ω, w)) hnearb


end Example

end CubeRoot

end EmpiricalProcess
