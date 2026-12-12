/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiPop
import EmpiricalProcess.Statistics.TwoSample

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.1 with `d ≥ 1`: display (9)

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 4.1 (pp. 2211–2212), Theorem 1,
display (9) (p. 2210), and its Supplemental Material, Section A.2 (Condition MS and
Corollary MS, pp. 14–17).

The maximum score estimator in the binary response model `y = 1(x₁ + x₂′θ₀ + u ≥ 0)` with `d`
free coefficients maximizes `M̂ₙ(θ) = n⁻¹∑ᵢ m_MS(zᵢ, θ)`,
`m_MS(z, θ) = (2y − 1) 1(x₁ + ⟪x₂, θ⟫ ≥ 0)`, over a parameter set `Θ`. This file proves
Theorem 1, display (9), `n^{1/3}(θ̂ₙ − θ₀) ⇝ argmax_s {G₀(s) − ½ s′H_MS s}` with `G₀` a centred
Gaussian process with the covariance kernel `C_MS` of Corollary MS, for `x₂` in any
finite-dimensional real inner product space `E` (the paper: `ℝᵈ`), verifying Condition CRA from
the conditions of Condition MS listed below.

## Main declarations

* `weakConv_estimator_argmax_of_CRA_iid_closedBall`: Theorem 1, display (9), from Condition CRA
  for i.i.d. data, as `weakConv_estimator_argmax_of_CRA_iid` but with the measurability
  hypotheses of Lemma A.5 required only for the closed balls `{‖s‖ ≤ R}`; weak convergence in
  `ℓ^∞(K)` for every compact `K` follows by restriction.
* `exists_coercive_of_posDef`: positive definiteness of a continuous bilinear form on a
  finite-dimensional space gives a coercivity constant.
* `weakConv_msVecEstimator_argmax`: **Theorem 1, display (9), for the maximum score estimator
  with `d ≥ 1`**, with no literature hypothesis, for every limit process with the stated
  properties.

## Condition MS in the form used

* (ii), density part: conditionally on `x₂`, `x₁` has a jointly measurable density `f(x₂, ·)`
  with `0 ≤ f ≤ B` (`HasMsCondDensity`), continuous at `−⟪x₂, θ₀⟫` for almost every `x₂`, and
  `E‖x₂‖ < ∞`.
* (iii): `Θ` is compact and convex with `ball θ₀ η ⊆ Θ`.
* (iv): `M_MS(θ) = E m_MS(z, θ)` has a derivative `DM` on `ball θ₀ η`, `DM` has a derivative
  `D²M` there, continuous at `θ₀`, and `H_MS = −D²M(θ₀)` is positive definite; `θ₀` is the unique
  maximizer of `M_MS` on `Θ`.

## Deviations

The theorem is neither weaker nor stronger than the paper's overall: its density and moment
conditions are weaker than Condition MS, but it adds the convexity of `Θ`, the uniqueness of the
maximizer `θ₀` of `M_MS` on `Θ` (`huniq`), and the limit-process hypotheses.

* `Θ` is assumed convex (the paper: compact with `θ₀` interior). Convexity is used for the
  pointwise separability of the localized classes, a requirement of the library's route through
  Theorem 2.11.24, not of the paper; see `EmpiricalProcess.Literature.CubeRootMaxScoreMultiCrit`.
* The paper's Condition MS (i), the positivity of the density and of `P(y = 1 | x)`, the support
  condition, `E‖x₂‖² < ∞`, and the smoothness orders `S_F`, `S_M` are not used. The
  identification of `θ₀` as the unique maximizer of `M_MS` (asserted without proof on p. 16)
  and the formula `H_MS = 2E[f_{u|x₁x₂}(0 | −⟪x₂, θ₀⟫, x₂) f_{x₁|x₂}(−⟪x₂, θ₀⟫ | x₂) x₂x₂′]` are
  not used here; `θ₀` and `H_MS = −D²M(θ₀)` enter through `M_MS`. In
  `weakConv_msVecEstimator_argmax_of_signedDensity`
  (`EmpiricalProcess.Literature.CubeRootMaxScoreMultiHessian`) the smoothness of `M_MS`, the
  form `H_MS = E[κ'(x₂, −⟪x₂, θ₀⟫) x₂x₂′]` for an abstract signed conditional density `κ` with
  derivative `κ'`, and the uniqueness of `θ₀` from sign conditions on `κ` are derived. The
  `f_{u|x₁x₂}` form of `κ'` and the passage from `Median(u | x) = 0` to the sign conditions are
  the separate lemmas `hasDerivAt_twoMul_sub_one_mul` and `signedDensity_sign_of_median`.
* The limit process enters as hypotheses: a centred Gaussian process `G₀` with covariance
  `C_MS` (`msCov`), every path continuous, and a measurable `ŝ` that is almost surely the unique
  maximizer of `G₀(s) − ½ s′H_MS s`. Its existence for a general law of `x₂` (a Gaussian white
  noise integral) is not formalized; for one concrete law with `d = 2` it is constructed in
  `EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample`.
* Measurability: the tilted criterion of `EmpiricalProcess.Literature.CubeRootMaxScoreMultiCrit`
  (equal to `m_MS` almost surely and, in the sample, up to `dim E / n` outside a null event of
  ties) carries Condition CRA; near maximizers of the paper's `M̂ₙ` are near maximizers of the
  tilted sample criterion (`tendsto_near_msTilt_of_msCritVec`).

## Not formalized

Condition CRA for Sections 4.2–4.3 is not in this file: it is verified for the panel maximum
score estimator in `EmpiricalProcess.Literature.CubeRootPanelMaxScore` (displays (9), (10)) and
for the conditional maximum score estimator in `EmpiricalProcess.Literature.CubeRootCondMaxScore`
(display (9)). Lemma MS (ii) is `tendsto_msKernelHess_mse`
(`EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessianMSE`). Lemma MS (i) for the kernel-based
estimator `H̃ₙ^MS` (Condition K; under a bandwidth condition stronger than the paper's) is
`tendstoOuterProb_msKernelHess` (`EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessian`).
Display (10) for `d ≥ 1` is
`condWeakConvOuterProb_msVecBootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrap`). The smoothness of `M_MS`, the
form `H_MS = E[κ'(x₂, −⟪x₂, θ₀⟫) x₂x₂′]` and the uniqueness of `θ₀` from sign conditions on a
signed conditional density `κ` are in `EmpiricalProcess.Literature.CubeRootIndexCriterion` and
`EmpiricalProcess.Literature.CubeRootMaxScoreMultiHessian`; the sign conditions follow from
`Median(u | x) = 0` by the separate lemma `signedDensity_sign_of_median`.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Display (9) with the measurability hypotheses on balls -/

section Balls

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 1, display (9)** (p. 2210) **from Condition CRA, with the measurability
hypotheses of Lemma A.5 on closed balls only**: as `weakConv_estimator_argmax_of_CRA_iid`, with
`hpsep` and `hsmeas` required for `K = {‖s‖ ≤ R}`, `R > 0`, instead of every compact `K`. For a
compact `K ⊆ {‖s‖ ≤ R}` the convergence `Ĝₙ ⇝ G₀` in `ℓ^∞(K)` is the image of the convergence in
`ℓ^∞({‖s‖ ≤ R})` under the restriction map, which is continuous (continuous mapping theorem,
van der Vaart and Wellner (2023), Theorem 1.3.6, p. 19).

Non-vacuity: `weakConv_msVecEstimator_argmax` applies this theorem, and its hypotheses are all
discharged for the concrete law of `weakConv_msVecExample_argmax`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample`), with a nondegenerate limit. -/
theorem weakConv_estimator_argmax_of_CRA_iid_closedBall (P : Measure 𝒳) [IsProbabilityMeasure P]
    [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {q : ℕ → ℝ}
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P) {M0 : E → ℝ}
    (hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ, |∫ z, m n θ z ∂P - M0 θ| ≤ ε)
    (hwsep : ∀ δ : ℝ, 0 < δ → ∃ c > 0, ∀ θ ∈ Θ, δ ≤ dist θ θ0 → M0 θ + c ≤ M0 θ0)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, m n θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ (-D2M0 θ0) h h)
    {K0 A0 C A : ℝ} {e0 : ℕ → ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P|) ≤
        ENNReal.ofReal (K0 * Real.sqrt (e0 n / n)))
    (hmom0 : ∀ᶠ n in atTop, q n * e0 n ≤ A0)
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (C * Real.sqrt ((∫ z, dbar n δ z ^ 2 ∂P) / n)))
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ}
    (hcov : ∀ s t : E, Tendsto (fun n => r n * q n * ∫ z, (m n (θ0 + (r n)⁻¹ • s) z -
      m n θ0 z) * (m n (θ0 + (r n)⁻¹ • t) z - m n θ0 z) ∂P) atTop (𝓝 (C0 s t)))
    (hpsep : ∀ R : ℝ, 0 < R → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m (closedBall 0 R) n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m (closedBall 0 R) n s z)))
    (hsmeas : ∀ R : ℝ, 0 < R → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x =>
        indepSignedSup (closePairIncr (changingClassArray
          (cubeRootClass Θ r θ0 m (closedBall 0 R)) n) δ) (x, e))
    {GK : ∀ K : Set E, ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n x (s : K), GK K n x s = localize Θ (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s)
    {G0 : Ω' → E → ℝ} {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0K : ∀ K : Set E, IsCompact K → ∀ ω (s : K), G0K K ω s = G0 ω s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K),
      IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    {θhat : ∀ n, (Fin n → 𝒳) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, m n (θhat n x) (x i) + ε / r n ^ 2 < (n : ℝ)⁻¹ * ∑ i, m n θ (x i)})
      atTop (𝓝 0))
    {sl : Ω' → E} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s + -(1 / 2) * (-D2M0 θ0) s s) ∧
      ∀ s, s ≠ sl ω → G0 ω s + -(1 / 2) * (-D2M0 θ0) s s <
        G0 ω (sl ω) + -(1 / 2) * (-D2M0 θ0) (sl ω) (sl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | sl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n x => r n • (θhat n x - θ0)) atTop
      (P'.map sl) := by
  have hosc := exists_eventually_norm_sub_le_of_uniform hη hD2unif hD2cont
  have hH := tendsto_norm_add_neg_of_tendstoUniformly hη hD2unif
  -- `Qₙ(s) = o(√n)` from Lemma A.2
  have hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0) := by
    intro s
    have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds
      (x := |-(1 / 2) * (-D2M0 θ0) s s| + 1)).div_atTop hs)
    filter_upwards [eventually_abs_localize_sub_quad_le hη hint hr hDM hD2M hosc hH hD1 ‖s‖
      one_pos] with n hn
    have h := hn s le_rfl
    have h2 := abs_sub_abs_le_abs_sub (localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s)
      (-(1 / 2) * (-D2M0 θ0) s s)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  -- convergence on every compact set, through a closed ball
  have hconv : ∀ K, IsCompact K → WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (GK K) atTop (P'.map (G0K K)) := by
    intro K hK
    obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
    set R := max R0 1
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hKR : K ⊆ closedBall (0 : E) R := hR0.trans (closedBall_subset_closedBall
      (le_max_left _ _))
    set KB := closedBall (0 : E) R
    have hKB : IsCompact KB := isCompact_closedBall 0 R
    have hB := weakConv_localize_of_CRA P hη hint hr hrq hq hm hmint hdm hd hd2 hmom hJ0 hent
      htail hlip hcov hQ hKB (hpsep R hR) (hsmeas R hR) (hGK KB hKB) (hG0Km KB hKB)
      (hG0Ktight KB hKB) (hG0Kmarg KB hKB)
    set ι : K → KB := fun s => ⟨s, hKR s.2⟩
    have hmap := hB.map (continuous_lInfPrecomp ι)
    have hX : (fun n x => lInfPrecomp ι (GK KB n x)) = GK K := by
      funext n x
      refine lp.ext (funext fun s => ?_)
      change GK KB n x (ι s) = GK K n x s
      rw [hGK KB hKB, hGK K hK]
    have hL : (P'.map (G0K KB)).map (lInfPrecomp ι) = P'.map (G0K K) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (continuous_lInfPrecomp ι).measurable.aemeasurable (hG0Km KB hKB)]
      congr 1
      funext ω
      refine lp.ext (funext fun s => ?_)
      change G0K KB ω (ι s) = G0K K ω s
      rw [hG0K KB hKB, hG0K K hK]
    rw [hX, hL] at hmap
    exact hmap
  exact weakConv_estimator_argmax_of_CRA (Ω := fun n => Fin n → 𝒳)
    (μ := fun n => Measure.pi fun _ : Fin n => P) (P := P') hη hint hr hrq hq
    (M := fun n θ => ∫ z, m n θ z ∂P) hdet hwsep hDM hD2M hD2unif hD2cont hD1 hκ hcoer
    (Mhat := fun n x θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i))
    (e := fun n δ => ∫ z, dbar n δ z ^ 2 ∂P) hmax0 hmom0 hmax hmom hGK hG0K hG0Km hconv
    hθhatΘ hnear hslm hpath hltight

end Balls

/-! ### Positive definiteness -/

section Coercive

/-- **Coercivity from positive definiteness** on a finite-dimensional space: if `H h h > 0` for
`h ≠ 0`, there is `κ > 0` with `2κ‖h‖² ≤ H h h` (minimum over the unit sphere). -/
theorem exists_coercive_of_posDef {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ h : E, h ≠ 0 → 0 < H h h) :
    ∃ κ > 0, ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ H h h := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨1, one_pos, fun h => ?_⟩
    rw [Subsingleton.elim h 0]; simp
  have hcont : Continuous fun h : E => H h h := by fun_prop
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hcont.continuousOn
  have hu0 : u ≠ 0 := by
    intro h; rw [h, mem_sphere, dist_self] at hu; norm_num at hu
  set c := H u u
  have hc : 0 < c := hpd u hu0
  refine ⟨c / 2, by positivity, fun h => ?_⟩
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hnh : 0 < ‖h‖ := norm_pos_iff.2 hh
  set v := ‖h‖⁻¹ • h
  have hv : v ∈ sphere (0 : E) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnh.ne']
  have h1 : c ≤ H v v := hmin hv
  have h2 : H h h = ‖h‖ ^ 2 * H v v := by
    have : h = ‖h‖ • v := by rw [smul_smul, mul_inv_cancel₀ hnh.ne', one_smul]
    conv_lhs => rw [this]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [h2]
  nlinarith [sq_nonneg ‖h‖]

end Coercive

/-! ### Display (9) for the maximum score estimator, `d ≥ 1` -/

section Display9

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 1, display (9), for the maximum score estimator with `d ≥ 1`** (Cattaneo, Jansson
and Nagasawa (2020), Section 4.1, p. 2212, and Corollary MS of the Supplemental Material,
p. 15; `qₙ = 1`, `rₙ = n^{1/3}`): for any approximate maximizer `θ̂ₙ ∈ Θ` of
`M̂ₙ(θ) = n⁻¹∑ᵢ (2yᵢ − 1) 1(x₁ᵢ + ⟪x₂ᵢ, θ⟫ ≥ 0)` (up to `o_P(rₙ⁻²)`),
`n^{1/3}(θ̂ₙ − θ₀) ⇝ ŝ`, where `ŝ` is the almost surely unique maximizer of
`s ↦ G₀(s) − ½ s′H_MS s`, `H_MS = −D²M_MS(θ₀)`, and `G₀` is a centred Gaussian process with
covariance `C_MS` (`msCov`) and continuous paths.

**Conditions** (Condition MS in the form described in the module docstring): a bounded,
jointly measurable conditional density `f(x₂, ·)` of `x₁` given `x₂` (`hd`, `hfm`, `hf0`, `hfB`),
continuous at `−⟪x₂, θ₀⟫` for almost every `x₂` (`hfc`), `E‖x₂‖ < ∞` (`hx2`); `Θ` compact and
convex with `ball θ₀ η ⊆ Θ`; `M_MS` twice differentiable on `ball θ₀ η` with `D²M_MS` continuous
at `θ₀` and `H_MS` positive definite (`hDM`, `hD2M`, `hD2c`, `hpd`); `θ₀` the unique maximizer of
`M_MS` on `Θ` (`huniq`).

**Condition CRA, verified** (p. 2209, `qₙ = 1`), for the tilted criterion `m̃` of
`EmpiricalProcess.Literature.CubeRootMaxScoreMultiCrit`, which equals `m_MS` almost surely.
(i): `|m̃| ≤ 1`, `M_MS` continuous (`continuous_integral_msCritVec`) with a well-separated
maximum (`exists_gap_of_isCompact`); (ii): from `hDM`, `hD2M`, `hD2c`, `hpd`
(`exists_coercive_of_posDef`); (iii): the envelope `d̄^δ = msEnv`, `E(d̄^δ)² ≤ 2Bδ E‖x₂‖`
(`integral_msEnv_sq_le`), and the uniform entropy bound of the VC classes
(`exists_uniformEntropyIntegral_msTilt_le`); (iv): the covariance limit `C_MS`
(`tendsto_msCov`); (v): the Lindeberg condition (trivial, `d̄ ≤ 1`) and the Lipschitz bound
(`integral_abs_msTiltCrit_sub_le`). Pollard's maximal inequality is `exists_pollard_msTilt`;
the separability and measurability hypotheses are `exists_countable_approx_cubeRootClass_msTilt`
with `measurable_indepSignedSup_of_approx`.

**Literature input.** None. The limit process is a hypothesis (`hG0m`, `hG0c`, `hG0`, `hslm`,
`hsl`); see the module docstring.

**Non-vacuity.** `weakConv_msVecExample_argmax`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample`) applies this theorem to a concrete
law with `d = 2` and a constructed limit process. -/
theorem weakConv_msVecEstimator_argmax (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P]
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
    {θhat : ∀ n, (Fin n → Bool × ℝ × E) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCritVec (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (P'.map sl) := by
  set m : E → Bool × ℝ × E → ℝ := msTiltCrit θ0 with hmdef
  have hm : ∀ θ, Measurable (m θ) := measurable_msTiltCrit θ0
  have hmi : ∀ θ, Integrable (m θ) P := integrable_msTiltCrit θ0
  have hB : 0 ≤ B := (hf0 0 0).trans (hfB 0 0)
  have hEx : 0 ≤ ∫ z, ‖z.2.2‖ ∂P := integral_nonneg fun z => norm_nonneg _
  set L := 2 * B * ∫ z, ‖z.2.2‖ ∂P with hLdef
  have hL0 : 0 ≤ L := by positivity
  set r : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  set M0 : E → ℝ := fun θ => ∫ z, m θ z ∂P with hM0
  have hM0eq : M0 = fun θ => ∫ z, msCritVec θ z ∂P := funext fun θ =>
    integral_msTiltCrit_eq hd hfB θ0 θ
  have hη2 : 0 < η / 2 := by linarith
  have hball2 : ball θ0 (η / 2) ⊆ ball θ0 η := ball_subset_ball (by linarith)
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
      HasFDerivAt (fun θ => ∫ z, m θ z ∂P) (DM θ) θ := by
    intro n θ hθ
    have := hDM θ (hball2 hθ)
    rwa [← hM0eq] at this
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
  -- Condition CRA (iv)
  have hcov : ∀ s t : E, Tendsto (fun n => r n * 1 * ∫ z, (m (θ0 + (r n)⁻¹ • s) z -
      m θ0 z) * (m (θ0 + (r n)⁻¹ • t) z - m θ0 z) ∂P) atTop (𝓝 (msCov P f θ0 s t)) := by
    intro s t
    simpa only [mul_one] using tendsto_msCov hd hfm hf0 hfB hx2 θ0 hfc hr s t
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
  -- the localized process as an element of `ℓ^∞(K)`
  have hloc_bdd : ∀ (K : Set E) (n : ℕ) (x : Fin n → Bool × ℝ × E),
      BddAbove (range fun s : K => ‖localize Θ (r n) θ0
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) s‖) := by
    intro K n x
    refine ⟨r n ^ 2 * 4, ?_⟩
    rintro _ ⟨s, rfl⟩
    simp only [localize, Real.norm_eq_abs]
    by_cases hs : θ0 + (r n)⁻¹ • (s : E) ∈ Θ
    · rw [indicator_of_mem hs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      gcongr
      set θ := θ0 + (r n)⁻¹ • (s : E)
      have hmean : ∀ θ', |(n : ℝ)⁻¹ * ∑ i, m θ' (x i)| ≤ 1 := fun θ' =>
        abs_inv_mul_sum_le_one (fun z => abs_msTiltCrit_le_one θ0 θ' z) x
      have hint1 : ∀ θ', |∫ z, m θ' z ∂P| ≤ 1 := fun θ' => by
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ z, |m θ' z| ∂P ≤ ∫ _z, (1 : ℝ) ∂P :=
              integral_mono (hmi θ').abs (integrable_const _)
                fun z => abs_msTiltCrit_le_one θ0 θ' z
          _ = 1 := by simp
      simp only [Pi.sub_apply]
      have h1 := hmean θ; have h2 := hmean θ0; have h3 := hint1 θ; have h4 := hint1 θ0
      rw [abs_le] at h1 h2 h3 h4 ⊢
      constructor <;> linarith
    · rw [indicator_of_notMem hs, abs_zero]; positivity
  -- Pollard's maximal inequality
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
  -- near maximization of the tilted criterion
  have hnear' := tendsto_near_msTilt_of_msCritVec hnull θ0 hnear
  have hX : ∀ s, Measurable ((fun s ω => G0 ω s) s) := hG0m
  have hXc : ∀ ω, Continuous fun s => (fun s ω => G0 ω s) s ω := hG0c
  exact weakConv_estimator_argmax_of_CRA_iid_closedBall P hη2 (hball2.trans hint) hr hrq
    (Eventually.of_forall fun _ => one_pos) (m := fun _ => m)
    (fun _ θ => hm θ) (fun _ θ _ => hmi θ) (M0 := M0)
    (fun ε hε => Eventually.of_forall fun n θ _ => by simp [hM0, hε.le])
    (fun δ hδ => exists_gap_of_isCompact hΘ hM0cont.continuousOn huniq' hδ)
    hDMm (fun n θ hθ => hD2M θ (hball2 hθ))
    (D2M0 := D2M) (fun ε hε => Eventually.of_forall fun θ _ => by simp [hε.le]) hD2c
    (tendsto_const_nhds.congr fun n => by simp [hDM0]) hκ hcoer
    (K0 := Cp) (A0 := 1) (e0 := fun _ => 1) hmax0 (Eventually.of_forall fun _ => by norm_num)
    (dbar := fun _ δ => msEnv θ0 δ) (fun _ δ => measurable_msEnv θ0 δ)
    (fun _ δ θ _ hθ z => abs_msTiltCrit_sub_le_msEnv θ0 hθ z)
    (fun _ δ => MemLp.of_bound (measurable_msEnv θ0 δ).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (msEnv_nonneg _ _ _)]
        exact msEnv_le_one _ _ _))
    hmax hmom hJ0 (Eventually.of_forall fun n δ _ _ x => hJ2 Θ δ x)
    (fun R _ ε hε => ⟨1, Eventually.of_forall fun n => by
      have : {z : Bool × ℝ × E | (1 : ℝ) < 1 * msEnv θ0 (R / r n) z} = ∅ := by
        ext z; simp only [mem_ofPred_eq, one_mul, mem_empty_iff_false, iff_false, not_lt]
        exact msEnv_le_one _ _ _
      rw [this, indicator_empty, integral_zero, mul_zero, zero_div]; exact hε.le⟩)
    (fun R _ => ⟨L, Eventually.of_forall fun n θ θ' _ _ =>
      integral_abs_msTiltCrit_sub_le hd hf0 hfB hx2 θ0 θ θ'⟩)
    hcov hpsep hsmeas
    (GK := fun K n x => toLInf fun s : K => localize Θ (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) s)
    (fun K _ n x s => toLInf_apply (hloc_bdd K n x) s)
    (G0K := fun K ω => restrictLInf (hG0c ω) K)
    (fun K hK ω s => restrictLInf_apply (hG0c ω) hK s)
    (fun K hK => (measurable_restrictLInf_path (X := fun s ω => G0 ω s) hX hXc hK).aemeasurable)
    (fun K hK ε hε => exists_isCompact_le_map_restrictLInf_path (X := fun s ω => G0 ω s)
      hX hXc hK ε hε)
    (fun K hK k u => map_coordVec_map_restrictLInf_path hG0 hX hXc hK u)
    hθhatΘ hnear' hslm hpath' hltight

end Display9

end CubeRoot

end EmpiricalProcess
