/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootWeightedIndexPop
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrap

/-!
# Cattaneo, Jansson and Nagasawa (2020): Theorem 1 for weighted single-index criteria

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Theorem 1, displays (9) and (10) (p. 2210),
for the weighted single-index criteria

`m(z, θ) = w(z) 1(x₁(z) + ⟪x₂(z), θ⟫ ≥ 0)` (`indexCrit`)

with a bounded weight `|w| ≤ W` that does not depend on `n` (`qₙ = 1`, `rₙ = n^{1/3}`). This
covers the maximum score estimator of Section 4.1 (`w = 2y − 1`) and the panel maximum score
estimator of Section 4.2 (`w = y = Y₂ − Y₁`; Supplemental Material, Condition PMS and
Corollary PMS, p. 21; see `EmpiricalProcess.Literature.CubeRootPanelMaxScore`).

## Main declarations

* `weakConv_indexEstimator_argmax`: **Theorem 1, display (9)**, with Condition CRA verified for
  the tilted criterion `m̃` of `EmpiricalProcess.Literature.CubeRootWeightedIndexCrit`.
* `condWeakConvOuterProb_indexBootstrap_argmax`: **Theorem 1, display (10)** (Efron's
  bootstrap of the reshaped criterion), for every estimator `H̃ₙ →_P H₀`.

## Conditions

* the regressors `(x₁, x₂)` have a bounded conditional density `f(x₂, ·)` of `x₁` given `x₂`
  (`HasMsCondDensity` for the law of `(true, x₁, x₂)`), and `E‖x₂‖ < ∞`;
* the weighted conditional density `ψ(v, t) = E[w² | x₁ = t, x₂ = v] f(v, t)`
  (`HasIndexWeightDensity`) is bounded, measurable, and `ψ(x₂, ·)` is continuous at
  `−⟪x₂, θ₀⟫` for almost every `x₂`;
* `Θ` is compact and convex with `ball θ₀ η ⊆ Θ`; `M(θ) = E m(z, θ)` is twice differentiable on
  `ball θ₀ η` with `D²M` continuous at `θ₀` and `H₀ = −D²M(θ₀)` positive definite; `θ₀` is the
  unique maximizer of `M` on `Θ`;
* the limit process: a centred Gaussian process `G₀` with covariance `C = indexCov P x₂ ψ θ₀`,
  continuous paths, and a measurable almost surely unique maximizer `ŝ` of
  `G₀(s) − ½ s′H₀s`.

## Deviations

* `Θ` convex (the paper: compact with `θ₀` interior); used for the pointwise separability of
  the localized classes, a requirement of the library's route through Theorem 2.11.24.
* Smoothness of `M`, positive definiteness of `H₀` and identification of `θ₀` are assumed in
  the form above (as in the paper's Conditions MS (iv), PMS (iv)); for the specific criteria
  they can be derived from a signed conditional density through
  `EmpiricalProcess.Literature.CubeRootIndexCriterion`.
* The limit process enters through its properties; its existence for a general law is not
  formalized.
* Measurability of `θ̂ₙ` and `θ̃*ₙ` (display (10)); the paper leaves it implicit.

**Literature input.** None.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {Z : Type*} [MeasurableSpace Z] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `|n⁻¹∑ᵢ g(xᵢ)| ≤ W` when `|g| ≤ W`. -/
theorem abs_inv_mul_sum_le_of_abs_le {α : Type*} {n : ℕ} {g : α → ℝ} {W : ℝ} (hW0 : 0 ≤ W)
    (hg : ∀ z, |g z| ≤ W) (x : Fin n → α) : |(n : ℝ)⁻¹ * ∑ i, g (x i)| ≤ W := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hW0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_mul, abs_inv, Nat.abs_cast]
  have : |∑ i, g (x i)| ≤ n * W := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => hg (x i)).trans (by simp))
  calc (n : ℝ)⁻¹ * |∑ i, g (x i)| ≤ (n : ℝ)⁻¹ * (n * W) := by gcongr
    _ = W := by field_simp

/-! ### Display (9) -/

section Display9

/-- **Theorem 1, display (9), for weighted single-index criteria** (Cattaneo, Jansson and
Nagasawa (2020), p. 2210, with Condition CRA verified as in the proofs of Corollaries MS and
PMS of the Supplemental Material, pp. 15–17, 21; `qₙ = 1`, `rₙ = n^{1/3}`): for any approximate
maximizer `θ̂ₙ ∈ Θ` of `M̂ₙ(θ) = n⁻¹∑ᵢ w(zᵢ) 1(x₁(zᵢ) + ⟪x₂(zᵢ), θ⟫ ≥ 0)` (up to `o_P(rₙ⁻²)`),
`n^{1/3}(θ̂ₙ − θ₀) ⇝ ŝ`, the almost surely unique maximizer of `s ↦ G₀(s) − ½ s′H₀s`,
`H₀ = −D²M(θ₀)`, with `G₀` a centred Gaussian process with covariance
`C(s, t) = E[ψ(x₂, −⟪x₂, θ₀⟫) K(⟪x₂, s⟫, ⟪x₂, t⟫)]` (`indexCov`). The conditions are listed in
the module docstring.

**Condition CRA, verified** (p. 2209, `qₙ = 1`) for the tilted criterion `m̃`, equal to `m`
almost surely: (i) `|m̃| ≤ W`, `M` continuous with a well-separated maximum; (ii) from the
derivative hypotheses; (iii) the envelope `|w| d̄^δ` with `E(|w| d̄^δ)² ≤ 2W²Bδ E‖x₂‖` and the
uniform entropy bound of the VC classes; (iv) the covariance limit (`tendsto_indexCov`); (v) the
Lindeberg condition (trivial, `|w| d̄ ≤ W`) and the Lipschitz bound. Pollard's maximal
inequality is `exists_pollard_indexTilt`.

**Literature input.** None.

**Non-vacuity.** `weakConv_pmsExample_argmax`
(`EmpiricalProcess.Literature.CubeRootPanelMaxScoreExample`) applies this theorem (through
`weakConv_pmsEstimator_argmax`) to a concrete panel law with `d = 2` and a constructed limit
process. -/
theorem weakConv_indexEstimator_argmax (P : Measure Z) [IsProbabilityMeasure P]
    {w x1 : Z → ℝ} {x2 : Z → E} (hw : Measurable w) (hx1 : Measurable x1)
    (hx2 : Measurable x2) {W : ℝ} (hW : ∀ z, |w z| ≤ W)
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f)
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    {ψ : E → ℝ → ℝ} (hψ : HasIndexWeightDensity P w x1 x2 ψ)
    (hψm : Measurable (Function.uncurry ψ)) {Bψ : ℝ} (hψ0 : ∀ v t, 0 ≤ ψ v t)
    (hψB : ∀ v t, ψ v t ≤ Bψ) (hx2i : Integrable (fun z => ‖x2 z‖) P)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ) (hψc : ∀ᵐ z ∂P, ContinuousAt (ψ (x2 z)) (-⟪x2 z, θ0⟫))
    {DM : E → E →L[ℝ] ℝ} {D2M : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, indexCrit w x1 x2 θ z ∂P) (DM θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) (hD2c : ContinuousAt D2M θ0)
    (hpd : ∀ h : E, h ≠ 0 → D2M θ0 h h < 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, indexCrit w x1 x2 θ z ∂P < ∫ z, indexCrit w x1 x2 θ0 z ∂P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (indexCov P x2 ψ θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2M θ0 s s / 2 < G0 ω (sl ω) + D2M θ0 (sl ω) (sl ω) / 2)
    {θhat : ∀ n, (Fin n → Z) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, indexCrit w x1 x2 (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, indexCrit w x1 x2 θ (x i)}) atTop (𝓝 0)) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (P'.map sl) := by
  set m : E → Z → ℝ := indexTiltCrit w x1 x2 θ0 with hmdef
  have hm : ∀ θ, Measurable (m θ) := measurable_indexTiltCrit hw hx1 hx2 θ0
  have hmi : ∀ θ, Integrable (m θ) P := integrable_indexTiltCrit hw hx1 hx2 hW θ0
  obtain ⟨z0⟩ : Nonempty Z := nonempty_of_isProbabilityMeasure P
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW z0)
  have hB : 0 ≤ B := (hf0 0 0).trans (hfB 0 0)
  have hEx : 0 ≤ ∫ z, ‖x2 z‖ ∂P := integral_nonneg fun z => norm_nonneg _
  set L := W * (2 * B * ∫ z, ‖x2 z‖ ∂P) with hLdef
  set r : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  set M0 : E → ℝ := fun θ => ∫ z, m θ z ∂P with hM0
  have hM0eq : M0 = fun θ => ∫ z, indexCrit w x1 x2 θ z ∂P := funext fun θ =>
    integral_indexTiltCrit_eq hx1 hx2 hd hfB θ0 θ
  have hη2 : 0 < η / 2 := by linarith
  have hball2 : ball θ0 (η / 2) ⊆ ball θ0 η := ball_subset_ball (by linarith)
  have hr0 : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * 1 = r n ^ 3 := Eventually.of_forall fun n => by
    simp only [hrdef, mul_one]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hnull : ∀ θ : E, P {z | x1 z + ⟪x2 z, θ⟫ = 0} = 0 :=
    measure_index_eq_zero hx1 hx2 hd hfB
  -- Condition CRA (i)–(ii)
  have hM0cont : Continuous M0 := by
    rw [hM0eq]; exact continuous_integral_indexCrit hw hx1 hx2 hW hd hf0 hfB hx2i
  have huniq' : ∀ θ ∈ Θ, θ ≠ θ0 → M0 θ < M0 θ0 := by
    rw [hM0eq]; exact huniq
  have hlocmax : IsLocalMax (fun θ => ∫ z, indexCrit w x1 x2 θ z ∂P) θ0 := by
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
  obtain ⟨a, b, ha, hb, hJ⟩ := exists_uniformEntropyIntegral_indexTilt_le hx1 hx2 θ0
  obtain ⟨-, hJ2⟩ := hJ w hw
  have hJ0 : Tendsto (fun x : ℝ => ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcn : Continuous fun x : ℝ => a * max x 0 + b * Real.sqrt (max x 0) := by fun_prop
    have := ENNReal.tendsto_ofReal (hcn.tendsto 0)
    simp only [max_self, Real.sqrt_zero, mul_zero, add_zero, ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hmom : ∀ᶠ n : ℕ in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      (1 : ℝ) * ∫ z, indexEnv w x1 x2 θ0 δ z ^ 2 ∂P ≤ (W ^ 2 * (2 * B * ∫ z, ‖x2 z‖ ∂P)) * δ :=
    Eventually.of_forall fun n δ hδ _ => by
      rw [one_mul]
      have := integral_indexEnv_sq_le hx1 hx2 hW hd hf0 hfB hx2i θ0 hδ.le
      linarith
  -- Condition CRA (iv)
  have hcov : ∀ s t : E, Tendsto (fun n => r n * 1 * ∫ z, (m (θ0 + (r n)⁻¹ • s) z -
      m θ0 z) * (m (θ0 + (r n)⁻¹ • t) z - m θ0 z) ∂P) atTop
      (𝓝 (indexCov P x2 ψ θ0 s t)) := fun s t =>
    tendsto_indexCov hw hx1 hx2 hd hfB hψ hψm hψ0 hψB hx2i θ0 hψc hr s t
  -- separability and measurability on closed balls
  have hΘcl : IsClosed Θ := hΘ.isClosed
  have happrox := fun (R : ℝ) (hR : 0 < R) (n : ℕ) =>
    exists_countable_approx_cubeRootClass_indexTilt w x1 x2 θ0 hΘc hΘcl hη hint r hR n (hr0 n)
  have hpsep : ∀ R : ℝ, 0 < R → ∀ n, ∃ 𝓖 : Set (Z → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 (fun _ => m) (closedBall 0 R) n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → Z → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop
          (𝓝 (cubeRootClass Θ r θ0 (fun _ => m) (closedBall 0 R) n s z)) := by
    intro R hR n
    obtain ⟨S, hSc, hS⟩ := happrox R hR n
    refine ⟨cubeRootClass Θ r θ0 (fun _ => m) (closedBall 0 R) n '' S, image_subset_range _ _,
      hSc.image _, fun s => ?_⟩
    obtain ⟨v, hvS, -, hvz⟩ := hS s
    exact ⟨fun k => cubeRootClass Θ r θ0 (fun _ => m) (closedBall 0 R) n (v k),
      fun k => mem_image_of_mem _ (hvS k), fun z => tendsto_const_nhds.congr' (by
        filter_upwards [hvz z] with k hk; exact hk.symm)⟩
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
    obtain ⟨v, hvS, hv, hvz⟩ := hS u
    exact ⟨v, hvS, hv, fun i y => (tendsto_const_nhds.congr' (by
      filter_upwards [hvz y] with k hk; exact hk.symm)).const_mul _⟩
  -- the localized process as an element of `ℓ^∞(K)`
  have hloc_bdd : ∀ (K : Set E) (n : ℕ) (x : Fin n → Z),
      BddAbove (range fun s : K => ‖localize Θ (r n) θ0
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) s‖) := by
    intro K n x
    refine ⟨r n ^ 2 * (4 * W), ?_⟩
    rintro _ ⟨s, rfl⟩
    simp only [localize, Real.norm_eq_abs]
    by_cases hs : θ0 + (r n)⁻¹ • (s : E) ∈ Θ
    · rw [indicator_of_mem hs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      gcongr
      set θ := θ0 + (r n)⁻¹ • (s : E)
      have hmean : ∀ θ', |(n : ℝ)⁻¹ * ∑ i, m θ' (x i)| ≤ W := fun θ' =>
        abs_inv_mul_sum_le_of_abs_le hW0 (fun z => (abs_indexTiltCrit_le w x1 x2 θ0 θ' z).trans
          (hW z)) x
      have hint1 : ∀ θ', |∫ z, m θ' z ∂P| ≤ W := fun θ' => by
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ z, |m θ' z| ∂P ≤ ∫ _z, W ∂P :=
              integral_mono (hmi θ').abs (integrable_const _)
                fun z => (abs_indexTiltCrit_le w x1 x2 θ0 θ' z).trans (hW z)
          _ = W := by simp
      simp only [Pi.sub_apply]
      have h1 := hmean θ; have h2 := hmean θ0; have h3 := hint1 θ; have h4 := hint1 θ0
      rw [abs_le] at h1 h2 h3 h4 ⊢
      constructor <;> linarith
    · rw [indicator_of_notMem hs, abs_zero]; positivity
  -- Pollard's maximal inequality
  obtain ⟨Cp, -, hCp⟩ := exists_pollard_indexTilt hx1 hx2 θ0
  have hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P|) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((fun _ : ℕ => ∫ z, w z ^ 2 ∂P) n / n)) :=
    eventually_atTop.2 ⟨1, fun n hn => (hCp P w hw hW (by omega)).1 Θ hΘc η hη hint⟩
  have hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((∫ z, indexEnv w x1 x2 θ0 δ z ^ 2 ∂P) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ hδ _ => (hCp P w hw hW (by omega)).2 δ hδ⟩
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
  have hnear' := (tendsto_near_indexTilt_iff_indexCrit hx1 hx2 hW hnull θ0).1 hnear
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
    (K0 := Cp) (A0 := ∫ z, w z ^ 2 ∂P) (e0 := fun _ => ∫ z, w z ^ 2 ∂P) hmax0
    (Eventually.of_forall fun _ => by rw [one_mul])
    (dbar := fun _ δ => indexEnv w x1 x2 θ0 δ) (fun _ δ => measurable_indexEnv hw hx1 hx2 θ0 δ)
    (fun _ δ θ _ hθ z => abs_indexTiltCrit_sub_le_indexEnv w x1 x2 θ0 hθ z)
    (fun _ δ => MemLp.of_bound (measurable_indexEnv hw hx1 hx2 θ0 δ).aestronglyMeasurable W
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (indexEnv_nonneg _ _ _ _ _ _)]
        exact (indexEnv_le _ _ _ _ _ _).trans (hW z)))
    hmax hmom hJ0 (Eventually.of_forall fun n δ _ _ x => hJ2 Θ δ x)
    (fun R _ ε hε => ⟨W, Eventually.of_forall fun n => by
      have : {z : Z | W < 1 * indexEnv w x1 x2 θ0 (R / r n) z} = ∅ := by
        ext z; simp only [mem_ofPred_eq, one_mul, mem_empty_iff_false, iff_false, not_lt]
        exact (indexEnv_le _ _ _ _ _ _).trans (hW z)
      rw [this, indicator_empty, integral_zero, mul_zero, zero_div]; exact hε.le⟩)
    (fun R _ => ⟨L, Eventually.of_forall fun n θ θ' _ _ =>
      integral_abs_indexTiltCrit_sub_le hx1 hx2 hW hd hf0 hfB hx2i θ0 θ θ'⟩)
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
/-! ### Display (10) -/

section Display10

/-- **Theorem 1, display (10), for weighted single-index criteria** (Cattaneo, Jansson and
Nagasawa (2020), p. 2210, with Condition CRA verified as in the proofs of Corollaries MS and
PMS of the Supplemental Material, pp. 15–17, 21; `qₙ = 1`, `rₙ = n^{1/3}`): for i.i.d. data
`Xᵢ ∼ P` on `(Ω, μ)`, a measurable `θ̂ₙ ∈ Θ` maximizing
`M̂ₙ(θ) = n⁻¹∑ᵢ w(zᵢ) 1(x₁(zᵢ) + ⟪x₂(zᵢ), θ⟫ ≥ 0)` up to `o_P(rₙ⁻²)`, any `H̃ₙ →_P H₀ = −D²M(θ₀)`,
Efron's resampling `v ∼ efronMeasure n` and a jointly measurable `θ̃*ₙ ∈ Θ` maximizing the
reshaped bootstrap criterion `M̃*ₙ(θ) = M̂*ₙ(θ) − M̂ₙ(θ) − ½(θ − θ̂ₙ)′H̃ₙ(θ − θ̂ₙ)` (with the
paper's criterion `m` throughout) up to `o_P(rₙ⁻²)`, `n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P ŝ` conditionally on
the data in outer probability, with `ŝ` the limit of display (9)
(`weakConv_indexEstimator_argmax`).

**Derived here**: Condition CRA (i)–(v) for `m̃` with (iv) locally uniform in `θ`
(`locallyUniformCovariance_indexTilt`), the separability and measurability conditions on balls,
Pollard's maximal inequality for the sample and the bootstrap sample
(`exists_pollard_indexTilt`, `exists_pollard_indexTilt_boot`), Lemmas A.1 and A.3 for `θ̂ₙ`, and
the passage from near maximizers of the paper's criteria to near maximizers of the tilted ones.

**Literature input.** None. The limit process is a hypothesis, as in display (9).

**Non-vacuity.** `condWeakConvOuterProb_pmsExample_bootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootPanelMaxScoreExample`) verifies every hypothesis (through
`condWeakConvOuterProb_pmsBootstrap_argmax`) for a concrete panel law with `d = 2`. -/
theorem condWeakConvOuterProb_indexBootstrap_argmax (P : Measure Z) [IsProbabilityMeasure P]
    {w x1 : Z → ℝ} {x2 : Z → E} (hw : Measurable w) (hx1 : Measurable x1)
    (hx2 : Measurable x2) {W : ℝ} (hW : ∀ z, |w z| ≤ W)
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f)
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    {ψ : E → ℝ → ℝ} (hψ : HasIndexWeightDensity P w x1 x2 ψ)
    (hψm : Measurable (Function.uncurry ψ)) {Bψ : ℝ} (hψ0 : ∀ v t, 0 ≤ ψ v t)
    (hψB : ∀ v t, ψ v t ≤ Bψ) (hx2i : Integrable (fun z => ‖x2 z‖) P)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ) (hψc : ∀ᵐ z ∂P, ContinuousAt (ψ (x2 z)) (-⟪x2 z, θ0⟫))
    {DM : E → E →L[ℝ] ℝ} {D2M : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, indexCrit w x1 x2 θ z ∂P) (DM θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) (hD2c : ContinuousAt D2M θ0)
    (hpd : ∀ h : E, h ≠ 0 → D2M θ0 h h < 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, indexCrit w x1 x2 θ z ∂P < ∫ z, indexCrit w x1 x2 θ0 z ∂P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (indexCov P x2 ψ θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2M θ0 s s / 2 < G0 ω (sl ω) + D2M θ0 (sl ω) (sl ω) / 2)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n)) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit w x1 x2 (θhat n ω) (X i ω) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit w x1 x2 θ (X i ω)})
      atTop (𝓝 0))
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} (hH : TendstoOuterProb μ Ht atTop fun _ => -D2M θ0)
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω v, θt n ω v ∈ Θ)
    (hnearb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => indexCrit w x1 x2 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => indexCrit w x1 x2 θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => indexCrit w x1 x2 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => indexCrit w x1 x2 θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) θ}) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun v =>
        (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω v - θhat n ω)) atTop (P'.map sl) := by
  set m : E → Z → ℝ := indexTiltCrit w x1 x2 θ0 with hmdef
  have hm : ∀ θ, Measurable (m θ) := measurable_indexTiltCrit hw hx1 hx2 θ0
  have hmi : ∀ θ, Integrable (m θ) P := integrable_indexTiltCrit hw hx1 hx2 hW θ0
  obtain ⟨z0⟩ : Nonempty Z := nonempty_of_isProbabilityMeasure P
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW z0)
  set L := W * (2 * B * ∫ z, ‖x2 z‖ ∂P) with hLdef
  set r : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  set M0 : E → ℝ := fun θ => ∫ z, m θ z ∂P with hM0
  have hM0eq : M0 = fun θ => ∫ z, indexCrit w x1 x2 θ z ∂P := funext fun θ =>
    integral_indexTiltCrit_eq hx1 hx2 hd hfB θ0 θ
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
  have hnull : ∀ θ : E, P {z | x1 z + ⟪x2 z, θ⟫ = 0} = 0 :=
    measure_index_eq_zero hx1 hx2 hd hfB
  -- Condition CRA (i)–(ii)
  have hM0cont : Continuous M0 := by
    rw [hM0eq]; exact continuous_integral_indexCrit hw hx1 hx2 hW hd hf0 hfB hx2i
  have huniq' : ∀ θ ∈ Θ, θ ≠ θ0 → M0 θ < M0 θ0 := by
    rw [hM0eq]; exact huniq
  have hlocmax : IsLocalMax (fun θ => ∫ z, indexCrit w x1 x2 θ z ∂P) θ0 := by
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
  obtain ⟨a, b, ha, hb, hJ⟩ := exists_uniformEntropyIntegral_indexTilt_le hx1 hx2 θ0
  obtain ⟨-, hJ2⟩ := hJ w hw
  have hJ0 : Tendsto (fun x : ℝ => ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcn : Continuous fun x : ℝ => a * max x 0 + b * Real.sqrt (max x 0) := by fun_prop
    have := ENNReal.tendsto_ofReal (hcn.tendsto 0)
    simp only [max_self, Real.sqrt_zero, mul_zero, add_zero, ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hmom : ∀ᶠ n : ℕ in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      (1 : ℝ) * ∫ z, indexEnv w x1 x2 θ0 δ z ^ 2 ∂P ≤ (W ^ 2 * (2 * B * ∫ z, ‖x2 z‖ ∂P)) * δ :=
    Eventually.of_forall fun n δ hδ _ => by
      rw [one_mul]
      have := integral_indexEnv_sq_le hx1 hx2 hW hd hf0 hfB hx2i θ0 hδ.le
      linarith
  -- separability and measurability on closed balls
  have hΘcl : IsClosed Θ := hΘ.isClosed
  have happrox := fun (R : ℝ) (hR : 0 < R) (n : ℕ) =>
    exists_countable_approx_cubeRootClass_indexTilt w x1 x2 θ0 hΘc hΘcl hη hint r hR n (hr0 n)
  have hpsep : ∀ R : ℝ, 0 < R → ∀ n, ∃ 𝓖 : Set (Z → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 (fun _ => m) (closedBall 0 R) n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → Z → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop
          (𝓝 (cubeRootClass Θ r θ0 (fun _ => m) (closedBall 0 R) n s z)) := by
    intro R hR n
    obtain ⟨S, hSc, hS⟩ := happrox R hR n
    refine ⟨cubeRootClass Θ r θ0 (fun _ => m) (closedBall 0 R) n '' S, image_subset_range _ _,
      hSc.image _, fun s => ?_⟩
    obtain ⟨v, hvS, -, hvz⟩ := hS s
    exact ⟨fun k => cubeRootClass Θ r θ0 (fun _ => m) (closedBall 0 R) n (v k),
      fun k => mem_image_of_mem _ (hvS k), fun z => tendsto_const_nhds.congr' (by
        filter_upwards [hvz z] with k hk; exact hk.symm)⟩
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
    obtain ⟨v, hvS, hv, hvz⟩ := hS u
    exact ⟨v, hvS, hv, fun i y => (tendsto_const_nhds.congr' (by
      filter_upwards [hvz y] with k hk; exact hk.symm)).const_mul _⟩
  -- Pollard's maximal inequality for the sample; Lemmas A.1 and A.3
  obtain ⟨Cp, -, hCp⟩ := exists_pollard_indexTilt hx1 hx2 θ0
  have hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P|) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((fun _ : ℕ => ∫ z, w z ^ 2 ∂P) n / n)) :=
    eventually_atTop.2 ⟨1, fun n hn => (hCp P w hw hW (by omega)).1 Θ hΘc η hη hint⟩
  have hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((∫ z, indexEnv w x1 x2 θ0 δ z ^ 2 ∂P) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ hδ _ => (hCp P w hw hW (by omega)).2 δ hδ⟩
  have hnear' := (tendsto_near_indexTilt_iff_indexCrit_iid hx1 hx2 hW hnull θ0 hX hlawn).1 hnear
  obtain ⟨hθhat, hrate⟩ := tendstoOuterProb_and_boundedOuterProb_of_CRA_iid P hX hlawn hη2
    hint2 hr hrq (Eventually.of_forall fun _ => one_pos) (m := fun _ => m) (M0 := M0)
    (fun ε hε => Eventually.of_forall fun n θ _ => by simp [hM0, hε.le])
    (fun δ hδ => exists_gap_of_isCompact hΘ hM0cont.continuousOn huniq' hδ) hDMm hD2Mm
    hD2unif hD2c hD1 hκ hcoer (e0 := fun _ => ∫ z, w z ^ 2 ∂P) (A0 := ∫ z, w z ^ 2 ∂P) hmax0
    (Eventually.of_forall fun _ => by rw [one_mul]) hmax hmom hθhatΘ hnear'
  -- Condition CRA (iv), locally uniform
  have hcovU := locallyUniformCovariance_indexTilt hw hx1 hx2 hd hfB hψ hψm hψ0 hψB hx2i θ0 hψc
    hθ0 hr (Θ := Θ)
  -- Pollard's maximal inequality for the bootstrap sample
  obtain ⟨Cb, -, hCb⟩ := exists_pollard_indexTilt_boot hx1 hx2 θ0
  have hmax0b : ∀ᶠ n in atTop, outerLIntegral (μ.prod (efronMeasure n))
      (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => m θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m θ z) (fun i : Fin n => X i p.1) θ|) ≤
        ENNReal.ofReal (Cb * Real.sqrt ((fun _ : ℕ => ∫ z, w z ^ 2 ∂P) n / n)) :=
    eventually_atTop.2 ⟨1, fun n hn => (outerLIntegral_comp_bootSample_le hX (hlawn n)
      (efronMeasure n) (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => m θ z) p.1 θ|)).trans
      ((hCb P w hw hW (by omega)).1 Θ hΘc η hη hint)⟩
  have hmaxb : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      outerLIntegral (μ.prod (efronMeasure n)) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m θ z) (fun i : Fin n => X i p.1) θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cb * Real.sqrt ((∫ z, indexEnv w x1 x2 θ0 δ z ^ 2 ∂P) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ hδ _ => (outerLIntegral_comp_bootSample_le hX (hlawn n)
      (efronMeasure n) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => m θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ)).trans
      ((hCb P w hw hW (by omega)).2 δ hδ)⟩
  -- near maximization of the tilted reshaped bootstrap criterion
  have hnearb' := (tendsto_near_reshape_indexTilt_iff_indexCrit hx1 hx2 hW hnull θ0 hX
    hlawn).1 hnearb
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
    (dbar := fun _ δ => indexEnv w x1 x2 θ0 δ) (fun _ δ => measurable_indexEnv hw hx1 hx2 θ0 δ)
    (fun _ δ θ _ hθ z => abs_indexTiltCrit_sub_le_indexEnv w x1 x2 θ0 hθ z)
    (fun _ δ => MemLp.of_bound (measurable_indexEnv hw hx1 hx2 θ0 δ).aestronglyMeasurable W
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (indexEnv_nonneg _ _ _ _ _ _)]
        exact (indexEnv_le _ _ _ _ _ _).trans (hW z)))
    hmom hJ0 (Eventually.of_forall fun n δ _ _ x => hJ2 Θ δ x)
    (fun R _ ε hε => ⟨W, Eventually.of_forall fun n => by
      have : {z : Z | W < 1 * indexEnv w x1 x2 θ0 (R / r n) z} = ∅ := by
        ext z; simp only [mem_ofPred_eq, one_mul, mem_empty_iff_false, iff_false, not_lt]
        exact (indexEnv_le _ _ _ _ _ _).trans (hW z)
      rw [this, indicator_empty, integral_zero, mul_zero, zero_div]; exact hε.le⟩)
    (fun R _ => ⟨L, Eventually.of_forall fun n θ θ' _ _ =>
      integral_abs_indexTiltCrit_sub_le hx1 hx2 hW hd hf0 hfB hx2i θ0 θ θ'⟩)
    hcovU hpsep hsmeas hθhatm hθhat hθhatΘ hrate hH hκ hcoer
    (e0 := fun _ => ∫ z, w z ^ 2 ∂P) (A0 := ∫ z, w z ^ 2 ∂P)
    hmax0b (Eventually.of_forall fun _ => by rw [one_mul]) hmaxb hmom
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
