/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootIndexKernelHessian
import EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessianBootstrap

/-!
# Cattaneo, Jansson and Nagasawa (2020): the panel maximum score Hessian estimator `H̃ₙ^PMS`

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Theorem 1 (p. 2210) and Section 4.2 (the
estimator `H̃ₙ^PMS`, p. 2213), and its Supplemental Material, Section A.1 (Lemmas A.1 and A.3,
pp. 1–3) and Section A.3 (Condition PMS and Corollary PMS, p. 21).

The observation is `z = (Y₁, Y₂, x₁, x₂)` with binary outcomes, `y = Y₂ − Y₁` (`pmsY`), and the
estimator of `H_PMS = −D²M_PMS(θ₀)` is
`H̃^PMS(θ) = −n⁻¹ ∑ᵢ yᵢ K̇ₕ(x₁ᵢ + ⟪x₂ᵢ, θ⟫) x₂ᵢx₂ᵢ′` at `θ = θ̂ₙ^PMS` (`pmsKernelHess`).

## Main declarations

* `tendstoOuterProb_and_boundedOuterProb_index`: Lemmas A.1 and A.3 for weighted single-index
  estimators, `θ̂ₙ →_P θ₀` and `n^{1/3}‖θ̂ₙ − θ₀‖ = O*_P(1)`.
* `tendstoOuterProb_pmsKernelHess`: the counterpart of Lemma MS (i) for `H̃ₙ^PMS`, omitted in the
  paper, `H̃ₙ^PMS →_P H_PMS`.
* `condWeakConvOuterProb_pmsBootstrap_argmax_pmsKernelHess`: Theorem 1, display (10), for the
  panel maximum score estimator with the feasible `H̃ₙ^PMS`.

Non-vacuity: `tendstoOuterProb_pmsKernelHess_pmsExample` and
`condWeakConvOuterProb_pmsExample_bootstrap_argmax_pmsKernelHess`
(`EmpiricalProcess.Literature.CubeRootPanelMaxScoreKernelHessianExample`), for a law with
`d = 2` and the biweight kernel.

## Deviations

* Those of `tendstoOuterProb_indexKernelHess`, in particular the bandwidth condition
  `n^{1/3}hₙ^{5/2} → ∞` (implying the paper's `nhₙ³ → ∞`). This excludes `hₙ ∝ n^{−1/7}`.
* For display (10), the derivatives of `M_PMS` are derived from the signed conditional density
  `κ` of `y` (`IndexRegular`), with `H_PMS = −indexHess Q κ′ θ₀`. Positive definiteness of
  `H_PMS` and the identification of `θ₀` are hypotheses, as in
  `condWeakConvOuterProb_pmsBootstrap_argmax`. The moment condition is `E‖x₂‖⁴ < ∞`, weaker
  than the `E‖x₂‖⁶ < ∞` of Lemma MS (i) and stronger than the `E‖x₂‖² < ∞` of Condition PMS
  (ii).

## Literature input

None. The limit process enters through its properties, as in
`condWeakConvOuterProb_pmsBootstrap_argmax`.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Lemmas A.1 and A.3 for weighted single-index estimators -/

section Rate

variable {Z : Type*} [MeasurableSpace Z] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Lemmas A.1 and A.3 for weighted single-index estimators** (Supplemental Material,
pp. 1–3; Corollary PMS, p. 21, for `w = y`): every `θ̂ₙ ∈ Θ` maximizing
`M̂ₙ(θ) = n⁻¹∑ᵢ w(zᵢ) 1(x₁ᵢ + ⟪x₂ᵢ, θ⟫ ≥ 0)` up to `o_P(n^{−2/3})` satisfies `θ̂ₙ →_P θ₀` and
`n^{1/3}‖θ̂ₙ − θ₀‖ = O*_P(1)`, under the conditions of `condWeakConvOuterProb_indexBootstrap_argmax`
on the law and the population criterion (no weighted density, no limit process, no
measurability of `θ̂ₙ`). The proof is that of `condWeakConvOuterProb_indexBootstrap_argmax`:
Condition CRA (i)–(iii) for the tilted criterion `indexTiltCrit` and Pollard's inequality from
`exists_pollard_indexTilt`. Lemma A.1 (consistency) needs only an `o_P(1)` near maximizer; the
consistency half is stated here under the stronger tolerance `o_P(n^{−2/3})` used for the rate.
-/
theorem tendstoOuterProb_and_boundedOuterProb_index (P : Measure Z) [IsProbabilityMeasure P]
    {w x1 : Z → ℝ} {x2 : Z → E} (hw : Measurable w) (hx1 : Measurable x1)
    (hx2 : Measurable x2) {W : ℝ} (hW : ∀ z, |w z| ≤ W)
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f)
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2i : Integrable (fun z => ‖x2 z‖) P)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ)
    {DM : E → E →L[ℝ] ℝ} {D2M : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, indexCrit w x1 x2 θ z ∂P) (DM θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) (hD2c : ContinuousAt D2M θ0)
    (hpd : ∀ h : E, h ≠ 0 → D2M θ0 h h < 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, indexCrit w x1 x2 θ z ∂P < ∫ z, indexCrit w x1 x2 θ0 z ∂P)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit w x1 x2 (θhat n ω) (X i ω) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit w x1 x2 θ (X i ω)})
      atTop (𝓝 0)) :
    TendstoOuterProb μ θhat atTop (fun _ => θ0) ∧
      MEstimators.BoundedOuterProb (fun _ : ℕ => μ)
        fun n ω => (n : ℝ) ^ (1 / 3 : ℝ) * ‖θhat n ω - θ0‖ := by
  set m : E → Z → ℝ := indexTiltCrit w x1 x2 θ0 with hmdef
  set r : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  set M0 : E → ℝ := fun θ => ∫ z, m θ z ∂P with hM0
  have hM0eq : M0 = fun θ => ∫ z, indexCrit w x1 x2 θ z ∂P := funext fun θ =>
    integral_indexTiltCrit_eq hx1 hx2 hd hfB θ0 θ
  have hη2 : 0 < η / 2 := by linarith
  have hball2 : ball θ0 (η / 2) ⊆ ball θ0 η := ball_subset_ball (by linarith)
  have hint2 : ball θ0 (η / 2) ⊆ Θ := hball2.trans hint
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * 1 = r n ^ 3 := Eventually.of_forall fun n => by
    simp only [hrdef, mul_one]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hnull : ∀ θ : E, P {z | x1 z + ⟪x2 z, θ⟫ = 0} = 0 :=
    measure_index_eq_zero hx1 hx2 hd hfB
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
  have hmom : ∀ᶠ n : ℕ in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      (1 : ℝ) * ∫ z, indexEnv w x1 x2 θ0 δ z ^ 2 ∂P ≤ (W ^ 2 * (2 * B * ∫ z, ‖x2 z‖ ∂P)) * δ :=
    Eventually.of_forall fun n δ hδ _ => by
      rw [one_mul]
      have := integral_indexEnv_sq_le hx1 hx2 hW hd hf0 hfB hx2i θ0 hδ.le
      linarith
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
  exact tendstoOuterProb_and_boundedOuterProb_of_CRA_iid P hX hlawn hη2
    hint2 hr hrq (Eventually.of_forall fun _ => one_pos) (m := fun _ => m) (M0 := M0)
    (fun ε hε => Eventually.of_forall fun n θ _ => by simp [hM0, hε.le])
    (fun δ hδ => exists_gap_of_isCompact hΘ hM0cont.continuousOn huniq' hδ) hDMm hD2Mm
    hD2unif hD2c hD1 hκ hcoer (e0 := fun _ => ∫ z, w z ^ 2 ∂P) (A0 := ∫ z, w z ^ 2 ∂P) hmax0
    (Eventually.of_forall fun _ => by rw [one_mul]) hmax hmom hθhatΘ hnear'

end Rate

/-! ### The panel maximum score Hessian estimator -/

section Panel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The example-specific Hessian estimator of Section 4.2** (p. 2213):
`H̃^PMS(θ) = −n⁻¹ ∑ᵢ yᵢ K̇ₕ(x₁ᵢ + ⟪x₂ᵢ, θ⟫) x₂ᵢx₂ᵢ′`, `y = Y₂ − Y₁`, as a bilinear form; the
paper's `H̃ₙ^PMS` is its value at `θ = θ̂ₙ^PMS`. -/
noncomputable def pmsKernelHess (Kd : ℝ → ℝ) (h : ℝ) (θ : E) {n : ℕ}
    (x : Fin n → Bool × Bool × ℝ × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  indexKernelHess pmsY pmsX1 pmsX2 Kd h θ x

variable [MeasurableSpace E] [BorelSpace E]

/-- **The counterpart of Lemma MS (i) for panel maximum score** (Supplemental Material,
Section A.3, p. 21, where the statement is omitted "for brevity"; the estimator is defined on
p. 2213): `H̃ₙ^PMS →_P H_PMS = −indexHess Q κ′ θ₀` in operator norm, in outer probability, for any
estimator with `rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)`, where `Q` is the law of `x₂` and `κ` the signed
conditional density `κ(v, t) = E[y | x₁ = t, x₂ = v] f(t | v)`, so that
`H_PMS(u, u) = E[φ_PMS(x₂) ⟪x₂, u⟫²]` with `φ_PMS(v) = κ′(v, −⟪v, θ₀⟫)` (the paper's
`φ_PMS(x₂) = ∂_{x₁}E(y | x₁, x₂) f(x₁ | x₂)` at `x₁ = −⟪x₂, θ₀⟫`, under differentiability of the
density).

**Conditions.** As `tendstoOuterProb_msKernelHess` with `2y − 1` replaced by `y = Y₂ − Y₁`:
a conditional density of `x₁` given `x₂` bounded by `B`; `κ` jointly measurable with
`|κ| ≤ B_κ`, `κ(v, ·)` differentiable with `|κ′| ≤ B_κ′` on the band `|t + ⟪v, θ₀⟫| < η‖v‖`;
`E‖x₂‖⁴ < ∞`; Condition K in the form of `tendstoOuterProb_msKernelHess`; bandwidths `hₙ > 0`,
`hₙ → 0`, `nhₙ³ → ∞` and `rₙhₙ^{5/2} → ∞`.

**Deviations.** Those of `tendstoOuterProb_msKernelHess` (in particular the extra bandwidth
condition `rₙhₙ^{5/2} → ∞`, i.e. `nhₙ^{15/2} → ∞` for `rₙ = n^{1/3}`, from the pathwise
remainder bound in place of the paper's maximal inequality for the kernel class).

**Literature input.** None.

**Non-vacuity.** `tendstoOuterProb_pmsKernelHess_pmsExample`
(`EmpiricalProcess.Literature.CubeRootPanelMaxScoreKernelHessianExample`). -/
theorem tendstoOuterProb_pmsKernelHess (P : Measure (Bool × Bool × ℝ × E))
    [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt pmsX1 pmsX2)) f) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B) (hx4 : Integrable (fun z => ‖pmsX2 z‖ ^ 4) P)
    {κ κ' : E → ℝ → ℝ} {θ0 : E} {η Bκ Bκ' : ℝ} (hη : 0 < η)
    (hκ : HasSignedIndexDensity P pmsY pmsX1 pmsX2 κ)
    (hκm : Measurable (Function.uncurry κ)) (hκ'm : Measurable (Function.uncurry κ'))
    (hκB : ∀ v t, |κ v t| ≤ Bκ)
    (hderiv : ∀ᵐ v ∂(P.map pmsX2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ →
      HasDerivAt (κ v) (κ' v t) t)
    (hbound' : ∀ᵐ v ∂(P.map pmsX2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ → |κ' v t| ≤ Bκ')
    {Kd Kbar : ℝ → ℝ} (hKd1 : Integrable Kd) (hKdu : Integrable fun s => s * Kd s)
    (hKd2 : Integrable fun s => Kd s ^ 2) (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    (hKbar : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|) (hKbarm : Measurable Kbar)
    (hKbar2 : Integrable fun s => Kbar s ^ 2)
    {h r : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n ^ 3) atTop atTop)
    (hrh : Tendsto (fun n => r n * (h n ^ 2 * Real.sqrt (h n))) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖) :
    TendstoOuterProb μ
      (fun n ω => pmsKernelHess Kd (h n) (θhat n ω) fun i : Fin n => X i ω)
      atTop fun _ => -indexHess (P.map pmsX2) κ' θ0 :=
  tendstoOuterProb_indexKernelHess P measurable_pmsY measurable_pmsX1 measurable_pmsX2
    abs_pmsY_le_one hd hB hfB hx4 hη hκ hκm hκ'm hκB hderiv hbound' hKd1 hKdu hKd2 hK0 hK1
    hKbar hKbarm hKbar2 hh0 hh hnh hrh hX hlawn hrate

/-- **Theorem 1, display (10), for the panel maximum score estimator with the feasible kernel
Hessian estimator `H̃ₙ^PMS`** (Cattaneo, Jansson and Nagasawa (2020), p. 2210 and Section 4.2,
p. 2213; Supplemental Material, Corollary PMS, p. 21): as
`condWeakConvOuterProb_pmsBootstrap_argmax`, with the reshaped bootstrap criterion built from
`H̃ₙ^PMS = −n⁻¹ ∑ᵢ yᵢ K̇ₕₙ(x₁ᵢ + ⟪x₂ᵢ, θ̂ₙ⟫) x₂ᵢx₂ᵢ′` (`pmsKernelHess`) instead of an abstract
consistent estimator: `n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) − ½ s′H_PMS s}` conditionally on
the data, in outer probability, with `H_PMS = −indexHess Q κ′ θ₀`, `Q` the law of `x₂`.

**Conditions.** As `condWeakConvOuterProb_pmsBootstrap_argmax`, with the derivatives of
`M_PMS` derived from the signed conditional density `κ(v, t) = E[y | x₁ = t, x₂ = v] f(t | v)`
(`hκ`, `hreg`, `hκc`); positive definiteness `hpd` of `H_PMS` (Condition PMS (iv)) and the
identification `huniq` of `θ₀` (derived in the paper from Manski (1987)) are assumed;
`E‖x₂‖⁴ < ∞` in place of the `E‖x₂‖ < ∞` of `condWeakConvOuterProb_pmsBootstrap_argmax` (the
paper's Condition PMS (ii) has `E‖x₂‖² < ∞`); a global bound
`|κ| ≤ B_g`, the kernel conditions of `tendstoOuterProb_msKernelHess` (Condition K), and
bandwidths `hₙ > 0`, `hₙ → 0`, `n^{1/3} hₙ^{5/2} → ∞` (stronger than the paper's `nhₙ³ → ∞`).
The consistency `H̃ₙ^PMS →_P H_PMS` (`tendstoOuterProb_pmsKernelHess`) and the rate
`n^{1/3}‖θ̂ₙ − θ₀‖ = O*_P(1)` it needs (`tendstoOuterProb_and_boundedOuterProb_index`) are
derived.

**Literature input.** None (the limit process enters through its properties, as in
`condWeakConvOuterProb_pmsBootstrap_argmax`).

**Non-vacuity.** `condWeakConvOuterProb_pmsExample_bootstrap_argmax_pmsKernelHess`
(`EmpiricalProcess.Literature.CubeRootPanelMaxScoreKernelHessianExample`). -/
theorem condWeakConvOuterProb_pmsBootstrap_argmax_pmsKernelHess
    (P : Measure (Bool × Bool × ℝ × E)) [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt pmsX1 pmsX2)) f)
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    {ψ : E → ℝ → ℝ} (hψ : HasIndexWeightDensity P pmsY pmsX1 pmsX2 ψ)
    (hψm : Measurable (Function.uncurry ψ)) {Bψ : ℝ} (hψ0 : ∀ v t, 0 ≤ ψ v t)
    (hψB : ∀ v t, ψ v t ≤ Bψ) (hx4 : Integrable (fun z => ‖pmsX2 z‖ ^ 4) P)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ) (hψc : ∀ᵐ z ∂P, ContinuousAt (ψ (pmsX2 z)) (-⟪pmsX2 z, θ0⟫))
    {κ κ' : E → ℝ → ℝ} {Bκ Bκ' Bg : ℝ}
    (hκ : HasSignedIndexDensity P pmsY pmsX1 pmsX2 κ)
    (hreg : IndexRegular (P.map pmsX2) κ κ' θ0 η Bκ Bκ') (hκB : ∀ v t, |κ v t| ≤ Bg)
    (hκc : ∀ᵐ v ∂(P.map pmsX2), ContinuousAt (κ' v) (-⟪v, θ0⟫))
    (hpd : ∀ h : E, h ≠ 0 → indexHess (P.map pmsX2) κ' θ0 h h < 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, pmsCrit θ z ∂P < ∫ z, pmsCrit θ0 z ∂P)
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
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (indexCov P pmsX2 ψ θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + indexHess (P.map pmsX2) κ' θ0 s s / 2 <
        G0 ω (sl ω) + indexHess (P.map pmsX2) κ' θ0 (sl ω) (sl ω) / 2)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n)) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, pmsCrit (θhat n ω) (X i ω) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, pmsCrit θ (X i ω)}) atTop (𝓝 0))
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω v, θt n ω v ∈ Θ)
    (hnearb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => pmsCrit θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => pmsCrit θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (pmsKernelHess Kd (h n) (θhat n p.1) fun i : Fin n => X i p.1)
          (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => pmsCrit θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => pmsCrit θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (pmsKernelHess Kd (h n) (θhat n p.1) fun i : Fin n => X i p.1) θ}) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun v =>
        (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω v - θhat n ω)) atTop (P'.map sl) := by
  set Q := P.map pmsX2 with hQ
  have hB : 0 ≤ B := (hf0 0 0).trans (hfB 0 0)
  have hx2 : Integrable (fun z => ‖pmsX2 z‖) P := by
    refine (hx4.add (integrable_const 1)).mono' (measurable_pmsX2.norm).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_norm]
    show ‖pmsX2 z‖ ≤ ‖pmsX2 z‖ ^ 4 + 1
    rcases le_total ‖pmsX2 z‖ 1 with h1 | h1
    · have : 0 ≤ ‖pmsX2 z‖ ^ 4 := by positivity
      linarith
    · nlinarith [pow_le_pow_left₀ (zero_le_one) h1 3, norm_nonneg (pmsX2 z)]
  have hM : ∀ θ, ∫ z, pmsCrit θ z ∂P = ∫ v, indexTail κ v ⟪v, θ⟫ ∂Q := fun θ =>
    integral_indexCrit_eq hκ measurable_pmsX2 hreg.measurable θ
  have hMfun : (fun θ => ∫ z, pmsCrit θ z ∂P) = fun θ => ∫ v, indexTail κ v ⟪v, θ⟫ ∂Q :=
    funext hM
  have hDM : ∀ θ ∈ ball θ0 η,
      HasFDerivAt (fun θ => ∫ z, pmsCrit θ z ∂P) (indexGrad Q κ θ) θ := fun θ hθ => by
    rw [hMfun]; exact hasFDerivAt_integral_indexTail hreg hθ
  have hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt (indexGrad Q κ) (indexHess Q κ' θ) θ :=
    fun θ hθ => hasFDerivAt_indexGrad hreg hθ
  have hD2c : ContinuousAt (indexHess Q κ') θ0 := continuousAt_indexHess hreg hη hκc
  obtain ⟨-, hrate⟩ := tendstoOuterProb_and_boundedOuterProb_index P measurable_pmsY
    measurable_pmsX1 measurable_pmsX2 abs_pmsY_le_one hd hf0 hfB hx2 hΘ hΘc hη hint hDM hD2M
    hD2c hpd huniq hX hlawn hθhatΘ hnear
  have hnh := tendsto_natCast_mul_pow_three_of_rpow hh0 hh hrh
  have hH := tendstoOuterProb_pmsKernelHess P hd hB hfB hx4 hη hκ hreg.measurable
    hreg.measurable' hκB hreg.hasDerivAt hreg.bound' hKd1 hKdu hKd2 hK0 hK1 hKbar hKbarm hKbar2
    hh0 hh hnh hrh hX hlawn hrate
  exact condWeakConvOuterProb_pmsBootstrap_argmax P hd hf0 hfB hψ hψm hψ0 hψB hx2 hΘ hΘc hη
    hint hψc hDM hD2M hD2c hpd huniq hG0m hG0c hG0 hslm hsl hX hlawn hθhatm hθhatΘ hnear hH
    hθtm hθtΘ hnearb

end Panel

end CubeRoot

end EmpiricalProcess
