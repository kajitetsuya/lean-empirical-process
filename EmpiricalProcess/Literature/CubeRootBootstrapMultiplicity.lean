/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootCondMaxScoreBootstrap
import EmpiricalProcess.Literature.CubeRootCondMaxScoreBootstrapExample
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Efron multiplicities under a weaker logarithmic rate condition

For the conditional maximum score application of Cattaneo, Jansson and Nagasawa (2020),
Section 4.3, p. 2213 and Supplemental Material, Corollary CMS, p. 22, the tilted-criterion
bootstrap transfer requires the largest Efron multiplicity to be negligible relative to
the estimator rate. The sufficient condition proved here is
`log n / (rₙ log rₙ) → 0`, with `rₙ → ∞`. This condition arises from the library's tie
correction. Condition CMS itself imposes `nbₙᵈ → ∞` and `nbₙ^{d+3P} → 0`.

The proof uses the exact occupancy bound `P(max ≥ k) ≤ n/k!` and Stirling's lower bound.
-/

namespace EmpiricalProcess.CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Nat

private theorem half_mul_log_le_log_factorial {k : ℕ} (hk : 2 ≤ Real.log k) :
    (k : ℝ) * Real.log k / 2 ≤ Real.log (k ! : ℝ) := by
  have hk0 : k ≠ 0 := by rintro rfl; norm_num at hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
  have hl : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by
    have := Real.pi_gt_three
    linarith)
  have hs := Stirling.le_log_factorial_stirling hk0
  nlinarith

/-- The largest multiplicity in Efron's resampling is `o_P(rₙ)` when `rₙ → ∞` and
`log n / (rₙ log rₙ) → 0`. This sharpens the sufficient condition used by the
tilted-criterion transfer for conditional maximum score, Cattaneo, Jansson and Nagasawa
(2020), Section 4.3, p. 2213. -/
theorem tendsto_efronMeasure_exists_le_bootCount_of_log_mul_log {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop)
    (hlog : Tendsto (fun n : ℕ => Real.log n / (r n * Real.log (r n))) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => efronMeasure n {v | ∃ i, c * r n ≤ bootCount v i})
      atTop (𝓝 0) := by
  let k : ℕ → ℕ := fun n => ⌈c * r n⌉₊
  have hk : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp (hr.const_mul_atTop hc)
  have hlr : Tendsto (fun n => Real.log (r n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hr
  have hbound : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / ((k n)! : ℝ) ≤ Real.exp (-r n) := by
    filter_upwards [hr.eventually_gt_atTop 0,
      hlr.eventually_ge_atTop (max 4 (max (-2 * Real.log c) (8 / c))),
      hk.eventually_gt_atTop 0, eventually_gt_atTop 0,
      hlog.eventually (gt_mem_nhds (show (0 : ℝ) < c / 8 by positivity))]
      with n hrn hln hkn hn hnlog
    have hl4 : 4 ≤ Real.log (r n) := (le_max_left _ _).trans hln
    have hlc : -2 * Real.log c ≤ Real.log (r n) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hln)
    have hl8 : 8 / c ≤ Real.log (r n) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hln)
    have hcr : c * r n ≤ k n := Nat.le_ceil _
    have hkpos : (0 : ℝ) < k n := Nat.cast_pos.mpr hkn
    have hlogk : Real.log (r n) / 2 ≤ Real.log (k n) := by
      have hh := Real.log_le_log (by positivity : 0 < c * r n) hcr
      rw [Real.log_mul hc.ne' hrn.ne'] at hh
      linarith
    have hfac := half_mul_log_le_log_factorial (k := k n) (by linarith)
    have hprod : c * r n * Real.log (r n) / 4 ≤ Real.log ((k n)! : ℝ) := by
      have hmul := mul_le_mul hcr hlogk (by linarith) (by positivity : 0 ≤ (k n : ℝ))
      nlinarith
    have hsmall : Real.log n < c / 8 * (r n * Real.log (r n)) :=
      (div_lt_iff₀ (by positivity : 0 < r n * Real.log (r n))).mp hnlog
    have hrbound : r n ≤ c / 8 * (r n * Real.log (r n)) := by
      have := (div_le_iff₀ hc).mp hl8
      nlinarith
    have hlogs : Real.log ((n : ℝ) / ((k n)! : ℝ)) ≤ -r n := by
      rw [Real.log_div (by positivity) (by positivity)]
      linarith
    calc
      (n : ℝ) / ((k n)! : ℝ) =
          Real.exp (Real.log ((n : ℝ) / ((k n)! : ℝ))) :=
        (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (-r n) := Real.exp_le_exp.mpr hlogs
  have hexp : Tendsto (fun n => Real.exp (-r n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hr)
  have hreal : Tendsto (fun n : ℕ => (n : ℝ) / ((k n)! : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun n => by positivity) hbound
  have hE := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE (fun _ => zero_le)
    fun n => (measure_mono fun v hv => ?_).trans (efronMeasure_exists_le_bootCount_le n (k n))
  obtain ⟨i, hi⟩ := hv
  exact ⟨i, Nat.ceil_le.mpr hi⟩

/-- The logarithmic rate satisfies the weaker rate condition for the tie correction. -/
theorem tendsto_log_div_log_mul_log_log :
    Tendsto (fun n : ℕ => Real.log n / (Real.log n * Real.log (Real.log n)))
      atTop (𝓝 0) := by
  have hln : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hln)
  refine hinv.congr' ?_
  filter_upwards [hln.eventually_gt_atTop 1] with n hn
  simp [div_mul_eq_div_div, (by linarith : Real.log n ≠ 0)]

/-- The logarithmic rate fails the stronger zero-limit condition: `log n / log n → 1`. -/
theorem tendsto_log_div_log_one :
    Tendsto (fun n : ℕ => Real.log n / Real.log n) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  have hln := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  filter_upwards [hln] with n hn
  exact (div_self hn.ne').symm

/-- A non-degenerate occupancy example beyond the stronger logarithmic condition:
the largest Efron multiplicity is negligible compared with `log n`. -/
theorem tendsto_efronMeasure_exists_le_bootCount_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => efronMeasure n {v | ∃ i, c * Real.log n ≤ bootCount v i})
      atTop (𝓝 0) :=
  tendsto_efronMeasure_exists_le_bootCount_of_log_mul_log
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    tendsto_log_div_log_mul_log_log hc

/-- A stronger logarithmic rate condition implies the condition with `rₙ log rₙ`. -/
private theorem tendsto_log_div_mul_log_of_log_div {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hlog : Tendsto (fun n : ℕ => Real.log n / r n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.log n / (r n * Real.log (r n))) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hr)
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hlog.mul hi

/-- The rate in the two-dimensional conditional maximum score example diverges. -/
theorem tendsto_cmsExample_rate :
    Tendsto (fun n : ℕ =>
      ((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ)) atTop atTop := by
  have hp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
    tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono' atTop
    (eventually_ge_atTop 1 |>.mono fun _ hn => rpow_div_two_le_cmsRate hn)
    (hp.atTop_div_const (by norm_num : (0 : ℝ) < 2))

/-- The conditional maximum score example satisfies the weaker logarithmic condition.
Together with `tendsto_cmsExample_rate`, this supplies the rate hypotheses of
`condWeakConvOuterProb_cmsBootstrap_argmax_of_log_mul_log`. All other model hypotheses
are verified in `condWeakConvOuterProb_cmsExample_bootstrap_argmax`: uniform kernel,
`bₙ = (n+1)^{-1/2}`, a two-dimensional coefficient, and Hessian `I/4`. -/
theorem tendsto_log_div_cmsExample_rate_mul_log :
    Tendsto (fun n : ℕ => Real.log n /
      (((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ) *
        Real.log (((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ))))
      atTop (𝓝 0) :=
  tendsto_log_div_mul_log_of_log_div tendsto_cmsExample_rate tendsto_log_div_cmsRate

variable {Z : Type*} [MeasurableSpace Z] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Set Metric
open scoped RealInnerProductSpace

/-- Cattaneo, Jansson and Nagasawa (2020), Theorem 1, display (10), p. 2210,
for varying weighted index criteria
under `log n / (rₙ log rₙ) → 0`. The density, population, measurability and limit-process
hypotheses are those of `condWeakConvOuterProb_indexBootstrap_argmax_seq`.
The weaker logarithmic condition controls the tilted-criterion bootstrap tie correction.
For conditional maximum score, Condition CMS and Corollary CMS are on Supplement p. 22.
The population properties and limit-process hypotheses remain explicit here. -/
theorem condWeakConvOuterProb_indexBootstrap_argmax_seq_of_log_mul_log
    (P : Measure Z) [IsProbabilityMeasure P]
    {w : ℕ → Z → ℝ} {x1 : Z → ℝ} {x2 : Z → E} (hw : ∀ n, Measurable (w n))
    (hx1 : Measurable x1) (hx2 : Measurable x2)
    {q r : ℕ → ℝ} (hq : ∀ n, 0 < q n) (hr0 : ∀ n, 0 ≤ r n) (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3)
    (hlog : Tendsto (fun n : ℕ => Real.log n / (r n * Real.log (r n))) atTop (𝓝 0))
    {Cbar : ℝ} (hqW : ∀ n z, q n * |w n z| ≤ Cbar)
    {A0 : ℝ} (hmom0 : ∀ᶠ n in atTop, q n * ∫ z, w n z ^ 2 ∂P ≤ A0)
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f)
    {B : ℝ} (hfB : ∀ v t, f v t ≤ B) (hx2i : Integrable (fun z => ‖x2 z‖) P)
    {ψn : ℕ → E → ℝ → ℝ} {ψ : E → ℝ → ℝ}
    (hψ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt (q n) * w n z) x1 x2 (ψn n))
    (hψm : ∀ n, Measurable (Function.uncurry (ψn n)))
    {Bψ : ℝ} (hψ0 : ∀ n v t, 0 ≤ ψn n v t) (hψB : ∀ n v t, ψn n v t ≤ Bψ)
    {φn : ℕ → E → ℝ → ℝ}
    (hφ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt |w n z|) x1 x2 (φn n))
    {Bφ : ℝ} (hφ0 : ∀ n v t, 0 ≤ φn n v t) (hφB : ∀ n v t, φn n v t ≤ Bφ)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ)
    (hψc : ∀ᵐ z ∂P, ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ x,
      |x - -⟪x2 z, θ0⟫| < ρ → |ψn n (x2 z) x - ψ (x2 z) (-⟪x2 z, θ0⟫)| ≤ ε)
    {M0 : E → ℝ}
    (hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      |∫ z, indexCrit (w n) x1 x2 θ z ∂P - M0 θ| ≤ ε)
    (hwsep : ∀ δ : ℝ, 0 < δ → ∃ c > 0, ∀ θ ∈ Θ, δ ≤ dist θ θ0 → M0 θ + c ≤ M0 θ0)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η,
      HasFDerivAt (fun θ => ∫ z, indexCrit (w n) x1 x2 θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2c : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    (hpd : ∀ h : E, h ≠ 0 → D2M0 θ0 h h < 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (indexCov P x2 ψ θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2M0 θ0 s s / 2 < G0 ω (sl ω) + D2M0 θ0 (sl ω) (sl ω) / 2)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n)) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit (w n) x1 x2 (θhat n ω) (X i ω) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit (w n) x1 x2 θ (X i ω)}) atTop (𝓝 0))
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} (hH : TendstoOuterProb μ Ht atTop fun _ => -D2M0 θ0)
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω v, θt n ω v ∈ Θ)
    (hnearb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) (θt n p.1 p.2) + ε / r n ^ 2 <
        reshape (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => indexCrit (w n) x1 x2 θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) θ}) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun v => r n • (θt n ω v - θhat n ω)) atTop
      (P'.map sl) := by
  set m : ℕ → E → Z → ℝ := fun n => indexTiltCrit (w n) x1 x2 θ0 with hmdef
  set W : ℕ → ℝ := fun n => Cbar / q n with hWdef
  have hW : ∀ n z, |w n z| ≤ W n := fun n z => by
    rw [hWdef, le_div_iff₀ (hq n), mul_comm]; exact hqW n z
  have hm : ∀ n θ, Measurable (m n θ) := fun n => measurable_indexTiltCrit (hw n) hx1 hx2 θ0
  have hmi : ∀ n θ, Integrable (m n θ) P := fun n =>
    integrable_indexTiltCrit (hw n) hx1 hx2 (hW n) θ0
  have hMeq : ∀ n θ, ∫ z, m n θ z ∂P = ∫ z, indexCrit (w n) x1 x2 θ z ∂P := fun n θ =>
    integral_indexTiltCrit_eq hx1 hx2 hd hfB θ0 θ
  obtain ⟨z0⟩ : Nonempty Z := nonempty_of_isProbabilityMeasure P
  have hCbar : 0 ≤ Cbar := (mul_nonneg (hq 0).le (abs_nonneg _)).trans (hqW 0 z0)
  have hΘcl : IsClosed Θ := hΘ.isClosed
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hnull : ∀ θ : E, P {z | x1 z + ⟪x2 z, θ⟫ = 0} = 0 :=
    measure_index_eq_zero hx1 hx2 hd hfB
  -- Condition CRA (i)–(ii)
  obtain ⟨κ, hκ, hcoer⟩ := exists_coercive_of_posDef (-D2M0 θ0) fun h hh => by
    simp only [neg_apply]; linarith [hpd h hh]
  have hDMm : ∀ n : ℕ, ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, m n θ z ∂P) (DM n θ) θ := by
    intro n θ hθ
    have := hDM n θ hθ
    simp only [← hMeq] at this
    exact this
  have hdet' : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ, |∫ z, m n θ z ∂P - M0 θ| ≤ ε :=
    fun ε hε => (hdet ε hε).mono fun n hn θ hθ => by rw [hMeq]; exact hn θ hθ
  -- Condition CRA (iii)
  obtain ⟨a, b, ha, hb, hJ⟩ := exists_uniformEntropyIntegral_indexTilt_le hx1 hx2 θ0
  have hJ0 : Tendsto (fun x : ℝ => ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcn : Continuous fun x : ℝ => a * max x 0 + b * Real.sqrt (max x 0) := by fun_prop
    have := ENNReal.tendsto_ofReal (hcn.tendsto 0)
    simp only [max_self, Real.sqrt_zero, mul_zero, add_zero, ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hpt : ∀ n δ z, q n * indexEnv (w n) x1 x2 θ0 δ z ^ 2 =
      (Real.sqrt (q n) * w n z) ^ 2 * msEnv θ0 δ (indexPt x1 x2 z) := fun n δ z => by
    rw [indexEnv, mul_pow, sq_abs, msEnv_sq, mul_pow, Real.sq_sqrt (hq n).le]; ring
  have hmom : ∀ᶠ n : ℕ in atTop, ∀ δ, 0 < δ → δ < η →
      q n * ∫ z, indexEnv (w n) x1 x2 θ0 δ z ^ 2 ∂P ≤ (2 * Bψ * ∫ z, ‖x2 z‖ ∂P) * δ :=
    Eventually.of_forall fun n δ hδ _ => by
      rw [← integral_const_mul]
      simp_rw [hpt]
      have := integral_sq_mul_band_le_of_weightDensity
        (v := fun z => Real.sqrt (q n) * w n z) (measurable_const.mul (hw n)) hx1 hx2
        (hψ n) (hψ0 n) (hψB n) hx2i θ0 hδ.le
      linarith
  -- separability and measurability on closed balls
  have hpsep : ∀ R : ℝ, 0 < R → ∀ n, ∃ 𝓖 : Set (Z → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m (closedBall 0 R) n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → Z → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop
          (𝓝 (cubeRootClass Θ r θ0 m (closedBall 0 R) n s z)) := by
    intro R hR n
    obtain ⟨S, hSc, hS⟩ := exists_countable_approx_cubeRootClass_indexTilt (w n) x1 x2 θ0 hΘc
      hΘcl hη hint r hR n (hr0 n)
    refine ⟨cubeRootClass Θ r θ0 m (closedBall 0 R) n '' S, image_subset_range _ _,
      hSc.image _, fun s => ?_⟩
    obtain ⟨v, hvS, -, hvz⟩ := hS s
    exact ⟨fun k => cubeRootClass Θ r θ0 m (closedBall 0 R) n (v k),
      fun k => mem_image_of_mem _ (hvS k), fun z => tendsto_const_nhds.congr' (by
        filter_upwards [hvz z] with k hk; exact hk.symm)⟩
  have hclassm : ∀ (K : Set E) (n : ℕ) (s : K),
      Measurable (cubeRootClass Θ r θ0 m K n s) := fun K n s =>
    measurable_cubeRootClass hm n s
  have hsmeas : ∀ R : ℝ, 0 < R → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (cubeRootClass Θ r θ0 m (closedBall 0 R)) n) δ) (x, e) := by
    intro R hR n δ _ e
    obtain ⟨S, hSc, hS⟩ := exists_countable_approx_cubeRootClass_indexTilt (w n) x1 x2 θ0 hΘc
      hΘcl hη hint r hR n (hr0 n)
    refine measurable_indepSignedSup_of_approx (fun i u => (hclassm _ n u).const_mul _) hSc
      (fun u => ?_) δ e
    obtain ⟨v, hvS, hv, hvz⟩ := hS u
    exact ⟨v, hvS, hv, fun i y => (tendsto_const_nhds.congr' (by
      filter_upwards [hvz y] with k hk; exact hk.symm)).const_mul _⟩
  -- Pollard's maximal inequality for the sample; Lemmas A.1 and A.3
  obtain ⟨Cp, -, hCp⟩ := exists_pollard_indexTilt hx1 hx2 θ0
  have hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P|) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((fun n : ℕ => ∫ z, w n z ^ 2 ∂P) n / n)) :=
    eventually_atTop.2 ⟨1, fun n hn => (hCp P (w n) (hw n) (hW n) (by omega)).1 Θ hΘc η hη hint⟩
  have hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((∫ z, indexEnv (w n) x1 x2 θ0 δ z ^ 2 ∂P) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ hδ _ => (hCp P (w n) (hw n) (hW n) (by omega)).2 δ hδ⟩
  have hrW3 : ∀ᶠ n in atTop, r n ^ 3 * W n ≤ Cbar * n := by
    filter_upwards [hrq] with n hn
    rw [← hn, hWdef]
    have := hq n
    exact le_of_eq (by field_simp)
  have hnear' := (tendsto_near_indexTilt_iff_indexCrit_seq_iid hx1 hx2 hW hr hrW3 hnull θ0 hX
    hlawn).1 hnear
  obtain ⟨hθhat, hrate⟩ := tendstoOuterProb_and_boundedOuterProb_of_CRA_iid P hX hlawn hη
    hint hr hrq (Eventually.of_forall hq) (m := m) (M0 := M0) hdet' hwsep hDMm hD2M
    hD2unif hD2c hD1 hκ hcoer (e0 := fun n => ∫ z, w n z ^ 2 ∂P) (A0 := A0) hmax0 hmom0 hmax
    hmom hθhatΘ hnear'
  -- Condition CRA (iv), locally uniform
  have hcovU := locallyUniformCovariance_indexTilt_seq hw hx1 hx2 hd hfB (fun n => (hq n).le) hψ
    hψm hψ0 hψB hx2i θ0 hψc hθ0 hr (Θ := Θ)
  -- Pollard's maximal inequality for the bootstrap sample
  obtain ⟨Cb, -, hCb⟩ := exists_pollard_indexTilt_boot hx1 hx2 θ0
  have hmax0b : ∀ᶠ n in atTop, outerLIntegral (μ.prod (efronMeasure n))
      (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1) θ|) ≤
        ENNReal.ofReal (Cb * Real.sqrt ((fun n : ℕ => ∫ z, w n z ^ 2 ∂P) n / n)) :=
    eventually_atTop.2 ⟨1, fun n hn => (outerLIntegral_comp_bootSample_le hX (hlawn n)
      (efronMeasure n) (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => m n θ z) (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => m n θ z) p.1 θ|)).trans
      ((hCb P (w n) (hw n) (hW n) (by omega)).1 Θ hΘc η hη hint)⟩
  have hmaxb : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (μ.prod (efronMeasure n)) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1) θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cb * Real.sqrt ((∫ z, indexEnv (w n) x1 x2 θ0 δ z ^ 2 ∂P) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ hδ _ => (outerLIntegral_comp_bootSample_le hX (hlawn n)
      (efronMeasure n) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m n θ z) (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => m n θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ)).trans
      ((hCb P (w n) (hw n) (hW n) (by omega)).2 δ hδ)⟩
  -- near maximization of the tilted reshaped bootstrap criterion
  have hnearb' := (tendsto_near_reshape_indexTilt_iff_indexCrit_seq hx1 hx2 hW hr hrW3
    (fun c hc => tendsto_efronMeasure_exists_le_bootCount_of_log_mul_log hr hlog hc) hnull θ0 hX
    hlawn).1 hnearb
  -- the limit process
  set H : E →L[ℝ] E →L[ℝ] ℝ := D2M0 θ0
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
    hX hlawn hη hint hr hrq (Eventually.of_forall hq) (m := m) hm (fun n θ _ => hmi n θ) hDMm
    hD2M hD2unif hD2c hD1
    (dbar := fun n δ => indexEnv (w n) x1 x2 θ0 δ)
    (fun n δ => measurable_indexEnv (hw n) hx1 hx2 θ0 δ)
    (fun n δ θ _ hθ z => abs_indexTiltCrit_sub_le_indexEnv (w n) x1 x2 θ0 hθ z)
    (fun n δ => MemLp.of_bound (measurable_indexEnv (hw n) hx1 hx2 θ0 δ).aestronglyMeasurable
      (W n) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (indexEnv_nonneg _ _ _ _ _ _)]
        exact (indexEnv_le _ _ _ _ _ _).trans (hW n z)))
    hmom hJ0 (Eventually.of_forall fun n δ _ _ x => (hJ (w n) (hw n)).2 Θ δ x)
    (fun R _ ε hε => ⟨Cbar, Eventually.of_forall fun n => by
      have : {z : Z | Cbar < q n * indexEnv (w n) x1 x2 θ0 (R / r n) z} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (mul_le_mul_of_nonneg_left (indexEnv_le _ _ _ _ _ _) (hq n).le).trans (hqW n z)
      rw [this, indicator_empty, integral_zero, mul_zero, zero_div]; exact hε.le⟩)
    (fun R _ => ⟨2 * Bφ * ∫ z, ‖x2 z‖ ∂P, Eventually.of_forall fun n θ θ' _ _ => by
      have hle : ∫ z, |m n θ z - m n θ' z| ∂P ≤
          ∫ z, Real.sqrt |w n z| ^ 2 * msEnv θ' ‖θ - θ'‖ (indexPt x1 x2 z) ∂P := by
        refine integral_mono ((hmi n θ).sub (hmi n θ')).abs ?_ fun z => ?_
        · refine Integrable.of_bound (((continuous_abs.measurable.comp (hw n)).sqrt.pow_const
            2).mul ((measurable_msEnv θ' _).comp (measurable_indexPt hx1 hx2))).aestronglyMeasurable
            (W n) (Eventually.of_forall fun z => ?_)
          rw [Real.sq_sqrt (abs_nonneg _), Real.norm_eq_abs, abs_mul, abs_abs,
            abs_of_nonneg (msEnv_nonneg _ _ _)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (msEnv_le_one _ _ _)).trans (hW n z)
        · rw [Real.sq_sqrt (abs_nonneg _)]
          exact abs_indexTiltCrit_sub_le_indexEnv (w n) x1 x2 θ0 le_rfl z
      refine hle.trans ((integral_sq_mul_band_le_of_weightDensity
        (continuous_abs.measurable.comp (hw n)).sqrt hx1 hx2 (hφ n) (hφ0 n) (hφB n) hx2i θ'
        (norm_nonneg _)).trans (le_of_eq (by ring)))⟩)
    hcovU hpsep hsmeas hθhatm hθhat hθhatΘ hrate hH hκ hcoer
    (e0 := fun n => ∫ z, w n z ^ 2 ∂P) (A0 := A0)
    hmax0b hmom0 hmaxb hmom
    (G0K := fun K ω => restrictLInf (hG0c ω) K)
    (fun K hK ω s => restrictLInf_apply (hG0c ω) hK s)
    (fun K hK => (measurable_restrictLInf_path (X := fun s ω => G0 ω s) hXG hXc hK).aemeasurable)
    (fun K hK ε hε => exists_isCompact_le_map_restrictLInf_path (X := fun s ω => G0 ω s)
      hXG hXc hK ε hε)
    (fun K hK k u => map_coordVec_map_restrictLInf_path hG0 hXG hXc hK u)
    hθtm hθtΘ hnearb' hslm hpath' hltight


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Cattaneo, Jansson and Nagasawa (2020), display (10), p. 2210,
for conditional maximum score (Section 4.3,
p. 2213; Supplement, Corollary CMS, p. 22), with `rₙ = (nbₙᵈ)^{1/3} → ∞` and
`log n / (rₙ log rₙ) → 0`. The weighted density and population hypotheses are those
of `condWeakConvOuterProb_cmsBootstrap_argmax`; the estimator Hessian remains any
consistent estimator. The logarithmic restriction controls the bootstrap tie correction. -/
theorem condWeakConvOuterProb_cmsBootstrap_argmax_of_log_mul_log
    (P : Measure ((Bool × Bool × ℝ × E) × F))
    [IsProbabilityMeasure P] {κ : F → ℝ} (hκm : Measurable κ) {Kκ : ℝ}
    (hκ : ∀ u, |κ u| ≤ Kκ) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hrate : Tendsto (fun n : ℕ =>
      ((n : ℝ) * b n ^ Module.finrank ℝ F) ^ (1 / 3 : ℝ)) atTop atTop)
    (hlog : Tendsto (fun n : ℕ => Real.log n /
      (((n : ℝ) * b n ^ Module.finrank ℝ F) ^ (1 / 3 : ℝ) *
        Real.log (((n : ℝ) * b n ^ Module.finrank ℝ F) ^ (1 / 3 : ℝ))))
      atTop (𝓝 0))
    {A0 : ℝ} (hmom0 : ∀ᶠ n in atTop,
      b n ^ Module.finrank ℝ F * ∫ z, cmsWeight κ (b n) z ^ 2 ∂P ≤ A0)
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt cmsX1 cmsX2)) f)
    {B : ℝ} (hfB : ∀ v t, f v t ≤ B) (hx2i : Integrable (fun z => ‖cmsX2 z‖) P)
    {ψn : ℕ → E → ℝ → ℝ} {ψ : E → ℝ → ℝ}
    (hψ : ∀ n, HasIndexWeightDensity P
      (fun z => Real.sqrt (b n ^ Module.finrank ℝ F) * cmsWeight κ (b n) z) cmsX1 cmsX2 (ψn n))
    (hψm : ∀ n, Measurable (Function.uncurry (ψn n)))
    {Bψ : ℝ} (hψ0 : ∀ n v t, 0 ≤ ψn n v t) (hψB : ∀ n v t, ψn n v t ≤ Bψ)
    {φn : ℕ → E → ℝ → ℝ}
    (hφ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt |cmsWeight κ (b n) z|) cmsX1 cmsX2
      (φn n))
    {Bφ : ℝ} (hφ0 : ∀ n v t, 0 ≤ φn n v t) (hφB : ∀ n v t, φn n v t ≤ Bφ)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ)
    (hψc : ∀ᵐ z ∂P, ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ x,
      |x - -⟪cmsX2 z, θ0⟫| < ρ → |ψn n (cmsX2 z) x - ψ (cmsX2 z) (-⟪cmsX2 z, θ0⟫)| ≤ ε)
    {M0 : E → ℝ}
    (hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ, |∫ z, cmsCrit κ (b n) θ z ∂P - M0 θ| ≤ ε)
    (hwsep : ∀ δ : ℝ, 0 < δ → ∃ c > 0, ∀ θ ∈ Θ, δ ≤ dist θ θ0 → M0 θ + c ≤ M0 θ0)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η,
      HasFDerivAt (fun θ => ∫ z, cmsCrit κ (b n) θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2c : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n : ℕ => ((n : ℝ) * b n ^ Module.finrank ℝ F) ^ (1 / 3 : ℝ) * ‖DM n θ0‖)
      atTop (𝓝 0))
    (hpd : ∀ h : E, h ≠ 0 → D2M0 θ0 h h < 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (indexCov P cmsX2 ψ θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2M0 θ0 s s / 2 < G0 ω (sl ω) + D2M0 θ0 (sl ω) (sl ω) / 2)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → (Bool × Bool × ℝ × E) × F}
    (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n)) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, cmsCrit κ (b n) (θhat n ω) (X i ω) +
          ε / (((n : ℝ) * b n ^ Module.finrank ℝ F) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, cmsCrit κ (b n) θ (X i ω)}) atTop (𝓝 0))
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} (hH : TendstoOuterProb μ Ht atTop fun _ => -D2M0 θ0)
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω v, θt n ω v ∈ Θ)
    (hnearb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => cmsCrit κ (b n) θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => cmsCrit κ (b n) θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) (θt n p.1 p.2) +
          ε / (((n : ℝ) * b n ^ Module.finrank ℝ F) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => cmsCrit κ (b n) θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => cmsCrit κ (b n) θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) θ}) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun v =>
        ((n : ℝ) * b n ^ Module.finrank ℝ F) ^ (1 / 3 : ℝ) • (θt n ω v - θhat n ω)) atTop
      (P'.map sl) := by
  set q : ℕ → ℝ := fun n => b n ^ Module.finrank ℝ F with hqdef
  set r : ℕ → ℝ := fun n => ((n : ℝ) * q n) ^ (1 / 3 : ℝ) with hrdef
  have hq : ∀ n, 0 < q n := fun n => pow_pos (hb n) _
  have hr0 : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (by have := hq n; positivity) _
  have hr : Tendsto r atTop atTop := hrate
  have hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3 := Eventually.of_forall fun n => by
    simp only [hrdef]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := hq n; positivity)]
    norm_num
  exact condWeakConvOuterProb_indexBootstrap_argmax_seq_of_log_mul_log P
    (w := fun n => cmsWeight κ (b n))
    (fun n => measurable_cmsWeight hκm (b n)) measurable_cmsX1 measurable_cmsX2 hq hr0 hr hrq
    hlog (fun n z => mul_abs_cmsWeight_le hκ (hb n) z) hmom0 hd hfB hx2i hψ hψm hψ0 hψB hφ hφ0
    hφB hΘ hΘc hη hint hψc hdet hwsep hDM hD2M hD2unif hD2c hD1 hpd hG0m hG0c hG0 hslm hsl hX
    hlawn hθhatm hθhatΘ hnear hH hθtm hθtΘ hnearb


end EmpiricalProcess.CubeRoot
