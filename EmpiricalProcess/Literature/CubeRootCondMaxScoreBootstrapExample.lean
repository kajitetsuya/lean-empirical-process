/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootCondMaxScoreBootstrap
import EmpiricalProcess.Literature.CubeRootCondMaxScoreExample

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.3: display (10) for a concrete law

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 4.3 and Theorem 1, display (10)
(p. 2210); Supplemental Material, Condition CMS and Corollary CMS (p. 22).

Every hypothesis of `condWeakConvOuterProb_cmsBootstrap_argmax` is verified for the law
`cmsExample` of `EmpiricalProcess.Literature.CubeRootCondMaxScoreExample`: `(Y₁, Y₂, x₁, x₂)` from
the panel law `pmsExample` (`x₂ ∈ ℝ²`), independent of `w ∼ Uniform[−1, 1]` (`d = 1`), the
uniform kernel `κ(u) = ½ 1(|u| ≤ 1)` and `bₙ = (n + 1)^{−1/2}`, so
`rₙ = (nbₙ)^{1/3} ≍ n^{1/6}` and `log n / rₙ → 0`. With `θ₀ = −(b₀ + b₁)/2`,
`Θ = {‖θ − θ₀‖ ≤ 1/2}` and the constant `H̃ₙ = H₀ = ¼ I`, there are measurable near maximizers
`θ̂ₙ` and `θ̃*ₙ` of the paper's criteria, and `(nbₙ)^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) − ⅛‖s‖²}`
conditionally on the data, `G₀` centred Gaussian with covariance `∑ⱼ K_{1/16}(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)`,
where `K_v(a, b) = v min(|a|, |b|) 1(ab > 0)` (`twoSidedBrownianCov v a b`) is the covariance
of a two-sided Brownian motion with variance parameter `v`.

The weight sequence is unbounded (`sup|wₙ| = 1/(2bₙ)`), so the example exercises the
`n`-dependent tie bound at the rate `rₙ`. As in display (9), the kernel only rescales the panel
quantities here because `w` is independent of the panel variables.

## Main declarations

* `tendsto_log_div_cmsRate`: `log n / (nbₙ)^{1/3} → 0`.
* `eventually_ermBootTol_le_cmsRate`: the tolerance of the measurable selections is
  `o((nbₙ)^{−2/3})`.
* `condWeakConvOuterProb_cmsExample_bootstrap_argmax`: **display (10) for the concrete model**,
  no hypotheses.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### The rate -/

section Rate

/-- `n^{1/6}/2 ≤ (nbₙ)^{1/3}` for `n ≥ 1`, `bₙ = (n + 1)^{−1/2}`. -/
theorem rpow_div_two_le_cmsRate {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 6 : ℝ) / 2 ≤
      ((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hsq : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have h1 : Real.sqrt ((n : ℝ) + 1) / 2 ≤ (n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ := by
    rw [Module.finrank_self, pow_one, cmsBandwidth, mul_one_div, le_div_iff₀ hsq,
      div_mul_eq_mul_div, Real.mul_self_sqrt (by positivity)]
    linarith
  have h2 : (n : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ Real.sqrt ((n : ℝ) + 1) / 2 := by
    rw [← Real.sqrt_eq_rpow]
    gcongr
    linarith
  have h3 := Real.rpow_le_rpow (by positivity) (h2.trans h1) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have h4 : ((n : ℝ) ^ (1 / 2 : ℝ) / 2) ^ (1 / 3 : ℝ) =
      (n : ℝ) ^ (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_mul hn0]
    norm_num
  have h5 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 3 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h6 : 0 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hn0 _
  rw [h4] at h3
  calc (n : ℝ) ^ (1 / 6 : ℝ) / 2 = (n : ℝ) ^ (1 / 6 : ℝ) * (1 / 2) := by ring
    _ ≤ (n : ℝ) ^ (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left h5 h6
    _ ≤ _ := h3

/-- **`log n / (nbₙ)^{1/3} → 0`** for `bₙ = (n + 1)^{−1/2}` (the condition `hlog` of
`condWeakConvOuterProb_cmsBootstrap_argmax`). -/
theorem tendsto_log_div_cmsRate :
    Tendsto (fun n : ℕ => Real.log n /
      ((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
  have hg : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ (1 / 6 : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => 2 * (Real.log n / (n : ℝ) ^ (1 / 6 : ℝ))) atTop (𝓝 0) := by
    simpa using hg.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (Real.log_nonneg hn') (Real.rpow_nonneg (by
      have := cmsBandwidth_pos n; positivity) _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 ≤ Real.log n := Real.log_nonneg hn'
    have h6 : 0 < (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    calc Real.log n / ((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ)
        ≤ Real.log n / ((n : ℝ) ^ (1 / 6 : ℝ) / 2) :=
          div_le_div_of_nonneg_left hl (by positivity) (rpow_div_two_le_cmsRate hn)
      _ = 2 * (Real.log n / (n : ℝ) ^ (1 / 6 : ℝ)) := by field_simp

/-- The selection tolerance `ermBootTol n` is eventually at most `ε (nbₙ)^{−2/3}`. -/
theorem eventually_ermBootTol_le_cmsRate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ermBootTol n ≤
      ε / (((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  filter_upwards [eventually_ermBootTol_le hε, eventually_ge_atTop 1] with n hn hn1
  refine hn.trans ?_
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hb := cmsBandwidth_pos n
  have hb1 := cmsBandwidth_le_one n
  have hr0 : 0 < ((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (by rw [Module.finrank_self, pow_one]; positivity) _
  have hle : ((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ) ≤
      (n : ℝ) ^ (1 / 3 : ℝ) := by
    refine Real.rpow_le_rpow (by rw [Module.finrank_self, pow_one]; positivity) ?_
      (by norm_num)
    rw [Module.finrank_self, pow_one]
    nlinarith
  gcongr

end Rate

/-! ### Display (10) for the model -/

section Display10Example

/-- **Theorem 1, display (10), for the conditional maximum score estimator in the concrete
model, with no hypotheses** (non-vacuity of `condWeakConvOuterProb_cmsBootstrap_argmax`): for
`cmsExample`, the uniform kernel, `bₙ = (n + 1)^{−1/2}`, `Θ = {‖θ − θ₀‖ ≤ 1/2}`,
`θ₀ = −(b₀ + b₁)/2`, the canonical i.i.d. data `Xᵢ(ω) = ωᵢ` under `cmsExample^∞`, and
`H̃ₙ = H₀ = ¼ I` (a constant estimator), there are measurable `θ̂ₙ ∈ Θ` and jointly measurable
`θ̃*ₙ ∈ Θ` maximizing the paper's sample criterion and reshaped bootstrap criterion (built from
`m_n^CMS`) up to `o_P((nbₙ)^{−2/3})`, a probability space `(Ω', P')`, a centred Gaussian process
`G₀` with covariance `∑ⱼ K_{1/16}(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)` (`K_v = twoSidedBrownianCov v`, the two-sided
Brownian covariance `v min(|a|, |b|) 1(ab > 0)`), every path continuous, and a measurable
`ŝ`, almost surely the unique maximizer of `G₀(s) − ⅛‖s‖²`, such that
`(nbₙ)^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P ŝ` conditionally on the data. The near maximizers are measurable
selections over countably many candidates for the tilted criteria
(`exists_indexTilt_candidates`, `exists_measurable_near_maxOn_of_approx`), transferred to the
paper's criteria by `tendsto_near_indexTilt_iff_indexCrit_seq_iid` and
`tendsto_near_reshape_indexTilt_iff_indexCrit_seq`. -/
theorem condWeakConvOuterProb_cmsExample_bootstrap_argmax :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → E2 → ℝ) (sl : Ω' → E2)
      (θhat : ℕ → (ℕ → (Bool × Bool × ℝ × E2) × ℝ) → E2)
      (θt : ∀ n, (ℕ → (Bool × Bool × ℝ × E2) × ℝ) → (Fin n → Fin n) → E2),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s)
        (fun s t => ∑ j : Fin 2, twoSidedBrownianCov 16⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫)
        P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - 8⁻¹ * ‖s‖ ^ 2 < G0 ω (sl ω) - 8⁻¹ * ‖sl ω‖ ^ 2) ∧
      (∀ n, Measurable (θhat n)) ∧ (∀ n, Measurable (Function.uncurry (θt n))) ∧
      (∀ n ω, θhat n ω ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ n ω v, θt n ω v ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => cmsExample)
        {ω | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          (n : ℝ)⁻¹ * ∑ i : Fin n, cmsCrit cmsExampleKernel (cmsBandwidth n) (θhat n ω) (ω i) +
            ε / (((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          (n : ℝ)⁻¹ * ∑ i : Fin n, cmsCrit cmsExampleKernel (cmsBandwidth n) θ (ω i)})
        atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
        ((Measure.infinitePi fun _ : ℕ => cmsExample).prod (efronMeasure n))
        {p | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          reshape (sampleMean (fun z θ => cmsCrit cmsExampleKernel (cmsBandwidth n) θ z)
              (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => cmsCrit cmsExampleKernel (cmsBandwidth n) θ z)
              (fun i : Fin n => p.1 i)) (θhat n p.1)
            ((4⁻¹ : ℝ) • innerSL ℝ) (θt n p.1 p.2) +
            ε / (((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          reshape (sampleMean (fun z θ => cmsCrit cmsExampleKernel (cmsBandwidth n) θ z)
              (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => cmsCrit cmsExampleKernel (cmsBandwidth n) θ z)
              (fun i : Fin n => p.1 i)) (θhat n p.1)
            ((4⁻¹ : ℝ) • innerSL ℝ) θ}) atTop (𝓝 0)) ∧
      CondWeakConvOuterProb (Measure.infinitePi fun _ : ℕ => cmsExample)
        (fun n ω => (efronMeasure n).map fun v =>
          ((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ) •
            (θt n ω v - θhat n ω)) atTop (P'.map sl) := by
  obtain ⟨Ω', _, P', G0, sl, hP', hG0m, hG0c, hG0, hslm, hsl⟩ :=
    exists_basisLimit 16⁻¹ 8⁻¹ (by norm_num) (by norm_num)
  set θ0 := msVecTheta0
  set Θ : Set E2 := closedBall θ0 2⁻¹
  set b := cmsBandwidth
  set κ := cmsExampleKernel
  set Z := (Bool × Bool × ℝ × E2) × ℝ
  set μ : Measure (ℕ → Z) := Measure.infinitePi fun _ : ℕ => cmsExample with hμdef
  set H : E2 →L[ℝ] E2 →L[ℝ] ℝ := (4⁻¹ : ℝ) • innerSL ℝ with hHdef
  set r : ℕ → ℝ := fun n => ((n : ℝ) * b n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ) with hrdef
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
  have hΘc : Convex ℝ Θ := convex_closedBall θ0 2⁻¹
  have hball : ball θ0 2⁻¹ ⊆ Θ := ball_subset_closedBall
  have hb := cmsBandwidth_pos
  have hb1 := cmsBandwidth_le_one
  have hfst : Measurable fun z : (Bool × Bool × ℝ × E2) × ℝ => z.1 := measurable_fst
  have hκm : Measurable κ := measurable_const.mul (measurable_one.indicator measurableSet_Icc)
  have hκ : ∀ u, |κ u| ≤ 2⁻¹ := fun u => by
    simp only [κ, cmsExampleKernel]
    by_cases h : u ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num
  have hK : ∀ n w, cmsKernel κ (b n) w = 2⁻¹ * (Icc (-b n) (b n)).indicator 1 w / b n :=
    fun n w => cmsKernel_eq (hb n) w
  have hKm' : ∀ n (c : ℝ), Measurable fun w : ℝ =>
      c * (Icc (-b n) (b n)).indicator (1 : ℝ → ℝ) w / b n :=
    fun n c => (measurable_const.mul (measurable_one.indicator measurableSet_Icc)).div_const _
  have hcrit : ∀ n θ z, cmsCrit κ (b n) θ z =
      pmsCrit θ z.1 * (2⁻¹ * (Icc (-b n) (b n)).indicator 1 z.2 / b n) := fun n θ z => by
    have e : indexPt (cmsX1 (E := E2) (F := ℝ)) cmsX2 z = indexPt pmsX1 pmsX2 z.1 := rfl
    rw [cmsCrit, pmsCrit, indexCrit_eq_mul_msCritVec, indexCrit_eq_mul_msCritVec, e, cmsWeight,
      hK]
    ring
  -- the population criterion
  have hM : ∀ n, ∀ θ ∈ Θ, ∫ z, cmsCrit κ (b n) θ z ∂cmsExample =
      16⁻¹ - 8⁻¹ * ‖θ - θ0‖ ^ 2 := by
    intro n θ hθ
    simp_rw [hcrit]
    rw [cmsExample, integral_prod_mul (f := fun z => pmsCrit θ z)
      (g := fun w => 2⁻¹ * (Icc (-b n) (b n)).indicator 1 w / b n),
      integral_pmsCrit_pmsExample hθ,
      integral_indicator_div_cmsWLaw (hb n) (hb1 n)]
    ring
  obtain ⟨-, -, -, -, hψc⟩ := pmsExample_conditions
  set M0 : E2 → ℝ := fun θ => 16⁻¹ - 8⁻¹ * ‖θ - θ0‖ ^ 2 with hM0
  set DM : E2 → E2 →L[ℝ] ℝ := fun θ => -(4⁻¹ : ℝ) • innerSL ℝ (θ - θ0) with hDMdef
  set D2 : E2 →L[ℝ] E2 →L[ℝ] ℝ := -(4⁻¹ : ℝ) • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) with hD2def
  have hform : ∀ θ : E2, HasFDerivAt M0 (DM θ) θ := by
    intro θ
    have h1 := (hasStrictFDerivAt_norm_sq (θ - θ0)).hasFDerivAt.comp θ
      ((hasFDerivAt_id θ).sub_const θ0)
    have h2 := (h1.const_mul (8⁻¹ : ℝ)).const_sub (16⁻¹ : ℝ)
    refine h2.congr_fderiv ?_
    ext h
    simp [hDMdef]
    ring
  have hDM : ∀ n, ∀ θ ∈ ball θ0 2⁻¹,
      HasFDerivAt (fun θ => ∫ z, cmsCrit κ (b n) θ z ∂cmsExample) (DM θ) θ := by
    intro n θ hθ
    refine (hform θ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hθ] with θ' hθ'
    exact hM n θ' (ball_subset_closedBall hθ')
  have hD2M : ∀ θ ∈ ball θ0 2⁻¹, HasFDerivAt DM D2 θ := by
    intro θ _
    have heq : DM = fun θ => -(4⁻¹ : ℝ) • ((innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) θ -
        innerSL ℝ θ0) := by
      funext θ; simp [hDMdef, map_sub]
    rw [heq]
    exact (((innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ).hasFDerivAt.sub_const _).const_smul
      (-(4⁻¹ : ℝ)))
  have hi : ∀ v : E2, D2 v v = -(4⁻¹ * ‖v‖ ^ 2) := fun v => by
    show -(4⁻¹ : ℝ) * ⟪v, v⟫ = _
    rw [real_inner_self_eq_norm_sq]; ring
  have hpd : ∀ h : E2, h ≠ 0 → D2 h h < 0 := by
    intro h hh
    rw [hi]
    have := pow_pos (norm_pos_iff.2 hh) 2
    linarith
  have hM0c : Continuous M0 := by rw [hM0]; fun_prop
  have huniq : ∀ θ ∈ Θ, θ ≠ θ0 → M0 θ < M0 θ0 := by
    intro θ _ hne
    simp only [hM0, sub_self, norm_zero]
    have : 0 < ‖θ - θ0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  -- the densities
  have hdmap : cmsExample.map (indexPt cmsX1 cmsX2) = pmsExample.map (indexPt pmsX1 pmsX2) := by
    have e : indexPt (cmsX1 (E := E2) (F := ℝ)) cmsX2 = indexPt pmsX1 pmsX2 ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map (measurable_indexPt measurable_pmsX1 measurable_pmsX2) hfst,
      cmsExample, Measure.map_fst_prod, measure_univ, one_smul]
  have hd : HasMsCondDensity (cmsExample.map (indexPt cmsX1 cmsX2)) msVecDensity := by
    rw [hdmap]; exact hasMsCondDensity_pmsExample
  have hx2i : Integrable (fun z => ‖cmsX2 z‖) cmsExample :=
    integrable_norm_pmsX2_pmsExample.comp_fst cmsWLaw
  set ψn : ℕ → E2 → ℝ → ℝ := fun _ v t => 4⁻¹ * pmsExampleWeightDensity v t with hψndef
  set φn : ℕ → E2 → ℝ → ℝ := fun _ v t => 2⁻¹ * pmsExampleWeightDensity v t with hφndef
  have hdens : ∀ (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (v : (Bool × Bool × ℝ × E2) × ℝ → ℝ),
      (∀ z, v z ^ 2 = pmsY z.1 ^ 2 * (c * (Icc (-b n) (b n)).indicator 1 z.2 / b n)) →
      HasIndexWeightDensity cmsExample v cmsX1 cmsX2
        (fun v t => c * pmsExampleWeightDensity v t) := by
    intro n c hc v hv g hg
    have hpw := hasIndexWeightDensity_pmsExample g hg
    have hΨ : Measurable fun u : E2 =>
        ∫⁻ t, g (u, t) * ENNReal.ofReal (pmsExampleWeightDensity u t) :=
      Measurable.lintegral_prod_right' (f := fun p : E2 × ℝ =>
        g p * ENNReal.ofReal (pmsExampleWeightDensity p.1 p.2))
        (hg.mul (ENNReal.measurable_ofReal.comp measurable_pmsExampleWeightDensity))
    have hreg : Measurable fun z : Bool × Bool × ℝ × E2 => (pmsX2 z, pmsX1 z) :=
      measurable_pmsX2.prodMk measurable_pmsX1
    have e1 : (fun z : (Bool × Bool × ℝ × E2) × ℝ => ENNReal.ofReal (v z ^ 2) *
        g (cmsX2 z, cmsX1 z)) = fun z => (ENNReal.ofReal (pmsY z.1 ^ 2) *
          g (pmsX2 z.1, pmsX1 z.1)) *
          ENNReal.ofReal (c * (Icc (-b n) (b n)).indicator 1 z.2 / b n) := by
      funext z
      have h0 : 0 ≤ c * (Icc (-b n) (b n)).indicator (1 : ℝ → ℝ) z.2 / b n := by
        have : 0 ≤ (Icc (-b n) (b n)).indicator (1 : ℝ → ℝ) z.2 :=
          indicator_nonneg (fun _ _ => by norm_num) _
        have := hb n
        positivity
      rw [hv, ENNReal.ofReal_mul (sq_nonneg _)]
      simp only [cmsX1, cmsX2]
      ring
    have e2 : (fun z : (Bool × Bool × ℝ × E2) × ℝ => ∫⁻ t, g (cmsX2 z, t) *
        ENNReal.ofReal (c * pmsExampleWeightDensity (cmsX2 z) t)) = fun z =>
        ENNReal.ofReal c * ∫⁻ t, g (pmsX2 z.1, t) *
          ENNReal.ofReal (pmsExampleWeightDensity (pmsX2 z.1) t) := by
      funext z
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun t => ?_
      rw [ENNReal.ofReal_mul hc]
      simp only [cmsX2]
      ring
    rw [e1, e2, cmsExample, lintegral_prod_mul
      (f := fun x => ENNReal.ofReal (pmsY x ^ 2) * g (pmsX2 x, pmsX1 x))
      (g := fun w => ENNReal.ofReal (c * (Icc (-b n) (b n)).indicator 1 w / b n))
      ((ENNReal.measurable_ofReal.comp (measurable_pmsY.pow_const 2)).mul
        (hg.comp hreg)).aemeasurable
      (ENNReal.measurable_ofReal.comp (hKm' n c)).aemeasurable,
      lintegral_indicator_div_cmsWLaw (hb n) (hb1 n) hc, ← cmsExample,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_comp_fst_cmsExample (g := fun x => ∫⁻ t, g (pmsX2 x, t) *
        ENNReal.ofReal (pmsExampleWeightDensity (pmsX2 x) t)) (hΨ.comp measurable_pmsX2), hpw]
    exact mul_comm _ _
  have hind2 : ∀ n w, ((Icc (-b n) (b n)).indicator (1 : ℝ → ℝ) w) ^ 2 =
      (Icc (-b n) (b n)).indicator (1 : ℝ → ℝ) w := fun n w => by
    by_cases h : w ∈ Icc (-b n) (b n)
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num
  have hind0 : ∀ n w, 0 ≤ (Icc (-b n) (b n)).indicator (1 : ℝ → ℝ) w := fun n w =>
    indicator_nonneg (fun _ _ => by norm_num) _
  have hsqw : ∀ n (z : (Bool × Bool × ℝ × E2) × ℝ), b n * cmsWeight κ (b n) z ^ 2 =
      pmsY z.1 ^ 2 * (4⁻¹ * (Icc (-b n) (b n)).indicator 1 z.2 / b n) := fun n z => by
    have hbn := (hb n).ne'
    rw [cmsWeight, hK, mul_pow, div_pow, mul_pow, hind2]
    field_simp
    ring
  have hψ : ∀ n, HasIndexWeightDensity cmsExample
      (fun z => Real.sqrt (b n ^ Module.finrank ℝ ℝ) * cmsWeight κ (b n) z) cmsX1 cmsX2
      (ψn n) := fun n => hdens n 4⁻¹ (by norm_num) _ fun z => by
    rw [Module.finrank_self, pow_one, mul_pow, Real.sq_sqrt (hb n).le, hsqw]
  have hφ : ∀ n, HasIndexWeightDensity cmsExample (fun z => Real.sqrt |cmsWeight κ (b n) z|)
      cmsX1 cmsX2 (φn n) := fun n => hdens n 2⁻¹ (by norm_num) _ fun z => by
    have hKn : 0 ≤ 2⁻¹ * (Icc (-b n) (b n)).indicator (1 : ℝ → ℝ) z.2 / b n := by
      have := hind0 n z.2; have := hb n; positivity
    rw [Real.sq_sqrt (abs_nonneg _), cmsWeight, hK, abs_mul, abs_of_nonneg hKn,
      ← pmsY_sq_eq_abs]
  have hψ0 : ∀ n v t, 0 ≤ ψn n v t := fun n v t =>
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (msVecDensity_nonneg v t))
  have hψB : ∀ n v t, ψn n v t ≤ 8⁻¹ := fun n v t => by
    have := msVecDensity_le_one v t
    simp only [hψndef, pmsExampleWeightDensity]
    nlinarith [msVecDensity_nonneg v t]
  have hφ0 : ∀ n v t, 0 ≤ φn n v t := fun n v t =>
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (msVecDensity_nonneg v t))
  have hφB : ∀ n v t, φn n v t ≤ 4⁻¹ := fun n v t => by
    have := msVecDensity_le_one v t
    simp only [hφndef, pmsExampleWeightDensity]
    nlinarith [msVecDensity_nonneg v t]
  have hψm : ∀ n, Measurable (Function.uncurry (ψn n)) := fun n =>
    measurable_const.mul measurable_pmsExampleWeightDensity
  have hmom0 : ∀ᶠ n in atTop,
      b n ^ Module.finrank ℝ ℝ * ∫ z, cmsWeight κ (b n) z ^ 2 ∂cmsExample ≤ 8⁻¹ :=
    Eventually.of_forall fun n => by
      rw [Module.finrank_self, pow_one, ← integral_const_mul]
      simp_rw [hsqw]
      rw [cmsExample, integral_prod_mul (f := fun z => pmsY z ^ 2)
        (g := fun w => 4⁻¹ * (Icc (-b n) (b n)).indicator 1 w / b n),
        integral_pmsY_sq_pmsExample, integral_indicator_div_cmsWLaw (hb n) (hb1 n)]
      norm_num
  -- continuity of the weighted density at the index
  set ψ : E2 → ℝ → ℝ := fun v t => 4⁻¹ * pmsExampleWeightDensity v t with hψdef
  have hψc' : ∀ᵐ z ∂cmsExample, ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ x,
      |x - -⟪cmsX2 z, θ0⟫| < ρ → |ψn n (cmsX2 z) x - ψ (cmsX2 z) (-⟪cmsX2 z, θ0⟫)| ≤ ε := by
    have h := (measurePreserving_fst (μ := pmsExample) (ν := cmsWLaw)).quasiMeasurePreserving.ae
      hψc
    filter_upwards [h] with z hz ε hε
    obtain ⟨ρ, hρ, hρg⟩ := Metric.continuousAt_iff.1 hz ε hε
    refine ⟨ρ, hρ, Eventually.of_forall fun n x hx => ?_⟩
    have := hρg (show dist x (-⟪pmsX2 z.1, θ0⟫) < ρ by rw [Real.dist_eq]; exact hx)
    rw [Real.dist_eq] at this
    simp only [hψndef, hψdef, cmsX2]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
    nlinarith [abs_nonneg (pmsExampleWeightDensity (pmsX2 z.1) x -
      pmsExampleWeightDensity (pmsX2 z.1) (-⟪pmsX2 z.1, θ0⟫))]
  -- the covariance kernel and the limit process
  have hcov : indexCov cmsExample cmsX2 ψ θ0 = fun s t =>
      ∑ j : Fin 2, twoSidedBrownianCov 16⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫ := by
    funext s t
    set Fc : Bool × Bool × ℝ × E2 → ℝ := fun x => 4⁻¹ *
        (pmsExampleWeightDensity (pmsX2 x) (-⟪pmsX2 x, θ0⟫) *
          twoSidedBrownianCov 1 ⟪pmsX2 x, s⟫ ⟪pmsX2 x, t⟫) with hFc
    have e : indexCov cmsExample cmsX2 ψ θ0 s t = ∫ z, Fc z.1 ∂cmsExample := by
      simp only [indexCov, hψdef, cmsX2, hFc, mul_assoc]
    rw [e, integral_comp_fst_cmsExample Fc, hFc, integral_const_mul]
    have h2 := indexCov_pmsExample s t
    rw [indexCov] at h2
    rw [h2]
    simp only [twoSidedBrownianCov, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsl' : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2 s s / 2 < G0 ω (sl ω) + D2 (sl ω) (sl ω) / 2 := by
    filter_upwards [hsl] with ω h s hs
    rw [hi, hi]
    have := h s hs
    linarith
  have hDM0 : DM θ0 = 0 := by simp [hDMdef]
  have hD1 : Tendsto (fun n : ℕ => ((n : ℝ) * b n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ) *
      ‖(fun _ : ℕ => DM) n θ0‖) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => by simp only [hDM0, norm_zero, mul_zero]
  have hG0' : IsCenteredGaussianProcess (fun s ω => G0 ω s) (indexCov cmsExample cmsX2 ψ θ0)
      P' := by
    rw [hcov]; exact hG0
  -- the data, the weights and the tilted criteria
  have hnull : ∀ θ : E2, cmsExample {z | cmsX1 z + ⟪cmsX2 z, θ⟫ = 0} = 0 :=
    measure_index_eq_zero measurable_cmsX1 measurable_cmsX2 hd msVecDensity_le_one
  have hX : ∀ i, Measurable fun ω : ℕ → Z => ω i := fun i => measurable_pi_apply i
  have hlawn : ∀ n, μ.map (fun (ω : ℕ → Z) (i : Fin n) => ω i) =
      Measure.pi fun _ => cmsExample :=
    fun n => Measure.map_infinitePi_fin_eq_pi cmsExample n
  set W : ℕ → ℝ := fun n => 2⁻¹ / b n with hWdef
  have hW : ∀ n (z : Z), |cmsWeight κ (b n) z| ≤ W n := fun n z => by
    have := mul_abs_cmsWeight_le hκ (hb n) z
    rw [Module.finrank_self, pow_one] at this
    show _ ≤ 2⁻¹ / b n
    rw [le_div_iff₀ (hb n), mul_comm]
    exact this
  have hW0 : ∀ n, 0 ≤ W n := fun n => by
    show (0 : ℝ) ≤ 2⁻¹ / b n
    exact div_nonneg (by norm_num) (hb n).le
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_mul_cmsBandwidth
  have hrW : ∀ᶠ n in atTop, r n ^ 3 * W n ≤ 2⁻¹ * n := Eventually.of_forall fun n => by
    have hbn : 0 < b n := hb n
    have hr3 : r n ^ 3 = n * b n := by
      simp only [hrdef, Module.finrank_self, pow_one]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hr3]
    show (n : ℝ) * b n * (2⁻¹ / b n) ≤ 2⁻¹ * n
    exact le_of_eq (by field_simp)
  set m : ℕ → E2 → Z → ℝ := fun n => indexTiltCrit (cmsWeight κ (b n)) cmsX1 cmsX2 θ0
    with hmdef
  have hm : ∀ n θ, Measurable (m n θ) := fun n =>
    measurable_indexTiltCrit (measurable_cmsWeight hκm (b n)) measurable_cmsX1
      measurable_cmsX2 θ0
  have hmb : ∀ n θ z, |m n θ z| ≤ W n := fun n θ z =>
    (abs_indexTiltCrit_le _ _ _ θ0 θ z).trans (hW n z)
  have hcand := fun n => exists_indexTilt_candidates (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 hΘc hη
    hball
  choose d hdΘ hdapprox using hcand
  -- the tilted sample criterion and a measurable near maximizer
  have hsel1 : ∀ n : ℕ, ∃ g : (ℕ → Z) → E2, Measurable g ∧ (∀ ω, g ω ∈ Θ) ∧
      ∀ ω, ∀ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i : Fin n, m n θ (ω i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, m n (g ω) (ω i) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ => d n k)
      (f := fun (ω : ℕ → Z) θ => (n : ℝ)⁻¹ * ∑ i : Fin n, m n θ (ω i))
      (fun k => measurable_const) (fun k _ => hdΘ n k) (fun k => ?_) (fun ω θ hθ τ hτ => ?_)
      (fun ω => ⟨W n, ?_⟩) (ermBootTol_pos n)
    · exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
        (hm n (d n k)).comp (measurable_pi_apply (i : ℕ)))
    · obtain ⟨u, -, hu⟩ := hdapprox n θ hθ
      obtain ⟨j, hj⟩ := (eventually_all.2 fun i : Fin n => hu (ω i)).exists
      refine ⟨u j, ?_⟩
      simp only [hmdef, hj]
      linarith
    · rintro _ ⟨k, rfl⟩
      exact (le_abs_self _).trans (abs_inv_mul_sum_le_of_abs_le (hW0 n) (hmb n (d n k))
        fun i : Fin n => ω i)
  choose θhat hθhatm hθhatΘ hθhatmax using hsel1
  -- the tilted reshaped bootstrap criterion and a measurable near maximizer
  have hboot : ∀ n (j : Fin n), Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => p.1 (p.2 j) :=
    fun n j => measurable_from_prod_countable_left fun w => by
      exact measurable_pi_apply ((w j : Fin n) : ℕ)
  have hquad0 : ∀ θh θ : E2, quadDrift θh H θ ≤ 0 := fun θh θ => by
    show -(1 / 2) * ((4⁻¹ : ℝ) * ⟪θ - θh, θ - θh⟫) ≤ 0
    rw [real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖θ - θh‖]
  have hsel2 : ∀ n : ℕ, ∃ g : (ℕ → Z) × (Fin n → Fin n) → E2, Measurable g ∧ (∀ p, g p ∈ Θ) ∧
      ∀ p, ∀ θ ∈ Θ,
        reshape (sampleMean (fun z θ => m n θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => m n θ z) (fun i : Fin n => p.1 i)) (θhat n p.1) H θ ≤
        reshape (sampleMean (fun z θ => m n θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => m n θ z) (fun i : Fin n => p.1 i)) (θhat n p.1) H
          (g p) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ => d n k)
      (f := fun (p : (ℕ → Z) × (Fin n → Fin n)) θ =>
        reshape (sampleMean (fun z θ => m n θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => m n θ z) (fun i : Fin n => p.1 i)) (θhat n p.1) H θ)
      (fun k => measurable_const) (fun k _ => hdΘ n k) (fun k => ?_) (fun p θ hθ τ hτ => ?_)
      (fun p => ⟨2 * W n, ?_⟩) (ermBootTol_pos n)
    · simp only [reshape, sampleMean]
      refine ((measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        (hm n (d n k)).comp (hboot n j))).sub
        (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          (hm n (d n k)).comp ((measurable_pi_apply _).comp measurable_fst)))).add ?_
      have hcq : Continuous fun u : E2 => quadDrift u H (d n k) := by
        simp only [quadDrift]; fun_prop
      exact hcq.measurable.comp ((hθhatm n).comp measurable_fst)
    · obtain ⟨u, hut, hu⟩ := hdapprox n θ hθ
      have hev : ∀ᶠ j in atTop, (∀ i : Fin n, m n (d n (u j)) (p.1 (p.2 i)) =
          m n θ (p.1 (p.2 i))) ∧ ∀ i : Fin n, m n (d n (u j)) (p.1 i) = m n θ (p.1 i) :=
        (eventually_all.2 fun i => hu _).and (eventually_all.2 fun i => hu _)
      have hcq : Continuous fun θ' : E2 => quadDrift (θhat n p.1) H θ' := by
        simp only [quadDrift]; fun_prop
      have hql := (hcq.tendsto θ).comp hut
      have hlt := hql.eventually (lt_mem_nhds (show quadDrift (θhat n p.1) H θ - τ <
        quadDrift (θhat n p.1) H θ by linarith))
      obtain ⟨j, hj1, hj2⟩ := (hev.and hlt).exists
      refine ⟨u j, ?_⟩
      simp only [reshape, sampleMean, hj1.1, hj1.2]
      simp only [Function.comp_apply] at hj2
      linarith
    · rintro _ ⟨k, rfl⟩
      simp only [reshape, sampleMean]
      have h1 := (le_abs_self _).trans (abs_inv_mul_sum_le_of_abs_le (hW0 n) (hmb n (d n k))
        fun j : Fin n => p.1 (p.2 j))
      have h2 := neg_abs_le ((n : ℝ)⁻¹ * ∑ i : Fin n, m n (d n k) (p.1 i))
      have h3 := abs_inv_mul_sum_le_of_abs_le (hW0 n) (hmb n (d n k)) fun i : Fin n => p.1 i
      have h4 := hquad0 (θhat n p.1) (d n k)
      linarith
  choose g hgm hgΘ hgmax using hsel2
  set θt : ∀ n, (ℕ → Z) → (Fin n → Fin n) → E2 := fun n ω v => g n (ω, v) with hθtdef
  -- near maximization of the tilted criteria, then of the paper's criteria
  have hnearT : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 (θhat n ω)
        (ω i) + ε / r n ^ 2 <
          (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 θ (ω i)})
      atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le_cmsRate hε] with n hn
    symm
    refine measure_mono_null (fun ω ⟨θ, hθ, hlt⟩ => ?_) measure_empty
    have := hθhatmax n ω θ hθ
    simp only [hmdef] at this
    simp only [hrdef] at hlt
    linarith
  have hnearbT : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => indexTiltCrit (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 θ z)
          (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => indexTiltCrit (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 θ z)
            (fun i : Fin n => p.1 i)) (θhat n p.1) H (θt n p.1 p.2) + ε / r n ^ 2 <
        reshape (sampleMean (fun z θ => indexTiltCrit (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 θ z)
          (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => indexTiltCrit (cmsWeight κ (b n)) cmsX1 cmsX2 θ0 θ z)
            (fun i : Fin n => p.1 i)) (θhat n p.1) H θ}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le_cmsRate hε] with n hn
    symm
    refine measure_mono_null (fun p ⟨θ, hθ, hlt⟩ => ?_) measure_empty
    have := hgmax n p θ hθ
    simp only [hθtdef] at hlt
    simp only [hmdef] at this
    simp only [hrdef] at hlt
    linarith
  have hnear := (tendsto_near_indexTilt_iff_indexCrit_seq_iid (μ := μ) (P := cmsExample)
    measurable_cmsX1 measurable_cmsX2 hW hr hrW hnull θ0 (Θ := Θ)
    (X := fun i (ω : ℕ → Z) => ω i) hX hlawn (θhat := θhat)).2 hnearT
  have hnearb := (tendsto_near_reshape_indexTilt_iff_indexCrit_seq (μ := μ) (P := cmsExample)
    measurable_cmsX1 measurable_cmsX2 hW hr hrW
    (fun c hc => tendsto_efronMeasure_exists_le_bootCount_of_log hr tendsto_log_div_cmsRate hc)
    hnull θ0 (Θ := Θ) (X := fun i (ω : ℕ → Z) => ω i) hX hlawn (θhat := θhat)
    (Ht := fun _ _ => H) (θt := θt)).2 hnearbT
  refine ⟨Ω', inferInstance, P', G0, sl, θhat, θt, hP', hG0c, hG0, hslm, hsl, hθhatm,
    fun n => hgm n, hθhatΘ, fun n ω v => hgΘ n (ω, v), hnear, hnearb, ?_⟩
  have hH : TendstoOuterProb μ (fun (_ : ℕ) (_ : ℕ → Z) => H) atTop
      fun _ => -(-(4⁻¹ : ℝ) • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)) := by
    intro ε hε
    have h0 : dist H ((4⁻¹ : ℝ) • innerSL ℝ) = 0 := by rw [hHdef, dist_self]
    simp [h0, not_lt.2 hε.le]
  exact condWeakConvOuterProb_cmsBootstrap_argmax (E := E2) (F := ℝ) cmsExample hκm hκ hb
    tendsto_log_div_cmsRate hmom0 hd
    msVecDensity_le_one hx2i hψ hψm hψ0 hψB hφ hφ0 hφB (isCompact_closedBall θ0 2⁻¹)
    hΘc hη hball hψc' (M0 := M0)
    (fun ε hε => Eventually.of_forall fun n θ hθ => by
      rw [hM n θ hθ, sub_self, abs_zero]; exact hε.le)
    (fun δ hδ => exists_gap_of_isCompact (isCompact_closedBall θ0 2⁻¹) hM0c.continuousOn
      huniq hδ)
    (DM := fun _ => DM) (D2M := fun _ _ => D2) (D2M0 := fun _ => D2) hDM
    (fun _ θ hθ => hD2M θ hθ)
    (fun ε hε => Eventually.of_forall fun _ θ _ => by
      simpa using hε.le) continuousAt_const
    hD1 hpd hG0m hG0c hG0' hslm hsl' hX hlawn hθhatm hθhatΘ hnear hH
    (θt := θt) (fun n => hgm n) (fun n ω v => hgΘ n (ω, v)) hnearb

end Display10Example

end CubeRoot

end EmpiricalProcess
