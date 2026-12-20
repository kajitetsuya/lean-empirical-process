/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootCondMaxScore
import EmpiricalProcess.Literature.CubeRootPanelMaxScoreExample

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.3: a concrete law

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 4.3 and Theorem 1, display (9)
(p. 2210); Supplemental Material, Condition CMS and Corollary CMS (p. 22).

A concrete law for which every hypothesis of `weakConv_cmsEstimator_argmax` is verified and the
limit process is constructed, so display (9) holds for the conditional maximum score estimator,
with a kernel weight and a bandwidth `bₙ → 0`, with no hypotheses.

## The model

`z = ((Y₁, Y₂, x₁, x₂), w)` with `(Y₁, Y₂, x₁, x₂) ∼ pmsExample` (the panel law of
`EmpiricalProcess.Literature.CubeRootPanelMaxScoreExample`, `x₂ ∈ ℝ²`) independent of
`w ∼ Uniform[−1, 1]` (`F = ℝ`, `d = 1`), the uniform kernel `κ(u) = ½ 1(|u| ≤ 1)` and the
bandwidth `bₙ = (n + 1)^{−1/2}` (`nbₙ → ∞`, `bₙ → 0`). For `bₙ ≤ 1`,
`E[κ(w/bₙ)/bₙ] = 1/2` and `bₙE[(κ(w/bₙ)/bₙ)²] = 1/4`, so with `θ₀ = −(b₀ + b₁)/2` and
`Θ = {‖θ − θ₀‖ ≤ 1/2}`:

* `Mₙ(θ) = ½ M_PMS(θ) = 1/16 − ⅛‖θ − θ₀‖²` for every `n`, so `H₀ = ¼ I`;
* the weighted densities are `ψₙ = ψ_PMS/4 = f/8` and `φₙ = ψ_PMS/2 = f/4`;
* `C(s, t) = ¼ C_PMS(s, t) = ∑ⱼ K_{1/16}(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)`;
* `(nbₙ)^{1/3}(θ̂ₙ − θ₀) ⇝ argmax_s {G₀(s) − ⅛‖s‖²}`.

Since `w` is independent of the panel variables, the kernel only rescales the panel maximum
score quantities; the example shows that the hypotheses of the `n`-dependent theorem can hold
with `qₙ = bₙ → 0` and an unbounded weight sequence `sup|wₙ| = 1/(2bₙ)`, not that the
smoothing bias vanishes in general.

## Main declarations

* `cmsWLaw`, `cmsExampleKernel`, `cmsBandwidth`, `cmsExample`.
* `tendsto_near_indexEstimator_seq`: exact maximizers of `n`-dependent weighted criteria.
* `weakConv_cmsExample_argmax`: **display (9) for the concrete model**, no hypotheses.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-- **Exact maximizers of `n`-dependent weighted index criteria satisfy the near-maximization
hypothesis**, for every law (the events are empty). -/
theorem tendsto_near_indexEstimator_seq {Z : Type*} [MeasurableSpace Z] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : Measure Z) (w : ℕ → Z → ℝ)
    (x1 : Z → ℝ) (x2 : Z → E) {Θ : Set E} (hΘ : Θ.Nonempty) {r : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, indexCrit (w n) x1 x2 (indexEstimator (w n) x1 x2 hΘ n x) (x i) +
          ε / r n ^ 2 < (n : ℝ)⁻¹ * ∑ i, indexCrit (w n) x1 x2 θ (x i)}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr fun n => ?_
  symm
  refine Eq.trans (congrArg (fun s => (Measure.pi fun _ : Fin n => P) s) ?_)
    (measure_empty (μ := Measure.pi fun _ : Fin n => P))
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
  intro θ hθ
  have h := (Classical.choose_spec
    (exists_isMaxOn_sampleMean_indexCrit (w n) x1 x2 hΘ n x)).2 θ hθ
  have : 0 ≤ ε / r n ^ 2 := div_nonneg hε.le (sq_nonneg _)
  exact h.trans (le_add_of_nonneg_right this)

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### The model -/

section Model

/-- The uniform law on `[−1, 1]`. -/
noncomputable def cmsWLaw : Measure ℝ := (2⁻¹ : ℝ≥0) • volume.restrict (Icc (-1 : ℝ) 1)

instance : IsProbabilityMeasure cmsWLaw := by
  constructor
  rw [cmsWLaw, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc]
  rw [ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul
    (by positivity)]
  norm_num

/-- The uniform kernel `κ(u) = ½ 1(|u| ≤ 1)`. -/
noncomputable def cmsExampleKernel (u : ℝ) : ℝ := 2⁻¹ * (Icc (-1 : ℝ) 1).indicator 1 u

/-- The bandwidth `bₙ = (n + 1)^{−1/2}`. -/
noncomputable def cmsBandwidth (n : ℕ) : ℝ := 1 / Real.sqrt ((n : ℝ) + 1)

/-- **The conditional maximum score model**: the panel law `pmsExample` independent of
`w ∼ Uniform[−1, 1]`. -/
noncomputable def cmsExample : Measure ((Bool × Bool × ℝ × E2) × ℝ) := pmsExample.prod cmsWLaw

instance : IsProbabilityMeasure cmsExample := by
  unfold cmsExample; infer_instance

theorem cmsBandwidth_pos (n : ℕ) : 0 < cmsBandwidth n := by
  unfold cmsBandwidth; positivity

theorem cmsBandwidth_le_one (n : ℕ) : cmsBandwidth n ≤ 1 := by
  unfold cmsBandwidth
  rw [div_le_one (by positivity)]
  exact Real.one_le_sqrt.2 (by have := Nat.cast_nonneg (α := ℝ) n; linarith)

theorem tendsto_mul_cmsBandwidth :
    Tendsto (fun n : ℕ => (n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) atTop atTop := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1) / 2) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop)).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hs
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [Module.finrank_self, pow_one, cmsBandwidth, mul_one_div, le_div_iff₀ hsq,
    div_mul_eq_mul_div, Real.mul_self_sqrt (by positivity)]
  linarith

/-- `κ(w/b) = ½ 1(|w| ≤ b)` for `b > 0`. -/
theorem cmsExampleKernel_smul {b : ℝ} (hb : 0 < b) (w : ℝ) :
    cmsExampleKernel (b⁻¹ • w) = 2⁻¹ * (Icc (-b) b).indicator 1 w := by
  unfold cmsExampleKernel
  congr 1
  have : b⁻¹ • w ∈ Icc (-1 : ℝ) 1 ↔ w ∈ Icc (-b) b := by
    rw [smul_eq_mul, mem_Icc, mem_Icc, le_inv_mul_iff₀ hb, inv_mul_le_iff₀ hb]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases h : w ∈ Icc (-b) b
  · rw [indicator_of_mem h, indicator_of_mem (this.2 h)]; rfl
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.1 h'))]

theorem cmsKernel_eq {b : ℝ} (hb : 0 < b) (w : ℝ) :
    cmsKernel cmsExampleKernel b w = 2⁻¹ * (Icc (-b) b).indicator 1 w / b := by
  rw [cmsKernel, Module.finrank_self, pow_one, cmsExampleKernel_smul hb]

theorem cmsWLaw_Icc {b : ℝ} (hb1 : b ≤ 1) : cmsWLaw (Icc (-b) b) = ENNReal.ofReal b := by
  rw [cmsWLaw, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
    Icc_inter_Icc, max_eq_left (by linarith), min_eq_left hb1, Real.volume_Icc,
    ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul
    (by positivity)]
  congr 1
  push_cast
  ring

/-- `∫ c 1(|w| ≤ b)/b dU = c` and its lower-integral form, for `0 < b ≤ 1`, `c ≥ 0`. -/
theorem integral_indicator_div_cmsWLaw {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (c : ℝ) :
    ∫ w, c * (Icc (-b) b).indicator 1 w / b ∂cmsWLaw = c := by
  have e : (fun w => c * (Icc (-b) b).indicator (1 : ℝ → ℝ) w / b) =
      (Icc (-b) b).indicator fun _ => c / b := by
    funext w
    by_cases h : w ∈ Icc (-b) b
    · rw [indicator_of_mem h, indicator_of_mem h]; simp
    · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
  rw [e, integral_indicator_const _ measurableSet_Icc, Measure.real, cmsWLaw_Icc hb1,
    ENNReal.toReal_ofReal hb.le, smul_eq_mul]
  field_simp

theorem lintegral_indicator_div_cmsWLaw {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {c : ℝ}
    (hc : 0 ≤ c) :
    ∫⁻ w, ENNReal.ofReal (c * (Icc (-b) b).indicator 1 w / b) ∂cmsWLaw = ENNReal.ofReal c := by
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_indicator_div_cmsWLaw hb hb1]
  · exact Integrable.of_bound (((measurable_const.mul (measurable_one.indicator
      measurableSet_Icc)).div_const b)).aestronglyMeasurable (c / b)
      (Eventually.of_forall fun w => by
        by_cases h : w ∈ Icc (-b) b
        · rw [indicator_of_mem h]; simp only [Pi.one_apply, mul_one, Real.norm_eq_abs]
          rw [abs_of_nonneg (by positivity)]
        · rw [indicator_of_notMem h]; simp only [mul_zero, zero_div, norm_zero]; positivity)
  · exact Eventually.of_forall fun w => by
      have : 0 ≤ (Icc (-b) b).indicator (1 : ℝ → ℝ) w := indicator_nonneg (fun _ _ => by norm_num) _
      positivity

theorem lintegral_comp_fst_cmsExample {g : Bool × Bool × ℝ × E2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z.1 ∂cmsExample = ∫⁻ z, g z ∂pmsExample := by
  have := lintegral_prod_mul (μ := pmsExample) (ν := cmsWLaw) (f := g) (g := fun _ => 1)
    hg.aemeasurable aemeasurable_const
  simp only [mul_one, lintegral_const, measure_univ] at this
  exact this

theorem integral_comp_fst_cmsExample (g : Bool × Bool × ℝ × E2 → ℝ) :
    ∫ z, g z.1 ∂cmsExample = ∫ z, g z ∂pmsExample := by
  have := integral_prod_mul (μ := pmsExample) (ν := cmsWLaw) g (fun _ => (1 : ℝ))
  simp only [mul_one, integral_const, smul_eq_mul, Measure.real, measure_univ,
    ENNReal.toReal_one] at this
  exact this

theorem pmsY_sq_eq_abs (z : Bool × Bool × ℝ × E2) : pmsY z ^ 2 = |pmsY z| := by
  unfold pmsY; split_ifs <;> norm_num

theorem integral_pmsY_sq_pmsExample : ∫ z, pmsY z ^ 2 ∂pmsExample = 2⁻¹ := by
  rw [integral_pmsExample (measurable_pmsY.pow_const 2) (C := 1) (fun z => by
    rw [pmsY_sq_eq_abs, abs_abs]; exact abs_pmsY_le_one z)]
  simp only [pmsY_pmsSwitch, pmsY_pmsStay]
  have hsq : ∀ b : Bool, boolSign b ^ 2 = 1 := fun b => by cases b <;> simp [boolSign]
  simp [hsq]

end Model

/-! ### Display (9) for the model -/

section Display9

/-- **Theorem 1, display (9), for the conditional maximum score estimator in the concrete model,
with no hypotheses**: for `cmsExample` (`pmsExample` independent of `w ∼ Uniform[−1, 1]`), the
uniform kernel `κ(u) = ½ 1(|u| ≤ 1)`, `bₙ = (n + 1)^{−1/2}`, `Θ = {‖θ − θ₀‖ ≤ 1/2}`,
`θ₀ = −(b₀ + b₁)/2`, and the exact conditional maximum score estimator `θ̂ₙ` (`indexEstimator`
for the weight `y Kₙ(w)`), there are a probability space `(Ω', P')`, a centred Gaussian process
`G₀` on `ℝ²` with covariance `∑ⱼ K_{1/16}(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)`, every path continuous, and a
measurable `ŝ`, almost surely the unique maximizer of `G₀(s) − ⅛‖s‖²` (`H₀ = ¼ I`), with
`(nbₙ)^{1/3}(θ̂ₙ − θ₀) ⇝ ŝ`. -/
theorem weakConv_cmsExample_argmax :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → E2 → ℝ) (sl : Ω' → E2),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s)
        (fun s t => ∑ j : Fin 2, twoSidedBrownianCov 16⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫)
        P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - 8⁻¹ * ‖s‖ ^ 2 < G0 ω (sl ω) - 8⁻¹ * ‖sl ω‖ ^ 2) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => cmsExample)
        (fun n x => ((n : ℝ) * cmsBandwidth n ^ Module.finrank ℝ ℝ) ^ (1 / 3 : ℝ) •
          (indexEstimator (cmsWeight cmsExampleKernel (cmsBandwidth n)) cmsX1 cmsX2
            (Θ := closedBall msVecTheta0 2⁻¹)
            (nonempty_closedBall.2 (by norm_num : (0 : ℝ) ≤ 2⁻¹)) n x -
            msVecTheta0)) atTop (P'.map sl) := by
  obtain ⟨Ω', _, P', G0, sl, hP', hG0m, hG0c, hG0, hslm, hsl⟩ :=
    exists_basisLimit 16⁻¹ 8⁻¹ (by norm_num) (by norm_num)
  refine ⟨Ω', inferInstance, P', G0, sl, hP', hG0c, hG0, hslm, hsl, ?_⟩
  set θ0 := msVecTheta0
  set Θ : Set E2 := closedBall θ0 2⁻¹
  set b := cmsBandwidth
  set κ := cmsExampleKernel
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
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
  exact weakConv_cmsEstimator_argmax (E := E2) (F := ℝ) cmsExample hκm hκ hb
    tendsto_mul_cmsBandwidth hmom0 hd
    msVecDensity_le_one hx2i hψ hψm hψ0 hψB hφ hφ0 hφB (isCompact_closedBall θ0 2⁻¹)
    (convex_closedBall θ0 2⁻¹) hη ball_subset_closedBall hψc' (M0 := M0)
    (fun ε hε => Eventually.of_forall fun n θ hθ => by
      rw [hM n θ hθ, sub_self, abs_zero]; exact hε.le)
    (fun δ hδ => exists_gap_of_isCompact (isCompact_closedBall θ0 2⁻¹) hM0c.continuousOn
      huniq hδ)
    (DM := fun _ => DM) (D2M := fun _ _ => D2) (D2M0 := fun _ => D2) hDM
    (fun _ θ hθ => hD2M θ hθ)
    (fun ε hε => Eventually.of_forall fun _ θ _ => by
      show ‖D2 - D2‖ ≤ ε
      rw [sub_self, norm_zero]; exact hε.le) continuousAt_const
    hD1 hpd hG0m hG0c hG0' hslm hsl'
    (fun n x => indexEstimator_mem _ _ _ _ n x)
    (fun ε hε => tendsto_near_indexEstimator_seq cmsExample
      (fun n => cmsWeight κ (b n)) cmsX1 cmsX2 _ hε)

end Display9

end CubeRoot

end EmpiricalProcess
