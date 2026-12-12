/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiCrit

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.1 with `d ≥ 1`: population quantities

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 4.1, and its Supplemental Material,
Section A.2 (Condition MS, Corollary MS and its proof, pp. 14–17).

The data are `z = (y, x₁, x₂)` with `x₂` in a finite-dimensional real inner product space `E`.
The density part of Condition MS (ii) is used in the following form (`HasMsCondDensity`):
conditionally on `x₂`, `x₁` has a Lebesgue density `f(x₂, ·)`, i.e. for every measurable
`g ≥ 0` on `E × ℝ`,

`E g(x₂, x₁) = E ∫ g(x₂, t) f(x₂, t) dt`,

with `f` jointly measurable, `0 ≤ f ≤ B`. Together with `E‖x₂‖ < ∞` this gives the parts of
Condition CRA that the paper verifies through the conditional density (Supplemental Material,
pp. 16–17):

* ties are null: `P(x₁ + ⟪x₂, θ⟫ = 0) = 0` for every `θ` (`measure_msIndex_eq_zero`), so the
  tilted criterion `m̃` of `EmpiricalProcess.Literature.CubeRootMaxScoreMultiCrit` equals `m_MS`
  almost surely, and `E m̃(z, θ) = M_MS(θ)` (`integral_msTiltCrit_eq`);
* `E(d̄^δ)² ≤ 2Bδ E‖x₂‖` (`integral_msEnv_sq_le`, Condition CRA (iii));
* `E|m̃(z, θ) − m̃(z, θ')| ≤ 2B E‖x₂‖ ‖θ − θ'‖` (`integral_abs_msTiltCrit_sub_le`, Condition CRA
  (v)), hence `M_MS` is Lipschitz;
* the covariance limit of Condition CRA (iv) (`tendsto_msCov`):
  `rₙ E[(m̃(z, θ₀ + s/rₙ) − m̃(z, θ₀))(m̃(z, θ₀ + t/rₙ) − m̃(z, θ₀))] →
  C_MS(s, t) = E[f(x₂, −⟪x₂, θ₀⟫) min(|⟪x₂, s⟫|, |⟪x₂, t⟫|) 1(sgn ⟪x₂, s⟫ = sgn ⟪x₂, t⟫)]`
  (`msCov`), when `f(x₂, ·)` is continuous at `−⟪x₂, θ₀⟫`; this is the kernel `C_MS` of
  Corollary MS (p. 15), written as `E[f(x₂, −⟪x₂, θ₀⟫) K(⟪x₂, s⟫, ⟪x₂, t⟫)]` with
  `K(a, b) = a ∧ b − a ∧ 0 − 0 ∧ b` the two-sided Brownian kernel.

## Main declarations

* `HasMsCondDensity`, `measure_le_of_hasMsCondDensity`.
* `measure_msIndex_eq_zero`, `measureReal_abs_msIndex_le`.
* `integral_msTiltCrit_eq`, `integral_msEnv_sq_le`, `integral_abs_msTiltCrit_sub_le`,
  `abs_integral_msCritVec_sub_le`, `continuous_integral_msCritVec`.
* `msCov`, `tendsto_msCov` (with `msLo`, `msHi`, `ind_incr_mul_ind_incr`).
* `msManyTies`, `measure_msManyTies`: almost surely no `θ` is a tie for more than `dim E`
  observations (general position, from null ties and the linear dependence of `dim E + 1`
  regressors, through Fubini's theorem); `abs_sampleMean_msTiltCrit_sub_le`,
  `tendsto_near_msTilt_of_msCritVec`: near maximizers of the paper's sample criterion are near
  maximizers of the tilted one.

## Deviations

* The paper's Condition MS (ii) asks for an everywhere positive conditional density with a
  conditional distribution function that is `S_F ≥ 1` times continuously differentiable with
  bounded derivatives, and `E‖x₂‖² < ∞`. Here only a bounded conditional density, continuous at
  `−⟪x₂, θ₀⟫` (for the covariance), and `E‖x₂‖ < ∞` are used.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The conditional density -/

section Density

/-- **A conditional density of `x₁` given `x₂`** (the density part of Condition MS (ii), p. 14):
for every measurable `g ≥ 0` on `E × ℝ`, `E g(x₂, x₁) = E ∫ g(x₂, t) f(x₂, t) dt`. -/
def HasMsCondDensity (P : Measure (Bool × ℝ × E)) (f : E → ℝ → ℝ) : Prop :=
  ∀ g : E × ℝ → ℝ≥0∞, Measurable g →
    ∫⁻ z, g (z.2.2, z.2.1) ∂P =
      ∫⁻ z, ∫⁻ t, g (z.2.2, t) * ENNReal.ofReal (f z.2.2 t) ∂volume ∂P

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_x2x1 : Measurable fun z : Bool × ℝ × E => (z.2.2, z.2.1) :=
  (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)

variable {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Probabilities of `(x₂, x₁) ∈ T` through the density bound**:
`P((x₂, x₁) ∈ T) ≤ E[B λ(T_{x₂})]`, `T_v = {t : (v, t) ∈ T}`. -/
theorem measure_le_of_hasMsCondDensity (hd : HasMsCondDensity P f) {B : ℝ}
    (hfB : ∀ v t, f v t ≤ B) {T : Set (E × ℝ)} (hT : MeasurableSet T) :
    P {z | (z.2.2, z.2.1) ∈ T} ≤ ∫⁻ z, ENNReal.ofReal B * volume (Prod.mk z.2.2 ⁻¹' T) ∂P := by
  have h1 : P {z | (z.2.2, z.2.1) ∈ T} = ∫⁻ z, T.indicator 1 (z.2.2, z.2.1) ∂P := by
    exact (lintegral_indicator_one (μ := P) (measurable_x2x1 hT)).symm
  rw [h1, hd _ (measurable_one.indicator hT)]
  refine lintegral_mono fun z => ?_
  calc ∫⁻ t, T.indicator 1 (z.2.2, t) * ENNReal.ofReal (f z.2.2 t)
      ≤ ∫⁻ t, ENNReal.ofReal B * (Prod.mk z.2.2 ⁻¹' T).indicator 1 t := by
        refine lintegral_mono fun t => ?_
        by_cases ht : (z.2.2, t) ∈ T
        · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ Prod.mk z.2.2 ⁻¹' T from ht)]
          simp only [Pi.one_apply, one_mul, mul_one]
          exact ENNReal.ofReal_le_ofReal (hfB _ _)
        · rw [indicator_of_notMem ht]; simp
    _ = ENNReal.ofReal B * volume (Prod.mk z.2.2 ⁻¹' T) := by
        rw [lintegral_const_mul _ (measurable_one.indicator (measurable_prodMk_left hT)),
          lintegral_indicator_one (measurable_prodMk_left hT)]

omit [FiniteDimensional ℝ E] in
theorem measurable_msIndexPair (θ : E) : Measurable fun p : E × ℝ => p.2 + ⟪p.1, θ⟫ :=
  measurable_snd.add ((continuous_id.inner continuous_const).measurable.comp measurable_fst)

omit [FiniteDimensional ℝ E] in
/-- **Ties are null**: `P(x₁ + ⟪x₂, θ⟫ = 0) = 0`. -/
theorem measure_msIndex_eq_zero (hd : HasMsCondDensity P f) {B : ℝ} (hfB : ∀ v t, f v t ≤ B)
    (θ : E) : P {z | msIndex θ z = 0} = 0 := by
  set T : Set (E × ℝ) := {p | p.2 + ⟪p.1, θ⟫ = 0}
  have hT : MeasurableSet T := measurableSet_eq_fun (measurable_msIndexPair θ) measurable_const
  refine le_antisymm ((measure_le_of_hasMsCondDensity hd hfB hT).trans ?_) zero_le
  refine (lintegral_congr fun z => ?_).trans_le lintegral_zero.le
  have : Prod.mk z.2.2 ⁻¹' T = {-⟪z.2.2, θ⟫} := by
    ext t; simp only [T, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  rw [this, Real.volume_singleton, mul_zero]

omit [FiniteDimensional ℝ E] in
/-- **Interval probabilities**: `P(|x₁ + ⟪x₂, θ⟫| ≤ c‖x₂‖) ≤ 2Bc E‖x₂‖` for `c ≥ 0`. -/
theorem measureReal_abs_msIndex_le [IsFiniteMeasure P] (hd : HasMsCondDensity P f) {B : ℝ}
    (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P) (θ : E) {c : ℝ} (hc : 0 ≤ c) :
    P.real {z | |msIndex θ z| ≤ ‖z.2.2‖ * c} ≤ 2 * B * c * ∫ z, ‖z.2.2‖ ∂P := by
  have hB : 0 ≤ B := (hf0 0 0).trans (hfB 0 0)
  set T : Set (E × ℝ) := {p | |p.2 + ⟪p.1, θ⟫| ≤ ‖p.1‖ * c}
  have hT : MeasurableSet T :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_msIndexPair θ))
      (measurable_fst.norm.mul measurable_const)
  have h1 := measure_le_of_hasMsCondDensity hd hfB hT
  have hslice : ∀ v : E, volume (Prod.mk v ⁻¹' T) = ENNReal.ofReal (2 * (‖v‖ * c)) := by
    intro v
    have : Prod.mk v ⁻¹' T = Icc (-⟪v, θ⟫ - ‖v‖ * c) (-⟪v, θ⟫ + ‖v‖ * c) := by
      ext t; simp only [T, mem_preimage, mem_ofPred_eq, mem_Icc, abs_le]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [this, Real.volume_Icc]; ring_nf
  have h2 : ∫⁻ z, ENNReal.ofReal B * volume (Prod.mk z.2.2 ⁻¹' T) ∂P =
      ENNReal.ofReal (∫ z, 2 * B * c * ‖z.2.2‖ ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hx2.const_mul _)
      (Eventually.of_forall fun z => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [hslice, ← ENNReal.ofReal_mul hB]; ring_nf
  rw [h2] at h1
  rw [integral_const_mul] at h1
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal (by
    have : 0 ≤ ∫ z, ‖z.2.2‖ ∂P := integral_nonneg fun z => norm_nonneg _
    positivity)] at this

end Density

/-! ### Population quantities of Condition CRA -/

section Population

variable {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}

theorem integrable_msTiltCrit [IsFiniteMeasure P] (θ0 θ : E) :
    Integrable (msTiltCrit θ0 θ) P :=
  Integrable.of_bound (measurable_msTiltCrit θ0 θ).aestronglyMeasurable 1
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_msTiltCrit_le_one θ0 θ z)

omit [FiniteDimensional ℝ E] in
theorem integrable_msCritVec [IsFiniteMeasure P] (θ : E) : Integrable (msCritVec θ) P :=
  Integrable.of_bound (measurable_msCritVec θ).aestronglyMeasurable 1
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_msCritVec_le_one θ z)

/-- The tilted and the paper's criteria agree almost surely. -/
theorem msTiltCrit_ae_eq (hd : HasMsCondDensity P f) {B : ℝ} (hfB : ∀ v t, f v t ≤ B)
    (θ0 θ : E) : msTiltCrit θ0 θ =ᵐ[P] msCritVec θ := by
  refine measure_mono_null (fun z hz => ?_) (measure_msIndex_eq_zero hd hfB θ)
  by_contra h
  exact hz (msTiltCrit_eq_msCritVec h)

/-- **The population criterion**: `E m̃(z, θ) = E m_MS(z, θ) = M_MS(θ)`. -/
theorem integral_msTiltCrit_eq (hd : HasMsCondDensity P f) {B : ℝ} (hfB : ∀ v t, f v t ≤ B)
    (θ0 θ : E) : ∫ z, msTiltCrit θ0 θ z ∂P = ∫ z, msCritVec θ z ∂P :=
  integral_congr_ae (msTiltCrit_ae_eq hd hfB θ0 θ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem msEnv_sq (θ0 : E) (δ : ℝ) (z : Bool × ℝ × E) : msEnv θ0 δ z ^ 2 = msEnv θ0 δ z := by
  unfold msEnv; split_ifs <;> norm_num

omit [FiniteDimensional ℝ E] in
/-- `E(d̄^δ)² = P(|x₁ + ⟪x₂, θ₀⟫| ≤ ‖x₂‖δ)`. -/
theorem integral_msEnv_sq [IsFiniteMeasure P] (θ0 : E) (δ : ℝ) :
    ∫ z, msEnv θ0 δ z ^ 2 ∂P = P.real {z | |msIndex θ0 z| ≤ ‖z.2.2‖ * δ} := by
  simp_rw [msEnv_sq]
  have hS : MeasurableSet {z : Bool × ℝ × E | |msIndex θ0 z| ≤ ‖z.2.2‖ * δ} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_msIndex θ0))
      ((measurable_snd.comp measurable_snd).norm.mul measurable_const)
  have : (fun z => msEnv θ0 δ z) =
      {z : Bool × ℝ × E | |msIndex θ0 z| ≤ ‖z.2.2‖ * δ}.indicator 1 := by
    funext z; simp only [msEnv, Set.indicator, mem_ofPred_eq, Pi.one_apply]
  rw [this, integral_indicator_one hS]

omit [FiniteDimensional ℝ E] in
/-- **Condition CRA (iii), the moment bound**: `E(d̄^δ)² ≤ 2Bδ E‖x₂‖`. -/
theorem integral_msEnv_sq_le [IsFiniteMeasure P] (hd : HasMsCondDensity P f) {B : ℝ}
    (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P) (θ0 : E) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ z, msEnv θ0 δ z ^ 2 ∂P ≤ 2 * B * δ * ∫ z, ‖z.2.2‖ ∂P := by
  rw [integral_msEnv_sq]
  exact measureReal_abs_msIndex_le hd hf0 hfB hx2 θ0 hδ

/-- **Condition CRA (v), the `L₁`-Lipschitz bound**:
`E|m̃(z, θ) − m̃(z, θ')| ≤ 2B E‖x₂‖ ‖θ − θ'‖`. -/
theorem integral_abs_msTiltCrit_sub_le [IsFiniteMeasure P] (hd : HasMsCondDensity P f) {B : ℝ}
    (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P) (θ0 θ θ' : E) :
    ∫ z, |msTiltCrit θ0 θ z - msTiltCrit θ0 θ' z| ∂P ≤
      (2 * B * ∫ z, ‖z.2.2‖ ∂P) * ‖θ - θ'‖ := by
  have hle : ∫ z, |msTiltCrit θ0 θ z - msTiltCrit θ0 θ' z| ∂P ≤
      ∫ z, msEnv θ' ‖θ - θ'‖ z ^ 2 ∂P := by
    refine integral_mono ((integrable_msTiltCrit θ0 θ).sub (integrable_msTiltCrit θ0 θ')).abs
      (Integrable.of_bound ((measurable_msEnv θ' _).pow_const 2).aestronglyMeasurable 1
        (Eventually.of_forall fun z => by
          rw [msEnv_sq, Real.norm_eq_abs, abs_of_nonneg (msEnv_nonneg _ _ _)]
          exact msEnv_le_one _ _ _)) fun z => ?_
    rw [msEnv_sq]
    exact abs_msTiltCrit_sub_le_msEnv θ0 le_rfl z
  refine hle.trans ((integral_msEnv_sq_le hd hf0 hfB hx2 θ' (norm_nonneg _)).trans
    (le_of_eq (by ring)))

/-- **`M_MS` is Lipschitz** with constant `2B E‖x₂‖`. -/
theorem abs_integral_msCritVec_sub_le [IsFiniteMeasure P] (hd : HasMsCondDensity P f) {B : ℝ}
    (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P) (θ θ' : E) :
    |∫ z, msCritVec θ z ∂P - ∫ z, msCritVec θ' z ∂P| ≤
      (2 * B * ∫ z, ‖z.2.2‖ ∂P) * ‖θ - θ'‖ := by
  rw [← integral_msTiltCrit_eq hd hfB θ θ, ← integral_msTiltCrit_eq hd hfB θ θ',
    ← integral_sub (integrable_msTiltCrit θ θ) (integrable_msTiltCrit θ θ')]
  exact abs_integral_le_integral_abs.trans (integral_abs_msTiltCrit_sub_le hd hf0 hfB hx2 θ θ θ')

theorem continuous_integral_msCritVec [IsFiniteMeasure P] (hd : HasMsCondDensity P f) {B : ℝ}
    (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P) :
    Continuous fun θ => ∫ z, msCritVec θ z ∂P := by
  set L := 2 * B * ∫ z, ‖z.2.2‖ ∂P
  refine Metric.continuous_iff.2 fun θ ε hε => ⟨ε / (L + 1), ?_, fun θ' hθ' => ?_⟩
  · have : 0 ≤ L := by
      have hB : 0 ≤ B := (hf0 0 0).trans (hfB 0 0)
      have : 0 ≤ ∫ z, ‖z.2.2‖ ∂P := integral_nonneg fun z => norm_nonneg _
      positivity
    positivity
  · have hL : 0 ≤ L := by
      have hB : 0 ≤ B := (hf0 0 0).trans (hfB 0 0)
      have : 0 ≤ ∫ z, ‖z.2.2‖ ∂P := integral_nonneg fun z => norm_nonneg _
      positivity
    rw [Real.dist_eq]
    refine (abs_integral_msCritVec_sub_le hd hf0 hfB hx2 θ' θ).trans_lt ?_
    rw [dist_eq_norm] at hθ'
    calc L * ‖θ' - θ‖ ≤ (L + 1) * ‖θ' - θ‖ := by nlinarith [norm_nonneg (θ' - θ)]
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hθ' (by linarith)
      _ = ε := by field_simp

end Population

/-! ### The covariance kernel -/

section Covariance

/-- The lower end `−(a⁺ ∧ b⁺)` of the interval on which the increments of the closed indicator
at `a` and `b` are both nonzero. -/
noncomputable def msLo (a b : ℝ) : ℝ := -min (max a 0) (max b 0)

/-- The upper end `a⁻ ∧ b⁻` of that interval. -/
noncomputable def msHi (a b : ℝ) : ℝ := min (max (-a) 0) (max (-b) 0)

theorem msLo_le_zero (a b : ℝ) : msLo a b ≤ 0 := by
  unfold msLo; have := le_min (le_max_right a 0) (le_max_right b 0); linarith

theorem msHi_nonneg (a b : ℝ) : 0 ≤ msHi a b :=
  le_min (le_max_right _ _) (le_max_right _ _)

/-- `msHi − msLo` is the two-sided Brownian kernel `a ∧ b − a ∧ 0 − 0 ∧ b`. -/
theorem msHi_sub_msLo (a b : ℝ) : msHi a b - msLo a b = twoSidedBrownianCov 1 a b := by
  unfold msHi msLo twoSidedBrownianCov
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem msLo_smul {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) : msLo (c * a) (c * b) = c * msLo a b := by
  unfold msLo
  rw [mul_neg, mul_min_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc,
    mul_zero]

theorem msHi_smul {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) : msHi (c * a) (c * b) = c * msHi a b := by
  unfold msHi
  rw [mul_min_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc, mul_zero,
    mul_neg, mul_neg]

theorem msHi_sub_msLo_le_abs (a b : ℝ) : msHi a b - msLo a b ≤ |a| := by
  unfold msHi msLo
  rcases le_total 0 a with ha | ha
  · have h1 : min (max (-a) 0) (max (-b) 0) ≤ 0 := (min_le_left _ _).trans
      (by rw [max_eq_right (by linarith)])
    have h2 : min (max a 0) (max b 0) ≤ a := (min_le_left _ _).trans (by rw [max_eq_left ha])
    rw [abs_of_nonneg ha]; linarith
  · have h1 : min (max (-a) 0) (max (-b) 0) ≤ -a := (min_le_left _ _).trans
      (by rw [max_eq_left (by linarith)])
    have h2 : 0 ≤ min (max a 0) (max b 0) := le_min (le_max_right _ _) (le_max_right _ _)
    have h3 : min (max a 0) (max b 0) ≤ 0 := (min_le_left _ _).trans (by rw [max_eq_right ha])
    rw [abs_of_nonpos ha]; linarith

/-- **The product of two increments of the closed indicator** is the indicator of
`[msLo a b, msHi a b)`:
`(1(w + a ≥ 0) − 1(w ≥ 0))(1(w + b ≥ 0) − 1(w ≥ 0)) = 1(msLo a b ≤ w < msHi a b)`. -/
theorem ind_incr_mul_ind_incr (w a b : ℝ) :
    ((if 0 ≤ w + a then (1 : ℝ) else 0) - if 0 ≤ w then 1 else 0) *
      ((if 0 ≤ w + b then (1 : ℝ) else 0) - if 0 ≤ w then 1 else 0) =
      if msLo a b ≤ w then (if w < msHi a b then 1 else 0) else 0 := by
  unfold msLo msHi
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.2 ha),
      max_eq_right (neg_nonpos.2 hb), min_self]
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab]; split_ifs <;> (try norm_num) <;> (try linarith)
    · rw [min_eq_right hab]; split_ifs <;> (try norm_num) <;> (try linarith)
  · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.2 ha),
      max_eq_left (neg_nonneg.2 hb), min_eq_right ha, min_eq_left (neg_nonneg.2 hb)]
    split_ifs <;> (try norm_num) <;> (try linarith)
  · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.2 ha),
      max_eq_right (neg_nonpos.2 hb), min_eq_left hb, min_eq_right (neg_nonneg.2 ha)]
    split_ifs <;> (try norm_num) <;> (try linarith)
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.2 ha),
      max_eq_left (neg_nonneg.2 hb), min_self]
    rcases le_total (-a) (-b) with hab | hab
    · rw [min_eq_left hab]; split_ifs <;> (try norm_num) <;> (try linarith)
    · rw [min_eq_right hab]; split_ifs <;> (try norm_num) <;> (try linarith)

end Covariance

/-! ### Condition CRA (iv): the covariance limit -/

section CovarianceLimit

/-- **The covariance kernel of Corollary MS** (p. 15):
`C_MS(s, t) = E[f(x₂, −⟪x₂, θ₀⟫) K(⟪x₂, s⟫, ⟪x₂, t⟫)]`, `K(a, b) = a ∧ b − a ∧ 0 − 0 ∧ b`
(`= min(|a|, |b|) 1(sgn a = sgn b)`). -/
noncomputable def msCov (P : Measure (Bool × ℝ × E)) (f : E → ℝ → ℝ) (θ0 s t : E) : ℝ :=
  ∫ z, f z.2.2 (-⟪z.2.2, θ0⟫) * twoSidedBrownianCov 1 ⟪z.2.2, s⟫ ⟪z.2.2, t⟫ ∂P

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A bounded measurable function is interval integrable. -/
theorem intervalIntegrable_of_abs_le {g : ℝ → ℝ} (hgm : Measurable g) {B : ℝ}
    (hgB : ∀ x, |g x| ≤ B) (a b : ℝ) : IntervalIntegrable g volume a b :=
  (intervalIntegrable_const (c := B)).mono_fun' hgm.aestronglyMeasurable
    (ae_of_all _ fun x => (le_of_eq (Real.norm_eq_abs _)).trans (hgB x))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Slopes of the integral at a continuity point**: `rₙ ∫_{t₀}^{t₀ + c/rₙ} g → c g(t₀)` when
`g` is bounded, measurable and continuous at `t₀`, and `rₙ → ∞`. -/
theorem tendsto_mul_intervalIntegral {g : ℝ → ℝ} {t0 : ℝ} (hg : ContinuousAt g t0)
    (hgm : Measurable g) {B : ℝ} (hgB : ∀ x, |g x| ≤ B) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (c : ℝ) :
    Tendsto (fun n => r n * ∫ x in t0..t0 + (r n)⁻¹ * c, g x) atTop (𝓝 (c * g t0)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hF : HasDerivAt (fun u => ∫ x in t0..u, g x) (g t0) t0 :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_of_abs_le hgm hgB _ _)
      hgm.stronglyMeasurable.stronglyMeasurableAtFilter hg
  have hs := hF.tendsto_slope_zero
  have hrpos : ∀ᶠ n in atTop, 0 < r n := hr.eventually_gt_atTop 0
  have hh : Tendsto (fun n => (r n)⁻¹ * c) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_inv_atTop_zero.comp hr).mul_const c
    · filter_upwards [hrpos] with n hn
      exact mul_ne_zero (inv_ne_zero hn.ne') hc
  have hlim := (hs.comp hh).const_mul c
  refine hlim.congr' ?_
  filter_upwards [hrpos] with n hn
  simp only [Function.comp_apply, intervalIntegral.integral_same, sub_zero, smul_eq_mul]
  field_simp

variable {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}

/-- **Condition CRA (iv), the covariance display** (Supplemental Material, pp. 16–17), at
`θ = θ₀` and `δₙ = 1/rₙ`:
`rₙ E[(m̃(z, θ₀ + s/rₙ) − m̃(z, θ₀))(m̃(z, θ₀ + t/rₙ) − m̃(z, θ₀))] → C_MS(s, t)`, when `x₁` has a
bounded conditional density `f(x₂, ·)`, continuous at `−⟪x₂, θ₀⟫` for almost every `x₂`, and
`E‖x₂‖ < ∞`.

Non-vacuity: the hypotheses hold for the concrete law `msVecExample`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample`), where the limit
`C_MS(s, t) = ½ ∑ⱼ K(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)` is not identically zero (`msCov_msVecExample`). -/
theorem tendsto_msCov [IsProbabilityMeasure P] (hd : HasMsCondDensity P f)
    (hfm : Measurable (Function.uncurry f)) {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t)
    (hfB : ∀ v t, f v t ≤ B) (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P) (θ0 : E)
    (hfc : ∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫)) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop)
    (s t : E) :
    Tendsto (fun n => r n * ∫ z, (msTiltCrit θ0 (θ0 + (r n)⁻¹ • s) z - msTiltCrit θ0 θ0 z) *
      (msTiltCrit θ0 (θ0 + (r n)⁻¹ • t) z - msTiltCrit θ0 θ0 z) ∂P) atTop
      (𝓝 (msCov P f θ0 s t)) := by
  have hfv : ∀ v, Measurable (f v) := fun v => hfm.comp (measurable_const.prodMk measurable_id)
  have hfvB : ∀ v x, |f v x| ≤ B := fun v x => by rw [abs_of_nonneg (hf0 v x)]; exact hfB v x
  have hB : 0 ≤ B := (hf0 0 0).trans (hfB 0 0)
  -- the interval of the product of increments, at scale `ρ`
  set lo : ℝ → E → ℝ := fun ρ v => msLo (ρ⁻¹ * ⟪v, s⟫) (ρ⁻¹ * ⟪v, t⟫) with hlo
  set hi : ℝ → E → ℝ := fun ρ v => msHi (ρ⁻¹ * ⟪v, s⟫) (ρ⁻¹ * ⟪v, t⟫) with hhi
  set T : ℝ → Set (E × ℝ) := fun ρ =>
    {p | lo ρ p.1 ≤ p.2 + ⟪p.1, θ0⟫ ∧ p.2 + ⟪p.1, θ0⟫ < hi ρ p.1} with hT
  have hloM : ∀ ρ, Measurable (lo ρ) := fun ρ => by
    simp only [hlo, msLo]
    have h1 : Measurable fun v : E => ⟪v, s⟫ := (continuous_id.inner continuous_const).measurable
    have h2 : Measurable fun v : E => ⟪v, t⟫ := (continuous_id.inner continuous_const).measurable
    exact (((measurable_const.mul h1).max measurable_const).min
      ((measurable_const.mul h2).max measurable_const)).neg
  have hhiM : ∀ ρ, Measurable (hi ρ) := fun ρ => by
    simp only [hhi, msHi]
    have h1 : Measurable fun v : E => ⟪v, s⟫ := (continuous_id.inner continuous_const).measurable
    have h2 : Measurable fun v : E => ⟪v, t⟫ := (continuous_id.inner continuous_const).measurable
    exact ((measurable_const.mul h1).neg.max measurable_const).min
      ((measurable_const.mul h2).neg.max measurable_const)
  have hTm : ∀ ρ, MeasurableSet (T ρ) := fun ρ =>
    (measurableSet_le ((hloM ρ).comp measurable_fst) (measurable_msIndexPair θ0)).inter
      (measurableSet_lt (measurable_msIndexPair θ0) ((hhiM ρ).comp measurable_fst))
  -- the conditional integral over the interval
  set G : ℝ → E → ℝ := fun ρ v =>
    ∫ x in -⟪v, θ0⟫ + lo ρ v..-⟪v, θ0⟫ + hi ρ v, f v x with hG
  have hslice : ∀ ρ v, Prod.mk v ⁻¹' T ρ = Ico (-⟪v, θ0⟫ + lo ρ v) (-⟪v, θ0⟫ + hi ρ v) := by
    intro ρ v; ext x
    simp only [hT, mem_preimage, mem_ofPred_eq, mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hlohi : ∀ ρ v, lo ρ v ≤ hi ρ v := fun ρ v =>
    (msLo_le_zero _ _).trans (msHi_nonneg _ _)
  have hL : ∀ ρ v, ∫⁻ x, (T ρ).indicator 1 (v, x) * ENNReal.ofReal (f v x) =
      ENNReal.ofReal (G ρ v) := by
    intro ρ v
    have e1 : (fun x => (T ρ).indicator 1 (v, x) * ENNReal.ofReal (f v x)) =
        (Prod.mk v ⁻¹' T ρ).indicator fun x => ENNReal.ofReal (f v x) := by
      funext x
      by_cases hx : (v, x) ∈ T ρ
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ Prod.mk v ⁻¹' T ρ from hx)]; simp
      · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ Prod.mk v ⁻¹' T ρ from hx)]
        simp
    rw [e1, lintegral_indicator (measurable_prodMk_left (hTm ρ)), hslice,
      ← ofReal_integral_eq_lintegral_ofReal, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hlohi ρ v])]
    · have : IsFiniteMeasure (volume.restrict
          (Ico (-⟪v, θ0⟫ + lo ρ v) (-⟪v, θ0⟫ + hi ρ v))) := ⟨by simp⟩
      exact Integrable.of_bound (hfv v).aestronglyMeasurable B
        (ae_of_all _ fun x => (le_of_eq (Real.norm_eq_abs _)).trans (hfvB v x))
    · exact ae_of_all _ fun x => hf0 v x
  have hGnn : ∀ ρ v, 0 ≤ G ρ v := fun ρ v =>
    intervalIntegral.integral_nonneg (by linarith [hlohi ρ v]) fun x _ => hf0 v x
  have hGm : ∀ ρ, Measurable fun z : Bool × ℝ × E => G ρ z.2.2 := by
    intro ρ
    have hmeasL : Measurable fun v : E =>
        ∫⁻ x, (T ρ).indicator 1 (v, x) * ENNReal.ofReal (f v x) :=
      Measurable.lintegral_prod_right' (f := fun p : E × ℝ =>
        (T ρ).indicator 1 p * ENNReal.ofReal (f p.1 p.2))
        ((measurable_one.indicator (hTm ρ)).mul (ENNReal.measurable_ofReal.comp hfm))
    have heq : (fun v => G ρ v) = fun v =>
        (∫⁻ x, (T ρ).indicator 1 (v, x) * ENNReal.ofReal (f v x)).toReal := by
      funext v; rw [hL ρ v, ENNReal.toReal_ofReal (hGnn ρ v)]
    rw [show (fun z : Bool × ℝ × E => G ρ z.2.2) = (fun v => G ρ v) ∘ fun z => z.2.2 from rfl,
      heq]
    exact (hmeasL.ennreal_toReal).comp (measurable_snd.comp measurable_snd)
  -- the expectation of the product is `E G(x₂)`
  have hprod : ∀ ρ, 0 < ρ → ∫ z, (msTiltCrit θ0 (θ0 + ρ⁻¹ • s) z - msTiltCrit θ0 θ0 z) *
      (msTiltCrit θ0 (θ0 + ρ⁻¹ • t) z - msTiltCrit θ0 θ0 z) ∂P = ∫ z, G ρ z.2.2 ∂P := by
    intro ρ hρ
    have hae : (fun z => (msTiltCrit θ0 (θ0 + ρ⁻¹ • s) z - msTiltCrit θ0 θ0 z) *
        (msTiltCrit θ0 (θ0 + ρ⁻¹ • t) z - msTiltCrit θ0 θ0 z)) =ᵐ[P]
        fun z => (T ρ).indicator 1 (z.2.2, z.2.1) := by
      filter_upwards [msTiltCrit_ae_eq hd hfB θ0 (θ0 + ρ⁻¹ • s),
        msTiltCrit_ae_eq hd hfB θ0 (θ0 + ρ⁻¹ • t), msTiltCrit_ae_eq hd hfB θ0 θ0]
        with z h1 h2 h3
      rw [h1, h2, h3]
      have hidx : ∀ u : E, msIndex (θ0 + ρ⁻¹ • u) z = msIndex θ0 z + ρ⁻¹ * ⟪z.2.2, u⟫ :=
        fun u => by
          simp only [msIndex, inner_add_right, inner_smul_right]; ring
      simp only [msCritVec, hidx]
      rw [← mul_sub, ← mul_sub, mul_mul_mul_comm, boolSign_mul_self, one_mul,
        ind_incr_mul_ind_incr]
      simp only [Set.indicator, hT, mem_ofPred_eq, Pi.one_apply]
      rw [ite_and]
      rfl
    rw [integral_congr_ae hae]
    have hInd : Measurable fun z : Bool × ℝ × E =>
        (T ρ).indicator (1 : E × ℝ → ℝ) (z.2.2, z.2.1) :=
      (measurable_one.indicator (hTm ρ)).comp measurable_x2x1
    have hlint : ∫⁻ z, ENNReal.ofReal ((T ρ).indicator (1 : E × ℝ → ℝ) (z.2.2, z.2.1)) ∂P =
        ∫⁻ z, ENNReal.ofReal (G ρ z.2.2) ∂P := by
      have e2 : (fun z : Bool × ℝ × E =>
          ENNReal.ofReal ((T ρ).indicator (1 : E × ℝ → ℝ) (z.2.2, z.2.1))) =
          fun z => (T ρ).indicator (1 : E × ℝ → ℝ≥0∞) (z.2.2, z.2.1) := by
        funext z
        by_cases hz : (z.2.2, z.2.1) ∈ T ρ
        · simp [indicator_of_mem hz]
        · simp [indicator_of_notMem hz]
      rw [e2, hd _ (measurable_one.indicator (hTm ρ))]
      exact lintegral_congr fun z => hL ρ z.2.2
    have h1 := integral_eq_lintegral_of_nonneg_ae (μ := P) (f := fun z : Bool × ℝ × E =>
      (T ρ).indicator (1 : E × ℝ → ℝ) (z.2.2, z.2.1)) (ae_of_all _ fun z => indicator_nonneg
        (fun _ _ => zero_le_one) _) hInd.aestronglyMeasurable
    have h2 := integral_eq_lintegral_of_nonneg_ae (μ := P) (f := fun z : Bool × ℝ × E =>
      G ρ z.2.2) (ae_of_all _ fun z => hGnn ρ z.2.2) (hGm ρ).aestronglyMeasurable
    rw [h1, h2, hlint]
  -- dominated convergence for `ρ G(x₂)`
  have hrpos : ∀ᶠ n in atTop, 0 < r n := hr.eventually_gt_atTop 0
  have hbound : ∀ ρ v, |ρ * G ρ v| ≤ B * (‖v‖ * ‖s‖) := by
    intro ρ v
    have hlen : hi ρ v - lo ρ v ≤ |ρ⁻¹| * (‖v‖ * ‖s‖) := by
      have := msHi_sub_msLo_le_abs (ρ⁻¹ * ⟪v, s⟫) (ρ⁻¹ * ⟪v, t⟫)
      rw [abs_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _))
    have hGle : |G ρ v| ≤ B * (hi ρ v - lo ρ v) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -⟪v, θ0⟫ + lo ρ v)
        (b := -⟪v, θ0⟫ + hi ρ v) (C := B) (f := f v) fun x _ => by
          rw [Real.norm_eq_abs]; exact hfvB v x
      rw [Real.norm_eq_abs] at this
      refine this.trans (le_of_eq ?_)
      rw [abs_of_nonneg (by linarith [hlohi ρ v])]; ring
    have hρρ : |ρ| * |ρ⁻¹| ≤ 1 := by
      rw [← abs_mul]
      rcases eq_or_ne ρ 0 with h | h
      · simp [h]
      · rw [mul_inv_cancel₀ h, abs_one]
    rw [abs_mul]
    calc |ρ| * |G ρ v| ≤ |ρ| * (B * (|ρ⁻¹| * (‖v‖ * ‖s‖))) :=
          mul_le_mul_of_nonneg_left (hGle.trans (mul_le_mul_of_nonneg_left hlen hB))
            (abs_nonneg _)
      _ = (|ρ| * |ρ⁻¹|) * (B * (‖v‖ * ‖s‖)) := by ring
      _ ≤ 1 * (B * (‖v‖ * ‖s‖)) := mul_le_mul_of_nonneg_right hρρ (by positivity)
      _ = B * (‖v‖ * ‖s‖) := one_mul _
  have hpoint : ∀ v : E, ContinuousAt (f v) (-⟪v, θ0⟫) → Tendsto (fun n => r n * G (r n) v)
      atTop (𝓝 (f v (-⟪v, θ0⟫) * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫)) := by
    intro v hfcv
    set t0 := -⟪v, θ0⟫
    have h1 := tendsto_mul_intervalIntegral hfcv (hfv v) (hfvB v) hr
      (msHi ⟪v, s⟫ ⟪v, t⟫)
    have h2 := tendsto_mul_intervalIntegral hfcv (hfv v) (hfvB v) hr
      (msLo ⟪v, s⟫ ⟪v, t⟫)
    have h3 := h1.sub h2
    rw [← sub_mul, msHi_sub_msLo, mul_comm] at h3
    refine h3.congr' ?_
    filter_upwards [hrpos] with n hn
    simp only [hG, hlo, hhi]
    rw [msLo_smul (inv_nonneg.2 hn.le), msHi_smul (inv_nonneg.2 hn.le), ← mul_sub,
      intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_abs_le (hfv v) (hfvB v) _ _)
        (intervalIntegrable_of_abs_le (hfv v) (hfvB v) _ _)]
  have hdom := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n z => r n * G (r n) z.2.2)
    (f := fun z => f z.2.2 (-⟪z.2.2, θ0⟫) * twoSidedBrownianCov 1 ⟪z.2.2, s⟫ ⟪z.2.2, t⟫)
    (fun z => B * (‖z.2.2‖ * ‖s‖))
    (fun n => (measurable_const.mul (hGm (r n))).aestronglyMeasurable)
    ((hx2.mul_const _).const_mul B)
    (fun n => Eventually.of_forall fun z =>
      (le_of_eq (Real.norm_eq_abs _)).trans (hbound (r n) z.2.2))
    (hfc.mono fun z hz => hpoint z.2.2 hz)
  refine hdom.congr' ?_
  filter_upwards [hrpos] with n hn
  rw [hprod (r n) hn, integral_const_mul]

end CovarianceLimit

/-! ### Ties in the sample -/

section SampleTies

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A σ-compact subset of a Hausdorff space with an opens-measurable σ-algebra is measurable. -/
theorem IsSigmaCompact.measurableSet {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : IsSigmaCompact s) :
    MeasurableSet s := by
  obtain ⟨K, hK, rfl⟩ := hs
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

/-- The `(k + 1)`-point configurations with a common tie whose `j₀`-th regressor lies in the
span of the others, as the preimage of a σ-compact set (`msTieSpanSet`). -/
def msTieSpanSet (m : ℕ) (j0 : Fin (m + 1)) : Set (Fin (m + 1) → Bool × ℝ × E) :=
  (fun y => ((fun j => (y j).2.1), (fun j => (y j).2.2))) ⁻¹'
    range fun p : E × (Fin m → ℝ) × (Fin m → E) =>
      ((fun j => -⟪Fin.insertNth (α := fun _ => E) j0 (∑ i, p.2.1 i • p.2.2 i) p.2.2 j, p.1⟫),
        Fin.insertNth (α := fun _ => E) j0 (∑ i, p.2.1 i • p.2.2 i) p.2.2)

theorem measurableSet_msTieSpanSet (m : ℕ) (j0 : Fin (m + 1)) :
    MeasurableSet (msTieSpanSet (E := E) m j0) := by
  have hc : Continuous fun p : E × (Fin m → ℝ) × (Fin m → E) =>
      ((fun j => -⟪Fin.insertNth (α := fun _ => E) j0 (∑ i, p.2.1 i • p.2.2 i) p.2.2 j, p.1⟫),
        Fin.insertNth (α := fun _ => E) j0 (∑ i, p.2.1 i • p.2.2 i) p.2.2) := by
    have h1 : Continuous fun p : E × (Fin m → ℝ) × (Fin m → E) =>
        Fin.insertNth (α := fun _ => E) j0 (∑ i, p.2.1 i • p.2.2 i) p.2.2 := by
      refine continuous_pi fun j => ?_
      refine Fin.succAboveCases j0 ?_ (fun i => ?_) j
      · simp only [Fin.insertNth_apply_same]; fun_prop
      · simp only [Fin.insertNth_apply_succAbove]; fun_prop
    refine Continuous.prodMk (continuous_pi fun j => ?_) h1
    exact ((continuous_apply j).comp h1).inner continuous_fst |>.neg
  have hR := IsSigmaCompact.measurableSet (isSigmaCompact_univ.image hc)
  rw [image_univ] at hR
  refine hR.preimage ?_
  exact (measurable_pi_iff.2 fun j => measurable_fst.comp (measurable_snd.comp
    (measurable_pi_apply j))).prodMk (measurable_pi_iff.2 fun j =>
      measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Configurations in `msTieSpanSet`**: they have a common tie, and the `j₀`-th regressor
is a combination of the others. -/
theorem exists_of_mem_msTieSpanSet {m : ℕ} {j0 : Fin (m + 1)}
    {y : Fin (m + 1) → Bool × ℝ × E} (hy : y ∈ msTieSpanSet m j0) :
    ∃ θ : E, ∃ c : Fin m → ℝ, (∀ j, msIndex θ (y j) = 0) ∧
      (y j0).2.2 = ∑ i, c i • (y (j0.succAbove i)).2.2 := by
  obtain ⟨⟨θ, c, u⟩, hp⟩ := hy
  simp only [Prod.mk.injEq] at hp
  obtain ⟨h1, h2⟩ := hp
  have hx2 : ∀ j, (y j).2.2 = Fin.insertNth (α := fun _ => E) j0 (∑ i, c i • u i) u j :=
    fun j => (congrFun h2 j).symm
  have hu : ∀ i, (y (j0.succAbove i)).2.2 = u i := fun i => by
    rw [hx2, Fin.insertNth_apply_succAbove]
  refine ⟨θ, c, fun j => ?_, ?_⟩
  · have := congrFun h1 j
    rw [msIndex, ← this, hx2]; ring
  · rw [hx2, Fin.insertNth_apply_same]
    exact Finset.sum_congr rfl fun i _ => by rw [hu]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Every common tie of `dim E + 1` points lies in some `msTieSpanSet`**: the regressors are
linearly dependent, so one of them is a combination of the others. -/
theorem mem_iUnion_msTieSpanSet {y : Fin (Module.finrank ℝ E + 1) → Bool × ℝ × E} {θ : E}
    (hθ : ∀ j, msIndex θ (y j) = 0) : y ∈ ⋃ j0, msTieSpanSet (Module.finrank ℝ E) j0 := by
  have hdep : ¬ LinearIndependent ℝ fun j => (y j).2.2 := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  rw [linearIndependent_iff_notMem_span] at hdep
  push Not at hdep
  obtain ⟨j0, hj0⟩ := hdep
  have himg : (fun j => (y j).2.2) '' (univ \ {j0}) =
      range fun i : Fin (Module.finrank ℝ E) => (y (j0.succAbove i)).2.2 := by
    ext v
    simp only [mem_image, Set.mem_sdiff, mem_univ, mem_singleton_iff, true_and, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, Fin.succAbove_ne j0 i, rfl⟩
  rw [himg, Submodule.mem_span_range_iff_exists_fun] at hj0
  obtain ⟨c, hc⟩ := hj0
  refine mem_iUnion.2 ⟨j0, ⟨θ, c, fun i => (y (j0.succAbove i)).2.2⟩, ?_⟩
  have hv : Fin.insertNth (α := fun _ => E) j0 (∑ i, c i • (y (j0.succAbove i)).2.2)
      (fun i => (y (j0.succAbove i)).2.2) = fun j => (y j).2.2 := by
    funext j
    refine Fin.succAboveCases j0 ?_ (fun i => ?_) j
    · rw [Fin.insertNth_apply_same, hc]
    · rw [Fin.insertNth_apply_succAbove]
  simp only [Prod.mk.injEq]
  refine ⟨funext fun j => ?_, hv⟩
  rw [hv]
  have := hθ j
  rw [msIndex] at this
  linarith

variable {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}

/-- **A common tie of `dim E + 1` observations has probability zero**, when ties are null. -/
theorem measure_msTieSpanSet_eq_zero [IsProbabilityMeasure P]
    (hnull : ∀ θ : E, P {z | msIndex θ z = 0} = 0) (j0 : Fin (Module.finrank ℝ E + 1)) :
    Measure.pi (fun _ : Fin (Module.finrank ℝ E + 1) => P)
      (msTieSpanSet (Module.finrank ℝ E) j0) = 0 := by
  classical
  have hA := measurableSet_msTieSpanSet (E := E) (Module.finrank ℝ E) j0
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (Module.finrank ℝ E + 1) =>
    Bool × ℝ × E) j0
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (Module.finrank ℝ E + 1) => P) j0
  set A' := e.symm ⁻¹' msTieSpanSet (E := E) (Module.finrank ℝ E) j0
  have hA' : MeasurableSet A' := e.symm.measurable hA
  have hAA : msTieSpanSet (E := E) (Module.finrank ℝ E) j0 = e ⁻¹' A' := by
    ext y; simp [A']
  have hes : ∀ z w, e.symm (z, w) = Fin.insertNth (α := fun _ => Bool × ℝ × E) j0 z w :=
    fun z w => rfl
  rw [hAA, hmp.measure_preimage hA'.nullMeasurableSet, Measure.prod_apply_symm hA']
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun w => ?_)
  simp only [Pi.zero_apply]
  by_cases hne : ((fun z => (z, w)) ⁻¹' A').Nonempty
  · obtain ⟨z0, hz0⟩ := hne
    obtain ⟨θs, -, hθs, -⟩ := exists_of_mem_msTieSpanSet
      (show e.symm (z0, w) ∈ msTieSpanSet (Module.finrank ℝ E) j0 from hz0)
    have hw : ∀ i, msIndex θs (w i) = 0 := fun i => by
      have := hθs (j0.succAbove i)
      rwa [hes, Fin.insertNth_apply_succAbove] at this
    refine measure_mono_null (fun z hz => ?_) (hnull θs)
    obtain ⟨θ, c, hθ, hspan⟩ := exists_of_mem_msTieSpanSet
      (show e.symm (z, w) ∈ msTieSpanSet (Module.finrank ℝ E) j0 from hz)
    have hz0' : msIndex θ z = 0 := by
      have := hθ j0
      rwa [hes, Fin.insertNth_apply_same] at this
    have hwθ : ∀ i, msIndex θ (w i) = 0 := fun i => by
      have := hθ (j0.succAbove i)
      rwa [hes, Fin.insertNth_apply_succAbove] at this
    have hspan' : z.2.2 = ∑ i, c i • (w i).2.2 := by
      simp only [hes, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hspan
      exact hspan
    show msIndex θs z = 0
    have key : msIndex θs z = ⟪z.2.2, θs - θ⟫ := by
      rw [msIndex_eq_add θ θs, hz0', zero_add]
    rw [key, hspan', sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_smul_left, inner_sub_right]
    have h1 := hw i
    have h2 := hwθ i
    rw [msIndex] at h1 h2
    simp only [conj_trivial]
    rw [show ⟪(w i).2.2, θs⟫ - ⟪(w i).2.2, θ⟫ = 0 by linarith, mul_zero]
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty]

/-- The samples in which some `θ` is a tie for more than `dim E` observations. -/
def msManyTies (n : ℕ) : Set (Fin n → Bool × ℝ × E) :=
  {x | ∃ θ : E, Module.finrank ℝ E + 1 ≤ (Finset.univ.filter fun i => msIndex θ (x i) = 0).card}

/-- **General position of the sample**: if ties are null, then almost surely no `θ` is a tie
for more than `dim E` observations. -/
theorem measure_msManyTies [IsProbabilityMeasure P]
    (hnull : ∀ θ : E, P {z | msIndex θ z = 0} = 0) (n : ℕ) :
    Measure.pi (fun _ : Fin n => P) (msManyTies n) = 0 := by
  classical
  set m := Module.finrank ℝ E
  have hsub : msManyTies (E := E) n ⊆ ⋃ ι : Fin (m + 1) ↪ Fin n,
      (fun x : Fin n → Bool × ℝ × E => fun j => x (ι j)) ⁻¹' ⋃ j0, msTieSpanSet m j0 := by
    rintro x ⟨θ, hθ⟩
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hθ
    set ι : Fin (m + 1) ↪ Fin n := (t.orderEmbOfFin htc).toEmbedding
    refine mem_iUnion.2 ⟨ι, mem_iUnion_msTieSpanSet (θ := θ) fun j => ?_⟩
    have hmem : ι j ∈ t := t.orderEmbOfFin_mem htc j
    exact (Finset.mem_filter.1 (hts hmem)).2
  refine measure_mono_null hsub (measure_iUnion_null fun ι => ?_)
  have hmeasι : Measurable fun x : Fin n → Bool × ℝ × E => fun j => x (ι j) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hind : iIndepFun (fun j (x : Fin n → Bool × ℝ × E) => x (ι j))
      (Measure.pi fun _ : Fin n => P) :=
    (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)).precomp ι.injective
  have hmap : (Measure.pi fun _ : Fin n => P).map (fun x j => x (ι j)) =
      Measure.pi fun _ : Fin (m + 1) => P := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j => (measurable_pi_apply (ι j)).aemeasurable)).1
      hind]
    congr 1
    funext j
    exact (measurePreserving_eval _ (ι j)).map_eq
  have hU : MeasurableSet (⋃ j0, msTieSpanSet (E := E) m j0) :=
    MeasurableSet.iUnion fun j0 => measurableSet_msTieSpanSet m j0
  rw [← Measure.map_apply hmeasι hU, hmap]
  exact measure_iUnion_null fun j0 => measure_msTieSpanSet_eq_zero hnull j0

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The two sample criteria are close outside `msManyTies`**:
`|n⁻¹∑ᵢ m̃(zᵢ, θ) − n⁻¹∑ᵢ m_MS(zᵢ, θ)| ≤ dim E / n` for every `θ`. -/
theorem abs_sampleMean_msTiltCrit_sub_le {n : ℕ} {x : Fin n → Bool × ℝ × E}
    (hx : x ∉ msManyTies n) (θ0 θ : E) :
    |(n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 θ (x i) - (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)| ≤
      (Module.finrank ℝ E : ℝ) / n := by
  classical
  have hcard : (Finset.univ.filter fun i => msIndex θ (x i) = 0).card ≤ Module.finrank ℝ E := by
    by_contra h
    exact hx ⟨θ, by omega⟩
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |msTiltCrit θ0 θ (x i) - msCritVec θ (x i)|
      ≤ ∑ i, (if msIndex θ (x i) = 0 then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : msIndex θ (x i) = 0
        · rw [ite_eq_left hi]
          rcases msTiltInd_eq_zero_or_one θ0 θ (x i) with h | h <;>
            simp only [msTiltCrit, msCritVec, h, hi, le_refl, ite_true] <;>
            (cases (x i).1 <;> simp [boolSign])
        · rw [msTiltCrit_eq_msCritVec hi, sub_self, abs_zero, ite_eq_right hi]
    _ = ((Finset.univ.filter fun i => msIndex θ (x i) = 0).card : ℝ) := by
        rw [Finset.sum_boole]
    _ ≤ Module.finrank ℝ E := by exact_mod_cast hcard

/-- `2k/n ≤ (ε/2)/(n^{1/3})²` for all large `n`. -/
private theorem eventually_two_mul_div_le (k : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 * k / (n : ℝ) ≤ ε / 2 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hr.eventually_ge_atTop (4 * |k| / ε + 1), eventually_gt_atTop 0] with n hn hn0
  set r := (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0' _
  have hr3 : r ^ 3 = n := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hεr : 4 * |k| ≤ ε * r := by
    have : 4 * |k| / ε ≤ r := by linarith
    have h := (div_le_iff₀ hε).1 this
    linarith
  rw [← hr3, div_le_div_iff₀ (by positivity) (by positivity)]
  have hk : k ≤ |k| := le_abs_self k
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.2 hεr), sq_nonneg r, abs_nonneg k]

/-- **Near maximizers of the paper's criterion are near maximizers of the tilted criterion**:
if ties are null and `θ̂ₙ` maximizes `M̂ₙ` (the paper's criterion) up to `o_P(rₙ⁻²)`,
`rₙ = n^{1/3}`, so it does for `n⁻¹∑ᵢ m̃(zᵢ, θ)`, since the two differ by at most `dim E / n`
outside the null event `msManyTies` (`measure_msManyTies`).

Non-vacuity: exact maximizers satisfy `hnear` for every law (`tendsto_near_msVecEstimator`), and
ties are null under a conditional density (`measure_msIndex_eq_zero`). -/
theorem tendsto_near_msTilt_of_msCritVec [IsProbabilityMeasure P]
    (hnull : ∀ θ : E, P {z | msIndex θ z = 0} = 0) (θ0 : E) {Θ : Set E}
    {θhat : ∀ n, (Fin n → Bool × ℝ × E) → E}
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCritVec (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 θ (x i)}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hnear (ε / 2) (by linarith)) (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_two_mul_div_le (Module.finrank ℝ E : ℝ) ε hε] with n hn
  set r := (n : ℝ) ^ (1 / 3 : ℝ)
  refine (measure_mono (t := {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, msCritVec (θhat n x) (x i) +
      ε / 2 / r ^ 2 < (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)} ∪ msManyTies n) ?_).trans
    ((measure_union_le _ _).trans ?_)
  · rintro x ⟨θ, hθ, hlt⟩
    by_cases hx : x ∈ msManyTies n
    · right; exact hx
    · left
      refine ⟨θ, hθ, ?_⟩
      have h1 := abs_le.1 (abs_sampleMean_msTiltCrit_sub_le hx θ0 (θhat n x))
      have h2 := abs_le.1 (abs_sampleMean_msTiltCrit_sub_le hx θ0 θ)
      have h4 : ε / r ^ 2 = ε / 2 / r ^ 2 + ε / 2 / r ^ 2 := by ring
      have h5 : 2 * (Module.finrank ℝ E : ℝ) / n = (Module.finrank ℝ E : ℝ) / n +
          (Module.finrank ℝ E : ℝ) / n := by ring
      linarith
  · rw [measure_msManyTies hnull n, add_zero]

end SampleTies

end CubeRoot

end EmpiricalProcess
