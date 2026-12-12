/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootWeightedIndexCrit

/-!
# Cattaneo, Jansson and Nagasawa (2020), Sections 4.1–4.3: population quantities of the weighted
single-index criteria

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Sections 4.1–4.3, and its Supplemental
Material, Sections A.2–A.4 (Corollaries MS, PMS, CMS and their proofs, pp. 14–24).

For data `z` in a measurable space `Z`, regressors `x₁ : Z → ℝ`, `x₂ : Z → E` and a weight
`w : Z → ℝ` with `|w| ≤ W`, the criterion is `m(z, θ) = w(z) 1(x₁ + ⟪x₂, θ⟫ ≥ 0)`
(`indexCrit`) and its tilted version `m̃ = indexTiltCrit` of
`EmpiricalProcess.Literature.CubeRootWeightedIndexCrit`. The law of the data enters through two
conditional densities:

* the conditional density `f(x₂, ·)` of `x₁` given `x₂`, as `HasMsCondDensity` for the law of
  `(true, x₁, x₂)` (`P.map (indexPt x₁ x₂)`), bounded by `B`;
* the **weighted conditional density** `ψ(v, t) = E[w² | x₁ = t, x₂ = v] f(v, t)`
  (`HasIndexWeightDensity`): `E[w² g(x₂, x₁)] = E ∫ g(x₂, t) ψ(x₂, t) dt` for measurable
  `g ≥ 0`, bounded by `B_ψ`.

For maximum score `w² = 1` and `ψ = f`; for panel maximum score
`ψ(x₂, −⟪x₂, θ₀⟫) = E[y² | x₁, x₂] f_{x₁|x₂}(x₁ | x₂)` at `x₁ = −⟪x₂, θ₀⟫`, the function `ψ_PMS`
of the Supplemental Material (p. 21).

## Main declarations

* `HasIndexWeightDensity`, `indexCov`: the covariance kernel
  `C(s, t) = E[ψ(x₂, −⟪x₂, θ₀⟫) K(⟪x₂, s⟫, ⟪x₂, t⟫)]`, `K(a, b) = a ∧ b − a ∧ 0 − 0 ∧ b`
  `= min(|a|, |b|) 1(sgn a = sgn b)`, the form of `C_MS`, `C_PMS` (pp. 15, 21).
* `measure_index_eq_zero`: ties are null.
* `integral_indexTiltCrit_eq`: `E m̃(z, θ) = E m(z, θ)`.
* `integral_indexEnv_sq_le`: `E(|w| d̄^δ)² ≤ 2W²Bδ E‖x₂‖` (Condition CRA (iii)).
* `integral_abs_indexTiltCrit_sub_le`, `continuous_integral_indexCrit`: the Lipschitz bound of
  Condition CRA (v) and continuity of the population criterion.
* `tendsto_indexCov_of_tendsto`, `tendsto_indexCov`, `locallyUniformCovariance_indexTilt`:
  Condition CRA (iv) at `θ₀` and locally uniformly in `θ` (`qₙ = 1`).

## Deviations

The paper's Conditions MS, PMS (ii) ask for an everywhere positive conditional density with a
continuously differentiable conditional distribution function, and `E‖x₂‖² < ∞`; here only
bounded densities `f`, `ψ`, continuity of `ψ(x₂, ·)` at `−⟪x₂, θ₀⟫` for almost every `x₂` (for
the covariance), and `E‖x₂‖ < ∞` are used. Condition PMS (i) (continuity of `E[y² | x₁, x₂]` in
`x₁`) is replaced by the continuity of `ψ(x₂, ·)` at the index, which it implies together with the
continuity of the density.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {Z : Type*} [MeasurableSpace Z] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### The densities -/

section Density

/-- **The weighted conditional density** `ψ(v, t) = E[w² | x₁ = t, x₂ = v] f_{x₁|x₂}(t | v)`:
for every measurable `g ≥ 0` on `E × ℝ`, `E[w² g(x₂, x₁)] = E ∫ g(x₂, t) ψ(x₂, t) dt`. -/
def HasIndexWeightDensity (P : Measure Z) (w x1 : Z → ℝ) (x2 : Z → E) (ψ : E → ℝ → ℝ) :
    Prop :=
  ∀ g : E × ℝ → ℝ≥0∞, Measurable g →
    ∫⁻ z, ENNReal.ofReal (w z ^ 2) * g (x2 z, x1 z) ∂P =
      ∫⁻ z, ∫⁻ t, g (x2 z, t) * ENNReal.ofReal (ψ (x2 z) t) ∂volume ∂P

/-- **The covariance kernel** `C(s, t) = E[ψ(x₂, −⟪x₂, θ₀⟫) K(⟪x₂, s⟫, ⟪x₂, t⟫)]` with the
two-sided Brownian kernel `K(a, b) = a ∧ b − a ∧ 0 − 0 ∧ b`. -/
noncomputable def indexCov (P : Measure Z) (x2 : Z → E) (ψ : E → ℝ → ℝ) (θ0 s t : E) : ℝ :=
  ∫ z, ψ (x2 z) (-⟪x2 z, θ0⟫) * twoSidedBrownianCov 1 ⟪x2 z, s⟫ ⟪x2 z, t⟫ ∂P

variable {P : Measure Z} {x1 : Z → ℝ} {x2 : Z → E} {f : E → ℝ → ℝ}

omit [FiniteDimensional ℝ E] in
/-- **Ties are null**: `P(x₁ + ⟪x₂, θ⟫ = 0) = 0`. -/
theorem measure_index_eq_zero (hx1 : Measurable x1) (hx2 : Measurable x2)
    (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ} (hfB : ∀ v t, f v t ≤ B)
    (θ : E) : P {z | x1 z + ⟪x2 z, θ⟫ = 0} = 0 := by
  have h := measure_msIndex_eq_zero hd hfB θ
  rwa [Measure.map_apply (measurable_indexPt hx1 hx2)
    (measurableSet_eq_fun (measurable_msIndex θ) measurable_const)] at h

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integral_map_indexPt (hx1 : Measurable x1) (hx2 : Measurable x2)
    {g : Bool × ℝ × E → ℝ} (hg : Measurable g) :
    ∫ p, g p ∂(P.map (indexPt x1 x2)) = ∫ z, g (indexPt x1 x2 z) ∂P :=
  integral_map (measurable_indexPt hx1 hx2).aemeasurable hg.aestronglyMeasurable

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_norm_map_indexPt (hx1 : Measurable x1) (hx2 : Measurable x2)
    (hx2i : Integrable (fun z => ‖x2 z‖) P) :
    Integrable (fun p : Bool × ℝ × E => ‖p.2.2‖) (P.map (indexPt x1 x2)) :=
  (integrable_map_measure ((measurable_snd.comp measurable_snd).norm.aestronglyMeasurable)
    (measurable_indexPt hx1 hx2).aemeasurable).2 hx2i

end Density

/-! ### Population quantities of Condition CRA -/

section Population

variable {P : Measure Z} {w x1 : Z → ℝ} {x2 : Z → E} {f : E → ℝ → ℝ}

theorem integrable_indexTiltCrit [IsFiniteMeasure P] (hw : Measurable w) (hx1 : Measurable x1)
    (hx2 : Measurable x2) {W : ℝ} (hW : ∀ z, |w z| ≤ W) (θ0 θ : E) :
    Integrable (indexTiltCrit w x1 x2 θ0 θ) P :=
  Integrable.of_bound (measurable_indexTiltCrit hw hx1 hx2 θ0 θ).aestronglyMeasurable W
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact (abs_indexTiltCrit_le w x1 x2 θ0 θ z).trans (hW z))

omit [FiniteDimensional ℝ E] in
theorem integrable_indexCrit [IsFiniteMeasure P] (hw : Measurable w) (hx1 : Measurable x1)
    (hx2 : Measurable x2) {W : ℝ} (hW : ∀ z, |w z| ≤ W) (θ : E) :
    Integrable (indexCrit w x1 x2 θ) P :=
  Integrable.of_bound (measurable_indexCrit hw hx1 hx2 θ).aestronglyMeasurable W
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact (abs_indexCrit_le w x1 x2 θ z).trans (hW z))

/-- Off a null set the two criteria agree. -/
theorem indexTiltCrit_ae_eq (hx1 : Measurable x1) (hx2 : Measurable x2)
    (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ} (hfB : ∀ v t, f v t ≤ B)
    (θ0 θ : E) : indexTiltCrit w x1 x2 θ0 θ =ᵐ[P] indexCrit w x1 x2 θ := by
  refine measure_mono_null (fun z hz => ?_) (measure_index_eq_zero hx1 hx2 hd hfB θ)
  by_contra h
  exact hz (indexTiltCrit_eq_indexCrit h)

/-- **The population criterion**: `E m̃(z, θ) = E m(z, θ)`. -/
theorem integral_indexTiltCrit_eq (hx1 : Measurable x1) (hx2 : Measurable x2)
    (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ} (hfB : ∀ v t, f v t ≤ B)
    (θ0 θ : E) : ∫ z, indexTiltCrit w x1 x2 θ0 θ z ∂P = ∫ z, indexCrit w x1 x2 θ z ∂P :=
  integral_congr_ae (indexTiltCrit_ae_eq hx1 hx2 hd hfB θ0 θ)

omit [FiniteDimensional ℝ E] in
/-- **Condition CRA (iii), the moment bound**: `E(|w| d̄^δ)² ≤ 2W²Bδ E‖x₂‖`. -/
theorem integral_indexEnv_sq_le [IsProbabilityMeasure P] (hx1 : Measurable x1)
    (hx2 : Measurable x2) {W : ℝ} (hW : ∀ z, |w z| ≤ W)
    (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ}
    (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2i : Integrable (fun z => ‖x2 z‖) P) (θ0 : E) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ z, indexEnv w x1 x2 θ0 δ z ^ 2 ∂P ≤ W ^ 2 * (2 * B * δ * ∫ z, ‖x2 z‖ ∂P) := by
  have hpm := measurable_indexPt hx1 hx2
  have hmE : Measurable fun z => msEnv θ0 δ (indexPt x1 x2 z) := (measurable_msEnv θ0 δ).comp hpm
  have h1 : ∫ z, indexEnv w x1 x2 θ0 δ z ^ 2 ∂P ≤
      ∫ z, W ^ 2 * msEnv θ0 δ (indexPt x1 x2 z) ^ 2 ∂P := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
      ((integrable_const (W ^ 2)).mono' ((hmE.pow_const 2).const_mul _).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)) (Eventually.of_forall fun z => ?_)
    · rw [msEnv_sq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg W),
        abs_of_nonneg (msEnv_nonneg _ _ _)]
      exact mul_le_of_le_one_right (sq_nonneg W) (msEnv_le_one _ _ _)
    · dsimp only; rw [msEnv_sq]; exact indexEnv_sq_le w x1 x2 θ0 δ hW z
  have h2 : ∫ z, msEnv θ0 δ (indexPt x1 x2 z) ^ 2 ∂P =
      ∫ p, msEnv θ0 δ p ^ 2 ∂(P.map (indexPt x1 x2)) :=
    (integral_map_indexPt hx1 hx2 ((measurable_msEnv θ0 δ).pow_const 2)).symm
  have h3 := integral_msEnv_sq_le hd hf0 hfB (integrable_norm_map_indexPt hx1 hx2 hx2i) θ0 hδ
  have h4 : ∫ p, ‖p.2.2‖ ∂(P.map (indexPt x1 x2)) = ∫ z, ‖x2 z‖ ∂P :=
    integral_map_indexPt hx1 hx2 (measurable_snd.comp measurable_snd).norm
  rw [integral_const_mul, h2] at h1
  rw [h4] at h3
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg W))

/-- **Condition CRA (v), the `L₁`-Lipschitz bound**:
`E|m̃(z, θ) − m̃(z, θ')| ≤ W · 2B E‖x₂‖ ‖θ − θ'‖`. -/
theorem integral_abs_indexTiltCrit_sub_le [IsProbabilityMeasure P] (hx1 : Measurable x1)
    (hx2 : Measurable x2) {W : ℝ} (hW : ∀ z, |w z| ≤ W)
    (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ}
    (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2i : Integrable (fun z => ‖x2 z‖) P) (θ0 θ θ' : E) :
    ∫ z, |indexTiltCrit w x1 x2 θ0 θ z - indexTiltCrit w x1 x2 θ0 θ' z| ∂P ≤
      (W * (2 * B * ∫ z, ‖x2 z‖ ∂P)) * ‖θ - θ'‖ := by
  have hpm := measurable_indexPt hx1 hx2
  have hm : Measurable fun z => |msTiltCrit θ0 θ (indexPt x1 x2 z) -
      msTiltCrit θ0 θ' (indexPt x1 x2 z)| :=
    continuous_abs.measurable.comp
      (((measurable_msTiltCrit θ0 θ).comp hpm).sub ((measurable_msTiltCrit θ0 θ').comp hpm))
  have h1 : ∫ z, |indexTiltCrit w x1 x2 θ0 θ z - indexTiltCrit w x1 x2 θ0 θ' z| ∂P ≤
      ∫ z, W * |msTiltCrit θ0 θ (indexPt x1 x2 z) - msTiltCrit θ0 θ' (indexPt x1 x2 z)| ∂P := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
      ((integrable_const (W * 2)).mono' (hm.const_mul _).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)) (Eventually.of_forall fun z => ?_)
    · have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW z)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hW0, abs_abs]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hW0
      linarith [abs_msTiltCrit_le_one θ0 θ (indexPt x1 x2 z),
        abs_msTiltCrit_le_one θ0 θ' (indexPt x1 x2 z)]
    · dsimp only
      rw [indexTiltCrit_eq_mul_msTiltCrit, indexTiltCrit_eq_mul_msTiltCrit, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hW z) (abs_nonneg _)
  have h2 : ∫ z, |msTiltCrit θ0 θ (indexPt x1 x2 z) - msTiltCrit θ0 θ' (indexPt x1 x2 z)| ∂P =
      ∫ p, |msTiltCrit θ0 θ p - msTiltCrit θ0 θ' p| ∂(P.map (indexPt x1 x2)) :=
    (integral_map_indexPt hx1 hx2
      (continuous_abs.measurable.comp
        ((measurable_msTiltCrit θ0 θ).sub (measurable_msTiltCrit θ0 θ')))).symm
  have h3 := integral_abs_msTiltCrit_sub_le hd hf0 hfB
    (integrable_norm_map_indexPt hx1 hx2 hx2i) θ0 θ θ'
  have h4 : ∫ p, ‖p.2.2‖ ∂(P.map (indexPt x1 x2)) = ∫ z, ‖x2 z‖ ∂P :=
    integral_map_indexPt hx1 hx2 (measurable_snd.comp measurable_snd).norm
  rw [integral_const_mul, h2] at h1
  rw [h4] at h3
  obtain ⟨z0⟩ : Nonempty Z := nonempty_of_isProbabilityMeasure P
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW z0)
  calc _ ≤ _ := h1
    _ ≤ W * ((2 * B * ∫ z, ‖x2 z‖ ∂P) * ‖θ - θ'‖) := mul_le_mul_of_nonneg_left h3 hW0
    _ = _ := by ring

/-- **The population criterion is Lipschitz**, with constant `W · 2B E‖x₂‖`, hence
continuous. -/
theorem continuous_integral_indexCrit [IsProbabilityMeasure P] (hw : Measurable w)
    (hx1 : Measurable x1) (hx2 : Measurable x2) {W : ℝ} (hW : ∀ z, |w z| ≤ W)
    (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ}
    (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2i : Integrable (fun z => ‖x2 z‖) P) :
    Continuous fun θ => ∫ z, indexCrit w x1 x2 θ z ∂P := by
  obtain ⟨z0⟩ : Nonempty Z := nonempty_of_isProbabilityMeasure P
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW z0)
  have hB : 0 ≤ B := (hf0 0 0).trans (hfB 0 0)
  have hEx : 0 ≤ ∫ z, ‖x2 z‖ ∂P := integral_nonneg fun z => norm_nonneg _
  set L := W * (2 * B * ∫ z, ‖x2 z‖ ∂P)
  have hL : 0 ≤ L := by positivity
  have hlip : ∀ θ θ', |∫ z, indexCrit w x1 x2 θ z ∂P - ∫ z, indexCrit w x1 x2 θ' z ∂P| ≤
      L * ‖θ - θ'‖ := fun θ θ' => by
    rw [← integral_indexTiltCrit_eq hx1 hx2 hd hfB θ θ,
      ← integral_indexTiltCrit_eq hx1 hx2 hd hfB θ θ',
      ← integral_sub (integrable_indexTiltCrit hw hx1 hx2 hW θ θ)
        (integrable_indexTiltCrit hw hx1 hx2 hW θ θ')]
    exact abs_integral_le_integral_abs.trans
      (integral_abs_indexTiltCrit_sub_le hx1 hx2 hW hd hf0 hfB hx2i θ θ θ')
  refine Metric.continuous_iff.2 fun θ ε hε => ⟨ε / (L + 1), by positivity, fun θ' hθ' => ?_⟩
  rw [Real.dist_eq]
  refine (hlip θ' θ).trans_lt ?_
  rw [dist_eq_norm] at hθ'
  calc L * ‖θ' - θ‖ ≤ (L + 1) * ‖θ' - θ‖ := by nlinarith [norm_nonneg (θ' - θ)]
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hθ' (by linarith)
    _ = ε := by field_simp

end Population
/-! ### Condition CRA (iv): the covariance limit -/

section CovarianceLimit

variable {P : Measure Z} {w x1 : Z → ℝ} {x2 : Z → E} {f ψ : E → ℝ → ℝ}

/-- **The covariance display of Condition CRA (iv) along a sequence of base points**: if
`‖θₙ − θ₀‖ ≤ δₙ`, `δₙ > 0` and `δₙ → 0`, then
`δₙ⁻¹ E[(m̃(z, θₙ + δₙs) − m̃(z, θₙ))(m̃(z, θₙ + δₙt) − m̃(z, θₙ))] → C(s, t)` (`indexCov`), when
`x₁` has a bounded conditional density given `x₂`, the weighted conditional density `ψ` is
bounded and `ψ(x₂, ·)` is continuous at `−⟪x₂, θ₀⟫` for almost every `x₂`, and `E‖x₂‖ < ∞`.
This is the computation of the Supplemental Material, pp. 16–17 (maximum score) and p. 21
(panel maximum score: "proceeding as in the proof of Corollary MS"). The weight `w` need not be
bounded. -/
theorem tendsto_indexCov_of_tendsto [IsProbabilityMeasure P] (hw : Measurable w)
    (hx1 : Measurable x1) (hx2 : Measurable x2)
    (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ} (hfB : ∀ v t, f v t ≤ B)
    (hψ : HasIndexWeightDensity P w x1 x2 ψ) (hψm : Measurable (Function.uncurry ψ))
    {Bψ : ℝ} (hψ0 : ∀ v t, 0 ≤ ψ v t) (hψB : ∀ v t, ψ v t ≤ Bψ)
    (hx2i : Integrable (fun z => ‖x2 z‖) P) (θ0 : E)
    (hψc : ∀ᵐ z ∂P, ContinuousAt (ψ (x2 z)) (-⟪x2 z, θ0⟫)) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδpos : ∀ᶠ n in atTop, 0 < δ n) {θn : ℕ → E}
    (hθn : ∀ᶠ n in atTop, ‖θn n - θ0‖ ≤ δ n) (s t : E) :
    Tendsto (fun n => (δ n)⁻¹ * ∫ z, (indexTiltCrit w x1 x2 θ0 (θn n + δ n • s) z -
      indexTiltCrit w x1 x2 θ0 (θn n) z) * (indexTiltCrit w x1 x2 θ0 (θn n + δ n • t) z -
        indexTiltCrit w x1 x2 θ0 (θn n) z) ∂P) atTop (𝓝 (indexCov P x2 ψ θ0 s t)) := by
  have hfv : ∀ v, Measurable (ψ v) := fun v => hψm.comp (measurable_const.prodMk measurable_id)
  have hfvB : ∀ v x, |ψ v x| ≤ Bψ := fun v x => by
    rw [abs_of_nonneg (hψ0 v x)]; exact hψB v x
  have hB : 0 ≤ Bψ := (hψ0 0 0).trans (hψB 0 0)
  -- the interval of the product of increments, at scale `ρ` and base point `θ`
  set lo : ℝ → E → ℝ := fun ρ v => msLo (ρ * ⟪v, s⟫) (ρ * ⟪v, t⟫) with hlo
  set hi : ℝ → E → ℝ := fun ρ v => msHi (ρ * ⟪v, s⟫) (ρ * ⟪v, t⟫) with hhi
  set T : ℝ → E → Set (E × ℝ) := fun ρ θ =>
    {p | lo ρ p.1 ≤ p.2 + ⟪p.1, θ⟫ ∧ p.2 + ⟪p.1, θ⟫ < hi ρ p.1} with hT
  have h1m : Measurable fun v : E => ⟪v, s⟫ := (continuous_id.inner continuous_const).measurable
  have h2m : Measurable fun v : E => ⟪v, t⟫ := (continuous_id.inner continuous_const).measurable
  have hloM : ∀ ρ, Measurable (lo ρ) := fun ρ => by
    simp only [hlo, msLo]
    exact (((measurable_const.mul h1m).max measurable_const).min
      ((measurable_const.mul h2m).max measurable_const)).neg
  have hhiM : ∀ ρ, Measurable (hi ρ) := fun ρ => by
    simp only [hhi, msHi]
    exact ((measurable_const.mul h1m).neg.max measurable_const).min
      ((measurable_const.mul h2m).neg.max measurable_const)
  have hTm : ∀ ρ θ, MeasurableSet (T ρ θ) := fun ρ θ =>
    (measurableSet_le ((hloM ρ).comp measurable_fst) (measurable_msIndexPair θ)).inter
      (measurableSet_lt (measurable_msIndexPair θ) ((hhiM ρ).comp measurable_fst))
  -- the conditional integral over the interval
  set G : ℝ → E → E → ℝ := fun ρ θ v =>
    ∫ x in -⟪v, θ⟫ + lo ρ v..-⟪v, θ⟫ + hi ρ v, ψ v x with hG
  have hslice : ∀ ρ θ v, Prod.mk v ⁻¹' T ρ θ =
      Ico (-⟪v, θ⟫ + lo ρ v) (-⟪v, θ⟫ + hi ρ v) := by
    intro ρ θ v; ext x
    simp only [hT, mem_preimage, mem_ofPred_eq, mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hlohi : ∀ ρ v, lo ρ v ≤ hi ρ v := fun ρ v =>
    (msLo_le_zero _ _).trans (msHi_nonneg _ _)
  have hL : ∀ ρ θ v, ∫⁻ x, (T ρ θ).indicator 1 (v, x) * ENNReal.ofReal (ψ v x) =
      ENNReal.ofReal (G ρ θ v) := by
    intro ρ θ v
    have e1 : (fun x => (T ρ θ).indicator 1 (v, x) * ENNReal.ofReal (ψ v x)) =
        (Prod.mk v ⁻¹' T ρ θ).indicator fun x => ENNReal.ofReal (ψ v x) := by
      funext x
      by_cases hx : (v, x) ∈ T ρ θ
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ Prod.mk v ⁻¹' T ρ θ from hx)]
        simp
      · rw [indicator_of_notMem hx,
          indicator_of_notMem (show x ∉ Prod.mk v ⁻¹' T ρ θ from hx)]
        simp
    rw [e1, lintegral_indicator (measurable_prodMk_left (hTm ρ θ)), hslice,
      ← ofReal_integral_eq_lintegral_ofReal, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hlohi ρ v])]
    · have : IsFiniteMeasure (volume.restrict
          (Ico (-⟪v, θ⟫ + lo ρ v) (-⟪v, θ⟫ + hi ρ v))) := ⟨by simp⟩
      exact Integrable.of_bound (hfv v).aestronglyMeasurable Bψ
        (ae_of_all _ fun x => (le_of_eq (Real.norm_eq_abs _)).trans (hfvB v x))
    · exact ae_of_all _ fun x => hψ0 v x
  have hGnn : ∀ ρ θ v, 0 ≤ G ρ θ v := fun ρ θ v =>
    intervalIntegral.integral_nonneg (by linarith [hlohi ρ v]) fun x _ => hψ0 v x
  have hGm : ∀ ρ θ, Measurable fun z => G ρ θ (x2 z) := by
    intro ρ θ
    have hmeasL : Measurable fun v : E =>
        ∫⁻ x, (T ρ θ).indicator 1 (v, x) * ENNReal.ofReal (ψ v x) :=
      Measurable.lintegral_prod_right' (f := fun p : E × ℝ =>
        (T ρ θ).indicator 1 p * ENNReal.ofReal (ψ p.1 p.2))
        ((measurable_one.indicator (hTm ρ θ)).mul (ENNReal.measurable_ofReal.comp hψm))
    have heq : (fun v => G ρ θ v) = fun v =>
        (∫⁻ x, (T ρ θ).indicator 1 (v, x) * ENNReal.ofReal (ψ v x)).toReal := by
      funext v; rw [hL ρ θ v, ENNReal.toReal_ofReal (hGnn ρ θ v)]
    rw [show (fun z => G ρ θ (x2 z)) = (fun v => G ρ θ v) ∘ x2 from rfl, heq]
    exact hmeasL.ennreal_toReal.comp hx2
  -- the expectation of the product is `E G(x₂)`
  have hprod : ∀ ρ θ, ∫ z, (indexTiltCrit w x1 x2 θ0 (θ + ρ • s) z -
      indexTiltCrit w x1 x2 θ0 θ z) * (indexTiltCrit w x1 x2 θ0 (θ + ρ • t) z -
        indexTiltCrit w x1 x2 θ0 θ z) ∂P = ∫ z, G ρ θ (x2 z) ∂P := by
    intro ρ θ
    have hae : (fun z => (indexTiltCrit w x1 x2 θ0 (θ + ρ • s) z -
        indexTiltCrit w x1 x2 θ0 θ z) * (indexTiltCrit w x1 x2 θ0 (θ + ρ • t) z -
          indexTiltCrit w x1 x2 θ0 θ z)) =ᵐ[P]
        fun z => w z ^ 2 * (T ρ θ).indicator 1 (x2 z, x1 z) := by
      filter_upwards [indexTiltCrit_ae_eq (w := w) hx1 hx2 hd hfB θ0 (θ + ρ • s),
        indexTiltCrit_ae_eq (w := w) hx1 hx2 hd hfB θ0 (θ + ρ • t),
        indexTiltCrit_ae_eq (w := w) hx1 hx2 hd hfB θ0 θ] with z h1 h2 h3
      rw [h1, h2, h3]
      have hidx : ∀ u : E, x1 z + ⟪x2 z, θ + ρ • u⟫ = (x1 z + ⟪x2 z, θ⟫) + ρ * ⟪x2 z, u⟫ :=
        fun u => by
          simp only [inner_add_right, inner_smul_right]; ring
      simp only [indexCrit, hidx]
      rw [← mul_sub, ← mul_sub, mul_mul_mul_comm, ← sq, ind_incr_mul_ind_incr]
      simp only [Set.indicator, hT, mem_ofPred_eq, Pi.one_apply]
      rw [ite_and]
    rw [integral_congr_ae hae]
    have hInd : Measurable fun z => (T ρ θ).indicator (1 : E × ℝ → ℝ) (x2 z, x1 z) :=
      (measurable_one.indicator (hTm ρ θ)).comp (hx2.prodMk hx1)
    have hlint : ∫⁻ z, ENNReal.ofReal (w z ^ 2 * (T ρ θ).indicator (1 : E × ℝ → ℝ)
        (x2 z, x1 z)) ∂P = ∫⁻ z, ENNReal.ofReal (G ρ θ (x2 z)) ∂P := by
      have e2 : (fun z => ENNReal.ofReal (w z ^ 2 * (T ρ θ).indicator (1 : E × ℝ → ℝ)
          (x2 z, x1 z))) =
          fun z => ENNReal.ofReal (w z ^ 2) * (T ρ θ).indicator (1 : E × ℝ → ℝ≥0∞)
            (x2 z, x1 z) := by
        funext z
        by_cases hz : (x2 z, x1 z) ∈ T ρ θ
        · simp [indicator_of_mem hz]
        · simp [indicator_of_notMem hz]
      rw [e2, hψ _ (measurable_one.indicator (hTm ρ θ))]
      exact lintegral_congr fun z => hL ρ θ (x2 z)
    have h1 := integral_eq_lintegral_of_nonneg_ae (μ := P) (f := fun z =>
      w z ^ 2 * (T ρ θ).indicator (1 : E × ℝ → ℝ) (x2 z, x1 z))
      (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (indicator_nonneg
        (fun _ _ => zero_le_one) _)) ((hw.pow_const 2).mul hInd).aestronglyMeasurable
    have h2 := integral_eq_lintegral_of_nonneg_ae (μ := P) (f := fun z => G ρ θ (x2 z))
      (ae_of_all _ fun z => hGnn ρ θ (x2 z)) (hGm ρ θ).aestronglyMeasurable
    rw [h1, h2, hlint]
  -- dominated convergence for `δₙ⁻¹ G(x₂)`
  have hbound : ∀ ρ θ v, |ρ⁻¹ * G ρ θ v| ≤ Bψ * (‖v‖ * ‖s‖) := by
    intro ρ θ v
    have hlen : hi ρ v - lo ρ v ≤ |ρ| * (‖v‖ * ‖s‖) := by
      have := msHi_sub_msLo_le_abs (ρ * ⟪v, s⟫) (ρ * ⟪v, t⟫)
      rw [abs_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _))
    have hGle : |G ρ θ v| ≤ Bψ * (hi ρ v - lo ρ v) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -⟪v, θ⟫ + lo ρ v)
        (b := -⟪v, θ⟫ + hi ρ v) (C := Bψ) (f := ψ v) fun x _ => by
          rw [Real.norm_eq_abs]; exact hfvB v x
      rw [Real.norm_eq_abs] at this
      refine this.trans (le_of_eq ?_)
      rw [abs_of_nonneg (by linarith [hlohi ρ v])]; ring
    have hρρ : |ρ⁻¹| * |ρ| ≤ 1 := by
      rw [← abs_mul]
      rcases eq_or_ne ρ 0 with h | h
      · simp [h]
      · rw [inv_mul_cancel₀ h, abs_one]
    rw [abs_mul]
    calc |ρ⁻¹| * |G ρ θ v| ≤ |ρ⁻¹| * (Bψ * (|ρ| * (‖v‖ * ‖s‖))) :=
          mul_le_mul_of_nonneg_left (hGle.trans (mul_le_mul_of_nonneg_left hlen hB))
            (abs_nonneg _)
      _ = (|ρ⁻¹| * |ρ|) * (Bψ * (‖v‖ * ‖s‖)) := by ring
      _ ≤ 1 * (Bψ * (‖v‖ * ‖s‖)) := mul_le_mul_of_nonneg_right hρρ (by positivity)
      _ = Bψ * (‖v‖ * ‖s‖) := one_mul _
  have hpoint : ∀ v : E, ContinuousAt (ψ v) (-⟪v, θ0⟫) → Tendsto
      (fun n => (δ n)⁻¹ * G (δ n) (θn n) v)
      atTop (𝓝 (ψ v (-⟪v, θ0⟫) * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫)) := by
    intro v hfcv
    have hc : ∀ᶠ n in atTop, |-⟪v, θn n⟫ - -⟪v, θ0⟫| ≤ ‖v‖ * δ n := by
      filter_upwards [hθn] with n hn
      rw [show -⟪v, θn n⟫ - -⟪v, θ0⟫ = -⟪v, θn n - θ0⟫ by rw [inner_sub_right]; ring, abs_neg]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg v))
    have h3 := tendsto_inv_mul_intervalIntegral_shift hfcv (hfv v) (hfvB v) hδ hδpos hc
      (msLo ⟪v, s⟫ ⟪v, t⟫) (msHi ⟪v, s⟫ ⟪v, t⟫)
    rw [msHi_sub_msLo, mul_comm] at h3
    refine h3.congr' ?_
    filter_upwards [hδpos] with n hn
    simp only [hG, hlo, hhi]
    rw [msLo_smul hn.le, msHi_smul hn.le]
  have hdom := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n z => (δ n)⁻¹ * G (δ n) (θn n) (x2 z))
    (f := fun z => ψ (x2 z) (-⟪x2 z, θ0⟫) * twoSidedBrownianCov 1 ⟪x2 z, s⟫ ⟪x2 z, t⟫)
    (fun z => Bψ * (‖x2 z‖ * ‖s‖))
    (fun n => (measurable_const.mul (hGm (δ n) (θn n))).aestronglyMeasurable)
    ((hx2i.mul_const _).const_mul Bψ)
    (fun n => Eventually.of_forall fun z =>
      (le_of_eq (Real.norm_eq_abs _)).trans (hbound (δ n) (θn n) (x2 z)))
    (hψc.mono fun z hz => hpoint (x2 z) hz)
  refine hdom.congr fun n => ?_
  rw [hprod (δ n) (θn n), integral_const_mul]

/-- **Condition CRA (iv), the covariance display at `θ₀`** (`qₙ = 1`):
`rₙ E[(m̃(z, θ₀ + s/rₙ) − m̃(z, θ₀))(m̃(z, θ₀ + t/rₙ) − m̃(z, θ₀))] → C(s, t)` for `rₙ → ∞`, the
case `θₙ = θ₀`, `δₙ = 1/rₙ` of `tendsto_indexCov_of_tendsto`. -/
theorem tendsto_indexCov [IsProbabilityMeasure P] (hw : Measurable w)
    (hx1 : Measurable x1) (hx2 : Measurable x2)
    (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ} (hfB : ∀ v t, f v t ≤ B)
    (hψ : HasIndexWeightDensity P w x1 x2 ψ) (hψm : Measurable (Function.uncurry ψ))
    {Bψ : ℝ} (hψ0 : ∀ v t, 0 ≤ ψ v t) (hψB : ∀ v t, ψ v t ≤ Bψ)
    (hx2i : Integrable (fun z => ‖x2 z‖) P) (θ0 : E)
    (hψc : ∀ᵐ z ∂P, ContinuousAt (ψ (x2 z)) (-⟪x2 z, θ0⟫)) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (s t : E) :
    Tendsto (fun n => r n * 1 * ∫ z, (indexTiltCrit w x1 x2 θ0 (θ0 + (r n)⁻¹ • s) z -
      indexTiltCrit w x1 x2 θ0 θ0 z) * (indexTiltCrit w x1 x2 θ0 (θ0 + (r n)⁻¹ • t) z -
        indexTiltCrit w x1 x2 θ0 θ0 z) ∂P) atTop (𝓝 (indexCov P x2 ψ θ0 s t)) := by
  have h := tendsto_indexCov_of_tendsto hw hx1 hx2 hd hfB hψ hψm hψ0 hψB hx2i θ0 hψc
    (δ := fun n => (r n)⁻¹) (tendsto_inv_atTop_zero.comp hr)
    ((hr.eventually_gt_atTop 0).mono fun n hn => inv_pos.2 hn) (θn := fun _ => θ0)
    ((hr.eventually_gt_atTop 0).mono fun n hn => by
      rw [sub_self, norm_zero]; exact (inv_pos.2 hn).le) s t
  simpa only [inv_inv, mul_one] using h

/-- **Condition CRA (iv), locally uniform in `θ`** (Supplemental Material, Condition CRA₀ (iv),
p. 14; verified for maximum score on pp. 16–17 and for panel maximum score "proceeding as in the
proof of Corollary MS", p. 21): with `qₙ = 1`, for every `δₙ > 0` with `δₙ = O(rₙ⁻¹)`,
`sup_{θ ∈ Θ, ‖θ − θ₀‖ ≤ δₙ} |δₙ⁻¹ E[(m̃(z, θ + δₙs) − m̃(z, θ))(m̃(z, θ + δₙt) − m̃(z, θ))] −
C(s, t)| → 0`. The positivity condition on `C` in Condition CRA (iv) is not part of
`LocallyUniformCovariance`. -/
theorem locallyUniformCovariance_indexTilt [IsProbabilityMeasure P] (hw : Measurable w)
    (hx1 : Measurable x1) (hx2 : Measurable x2)
    (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ} (hfB : ∀ v t, f v t ≤ B)
    (hψ : HasIndexWeightDensity P w x1 x2 ψ) (hψm : Measurable (Function.uncurry ψ))
    {Bψ : ℝ} (hψ0 : ∀ v t, 0 ≤ ψ v t) (hψB : ∀ v t, ψ v t ≤ Bψ)
    (hx2i : Integrable (fun z => ‖x2 z‖) P) (θ0 : E)
    (hψc : ∀ᵐ z ∂P, ContinuousAt (ψ (x2 z)) (-⟪x2 z, θ0⟫)) {Θ : Set E} (hθ0 : θ0 ∈ Θ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    LocallyUniformCovariance P Θ θ0 r (fun _ => 1) (fun _ => indexTiltCrit w x1 x2 θ0)
      (indexCov P x2 ψ θ0) := by
  intro δ hδpos ⟨C, hC⟩ s t ε hε
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hr) (hδpos.mono fun n hn => hn.le) hC
  have hS : ∀ᶠ n in atTop, ({θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ δ n} : Set E).Nonempty :=
    hδpos.mono fun n hn => ⟨θ0, hθ0, by rw [sub_self, norm_zero]; exact hn.le⟩
  have h := eventually_forall_mem_of_seq (S := fun n => {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ δ n})
    (p := fun n θ => |1 / δ n * ∫ z, (indexTiltCrit w x1 x2 θ0 (θ + δ n • s) z -
      indexTiltCrit w x1 x2 θ0 θ z) * (indexTiltCrit w x1 x2 θ0 (θ + δ n • t) z -
        indexTiltCrit w x1 x2 θ0 θ z) ∂P - indexCov P x2 ψ θ0 s t| ≤ ε) hS
    (fun u hu => by
      have hlim := tendsto_indexCov_of_tendsto hw hx1 hx2 hd hfB hψ hψm hψ0 hψB hx2i θ0 hψc
        hδ hδpos (hu.mono fun n hn => hn.2) s t
      filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn
      rw [Real.dist_eq] at hn
      rw [one_div]
      exact hn.le)
  filter_upwards [h] with n hn θ hθ hθδ
  exact hn θ ⟨hθ, hθδ⟩

end CovarianceLimit

end CubeRoot

end EmpiricalProcess
