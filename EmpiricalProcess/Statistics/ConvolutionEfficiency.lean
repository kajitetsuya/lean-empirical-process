/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ConvolutionParametricEstimator
import EmpiricalProcess.Statistics.ConvolutionLimitPointsGeneral

/-!
# Efficient estimators have no noise factor (§3.12)

van der Vaart and Wellner (2023), §3.12, the remark after Theorem 3.12.2 (p. 562): in the
convolution theorem `L = law(G + W)`, the distribution of the Gaussian `G` is the optimal limit
law and `W` "is interpreted as a noise factor that is zero for optimal estimator sequences".
This file proves that statement and applies it to the sample mean in the normal location model
(an instance of Problem 3.12.2, p. 568).

## Main results

* `charFunDual_map_add_eq_mul_of_indepFun`: for independent Borel measurable `X, Y` in a normed
  space with `X + Y` almost everywhere measurable, `φ_{X+Y} = φ_X φ_Y` for the characteristic
  functionals. No separability is assumed: the identity is proved coordinatewise, through the
  real variables `b(X), b(Y)`.
* `map_eq_dirac_zero_of_map_add`: in a real Banach space, if `G, W` are independent, `W` is tight,
  `b(G + W)` and `b(G)` have the same law for every `b ∈ B*`, and the characteristic functional
  of `G` does not vanish, then `W = 0` almost surely.
* `ae_eq_zero_iff_map_eq_gaussianReal`: **for a decomposition `L = law(G + W)` as in the
  convolution theorem, `W = 0` almost surely iff `L` is the optimal law**, i.e. iff
  `b(L) = N(0, ‖κ̇*b‖²)` for every `b ∈ B*`.
* `ae_eq_zero_of_regularEstimator`: for a regular estimator sequence whose limit law `L` is the
  optimal one, the convolution theorem gives a decomposition `L = law(G + W)`, and in every such
  decomposition `W = 0` almost surely.
* `ae_eq_zero_sampleMean`: **efficiency of the sample mean** in the normal location model: the
  sample mean is regular with limit `N(0, 1)`, the convolution theorem applies to it, and every
  decomposition `N(0, 1) = law(G + W)` given by the theorem has `W = 0` almost surely.

## Deviations from the book

* `B` is any real Banach space with its Borel σ-field; tightness of `law(W)` (part of the
  conclusion of the convolution theorem) replaces separability. Measurability of `G + W`, which
  the conclusion of the convolution theorem also provides, is assumed explicitly. Completeness of
  `B` is used only for the uniqueness of tight laws with equal characteristic functionals
  (`ext_of_charFunDual_of_isTight`).
* The book's "optimal estimator sequence" is read as "a regular sequence whose limit law is the
  law of `G`", stated through the one-dimensional images `b(L) = N(0, ‖κ̇*b‖²)`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory Complex
open scoped ENNReal NNReal

section General

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Characteristic functionals of independent sums**: for independent Borel measurable `X, Y`
with `X + Y` almost everywhere measurable, `φ_{X+Y}(b) = φ_X(b) φ_Y(b)` for every `b ∈ B*`. -/
theorem charFunDual_map_add_eq_mul_of_indepFun [IsProbabilityMeasure μ] {X Y : Ω → B}
    (hX : Measurable X) (hY : Measurable Y) (hXY : AEMeasurable (fun ω => X ω + Y ω) μ)
    (hind : IndepFun X Y μ) (b : StrongDual ℝ B) :
    charFunDual (μ.map fun ω => X ω + Y ω) b =
      charFunDual (μ.map X) b * charFunDual (μ.map Y) b := by
  have hb : Measurable b := b.continuous.measurable
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    charFunDual_eq_charFun_map_one, AEMeasurable.map_map_of_aemeasurable hb.aemeasurable hXY,
    Measure.map_map hb hX, Measure.map_map hb hY]
  have hcomp : (⇑b ∘ fun ω => X ω + Y ω) = (⇑b ∘ X) + (⇑b ∘ Y) := by
    funext ω
    simp
  rw [hcomp, (hind.comp hb hb).charFun_map_add_eq_mul (hb.comp hX).aemeasurable
    (hb.comp hY).aemeasurable, Pi.mul_apply]

omit [NormedSpace ℝ B] in
/-- The Dirac mass at `0` is tight. -/
private theorem isTightMeasureSet_dirac_zero : IsTightMeasureSet {Measure.dirac (0 : B)} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε _
  refine ⟨{0}, isCompact_singleton, ?_⟩
  rintro _ rfl
  rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
  simp

omit [NormedSpace ℝ B] in
/-- A measurable map with law `δ₀` vanishes almost everywhere. -/
private theorem ae_eq_zero_of_map_eq_dirac {W : Ω → B} (hW : Measurable W)
    (h : μ.map W = Measure.dirac 0) : W =ᵐ[μ] 0 := by
  have h1 : μ (W ⁻¹' {0}ᶜ) = 0 := by
    rw [← Measure.map_apply hW (measurableSet_singleton _).compl, h,
      Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp
  exact ae_iff.2 h1

/-- **Cancellation of a factor with a non-vanishing characteristic functional**: in a real
Banach space, if `G` and `W` are independent and Borel measurable, `law(W)` is tight, `G + W` is
almost everywhere measurable, `b(G + W)` and `b(G)` have the same law for every `b ∈ B*`, and the
characteristic functional of `G` has no zeros, then `law(W) = δ₀`. -/
theorem map_eq_dirac_zero_of_map_add [CompleteSpace B] [IsProbabilityMeasure μ] {G W : Ω → B}
    (hG : Measurable G) (hW : Measurable W) (hWt : IsTightMeasureSet {μ.map W})
    (hind : IndepFun G W μ) (hGW : AEMeasurable (fun ω => G ω + W ω) μ)
    (hlaw : ∀ b : StrongDual ℝ B, (μ.map fun ω => G ω + W ω).map b = (μ.map G).map b)
    (hne : ∀ b : StrongDual ℝ B, charFunDual (μ.map G) b ≠ 0) :
    μ.map W = Measure.dirac 0 := by
  refine ext_of_charFunDual_of_isTight hWt isTightMeasureSet_dirac_zero (funext fun b => ?_)
  have h := charFunDual_map_add_eq_mul_of_indepFun hG hW hGW hind b
  rw [charFunDual_eq_charFun_map_one, hlaw b, ← charFunDual_eq_charFun_map_one] at h
  rw [charFunDual_dirac, map_zero, ofReal_zero, zero_mul, Complex.exp_zero]
  exact mul_left_cancel₀ (hne b) (h.symm.trans (mul_one _).symm)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **`W = 0` exactly for the optimal limit law** (§3.12, p. 562): let `G, W` be as in the
conclusion of the convolution theorem (`G` measurable, tight and `b(G) ~ N(0, ‖κ̇*b‖²)` for every
`b ∈ B*`; `W` measurable, tight and independent of `G`; `G + W` almost everywhere measurable).
Then `W = 0` almost surely iff the law `L` of `G + W` is the optimal law:
`b(L) = N(0, ‖κ̇*b‖²)` for every `b ∈ B*`. -/
theorem ae_eq_zero_iff_map_eq_gaussianReal [CompleteSpace B] [IsProbabilityMeasure μ]
    {κdot : H →L[ℝ] B} {G W : Ω → B} (hG : IsKappaGaussian κdot G μ) (hW : Measurable W)
    (hWt : IsTightMeasureSet {μ.map W}) (hind : IndepFun G W μ)
    (hGW : AEMeasurable (fun ω => G ω + W ω) μ) :
    W =ᵐ[μ] 0 ↔ ∀ b : StrongDual ℝ B,
      (μ.map fun ω => G ω + W ω).map b = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2) := by
  have hb : ∀ b : StrongDual ℝ B, (μ.map G).map b = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2) :=
    fun b => by rw [Measure.map_map b.continuous.measurable hG.1]; exact hG.2.2 b
  refine ⟨fun h0 b => ?_, fun h => ?_⟩
  · have hae : (fun ω => G ω + W ω) =ᵐ[μ] G := by
      filter_upwards [h0] with ω hω
      simp [hω]
    rw [Measure.map_congr hae, hb b]
  · refine ae_eq_zero_of_map_eq_dirac hW (map_eq_dirac_zero_of_map_add hG.1 hW hWt hind hGW
      (fun b => by rw [h b, hb b]) fun b => ?_)
    rw [charFunDual_eq_charFun_map_one, hb b, charFun_gaussianReal]
    exact Complex.exp_ne_zero _

/-- **Optimal regular estimators have no noise factor** (Theorem 3.12.2 and the remark after it,
pp. 561–562): for asymptotically normal experiments, regular parameters and a regular estimator
sequence whose limit law `L` is optimal (`b(L) = N(0, ‖κ̇*b‖²)` for every `b ∈ B*`), the
convolution theorem gives a decomposition `L = law(G + W)`, and every such decomposition has
`W = 0` almost surely. -/
theorem ae_eq_zero_of_regularEstimator {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] [CompleteSpace B] {𝒳 : ℕ → Type*}
    [∀ n, MeasurableSpace (𝒳 n)] {P : ∀ n, H → Measure (𝒳 n)} [∀ n h, IsProbabilityMeasure (P n h)]
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B}
    {L : Measure B} (hAN : AsymptoticallyNormal P) (hRP : RegularParameter κ κdot r)
    (hRE : RegularEstimator P κ r T L)
    (hL : ∀ b : StrongDual ℝ B, L.map b = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2)) :
    ConvolutionConclusion κdot L ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω') [IsProbabilityMeasure μ]
        (G W : Ω' → B), IsKappaGaussian κdot G μ → Measurable W →
        IsTightMeasureSet {μ.map W} → IndepFun G W μ →
        AEMeasurable (fun ω => G ω + W ω) μ → μ.map (fun ω => G ω + W ω) = L →
        W =ᵐ[μ] 0 := by
  refine ⟨convolutionTheoremStatement H B 𝒳 P inferInstance κ κdot r T L hAN hRP hRE,
    fun μ _ G W hG hW hWt hind hGW hlaw => ?_⟩
  exact (ae_eq_zero_iff_map_eq_gaussianReal hG hW hWt hind hGW).2 fun b => by rw [hlaw, hL b]

end General

section SampleMean

/-- **Efficiency of the sample mean** (an instance of Problem 3.12.2, p. 568, with the remark after
Theorem 3.12.2, p. 562): in the normal location model `θ ↦ N(θ, 1)` at `θ₀ = 0` with the local
experiments `N(c/√n, 1)ⁿ`, parameters `κₙ(c) = c/√n` (`q(θ) = θ`, `q̇ = id`) and norming
`rₙ = √n`, the sample mean is regular with limit law `N(0, 1)`; the convolution theorem gives a
decomposition `N(0, 1) = law(G + W)` with `G ~ N(0, ‖q̇‖²) = N(0, 1)`; and in every such
decomposition `W = 0` almost surely, so the sample mean attains the bound. -/
theorem ae_eq_zero_sampleMean :
    RegularEstimator (iidLocalExperiment fun (c t : ℝ) => gaussianReal (0 + t • c) 1)
      (fun n (c : ℝ) => (0 : ℝ) + (1 / Real.sqrt n) • c) (fun n => Real.sqrt n • LinearMap.id)
      (fun n x => (∑ i, x i) / n) (gaussianReal 0 1) ∧
    ConvolutionConclusion (ContinuousLinearMap.id ℝ ℝ) (gaussianReal 0 1) ∧
    ∀ {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω') [IsProbabilityMeasure μ]
      (G W : Ω' → ℝ), IsKappaGaussian (ContinuousLinearMap.id ℝ ℝ) G μ → Measurable W →
      IndepFun G W μ → μ.map (fun ω => G ω + W ω) = gaussianReal 0 1 → W =ᵐ[μ] 0 := by
  have hsq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa [integral_id_gaussianReal] using h
  have hP : ∀ n c, IsProbabilityMeasure
      (iidLocalExperiment (fun (c t : ℝ) => gaussianReal (0 + t • c) 1) n c) :=
    fun n c => by unfold iidLocalExperiment; infer_instance
  have hconc := convolutionTheoremStatement ℝ ℝ (fun n => Fin n → ℝ) _ hP _
    (ContinuousLinearMap.id ℝ ℝ) _ _ _
    (asymptoticallyNormal_parametric (P := fun θ : ℝ => gaussianReal θ 1)
      (fun c => measurable_id'.const_smul c) differentiableInQuadraticMeanAt_gaussianReal
      (fun c c' => by
        simp only [LinearMap.smulRight_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
        have : (fun x : ℝ => c * x * (c' * x)) = fun x => (c * c') * x ^ 2 := by
          funext x; ring
        rw [this, integral_const_mul, hsq, mul_one]
        simp [mul_comm]))
    (regularParameter_parametric_of_hasFDerivAt (q := id) (hasFDerivAt_id (0 : ℝ)))
    regularEstimator_sampleMean
  refine ⟨regularEstimator_sampleMean, hconc, fun μ _ G W hG hW hind hlaw => ?_⟩
  have hG1 : μ.map G = gaussianReal 0 1 := by
    have h := hG.2.2 (ContinuousLinearMap.id ℝ ℝ)
    simpa using h
  refine ae_eq_zero_of_map_eq_dirac hW (map_eq_dirac_zero_of_map_add hG.1 hW
    isTightMeasureSet_singleton hind (hG.1.add hW).aemeasurable
    (fun b => by rw [hlaw, hG1]) fun b => ?_)
  rw [charFunDual_eq_charFun_map_one, Measure.map_map b.continuous.measurable hG.1]
  rw [show μ.map (⇑b ∘ G) = gaussianReal 0 (‖b.comp (ContinuousLinearMap.id ℝ ℝ)‖₊ ^ 2) from
    hG.2.2 b, charFun_gaussianReal]
  exact Complex.exp_ne_zero _

end SampleMean

end EmpiricalProcess
