/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessian
import EmpiricalProcess.Literature.CubeRootPanelMaxScore

/-!
# Cattaneo, Jansson and Nagasawa (2020): weighted kernel Hessian estimators

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Sections 4.1–4.2 (the example-specific
estimators `H̃ₙ^MS`, p. 2212, and `H̃ₙ^PMS`, p. 2213), and its Supplemental Material,
Section A.2 (Condition K and Lemma MS, pp. 15–18) and Section A.3 (Corollary PMS, p. 21, where
the counterpart of Lemma MS for `H̃ₙ^PMS` is omitted).

The data are i.i.d. copies of `z ∈ Z` with measurable maps `w, x₁ : Z → ℝ` and `x₂ : Z → E`,
`E` a finite-dimensional real inner product space, and `|w| ≤ 1`. For a function `K̇` (the
derivative of a kernel; only `K̇` enters) and a bandwidth `h > 0`, with `K̇ₕ(a) = K̇(a/h)/h²`,
the weighted kernel Hessian estimator is
`H̃(θ) = −n⁻¹ ∑ᵢ w(zᵢ) K̇ₕ(x₁ᵢ + ⟪x₂ᵢ, θ⟫) x₂ᵢx₂ᵢ′` (`indexKernelHess`). Its target is
`−indexHess Q κ′ θ₀`, `Q` the law of `x₂` and `κ` the signed conditional density of `w`,
`κ(v, t) = E[w | x₁ = t, x₂ = v] f_{x₁|x₂}(t | v)` (`HasSignedIndexDensity`). The weight
`w = 2y − 1` gives `H̃^MS`, and `w = Y₂ − Y₁` gives `H̃^PMS`
(`EmpiricalProcess.Literature.CubeRootPanelMaxScoreKernelHessian`).

## Main declarations

* `tendstoOuterProb_indexKernelHess`: `H̃ₙ(θ̂ₙ) →_P −indexHess Q κ′ θ₀` in operator norm, in
  outer probability, for any estimator with `rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)`.
* `tendsto_measure_indexKernelHess_apply`: the same entrywise.
* `tendsto_integral_indexKernelWeight_mul`: the bias step.
* `measure_abs_sampleAvg_indexKernelWeight_sub_ge_le`: the variance step.
* `abs_sampleAvg_indexKernelWeight_sub_le_of_bounds`, `measure_lt_sampleAvg_indexKbar_le`: the
  remainder step.

Non-vacuity: `tendstoOuterProb_pmsKernelHess_pmsExample`
(`EmpiricalProcess.Literature.CubeRootPanelMaxScoreKernelHessianExample`).

## Method

The bias step is reduced to the bias step for `2y − 1` (`tendsto_integral_msKernelWeight_mul`):
the Bool-labelled law of `(b, x₁, x₂)` with `P(b = true | z) = (1 + w(z))/2` has the same law of
`(x₁, x₂)`, the same conditional density of `x₁` given `x₂`, and signed density `κ`, since
`E[(2b − 1) G(x₁, x₂)] = E[w G(x₁, x₂)]`. The variance step is Chebyshev's inequality with
`E[w² K̇ₕ² ‖x₂‖⁴] ≤ E[K̇ₕ² ‖x₂‖⁴] = O(h⁻³)`, and the remainder step is the pathwise bound of
`tendstoOuterProb_msKernelHess` multiplied by `|w| ≤ 1`.

## Deviations

Those of `tendstoOuterProb_msKernelHess`. In particular, the extra bandwidth condition
`rₙhₙ^{5/2} → ∞` (`nhₙ^{15/2} → ∞` for `rₙ = n^{1/3}`) comes from the pathwise remainder bound,
in place of the paper's maximal inequality for the kernel class. The density conditions are
the band conditions of `IndexRegular`. The moment condition is `E‖x₂‖⁴ < ∞`, weaker than the
`E‖x₂‖⁶ < ∞` of Lemma MS (i) and stronger than the `E‖x₂‖² < ∞` of Condition PMS (ii).

## Literature input

None.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

section SignMix

variable {Z : Type*} [MeasurableSpace Z] {E : Type*} [MeasurableSpace E]

/-- The law of `(b, x₁, x₂)` with `P(b = true | z) = (1 + w(z))/2`: a Bool-labelled law whose
signed density coincides with that of the weight `w`. -/
private noncomputable def signMix (P : Measure Z) (w x1 : Z → ℝ) (x2 : Z → E) :
    Measure (Bool × ℝ × E) :=
  (P.withDensity fun z => ((Real.toNNReal ((1 + w z) / 2) : ℝ≥0) : ℝ≥0∞)).map
      (fun z => ((true, x1 z, x2 z) : Bool × ℝ × E)) +
    (P.withDensity fun z => ((Real.toNNReal ((1 - w z) / 2) : ℝ≥0) : ℝ≥0∞)).map
      (fun z => ((false, x1 z, x2 z) : Bool × ℝ × E))

variable {P : Measure Z} {w x1 : Z → ℝ} {x2 : Z → E}

private theorem lintegral_signMix (hwm : Measurable w) (hx1 : Measurable x1)
    (hx2 : Measurable x2) {g : Bool × ℝ × E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂signMix P w x1 x2 =
      ∫⁻ z, ((Real.toNNReal ((1 + w z) / 2) : ℝ≥0) : ℝ≥0∞) * g (true, x1 z, x2 z) ∂P +
        ∫⁻ z, ((Real.toNNReal ((1 - w z) / 2) : ℝ≥0) : ℝ≥0∞) * g (false, x1 z, x2 z) ∂P := by
  have ht : Measurable fun z => ((true, x1 z, x2 z) : Bool × ℝ × E) :=
    measurable_const.prodMk (hx1.prodMk hx2)
  have hf : Measurable fun z => ((false, x1 z, x2 z) : Bool × ℝ × E) :=
    measurable_const.prodMk (hx1.prodMk hx2)
  have hdp : Measurable fun z => ((Real.toNNReal ((1 + w z) / 2) : ℝ≥0) : ℝ≥0∞) :=
    (((measurable_const.add hwm).div_const 2).real_toNNReal).coe_nnreal_ennreal
  have hdm : Measurable fun z => ((Real.toNNReal ((1 - w z) / 2) : ℝ≥0) : ℝ≥0∞) :=
    (((measurable_const.sub hwm).div_const 2).real_toNNReal).coe_nnreal_ennreal
  have h1 := lintegral_withDensity_eq_lintegral_mul P hdp (hg.comp ht)
  have h2 := lintegral_withDensity_eq_lintegral_mul P hdm (hg.comp hf)
  simp only [Function.comp_def, Pi.mul_apply] at h1 h2
  rw [signMix, lintegral_add_measure, lintegral_map hg ht, lintegral_map hg hf, h1, h2]

private theorem toNNReal_add_toNNReal {a : ℝ} (ha : |a| ≤ 1) :
    ((Real.toNNReal ((1 + a) / 2) : ℝ≥0) : ℝ≥0∞) + ((Real.toNNReal ((1 - a) / 2) : ℝ≥0) : ℝ≥0∞)
      = 1 := by
  rw [abs_le] at ha
  rw [← ENNReal.coe_add, ← Real.toNNReal_add (by linarith) (by linarith),
    show (1 + a) / 2 + (1 - a) / 2 = 1 by ring]
  simp

private theorem lintegral_snd_signMix (hwm : Measurable w) (hx1 : Measurable x1)
    (hx2 : Measurable x2) (hw : ∀ z, |w z| ≤ 1) {H : ℝ × E → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p, H p.2 ∂signMix P w x1 x2 = ∫⁻ z, H (x1 z, x2 z) ∂P := by
  rw [lintegral_signMix hwm hx1 hx2 (g := fun p => H p.2) (hH.comp measurable_snd),
    ← lintegral_add_left (f := fun z => ((Real.toNNReal ((1 + w z) / 2) : ℝ≥0) : ℝ≥0∞) *
      H (x1 z, x2 z)) ((((measurable_const.add hwm).div_const 2).real_toNNReal
        ).coe_nnreal_ennreal.mul (hH.comp (hx1.prodMk hx2)))]
  refine lintegral_congr fun z => ?_
  rw [← add_mul, toNNReal_add_toNNReal (hw z), one_mul]

/-- The `(x₁, x₂)`-marginal of `signMix` is the law of `(x₁, x₂)`. -/
private theorem map_snd_signMix (hwm : Measurable w) (hx1 : Measurable x1)
    (hx2 : Measurable x2) (hw : ∀ z, |w z| ≤ 1) :
    (signMix P w x1 x2).map Prod.snd = P.map fun z => (x1 z, x2 z) := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, Measure.map_apply (hx1.prodMk hx2) hs,
    ← lintegral_indicator_one (measurable_snd hs), ← lintegral_indicator_one ((hx1.prodMk hx2) hs)]
  exact lintegral_snd_signMix hwm hx1 hx2 hw (H := s.indicator 1)
    (measurable_one.indicator hs)

private theorem real_toNNReal_half {a : ℝ} (ha : |a| ≤ 1) :
    ((Real.toNNReal ((1 + a) / 2) : ℝ≥0) : ℝ) = (1 + a) / 2 ∧
      ((Real.toNNReal ((1 - a) / 2) : ℝ≥0) : ℝ) = (1 - a) / 2 := by
  rw [abs_le] at ha
  exact ⟨Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)⟩

/-- **The signed moments of `signMix`**: `E[(2b − 1) G(x₁, x₂)] = E[w G(x₁, x₂)]`. -/
private theorem integral_boolSign_mul_signMix [IsFiniteMeasure P] (hwm : Measurable w)
    (hx1 : Measurable x1) (hx2 : Measurable x2) (hw : ∀ z, |w z| ≤ 1) {G : ℝ × E → ℝ}
    (hGm : Measurable G) (hG : Integrable (fun z => G (x1 z, x2 z)) P) :
    ∫ p, boolSign p.1 * G p.2 ∂signMix P w x1 x2 = ∫ z, w z * G (x1 z, x2 z) ∂P := by
  have ht : Measurable fun z => ((true, x1 z, x2 z) : Bool × ℝ × E) :=
    measurable_const.prodMk (hx1.prodMk hx2)
  have hf : Measurable fun z => ((false, x1 z, x2 z) : Bool × ℝ × E) :=
    measurable_const.prodMk (hx1.prodMk hx2)
  have hdp : Measurable fun z => Real.toNNReal ((1 + w z) / 2) :=
    ((measurable_const.add hwm).div_const 2).real_toNNReal
  have hdm : Measurable fun z => Real.toNNReal ((1 - w z) / 2) :=
    ((measurable_const.sub hwm).div_const 2).real_toNNReal
  have hFm : Measurable fun p : Bool × ℝ × E => boolSign p.1 * G p.2 :=
    ((measurable_of_countable boolSign).comp measurable_fst).mul (hGm.comp measurable_snd)
  have hFi : Integrable (fun p : Bool × ℝ × E => boolSign p.1 * G p.2) (signMix P w x1 x2) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have e : ∀ p : Bool × ℝ × E, ‖boolSign p.1 * G p.2‖ₑ = ‖G p.2‖ₑ := fun p => by
      rw [enorm_mul, ← ofReal_norm, Real.norm_eq_abs, abs_boolSign, ENNReal.ofReal_one,
        one_mul]
    simp_rw [e]
    rw [lintegral_snd_signMix hwm hx1 hx2 hw (H := fun q => ‖G q‖ₑ) hGm.enorm]
    exact hG.hasFiniteIntegral
  rw [signMix] at hFi ⊢
  obtain ⟨h1, h2⟩ := integrable_add_measure.1 hFi
  rw [integral_add_measure h1 h2, integral_map ht.aemeasurable hFm.aestronglyMeasurable,
    integral_map hf.aemeasurable hFm.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hdp, integral_withDensity_eq_integral_smul hdm]
  have hc : ∀ z, Real.toNNReal ((1 + w z) / 2) • (boolSign true * G (x1 z, x2 z)) =
      (1 + w z) / 2 * G (x1 z, x2 z) := fun z => by
    rw [NNReal.smul_def, smul_eq_mul, (real_toNNReal_half (hw z)).1]; simp [boolSign]
  have hc' : ∀ z, Real.toNNReal ((1 - w z) / 2) • (boolSign false * G (x1 z, x2 z)) =
      -((1 - w z) / 2 * G (x1 z, x2 z)) := fun z => by
    rw [NNReal.smul_def, smul_eq_mul, (real_toNNReal_half (hw z)).2]; simp [boolSign]
  simp_rw [hc, hc']
  have hb : ∀ c : ℝ, (∀ z, |c * w z| ≤ 1) →
      Integrable (fun z => (1 + c * w z) / 2 * G (x1 z, x2 z)) P := fun c hc => by
    refine hG.norm.mono' ((((measurable_const.add (measurable_const.mul hwm)).div_const 2).mul
      (hGm.comp (hx1.prodMk hx2))).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    have := hc z
    rw [abs_le] at this
    refine mul_le_of_le_one_left (abs_nonneg (G (x1 z, x2 z))) ?_
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hb1 := hb 1 (fun z => by rw [one_mul]; exact hw z)
  have hb2 := hb (-1) (fun z => by rw [neg_one_mul, abs_neg]; exact hw z)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hb1 hb2
  rw [integral_neg, ← sub_eq_add_neg, ← integral_sub hb1 hb2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  ring

end SignMix

section SignMixDensity

variable {Z : Type*} [MeasurableSpace Z] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure Z} {w x1 : Z → ℝ} {x2 : Z → E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem isProbabilityMeasure_signMix [IsProbabilityMeasure P] (hwm : Measurable w)
    (hx1 : Measurable x1) (hx2 : Measurable x2) (hw : ∀ z, |w z| ≤ 1) :
    IsProbabilityMeasure (signMix P w x1 x2) := by
  constructor
  have h := lintegral_snd_signMix (P := P) hwm hx1 hx2 hw (H := fun _ => 1) measurable_const
  simpa using h

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem map_x2_signMix (hwm : Measurable w) (hx1 : Measurable x1)
    (hx2 : Measurable x2) (hw : ∀ z, |w z| ≤ 1) :
    (signMix P w x1 x2).map (fun p => p.2.2) = P.map x2 := by
  have e : (fun p : Bool × ℝ × E => p.2.2) = Prod.snd ∘ Prod.snd := rfl
  rw [e, ← Measure.map_map measurable_snd measurable_snd, map_snd_signMix hwm hx1 hx2 hw,
    Measure.map_map measurable_snd (hx1.prodMk hx2)]
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Lower integrals of functions of `(x₁, x₂)` (not necessarily measurable) against `signMix`
equal those against the law of `(x₁, x₂)`. -/
private theorem lintegral_snd_signMix_eq_map (hwm : Measurable w) (hx1 : Measurable x1)
    (hx2 : Measurable x2) (hw : ∀ z, |w z| ≤ 1) (H : ℝ × E → ℝ≥0∞) :
    ∫⁻ p, H p.2 ∂signMix P w x1 x2 = ∫⁻ q, H q ∂P.map fun z => (x1 z, x2 z) := by
  have hφ : Measurable fun z => (x1 z, x2 z) := hx1.prodMk hx2
  have ht := measurableEmbedding_prodMk_left (β := ℝ × E) true
  have hf := measurableEmbedding_prodMk_left (β := ℝ × E) false
  set M1 := (P.withDensity fun z => ((Real.toNNReal ((1 + w z) / 2) : ℝ≥0) : ℝ≥0∞)).map
    fun z => (x1 z, x2 z)
  set M2 := (P.withDensity fun z => ((Real.toNNReal ((1 - w z) / 2) : ℝ≥0) : ℝ≥0∞)).map
    fun z => (x1 z, x2 z)
  have hmix : signMix P w x1 x2 = M1.map (Prod.mk true) + M2.map (Prod.mk false) := by
    rw [signMix, Measure.map_map ht.measurable hφ, Measure.map_map hf.measurable hφ]
    rfl
  have hsum : M1 + M2 = P.map fun z => (x1 z, x2 z) := by
    rw [← map_snd_signMix hwm hx1 hx2 hw, hmix, Measure.map_add _ _ measurable_snd,
      Measure.map_map measurable_snd ht.measurable,
      Measure.map_map measurable_snd hf.measurable]
    simp [Function.comp_def]
  rw [hmix, lintegral_add_measure, ht.lintegral_map, hf.lintegral_map, ← hsum,
    lintegral_add_measure]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] in
private theorem hasMsCondDensity_signMix (hwm : Measurable w) (hx1 : Measurable x1)
    (hx2 : Measurable x2) (hw : ∀ z, |w z| ≤ 1) {f : E → ℝ → ℝ}
    (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) :
    HasMsCondDensity (signMix P w x1 x2) f := by
  intro g hg
  have ht := measurableEmbedding_prodMk_left (β := ℝ × E) true
  have hpt : P.map (indexPt x1 x2) = (P.map fun z => (x1 z, x2 z)).map (Prod.mk true) := by
    rw [Measure.map_map ht.measurable (hx1.prodMk hx2)]; rfl
  have h := hd g hg
  rw [hpt, ht.lintegral_map, ht.lintegral_map] at h
  rw [lintegral_snd_signMix_eq_map hwm hx1 hx2 hw (fun q => g (q.2, q.1)),
    lintegral_snd_signMix_eq_map hwm hx1 hx2 hw
      (fun q => ∫⁻ t, g (q.2, t) * ENNReal.ofReal (f q.2 t))]
  exact h

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem hasSignedIndexDensity_signMix [IsProbabilityMeasure P] (hwm : Measurable w)
    (hx1 : Measurable x1) (hx2 : Measurable x2) (hw : ∀ z, |w z| ≤ 1) {κ : E → ℝ → ℝ}
    (hκ : HasSignedIndexDensity P w x1 x2 κ) (hκm : Measurable (Function.uncurry κ)) :
    HasSignedIndexDensity (signMix P w x1 x2) (fun p => boolSign p.1) (fun p => p.2.1)
      (fun p => p.2.2) κ := by
  intro g hg hg1
  have hG : Integrable (fun z => g (x2 z, x1 z)) P :=
    Integrable.of_bound (hg.comp (hx2.prodMk hx1)).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hg1 _)
  rw [integral_boolSign_mul_signMix hwm hx1 hx2 hw (G := fun q => g (q.2, q.1))
    (hg.comp (measurable_snd.prodMk measurable_fst)) hG, hκ g hg hg1]
  have hΦ : StronglyMeasurable fun v : E => ∫ t, g (v, t) * κ v t :=
    ((hg.comp (measurable_fst.prodMk measurable_snd)).mul hκm
      ).stronglyMeasurable.integral_prod_right
  have hx22 : Measurable fun p : Bool × ℝ × E => p.2.2 := measurable_snd.comp measurable_snd
  have e := integral_map (μ := signMix P w x1 x2) hx22.aemeasurable hΦ.aestronglyMeasurable
  rw [map_x2_signMix hwm hx1 hx2 hw, integral_map hx2.aemeasurable hΦ.aestronglyMeasurable] at e
  exact e

end SignMixDensity

/-! ### The estimator -/

section Estimator

variable {Z : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The weight `w(z) K̇ₕ(x₁ + ⟪x₂, θ⟫)` of the weighted kernel Hessian estimator, with
`K̇ₕ(a) = K̇(a/h)/h²`; `Kd` stands for `K̇`. -/
noncomputable def indexKernelWeight (w x1 : Z → ℝ) (x2 : Z → E) (Kd : ℝ → ℝ) (h : ℝ) (θ : E)
    (z : Z) : ℝ :=
  w z * (Kd ((x1 z + ⟪x2 z, θ⟫) / h) / h ^ 2)

/-- **The weighted kernel Hessian estimator**
`H̃(θ) = −n⁻¹ ∑ᵢ w(zᵢ) K̇ₕ(x₁ᵢ + ⟪x₂ᵢ, θ⟫) x₂ᵢx₂ᵢ′`, as a bilinear form. -/
noncomputable def indexKernelHess (w x1 : Z → ℝ) (x2 : Z → E) (Kd : ℝ → ℝ) (h : ℝ) (θ : E)
    {n : ℕ} (x : Fin n → Z) : E →L[ℝ] E →L[ℝ] ℝ :=
  -((n : ℝ)⁻¹ • ∑ i, indexKernelWeight w x1 x2 Kd h θ (x i) • innerRankOne (x2 (x i)))

theorem indexKernelHess_apply (w x1 : Z → ℝ) (x2 : Z → E) (Kd : ℝ → ℝ) (h : ℝ) (θ : E) {n : ℕ}
    (x : Fin n → Z) (u u' : E) : indexKernelHess w x1 x2 Kd h θ x u u' =
      -((n : ℝ)⁻¹ * ∑ i, indexKernelWeight w x1 x2 Kd h θ (x i) *
        (⟪x2 (x i), u⟫ * ⟪x2 (x i), u'⟫)) := by
  simp [indexKernelHess, innerRankOne_apply]

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem indexKernelWeight_eq (w x1 : Z → ℝ) (x2 : Z → E) (Kd : ℝ → ℝ) (h : ℝ) (θ : E) (z : Z) :
    indexKernelWeight w x1 x2 Kd h θ z = w z * msKernelWeight Kd h θ (indexPt x1 x2 z) := by
  simp [indexKernelWeight, msKernelWeight, indexPt, boolSign]

omit [FiniteDimensional ℝ E] in
/-- **The remainder step, one observation**: under Condition K (iii) and `|w| ≤ 1`, the summands
of `H̃(θ)(u, u′)` and `H̃(θ₀)(u, u′)` differ by at most
`‖u‖‖u′‖‖θ − θ₀‖ h⁻³ K̄((x₁ + ⟪x₂, θ₀⟫)/h) ‖x₂‖³`. -/
theorem abs_indexKernelWeight_sub_le {w x1 : Z → ℝ} {x2 : Z → E} {Kd Kbar : ℝ → ℝ}
    (hK : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|) {h : ℝ} (hh : 0 < h) (θ θ0 u u' : E)
    {z : Z} (hw : |w z| ≤ 1) :
    |indexKernelWeight w x1 x2 Kd h θ z * (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) -
        indexKernelWeight w x1 x2 Kd h θ0 z * (⟪x2 z, u⟫ * ⟪x2 z, u'⟫)| ≤
      ‖u‖ * ‖u'‖ * ‖θ - θ0‖ / h ^ 3 * (Kbar ((x1 z + ⟪x2 z, θ0⟫) / h) * ‖x2 z‖ ^ 3) := by
  have h1 := abs_sampleAvg_msKernelWeight_sub_le hK hh θ θ0 u u'
    (fun _ : Fin 1 => indexPt x1 x2 z)
  simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul,
    indexPt] at h1
  rw [indexKernelWeight_eq, indexKernelWeight_eq, mul_assoc, mul_assoc, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans h1

omit [FiniteDimensional ℝ E] in
/-- **The remainder step, deterministic form**: the entries of `H̃(θ)` and `H̃(θ₀)` differ by at
most `‖u‖‖u′‖‖θ − θ₀‖ h⁻³ n⁻¹ ∑ᵢ K̄((x₁ᵢ + ⟪x₂ᵢ, θ₀⟫)/h) ‖x₂ᵢ‖³` when `|w| ≤ 1`. -/
theorem abs_sampleAvg_indexKernelWeight_sub_le {w x1 : Z → ℝ} {x2 : Z → E} {Kd Kbar : ℝ → ℝ}
    (hK : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|) {h : ℝ} (hh : 0 < h)
    (hw : ∀ z, |w z| ≤ 1) (θ θ0 u u' : E) {n : ℕ} (x : Fin n → Z) :
    |(n : ℝ)⁻¹ * ∑ i, indexKernelWeight w x1 x2 Kd h θ (x i) * (⟪x2 (x i), u⟫ * ⟪x2 (x i), u'⟫) -
        (n : ℝ)⁻¹ * ∑ i, indexKernelWeight w x1 x2 Kd h θ0 (x i) *
          (⟪x2 (x i), u⟫ * ⟪x2 (x i), u'⟫)| ≤
      ‖u‖ * ‖u'‖ * ‖θ - θ0‖ / h ^ 3 *
        ((n : ℝ)⁻¹ * ∑ i, Kbar ((x1 (x i) + ⟪x2 (x i), θ0⟫) / h) * ‖x2 (x i)‖ ^ 3) := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => abs_indexKernelWeight_sub_le hK hh θ θ0 u u' (hw _)))
    (by positivity)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  ring

omit [FiniteDimensional ℝ E] in
/-- **The remainder step on the event of bounded averages**: if `‖θ − θ₀‖ ≤ C/ρ`,
`n⁻¹ ∑ᵢ ‖x₂ᵢ‖² K̄ᵢ² ≤ C h` and `n⁻¹ ∑ᵢ ‖x₂ᵢ‖⁴ ≤ C` with `h = s²`, then the entries of `H̃(θ)` and
`H̃(θ₀)` differ by at most `‖u‖‖u′‖ C² / (ρ h² s)`. -/
theorem abs_sampleAvg_indexKernelWeight_sub_le_of_bounds {w x1 : Z → ℝ} {x2 : Z → E}
    {Kd Kbar : ℝ → ℝ} (hK : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|) {h s : ℝ} (hs : 0 < s)
    (hhs : h = s ^ 2) (hw : ∀ z, |w z| ≤ 1) (θ θ0 u u' : E) {n : ℕ} (x : Fin n → Z) {C ρ : ℝ}
    (hρ : 0 < ρ) (hθ : ‖θ - θ0‖ ≤ C / ρ)
    (h1 : (n : ℝ)⁻¹ * ∑ i, ‖x2 (x i)‖ ^ 2 * Kbar ((x1 (x i) + ⟪x2 (x i), θ0⟫) / h) ^ 2 ≤
      C * h)
    (h2 : (n : ℝ)⁻¹ * ∑ i, ‖x2 (x i)‖ ^ 4 ≤ C) :
    |(n : ℝ)⁻¹ * ∑ i, indexKernelWeight w x1 x2 Kd h θ (x i) * (⟪x2 (x i), u⟫ * ⟪x2 (x i), u'⟫) -
        (n : ℝ)⁻¹ * ∑ i, indexKernelWeight w x1 x2 Kd h θ0 (x i) *
          (⟪x2 (x i), u⟫ * ⟪x2 (x i), u'⟫)| ≤
      ‖u‖ * ‖u'‖ * C ^ 2 / (ρ * (h ^ 2 * s)) := by
  have hh : 0 < h := by rw [hhs]; positivity
  have hK0 : ∀ t, 0 ≤ Kbar t := fun t => by
    have := (abs_nonneg _).trans (hK t (t + 1))
    simpa using this
  have hC : 0 ≤ C := (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by
    positivity)).trans h2
  set k : Fin n → ℝ := fun i => Kbar ((x1 (x i) + ⟪x2 (x i), θ0⟫) / h) with hk
  have havg : (n : ℝ)⁻¹ * ∑ i, k i * ‖x2 (x i)‖ ^ 3 ≤ C * s := by
    have hle : (n : ℝ)⁻¹ * ∑ i, k i * ‖x2 (x i)‖ ^ 3 ≤
        (n : ℝ)⁻¹ * ∑ i, ((‖x2 (x i)‖ ^ 2 * k i ^ 2) / s + s * ‖x2 (x i)‖ ^ 4) / 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      have := mul_le_half_div_add_mul (a := k i * ‖x2 (x i)‖) (b := ‖x2 (x i)‖ ^ 2) hs
      convert this using 1 <;> ring
    have heq : (n : ℝ)⁻¹ * ∑ i, ((‖x2 (x i)‖ ^ 2 * k i ^ 2) / s + s * ‖x2 (x i)‖ ^ 4) / 2 =
        (((n : ℝ)⁻¹ * ∑ i, ‖x2 (x i)‖ ^ 2 * k i ^ 2) / s +
          s * ((n : ℝ)⁻¹ * ∑ i, ‖x2 (x i)‖ ^ 4)) / 2 := by
      simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [heq] at hle
    refine hle.trans ?_
    have e1 : ((n : ℝ)⁻¹ * ∑ i, ‖x2 (x i)‖ ^ 2 * k i ^ 2) / s ≤ C * s := by
      rw [div_le_iff₀ hs]
      calc _ ≤ C * h := h1
        _ = C * s * s := by rw [hhs]; ring
    have e2 : s * ((n : ℝ)⁻¹ * ∑ i, ‖x2 (x i)‖ ^ 4) ≤ C * s := by
      rw [mul_comm C]; exact mul_le_mul_of_nonneg_left h2 hs.le
    linarith
  have hst : 0 ≤ (n : ℝ)⁻¹ * ∑ i, k i * ‖x2 (x i)‖ ^ 3 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (hK0 _) (by positivity))
  refine (abs_sampleAvg_indexKernelWeight_sub_le hK hh hw θ θ0 u u' x).trans ?_
  have hb1 : ‖u‖ * ‖u'‖ * ‖θ - θ0‖ / h ^ 3 ≤ ‖u‖ * ‖u'‖ * (C / ρ) / h ^ 3 := by gcongr
  calc ‖u‖ * ‖u'‖ * ‖θ - θ0‖ / h ^ 3 * ((n : ℝ)⁻¹ * ∑ i, k i * ‖x2 (x i)‖ ^ 3)
      ≤ ‖u‖ * ‖u'‖ * (C / ρ) / h ^ 3 * (C * s) := mul_le_mul hb1 havg hst (by positivity)
    _ = ‖u‖ * ‖u'‖ * C ^ 2 / (ρ * (h ^ 2 * s)) := by
        rw [hhs]
        field_simp

end Estimator

/-! ### The bias and variance steps -/

section Steps

variable {Z : Type*} [MeasurableSpace Z] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure Z} {w x1 : Z → ℝ} {x2 : Z → E}

omit [FiniteDimensional ℝ E] in
theorem measurable_indexKernelWeight (hwm : Measurable w) (hx1 : Measurable x1)
    (hx2 : Measurable x2) {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (h : ℝ) (θ : E) :
    Measurable (indexKernelWeight w x1 x2 Kd h θ) := by
  have hi : Measurable fun z => ⟪x2 z, θ⟫ :=
    (continuous_id.inner continuous_const).measurable.comp hx2
  unfold indexKernelWeight
  exact hwm.mul ((hKdm.comp ((hx1.add hi).div_const h)).div_const _)

omit [FiniteDimensional ℝ E] in
/-- **The variance step** (the weighted analogue of the variance step of Lemma MS): Chebyshev's
inequality for an entry of `H̃(θ₀)`:
`μ(ε ≤ |H̃(θ₀)(u, u′) − E|) ≤ B ∫K̇² E‖x₂‖⁴ (‖u‖‖u′‖)² / (n h³ ε²)` when `|w| ≤ 1`. -/
theorem measure_abs_sampleAvg_indexKernelWeight_sub_ge_le [IsProbabilityMeasure P]
    (hwm : Measurable w) (hx1 : Measurable x1) (hx2 : Measurable x2) (hw : ∀ z, |w z| ≤ 1)
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ v t, f v t ≤ B) (hx4 : Integrable (fun z => ‖x2 z‖ ^ 4) P) {Kd : ℝ → ℝ}
    (hKdm : Measurable Kd) (hKd2 : Integrable fun s => Kd s ^ 2) {h : ℝ} (hh : 0 < h)
    (θ0 u u' : E) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Z}
    (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) :
    μ {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n,
        indexKernelWeight w x1 x2 Kd h θ0 (X i ω) * (⟪x2 (X i ω), u⟫ * ⟪x2 (X i ω), u'⟫) -
        ∫ z, indexKernelWeight w x1 x2 Kd h θ0 z * (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P|} ≤
      ENNReal.ofReal (B * (∫ s, Kd s ^ 2) * (∫ z, ‖x2 z‖ ^ 4 ∂P) * (‖u‖ * ‖u'‖) ^ 2 /
        (n * h ^ 3 * ε ^ 2)) := by
  have hφ : Measurable (indexPt x1 x2) := measurable_indexPt hx1 hx2
  have hx22 : Measurable fun p : Bool × ℝ × E => p.2.2 := measurable_snd.comp measurable_snd
  have hn4m : Measurable fun v : E => ‖v‖ ^ 4 := continuous_norm.measurable.pow_const 4
  have hx4' : Integrable (fun p : Bool × ℝ × E => ‖p.2.2‖ ^ 4) (P.map (indexPt x1 x2)) :=
    (integrable_map_measure (hn4m.comp hx22).aestronglyMeasurable hφ.aemeasurable).2 hx4
  obtain ⟨hL2', hle'⟩ := memLp_msKernelWeight_mul_and_le hd hB hfB hx4' hKdm hKd2 hh θ0 u u'
  have hcm : Measurable fun v : E => ⟪v, u⟫ * ⟪v, u'⟫ :=
    ((continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)).measurable
  set g' : Bool × ℝ × E → ℝ := fun p => msKernelWeight Kd h θ0 p * (⟪p.2.2, u⟫ * ⟪p.2.2, u'⟫)
    with hg'
  have hg'm : Measurable g' := (measurable_msKernelWeight hKdm _ _).mul (hcm.comp hx22)
  have hL2φ : MemLp (g' ∘ indexPt x1 x2) 2 P :=
    (memLp_map_measure_iff hg'm.aestronglyMeasurable hφ.aemeasurable).1 hL2'
  set g : Z → ℝ := fun z => indexKernelWeight w x1 x2 Kd h θ0 z * (⟪x2 z, u⟫ * ⟪x2 z, u'⟫)
    with hgdef
  have hgeq : ∀ z, g z = w z * (g' ∘ indexPt x1 x2) z := fun z => by
    simp only [hgdef, hg', Function.comp_apply, indexKernelWeight_eq, mul_assoc]
    rfl
  have hgle : ∀ z, |g z| ≤ |(g' ∘ indexPt x1 x2) z| := fun z => by
    rw [hgeq, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hw z)
  have hgm : Measurable g :=
    (measurable_indexKernelWeight hwm hx1 hx2 hKdm _ _).mul (hcm.comp hx2)
  have hL2 : MemLp g 2 P := hL2φ.of_le hgm.aestronglyMeasurable
    (Eventually.of_forall fun z => by simp only [Real.norm_eq_abs]; exact hgle z)
  have hint2 : ∫ z, g z ^ 2 ∂P ≤ ∫ p, g' p ^ 2 ∂(P.map (indexPt x1 x2)) := by
    rw [integral_map hφ.aemeasurable (hg'm.pow_const 2).aestronglyMeasurable]
    refine integral_mono ((memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).1 hL2)
      ((memLp_two_iff_integrable_sq (hg'm.comp hφ).aestronglyMeasurable).1 hL2φ) fun z => ?_
    have := hgle z
    rw [← sq_abs, ← sq_abs (g' (indexPt x1 x2 z))]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hm4 : ∫ p, ‖p.2.2‖ ^ 4 ∂(P.map (indexPt x1 x2)) = ∫ z, ‖x2 z‖ ^ 4 ∂P := by
    have hm' : Measurable fun p : Bool × ℝ × E => ‖p.2.2‖ ^ 4 := hn4m.comp hx22
    rw [integral_map hφ.aemeasurable hm'.aestronglyMeasurable]
    rfl
  rw [hm4] at hle'
  refine (measure_abs_sampleAvg_sub_ge_le hX hlawn hgm hL2 hε hn).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  generalize B * (∫ s, Kd s ^ 2) * (∫ z, ‖x2 z‖ ^ 4 ∂P) * (‖u‖ * ‖u'‖) ^ 2 = V at hle' ⊢
  calc (∫ z, g z ^ 2 ∂P) / (n * ε ^ 2) ≤ V / h ^ 3 / (n * ε ^ 2) :=
        div_le_div_of_nonneg_right (hint2.trans hle') (by positivity)
    _ = V / (n * h ^ 3 * ε ^ 2) := by field_simp

omit [FiniteDimensional ℝ E] in
/-- **The remainder event in probability**: Markov's inequality for the average of
`‖x₂ᵢ‖² K̄((x₁ᵢ + ⟪x₂ᵢ, θ₀⟫)/h)²`: `μ(C h < ·) ≤ B ∫K̄² E‖x₂‖² / C`. -/
theorem measure_lt_sampleAvg_indexKbar_le [IsProbabilityMeasure P] (hx1 : Measurable x1)
    (hx2 : Measurable x2) {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B) (hx2i : Integrable (fun z => ‖x2 z‖ ^ 2) P)
    {Kbar : ℝ → ℝ} (hKbarm : Measurable Kbar) (hKbar2 : Integrable fun s => Kbar s ^ 2)
    {h : ℝ} (hh : 0 < h) (θ0 : E) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 0 < n) :
    μ {ω | C * h < (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖x2 (X i ω)‖ ^ 2 * Kbar ((x1 (X i ω) + ⟪x2 (X i ω), θ0⟫) / h) ^ 2} ≤
      ENNReal.ofReal (B * (∫ s, Kbar s ^ 2) * (∫ z, ‖x2 z‖ ^ 2 ∂P) / C) := by
  have hφ : Measurable (indexPt x1 x2) := measurable_indexPt hx1 hx2
  have hx22 : Measurable fun p : Bool × ℝ × E => p.2.2 := measurable_snd.comp measurable_snd
  have hn2m : Measurable fun v : E => ‖v‖ ^ 2 := continuous_norm.measurable.pow_const 2
  have hi0 : Measurable fun v : E => ⟪v, θ0⟫ := (continuous_id.inner continuous_const).measurable
  have hx2' : Integrable (fun p : Bool × ℝ × E => ‖p.2.2‖ ^ 2) (P.map (indexPt x1 x2)) :=
    (integrable_map_measure (hn2m.comp hx22).aestronglyMeasurable hφ.aemeasurable).2 hx2i
  set F' : Bool × ℝ × E → ℝ := fun p => ‖p.2.2‖ ^ 2 * Kbar ((p.2.1 + ⟪p.2.2, θ0⟫) / h) ^ 2
    with hF'
  have hF'm : Measurable F' :=
    (hn2m.comp hx22).mul ((hKbarm.comp (((measurable_fst.comp measurable_snd).add
      (hi0.comp hx22)).div_const _)).pow_const 2)
  have hF'i : Integrable F' (P.map (indexPt x1 x2)) :=
    integrable_kernel_mul hd hB hfB hn2m hx2' (hKbarm.pow_const 2) hKbar2 θ0 hh
  have hF'int := integral_kernel_le hd hB hfB hn2m (fun v => by positivity) hx2'
    (hKbarm.pow_const 2) (fun s => sq_nonneg _) hKbar2 θ0 hh
  have hFi : Integrable (F' ∘ indexPt x1 x2) P :=
    (integrable_map_measure hF'm.aestronglyMeasurable hφ.aemeasurable).1 hF'i
  have hm' : Measurable fun p : Bool × ℝ × E => ‖p.2.2‖ ^ 2 := hn2m.comp hx22
  rw [integral_map hφ.aemeasurable hF'm.aestronglyMeasurable,
    integral_map hφ.aemeasurable hm'.aestronglyMeasurable] at hF'int
  refine (measure_lt_sampleAvg_le_ofReal hX hlawn (hF'm.comp hφ)
    (fun z => mul_nonneg (by positivity) (sq_nonneg _)) hFi hn (mul_pos hC hh)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have e2 : ∫ z, ‖(indexPt x1 x2 z).2.2‖ ^ 2 ∂P = ∫ z, ‖x2 z‖ ^ 2 ∂P := rfl
  rw [e2] at hF'int
  generalize ∫ s, Kbar s ^ 2 = IK at hF'int ⊢
  generalize ∫ z, ‖x2 z‖ ^ 2 ∂P = m2 at hF'int ⊢
  have e3 : ∫ z, (F' ∘ indexPt x1 x2) z ∂P = ∫ z, F' (indexPt x1 x2 z) ∂P := rfl
  rw [e3]
  generalize ∫ z, F' (indexPt x1 x2 z) ∂P = I at hF'int ⊢
  calc I / (C * h) ≤ B * h * IK * m2 / (C * h) :=
        div_le_div_of_nonneg_right hF'int (by positivity)
    _ = B * IK * m2 / C := by field_simp

/-- **The bias step** (the weighted analogue of the bias step of Lemma MS): the mean of an entry
of `H̃(θ₀)` converges to the corresponding entry of `indexHess Q κ′ θ₀`, `Q` the law of `x₂`,
`E[w K̇ₕ(x₁ + ⟪x₂, θ₀⟫) ⟪x₂, u⟫⟪x₂, u′⟫] → indexHess Q κ′ θ₀ (u, u′)` as `h ↓ 0`, where `κ` is
the signed conditional density `κ(v, t) = E[w | x₁ = t, x₂ = v] f(t | v)`. The proof transfers
the statement for the Bool-labelled law with `P(b = 1 | z) = (1 + w(z))/2`, which has the same
signed density and the same law of `(x₁, x₂)`, to `P`. -/
theorem tendsto_integral_indexKernelWeight_mul [IsProbabilityMeasure P] (hwm : Measurable w)
    (hx1 : Measurable x1) (hx2 : Measurable x2) (hw : ∀ z, |w z| ≤ 1) {f : E → ℝ → ℝ}
    (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ v t, f v t ≤ B) (hx2i : Integrable (fun z => ‖x2 z‖ ^ 2) P)
    {κ κ' : E → ℝ → ℝ} {θ0 : E} {η Bκ Bκ' : ℝ} (hη : 0 < η)
    (hκ : HasSignedIndexDensity P w x1 x2 κ)
    (hκm : Measurable (Function.uncurry κ)) (hκ'm : Measurable (Function.uncurry κ'))
    (hκB : ∀ v t, |κ v t| ≤ Bκ)
    (hderiv : ∀ᵐ v ∂(P.map x2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ → HasDerivAt (κ v) (κ' v t) t)
    (hbound' : ∀ᵐ v ∂(P.map x2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ → |κ' v t| ≤ Bκ')
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (hKd1 : Integrable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (u u' : E) :
    Tendsto (fun n => ∫ z, indexKernelWeight w x1 x2 Kd (h n) θ0 z * (⟪x2 z, u⟫ * ⟪x2 z, u'⟫)
      ∂P) atTop (𝓝 (indexHess (P.map x2) κ' θ0 u u')) := by
  have := isProbabilityMeasure_signMix (P := P) hwm hx1 hx2 hw
  have hφ : Measurable (indexPt x1 x2) := measurable_indexPt hx1 hx2
  have hx22 : Measurable fun p : Bool × ℝ × E => p.2.2 := measurable_snd.comp measurable_snd
  have hn2m : Measurable fun v : E => ‖v‖ ^ 2 := continuous_norm.measurable.pow_const 2
  have hmapx2 := map_x2_signMix (P := P) hwm hx1 hx2 hw
  have hx2M : Integrable (fun p : Bool × ℝ × E => ‖p.2.2‖ ^ 2) (signMix P w x1 x2) := by
    have e : (fun p : Bool × ℝ × E => ‖p.2.2‖ ^ 2) = (fun v : E => ‖v‖ ^ 2) ∘ fun p => p.2.2 :=
      rfl
    rw [e, ← integrable_map_measure hn2m.aestronglyMeasurable hx22.aemeasurable, hmapx2,
      integrable_map_measure hn2m.aestronglyMeasurable hx2.aemeasurable]
    exact hx2i
  have hlim := tendsto_integral_msKernelWeight_mul (hasMsCondDensity_signMix hwm hx1 hx2 hw hd)
    hB hfB hx2M hη (hasSignedIndexDensity_signMix hwm hx1 hx2 hw hκ hκm) hκm hκ'm hκB
    (by rw [hmapx2]; exact hderiv) (by rw [hmapx2]; exact hbound') hKdm hKd1 hKdu hK0 hK1 hh0
    hh u u'
  rw [hmapx2] at hlim
  refine hlim.congr fun n => ?_
  set c : E → ℝ := fun v => ⟪v, u⟫ * ⟪v, u'⟫ with hc
  have hcm : Measurable c :=
    ((continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)).measurable
  have hcb : ∀ v, |c v| ≤ ‖u‖ * ‖u'‖ * ‖v‖ ^ 2 := fun v => by
    simp only [hc, abs_mul]
    calc |⟪v, u⟫| * |⟪v, u'⟫| ≤ (‖v‖ * ‖u‖) * (‖v‖ * ‖u'‖) :=
          mul_le_mul (abs_real_inner_le_norm v u) (abs_real_inner_le_norm v u') (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hFi : Integrable (fun p : Bool × ℝ × E => c p.2.2 / h n ^ 2) (P.map (indexPt x1 x2)) := by
    have hx2' : Integrable (fun p : Bool × ℝ × E => ‖p.2.2‖ ^ 2) (P.map (indexPt x1 x2)) :=
      (integrable_map_measure (hn2m.comp hx22).aestronglyMeasurable hφ.aemeasurable).2 hx2i
    refine ((hx2'.const_mul (‖u‖ * ‖u'‖)).div_const (h n ^ 2)).mono'
      ((hcm.comp hx22).div_const _).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have hp : (0 : ℝ) < h n ^ 2 := by have := hh0 n; positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hcb _) hp.le
  have hKi := integrable_kernel_mul hd hB hfB ((hcm.div_const (h n ^ 2))) hFi hKdm hKd1 θ0 (hh0 n)
  have hi0 : Measurable fun v : E => ⟪v, θ0⟫ := (continuous_id.inner continuous_const).measurable
  set G : ℝ × E → ℝ := fun q => Kd ((q.1 + ⟪q.2, θ0⟫) / h n) / h n ^ 2 * c q.2 with hG
  have hGm : Measurable G :=
    ((hKdm.comp ((measurable_fst.add (hi0.comp measurable_snd)).div_const _)).div_const _).mul
      (hcm.comp measurable_snd)
  have hGi : Integrable (fun z => G (x1 z, x2 z)) P := by
    have h1 := (integrable_map_measure (hKi.aestronglyMeasurable) hφ.aemeasurable).1 hKi
    refine h1.congr (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, indexPt, hG]
    ring
  have key := integral_boolSign_mul_signMix hwm hx1 hx2 hw hGm hGi
  simp only [hG, msKernelWeight, indexKernelWeight, hc] at key ⊢
  simp only [mul_assoc] at key ⊢
  exact key

end Steps

/-! ### Consistency of the weighted kernel Hessian estimator -/

section Consistency

variable {Z : Type*} [MeasurableSpace Z] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Consistency of the weighted kernel Hessian estimator, entrywise**: under the conditions of
`tendstoOuterProb_indexKernelHess`, for all `u, u′ ∈ E`,
`H̃ₙ(u, u′) → −indexHess Q κ′ θ₀ (u, u′)` in outer probability. -/
theorem tendsto_measure_indexKernelHess_apply (P : Measure Z) [IsProbabilityMeasure P]
    {w x1 : Z → ℝ} {x2 : Z → E} (hwm : Measurable w) (hx1 : Measurable x1)
    (hx2m : Measurable x2) (hw : ∀ z, |w z| ≤ 1)
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ v t, f v t ≤ B) (hx4 : Integrable (fun z => ‖x2 z‖ ^ 4) P)
    {κ κ' : E → ℝ → ℝ} {θ0 : E} {η Bκ Bκ' : ℝ} (hη : 0 < η)
    (hκ : HasSignedIndexDensity P w x1 x2 κ)
    (hκm : Measurable (Function.uncurry κ)) (hκ'm : Measurable (Function.uncurry κ'))
    (hκB : ∀ v t, |κ v t| ≤ Bκ)
    (hderiv : ∀ᵐ v ∂(P.map x2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ → HasDerivAt (κ v) (κ' v t) t)
    (hbound' : ∀ᵐ v ∂(P.map x2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ → |κ' v t| ≤ Bκ')
    {Kd Kbar : ℝ → ℝ} (hKd1 : Integrable Kd) (hKdu : Integrable fun s => s * Kd s)
    (hKd2 : Integrable fun s => Kd s ^ 2) (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    (hKbar : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|) (hKbarm : Measurable Kbar)
    (hKbar2 : Integrable fun s => Kbar s ^ 2)
    {h r : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n ^ 3) atTop atTop)
    (hrh : Tendsto (fun n => r n * (h n ^ 2 * Real.sqrt (h n))) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    (u u' : E) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε <
      |indexKernelHess w x1 x2 Kd (h n) (θhat n ω) (fun i : Fin n => X i ω) u u' -
        (-indexHess (P.map x2) κ' θ0) u u'|}) atTop (𝓝 0) := by
  have hKdm : Measurable Kd := (continuous_of_abs_sub_le_mul hKbar).measurable
  have hn2m : Measurable fun v : E => ‖v‖ ^ 2 := continuous_norm.measurable.pow_const 2
  have hn4m : Measurable fun v : E => ‖v‖ ^ 4 := continuous_norm.measurable.pow_const 4
  have hx2 : Integrable (fun z => ‖x2 z‖ ^ 2) P := by
    refine (hx4.add (integrable_const 1)).mono' (hn2m.comp hx2m).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    show ‖x2 z‖ ^ 2 ≤ ‖x2 z‖ ^ 4 + 1
    nlinarith [sq_nonneg (‖x2 z‖ ^ 2 - 1)]
  have hbias := tendsto_integral_indexKernelWeight_mul hwm hx1 hx2m hw hd hB hfB hx2 hη hκ hκm
    hκ'm hκB hderiv hbound' hKdm hKd1 hKdu hK0 hK1 hh0 hh u u'
  simp only [_root_.neg_apply, sub_neg_eq_add]
  generalize indexHess (P.map x2) κ' θ0 u u' = Hq at hbias ⊢
  -- opaque constants
  obtain ⟨cu, hcu⟩ : ∃ c : ℝ, ‖u‖ * ‖u'‖ = c := ⟨_, rfl⟩
  have hcu0 : 0 ≤ cu := by rw [← hcu]; positivity
  obtain ⟨A, hAdef⟩ : ∃ a : ℝ, B * (∫ s, Kbar s ^ 2) * (∫ z, ‖x2 z‖ ^ 2 ∂P) = a := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [← hAdef]
    exact mul_nonneg (mul_nonneg hB (integral_nonneg fun s => sq_nonneg _))
      (integral_nonneg fun z => by positivity)
  obtain ⟨m4, hm4⟩ : ∃ a : ℝ, (∫ z, ‖x2 z‖ ^ 4 ∂P) = a := ⟨_, rfl⟩
  have hm40 : 0 ≤ m4 := by rw [← hm4]; exact integral_nonneg fun z => by positivity
  obtain ⟨Cv, hCv⟩ : ∃ a : ℝ,
      B * (∫ s, Kd s ^ 2) * (∫ z, ‖x2 z‖ ^ 4 ∂P) * (‖u‖ * ‖u'‖) ^ 2 = a := ⟨_, rfl⟩
  refine MEstimators.tendsto_of_forall_eventually_le (μ := fun _ : ℕ => μ) fun e he => ?_
  have hδ0 : 0 < e / 4 := by positivity
  obtain ⟨K, hK⟩ := hrate (e / 4) hδ0
  obtain ⟨C, hC1, hCK, hCa, hCb⟩ : ∃ C : ℝ, 1 ≤ C ∧ K ≤ C ∧ A / C ≤ e / 4 ∧ m4 / C ≤ e / 4 := by
    refine ⟨max K 1 + A / (e / 4) + m4 / (e / 4), ?_, ?_, ?_, ?_⟩
    · have : 0 ≤ A / (e / 4) := by positivity
      have : 0 ≤ m4 / (e / 4) := by positivity
      linarith [le_max_right K 1]
    · have : 0 ≤ A / (e / 4) := by positivity
      have : 0 ≤ m4 / (e / 4) := by positivity
      linarith [le_max_left K 1]
    · have hpos : 0 < max K 1 + A / (e / 4) + m4 / (e / 4) := by
        have : 0 ≤ m4 / (e / 4) := by positivity
        have : 0 ≤ A / (e / 4) := by positivity
        linarith [le_max_right K 1]
      rw [div_le_iff₀ hpos]
      have h1 : A = A / (e / 4) * (e / 4) := by field_simp
      have : 0 ≤ m4 / (e / 4) := by positivity
      nlinarith [le_max_right K 1]
    · have hpos : 0 < max K 1 + A / (e / 4) + m4 / (e / 4) := by
        have : 0 ≤ m4 / (e / 4) := by positivity
        have : 0 ≤ A / (e / 4) := by positivity
        linarith [le_max_right K 1]
      rw [div_le_iff₀ hpos]
      have h1 : m4 = m4 / (e / 4) * (e / 4) := by field_simp
      have : 0 ≤ A / (e / 4) := by positivity
      nlinarith [le_max_right K 1]
  have hC0 : 0 < C := by linarith
  have E3 : ∀ᶠ n in atTop, |∫ z, indexKernelWeight w x1 x2 Kd (h n) θ0 z *
      (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P - Hq| < ε / 3 := by
    have := (Metric.tendsto_nhds.1 hbias) (ε / 3) (by positivity)
    simpa [Real.dist_eq] using this
  have E4 : ∀ᶠ n in atTop, 3 * cu * C ^ 2 / ε + 1 ≤ r n * (h n ^ 2 * Real.sqrt (h n)) :=
    hrh.eventually_ge_atTop _
  have E5 : ∀ᶠ n : ℕ in atTop, Cv / (e / 4 * (ε / 3) ^ 2) ≤ (n : ℝ) * h n ^ 3 :=
    hnh.eventually_ge_atTop _
  filter_upwards [hK, eventually_gt_atTop 0, E3, E4, E5] with n h1 h2 h3 h4 h5
  have hn0 : 0 < h n := hh0 n
  have hsq : 0 < Real.sqrt (h n) := Real.sqrt_pos.2 hn0
  have hD : 0 < h n ^ 2 * Real.sqrt (h n) := by positivity
  have hr0 : 0 < r n := by
    have : 0 < 3 * cu * C ^ 2 / ε + 1 := by positivity
    exact pos_of_mul_pos_left (lt_of_lt_of_le this h4) hD.le
  have hbnd : cu * C ^ 2 / (r n * (h n ^ 2 * Real.sqrt (h n))) ≤ ε / 3 := by
    rw [div_le_iff₀ (mul_pos hr0 hD)]
    have : 3 * cu * C ^ 2 / ε ≤ r n * (h n ^ 2 * Real.sqrt (h n)) := by linarith
    rw [div_le_iff₀ hε] at this
    nlinarith
  -- the four events
  have hmA2 := measure_lt_sampleAvg_indexKbar_le hx1 hx2m hd hB hfB hx2 hKbarm hKbar2 hn0 θ0 hX
    hlawn hC0 h2
  rw [hAdef] at hmA2
  have hmA3 := measure_lt_sampleAvg_le_ofReal hX hlawn (hn4m.comp hx2m)
    (fun z => pow_nonneg (norm_nonneg _) 4) hx4 h2 hC0
  have hm4' : ∫ z, ((fun v : E => ‖v‖ ^ 4) ∘ x2) z ∂P = m4 := hm4
  rw [hm4'] at hmA3
  have hmV := measure_abs_sampleAvg_indexKernelWeight_sub_ge_le hwm hx1 hx2m hw hd hB hfB hx4
    hKdm hKd2 hn0 θ0 u u' hX hlawn (show (0 : ℝ) < ε / 3 by positivity) h2
  rw [hCv] at hmV
  have hVle : Cv / (n * h n ^ 3 * (ε / 3) ^ 2) ≤ e / 4 := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h5
    nlinarith
  set A1 := {ω | K < |r n * ‖θhat n ω - θ0‖|} with hA1
  set A2 := {ω | C * h n < (n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖x2 (X i ω)‖ ^ 2 * Kbar ((x1 (X i ω) + ⟪x2 (X i ω), θ0⟫) / h n) ^ 2} with hA2
  set A3 := {ω | C < (n : ℝ)⁻¹ * ∑ i : Fin n, ((fun v : E => ‖v‖ ^ 4) ∘ x2) (X i ω)} with hA3
  set V := {ω | ε / 3 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n,
    indexKernelWeight w x1 x2 Kd (h n) θ0 (X i ω) * (⟪x2 (X i ω), u⟫ * ⟪x2 (X i ω), u'⟫) -
    ∫ z, indexKernelWeight w x1 x2 Kd (h n) θ0 z * (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P|} with hV
  have hsub : {ω | ε < |indexKernelHess w x1 x2 Kd (h n) (θhat n ω) (fun i : Fin n => X i ω) u u'
      + Hq|} ⊆ A1 ∪ A2 ∪ A3 ∪ V := by
    intro ω hω
    by_contra hcon
    simp only [hA1, hA2, hA3, hV, mem_union, not_or, mem_ofPred_eq, not_lt, not_le,
      Function.comp_apply] at hcon
    obtain ⟨⟨⟨ha1, ha2⟩, ha3⟩, hv⟩ := hcon
    have hθ : ‖θhat n ω - θ0‖ ≤ C / r n := by
      rw [le_div_iff₀ hr0, mul_comm]
      exact (le_abs_self _).trans (ha1.trans hCK)
    have hTdiff := abs_sampleAvg_indexKernelWeight_sub_le_of_bounds hKbar hsq
      (Real.sq_sqrt hn0.le).symm hw (θhat n ω) θ0 u u' (fun i : Fin n => X i ω) hr0 hθ ha2 ha3
    rw [hcu] at hTdiff
    rw [mem_ofPred_eq, indexKernelHess_apply] at hω
    generalize (n : ℝ)⁻¹ * ∑ i : Fin n, indexKernelWeight w x1 x2 Kd (h n) (θhat n ω) (X i ω) *
      (⟪x2 (X i ω), u⟫ * ⟪x2 (X i ω), u'⟫) = T1 at hω hTdiff
    generalize (n : ℝ)⁻¹ * ∑ i : Fin n, indexKernelWeight w x1 x2 Kd (h n) θ0 (X i ω) *
      (⟪x2 (X i ω), u⟫ * ⟪x2 (X i ω), u'⟫) = T0 at hv hTdiff
    generalize ∫ z, indexKernelWeight w x1 x2 Kd (h n) θ0 z * (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P = m
      at hv h3
    have hTd := hTdiff.trans hbnd
    have e1 : -T1 + Hq = -(T1 - Hq) := by ring
    rw [e1, abs_neg] at hω
    have ht1 := abs_sub_le T1 T0 Hq
    have ht2 := abs_sub_le T0 m Hq
    linarith
  calc μ {ω | ε < |indexKernelHess w x1 x2 Kd (h n) (θhat n ω) (fun i : Fin n => X i ω) u u'
        + Hq|}
      ≤ μ (A1 ∪ A2 ∪ A3 ∪ V) := measure_mono hsub
    _ ≤ μ A1 + μ A2 + μ A3 + μ V := by
        refine (measure_union_le _ _).trans ?_
        gcongr
        refine (measure_union_le _ _).trans ?_
        gcongr
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (e / 4) + ENNReal.ofReal (e / 4) + ENNReal.ofReal (e / 4) +
        ENNReal.ofReal (e / 4) := by
        gcongr
        · exact hmA2.trans (ENNReal.ofReal_le_ofReal hCa)
        · exact hmA3.trans (ENNReal.ofReal_le_ofReal hCb)
        · exact hmV.trans (ENNReal.ofReal_le_ofReal hVle)
    _ = ENNReal.ofReal e := by
        rw [← ENNReal.ofReal_add hδ0.le hδ0.le, ← ENNReal.ofReal_add (by positivity) hδ0.le,
          ← ENNReal.ofReal_add (by positivity) hδ0.le]
        ring_nf

/-- **Consistency of the weighted kernel Hessian estimator** (the weighted single-index form of
Lemma MS (i) of Cattaneo, Jansson and Nagasawa (2020), Supplemental Material, p. 16):
`H̃ₙ = −n⁻¹ ∑ᵢ w(zᵢ) K̇ₕₙ(x₁ᵢ + ⟪x₂ᵢ, θ̂ₙ⟫) x₂ᵢx₂ᵢ′ →_P −indexHess Q κ′ θ₀` in operator norm, in
outer probability, for any weight with `|w| ≤ 1`.

**Conditions.** Those of `tendstoOuterProb_msKernelHess` with `2y − 1` replaced by `w(z)` and
`κ` the signed conditional density of `w` (`HasSignedIndexDensity P w x1 x2 κ`):
a conditional density of `x₁` given `x₂` bounded by `B`; `κ` jointly measurable with
`|κ| ≤ B_κ`, `κ(v, ·)` differentiable with `|κ′| ≤ B_κ′` on the band `|t + ⟪v, θ₀⟫| < η‖v‖`;
`E‖x₂‖⁴ < ∞`; Condition K in the form of `tendstoOuterProb_msKernelHess`; `hₙ > 0`, `hₙ → 0`,
`nhₙ³ → ∞`, `rₙhₙ^{5/2} → ∞`; `rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)`.

**Literature input.** None.

**Non-vacuity.** `tendstoOuterProb_pmsKernelHess_pmsExample` (`w = Y₂ − Y₁`, `d = 2`). -/
theorem tendstoOuterProb_indexKernelHess (P : Measure Z) [IsProbabilityMeasure P]
    {w x1 : Z → ℝ} {x2 : Z → E} (hwm : Measurable w) (hx1 : Measurable x1)
    (hx2m : Measurable x2) (hw : ∀ z, |w z| ≤ 1)
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ v t, f v t ≤ B) (hx4 : Integrable (fun z => ‖x2 z‖ ^ 4) P)
    {κ κ' : E → ℝ → ℝ} {θ0 : E} {η Bκ Bκ' : ℝ} (hη : 0 < η)
    (hκ : HasSignedIndexDensity P w x1 x2 κ)
    (hκm : Measurable (Function.uncurry κ)) (hκ'm : Measurable (Function.uncurry κ'))
    (hκB : ∀ v t, |κ v t| ≤ Bκ)
    (hderiv : ∀ᵐ v ∂(P.map x2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ → HasDerivAt (κ v) (κ' v t) t)
    (hbound' : ∀ᵐ v ∂(P.map x2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ → |κ' v t| ≤ Bκ')
    {Kd Kbar : ℝ → ℝ} (hKd1 : Integrable Kd) (hKdu : Integrable fun s => s * Kd s)
    (hKd2 : Integrable fun s => Kd s ^ 2) (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    (hKbar : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|) (hKbarm : Measurable Kbar)
    (hKbar2 : Integrable fun s => Kbar s ^ 2)
    {h r : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n ^ 3) atTop atTop)
    (hrh : Tendsto (fun n => r n * (h n ^ 2 * Real.sqrt (h n))) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖) :
    TendstoOuterProb μ
      (fun n ω => indexKernelHess w x1 x2 Kd (h n) (θhat n ω) fun i : Fin n => X i ω)
      atTop fun _ => -indexHess (P.map x2) κ' θ0 :=
  tendstoOuterProb_bilin_of_entries (stdOrthonormalBasis ℝ E) fun _ _ _ hε =>
    tendsto_measure_indexKernelHess_apply P hwm hx1 hx2m hw hd hB hfB hx4 hη hκ hκm hκ'm hκB
      hderiv hbound' hKd1 hKdu hKd2 hK0 hK1 hKbar hKbarm hKbar2 hh0 hh hnh hrh hX hlawn hrate
      _ _ hε

end Consistency

end CubeRoot

end EmpiricalProcess
