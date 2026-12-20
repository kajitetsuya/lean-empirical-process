/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootBootstrapFidi
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.4: empirical risk minimization

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 4.4 (p. 2214), and its Supplemental
Material, Section A.5 (Condition ERM and Corollary ERM, pp. 24–25).

The empirical risk minimizer of Mohammadi and van de Geer (2005) with a univariate feature and
`d = 1`: the classifier `h_θ(x) = −1` for `x < θ`, `h_θ(x) = 1` for `x ≥ θ`, the criterion
`m_ERM(z, θ) = −1(h_θ(x) ≠ y)` for `z = (y, x)`, `qₙ = 1` and `rₙ = n^{1/3}`. This file verifies
Condition CRA (i)–(v) (p. 2209) for this criterion from primitive conditions on the law of `z`,
and obtains a nondegenerate instance of Theorem 1, display (9) (p. 2210), from the version of
display (9) proved from Condition CRA for i.i.d. data,
`EmpiricalProcess.CubeRoot.weakConv_estimator_argmax_of_CRA_iid`.

## Main declarations

* `ermCrit`: the criterion `m_ERM`, with `ermCrit_eq`:
  `m(z, θ) = −σ(y) 1(x < θ) − 1(y = −1)`, `σ(y) = ±1`.
* `integral_ermCrit`: `M₀(θ) = B(θ) − A(θ) − P(y = −1)`, with `A(θ) = P(y = 1, x < θ)`,
  `B(θ) = P(y = −1, x < θ)` (`ermA`, `ermB`); `integral_ermCrit_sub_mul_sub`: the covariance
  integrand of Condition CRA (iv) in terms of `F(θ) = P(x < θ)` (`ermF`).
* `neg_of_isLocalMax_of_hasDerivAt`: the second-order necessary condition, giving
  `H₀ = −M₀''(θ₀) > 0` from `M₀''(θ₀) ≠ 0` at the maximizer.
* `card_le_two_of_shatters_subgraph_ermCrit` and
  `exists_uniformEntropyIntegral_incrClass_ermCrit_le`: the subgraphs of the increments
  `m(·, θ) − m(·, θ₀)` shatter no three points, hence the uniform entropy bound of Condition
  CRA (iii) (van der Vaart and Wellner (2023), Theorem 2.6.7, p. 206).
* `exists_countable_leftApprox`, `exists_countable_approx_cubeRootClass_ermCrit` and
  `measurable_indepSignedSup_of_approx`: pointwise separability of the localized classes and
  the measurability hypothesis of the asymptotic equicontinuity argument.
* `weakConv_ermEstimator_argmax`: **Theorem 1, display (9), for empirical risk minimization**:
  `n^{1/3}(θ̂ₙ − θ₀) ⇝ argmax_s {G₀(s) − ½H₀s²}`, `G₀` a two-sided Brownian motion with
  variance parameter `f(θ₀)`.
* `exists_isMaxOn_sampleMean_ermCrit`, `ermEstimator`, `tendsto_near_ermEstimator`: exact
  maximizers exist and satisfy the near-maximization hypothesis.
* `ermExample`, `ermExample_conditions`, `weakConv_ermExample_argmax`: `x ~ Uniform[0, 1]`,
  `P(y = 1 | x) = x` satisfies all primitive conditions, with `θ₀ = 1/2` and `H₀ = 2`, and
  display (9) holds for it given only the literature hypotheses.

## Deviations

* The label `y ∈ {−1, 1}` is coded as a `Bool`, and the feature takes values in `ℝ` (the paper:
  support `[0, 1]`); `Θ` is any compact set containing a ball around `θ₀` (the paper: `[0, 1]`).
* Condition ERM is used in the weaker form stated in the docstring of
  `weakConv_ermEstimator_argmax`: conditions on `F` and on `B − A` near `θ₀` (implied by the
  smoothness of `f` and of `P(y = 1 | x)`), continuity of `F` and unique maximization;
  `P(0) < 1/2` is not used.

## Literature input

Pollard (1989, Theorem 4.2) enters as the hypotheses `hmax0`, `hmax` (as in
`weakConv_estimator_argmax_of_CRA_iid`); it is proved for these classes in
`exists_pollard_ermCrit` (`EmpiricalProcess.Literature.CubeRootPollard`). The limit process (a
two-sided Brownian motion with an a.s. unique maximizer of `G₀(s) − ½H₀s²`, Kim and Pollard
(1990), Lemma 2.6) enters through its properties here. Such a process is constructed in
`exists_twoSidedBrownianMotion_limit` (`EmpiricalProcess.Probability.BrownianContinuous`), and
`weakConv_ermEstimator_argmax_of_pollard`, `weakConv_ermExample_argmax_of_pollard`
(`EmpiricalProcess.Literature.CubeRootExamplesBM`) discharge these hypotheses with it.

## Not formalized

* Display (10) (the reshaped bootstrap) for this example is in
  `EmpiricalProcess.Literature.CubeRootExamplesBootstrap`, with the numerical derivative estimator
  of `H₀` (Section 3.1); the plug-in estimator of p. 24 is not formalized.
* The panel and conditional maximum score examples of Section 4 and `d > 1` for empirical risk
  minimization. The maximum score example is in `EmpiricalProcess.Literature.CubeRootMaxScore`
  (`d = 1`, displays (9) and (10)), `EmpiricalProcess.Literature.CubeRootMaxScoreMulti`
  (`d ≥ 1`, display (9)) and `EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrap`
  (`d ≥ 1`, display (10)).
-/

namespace EmpiricalProcess

/-- `σ(b)² = 1` for the sign `σ(b) = ±1` of a Boolean. -/
theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp

namespace CubeRoot

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### The criterion -/

section Criterion

/-- The misclassification event `{h_θ(x) ≠ y}` of the threshold classifier `h_θ(x) = −1` for
`x < θ`, `h_θ(x) = 1` for `x ≥ θ` (Section 4.4, p. 2214, with `d = 1`). The observation is
`z = (y, x)` with the label `y ∈ {−1, 1}` coded as a `Bool` (`true` for `y = 1`). -/
def ermMisclass (θ : ℝ) : Set (Bool × ℝ) :=
  {z | z.1 = true ∧ z.2 < θ} ∪ {z | z.1 = false ∧ θ ≤ z.2}

/-- The criterion `m_ERM(z, θ) = −1(h_θ(x) ≠ y)` of Section 4.4 (p. 2214). -/
noncomputable def ermCrit (θ : ℝ) (z : Bool × ℝ) : ℝ := -(ermMisclass θ).indicator 1 z

/-- The left half-line indicator `x ↦ 1(x < a)`. -/
noncomputable def ltInd (a x : ℝ) : ℝ := (Iio a).indicator 1 x

theorem ltInd_of_lt {a x : ℝ} (h : x < a) : ltInd a x = 1 := by
  simp [ltInd, indicator_of_mem (show x ∈ Iio a from h)]

theorem ltInd_of_le {a x : ℝ} (h : a ≤ x) : ltInd a x = 0 := by
  simp [ltInd, indicator_of_notMem (show x ∉ Iio a from not_lt.2 h)]

theorem ltInd_mul (a b x : ℝ) : ltInd a x * ltInd b x = ltInd (min a b) x := by
  rcases lt_or_ge x a with ha | ha <;> rcases lt_or_ge x b with hb | hb
  · rw [ltInd_of_lt ha, ltInd_of_lt hb, ltInd_of_lt (lt_min ha hb)]; ring
  · rw [ltInd_of_le hb, ltInd_of_le ((min_le_right a b).trans hb)]; ring
  · rw [ltInd_of_le ha, ltInd_of_le ((min_le_left a b).trans ha)]; ring
  · rw [ltInd_of_le ha, ltInd_of_le ((min_le_left a b).trans ha)]; ring

theorem ltInd_nonneg (a x : ℝ) : 0 ≤ ltInd a x := by
  unfold ltInd; exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem ltInd_le_one (a x : ℝ) : ltInd a x ≤ 1 := by
  unfold ltInd; exact indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (le_of_eq rfl)

theorem ltInd_mono {a b : ℝ} (h : a ≤ b) (x : ℝ) : ltInd a x ≤ ltInd b x := by
  rcases lt_or_ge x a with ha | ha
  · rw [ltInd_of_lt ha, ltInd_of_lt (ha.trans_le h)]
  · rw [ltInd_of_le ha]; exact ltInd_nonneg _ _

theorem measurable_ltInd_comp_snd (a : ℝ) : Measurable fun z : Bool × ℝ => ltInd a z.2 :=
  (measurable_const.indicator measurableSet_Iio).comp measurable_snd

/-- `m_ERM(z, θ) = −σ(y) 1(x < θ) − 1(y = −1)`, with `σ(y) = ±1` the sign of the label. -/
theorem ermCrit_eq (θ : ℝ) (z : Bool × ℝ) :
    ermCrit θ z = -boolSign z.1 * ltInd θ z.2 - (if z.1 then 0 else 1) := by
  obtain ⟨y, x⟩ := z
  rcases lt_or_ge x θ with h | h
  · rw [ltInd_of_lt h]
    cases y <;> simp [ermCrit, ermMisclass, indicator, h, not_le.2 h]
  · rw [ltInd_of_le h]
    cases y <;> simp [ermCrit, ermMisclass, indicator, h, not_lt.2 h]

theorem ermCrit_sub (θ θ' : ℝ) (z : Bool × ℝ) :
    ermCrit θ z - ermCrit θ' z = boolSign z.1 * (ltInd θ' z.2 - ltInd θ z.2) := by
  rw [ermCrit_eq, ermCrit_eq]; ring

theorem abs_ermCrit_sub {θ θ' : ℝ} (h : θ ≤ θ') (z : Bool × ℝ) :
    |ermCrit θ z - ermCrit θ' z| = ltInd θ' z.2 - ltInd θ z.2 := by
  rw [ermCrit_sub, abs_mul, abs_boolSign, one_mul,
    abs_of_nonneg (sub_nonneg.2 (ltInd_mono h _))]

theorem abs_ermCrit_sub_le_one (θ θ' : ℝ) (z : Bool × ℝ) : |ermCrit θ z - ermCrit θ' z| ≤ 1 := by
  rcases le_total θ θ' with h | h
  · rw [abs_ermCrit_sub h]; linarith [ltInd_le_one θ' z.2, ltInd_nonneg θ z.2]
  · rw [abs_sub_comm, abs_ermCrit_sub h]; linarith [ltInd_le_one θ z.2, ltInd_nonneg θ' z.2]

/-- The increment `m(·, θ) − m(·, θ')` vanishes off `[min(θ, θ'), max(θ, θ'))`. -/
theorem ermCrit_sub_eq_zero {θ θ' : ℝ} {z : Bool × ℝ}
    (h : z.2 ∉ Ico (min θ θ') (max θ θ')) : ermCrit θ z - ermCrit θ' z = 0 := by
  rw [ermCrit_sub]
  simp only [mem_Ico, not_and_or, not_le, not_lt] at h
  rcases h with h | h
  · rw [ltInd_of_lt (h.trans_le (min_le_right _ _)), ltInd_of_lt (h.trans_le (min_le_left _ _))]
    ring
  · rw [ltInd_of_le ((le_max_right _ _).trans h), ltInd_of_le ((le_max_left _ _).trans h)]
    ring

/-- The product of two increments: `(m(θ) − m(θ₀))(m(θ') − m(θ₀))` is
`1(x < θ₀) − 1(x < θ₀ ∧ θ') − 1(x < θ ∧ θ₀) + 1(x < θ ∧ θ')`. -/
theorem ermCrit_sub_mul_sub (θ θ' θ0 : ℝ) (z : Bool × ℝ) :
    (ermCrit θ z - ermCrit θ0 z) * (ermCrit θ' z - ermCrit θ0 z) =
      ltInd θ0 z.2 - ltInd (min θ0 θ') z.2 - ltInd (min θ θ0) z.2 + ltInd (min θ θ') z.2 := by
  rw [ermCrit_sub, ermCrit_sub]
  have h := boolSign_mul_self z.1
  have e1 := ltInd_mul θ0 θ0 z.2
  have e2 := ltInd_mul θ0 θ' z.2
  have e3 := ltInd_mul θ θ0 z.2
  have e4 := ltInd_mul θ θ' z.2
  rw [min_self] at e1
  calc boolSign z.1 * (ltInd θ0 z.2 - ltInd θ z.2) * (boolSign z.1 * (ltInd θ0 z.2 - ltInd θ' z.2))
      = (boolSign z.1 * boolSign z.1) * (ltInd θ0 z.2 * ltInd θ0 z.2 - ltInd θ0 z.2 * ltInd θ' z.2
        - ltInd θ z.2 * ltInd θ0 z.2 + ltInd θ z.2 * ltInd θ' z.2) := by ring
    _ = _ := by rw [h, e1, e2, e3, e4]; ring

theorem measurable_ermCrit (θ : ℝ) : Measurable (ermCrit θ) := by
  have : ermCrit θ = fun z => -boolSign z.1 * ltInd θ z.2 - (if z.1 then 0 else 1) :=
    funext (ermCrit_eq θ)
  rw [this]
  have hb : Measurable fun z : Bool × ℝ => boolSign z.1 :=
    (measurable_of_countable boolSign).comp measurable_fst
  have hc : Measurable fun z : Bool × ℝ => (if z.1 then (0 : ℝ) else 1) :=
    (measurable_of_countable fun b : Bool => if b then (0 : ℝ) else 1).comp measurable_fst
  exact (hb.neg.mul (measurable_ltInd_comp_snd θ)).sub hc

end Criterion

/-! ### The population criterion -/

section Population

variable (P : Measure (Bool × ℝ))

/-- `A(θ) = P(y = 1, x < θ)`. -/
noncomputable def ermA (θ : ℝ) : ℝ := P.real {z | z.1 = true ∧ z.2 < θ}

/-- `B(θ) = P(y = −1, x < θ)`. -/
noncomputable def ermB (θ : ℝ) : ℝ := P.real {z | z.1 = false ∧ z.2 < θ}

/-- The (left-continuous) distribution function `F(θ) = P(x < θ)` of the feature. -/
noncomputable def ermF (θ : ℝ) : ℝ := P.real {z | z.2 < θ}

theorem measurableSet_label_eq (b : Bool) : MeasurableSet {z : Bool × ℝ | z.1 = b} :=
  measurable_fst (measurableSet_singleton b)

theorem measurableSet_feature_lt (θ : ℝ) : MeasurableSet {z : Bool × ℝ | z.2 < θ} :=
  measurable_snd measurableSet_Iio

theorem integral_ltInd_comp_snd [IsFiniteMeasure P] (θ : ℝ) :
    ∫ z, ltInd θ z.2 ∂P = ermF P θ := by
  have : (fun z : Bool × ℝ => ltInd θ z.2) = {z : Bool × ℝ | z.2 < θ}.indicator 1 := by
    funext z; simp [ltInd, indicator]
  rw [this, integral_indicator_one (measurableSet_feature_lt θ), ermF]

theorem integrable_ltInd_comp_snd [IsFiniteMeasure P] (θ : ℝ) :
    Integrable (fun z : Bool × ℝ => ltInd θ z.2) P :=
  Integrable.of_bound (measurable_ltInd_comp_snd θ).aestronglyMeasurable 1
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ltInd_nonneg _ _)]; exact ltInd_le_one _ _)

theorem integrable_ermCrit [IsFiniteMeasure P] (θ : ℝ) : Integrable (ermCrit θ) P := by
  refine Integrable.of_bound (measurable_ermCrit θ).aestronglyMeasurable 1
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, ermCrit, abs_neg]
  by_cases hz : z ∈ ermMisclass θ <;> simp [hz]

theorem ermF_eq_add [IsFiniteMeasure P] (θ : ℝ) : ermF P θ = ermA P θ + ermB P θ := by
  rw [ermF, ermA, ermB, ← measureReal_union]
  · congr 1; ext ⟨y, x⟩; cases y <;> simp
  · exact Set.disjoint_left.2 fun z h1 h2 => by simp_all
  · exact (measurableSet_label_eq false).inter (measurableSet_feature_lt θ)

/-- **The population criterion** `M₀(θ) = E m_ERM(z, θ) = B(θ) − A(θ) − P(y = −1)`. -/
theorem integral_ermCrit [IsFiniteMeasure P] (θ : ℝ) :
    ∫ z, ermCrit θ z ∂P = ermB P θ - ermA P θ - P.real {z | z.1 = false} := by
  have hfun : ermCrit θ = fun z => -({z : Bool × ℝ | z.1 = true ∧ z.2 < θ}.indicator 1 z) +
      {z : Bool × ℝ | z.1 = false ∧ z.2 < θ}.indicator 1 z -
      {z : Bool × ℝ | z.1 = false}.indicator 1 z := by
    funext z
    rw [ermCrit_eq]
    obtain ⟨y, x⟩ := z
    rcases lt_or_ge x θ with h | h
    · rw [ltInd_of_lt h]; cases y <;> simp [indicator, h]
    · rw [ltInd_of_le h]; cases y <;> simp [indicator, not_lt.2 h]
  have m1 : MeasurableSet {z : Bool × ℝ | z.1 = true ∧ z.2 < θ} :=
    (measurableSet_label_eq true).inter (measurableSet_feature_lt θ)
  have m2 : MeasurableSet {z : Bool × ℝ | z.1 = false ∧ z.2 < θ} :=
    (measurableSet_label_eq false).inter (measurableSet_feature_lt θ)
  have m3 := measurableSet_label_eq false
  rw [hfun, integral_sub, integral_add, integral_neg, integral_indicator_one m1,
    integral_indicator_one m2, integral_indicator_one m3, ermA, ermB]
  · ring
  · exact ((integrable_const (1 : ℝ)).indicator m1).neg
  · exact (integrable_const (1 : ℝ)).indicator m2
  · exact (((integrable_const (1 : ℝ)).indicator m1).neg).add
      ((integrable_const (1 : ℝ)).indicator m2)
  · exact (integrable_const (1 : ℝ)).indicator m3

/-- **The covariance integrand**: `E[(m(θ) − m(θ₀))(m(θ') − m(θ₀))]
= F(θ₀) − F(θ₀ ∧ θ') − F(θ ∧ θ₀) + F(θ ∧ θ')`. -/
theorem integral_ermCrit_sub_mul_sub [IsFiniteMeasure P] (θ θ' θ0 : ℝ) :
    ∫ z, (ermCrit θ z - ermCrit θ0 z) * (ermCrit θ' z - ermCrit θ0 z) ∂P =
      ermF P θ0 - ermF P (min θ0 θ') - ermF P (min θ θ0) + ermF P (min θ θ') := by
  simp_rw [ermCrit_sub_mul_sub]
  have i := integrable_ltInd_comp_snd P
  rw [integral_add ?_ (i _), integral_sub ?_ (i _), integral_sub (i _) (i _)]
  · simp only [integral_ltInd_comp_snd]
  · exact (i _).sub (i _)
  · exact ((i _).sub (i _)).sub (i _)

/-- `E|m(θ) − m(θ')| = F(θ') − F(θ)` for `θ ≤ θ'`. -/
theorem integral_abs_ermCrit_sub [IsFiniteMeasure P] {θ θ' : ℝ} (h : θ ≤ θ') :
    ∫ z, |ermCrit θ z - ermCrit θ' z| ∂P = ermF P θ' - ermF P θ := by
  simp_rw [abs_ermCrit_sub h]
  rw [integral_sub (integrable_ltInd_comp_snd P _) (integrable_ltInd_comp_snd P _)]
  simp only [integral_ltInd_comp_snd]

theorem ermF_mono [IsFiniteMeasure P] {θ θ' : ℝ} (h : θ ≤ θ') : ermF P θ ≤ ermF P θ' :=
  measureReal_mono (fun z (hz : z.2 < θ) => (hz.trans_le h : z.2 < θ'))

/-- `|A(θ) − A(θ')| ≤ |F(θ) − F(θ')|`. -/
theorem abs_ermA_sub_le [IsFiniteMeasure P] (θ θ' : ℝ) :
    |ermA P θ - ermA P θ'| ≤ |ermF P θ - ermF P θ'| := by
  wlog h : θ ≤ θ' generalizing θ θ'
  · rw [abs_sub_comm, abs_sub_comm (ermF P θ)]; exact this θ' θ (le_of_not_ge h)
  have hA : ermA P θ ≤ ermA P θ' :=
    measureReal_mono (fun z (hz : z.1 = true ∧ z.2 < θ) => ⟨hz.1, hz.2.trans_le h⟩)
  have hB : ermB P θ ≤ ermB P θ' :=
    measureReal_mono (fun z (hz : z.1 = false ∧ z.2 < θ) => ⟨hz.1, hz.2.trans_le h⟩)
  rw [ermF_eq_add, ermF_eq_add, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  linarith

/-- `|B(θ) − B(θ')| ≤ |F(θ) − F(θ')|`. -/
theorem abs_ermB_sub_le [IsFiniteMeasure P] (θ θ' : ℝ) :
    |ermB P θ - ermB P θ'| ≤ |ermF P θ - ermF P θ'| := by
  wlog h : θ ≤ θ' generalizing θ θ'
  · rw [abs_sub_comm, abs_sub_comm (ermF P θ)]; exact this θ' θ (le_of_not_ge h)
  have hA : ermA P θ ≤ ermA P θ' :=
    measureReal_mono (fun z (hz : z.1 = true ∧ z.2 < θ) => ⟨hz.1, hz.2.trans_le h⟩)
  have hB : ermB P θ ≤ ermB P θ' :=
    measureReal_mono (fun z (hz : z.1 = false ∧ z.2 < θ) => ⟨hz.1, hz.2.trans_le h⟩)
  rw [ermF_eq_add, ermF_eq_add, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  linarith

theorem continuous_ermA [IsFiniteMeasure P] (hF : Continuous (ermF P)) : Continuous (ermA P) := by
  refine Metric.continuous_iff.2 fun θ ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hF θ ε hε
  exact ⟨δ, hδ, fun θ' h' => (abs_ermA_sub_le P θ' θ).trans_lt (h θ' h')⟩

theorem continuous_ermB [IsFiniteMeasure P] (hF : Continuous (ermF P)) : Continuous (ermB P) := by
  refine Metric.continuous_iff.2 fun θ ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hF θ ε hε
  exact ⟨δ, hδ, fun θ' h' => (abs_ermB_sub_le P θ' θ).trans_lt (h θ' h')⟩

end Population

/-! ### Calculus lemmas -/

section Calculus

/-- A continuous function on a compact set with a unique maximizer `θ₀` is well separated:
`sup_{θ ∈ Θ, d(θ, θ₀) ≥ δ} g(θ) < g(θ₀)` (Condition CRA (i), second part). -/
theorem exists_gap_of_isCompact {E : Type*} [PseudoMetricSpace E] {Θ : Set E} (hΘ : IsCompact Θ)
    {g : E → ℝ} (hg : ContinuousOn g Θ) {θ0 : E}
    (hmax : ∀ θ ∈ Θ, θ ≠ θ0 → g θ < g θ0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ θ ∈ Θ, δ ≤ dist θ θ0 → g θ + c ≤ g θ0 := by
  set S := Θ ∩ {θ | δ ≤ dist θ θ0}
  have hS : IsCompact S := hΘ.inter_right (isClosed_le continuous_const (continuous_id.dist
    continuous_const))
  rcases S.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun θ hθ hd => ?_⟩
    exact absurd (show θ ∈ S from ⟨hθ, hd⟩) (h ▸ notMem_empty θ)
  obtain ⟨θ1, hθ1, hmax1⟩ := hS.exists_isMaxOn h (hg.mono inter_subset_left)
  have hne : θ1 ≠ θ0 := by
    rintro rfl
    have := hθ1.2
    simp only [mem_ofPred_eq, dist_self] at this
    linarith
  refine ⟨g θ0 - g θ1, sub_pos.2 (hmax θ1 hθ1.1 hne), fun θ hθ hd => ?_⟩
  have := hmax1 (show θ ∈ S from ⟨hθ, hd⟩)
  simp only [mem_ofPred_eq] at this
  linarith

/-- **The second-order necessary condition**: if `g' = d` near `x₀`, `d` has derivative `c` at
`x₀`, `c ≠ 0` and `g` has a local maximum at `x₀`, then `c < 0`. -/
theorem neg_of_isLocalMax_of_hasDerivAt {g d : ℝ → ℝ} {x0 c : ℝ}
    (hg : ∀ᶠ x in 𝓝 x0, HasDerivAt g (d x) x) (hd : HasDerivAt d c x0) (hc : c ≠ 0)
    (hmax : IsLocalMax g x0) : c < 0 := by
  rcases lt_or_gt_of_ne hc with h | h
  · exact h
  exfalso
  have hderiv : deriv g =ᶠ[𝓝 x0] d := hg.mono fun x hx => hx.deriv
  have hdd : HasDerivAt (deriv g) c x0 := hd.congr_of_eventuallyEq hderiv
  have hd0 : deriv g x0 = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin g x0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hdd.deriv]; exact h) hd0
      hg.self_of_nhds.continuousAt
  -- `g` is constant near `x₀`, so its derivative vanishes near `x₀`
  have hconst : ∀ᶠ x in 𝓝 x0, g x = g x0 := (hmax.and hmin).mono fun x hx => le_antisymm hx.1 hx.2
  have hzero : deriv g =ᶠ[𝓝 x0] fun _ => 0 := by
    filter_upwards [hconst.eventually_nhds] with x hx
    have : g =ᶠ[𝓝 x] fun _ => g x0 := hx
    rw [this.deriv_eq]; simp
  have h0 : HasDerivAt (deriv g) 0 x0 := (hasDerivAt_const x0 (0 : ℝ)).congr_of_eventuallyEq hzero
  exact h.ne' (hdd.unique h0)

/-- `r (F(x₀ + c/r) − F(x₀)) → F'(x₀) c` as `r → ∞`. -/
theorem tendsto_mul_sub_of_hasDerivAt {F : ℝ → ℝ} {f0 x0 : ℝ} (hF : HasDerivAt F f0 x0)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (c : ℝ) :
    Tendsto (fun n => r n * (F (x0 + (r n)⁻¹ * c) - F x0)) atTop (𝓝 (f0 * c)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have ht : Tendsto (fun n => (r n)⁻¹ * c) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_inv_atTop_zero.comp hr).mul_const c
    · filter_upwards [hr.eventually_gt_atTop 0] with n hn
      exact mul_ne_zero (inv_ne_zero hn.ne') hc
  have h := (hF.tendsto_slope_zero.comp ht).mul_const c
  refine h.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, smul_eq_mul]
  field_simp

end Calculus

/-! ### Condition CRA for empirical risk minimization -/

section ConditionCRA

variable (P : Measure (Bool × ℝ))

/-- The envelope `d̄^δ(z) = 1(x ∈ [θ₀ − δ, θ₀ + δ))` of the class `𝒟^δ` of Condition CRA (iii). -/
noncomputable def ermEnv (θ0 δ : ℝ) (z : Bool × ℝ) : ℝ := (Ico (θ0 - δ) (θ0 + δ)).indicator 1 z.2

theorem ermEnv_nonneg (θ0 δ : ℝ) (z : Bool × ℝ) : 0 ≤ ermEnv θ0 δ z :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem ermEnv_le_one (θ0 δ : ℝ) (z : Bool × ℝ) : ermEnv θ0 δ z ≤ 1 := by
  unfold ermEnv; by_cases h : z.2 ∈ Ico (θ0 - δ) (θ0 + δ) <;> simp [h]

theorem measurable_ermEnv (θ0 δ : ℝ) : Measurable (ermEnv θ0 δ) :=
  (measurable_const.indicator measurableSet_Ico).comp measurable_snd

theorem ermEnv_eq {θ0 δ : ℝ} (hδ : 0 ≤ δ) (z : Bool × ℝ) :
    ermEnv θ0 δ z = ltInd (θ0 + δ) z.2 - ltInd (θ0 - δ) z.2 := by
  unfold ermEnv
  by_cases h1 : z.2 < θ0 - δ
  · rw [ltInd_of_lt h1, ltInd_of_lt (h1.trans_le (by linarith)),
      indicator_of_notMem (show z.2 ∉ Ico (θ0 - δ) (θ0 + δ) from fun h => (not_le.2 h1) h.1)]; ring
  by_cases h2 : z.2 < θ0 + δ
  · rw [ltInd_of_le (not_lt.1 h1), ltInd_of_lt h2,
      indicator_of_mem (show z.2 ∈ Ico (θ0 - δ) (θ0 + δ) from ⟨not_lt.1 h1, h2⟩)]
    simp
  · rw [ltInd_of_le (not_lt.1 h1), ltInd_of_le (not_lt.1 h2),
      indicator_of_notMem (show z.2 ∉ Ico (θ0 - δ) (θ0 + δ) from fun h => h2 h.2)]; ring

/-- The envelope bounds the class `𝒟^δ`: `|m(z, θ) − m(z, θ₀)| ≤ d̄^δ(z)` for `|θ − θ₀| ≤ δ`. -/
theorem abs_ermCrit_sub_le_ermEnv {θ θ0 δ : ℝ} (h : |θ - θ0| ≤ δ) (z : Bool × ℝ) :
    |ermCrit θ z - ermCrit θ0 z| ≤ ermEnv θ0 δ z := by
  by_cases hz : z.2 ∈ Ico (min θ θ0) (max θ θ0)
  · have hmem : z.2 ∈ Ico (θ0 - δ) (θ0 + δ) := by
      rw [abs_le] at h
      exact ⟨le_trans (le_min (by linarith) (by linarith)) hz.1,
        hz.2.trans_le (max_le (by linarith) (by linarith))⟩
    rw [ermEnv, indicator_of_mem hmem]
    exact abs_ermCrit_sub_le_one _ _ _
  · rw [ermCrit_sub_eq_zero hz, abs_zero]; exact ermEnv_nonneg _ _ _

theorem integral_ermEnv_sq [IsFiniteMeasure P] {θ0 δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ z, ermEnv θ0 δ z ^ 2 ∂P = ermF P (θ0 + δ) - ermF P (θ0 - δ) := by
  have : (fun z => ermEnv θ0 δ z ^ 2) = fun z => ltInd (θ0 + δ) z.2 - ltInd (θ0 - δ) z.2 := by
    funext z
    have h0 := ermEnv_nonneg θ0 δ z
    have h1 := ermEnv_le_one θ0 δ z
    have : ermEnv θ0 δ z = 0 ∨ ermEnv θ0 δ z = 1 := by
      unfold ermEnv; by_cases h : z.2 ∈ Ico (θ0 - δ) (θ0 + δ) <;> simp [h]
    rw [← ermEnv_eq hδ]; rcases this with h | h <;> rw [h] <;> norm_num
  rw [this, integral_sub (integrable_ltInd_comp_snd P _) (integrable_ltInd_comp_snd P _)]
  simp only [integral_ltInd_comp_snd]

/-- **Local Lipschitz bound for `F`**: if `F` has a derivative `f` on `ball θ₀ η`, continuous
there, then `F` is Lipschitz on `closedBall θ₀ (η/2)`. -/
theorem exists_abs_ermF_sub_le {θ0 η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hFd : ∀ θ ∈ ball θ0 η, HasDerivAt (ermF P) (f θ) θ) (hfc : ContinuousOn f (ball θ0 η)) :
    ∃ L, 0 ≤ L ∧ ∀ u ∈ closedBall θ0 (η / 2), ∀ v ∈ closedBall θ0 (η / 2),
      |ermF P u - ermF P v| ≤ L * |u - v| := by
  have hsub : closedBall θ0 (η / 2) ⊆ ball θ0 η := closedBall_subset_ball (by linarith)
  obtain ⟨L, hL⟩ := (isCompact_closedBall θ0 (η / 2)).exists_bound_of_continuousOn
    (hfc.mono hsub)
  refine ⟨max L 0, le_max_right _ _, fun u hu v hv => ?_⟩
  have h := (convex_closedBall θ0 (η / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ermF P) (f' := f) (C := max L 0)
    (fun x hx => (hFd x (hsub hx)).hasDerivWithinAt) (fun x hx => (hL x hx).trans
      (le_max_left _ _)) hv hu
  simpa [Real.norm_eq_abs] using h

end ConditionCRA

/-! ### The VC property of the increments -/

section VC

/-- A finite set shattered by `C` has at most one point in `{q}` when the traces of `C` on `{q}`
form a chain. -/
theorem card_filter_le_one_of_isChain {α : Type*} {C : Set (Set α)} {q : α → Prop}
    [DecidablePred q] (hC : IsChain (· ⊆ ·) ((· ∩ {p | q p}) '' C)) {s : Finset α}
    (hs : Shatters C s) : (s.filter q).card ≤ 1 := by
  refine card_le_one_of_isChain hC fun t ht => ?_
  obtain ⟨c, hc, hct⟩ := (hs.mono_right (Finset.filter_subset q s)) t ht
  refine ⟨c ∩ {p | q p}, mem_image_of_mem _ hc, ?_⟩
  rw [← hct]
  ext p
  simp only [Finset.coe_filter, mem_inter_iff, mem_ofPred_eq]
  tauto

/-- **The subgraphs of the ERM increments shatter no three points**: for the class
`{z ↦ m(z, θ) − m(z, θ₀) : θ ∈ ℝ}`, every shattered finite set has at most two points (at most
one with each label, since for a fixed label the increments are monotone in `θ`). -/
theorem card_le_two_of_shatters_subgraph_ermCrit (θ0 : ℝ) {s : Finset ((Bool × ℝ) × ℝ)}
    (hs : Shatters (subgraph '' range fun θ z => ermCrit θ z - ermCrit θ0 z) s) :
    s.card ≤ 2 := by
  set f : ℝ → Bool × ℝ → ℝ := fun θ z => ermCrit θ z - ermCrit θ0 z with hf
  have hfeq : ∀ θ z, f θ z = boolSign z.1 * (ltInd θ0 z.2 - ltInd θ z.2) := fun θ z =>
    ermCrit_sub θ θ0 z
  -- along a fixed label the increments are monotone in `θ`
  have hmono : ∀ b : Bool, ∀ θ1 θ2, θ1 ≤ θ2 → ∀ p : (Bool × ℝ) × ℝ, p.1.1 = b →
      (b = true → f θ2 p.1 ≤ f θ1 p.1) ∧ (b = false → f θ1 p.1 ≤ f θ2 p.1) := by
    intro b θ1 θ2 h p hp
    have := ltInd_mono h p.1.2
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [hfeq, hfeq, hp, hb, boolSign_true]; linarith
    · rw [hfeq, hfeq, hp, hb, boolSign_false]; linarith
  have hchain : ∀ b : Bool,
      IsChain (· ⊆ ·) ((· ∩ {p : (Bool × ℝ) × ℝ | p.1.1 = b}) '' (subgraph '' range f)) := by
    intro b
    rintro _ ⟨_, ⟨_, ⟨θ1, rfl⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨_, ⟨θ2, rfl⟩, rfl⟩, rfl⟩ -
    rcases le_total θ1 θ2 with h | h
    · cases b
      · left; rintro p ⟨hp1, hp2⟩
        exact ⟨lt_of_lt_of_le hp1 ((hmono false θ1 θ2 h p hp2).2 rfl), hp2⟩
      · right; rintro p ⟨hp1, hp2⟩
        exact ⟨lt_of_lt_of_le hp1 ((hmono true θ1 θ2 h p hp2).1 rfl), hp2⟩
    · cases b
      · right; rintro p ⟨hp1, hp2⟩
        exact ⟨lt_of_lt_of_le hp1 ((hmono false θ2 θ1 h p hp2).2 rfl), hp2⟩
      · left; rintro p ⟨hp1, hp2⟩
        exact ⟨lt_of_lt_of_le hp1 ((hmono true θ2 θ1 h p hp2).1 rfl), hp2⟩
  have h1 := card_filter_le_one_of_isChain (q := fun p : (Bool × ℝ) × ℝ => p.1.1 = true)
    (hchain true) hs
  have h2 := card_filter_le_one_of_isChain (q := fun p : (Bool × ℝ) × ℝ => p.1.1 = false)
    (hchain false) hs
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := s) (fun p : (Bool × ℝ) × ℝ => p.1.1 = true)
  have hneg : s.filter (fun p : (Bool × ℝ) × ℝ => ¬ p.1.1 = true) =
      s.filter (fun p : (Bool × ℝ) × ℝ => p.1.1 = false) := by
    congr 1; funext p; simp
  rw [hneg] at hsplit
  omega

/-- **Uniform entropy of the classes `𝒟^δ`** (Condition CRA (iii), manageability): there are
`a, b ≥ 0` with `J(x, 𝒟^δ | d̄^δ) ≤ a x⁺ + b √x⁺` for every `δ` and every `Θ`, by the VC bound
`uniformEntropyIntegral_le_of_vcSubgraph` (van der Vaart and Wellner (2023), Theorem 2.6.7,
p. 206). -/
theorem exists_uniformEntropyIntegral_incrClass_ermCrit_le :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ (Θ : Set ℝ) (θ0 δ x : ℝ),
      uniformEntropyIntegral (incrClass Θ θ0 ermCrit δ) (ermEnv θ0 δ) x ≤
        ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0)) := by
  obtain ⟨a, b, ha, hb, h⟩ := uniformEntropyIntegral_le_of_vcSubgraph (𝒳 := Bool × ℝ) 2
  refine ⟨a, b, ha, hb, fun Θ θ0 δ x => ?_⟩
  have hsub : incrClass Θ θ0 ermCrit δ ⊆ range fun θ z => ermCrit θ z - ermCrit θ0 z := by
    rintro _ ⟨θ, -, rfl⟩; exact ⟨θ, rfl⟩
  have hbound := h (𝓕 := incrClass Θ θ0 ermCrit δ) (F := ermEnv θ0 δ) (measurable_ermEnv θ0 δ)
    (ermEnv_nonneg θ0 δ)
    (by rintro _ ⟨θ, -, rfl⟩; exact (measurable_ermCrit θ).sub (measurable_ermCrit θ0))
    (by
      rintro _ ⟨θ, hθ, rfl⟩ z
      exact abs_ermCrit_sub_le_ermEnv (by simpa [Real.norm_eq_abs] using hθ.2) z)
    (fun s hs => card_le_two_of_shatters_subgraph_ermCrit θ0
      (hs.mono_left (image_mono hsub))) x.toNNReal
  rw [Real.coe_toNNReal'] at hbound
  exact (uniformEntropyIntegral_mono _ _ (le_max_left x 0)).trans hbound

end VC

/-! ### Separability and measurability -/

section Separability

/-- **Approximation from the left by a countable set**: every `U ⊆ ℝ` contains a countable `S`
such that each `s ∈ U` is the limit of a sequence in `S` lying in `(−∞, s]`. (The points of `U`
isolated on the left form a countable set; the others are limits from the left of a countable
dense subset of `U`.) -/
theorem exists_countable_leftApprox (U : Set ℝ) :
    ∃ S ⊆ U, S.Countable ∧ ∀ s ∈ U, ∃ u : ℕ → ℝ, (∀ k, u k ∈ S) ∧ (∀ k, u k ≤ s) ∧
      Tendsto u atTop (𝓝 s) := by
  obtain ⟨D, hDU, hDc, hUD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace U).exists_countable_dense_subset
  set L : Set ℝ := {s | s ∈ U ∧ ∃ q : ℚ, (q : ℝ) < s ∧ ∀ u ∈ U, ¬ ((q : ℝ) < u ∧ u < s)}
  have hLc : L.Countable := by
    let g : L → ℚ := fun s => Classical.choose s.2.2
    have hg : ∀ s : L, (g s : ℝ) < s ∧ ∀ u ∈ U, ¬ ((g s : ℝ) < u ∧ u < s) := fun s =>
      Classical.choose_spec s.2.2
    have hinj : Function.Injective g := by
      intro s t hst
      by_contra hne
      rcases lt_or_gt_of_ne (Subtype.coe_injective.ne hne) with h | h
      · exact (hg t).2 s s.2.1 ⟨hst ▸ (hg s).1, h⟩
      · exact (hg s).2 t t.2.1 ⟨hst ▸ (hg t).1, h⟩
    exact Set.countable_coe_iff.1 hinj.countable
  refine ⟨D ∪ L, union_subset hDU fun s hs => hs.1, hDc.union hLc, fun s hs => ?_⟩
  by_cases hsL : s ∈ L
  · exact ⟨fun _ => s, fun _ => Or.inr hsL, fun _ => le_rfl, tendsto_const_nhds⟩
  have hnot : ∀ q : ℚ, (q : ℝ) < s → ∃ u ∈ U, (q : ℝ) < u ∧ u < s := by
    intro q hq
    by_contra h
    push Not at h
    exact hsL ⟨hs, q, hq, fun u hu h' => (not_lt.2 (h u hu h'.1)) h'.2⟩
  have hex : ∀ k : ℕ, ∃ d ∈ D, s - 1 / ((k : ℝ) + 1) < d ∧ d < s := by
    intro k
    have hk : s - 1 / ((k : ℝ) + 1) < s := by
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hk
    obtain ⟨u, hu, hqu, hus⟩ := hnot q hq2
    obtain ⟨d, hdI, hdD⟩ := mem_closure_iff.1 (hUD hu) (Ioo (s - 1 / ((k : ℝ) + 1)) s) isOpen_Ioo
      ⟨hq1.trans hqu, hus⟩
    exact ⟨d, hdD, hdI.1, hdI.2⟩
  choose u huD hu1 hu2 using hex
  refine ⟨u, fun k => Or.inl (huD k), fun k => (hu2 k).le, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds (fun k => (hu1 k).le)
    fun k => (hu2 k).le
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- **The measurability hypothesis from a countable approximating set**: if every `t` is the
limit of a sequence `uⱼ` from a countable `S` along which the processes converge pointwise,
`Zᵢ(y, uⱼ) → Zᵢ(y, t)`, then `x ↦ sup_{ρ(s,t) < δ} |∑ eᵢ (Zᵢ(xᵢ, s) − Zᵢ(xᵢ, t))|` is
measurable for every sign vector `e`. -/
theorem measurable_indepSignedSup_of_approx {𝒳' T : Type*} [MeasurableSpace 𝒳']
    [PseudoMetricSpace T] {k : ℕ} {W : Fin k → 𝒳' → T → ℝ}
    (hWm : ∀ i t, Measurable fun y => W i y t) {S : Set T} (hS : S.Countable)
    (happrox : ∀ t, ∃ u : ℕ → T, (∀ j, u j ∈ S) ∧ Tendsto u atTop (𝓝 t) ∧
      ∀ i y, Tendsto (fun j => W i y (u j)) atTop (𝓝 (W i y t)))
    (δ : ℝ) (e : Fin k → Bool) :
    Measurable fun x => indepSignedSup (closePairIncr W δ) (x, e) := by
  set g : (Fin k → 𝒳') → T → T → ℝ := fun x s t =>
    ∑ i, boolSign (e i) * (W i (x i) s - W i (x i) t) with hg
  set F : (Fin k → 𝒳') → ℝ≥0∞ := fun x =>
    ⨆ s ∈ S, ⨆ t ∈ S, ⨆ (_ : dist s t < δ), ‖g x s t‖ₑ with hF
  have hFm : Measurable F := by
    refine Measurable.biSup _ hS fun s _ => Measurable.biSup _ hS fun t _ =>
      Measurable.iSup_Prop _ ?_
    refine (Finset.measurable_sum _ fun i _ => ?_).eNorm
    exact (((hWm i s).comp (measurable_pi_apply i)).sub
      ((hWm i t).comp (measurable_pi_apply i))).const_mul _
  have heq : (fun x => indepSignedSup (closePairIncr W δ) (x, e)) = F := by
    funext x
    refine le_antisymm ?_ ?_
    · refine iSup_le fun p => ?_
      obtain ⟨⟨s, t⟩, hst⟩ := p
      obtain ⟨u, huS, hu, hWu⟩ := happrox s
      obtain ⟨v, hvS, hv, hWv⟩ := happrox t
      have hdist : ∀ᶠ j in atTop, dist (u j) (v j) < δ :=
        (hu.dist hv).eventually (gt_mem_nhds hst)
      have hlim : Tendsto (fun j => ‖g x (u j) (v j)‖ₑ) atTop (𝓝 ‖g x s t‖ₑ) := by
        refine (continuous_eNorm.tendsto _).comp ?_
        exact tendsto_finsetSum _ fun i _ => ((hWu i (x i)).sub (hWv i (x i))).const_mul _
      show ‖∑ i, boolSign (e i) * closePairIncr W δ i (x i) ⟨(s, t), hst⟩‖ₑ ≤ F x
      have hgst : ∑ i, boolSign (e i) * closePairIncr W δ i (x i) ⟨(s, t), hst⟩ = g x s t := rfl
      rw [hgst]
      refine le_of_tendsto hlim ?_
      filter_upwards [hdist] with j hj
      exact le_iSup₂_of_le (u j) (huS j) (le_iSup₂_of_le (v j) (hvS j) (le_iSup_of_le hj le_rfl))
    · refine iSup₂_le fun s _ => iSup₂_le fun t _ => iSup_le fun hst => ?_
      exact le_iSup_of_le (⟨(s, t), hst⟩ : {p : T × T // dist p.1 p.2 < δ}) le_rfl
  rw [heq]
  exact hFm

/-- `1(x < uₖ) → 1(x < s)` when `uₖ ≤ s` and `uₖ → s`. -/
theorem tendsto_ltInd_of_le {u : ℕ → ℝ} {s : ℝ} (hle : ∀ k, u k ≤ s)
    (hu : Tendsto u atTop (𝓝 s)) (x : ℝ) :
    Tendsto (fun k => ltInd (u k) x) atTop (𝓝 (ltInd s x)) := by
  refine (tendsto_const_nhds (x := ltInd s x)).congr' ?_
  rcases lt_or_ge x s with h | h
  · filter_upwards [hu.eventually (lt_mem_nhds h)] with k hk
    rw [ltInd_of_lt h, ltInd_of_lt hk]
  · exact Eventually.of_forall fun k => by
      change ltInd s x = ltInd (u k) x
      rw [ltInd_of_le h, ltInd_of_le ((hle k).trans h)]

/-- **Countable approximation of the localized ERM classes** (pointwise separability for
`cubeRootClass`, with approximating sequences that also converge in the index): for every set
`K ⊆ ℝ` and `rₙ ≥ 0` there is a countable `S ⊆ K` such that every `s ∈ K` is the limit of
some `tⱼ ∈ S` with `f_{n,tⱼ} → f_{n,s}` pointwise. -/
theorem exists_countable_approx_cubeRootClass_ermCrit (Θ : Set ℝ) (r : ℕ → ℝ) (θ0 : ℝ)
    (K : Set ℝ) (n : ℕ) (hr : 0 ≤ r n) :
    ∃ S : Set K, S.Countable ∧ ∀ s : K, ∃ t : ℕ → K, (∀ j, t j ∈ S) ∧
      Tendsto t atTop (𝓝 s) ∧ ∀ z, Tendsto (fun j => cubeRootClass Θ r θ0
        (fun _ => ermCrit) K n (t j) z) atTop
        (𝓝 (cubeRootClass Θ r θ0 (fun _ => ermCrit) K n s z)) := by
  set U1 : Set ℝ := {s | s ∈ K ∧ θ0 + (r n)⁻¹ * s ∈ Θ}
  set U2 : Set ℝ := {s | s ∈ K ∧ θ0 + (r n)⁻¹ * s ∉ Θ}
  obtain ⟨S1, hS1U, hS1c, hS1⟩ := exists_countable_leftApprox U1
  obtain ⟨S2, hS2U, hS2c, hS2⟩ := exists_countable_leftApprox U2
  refine ⟨Subtype.val ⁻¹' (S1 ∪ S2), (hS1c.union hS2c).preimage Subtype.val_injective,
    fun s => ?_⟩
  have key : ∀ (V : Set ℝ) (SV : Set ℝ), SV ⊆ V → V ⊆ K →
      (∀ a ∈ V, ∀ b ∈ V, (θ0 + (r n)⁻¹ * a ∈ Θ ↔ θ0 + (r n)⁻¹ * b ∈ Θ)) →
      (s : ℝ) ∈ V → (∀ s ∈ V, ∃ u : ℕ → ℝ, (∀ k, u k ∈ SV) ∧ (∀ k, u k ≤ s) ∧
        Tendsto u atTop (𝓝 s)) → SV ⊆ S1 ∪ S2 →
      ∃ t : ℕ → K, (∀ j, t j ∈ Subtype.val ⁻¹' (S1 ∪ S2)) ∧ Tendsto t atTop (𝓝 s) ∧
        ∀ z, Tendsto (fun j => cubeRootClass Θ r θ0 (fun _ => ermCrit) K n (t j) z) atTop
          (𝓝 (cubeRootClass Θ r θ0 (fun _ => ermCrit) K n s z)) := by
    intro V SV hSV hVK hiff hsV happ hSS
    obtain ⟨u, huS, hule, hu⟩ := happ s hsV
    refine ⟨fun j => ⟨u j, hVK (hSV (huS j))⟩, fun j => hSS (huS j), ?_, fun z => ?_⟩
    · exact tendsto_subtype_rng.2 hu
    have hmem : ∀ j, (θ0 + (r n)⁻¹ * u j ∈ Θ ↔ θ0 + (r n)⁻¹ * (s : ℝ) ∈ Θ) := fun j =>
      hiff _ (hSV (huS j)) _ hsV
    have hθle : ∀ j, θ0 + (r n)⁻¹ * u j ≤ θ0 + (r n)⁻¹ * (s : ℝ) := fun j => by
      have := mul_le_mul_of_nonneg_left (hule j) (inv_nonneg.2 hr); linarith
    have hθ : Tendsto (fun j => θ0 + (r n)⁻¹ * u j) atTop (𝓝 (θ0 + (r n)⁻¹ * (s : ℝ))) :=
      tendsto_const_nhds.add (hu.const_mul _)
    have hcrit : Tendsto (fun j => ermCrit (θ0 + (r n)⁻¹ * u j) z) atTop
        (𝓝 (ermCrit (θ0 + (r n)⁻¹ * (s : ℝ)) z)) := by
      simp_rw [ermCrit_eq]
      exact (((tendsto_ltInd_of_le hθle hθ z.2).const_mul _).sub tendsto_const_nhds)
    simp only [cubeRootClass, localCritClass, smul_eq_mul]
    by_cases hs : θ0 + (r n)⁻¹ * (s : ℝ) ∈ Θ
    · rw [indicator_of_mem hs]
      refine (((hcrit.sub tendsto_const_nhds).const_mul _).const_mul _).congr' ?_
      exact Eventually.of_forall fun j => by
        simp only; rw [indicator_of_mem ((hmem j).2 hs)]
    · rw [indicator_of_notMem hs]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
      simp only; rw [indicator_of_notMem (fun h => hs ((hmem j).1 h))]
  by_cases hs : θ0 + (r n)⁻¹ * (s : ℝ) ∈ Θ
  · exact key U1 S1 hS1U (fun a ha => ha.1) (fun a ha b hb => ⟨fun _ => hb.2, fun _ => ha.2⟩)
      ⟨s.2, hs⟩ hS1 subset_union_left
  · exact key U2 S2 hS2U (fun a ha => ha.1)
      (fun a ha b hb => ⟨fun h => absurd h ha.2, fun h => absurd h hb.2⟩) ⟨s.2, hs⟩ hS2
      subset_union_right

end Separability

/-! ### Display (9) for empirical risk minimization -/

section Display9

/-- `|n⁻¹ ∑ᵢ g(xᵢ)| ≤ 1` when `|g| ≤ 1`. -/
theorem abs_inv_mul_sum_le_one {α : Type*} {n : ℕ} {g : α → ℝ} (hg : ∀ z, |g z| ≤ 1)
    (x : Fin n → α) : |(n : ℝ)⁻¹ * ∑ i, g (x i)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_mul, abs_inv, Nat.abs_cast]
  have : |∑ i, g (x i)| ≤ n := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => hg (x i)).trans (by simp))
  calc (n : ℝ)⁻¹ * |∑ i, g (x i)| ≤ (n : ℝ)⁻¹ * n := by gcongr
    _ = 1 := inv_mul_cancel₀ hn'.ne'

/-- `E|m(θ) − m(θ')| = |F(θ) − F(θ')|`. -/
theorem integral_abs_ermCrit_sub_eq (P : Measure (Bool × ℝ)) [IsFiniteMeasure P] (θ θ' : ℝ) :
    ∫ z, |ermCrit θ z - ermCrit θ' z| ∂P = |ermF P θ - ermF P θ'| := by
  rcases le_total θ θ' with h | h
  · rw [integral_abs_ermCrit_sub P h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (ermF_mono P h))]
  · simp_rw [abs_sub_comm (ermCrit θ _)]
    rw [integral_abs_ermCrit_sub P h, abs_of_nonneg (sub_nonneg.2 (ermF_mono P h))]

/-- **Theorem 1, display (9), for the empirical risk minimizer of Section 4.4** (p. 2214; online
appendix, Section A.5, Corollary ERM, pp. 24–25), with `d = 1`: the threshold classifier
`h_θ(x) = −1` for `x < θ`, `1` for `x ≥ θ`, `mₙ = m_ERM(z, θ) = −1(h_θ(x) ≠ y)` (`ermCrit`),
`qₙ = 1` and `rₙ = n^{1/3}`. For any approximate maximizer `θ̂ₙ` of `M̂ₙ`,
`n^{1/3}(θ̂ₙ − θ₀) ⇝ argmax_s {G₀(s) − ½ H₀ s²}` with `H₀ = −d'(θ₀) > 0` and `G₀` the centred
Gaussian process with covariance `C_ERM(s, t) = f(θ₀) min(|s|, |t|) 1(sgn s = sgn t)` (written
`f(θ₀)(s ∧ t − s ∧ 0 − 0 ∧ t)`), a two-sided Brownian motion with variance parameter `f(θ₀)`.

**Primitive conditions.** Condition CRA (i)–(v) is verified here from the following form of
Condition ERM (p. 24), with `A(θ) = P(y = 1, x < θ)`, `B(θ) = P(y = −1, x < θ)` and
`F = A + B` the distribution function of `x` (`ermA`, `ermB`, `ermF`):
* `F` is continuous (Condition ERM (ii): `F` absolutely continuous);
* `F` has a derivative `f` on `ball θ₀ η`, continuous there (ERM (ii): `f` is the density);
* `B − A` has a derivative `d` on `ball θ₀ η` with derivative `d'`, continuous at `θ₀`, and
  `d'(θ₀) ≠ 0` (ERM (i)–(ii), (iv): with `P(x) = P(y = 1 | x)`, `d = (1 − 2P) f`; at an
  interior minimizer `d(θ₀) = 0`, and `f(θ₀) ≠ 0` (from `p(θ₀) f(θ₀) ≠ 0`) gives
  `P(θ₀) = 1/2`, so `d'(θ₀) = −2 p(θ₀) f(θ₀)`);
* `Θ` is compact, `ball θ₀ η ⊆ Θ`, and `θ₀` is the unique maximizer of `M₀(θ) = E m(z, θ)` on
  `Θ` (ERM (iii)–(iv)).
These are implied by Condition ERM; `P(0) < 1/2` and the restriction to the support `[0, 1]` are
not needed. The first-order condition `d(θ₀) = 0` and the sign `d'(θ₀) < 0` (so `H₀ = −d'(θ₀)`
is positive definite, which the online appendix takes from Mohammadi and van de Geer (2005)) are
proved (`neg_of_isLocalMax_of_hasDerivAt`).

**Condition CRA, verified.** (i): `|m| ≤ 1`, `M₀` continuous with a well-separated maximum
(`exists_gap_of_isCompact`); (ii): the derivatives of `M₀ = B − A − P(y = −1)`
(`integral_ermCrit`); (iii): the envelope `d̄^δ = 1(x ∈ [θ₀ − δ, θ₀ + δ))` (`ermEnv`) with
`E (d̄^δ)² ≤ 2Lδ` (`exists_abs_ermF_sub_le`) and the uniform entropy bound from the VC property
(`card_le_two_of_shatters_subgraph_ermCrit`, `exists_uniformEntropyIntegral_incrClass_ermCrit_le`);
(iv): the covariance limit (`integral_ermCrit_sub_mul_sub`, `tendsto_mul_sub_of_hasDerivAt`);
(v): the Lindeberg condition (trivial, `d̄ ≤ 1`) and `E|m(θ) − m(θ')| ≤ L|θ − θ'|`. The
pointwise separability and measurability hypotheses are proved
(`exists_countable_approx_cubeRootClass_ermCrit`, `measurable_indepSignedSup_of_approx`).

**Literature hypotheses.**
* `hmax0`, `hmax`: Pollard (1989), *Asymptotics via empirical processes*, Statist. Sci. 4,
  Theorem 4.2, for the VC classes `{m(·, θ)}` (envelope `1`) and `𝒟^δ` (envelope `d̄^δ`), in the
  form used in the online appendix (pp. 1, 4–5). They hold for some constants `K₀`, `C` (and
  for `n ≥ 1`; at `n = 0` the right sides vanish, hence `∀ᶠ n`).
* The limit process: `G0` with tight Borel versions `G0K K` on `ℓ^∞(K)` with the Gaussian
  marginals of covariance `C_ERM`, and a measurable `sl` that is a.s. the unique maximizer of
  `G₀(s) − ½H₀s²` (with upper semicontinuous paths). Such a process exists: a two-sided Brownian
  motion with continuous paths, whose path minus a strictly concave quadratic has an a.s. unique
  maximum (Kim and Pollard (1990), Ann. Statist. 18, Lemma 2.6). These properties are
  hypotheses here; such a process is constructed in
  `exists_twoSidedBrownianMotion_limit` (`EmpiricalProcess.Probability.BrownianContinuous`), and
  `weakConv_ermEstimator_argmax_of_pollard` (`EmpiricalProcess.Literature.CubeRootExamplesBM`)
  discharges them.
The tightness of `sl` is proved (`isTightMeasureSet_singleton`).

**Non-vacuity.** The primitive conditions hold for a concrete distribution
(`ermExample_conditions`), and an exact maximizer of `M̂ₙ` satisfies `hθhatΘ` and `hnear`
(`ermEstimator_mem`, `tendsto_near_ermEstimator`); `weakConv_ermExample_argmax` is the resulting
instance, with only the literature hypotheses left; `weakConv_ermExample_argmax_of_pollard`
(`EmpiricalProcess.Literature.CubeRootExamplesBM`) also discharges the limit-process hypotheses,
leaving only Pollard's maximal inequality, and `weakConv_ermEstimator_argmax_of_conditions`
(`EmpiricalProcess.Literature.CubeRootPollard`) discharges that too. -/
theorem weakConv_ermEstimator_argmax (P : Measure (Bool × ℝ)) [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ : Set ℝ} (hΘ : IsCompact Θ) {θ0 η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    (hF : Continuous (ermF P)) {f : ℝ → ℝ}
    (hFd : ∀ θ ∈ ball θ0 η, HasDerivAt (ermF P) (f θ) θ) (hfc : ContinuousOn f (ball θ0 η))
    {d d' : ℝ → ℝ} (hDd : ∀ θ ∈ ball θ0 η, HasDerivAt (fun θ => ermB P θ - ermA P θ) (d θ) θ)
    (hdd : ∀ θ ∈ ball θ0 η, HasDerivAt d (d' θ) θ) (hd'c : ContinuousAt d' θ0)
    (hd'0 : d' θ0 ≠ 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, ermCrit θ z ∂P < ∫ z, ermCrit θ0 z ∂P)
    {K0 C : ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) -
        ∫ z, ermCrit θ z ∂P|) ≤ ENNReal.ofReal (K0 * Real.sqrt (1 / n)))
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - ∫ z, ermCrit θ z ∂P)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (C * Real.sqrt ((∫ z, ermEnv θ0 δ z ^ 2 ∂P) / n)))
    {G0 : Ω' → ℝ → ℝ} {G0K : ∀ K : Set ℝ, Ω' → LInf K}
    (hG0K : ∀ K : Set ℝ, IsCompact K → ∀ ω (s : K), G0K K ω s = G0 ω s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K),
      IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set ℝ, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) = ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun j l => f θ0 * (min (c j : ℝ) (c l) - min (c j : ℝ) 0 - min 0 (c l : ℝ))))
    {θhat : ∀ n, (Fin n → Bool × ℝ) → ℝ} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, ermCrit (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i)}) atTop (𝓝 0))
    {sl : Ω' → ℝ} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s + d' θ0 * s ^ 2 / 2) ∧
      ∀ s, s ≠ sl ω → G0 ω s + d' θ0 * s ^ 2 / 2 < G0 ω (sl ω) + d' θ0 * sl ω ^ 2 / 2) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (P'.map sl) := by
  set r : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  set M0 : ℝ → ℝ := fun θ => ∫ z, ermCrit θ z ∂P with hM0
  have hη2 : 0 < η / 2 := by linarith
  have hball2 : ball θ0 (η / 2) ⊆ ball θ0 η := ball_subset_ball (by linarith)
  have hr0 : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hrpos : ∀ᶠ n in atTop, 0 < r n := hr.eventually_gt_atTop 0
  have hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * 1 = r n ^ 3 := Eventually.of_forall fun n => by
    simp only [hrdef, mul_one]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  -- the population criterion and its derivatives
  have hM0eq : ∀ θ, M0 θ = ermB P θ - ermA P θ - P.real {z | z.1 = false} :=
    integral_ermCrit P
  have hM0cont : Continuous M0 := by
    have : M0 = fun θ => ermB P θ - ermA P θ - P.real {z | z.1 = false} := funext hM0eq
    rw [this]
    exact ((continuous_ermB P hF).sub (continuous_ermA P hF)).sub continuous_const
  have hM0d : ∀ θ ∈ ball θ0 η, HasDerivAt M0 (d θ) θ := by
    intro θ hθ
    have : M0 = fun θ => ermB P θ - ermA P θ - P.real {z | z.1 = false} := funext hM0eq
    rw [this]
    exact (hDd θ hθ).sub_const _
  have hlocmax : IsLocalMax M0 θ0 := by
    filter_upwards [ball_mem_nhds θ0 hη] with θ hθ
    rcases eq_or_ne θ θ0 with h | hne
    · rw [h]
    · exact (huniq θ (hint hθ) hne).le
  have hd0 : d θ0 = 0 := hlocmax.hasDerivAt_eq_zero (hM0d θ0 (mem_ball_self hη))
  have hd'neg : d' θ0 < 0 :=
    neg_of_isLocalMax_of_hasDerivAt (Filter.mem_of_superset (ball_mem_nhds θ0 hη) hM0d)
      (hdd θ0 (mem_ball_self hη)) hd'0 hlocmax
  set DM : ℕ → ℝ → ℝ →L[ℝ] ℝ := fun _ θ => d θ • (1 : ℝ →L[ℝ] ℝ) with hDMdef
  set D2 : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun θ =>
    ContinuousLinearMap.toSpanSingleton ℝ (d' θ • (1 : ℝ →L[ℝ] ℝ)) with hD2def
  have hD2apply : ∀ θ h k : ℝ, D2 θ h k = d' θ * h * k := fun θ h k => by
    simp [hD2def]; ring
  have hDM : ∀ n, ∀ θ ∈ ball θ0 (η / 2), HasFDerivAt (fun θ => ∫ z, ermCrit θ z ∂P) (DM n θ) θ := by
    intro n θ hθ
    have h := (hM0d θ (hball2 hθ)).hasFDerivAt
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (d θ) = d θ • (1 : ℝ →L[ℝ] ℝ) := by
      ext; simp
    rw [heq] at h
    exact h
  have hD2M : ∀ n, ∀ θ ∈ ball θ0 (η / 2), HasFDerivAt (DM n) (D2 θ) θ := by
    intro n θ hθ
    exact ((hdd θ (hball2 hθ)).smul_const (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt
  have hD2cont : ContinuousAt D2 θ0 := by
    have heq : D2 = fun θ => d' θ • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (1 : ℝ →L[ℝ] ℝ) := by
      funext θ
      refine ContinuousLinearMap.ext fun h => ContinuousLinearMap.ext fun k => ?_
      rw [hD2apply]; simp; ring
    rw [heq]
    exact hd'c.smul continuousAt_const
  have hκ : 0 < -d' θ0 / 2 := by linarith
  have hcoer : ∀ h : ℝ, 2 * (-d' θ0 / 2) * ‖h‖ ^ 2 ≤ (-D2 θ0) h h := by
    intro h
    rw [neg_apply, neg_apply, hD2apply,
      Real.norm_eq_abs, sq_abs]
    nlinarith
  -- Condition CRA (iii)
  obtain ⟨L, hL0, hL⟩ := exists_abs_ermF_sub_le P hη hFd hfc
  obtain ⟨a, b, ha, hb, hJ⟩ := exists_uniformEntropyIntegral_incrClass_ermCrit_le
  have hmom : ∀ᶠ n : ℕ in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      (1 : ℝ) * ∫ z, ermEnv θ0 δ z ^ 2 ∂P ≤ (2 * L) * δ := Eventually.of_forall fun n δ hδ hδη => by
    rw [one_mul, integral_ermEnv_sq P hδ.le]
    have h1 : θ0 + δ ∈ closedBall θ0 (η / 2) := by
      rw [mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδη.le
    have h2 : θ0 - δ ∈ closedBall θ0 (η / 2) := by
      rw [mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      exact hδη.le
    have := hL _ h1 _ h2
    rw [show θ0 + δ - (θ0 - δ) = 2 * δ by ring, abs_of_pos (by linarith : (0 : ℝ) < 2 * δ)] at this
    linarith [le_abs_self (ermF P (θ0 + δ) - ermF P (θ0 - δ))]
  have hJ0 : Tendsto (fun x : ℝ => ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0)))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ => a * max x 0 + b * Real.sqrt (max x 0) := by fun_prop
    have := ENNReal.tendsto_ofReal (hc.tendsto 0)
    simp only [max_self, Real.sqrt_zero, mul_zero, add_zero, ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- Condition CRA (iv)
  have hcov : ∀ s t : ℝ, Tendsto (fun n => r n * 1 * ∫ z, (ermCrit (θ0 + (r n)⁻¹ • s) z -
      ermCrit θ0 z) * (ermCrit (θ0 + (r n)⁻¹ • t) z - ermCrit θ0 z) ∂P) atTop
      (𝓝 (f θ0 * (min s t - min s 0 - min 0 t))) := by
    intro s t
    have hF0 := hFd θ0 (mem_ball_self hη)
    have h := ((tendsto_mul_sub_of_hasDerivAt hF0 hr (min s t)).sub
      (tendsto_mul_sub_of_hasDerivAt hF0 hr (min s 0))).sub
      (tendsto_mul_sub_of_hasDerivAt hF0 hr (min 0 t))
    rw [show f θ0 * min s t - f θ0 * min s 0 - f θ0 * min 0 t =
      f θ0 * (min s t - min s 0 - min 0 t) by ring] at h
    refine h.congr' ?_
    filter_upwards [hrpos] with n hn
    rw [smul_eq_mul, smul_eq_mul, integral_ermCrit_sub_mul_sub, mul_one]
    have hm : ∀ u v : ℝ, min (θ0 + (r n)⁻¹ * u) (θ0 + (r n)⁻¹ * v) =
        θ0 + (r n)⁻¹ * min u v := fun u v => by
      rw [min_add_add_left, mul_min_of_nonneg _ _ (inv_nonneg.2 hn.le)]
    have h1 := hm 0 t
    have h2 := hm s 0
    simp only [mul_zero, add_zero] at h1 h2
    rw [h1, h2, hm s t]
    ring
  -- separability and measurability
  have happrox := fun K n => exists_countable_approx_cubeRootClass_ermCrit Θ r θ0 K n (hr0 n)
  have hpsep : ∀ K : Set ℝ, IsCompact K → ∀ n, ∃ 𝓖 : Set (Bool × ℝ → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 (fun _ => ermCrit) K n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → Bool × ℝ → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop
          (𝓝 (cubeRootClass Θ r θ0 (fun _ => ermCrit) K n s z)) := by
    intro K _ n
    obtain ⟨S, hSc, hS⟩ := happrox K n
    refine ⟨cubeRootClass Θ r θ0 (fun _ => ermCrit) K n '' S, image_subset_range _ _,
      hSc.image _, fun s => ?_⟩
    obtain ⟨t, htS, -, htz⟩ := hS s
    exact ⟨fun k => cubeRootClass Θ r θ0 (fun _ => ermCrit) K n (t k),
      fun k => mem_image_of_mem _ (htS k), htz⟩
  have hclassm : ∀ (K : Set ℝ) (n : ℕ) (s : K),
      Measurable (cubeRootClass Θ r θ0 (fun _ => ermCrit) K n s) := fun K n s =>
    measurable_cubeRootClass (fun _ θ => measurable_ermCrit θ) n s
  have hsmeas : ∀ K : Set ℝ, IsCompact K → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (cubeRootClass Θ r θ0 (fun _ => ermCrit) K) n) δ) (x, e) := by
    intro K _ n δ _ e
    obtain ⟨S, hSc, hS⟩ := happrox K n
    refine measurable_indepSignedSup_of_approx (fun i t => (hclassm K n t).const_mul _) hSc
      (fun t => ?_) δ e
    obtain ⟨u, huS, hu, huz⟩ := hS t
    exact ⟨u, huS, hu, fun i y => (huz y).const_mul _⟩
  -- the localized process as an element of `ℓ^∞(K)`
  have hloc_bdd : ∀ (K : Set ℝ) (n : ℕ) (x : Fin n → Bool × ℝ),
      BddAbove (range fun s : K => ‖localize Θ (r n) θ0
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i)) - fun θ => ∫ z, ermCrit θ z ∂P) s‖) := by
    intro K n x
    refine ⟨r n ^ 2 * 2, ?_⟩
    rintro _ ⟨s, rfl⟩
    simp only [localize, Real.norm_eq_abs]
    by_cases hs : θ0 + (r n)⁻¹ • (s : ℝ) ∈ Θ
    · rw [indicator_of_mem hs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      gcongr
      set θ := θ0 + (r n)⁻¹ • (s : ℝ)
      have h1 : |(n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - (n : ℝ)⁻¹ * ∑ i, ermCrit θ0 (x i)| ≤ 1 := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact abs_inv_mul_sum_le_one (fun z => abs_ermCrit_sub_le_one θ θ0 z) x
      have h2 : |∫ z, ermCrit θ z ∂P - ∫ z, ermCrit θ0 z ∂P| ≤ 1 := by
        rw [← integral_sub (integrable_ermCrit P θ) (integrable_ermCrit P θ0)]
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ z, |ermCrit θ z - ermCrit θ0 z| ∂P ≤ ∫ _z, (1 : ℝ) ∂P :=
              integral_mono ((integrable_ermCrit P θ).sub (integrable_ermCrit P θ0)).abs
                (integrable_const _) fun z => abs_ermCrit_sub_le_one θ θ0 z
          _ = 1 := by simp
      simp only [Pi.sub_apply]
      calc |(n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - ∫ z, ermCrit θ z ∂P -
            ((n : ℝ)⁻¹ * ∑ i, ermCrit θ0 (x i) - ∫ z, ermCrit θ0 z ∂P)|
          ≤ |(n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - (n : ℝ)⁻¹ * ∑ i, ermCrit θ0 (x i)| +
            |∫ z, ermCrit θ z ∂P - ∫ z, ermCrit θ0 z ∂P| := by
            rw [show (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - ∫ z, ermCrit θ z ∂P -
              ((n : ℝ)⁻¹ * ∑ i, ermCrit θ0 (x i) - ∫ z, ermCrit θ0 z ∂P) =
              ((n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - (n : ℝ)⁻¹ * ∑ i, ermCrit θ0 (x i)) -
              (∫ z, ermCrit θ z ∂P - ∫ z, ermCrit θ0 z ∂P) by ring]
            exact abs_sub _ _
        _ ≤ 2 := by linarith
    · rw [indicator_of_notMem hs, abs_zero]; positivity
  -- the quadratic drift
  have hquad : ∀ s : ℝ, -(1 / 2) * (-D2 θ0) s s = d' θ0 * s ^ 2 / 2 := fun s => by
    rw [neg_apply, neg_apply, hD2apply]; ring
  have hpath' : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s + -(1 / 2) * (-D2 θ0) s s) ∧
      ∀ s, s ≠ sl ω → G0 ω s + -(1 / 2) * (-D2 θ0) s s <
        G0 ω (sl ω) + -(1 / 2) * (-D2 θ0) (sl ω) (sl ω) := by
    simp_rw [hquad]; exact hpath
  have hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | sl ω ∉ K} ≤ ENNReal.ofReal ε := by
    intro ε hε
    have : IsFiniteMeasure (P'.map sl) := Measure.isFiniteMeasure_map _ _
    obtain ⟨K, hK, hKc⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := P'.map sl)) (ENNReal.ofReal ε) (by simpa using hε)
    refine ⟨K, hK, ?_⟩
    have h := hKc _ rfl
    rwa [Measure.map_apply hslm hK.isClosed.measurableSet.compl] at h
  exact weakConv_estimator_argmax_of_CRA_iid P hη2 (hball2.trans hint) hr hrq
    (Eventually.of_forall fun _ => one_pos) (m := fun _ => ermCrit)
    (fun _ θ => measurable_ermCrit θ) (fun _ θ _ => integrable_ermCrit P θ) (M0 := M0)
    (fun ε hε => Eventually.of_forall fun n θ _ => by simp [hM0, hε.le])
    (fun δ hδ => exists_gap_of_isCompact hΘ hM0cont.continuousOn huniq hδ)
    hDM hD2M (fun ε hε => Eventually.of_forall fun θ _ => by simp [hε.le]) hD2cont
    (tendsto_const_nhds.congr fun n => by simp [hDMdef, hd0]) hκ hcoer
    (K0 := K0) (A0 := 1) (e0 := fun _ => 1) hmax0 (Eventually.of_forall fun _ => by norm_num)
    (dbar := fun _ δ => ermEnv θ0 δ) (fun _ δ => measurable_ermEnv θ0 δ)
    (fun _ δ θ _ hθ z => abs_ermCrit_sub_le_ermEnv (by simpa [Real.norm_eq_abs] using hθ) z)
    (fun _ δ => MemLp.of_bound (measurable_ermEnv θ0 δ).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ermEnv_nonneg _ _ _)]; exact ermEnv_le_one _ _ _))
    hmax hmom hJ0 (Eventually.of_forall fun n δ _ _ x => hJ Θ θ0 δ x)
    (fun R _ ε hε => ⟨1, Eventually.of_forall fun n => by
      have : {z : Bool × ℝ | (1 : ℝ) < 1 * ermEnv θ0 (R / r n) z} = ∅ := by
        ext z; simp only [mem_ofPred_eq, one_mul, mem_empty_iff_false, iff_false, not_lt]
        exact ermEnv_le_one _ _ _
      rw [this, indicator_empty, integral_zero, mul_zero, zero_div]; exact hε.le⟩)
    (fun R hR => ⟨L, by
      have hRr : Tendsto (fun n => R / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
      filter_upwards [hRr.eventually (ge_mem_nhds (half_pos hη))] with n hn θ θ' hθ hθ'
      rw [integral_abs_ermCrit_sub_eq, Real.norm_eq_abs]
      refine hL θ ?_ θ' ?_
      · rw [mem_closedBall, Real.dist_eq]; rw [Real.norm_eq_abs] at hθ; linarith
      · rw [mem_closedBall, Real.dist_eq]; rw [Real.norm_eq_abs] at hθ'; linarith⟩)
    hcov hpsep hsmeas
    (GK := fun K n x => toLInf fun s : K => localize Θ (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i)) - fun θ => ∫ z, ermCrit θ z ∂P) s)
    (fun K _ n x s => toLInf_apply (hloc_bdd K n x) s)
    hG0K hG0Km hG0Ktight hG0Kmarg hθhatΘ hnear hslm hpath' hltight

end Display9

/-! ### Exact maximizers and a concrete model -/

section Estimator

/-- `M̂ₙ(θ) = n⁻¹ ∑ᵢ m(zᵢ, θ)` takes finitely many values, so it attains its maximum on every
nonempty `Θ`: exact maximizers exist. -/
theorem exists_isMaxOn_sampleMean_ermCrit {Θ : Set ℝ} (hΘ : Θ.Nonempty) (n : ℕ)
    (x : Fin n → Bool × ℝ) : ∃ θ ∈ Θ, ∀ θ' ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, ermCrit θ' (x i) ≤ (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) := by
  set g : ℝ → ℝ := fun θ => (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i)
  set G : (Fin n → Bool) → ℝ := fun v => (n : ℝ)⁻¹ * ∑ i,
    (-boolSign (x i).1 * (if v i then 1 else 0) - (if (x i).1 then 0 else 1))
  have hgG : ∀ θ, g θ = G fun i => decide ((x i).2 < θ) := by
    intro θ
    simp only [g, G]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ermCrit_eq]
    by_cases h : (x i).2 < θ
    · simp [ltInd_of_lt h, h]
    · simp [ltInd_of_le (not_lt.1 h), h]
  have hfin : (g '' Θ).Finite :=
    (Set.finite_range G).subset (by rintro _ ⟨θ, -, rfl⟩; exact ⟨_, (hgG θ).symm⟩)
  have hne : (g '' Θ).Nonempty := hΘ.image g
  obtain ⟨θ, hθ, hθeq⟩ := hne.csSup_mem hfin
  refine ⟨θ, hθ, fun θ' hθ' => ?_⟩
  change g θ' ≤ g θ
  rw [hθeq]
  exact le_csSup hfin.bddAbove (mem_image_of_mem g hθ')

/-- An exact maximizer of `M̂ₙ` over `Θ` (for `Θ` nonempty). -/
noncomputable def ermEstimator {Θ : Set ℝ} (hΘ : Θ.Nonempty) (n : ℕ) (x : Fin n → Bool × ℝ) :
    ℝ :=
  Classical.choose (exists_isMaxOn_sampleMean_ermCrit hΘ n x)

theorem ermEstimator_mem {Θ : Set ℝ} (hΘ : Θ.Nonempty) (n : ℕ) (x : Fin n → Bool × ℝ) :
    ermEstimator hΘ n x ∈ Θ :=
  (Classical.choose_spec (exists_isMaxOn_sampleMean_ermCrit hΘ n x)).1

/-- **Exact maximizers satisfy the near-maximization hypothesis** `hnear` of
`weakConv_ermEstimator_argmax`, for every probability law `P` (the events are empty). -/
theorem tendsto_near_ermEstimator (P : Measure (Bool × ℝ)) {Θ : Set ℝ} (hΘ : Θ.Nonempty)
    {r : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, ermCrit (ermEstimator hΘ n x) (x i) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i)}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr fun n => ?_
  symm
  refine Eq.trans ?_ (measure_empty (μ := Measure.pi fun _ : Fin n => P))
  apply congrArg (fun s => (Measure.pi fun _ : Fin n => P) s)
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
  intro θ hθ
  have h := (Classical.choose_spec (exists_isMaxOn_sampleMean_ermCrit hΘ n x)).2 θ hθ
  have : 0 ≤ ε / r n ^ 2 := div_nonneg hε.le (sq_nonneg _)
  exact h.trans (le_add_of_nonneg_right this)

end Estimator

section Example

/-- A feature without atoms has a continuous distribution function `F(θ) = P(x < θ)`
(the form `hF` of Condition ERM (ii) used in `weakConv_ermEstimator_argmax`). -/
theorem continuous_ermF_of_noAtoms (P : Measure (Bool × ℝ)) [IsFiniteMeasure P]
    (h : ∀ t, P {z | z.2 = t} = 0) : Continuous (ermF P) := by
  have heq : ermF P = fun θ => ∫ z, ltInd θ z.2 ∂P := funext fun θ =>
    (integral_ltInd_comp_snd P θ).symm
  rw [heq, continuous_iff_continuousAt]
  intro θ0
  refine continuousAt_of_dominated (bound := fun _ => 1)
    (Eventually.of_forall fun θ => (measurable_ltInd_comp_snd θ).aestronglyMeasurable)
    (Eventually.of_forall fun θ => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ltInd_nonneg _ _)]; exact ltInd_le_one _ _)
    (integrable_const _) ?_
  have hnull : ∀ᵐ z ∂P, z.2 ≠ θ0 := by
    rw [ae_iff]; simpa using h θ0
  filter_upwards [hnull] with z hz
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [lt_mem_nhds hlt] with θ hθ
    exact (ltInd_of_lt hθ).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [gt_mem_nhds hgt] with θ hθ
    exact (ltInd_of_le hθ.le).symm

/-- The sub-probability measure `g(x) dx` on `[0, 1]`. -/
noncomputable def unitWithDensity (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun x => ENNReal.ofReal (g x)

theorem unitWithDensity_Iio {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ g x)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    unitWithDensity g (Iio θ) = ENNReal.ofReal (∫ x in (0 : ℝ)..θ, g x) := by
  rw [unitWithDensity, withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict
    measurableSet_Iio]
  have hset : Iio θ ∩ Icc (0 : ℝ) 1 = Ico 0 θ := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h, h', -⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨h, h', by linarith⟩
  rw [hset, intervalIntegral.integral_of_le h0, ← integral_Ico_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (hg.integrableOn_Icc).mono_set Ico_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall fun x hx => ?_)
    exact hg0 x hx.1 (by linarith [hx.2])

theorem unitWithDensity_univ {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ g x) :
    unitWithDensity g univ = ENNReal.ofReal (∫ x in (0 : ℝ)..1, g x) := by
  rw [unitWithDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · exact hg.integrableOn_Icc
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => ?_)
    exact hg0 x hx.1 hx.2

theorem unitWithDensity_singleton (g : ℝ → ℝ) (t : ℝ) : unitWithDensity g {t} = 0 := by
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply (measurableSet_singleton t)]
  exact measure_mono_null inter_subset_left Real.volume_singleton

/-- **A concrete model**: `x ~ Uniform[0, 1]` and `P(y = 1 | x) = x`, as
`P = (x dx on [0, 1]) ⊗ δ_{y = 1} + ((1 − x) dx on [0, 1]) ⊗ δ_{y = −1}`. -/
noncomputable def ermExample : Measure (Bool × ℝ) :=
  (unitWithDensity fun x => x).map (Prod.mk true) +
    (unitWithDensity fun x => 1 - x).map (Prod.mk false)

theorem ermExample_apply {S : Set (Bool × ℝ)} (hS : MeasurableSet S) :
    ermExample S = unitWithDensity (fun x => x) (Prod.mk true ⁻¹' S) +
      unitWithDensity (fun x => 1 - x) (Prod.mk false ⁻¹' S) := by
  rw [ermExample, Measure.add_apply, Measure.map_apply measurable_prodMk_left hS,
    Measure.map_apply measurable_prodMk_left hS]

theorem integral_id_zero_to (θ : ℝ) : ∫ x in (0 : ℝ)..θ, x = θ ^ 2 / 2 := by
  rw [integral_id]; ring

theorem integral_one_sub_id_zero_to (θ : ℝ) : ∫ x in (0 : ℝ)..θ, (1 - x) = θ - θ ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id, intervalIntegral.integral_const]
  simp

instance : IsProbabilityMeasure ermExample := by
  constructor
  rw [ermExample_apply MeasurableSet.univ, preimage_univ, preimage_univ,
    unitWithDensity_univ (g := fun x => x) continuous_id' (fun x h _ => h),
    unitWithDensity_univ (g := fun x => 1 - x) (continuous_const.sub continuous_id')
      (fun x _ h => by linarith),
    integral_id_zero_to, integral_one_sub_id_zero_to,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem ermA_ermExample {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : ermA ermExample θ = θ ^ 2 / 2 := by
  have hS : MeasurableSet {z : Bool × ℝ | z.1 = true ∧ z.2 < θ} :=
    (measurableSet_label_eq true).inter (measurableSet_feature_lt θ)
  have e1 : Prod.mk true ⁻¹' {z : Bool × ℝ | z.1 = true ∧ z.2 < θ} = Iio θ := by ext; simp
  have e2 : Prod.mk false ⁻¹' {z : Bool × ℝ | z.1 = true ∧ z.2 < θ} = ∅ := by ext; simp
  rw [ermA, measureReal_def, ermExample_apply hS, e1, e2, measure_empty, add_zero,
    unitWithDensity_Iio (g := fun x => x) continuous_id' (fun x h _ => h) h0 h1,
    integral_id_zero_to,
    ENNReal.toReal_ofReal (by positivity)]

theorem ermB_ermExample {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ermB ermExample θ = θ - θ ^ 2 / 2 := by
  have hS : MeasurableSet {z : Bool × ℝ | z.1 = false ∧ z.2 < θ} :=
    (measurableSet_label_eq false).inter (measurableSet_feature_lt θ)
  have e1 : Prod.mk true ⁻¹' {z : Bool × ℝ | z.1 = false ∧ z.2 < θ} = ∅ := by ext; simp
  have e2 : Prod.mk false ⁻¹' {z : Bool × ℝ | z.1 = false ∧ z.2 < θ} = Iio θ := by ext; simp
  rw [ermB, measureReal_def, ermExample_apply hS, e1, e2, measure_empty, zero_add,
    unitWithDensity_Iio (g := fun x => 1 - x) (continuous_const.sub continuous_id')
      (fun x _ h => by linarith) h0 h1,
    integral_one_sub_id_zero_to, ENNReal.toReal_ofReal (by nlinarith)]

/-- **Non-vacuity of the primitive conditions of `weakConv_ermEstimator_argmax`**: for
`ermExample` (`x ~ Uniform[0, 1]`, `P(y = 1 | x) = x`), `Θ = [0, 1]`, `θ₀ = 1/2`, `η = 1/2`,
`f = 1`, `d(θ) = 1 − 2θ` and `d' = −2` (so `H₀ = 2 = 2 p(θ₀) f(θ₀)` and
`C_ERM(s, t) = min(|s|, |t|) 1(sgn s = sgn t)`), every primitive hypothesis of the theorem holds:
`η > 0`, continuity of `F`, the derivative conditions, continuity of `d'` at `θ₀`,
`d'(θ₀) ≠ 0`, and unique maximization of `M₀`. -/
theorem ermExample_conditions :
    Continuous (ermF ermExample) ∧
    (∀ θ ∈ ball (1 / 2 : ℝ) (1 / 2), HasDerivAt (ermF ermExample) ((fun _ => (1 : ℝ)) θ) θ) ∧
    ContinuousOn (fun _ : ℝ => (1 : ℝ)) (ball (1 / 2) (1 / 2)) ∧
    (∀ θ ∈ ball (1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun θ => ermB ermExample θ - ermA ermExample θ) (1 - 2 * θ) θ) ∧
    (∀ θ ∈ ball (1 / 2 : ℝ) (1 / 2), HasDerivAt (fun θ : ℝ => 1 - 2 * θ) (-2) θ) ∧
    ContinuousAt (fun _ : ℝ => (-2 : ℝ)) (1 / 2) ∧ (0 : ℝ) < 1 / 2 ∧ ((-2 : ℝ) ≠ 0) ∧
    ball (1 / 2 : ℝ) (1 / 2) ⊆ Icc 0 1 ∧ IsCompact (Icc (0 : ℝ) 1) ∧
    ∀ θ ∈ Icc (0 : ℝ) 1, θ ≠ 1 / 2 →
      ∫ z, ermCrit θ z ∂ermExample < ∫ z, ermCrit (1 / 2) z ∂ermExample := by
  have hball : ∀ θ ∈ ball (1 / 2 : ℝ) (1 / 2), 0 < θ ∧ θ < 1 := by
    intro θ hθ
    rw [mem_ball, Real.dist_eq, abs_lt] at hθ
    constructor <;> linarith
  have hnhds : ∀ θ ∈ ball (1 / 2 : ℝ) (1 / 2), ∀ᶠ u in 𝓝 θ, 0 ≤ u ∧ u ≤ 1 := by
    intro θ hθ
    obtain ⟨h0, h1⟩ := hball θ hθ
    filter_upwards [lt_mem_nhds h0, gt_mem_nhds h1] with u hu0 hu1
    exact ⟨hu0.le, hu1.le⟩
  have hF : ∀ θ, 0 ≤ θ → θ ≤ 1 → ermF ermExample θ = θ := by
    intro θ h0 h1
    rw [ermF_eq_add, ermA_ermExample h0 h1, ermB_ermExample h0 h1]; ring
  have hD : ∀ θ, 0 ≤ θ → θ ≤ 1 →
      ermB ermExample θ - ermA ermExample θ = θ - θ ^ 2 := by
    intro θ h0 h1
    rw [ermA_ermExample h0 h1, ermB_ermExample h0 h1]; ring
  have hfalse : ermExample.real {z | z.1 = false} = 1 / 2 := by
    have hS := measurableSet_label_eq false
    have e1 : Prod.mk true ⁻¹' {z : Bool × ℝ | z.1 = false} = ∅ := by ext; simp
    have e2 : Prod.mk false ⁻¹' {z : Bool × ℝ | z.1 = false} = univ := by ext; simp
    rw [measureReal_def, ermExample_apply hS, e1, e2, measure_empty, zero_add,
      unitWithDensity_univ (g := fun x => 1 - x) (continuous_const.sub continuous_id')
      (fun x _ h => by linarith),
      integral_one_sub_id_zero_to, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine ⟨continuous_ermF_of_noAtoms _ fun t => ?_, fun θ hθ => ?_, continuousOn_const,
    fun θ hθ => ?_, fun θ _ => ?_, continuousAt_const, by norm_num, by norm_num, fun θ hθ => ?_,
    isCompact_Icc,
    fun θ hθ hne => ?_⟩
  · have hS : MeasurableSet {z : Bool × ℝ | z.2 = t} := measurable_snd (measurableSet_singleton t)
    have e1 : Prod.mk true ⁻¹' {z : Bool × ℝ | z.2 = t} = {t} := by ext; simp
    have e2 : Prod.mk false ⁻¹' {z : Bool × ℝ | z.2 = t} = {t} := by ext; simp
    rw [ermExample_apply hS, e1, e2, unitWithDensity_singleton, unitWithDensity_singleton,
      add_zero]
  · refine (hasDerivAt_id θ).congr_of_eventuallyEq ?_
    filter_upwards [hnhds θ hθ] with u hu
    exact hF u hu.1 hu.2
  · have h : HasDerivAt (fun θ : ℝ => θ - θ ^ 2) (1 - 2 * θ) θ := by
      convert (hasDerivAt_id' θ).sub (hasDerivAt_pow 2 θ) using 1; norm_num
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hnhds θ hθ] with u hu
    exact hD u hu.1 hu.2
  · simpa using ((hasDerivAt_id θ).const_mul 2).const_sub 1
  · obtain ⟨h0, h1⟩ := hball θ hθ; exact ⟨h0.le, h1.le⟩
  · rw [integral_ermCrit, integral_ermCrit, hD θ hθ.1 hθ.2, hD (1 / 2) (by norm_num) (by norm_num)]
    have : 0 < (θ - 1 / 2) ^ 2 := by
      have := sub_ne_zero.2 hne; positivity
    nlinarith

/-- **Display (9) for the concrete model `ermExample`** (`x ~ Uniform[0, 1]`,
`P(y = 1 | x) = x`), with `Θ = [0, 1]`, `θ₀ = 1/2` and the exact maximizer `θ̂ₙ = ermEstimator`:
`n^{1/3}(θ̂ₙ − 1/2) ⇝ argmax_s {G₀(s) − s²}`, `G₀` a standard two-sided Brownian motion
(`f(θ₀) = 1`, `H₀ = 2`). All primitive conditions and the estimator hypotheses of
`weakConv_ermEstimator_argmax` are discharged (`ermExample_conditions`, `ermEstimator_mem`,
`tendsto_near_ermEstimator`); only the literature hypotheses remain: Pollard (1989,
Theorem 4.2) as `hmax0`, `hmax`, and the properties of the limit process (existence of a
two-sided Brownian motion with continuous paths; a.s. unique maximizer, Kim and Pollard (1990),
Lemma 2.6). The latter are discharged in `weakConv_ermExample_argmax_of_pollard`
(`EmpiricalProcess.Literature.CubeRootExamplesBM`) with
`exists_twoSidedBrownianMotion_limit` (`EmpiricalProcess.Probability.BrownianContinuous`).
`weakConv_ermExample_argmax_unconditional` (`EmpiricalProcess.Literature.CubeRootPollard`) also
proves `hmax0`, `hmax`, leaving no hypotheses. -/
theorem weakConv_ermExample_argmax {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {K0 C : ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => ermExample)
      (fun x => ⨆ θ ∈ Icc (0 : ℝ) 1, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) -
        ∫ z, ermCrit θ z ∂ermExample|) ≤ ENNReal.ofReal (K0 * Real.sqrt (1 / n)))
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < 1 / 2 / 2 →
      outerLIntegral (Measure.pi fun _ : Fin n => ermExample) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - ∫ z, ermCrit θ z ∂ermExample)
        (fun θ => ‖θ - 1 / 2‖) (1 / 2) δ) ≤
        ENNReal.ofReal (C * Real.sqrt ((∫ z, ermEnv (1 / 2) δ z ^ 2 ∂ermExample) / n)))
    {G0 : Ω' → ℝ → ℝ} {G0K : ∀ K : Set ℝ, Ω' → LInf K}
    (hG0K : ∀ K : Set ℝ, IsCompact K → ∀ ω (s : K), G0K K ω s = G0 ω s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K),
      IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set ℝ, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) = ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun j l => min (c j : ℝ) (c l) - min (c j : ℝ) 0 - min 0 (c l : ℝ)))
    {sl : Ω' → ℝ} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s - s ^ 2) ∧
      ∀ s, s ≠ sl ω → G0 ω s - s ^ 2 < G0 ω (sl ω) - sl ω ^ 2) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => ermExample)
      (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) •
        (ermEstimator (nonempty_Icc.2 zero_le_one) n x - 1 / 2)) atTop (P'.map sl) := by
  obtain ⟨hF, hFd, hfc, hDd, hdd, hd'c, hη, hd'0, hint, hΘ, huniq⟩ := ermExample_conditions
  refine weakConv_ermEstimator_argmax ermExample hΘ hη hint hF hFd hfc hDd hdd hd'c hd'0 huniq
    hmax0 hmax hG0K hG0Km hG0Ktight (fun K hK k c => by simpa using hG0Kmarg K hK k c)
    (fun n x => ermEstimator_mem _ n x)
    (fun ε hε => tendsto_near_ermEstimator ermExample _ hε) hslm ?_
  filter_upwards [hpath] with ω h
  have e : ∀ s : ℝ, G0 ω s + -2 * s ^ 2 / 2 = G0 ω s - s ^ 2 := fun s => by ring
  simpa only [e] using h

end Example

end CubeRoot

end EmpiricalProcess
