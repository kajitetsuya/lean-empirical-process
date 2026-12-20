/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ClassificationBrackets
import EmpiricalProcess.Statistics.SupportVectorMachines

/-!
# Classification with the Bayes classifier: the margin function and finite classes

van der Vaart and Wellner (2023), §3.4.11 "Classification" (pp. 457–460), Lemma 3.4.22 and
Theorem 3.4.23. The library's Theorem 3.4.23 (`classification_rate`) takes a margin function
`g ≥ 0` and the excess-risk identity `P(m_θ − m_θ₀) = ∫_{θ ≠ θ₀} g dQ` as hypotheses. This file
constructs `g` when the labelled observations have the joint law `P = μ ⊗ κ` (inputs with law
`μ`, labels drawn from a Markov kernel `κ`), with `η(x) = κ(x){1}`, the Bayes classifier
`θ₀ = 2·1_{η > 1/2} − 1` and `g = |2η − 1|`, and so discharges these hypotheses. It then
derives the rate for an arbitrary finite class of classifiers, with all entropy hypotheses
discharged, and gives an example in which every hypothesis holds.

## Main results

* `bayesClassifier`, `bayesMargin`: `θ₀(x) = 1{η(x) > 1/2}` (`Bool` encoding) and
  `g(x) = |2η(x) − 1|`.
* `integral_zeroOneLoss_sub_bayesClassifier`: **the identity in the proof of Lemma 3.4.22**
  (p. 458): `P m_θ − P m_θ₀ = ∫_{θ ≠ θ₀} |2η − 1| dμ` for every measurable classifier `θ`. In
  particular `θ₀` minimizes the risk over all measurable classifiers
  (`integral_zeroOneLoss_bayesClassifier_le`).
* `measureReal_bayesMargin_lt_le`: the book's margin condition `μ(|η − 1/2| < t) ≤ C t^ϰ`
  gives `μ(g < t) ≤ C 2^{−ϰ} t^ϰ`.
* `zeroOneExcess_ge_of_margin`: **Lemma 3.4.22**, first assertion, with the constant
  `(2^{1−ϰ} C)^{−1/ϰ}/2` (the book's `C^{−1/ϰ}` is not valid for `ϰ < 1`, see
  `tsybakov_setIntegral_ge`); `zeroOneExcess_ge_of_boundedAway`: the second assertion
  (`ϰ = ∞`), `P(m_θ − m_θ₀) ≥ c ‖m_θ − m_θ₀‖_{P,1}` when `|2η − 1| ≥ c`.
* `classification_rate_bayes`, `classification_rate_l2Bracketing_bayes`,
  `classification_disagreement_rate_bayes`: **Theorem 3.4.23** for `P = μ ⊗ κ` with the Bayes
  classifier and the book's margin condition; the margin function and the excess-risk identity
  are no longer hypotheses.
* `bBracketingIntegral_lossDiff_finite_le`: for a finite class `S` of `k` measurable
  classifiers, `J̃_[](δ, {m_θ₀ − m_θ : θ ∈ S}, ‖·‖_{P,B}) ≤ δ (1 + log k)^{1/2}`.
* `classification_rate_finite`: **Theorem 3.4.23 for a finite class**, every entropy and rate
  hypothesis discharged: for a near-minimizer `θ̂ₙ` of the empirical risk over a finite class
  containing the Bayes classifier, under the margin condition with exponent `ϰ`,
  `P(m_θ̂ₙ − m_θ₀) = O*_P(n^{−(ϰ+1)/(ϰ+2)})`. This is the rate of Example 3.4.24 (p. 459) without
  its logarithmic factor (a finite class has bounded entropy).
* `ermClassifier`, `classification_rate_erm`: the same for an exact empirical risk minimizer;
  `boundedOuterProb_ermClassifier_near`: the near-minimization hypothesis holds for it.
* `sqrt_two_mul_rpow_scale`, `finiteClassRate_rpow_eq`: the scaling of the radius
  `ρ(δ) = (2 (c δ²)^γ)^{1/2}` and the rate identity `δₙ^{ϰ/(ϰ+1)} = √n δₙ²` for
  `δₙ = n^{−(ϰ+1)/(2(ϰ+2))}`.
* `classification_rate_erm_nonvacuous`: an example with every hypothesis discharged: inputs in
  `{0, 1}` with equal probabilities, `η(0) = 1/4`, `η(1) = 3/4`, all four classifiers, i.i.d.
  observations on the infinite product space and the empirical risk minimizer; the excess risk is
  `O*_P(n^{−2/3})`.

## Generality and encodings

* `X` is an arbitrary measurable space, `μ` a probability measure and `κ` an arbitrary Markov
  kernel (every law on `X × {−1, 1}` with first marginal `μ` has this form when a regular
  conditional law exists). Labels are `Bool` (`true ↦ 1`, `false ↦ −1`) and classifiers are
  `X → Bool`, as in `RateApplications`.
* The margin condition is taken in the form of Lemma 3.4.22, `μ(|η − 1/2| < t) ≤ C t^ϰ`; the
  form of Theorem 3.4.23 with `≤ t` implies it.
* The finite-class theorem needs only that each observation has law `P` and that the
  observations are independent; `θ̂ₙ` may be any map into the class (no measurability).

## Not formalized

Example 3.4.26 for `d ≥ 3` (the book's route through Addendum 3.4.3). Example 3.4.25 in
input dimension one is `classification_rate_realThreshold` and
`classification_rate_realThreshold_boundedAway`. Its genuine finite-margin ERM model is
`classification_rate_realThreshold_nonvacuous`. For positive boundary dimension the
smooth-classifier rates are `classification_rate_smooth_subgraphs` for finite margin
exponents and `classification_rate_smooth_subgraphs_boundedAway` for a positive gap.
Fixed finite intersections are `classification_rate_finiteMin_smooth_subgraphs` and
`classification_rate_finiteMin_smooth_subgraphs_boundedAway`. The uniform-entropy
version of Theorem 3.4.23 is
`classification_rate_uniformEntropy`; Example 3.4.24 for infinite VC classes is
`classification_rate_vc` and Example 3.4.26 is `classification_rate_convex`.
-/

namespace EmpiricalProcess.RateApplications

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open MEstimators (BoundedOuterProb)
open SupportVectorMachines (condProb integral_compProd_bool measurable_condProb condProb_mem)

variable {X : Type*} [MeasurableSpace X]

/-! ### The Bayes classifier and the margin function -/

/-- The Bayes classifier `θ₀ = 2·1_{η > 1/2} − 1` (p. 457), in the `Bool` encoding:
`θ₀(x) = true` iff `η(x) = κ(x){1} > 1/2`. -/
noncomputable def bayesClassifier (κ : Kernel X Bool) (x : X) : Bool :=
  decide (1 / 2 < condProb κ x)

/-- The margin function `g = |2η − 1|` of Lemma 3.4.22. -/
noncomputable def bayesMargin (κ : Kernel X Bool) (x : X) : ℝ := |2 * condProb κ x - 1|

theorem measurable_bayesClassifier (κ : Kernel X Bool) : Measurable (bayesClassifier κ) := by
  refine measurable_to_bool ?_
  have : bayesClassifier κ ⁻¹' {true} = {x | 1 / 2 < condProb κ x} := by
    ext x; simp [bayesClassifier]
  rw [this]
  exact measurableSet_lt measurable_const (measurable_condProb κ)

theorem measurable_bayesMargin (κ : Kernel X Bool) : Measurable (bayesMargin κ) :=
  continuous_abs.measurable.comp ((measurable_condProb κ).const_mul 2 |>.sub_const 1)

theorem bayesMargin_nonneg (κ : Kernel X Bool) (x : X) : 0 ≤ bayesMargin κ x := abs_nonneg _

theorem bayesMargin_le_one (κ : Kernel X Bool) [IsMarkovKernel κ] (x : X) :
    bayesMargin κ x ≤ 1 := by
  obtain ⟨h0, h1⟩ := condProb_mem κ x
  unfold bayesMargin
  rw [abs_le]; constructor <;> linarith

theorem integrable_bayesMargin (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] : Integrable (bayesMargin κ) μ :=
  Integrable.of_bound (measurable_bayesMargin κ).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [bayesMargin_nonneg κ x], bayesMargin_le_one κ x⟩)

/-- The conditional misclassification probability of the label `b` given `η`:
`η` if `b = −1` and `1 − η` if `b = 1`. -/
noncomputable def condMisclass (η : ℝ) (b : Bool) : ℝ := if b then 1 - η else η

/-- Pointwise form of the identity in the proof of Lemma 3.4.22. -/
theorem condMisclass_sub_bayes (η : ℝ) (b : Bool) :
    condMisclass η b - condMisclass η (decide (1 / 2 < η)) =
      if b = decide (1 / 2 < η) then 0 else |2 * η - 1| := by
  by_cases h : 1 / 2 < η
  · have h' : |2 * η - 1| = 2 * η - 1 := abs_of_pos (by linarith)
    rw [decide_eq_true h]
    cases b
    · simp [condMisclass, h']; ring
    · simp [condMisclass]
  · have h' : |2 * η - 1| = 1 - 2 * η := by rw [abs_of_nonpos (by linarith)]; ring
    rw [decide_eq_false h]
    cases b
    · simp [condMisclass]
    · simp [condMisclass, h']; ring

theorem integrable_zeroOneLoss (P : Measure (X × Bool)) [IsFiniteMeasure P] {θ : X → Bool}
    (hθ : Measurable θ) : Integrable (zeroOneLoss θ) P :=
  Integrable.of_bound (measurable_zeroOneLoss hθ).aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_zeroOneLoss_le θ z)

/-- The risk of a classifier under `P = μ ⊗ κ`, conditioning on the input (p. 458):
`P m_θ = ∫ (1 − η) 1{θ = 1} + η 1{θ = −1} dμ`. -/
theorem integral_zeroOneLoss_compProd (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] {θ : X → Bool} (hθ : Measurable θ) :
    ∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) = ∫ x, condMisclass (condProb κ x) (θ x) ∂μ := by
  rw [integral_compProd_bool μ κ (integrable_zeroOneLoss _ hθ)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [zeroOneLoss, condMisclass]
  cases θ x <;> simp

theorem integrable_condMisclass (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] {θ : X → Bool} (hθ : Measurable θ) :
    Integrable (fun x => condMisclass (condProb κ x) (θ x)) μ := by
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun x => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    exact Measurable.ite (hθ (measurableSet_singleton true))
      (measurable_const.sub (measurable_condProb κ)) (measurable_condProb κ)
  · obtain ⟨h0, h1⟩ := condProb_mem κ x
    simp only [condMisclass, Real.norm_eq_abs]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- **The excess-risk identity** of the proof of Lemma 3.4.22 (p. 458): for `P = μ ⊗ κ` and every
measurable classifier `θ`, `P m_θ − P m_θ₀ = ∫_{θ ≠ θ₀} |2η − 1| dμ`, with `θ₀` the Bayes
classifier. This is the hypothesis `hexcess` of `classification_rate` with `g = |2η − 1|`. -/
theorem integral_zeroOneLoss_sub_bayesClassifier (μ : Measure X) [IsFiniteMeasure μ]
    (κ : Kernel X Bool) [IsMarkovKernel κ] {θ : X → Bool} (hθ : Measurable θ) :
    ∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ) =
      ∫ x in {x | θ x ≠ bayesClassifier κ x}, bayesMargin κ x ∂μ := by
  have hb := measurable_bayesClassifier κ
  have hA : MeasurableSet {x | θ x ≠ bayesClassifier κ x} := (measurableSet_eq_fun hθ hb).compl
  rw [integral_zeroOneLoss_compProd μ κ hθ, integral_zeroOneLoss_compProd μ κ hb,
    ← integral_sub (integrable_condMisclass μ κ hθ) (integrable_condMisclass μ κ hb),
    ← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [show bayesClassifier κ x = decide (1 / 2 < condProb κ x) from rfl,
    condMisclass_sub_bayes]
  by_cases h : θ x = decide (1 / 2 < condProb κ x)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), indicator_of_notMem]
    simpa [bayesClassifier] using h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      indicator_of_mem (by simpa [bayesClassifier] using h)]
    rfl

/-- The Bayes classifier minimizes the classification risk over all measurable classifiers
(p. 457). -/
theorem integral_zeroOneLoss_bayesClassifier_le (μ : Measure X) [IsFiniteMeasure μ]
    (κ : Kernel X Bool) [IsMarkovKernel κ] {θ : X → Bool} (hθ : Measurable θ) :
    ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ) ≤ ∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) := by
  have h := integral_zeroOneLoss_sub_bayesClassifier μ κ hθ
  have h0 : 0 ≤ ∫ x in {x | θ x ≠ bayesClassifier κ x}, bayesMargin κ x ∂μ :=
    setIntegral_nonneg (measurableSet_eq_fun hθ (measurable_bayesClassifier κ)).compl
      fun x _ => bayesMargin_nonneg κ x
  linarith

/-- The law of the input under `μ ⊗ κ` is `μ`. -/
private theorem map_fst_compProd (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] : (μ ⊗ₘ κ).map Prod.fst = μ :=
  Measure.fst_compProd μ κ

/-- The book's margin condition `μ(|η − 1/2| < t) ≤ C t^ϰ` (Lemma 3.4.22) in terms of
`g = |2η − 1|`: `μ(g < t) ≤ C 2^{−ϰ} t^ϰ`. -/
theorem measureReal_bayesMargin_lt_le (μ : Measure X) (κ : Kernel X Bool) {C kap : ℝ}
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    {t : ℝ} (ht : 0 < t) :
    μ.real {x | bayesMargin κ x < t} ≤ C / 2 ^ kap * t ^ kap := by
  have hset : {x | bayesMargin κ x < t} = {x | |condProb κ x - 1 / 2| < t / 2} := by
    ext x
    simp only [mem_ofPred_eq, bayesMargin]
    rw [show 2 * condProb κ x - 1 = 2 * (condProb κ x - 1 / 2) by ring, abs_mul,
      abs_two]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine (hT (t / 2) (by positivity)).trans (le_of_eq ?_)
  rw [Real.div_rpow ht.le zero_le_two]
  field_simp

/-- **Lemma 3.4.22** (Tsybakov's condition; p. 458), first assertion, for `P = μ ⊗ κ`: if
`μ(|η − 1/2| < t) ≤ C t^ϰ` for all `t > 0`, then for every measurable classifier `θ`, with
`q = μ(θ ≠ θ₀) = ‖m_θ − m_θ₀‖_{P,1}`, `P(m_θ − m_θ₀) ≥ (q/(2^{1−ϰ}C))^{1/ϰ} q/2`, i.e.
`P(m_θ − m_θ₀) ≥ (2^{1−ϰ}C)^{−1/ϰ} ‖m_θ − m_θ₀‖_{P,1}^{1+1/ϰ}/2`. The book's constant `C^{−1/ϰ}`
is not valid for `ϰ < 1` (`tsybakov_setIntegral_ge`); the constant here is the library's. -/
theorem zeroOneExcess_ge_of_margin (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] {C kap : ℝ} (hC : 0 < C) (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    {θ : X → Bool} (hθ : Measurable θ) :
    (μ.real {x | θ x ≠ bayesClassifier κ x} / (2 * (C / 2 ^ kap))) ^ (1 / kap) *
        μ.real {x | θ x ≠ bayesClassifier κ x} / 2 ≤
      ∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ) := by
  rw [integral_zeroOneLoss_sub_bayesClassifier μ κ hθ]
  exact tsybakov_setIntegral_ge μ (measurable_bayesMargin κ) (bayesMargin_nonneg κ)
    (by positivity) hkap (fun t ht => measureReal_bayesMargin_lt_le μ κ hT ht)
    (measurableSet_eq_fun hθ (measurable_bayesClassifier κ)).compl
    (integrable_bayesMargin μ κ).integrableOn

/-- **Lemma 3.4.22**, second assertion (`η` bounded away from `1/2`, the case `ϰ = ∞`): if
`|2η − 1| ≥ c`, then `P(m_θ − m_θ₀) ≥ c μ(θ ≠ θ₀) = c ‖m_θ − m_θ₀‖_{P,1}`. -/
theorem zeroOneExcess_ge_of_boundedAway (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] {c : ℝ} (hc : ∀ x, c ≤ |2 * condProb κ x - 1|) {θ : X → Bool}
    (hθ : Measurable θ) :
    c * μ.real {x | θ x ≠ bayesClassifier κ x} ≤
      ∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) - ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ) := by
  rw [integral_zeroOneLoss_sub_bayesClassifier μ κ hθ]
  exact setIntegral_ge_of_const_le_real
    (measurableSet_eq_fun hθ (measurable_bayesClassifier κ)).compl (measure_ne_top _ _)
    (fun x _ => hc x) (integrable_bayesMargin μ κ).integrableOn

/-! ### Theorem 3.4.23 with the Bayes classifier -/

/-- **Theorem 3.4.23** (p. 459), bracketing version, for labelled observations with joint law
`P = μ ⊗ κ` and the Bayes classifier `θ₀`: `classification_rate` with the margin function
`g = |2η − 1|` constructed (`integral_zeroOneLoss_sub_bayesClassifier`) and the book's margin
condition `μ(|η − 1/2| < t) ≤ C t^ϰ` (`measureReal_bayesMargin_lt_le`, `K = C 2^{−ϰ}`). The
other hypotheses are those of `classification_rate`: the model `S` contains `θ₀`, `θ̂ₙ ∈ S`
nearly minimizes the empirical risk, and the Bernstein bracketing integral of the localized loss
differences at the radius `ρ(δ) = (2 (2 (2K)^{1/ϰ} δ²)^{ϰ/(ϰ+1)})^{1/2}` is bounded by `ψₙ(δ)` with
`ψₙ(δₙ) ≲ √n δₙ²`. Conclusion: `P(m_θ̂ₙ − m_θ₀) = O*_P(δₙ²)`. -/
theorem classification_rate_bayes {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] {Z : ℕ → Ω → X × Bool} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) (S : Set (X → Bool))
    (hSm : ∀ θ ∈ S, Measurable θ) (hθ0 : bayesClassifier κ ∈ S) (θh : ℕ → Ω → X → Bool)
    (hθh : ∀ n ω, θh n ω ∈ S) {C kap : ℝ} (hC : 0 < C) (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    (δ : ℕ → ℝ) (ψ : ℕ → ℝ → ℝ) (hψ0 : ∀ n δ', 0 ≤ ψ n δ') {β C₀ : ℝ} (hβ : β < 2)
    (hβγ : β < 1 + kap / (kap + 1)) (hC₀ : 0 ≤ C₀)
    (hbr : ∀ᶠ n in atTop, ∀ δ', δ n < δ' →
      bBracketingIntegral (μ ⊗ₘ κ)
        (Real.sqrt (2 * (2 * (2 * (C / 2 ^ kap)) ^ (1 / kap) * δ' ^ 2) ^ (kap / (kap + 1))))
        ((fun θ z => -zeroOneLoss θ z - -zeroOneLoss (bayesClassifier κ) z) ''
          {θ | θ ∈ S ∧ Real.sqrt (∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) -
            ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) < δ'}) ≤
        ENNReal.ofReal (ψ n δ'))
    (hψ : ∀ᶠ n in atTop, ∀ t, 1 < t → ψ n (t * δ n) ≤ t ^ β * ψ n (δ n))
    (hrate : ∀ᶠ n in atTop, ψ n (δ n) ≤ C₀ * Real.sqrt n * δ n ^ 2)
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδ1 : ∀ᶠ n in atTop, δ n ≤ 1)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) / δ n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) / δ n := by
  have hfst := map_fst_compProd μ κ
  refine classification_rate hZ hind hlaw S hSm (bayesClassifier κ) hθ0 θh hθh (bayesMargin κ)
    (measurable_bayesMargin κ) (bayesMargin_nonneg κ)
    (by rw [hfst]; exact integrable_bayesMargin μ κ) (K := C / 2 ^ kap) (by positivity) hkap
    (fun t ht => by rw [hfst]; exact measureReal_bayesMargin_lt_le μ κ hT ht)
    (fun θ hθ => by rw [hfst]; exact integral_zeroOneLoss_sub_bayesClassifier μ κ (hSm θ hθ))
    δ ψ hψ0 hβ hβγ hC₀ hbr hψ hrate hδ hδ1 hnear

/-- **Theorem 3.4.23 with the book's `L₂` bracketing hypothesis on the classifiers**
(`classification_rate_l2Bracketing`) for `P = μ ⊗ κ` and the Bayes classifier: the margin
function and the excess-risk identity are constructed, and the margin condition is the book's. -/
theorem classification_rate_l2Bracketing_bayes {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] {Z : ℕ → Ω → X × Bool} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) (S : Set (X → Bool))
    (hSm : ∀ θ ∈ S, Measurable θ) (hθ0 : bayesClassifier κ ∈ S) (θh : ℕ → Ω → X → Bool)
    (hθh : ∀ n ω, θh n ω ∈ S) {C kap : ℝ} (hC : 0 < C) (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    (δ : ℕ → ℝ) (ψ : ℕ → ℝ → ℝ) (hψ0 : ∀ n δ', 0 ≤ ψ n δ') {β C₀ : ℝ} (hβ : β < 2)
    (hβγ : β < 1 + kap / (kap + 1)) (hC₀ : 0 ≤ C₀)
    (hbr : ∀ᶠ n in atTop, ∀ δ', δ n < δ' →
      ENNReal.ofReal (Real.sqrt 2) * l2BracketingIntegral μ
        (Real.sqrt (2 * (2 * (2 * (C / 2 ^ kap)) ^ (1 / kap) * δ' ^ 2) ^ (kap / (kap + 1))) /
          Real.sqrt 2)
        (classifierIndicator ''
          {θ | θ ∈ S ∧ Real.sqrt (∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) -
            ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) < δ'}) ≤
        ENNReal.ofReal (ψ n δ'))
    (hψ : ∀ᶠ n in atTop, ∀ t, 1 < t → ψ n (t * δ n) ≤ t ^ β * ψ n (δ n))
    (hrate : ∀ᶠ n in atTop, ψ n (δ n) ≤ C₀ * Real.sqrt n * δ n ^ 2)
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδ1 : ∀ᶠ n in atTop, δ n ≤ 1)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) / δ n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) / δ n := by
  have hfst := map_fst_compProd μ κ
  refine classification_rate_l2Bracketing hZ hind hlaw S hSm (bayesClassifier κ) hθ0 θh hθh
    (bayesMargin κ) (measurable_bayesMargin κ) (bayesMargin_nonneg κ)
    (by rw [hfst]; exact integrable_bayesMargin μ κ) (K := C / 2 ^ kap) (by positivity) hkap
    (fun t ht => by rw [hfst]; exact measureReal_bayesMargin_lt_le μ κ hT ht)
    (fun θ hθ => by rw [hfst]; exact integral_zeroOneLoss_sub_bayesClassifier μ κ (hSm θ hθ))
    δ ψ hψ0 hβ hβγ hC₀ (by rw [hfst]; exact hbr) hψ hrate hδ hδ1 hnear

/-- **Theorem 3.4.23, second assertion** (p. 459), for `P = μ ⊗ κ` and the Bayes classifier: an
excess-risk rate `P(m_θ̂ₙ − m_θ₀)^{1/2} = O*_P(δₙ)` and the book's margin condition give
`μ(θ̂ₙ ≠ θ₀) = ‖θ̂ₙ − θ₀‖_{P,1}/2 = O*_P(δₙ^{2ϰ/(ϰ+1)})`. -/
theorem classification_disagreement_rate_bayes {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Bool) [IsMarkovKernel κ]
    (S : Set (X → Bool)) (hSm : ∀ θ ∈ S, Measurable θ) (hθ0 : bayesClassifier κ ∈ S)
    (θh : ℕ → Ω → X → Bool) (hθh : ∀ n ω, θh n ω ∈ S) {C kap : ℝ} (hC : 0 < C) (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    (δ : ℕ → ℝ) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hrate : BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) / δ n) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      μ.real {x | θh n ω x ≠ bayesClassifier κ x} / (δ n ^ 2) ^ (kap / (kap + 1)) := by
  have hfst := map_fst_compProd μ κ
  have h := classification_disagreement_rate (P := μ ⊗ₘ κ) S hSm (bayesClassifier κ) hθ0 θh hθh
    (bayesMargin κ) (measurable_bayesMargin κ) (bayesMargin_nonneg κ)
    (by rw [hfst]; exact integrable_bayesMargin μ κ) (K := C / 2 ^ kap) (by positivity) hkap
    (fun t ht => by rw [hfst]; exact measureReal_bayesMargin_lt_le μ κ hT ht)
    (fun θ hθ => by rw [hfst]; exact integral_zeroOneLoss_sub_bayesClassifier μ κ (hSm θ hθ))
    δ hδ hrate
  rwa [hfst] at h

/-! ### Finite classes -/

/-- A finite class is covered by the degenerate brackets `[f, f]`, `f` in a finite set. -/
private theorem bracketingNumber_le_card_of_subset {𝒳 β : Type*} [Preorder β]
    {adm : (𝒳 → β) → (𝒳 → β) → Prop} {size : (𝒳 → β) → (𝒳 → β) → ℝ≥0∞} {ε : ℝ≥0∞}
    {F : Set (𝒳 → β)} (s : Finset (𝒳 → β)) (hFs : F ⊆ s) (hadm : ∀ f ∈ s, adm f f)
    (hsize : ∀ f ∈ s, size f f < ε) :
    bracketingNumber adm size ε F ≤ s.card := by
  refine iInf₂_le_of_le s.card ⟨fun i => ((s.equivFin.symm i : 𝒳 → β),
    (s.equivFin.symm i : 𝒳 → β)), fun i => ⟨hadm _ (s.equivFin.symm i).2, le_rfl,
    hsize _ (s.equivFin.symm i).2⟩, fun f hf => ⟨s.equivFin ⟨f, hFs hf⟩, by simp, by simp⟩⟩
    le_rfl

/-- The bracketing integral of a subclass of a finite class `s` with degenerate admissible
brackets of size `0`: `J_[](δ, F) ≤ δ (1 + log |s|)^{1/2}`. -/
private theorem bracketingIntegral_le_of_subset_finset {𝒳 β : Type*} [Preorder β]
    {adm : (𝒳 → β) → (𝒳 → β) → Prop} {size : (𝒳 → β) → (𝒳 → β) → ℝ≥0∞}
    {F : Set (𝒳 → β)} (s : Finset (𝒳 → β)) (hFs : F ⊆ s) (hadm : ∀ f ∈ s, adm f f)
    (hsize : ∀ f ∈ s, size f f = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    bracketingIntegral adm size δ F ≤
      ENNReal.ofReal (δ * Real.sqrt (1 + Real.log s.card)) := by
  unfold bracketingIntegral
  calc ∫⁻ ε in Ioc 0 δ, entropyIntegrand (bracketingNumber adm size (ENNReal.ofReal ε) F)
      ≤ ∫⁻ _ in Ioc 0 δ, ENNReal.ofReal (Real.sqrt (1 + Real.log s.card)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun ε hε => ?_
        refine (entropyIntegrand_mono (bracketingNumber_le_card_of_subset s hFs hadm
          fun f hf => ?_)).trans (le_of_eq ?_)
        · rw [hsize f hf]; exact ENNReal.ofReal_pos.2 hε.1
        · simp [entropyIntegrand]
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm, ENNReal.ofReal_mul hδ]

/-- **The bracketing integral of a finite class of loss differences**: for a finite set `s` of
measurable classifiers and every measurable `θ₀`, every subclass of `{m_θ₀ − m_θ : θ ∈ s}` has
`J̃_[](δ, ·, ‖·‖_{P,B}) ≤ δ (1 + log |s|)^{1/2}`. -/
theorem bBracketingIntegral_lossDiff_finite_le (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    (s : Finset (X → Bool)) (hsm : ∀ θ ∈ s, Measurable θ) {θ0 : X → Bool}
    (hθ0 : Measurable θ0) {T : Set (X → Bool)} (hT : T ⊆ s) {δ : ℝ} (hδ : 0 ≤ δ) :
    bBracketingIntegral P δ ((fun θ z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) '' T) ≤
      ENNReal.ofReal (δ * Real.sqrt (1 + Real.log s.card)) := by
  classical
  set D : (X → Bool) → X × Bool → ℝ := fun θ z => -zeroOneLoss θ z - -zeroOneLoss θ0 z
  have hsub : D '' T ⊆ ↑(s.image D) := by
    rintro f ⟨θ, hθ, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem D (hT hθ))
  refine (bracketingIntegral_le_of_subset_finset (s.image D) hsub ?_ ?_ hδ).trans ?_
  · intro f hf
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hf
    have hm : Measurable (D θ) :=
      ((measurable_zeroOneLoss (hsm θ hθ)).neg).sub (measurable_zeroOneLoss hθ0).neg
    have hfin : bernsteinFun P (D θ) < ∞ :=
      lt_of_le_of_lt (bernsteinFun_zeroOneLoss_le P (hsm θ hθ) hθ0) ENNReal.ofReal_lt_top
    exact ⟨hm, hm, hfin, hfin⟩
  · intro f _
    simp [bernsteinBracketSize, bernsteinFun, bernsteinFunSq, bernsteinKernel]
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hδ)
    have hc : (s.image D).card ≤ s.card := Finset.card_image_le
    rcases Nat.eq_zero_or_pos (s.image D).card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      linarith [Real.log_natCast_nonneg s.card]
    · have := Real.log_le_log (by exact_mod_cast hpos : (0 : ℝ) < (s.image D).card)
        (by exact_mod_cast hc : ((s.image D).card : ℝ) ≤ s.card)
      linarith

/-- The scaling of the radius `ρ(δ) = (2 (c δ²)^γ)^{1/2}`: `ρ(tδ) = t^γ ρ(δ)` for `t > 0`. -/
theorem sqrt_two_mul_rpow_scale {c γ t δ : ℝ} (hc : 0 ≤ c) (ht : 0 < t) :
    Real.sqrt (2 * (c * (t * δ) ^ 2) ^ γ) = t ^ γ * Real.sqrt (2 * (c * δ ^ 2) ^ γ) := by
  have h1 : c * (t * δ) ^ 2 = t ^ 2 * (c * δ ^ 2) := by ring
  rw [h1, Real.mul_rpow (x := t ^ 2) (by positivity) (by positivity)]
  have h2 : (t ^ 2) ^ γ = (t ^ γ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
      ← Real.rpow_mul ht.le, mul_comm]
  rw [h2, show 2 * ((t ^ γ) ^ 2 * (c * δ ^ 2) ^ γ) = (t ^ γ) ^ 2 * (2 * (c * δ ^ 2) ^ γ)
    by ring, Real.sqrt_mul (x := (t ^ γ) ^ 2) (by positivity), Real.sqrt_sq (by positivity)]

/-- The rate exponent for a finite class: with `δₙ = n^{−(ϰ+1)/(2(ϰ+2))}`,
`(δₙ²)^{ϰ/(ϰ+1)} = (√n δₙ²)²`, i.e. `δₙ^{ϰ/(ϰ+1)} = √n δₙ²`. -/
theorem finiteClassRate_rpow_eq {kap n : ℝ} (hkap : 0 < kap) (hn : 1 ≤ n) :
    ((n ^ (-(kap + 1) / (2 * (kap + 2)))) ^ 2) ^ (kap / (kap + 1)) =
      (Real.sqrt n * (n ^ (-(kap + 1) / (2 * (kap + 2)))) ^ 2) ^ 2 := by
  have hn0 : 0 < n := by linarith
  set L := Real.log n
  have hE : ∀ e, n ^ e = Real.exp (L * e) := fun e => by rw [Real.rpow_def_of_pos hn0]
  have hsq : ∀ a : ℝ, Real.exp a ^ 2 = Real.exp (2 * a) := fun a => by
    rw [← Real.exp_natCast_mul]; norm_num
  have hsn : Real.sqrt n = Real.exp (L / 2) := by
    rw [Real.sqrt_eq_rpow, hE]; ring_nf
  rw [hE, hsn, hsq, ← Real.exp_mul, ← Real.exp_add, hsq]
  congr 1
  field_simp
  ring

/-- **Theorem 3.4.23 for a finite class** (p. 459; the rate of Example 3.4.24 without its
logarithmic factor). Let `(Xᵢ, Yᵢ)` be i.i.d. with law `P = μ ⊗ κ`, `s` a finite set of
measurable classifiers containing the Bayes classifier `θ₀`, and suppose the margin condition
`μ(|η − 1/2| < t) ≤ C t^ϰ` (`t > 0`). If `θ̂ₙ ∈ s` nearly minimizes the empirical risk,
`ℙₙ m_θ̂ₙ ≤ ℙₙ m_θ₀ + O*_P(δₙ²)` with `δₙ = n^{−(ϰ+1)/(2(ϰ+2))}`, then
`P(m_θ̂ₙ − m_θ₀)^{1/2} = O*_P(δₙ)`, i.e. the excess risk is `O*_P(n^{−(ϰ+1)/(ϰ+2)})`. All entropy
and rate hypotheses of Theorem 3.4.23 are discharged: the bracketing integral is at most
`δ (1 + log |s|)^{1/2}` (`bBracketingIntegral_lossDiff_finite_le`), and `δₙ` solves the rate
equation `δₙ^{ϰ/(ϰ+1)} = √n δₙ²` exactly. -/
theorem classification_rate_finite {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] {Z : ℕ → Ω → X × Bool} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) (s : Finset (X → Bool))
    (hsm : ∀ θ ∈ s, Measurable θ) (hθ0 : bayesClassifier κ ∈ s) (θh : ℕ → Ω → X → Bool)
    (hθh : ∀ n ω, θh n ω ∈ s) {C kap : ℝ} (hC : 0 < C) (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) /
          ((n : ℝ) ^ (-(kap + 1) / (2 * (kap + 2)))) ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) /
        (n : ℝ) ^ (-(kap + 1) / (2 * (kap + 2))) := by
  set γ := kap / (kap + 1) with hγ
  set cK := 2 * (2 * (C / 2 ^ kap)) ^ (1 / kap) with hcK
  have hcK0 : 0 < cK := by positivity
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by rw [hγ, div_lt_one (by linarith)]; linarith
  set ρ : ℝ → ℝ := fun δ' => Real.sqrt (2 * (cK * δ' ^ 2) ^ γ) with hρ
  set c := Real.sqrt (1 + Real.log s.card) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  set δ : ℕ → ℝ := fun n => (n : ℝ) ^ (-(kap + 1) / (2 * (kap + 2))) with hδdef
  have hδpos : ∀ᶠ n in atTop, 0 < δ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  refine classification_rate_bayes μ κ hZ hind hlaw (↑s) hsm hθ0 θh hθh hC hkap hT δ
    (fun _ δ' => ρ δ' * c) (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) hc0) (β := γ)
    (C₀ := Real.sqrt (2 * cK ^ γ) * c) (by linarith) (by linarith) (by positivity) ?_ ?_ ?_
    hδpos ?_ hnear
  · refine Eventually.of_forall fun n δ' _ => ?_
    refine bBracketingIntegral_lossDiff_finite_le (μ ⊗ₘ κ) s hsm (measurable_bayesClassifier κ)
      (by exact fun θ hθ => hθ.1) (Real.sqrt_nonneg _)
  · refine Eventually.of_forall fun n t ht => le_of_eq ?_
    simp only [hρ]
    rw [sqrt_two_mul_rpow_scale hcK0.le (by linarith)]
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine le_of_eq ?_
    simp only [hρ, hδdef]
    rw [Real.mul_rpow hcK0.le (by positivity), finiteClassRate_rpow_eq hkap hn1,
      show 2 * (cK ^ γ * (Real.sqrt n * (n ^ (-(kap + 1) / (2 * (kap + 2)))) ^ 2) ^ 2) =
        (2 * cK ^ γ) * (Real.sqrt n * (n ^ (-(kap + 1) / (2 * (kap + 2)))) ^ 2) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-! ### The empirical risk minimizer -/

/-- An empirical risk minimizer over a nonempty finite set `s` of classifiers, for data
`z : Fin n → X × Bool` (chosen among the minimizers of `∑ᵢ m_θ(zᵢ)`). -/
noncomputable def ermClassifier (s : Finset (X → Bool)) (hs : s.Nonempty) {n : ℕ}
    (z : Fin n → X × Bool) : X → Bool :=
  (s.exists_min_image (fun θ => ∑ i, zeroOneLoss θ (z i)) hs).choose

omit [MeasurableSpace X] in
theorem ermClassifier_mem (s : Finset (X → Bool)) (hs : s.Nonempty) {n : ℕ}
    (z : Fin n → X × Bool) : ermClassifier s hs z ∈ s :=
  (s.exists_min_image (fun θ => ∑ i, zeroOneLoss θ (z i)) hs).choose_spec.1

omit [MeasurableSpace X] in
theorem sum_zeroOneLoss_ermClassifier_le (s : Finset (X → Bool)) (hs : s.Nonempty) {n : ℕ}
    (z : Fin n → X × Bool) {θ : X → Bool} (hθ : θ ∈ s) :
    ∑ i, zeroOneLoss (ermClassifier s hs z) (z i) ≤ ∑ i, zeroOneLoss θ (z i) :=
  (s.exists_min_image (fun θ => ∑ i, zeroOneLoss θ (z i)) hs).choose_spec.2 θ hθ

omit [MeasurableSpace X] in
/-- The empirical risk minimizer satisfies the near-minimization condition of Theorem 3.4.23
trivially: `max(0, (ℙₙ m_θ̂ₙ − ℙₙ m_θ₀)/Dₙ) = 0` for every `θ₀ ∈ s` and `Dₙ ≥ 0`. -/
theorem boundedOuterProb_ermClassifier_near {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    (s : Finset (X → Bool)) (hs : s.Nonempty) {θ0 : X → Bool} (hθ0 : θ0 ∈ s)
    {Z : ℕ → Ω → X × Bool} (D : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n) :
    BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (ermClassifier s hs fun i : Fin n => Z i ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss θ0 (Z i ω)) / D n) := by
  intro ε hε
  refine ⟨0, Eventually.of_forall fun n => ?_⟩
  have hempty : {ω | (0 : ℝ) < |max 0 (((n : ℝ)⁻¹ * ∑ i : Fin n,
      zeroOneLoss (ermClassifier s hs fun i : Fin n => Z i ω) (Z i ω) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss θ0 (Z i ω)) / D n)|} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    have hle := sum_zeroOneLoss_ermClassifier_le s hs (fun i : Fin n => Z i ω) hθ0
    have hnum : (n : ℝ)⁻¹ * ∑ i : Fin n,
        zeroOneLoss (ermClassifier s hs fun i : Fin n => Z i ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss θ0 (Z i ω) ≤ 0 := by
      rw [← mul_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hnum (hD n)), abs_zero]
  rw [hempty, measure_empty]
  exact zero_le

/-- **Theorem 3.4.23 for the empirical risk minimizer over a finite class**: under the
hypotheses of `classification_rate_finite`, the empirical risk minimizer
`θ̂ₙ = ermClassifier s (X₁, Y₁, …, Xₙ, Yₙ)` satisfies
`P(m_θ̂ₙ − m_θ₀)^{1/2} = O*_P(n^{−(ϰ+1)/(2(ϰ+2))})`; the near-minimization hypothesis is
discharged. -/
theorem classification_rate_erm {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] {Z : ℕ → Ω → X × Bool} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) (s : Finset (X → Bool))
    (hsm : ∀ θ ∈ s, Measurable θ) (hθ0 : bayesClassifier κ ∈ s) {C kap : ℝ} (hC : 0 < C)
    (hkap : 0 < kap) (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (ermClassifier s ⟨_, hθ0⟩ fun i : Fin n => Z i ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) /
        (n : ℝ) ^ (-(kap + 1) / (2 * (kap + 2))) := by
  exact classification_rate_finite μ κ hZ hind hlaw s hsm hθ0
    (fun n ω => ermClassifier s ⟨_, hθ0⟩ fun i : Fin n => Z i ω)
    (fun n ω => ermClassifier_mem s _ _) hC hkap hT
    (boundedOuterProb_ermClassifier_near s ⟨_, hθ0⟩ hθ0 _ fun _ => sq_nonneg _)

/-! ### Non-vacuity -/

/-- The law on `Bool` giving `true` probability `p`: `p δ_true + (1 − p) δ_false`. -/
private noncomputable def coinBoolLaw (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private theorem isProbabilityMeasure_boolLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (coinBoolLaw p) := by
  refine ⟨?_⟩
  simp only [coinBoolLaw, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  norm_num

private theorem boolLaw_true (p : ℝ) : coinBoolLaw p {true} = ENNReal.ofReal p := by
  simp [coinBoolLaw]

/-- The input law of the example: the fair coin on `{0, 1}` (encoded by `Bool`). -/
noncomputable def coinInputLaw : Measure Bool := coinBoolLaw (1 / 2)

instance : IsProbabilityMeasure coinInputLaw :=
  isProbabilityMeasure_boolLaw (by norm_num) (by norm_num)

/-- The label kernel of the example: `η(1) = 3/4` and `η(0) = 1/4`. -/
noncomputable def coinLabelKernel : Kernel Bool Bool :=
  Kernel.ofFunOfCountable fun x => coinBoolLaw (if x then 3 / 4 else 1 / 4)

instance : IsMarkovKernel coinLabelKernel :=
  ⟨fun x => by
    change IsProbabilityMeasure (coinBoolLaw (if x then 3 / 4 else 1 / 4))
    exact isProbabilityMeasure_boolLaw (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)⟩

theorem condProb_coinLabelKernel (x : Bool) :
    condProb coinLabelKernel x = if x then 3 / 4 else 1 / 4 := by
  change (coinBoolLaw (if x then 3 / 4 else 1 / 4) {true}).toReal = _
  rw [boolLaw_true, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]

/-- In the example the Bayes classifier is the identity: predict the label equal to the input. -/
theorem bayesClassifier_coinLabelKernel : bayesClassifier coinLabelKernel = id := by
  funext x
  simp only [bayesClassifier, condProb_coinLabelKernel]
  cases x <;> norm_num

/-- The margin condition of the example holds with `C = 4`, `ϰ = 1`: `|η − 1/2| = 1/4`. -/
theorem measureReal_coin_margin_le (t : ℝ) (ht : 0 < t) :
    coinInputLaw.real {x | |condProb coinLabelKernel x - 1 / 2| < t} ≤ 4 * t ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  have habs : ∀ x, |condProb coinLabelKernel x - 1 / 2| = 1 / 4 := fun x => by
    rw [condProb_coinLabelKernel]; cases x <;> norm_num [abs_of_pos, abs_of_neg]
  by_cases h : t ≤ 1 / 4
  · have : {x | |condProb coinLabelKernel x - 1 / 2| < t} = ∅ := by
      ext x; simp only [habs, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact h
    rw [this, measureReal_empty]; positivity
  · exact measureReal_le_one.trans (by linarith)

/-- **Non-vacuity of `classification_rate_erm`** (hence of `classification_rate_finite` and
`classification_rate_bayes`): inputs uniform on `{0, 1}`, `η(1) = 3/4`, `η(0) = 1/4` (so the
Bayes classifier is the identity and the margin condition holds with `ϰ = 1`), the class of all
four classifiers `{0, 1} → {−1, 1}`, i.i.d. observations `ω = ((X₁, Y₁), (X₂, Y₂), …)` under the
infinite product measure, and the empirical risk minimizer. The excess risk is
`O*_P(n^{−2/3})`. -/
theorem classification_rate_erm_nonvacuous :
    BoundedOuterProb
      (fun _ => Measure.infinitePi fun _ : ℕ => coinInputLaw ⊗ₘ coinLabelKernel)
      fun n (ω : ℕ → Bool × Bool) =>
        Real.sqrt (∫ z, zeroOneLoss (ermClassifier Finset.univ Finset.univ_nonempty
            fun i : Fin n => ω i) z ∂(coinInputLaw ⊗ₘ coinLabelKernel) -
          ∫ z, zeroOneLoss (bayesClassifier coinLabelKernel) z
            ∂(coinInputLaw ⊗ₘ coinLabelKernel)) /
          (n : ℝ) ^ (-((1 : ℝ) + 1) / (2 * (1 + 2))) := by
  have hZ : ∀ i, Measurable fun ω : ℕ → Bool × Bool => ω i := fun i => measurable_pi_apply i
  have hind : iIndepFun (fun i (ω : ℕ → Bool × Bool) => ω i)
      (Measure.infinitePi fun _ : ℕ => coinInputLaw ⊗ₘ coinLabelKernel) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => coinInputLaw ⊗ₘ coinLabelKernel)
      (X := fun _ => id) fun _ => measurable_id
  have hlaw : ∀ i, (Measure.infinitePi fun _ : ℕ => coinInputLaw ⊗ₘ coinLabelKernel).map
      (fun ω : ℕ → Bool × Bool => ω i) = coinInputLaw ⊗ₘ coinLabelKernel :=
    fun i => Measure.infinitePi_map_eval _ i
  have hsm : ∀ θ ∈ (Finset.univ : Finset (Bool → Bool)), Measurable θ :=
    fun θ _ => measurable_of_countable θ
  have hθ0 : bayesClassifier coinLabelKernel ∈ (Finset.univ : Finset (Bool → Bool)) :=
    Finset.mem_univ _
  exact classification_rate_erm coinInputLaw coinLabelKernel hZ hind hlaw Finset.univ hsm hθ0
    (C := 4) (kap := 1) (by norm_num) one_pos measureReal_coin_margin_le

end EmpiricalProcess.RateApplications
