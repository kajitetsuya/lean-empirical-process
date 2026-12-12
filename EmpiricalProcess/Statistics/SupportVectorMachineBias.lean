/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SupportVectorMachines
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Support vector machines: approximating the Bayes classifier by smoothing (Lemma 3.4.34)

van der Vaart and Wellner (2023), §3.4.12, Lemma 3.4.34 and the discussion following it
(pp. 467–468). The Bayes classifier `θ₀ = 2·1_{η > 1/2} − 1` is extended to a `{−1, 1}`-valued
function `f` on a normed group `E` (the book: `ℝᵈ`) and smoothed by a probability measure `ν`
(the book: a probability density `φ`):
`θ_ν(x) = ∫ f(x − y) dν(y)` (the book: `θ₀ ∗ φ`). With `τ(x)` the distance from `x` to the set of
points of the other class and `Φ̄(s) = ν{y : ‖y‖ ≥ s}`, the lemma bounds the bias term of the
support vector machine:
`P(m_{θ_ν} − m_θ₀) ≤ 2 P[Φ̄(τ) |1 − 2η|]`.

## Main results

* `abs_smoothClassifier_sub_le`: `|θ_ν(x) − f(x)| ≤ 2 Φ̄(τ(x))` for every `τ` with
  `f(x − y) = f(x)` whenever `‖y‖ < τ(x)`.
* `boundaryDist`, `eq_of_norm_lt_boundaryDist`: the book's `τ`, the distance to the other class,
  has that property.
* `hingeExcess_smoothClassifier_le`: **Lemma 3.4.34** (p. 468), for an arbitrary admissible `τ`;
  `hingeExcess_smoothClassifier_le_boundaryDist`: with the book's `τ`.
* `normTail_map_smul`: the tail of the scaled measure `ν_σ = (y ↦ σy)_* ν` is
  `Φ̄_σ(s) = Φ̄(s/σ)` (the scaling used after the lemma, p. 468).
* `smoothClassifier_nonvacuous`: an example in which both sides of the lemma equal `2`.

## Generality relative to the book

* `ν` is an arbitrary probability measure on a normed group `E` with measurable subtraction
  (the book: an absolutely continuous one on `ℝᵈ`); the inputs `𝒳` are an arbitrary measurable
  space mapped into `E` by a measurable `ι` (the book: `𝒳 ⊆ ℝᵈ`), and the extension `f` of `θ₀` is
  any measurable `{−1, 1}`-valued function with `f ∘ ι = θ₀`. The law of the inputs need only be
  finite.
-/

namespace EmpiricalProcess.SupportVectorMachines

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The smoothed classifier `θ_ν(x) = ∫ f(x − y) dν(y)` (the book: `θ₀ ∗ φ`, p. 467). -/
noncomputable def smoothClassifier (ν : Measure E) (f : E → ℝ) (x : E) : ℝ := ∫ y, f (x - y) ∂ν

/-- The tail function `Φ̄(s) = ν{y : ‖y‖ ≥ s}` (Lemma 3.4.34). -/
noncomputable def normTail (ν : Measure E) (s : ℝ) : ℝ := ν.real {y | s ≤ ‖y‖}

/-- The book's `τ` (p. 468) for a `{−1, 1}`-valued `f`: the distance from `x` to the set of points
of the other class, `d(x, {f ≠ 1})` if `f(x) = 1` and `d(x, {f = 1})` otherwise. If the other
class is empty, Mathlib's convention `infDist x ∅ = 0` gives `τ(x) = 0` (the book's convention
gives `∞`), so the bound of `hingeExcess_smoothClassifier_le_boundaryDist` is then weaker than
the book's; `hingeExcess_smoothClassifier_le` accepts any admissible `τ` (if the other class is
empty, every `τ`, for instance an arbitrarily large constant, is admissible). -/
noncomputable def boundaryDist (f : E → ℝ) (x : E) : ℝ :=
  if f x = 1 then infDist x {z | f z ≠ 1} else infDist x {z | f z = 1}

omit [MeasurableSpace E] in
/-- Inside the ball of radius `τ(x)` around `x` the extended Bayes classifier is constant. -/
theorem eq_of_norm_lt_boundaryDist {f : E → ℝ} (hf : ∀ z, f z = 1 ∨ f z = -1) (x y : E)
    (hy : ‖y‖ < boundaryDist f x) : f (x - y) = f x := by
  have hd : dist x (x - y) = ‖y‖ := by rw [dist_eq_norm, sub_sub_cancel]
  unfold boundaryDist at hy
  split_ifs at hy with hx
  · by_contra h
    have := infDist_le_dist_of_mem (x := x) (show x - y ∈ {z | f z ≠ 1} by
      rw [hx] at h; exact h)
    linarith
  · have h1 : f (x - y) ≠ 1 := fun h => by
      have := infDist_le_dist_of_mem (x := x) (show x - y ∈ {z | f z = 1} from h)
      linarith
    rcases hf (x - y) with h | h
    · exact absurd h h1
    · rcases hf x with h' | h'
      · exact absurd h' hx
      · rw [h, h']

theorem measurable_boundaryDist [OpensMeasurableSpace E] {f : E → ℝ} (hf : Measurable f) :
    Measurable (boundaryDist f) :=
  Measurable.ite (measurableSet_eq_fun hf measurable_const) (continuous_infDist_pt _).measurable
    (continuous_infDist_pt _).measurable

theorem normTail_antitone (ν : Measure E) [IsFiniteMeasure ν] : Antitone (normTail ν) :=
  fun _ _ h => measureReal_mono fun _ (hy : _ ≤ _) => (show _ ≤ _ from h.trans hy)

theorem measurable_normTail (ν : Measure E) [IsFiniteMeasure ν] : Measurable (normTail ν) :=
  (normTail_antitone ν).measurable

theorem normTail_nonneg (ν : Measure E) (s : ℝ) : 0 ≤ normTail ν s := measureReal_nonneg

theorem normTail_le_one (ν : Measure E) [IsProbabilityMeasure ν] (s : ℝ) : normTail ν s ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans (by simp)

variable [MeasurableSub₂ E]

theorem integrable_comp_sub {ν : Measure E} [IsFiniteMeasure ν] {f : E → ℝ} (hf : Measurable f)
    (hf1 : ∀ z, |f z| ≤ 1) (x : E) : Integrable (fun y => f (x - y)) ν :=
  (integrable_const (1 : ℝ)).mono'
    (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hf1 _)

omit [MeasurableSub₂ E] in
theorem abs_smoothClassifier_le (ν : Measure E) [IsProbabilityMeasure ν] {f : E → ℝ}
    (hf1 : ∀ z, |f z| ≤ 1) (x : E) : |smoothClassifier ν f x| ≤ 1 := by
  unfold smoothClassifier
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hf1 _)).trans ?_
  simp

theorem measurable_smoothClassifier (ν : Measure E) [IsFiniteMeasure ν] {f : E → ℝ}
    (hf : Measurable f) : Measurable (smoothClassifier ν f) := by
  have h : StronglyMeasurable fun p : E × E => f (p.1 - p.2) :=
    (hf.comp measurable_sub).stronglyMeasurable
  exact h.integral_prod_right'.measurable

/-- `|θ_ν(x) − f(x)| ≤ 2 Φ̄(τ(x))` whenever `f(x − y) = f(x)` for `‖y‖ < τ(x)` (proof of
Lemma 3.4.34, p. 468). -/
theorem abs_smoothClassifier_sub_le [OpensMeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] {f : E → ℝ} (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    {τ : E → ℝ} (hτ : ∀ x y, ‖y‖ < τ x → f (x - y) = f x) (x : E) :
    |smoothClassifier ν f x - f x| ≤ 2 * normTail ν (τ x) := by
  have hS : MeasurableSet {y : E | τ x ≤ ‖y‖} := measurableSet_le measurable_const measurable_norm
  have heq : smoothClassifier ν f x - f x = ∫ y, (f (x - y) - f x) ∂ν := by
    rw [integral_sub (integrable_comp_sub hf hf1 x) (integrable_const _), integral_const,
      probReal_univ, one_smul, smoothClassifier]
  rw [heq, ← Real.norm_eq_abs]
  have hb : ∀ y, ‖f (x - y) - f x‖ ≤ {y : E | τ x ≤ ‖y‖}.indicator (fun _ => (2 : ℝ)) y := by
    intro y
    by_cases hy : τ x ≤ ‖y‖
    · rw [indicator_of_mem (show y ∈ {y : E | τ x ≤ ‖y‖} from hy), Real.norm_eq_abs]
      have := hf1 (x - y); have := hf1 x
      calc |f (x - y) - f x| ≤ |f (x - y)| + |f x| := abs_sub _ _
        _ ≤ 2 := by linarith
    · rw [indicator_of_notMem (show y ∉ {y : E | τ x ≤ ‖y‖} from hy), hτ x y (not_le.1 hy),
        sub_self, norm_zero]
  refine (norm_integral_le_of_norm_le ((integrable_const (2 : ℝ)).indicator hS)
    (ae_of_all _ hb)).trans (le_of_eq ?_)
  rw [integral_indicator_const _ hS, smul_eq_mul, normTail, mul_comm]

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Lemma 3.4.34** (p. 468), with an arbitrary admissible radius `τ`: if `f : E → ℝ` is a
measurable `[−1, 1]`-valued extension of the Bayes classifier (`f ∘ ι = θ₀`) and `f(x − y) = f(x)`
for `‖y‖ < τ(x)`, then
`P(m_{θ_ν ∘ ι} − m_θ₀) ≤ 2 ∫ Φ̄(τ(ι x)) |1 − 2η(x)| dμ(x)`. -/
theorem hingeExcess_smoothClassifier_le [OpensMeasurableSpace E] (μ : Measure 𝒳)
    [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] (ν : Measure E)
    [IsProbabilityMeasure ν] {ι : 𝒳 → E} (hι : Measurable ι) {f : E → ℝ} (hf : Measurable f)
    (hf1 : ∀ z, |f z| ≤ 1) (hext : ∀ x, f (ι x) = bayesRule κ x) {τ : E → ℝ}
    (hτm : Measurable τ) (hτ : ∀ x y, ‖y‖ < τ x → f (x - y) = f x) :
    ∫ z, hingeLoss (smoothClassifier ν f ∘ ι) z ∂(μ ⊗ₘ κ) -
        ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ) ≤
      2 * ∫ x, normTail ν (τ (ι x)) * |1 - 2 * condProb κ x| ∂μ := by
  have hθ : Measurable (smoothClassifier ν f ∘ ι) := (measurable_smoothClassifier ν hf).comp hι
  rw [integral_hingeLoss_sub_eq_of_abs_le_one μ κ hθ fun x => abs_smoothClassifier_le ν hf1 _,
    ← integral_const_mul]
  have hg : Measurable fun x => |1 - 2 * condProb κ x| :=
    continuous_abs.measurable.comp
      (measurable_const.sub (measurable_const.mul (measurable_condProb κ)))
  have hbd : ∀ x, |1 - 2 * condProb κ x| ≤ 1 := fun x => by
    obtain ⟨a, b⟩ := condProb_mem κ x
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine integral_mono ?_ ?_ fun x => ?_
  · refine (integrable_const (2 : ℝ)).mono' ((continuous_abs.measurable.comp
      (hθ.sub (measurable_bayesRule κ))).mul hg).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
    have h1 : |(smoothClassifier ν f ∘ ι) x - bayesRule κ x| ≤ 2 := by
      have := abs_smoothClassifier_le ν hf1 (ι x)
      have := abs_bayesSign (condProb κ x)
      calc _ ≤ |(smoothClassifier ν f ∘ ι) x| + |bayesRule κ x| := abs_sub _ _
        _ ≤ 2 := by simp only [Function.comp_apply, bayesRule] at *; linarith
    nlinarith [hbd x, abs_nonneg ((smoothClassifier ν f ∘ ι) x - bayesRule κ x),
      abs_nonneg (1 - 2 * condProb κ x)]
  · refine (integrable_const (2 : ℝ)).mono' ((((measurable_normTail ν).comp
      (hτm.comp hι)).mul hg).const_mul 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_two,
      abs_of_nonneg (normTail_nonneg ν _)]
    have := normTail_le_one ν (τ (ι x))
    nlinarith [hbd x, normTail_nonneg ν (τ (ι x)), abs_nonneg (1 - 2 * condProb κ x)]
  · have h := abs_smoothClassifier_sub_le ν hf hf1 hτ (ι x)
    rw [hext] at h
    simp only [Function.comp_apply]
    calc |smoothClassifier ν f (ι x) - bayesRule κ x| * |1 - 2 * condProb κ x|
        ≤ 2 * normTail ν (τ (ι x)) * |1 - 2 * condProb κ x| :=
          mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ = _ := by ring

/-- **Lemma 3.4.34** (p. 468) with the book's `τ`, the distance to the inputs of the other class:
for a measurable `{−1, 1}`-valued extension `f` of `θ₀`,
`P(m_{θ_ν ∘ ι} − m_θ₀) ≤ 2 P[Φ̄(τ) |1 − 2η|]`. -/
theorem hingeExcess_smoothClassifier_le_boundaryDist [OpensMeasurableSpace E] (μ : Measure 𝒳)
    [IsFiniteMeasure μ] (κ : Kernel 𝒳 Bool) [IsMarkovKernel κ] (ν : Measure E)
    [IsProbabilityMeasure ν] {ι : 𝒳 → E} (hι : Measurable ι) {f : E → ℝ} (hf : Measurable f)
    (hfpm : ∀ z, f z = 1 ∨ f z = -1) (hext : ∀ x, f (ι x) = bayesRule κ x) :
    ∫ z, hingeLoss (smoothClassifier ν f ∘ ι) z ∂(μ ⊗ₘ κ) -
        ∫ z, hingeLoss (bayesRule κ) z ∂(μ ⊗ₘ κ) ≤
      2 * ∫ x, normTail ν (boundaryDist f (ι x)) * |1 - 2 * condProb κ x| ∂μ :=
  hingeExcess_smoothClassifier_le μ κ ν hι hf
    (fun z => by rcases hfpm z with h | h <;> rw [h] <;> norm_num) hext
    (measurable_boundaryDist hf) (eq_of_norm_lt_boundaryDist hfpm)

omit [MeasurableSub₂ E] in
/-- The tail of the scaled measure `ν_σ = (y ↦ σy)_* ν` (density `σ⁻ᵈ φ(·/σ)` in the book) is
`Φ̄_σ(s) = Φ̄(s/σ)`, `σ > 0` (p. 468). -/
theorem normTail_map_smul [NormedSpace ℝ E] [BorelSpace E] (ν : Measure E) {σ : ℝ}
    (hσ : 0 < σ) (s : ℝ) :
    normTail (ν.map fun y => σ • y) s = normTail ν (s / σ) := by
  have hm : Measurable fun y : E => σ • y := (continuous_const_smul σ).measurable
  unfold normTail
  rw [map_measureReal_apply hm (measurableSet_le measurable_const measurable_norm)]
  congr 1
  ext y
  simp only [mem_preimage, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
  rw [div_le_iff₀ hσ, mul_comm]

/-! ### Non-vacuity -/

/-- **Non-vacuity of Lemma 3.4.34**: on `E = ℝ`, the sign classifier `f = 2·1_{[0,∞)} − 1`,
the smoothing measure `ν = δ₁` (a pure shift), one input at `1/2` with label `1` almost surely
(`η = 1`, `θ₀ = 1`): the hypotheses of `hingeExcess_smoothClassifier_le_boundaryDist` hold, and
its left side equals `2` (`θ_ν(1/2) = f(−1/2) = −1`), as does its right side
(`τ(1/2) ≤ 1`, so `Φ̄(τ(1/2)) = 1`); here the lemma is an equality. -/
theorem smoothClassifier_nonvacuous :
    let f : ℝ → ℝ := fun z => if 0 ≤ z then 1 else -1
    let κ : Kernel Unit Bool := Kernel.const Unit (Measure.dirac true)
    Measurable f ∧ (∀ z, f z = 1 ∨ f z = -1) ∧
    (∀ x, f ((fun _ : Unit => (1 / 2 : ℝ)) x) = bayesRule κ x) ∧
    ∫ z, hingeLoss (smoothClassifier (Measure.dirac (1 : ℝ)) f ∘ fun _ : Unit => (1 / 2 : ℝ)) z
        ∂(Measure.dirac () ⊗ₘ κ) -
      ∫ z, hingeLoss (bayesRule κ) z ∂(Measure.dirac () ⊗ₘ κ) = 2 ∧
    2 * ∫ x, normTail (Measure.dirac (1 : ℝ)) (boundaryDist f ((fun _ : Unit => (1 / 2 : ℝ)) x)) *
      |1 - 2 * condProb κ x| ∂(Measure.dirac ()) = 2 := by
  intro f κ
  have hf : Measurable f := Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hη : ∀ x, condProb κ x = 1 := fun x => by simp [condProb, κ]
  have hb : ∀ x, bayesRule κ x = 1 := fun x => by
    rw [bayesRule, hη]; unfold bayesSign; norm_num
  have hs : smoothClassifier (Measure.dirac (1 : ℝ)) f (1 / 2) = -1 := by
    rw [smoothClassifier, integral_dirac]; simp only [f]; norm_num
  refine ⟨hf, fun z => by simp only [f]; split_ifs <;> simp, fun x => ?_, ?_, ?_⟩
  · rw [hb]; simp only [f]; norm_num
  · have hθ : Measurable (smoothClassifier (Measure.dirac (1 : ℝ)) f ∘
        fun _ : Unit => (1 / 2 : ℝ)) := measurable_const
    rw [integral_hingeLoss_sub_eq_of_abs_le_one _ κ hθ (fun x => by
      simp only [Function.comp_apply, hs]; norm_num), integral_dirac]
    simp only [Function.comp_apply, hs, hb, hη]
    norm_num
  · have hτ : boundaryDist f (1 / 2) ≤ 1 := by
      have hf1 : f (1 / 2) = 1 := by simp only [f]; norm_num
      rw [boundaryDist]; simp only [hf1, ite_true]
      have hmem : (-1 / 2 : ℝ) ∈ {z | f z ≠ 1} := by
        show f (-1 / 2) ≠ 1
        simp only [f]; norm_num
      refine (infDist_le_dist_of_mem hmem).trans (le_of_eq ?_)
      rw [Real.dist_eq]; norm_num
    have hT : normTail (Measure.dirac (1 : ℝ)) (boundaryDist f (1 / 2)) = 1 := by
      rw [normTail, measureReal_def, Measure.dirac_apply_of_mem (show (1 : ℝ) ∈
        {y : ℝ | boundaryDist f (1 / 2) ≤ ‖y‖} by show _ ≤ ‖(1 : ℝ)‖; simpa using hτ)]
      simp
    rw [integral_dirac, hT, hη]
    norm_num

end EmpiricalProcess.SupportVectorMachines
