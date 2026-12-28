/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SievedMEstimators
import EmpiricalProcess.Maximal.SubGaussian
import Mathlib.Probability.Moments.SubGaussian

/-!
# Least-absolute-deviation regression

van der Vaart and Wellner (2023), §3.4.8 "Least-Absolute-Deviation Regression" (pp. 450–451).
Observations `Yᵢ = θ₀(xᵢ) + eᵢ`, `i < n`, with fixed design points `xᵢ`; the estimator
`θ̂ₙ` minimizes `n⁻¹ ∑ |Yᵢ − θ(xᵢ)|` over a set `Θₙ` of regression functions. The book applies
Theorem 3.4.1 with the empirical `L₂`-semimetric of the design points, using three facts, all
formalized here.

## Main results

* `ladDrift_ge_sq`: the quadratic lower bound `P|e − t| − P|e| ≥ c t²` for `|t| ≤ M` (p. 450).
  The book assumes that the error law has median zero and is smooth; here only a median-zero
  condition and a *small-ball mass* condition `P(0 < e ≤ u) ≥ c' u`, `P(−u ≤ e < 0) ≥ c' u`
  (`0 < u ≤ M/2`) are assumed, with `c = c'/2`. No density, no continuity and no moment is
  required; the drift `P(|e − t| − |e|)` is defined for every law.
* `measure_lt_abs_ladIncrement_le`: the increments of the centered criterion are sub-Gaussian
  for the empirical `L₂`-distance, the book's appeal to Proposition A.1.6 (p. 450):
  `P(|∑ (Zᵢ − E Zᵢ)| > x) ≤ 2 exp(−x²/(2 ∑ (aᵢ − bᵢ)²))` for `Zᵢ = |eᵢ − aᵢ| − |eᵢ − bᵢ|`.
  Only independence and measurability of the errors are used: no tail condition.
* `isSubGaussianProcess_ladProc`: the same statement as a sub-Gaussian process
  (`IsSubGaussianProcess`, p. 151) for the semimetric `‖θ − θ'‖_{ℙₙ,2}` on any index set,
  after scaling by `√n`; Corollary 2.2.9 then bounds the modulus by the entropy integral
  (p. 451): `exists_outerLIntegral_ladSup_le` in `LeastAbsoluteDeviationEntropy.lean`, in the
  form `∫₀^δ √(log(1 + D(ε, Θ_δ, L₂(ℙₙ)))) dε` on the localized class `Θ_δ`.
* `boundedOuterProb_lad`: **the LAD rate theorem** (p. 451), from Theorem 3.4.1: if
  `max_i |θ̂ₙ − θ₀|(xᵢ) = O*_P(1)`, the centring satisfies a local quadratic bound, and the
  modulus of the centered criterion is bounded by `φₙ` with the usual rate equation, then
  `‖θ̂ₙ − θ₀‖_{ℙₙ,2} = O*_P(δₙ)`.
* Non-vacuity: `ladDrift_uniform_ge` (the small-ball conditions hold for the uniform law on
  `[−1, 1]`), `lad_nonvacuous` (the rate theorem in a location model).

## Generality relative to the book

* The book's reduction "it suffices to show that `‖θ̂ₙ − θ₀‖_∞` remains bounded in probability"
  is made precise as follows: boundedness in outer probability is required only for
  `max_i |θ̂ₙ − θ₀|(xᵢ)` (at the design points, weaker than the uniform norm), and for each level
  `M` the theorem is applied on the sieve `{θ : max_i |θ − θ₀|(xᵢ) ≤ M}` with the constant
  `c_M` of the quadratic bound; the conclusions are glued by
  `MEstimators.boundedOuterProb_of_forall_eventually_eq`.
* The centring `gₙ,ᵢ(t)` (the book's `P|e − t| − P|e|`) is arbitrary in the rate theorem: the
  errors need not be identically distributed, and only the local quadratic bound
  `c_M t² ≤ gₙ,ᵢ(t)` for `|t| ≤ M` and `gₙ,ᵢ(0) = 0` are used. `ladDrift_ge_sq` verifies them
  for `gₙ,ᵢ(t) = P(|eᵢ − t| − |eᵢ|)`.
* The modulus enters, as in the library's least-squares theorems, as a hypothesis on the
  outer expectation of the supremum of the centered criterion (`ladSup`); the near-minimization
  is up to `O*_P(δₙ²)`; the estimator need not be measurable and the normalizer `sₙ` is general.
  The hypothesis is discharged by Corollary 2.2.9 in `LeastAbsoluteDeviationEntropy.lean`
  (`exists_outerLIntegral_ladSup_le`, `boundedOuterProb_lad_entropy`); there the process is
  indexed by vectors in `ℝⁿ`, continuously, so separability is not an issue.

## Not formalized

* The book's remark that `θ ↦ P|e + θ|` is twice differentiable at `0` for smooth error laws
  (only the quadratic lower bound is used in the argument).
-/

namespace EmpiricalProcess.LeastAbsoluteDeviation

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open MEstimators (BoundedOuterProb)
open SievedMEstimators ConvexRegression

/-! ### The quadratic drift (p. 450) -/

/-- Pointwise lower bound for `t ≥ 0`:
`|e − t| − |e| ≥ t (1_{e ≤ 0} − 1_{e > 0}) + t 1_{0 < e ≤ t/2}`. -/
theorem abs_sub_sub_abs_ge_of_nonneg (e : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t * ((Iic (0 : ℝ)).indicator 1 e - (Ioi (0 : ℝ)).indicator 1 e) +
      t * (Ioc (0 : ℝ) (t / 2)).indicator 1 e ≤ |e - t| - |e| := by
  by_cases h1 : e ≤ 0
  · have h2 : e ∉ Ioi (0 : ℝ) := fun h => (not_lt.2 h1) h
    have h3 : e ∉ Ioc (0 : ℝ) (t / 2) := fun h => (not_lt.2 h1) h.1
    rw [indicator_of_mem (show e ∈ Iic (0 : ℝ) from h1), indicator_of_notMem h2,
      indicator_of_notMem h3, abs_of_nonpos (by linarith), abs_of_nonpos h1]
    simp
  · push Not at h1
    rw [indicator_of_notMem (show e ∉ Iic (0 : ℝ) from fun h => (not_le.2 h1) h),
      indicator_of_mem (show e ∈ Ioi (0 : ℝ) from h1), abs_of_pos h1]
    by_cases h4 : e ≤ t / 2
    · rw [indicator_of_mem (show e ∈ Ioc (0 : ℝ) (t / 2) from ⟨h1, h4⟩)]
      simp only [Pi.one_apply]
      rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [indicator_of_notMem (show e ∉ Ioc (0 : ℝ) (t / 2) from fun h => h4 h.2)]
      simp only [Pi.one_apply, zero_sub, mul_neg, mul_one, mul_zero, add_zero]
      linarith [le_abs_self (e - t)]

/-- Pointwise lower bound for `t ≤ 0`:
`|e − t| − |e| ≥ |t| (1_{e ≥ 0} − 1_{e < 0}) + |t| 1_{t/2 ≤ e < 0}`. -/
theorem abs_sub_sub_abs_ge_of_nonpos (e : ℝ) {t : ℝ} (ht : t ≤ 0) :
    -t * ((Ici (0 : ℝ)).indicator 1 e - (Iio (0 : ℝ)).indicator 1 e) +
      -t * (Ico (t / 2) (0 : ℝ)).indicator 1 e ≤ |e - t| - |e| := by
  have h := abs_sub_sub_abs_ge_of_nonneg (-e) (neg_nonneg.2 ht)
  have e1 : |-e - -t| = |e - t| := by rw [← abs_neg]; ring_nf
  rw [e1, abs_neg] at h
  have i1 : (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (-e) = (Ici (0 : ℝ)).indicator 1 e := by
    by_cases he : 0 ≤ e
    · rw [indicator_of_mem (show -e ∈ Iic (0 : ℝ) from by simp [he]),
        indicator_of_mem (show e ∈ Ici (0 : ℝ) from he)]; rfl
    · rw [indicator_of_notMem (show -e ∉ Iic (0 : ℝ) from by simp; linarith),
        indicator_of_notMem (show e ∉ Ici (0 : ℝ) from he)]
  have i2 : (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (-e) = (Iio (0 : ℝ)).indicator 1 e := by
    by_cases he : e < 0
    · rw [indicator_of_mem (show -e ∈ Ioi (0 : ℝ) from by simp [he]),
        indicator_of_mem (show e ∈ Iio (0 : ℝ) from he)]; rfl
    · rw [indicator_of_notMem (show -e ∉ Ioi (0 : ℝ) from by simp; linarith),
        indicator_of_notMem (show e ∉ Iio (0 : ℝ) from he)]
  have i3 : (Ioc (0 : ℝ) (-t / 2)).indicator (1 : ℝ → ℝ) (-e) =
      (Ico (t / 2) (0 : ℝ)).indicator 1 e := by
    by_cases he : t / 2 ≤ e ∧ e < 0
    · rw [indicator_of_mem (show -e ∈ Ioc (0 : ℝ) (-t / 2) from ⟨by linarith, by linarith⟩),
        indicator_of_mem (show e ∈ Ico (t / 2) (0 : ℝ) from he)]; rfl
    · rw [indicator_of_notMem (show -e ∉ Ioc (0 : ℝ) (-t / 2) from fun h =>
          he ⟨by linarith [h.2], by linarith [h.1]⟩),
        indicator_of_notMem (show e ∉ Ico (t / 2) (0 : ℝ) from he)]
  rwa [i1, i2, i3] at h

/-- The increment `y ↦ |y − t| − |y|` is bounded by `|t|`. -/
theorem abs_abs_sub_sub_abs_le (y t : ℝ) : |(|y - t| - |y|)| ≤ |t| := by
  have := abs_abs_sub_abs_le_abs_sub (y - t) y
  rwa [sub_sub_cancel_left, abs_neg] at this

/-- The drift `t ↦ P(|e − t| − |e|)` of the LAD criterion (p. 450) for the error law `ν`. It is
defined for every law (the integrand is bounded by `|t|`), with no moment condition. -/
noncomputable def ladDrift (ν : Measure ℝ) (t : ℝ) : ℝ := ∫ y, (|y - t| - |y|) ∂ν

theorem integrable_abs_sub_sub_abs (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    Integrable (fun y => |y - t| - |y|) ν :=
  (integrable_const |t|).mono'
    (((continuous_abs.comp (continuous_id.sub continuous_const)).sub
      continuous_abs).measurable.aestronglyMeasurable)
    (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using abs_abs_sub_sub_abs_le y t)

theorem ladDrift_zero (ν : Measure ℝ) : ladDrift ν 0 = 0 := by simp [ladDrift]

theorem abs_ladDrift_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    |ladDrift ν t| ≤ |t| := by
  unfold ladDrift
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ y, |(|y - t| - |y|)| ∂ν ≤ ∫ _y, |t| ∂ν :=
        integral_mono (integrable_abs_sub_sub_abs ν t).abs (integrable_const _)
          fun y => abs_abs_sub_sub_abs_le y t
    _ = |t| := by simp

/-- **Quadratic lower bound for the LAD drift** (p. 450): if the error law `ν` has median zero,
`ν(−∞, 0] ≥ 1/2` and `ν[0, ∞) ≥ 1/2`, and satisfies the small-ball mass condition
`ν(0, u] ≥ c u`, `ν[−u, 0) ≥ c u` for `0 < u ≤ M`, then
`P|e − t| − P|e| ≥ (c/2) t²` for `|t| ≤ 2M`.

The book assumes a smooth error law with median zero and asserts the bound `≥ c_M t²` for
`|t| ≤ M`; the small-ball condition holds, for instance, when `ν` has a density bounded below by
`c` on `[−M, M]`. No density or moment is needed. -/
theorem ladDrift_ge_sq (ν : Measure ℝ) [IsProbabilityMeasure ν] {c M : ℝ}
    (hmed₁ : 1 / 2 ≤ ν.real (Iic 0)) (hmed₂ : 1 / 2 ≤ ν.real (Ici 0))
    (hpos : ∀ u, 0 < u → u ≤ M → c * u ≤ ν.real (Ioc 0 u))
    (hneg : ∀ u, 0 < u → u ≤ M → c * u ≤ ν.real (Ico (-u) 0)) {t : ℝ} (ht : |t| ≤ 2 * M) :
    c / 2 * t ^ 2 ≤ ladDrift ν t := by
  rcases lt_trichotomy t 0 with htn | rfl | htp
  · -- negative `t`
    have hlow : ∫ y, (-t * ((Ici (0 : ℝ)).indicator 1 y - (Iio (0 : ℝ)).indicator 1 y) +
        -t * (Ico (t / 2) (0 : ℝ)).indicator 1 y) ∂ν ≤ ladDrift ν t :=
      integral_mono ((((integrable_const (1 : ℝ)).indicator measurableSet_Ici).sub
        ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)).const_mul _ |>.add
        (((integrable_const (1 : ℝ)).indicator measurableSet_Ico).const_mul _))
        (integrable_abs_sub_sub_abs ν t) fun y => abs_sub_sub_abs_ge_of_nonpos y htn.le
    rw [integral_add, integral_const_mul, integral_const_mul, integral_sub,
      integral_indicator_one measurableSet_Ici, integral_indicator_one measurableSet_Iio,
      integral_indicator_one measurableSet_Ico] at hlow
    rotate_left
    · exact (integrable_const (1 : ℝ)).indicator measurableSet_Ici
    · exact (integrable_const (1 : ℝ)).indicator measurableSet_Iio
    · exact ((((integrable_const (1 : ℝ)).indicator measurableSet_Ici).sub
        ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)).const_mul _)
    · exact (((integrable_const (1 : ℝ)).indicator measurableSet_Ico).const_mul _)
    have hc : ν.real (Iio 0) = 1 - ν.real (Ici 0) := by
      rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]
    have hu := hneg (-t / 2) (by linarith) (by rw [abs_of_neg htn] at ht; linarith)
    rw [show -(-t / 2) = t / 2 by ring] at hu
    have hm : 0 ≤ ν.real (Ici 0) - ν.real (Iio 0) := by rw [hc]; linarith
    have : -t * (c * (-t / 2)) ≤ -t * ν.real (Ico (t / 2) 0) :=
      mul_le_mul_of_nonneg_left hu (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ -t by linarith) hm]
  · simp [ladDrift_zero]
  · have hlow : ∫ y, (t * ((Iic (0 : ℝ)).indicator 1 y - (Ioi (0 : ℝ)).indicator 1 y) +
        t * (Ioc (0 : ℝ) (t / 2)).indicator 1 y) ∂ν ≤ ladDrift ν t :=
      integral_mono ((((integrable_const (1 : ℝ)).indicator measurableSet_Iic).sub
        ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)).const_mul _ |>.add
        (((integrable_const (1 : ℝ)).indicator measurableSet_Ioc).const_mul _))
        (integrable_abs_sub_sub_abs ν t) fun y => abs_sub_sub_abs_ge_of_nonneg y htp.le
    rw [integral_add, integral_const_mul, integral_const_mul, integral_sub,
      integral_indicator_one measurableSet_Iic, integral_indicator_one measurableSet_Ioi,
      integral_indicator_one measurableSet_Ioc] at hlow
    rotate_left
    · exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    · exact (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
    · exact ((((integrable_const (1 : ℝ)).indicator measurableSet_Iic).sub
        ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)).const_mul _)
    · exact (((integrable_const (1 : ℝ)).indicator measurableSet_Ioc).const_mul _)
    have hc : ν.real (Ioi 0) = 1 - ν.real (Iic 0) := by
      rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
    have hu := hpos (t / 2) (by linarith) (by rw [abs_of_pos htp] at ht; linarith)
    have hm : 0 ≤ ν.real (Iic 0) - ν.real (Ioi 0) := by rw [hc]; linarith
    have : t * (c * (t / 2)) ≤ t * ν.real (Ioc 0 (t / 2)) :=
      mul_le_mul_of_nonneg_left hu htp.le
    nlinarith [mul_nonneg htp.le hm]

/-! ### Sub-Gaussian increments (p. 450, Proposition A.1.6) -/

section SubGaussian

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The LAD increment `|e − a| − |e − b|` lies in `[−|a − b|, |a − b|]`. -/
theorem abs_sub_sub_abs_sub_mem_Icc (y a b : ℝ) :
    |y - a| - |y - b| ∈ Icc (-|a - b|) |a - b| := by
  have h := abs_abs_sub_abs_le_abs_sub (y - a) (y - b)
  rw [show y - a - (y - b) = b - a by ring, abs_sub_comm b a] at h
  exact abs_le.1 h

/-- One centered LAD increment is sub-Gaussian with parameter `(a − b)²` (Hoeffding's lemma). -/
theorem hasSubgaussianMGF_ladIncrement [IsProbabilityMeasure μ] {e : Ω → ℝ}
    (hm : AEMeasurable e μ) (a b : ℝ) :
    HasSubgaussianMGF (fun ω => (|e ω - a| - |e ω - b|) - μ[fun ω => |e ω - a| - |e ω - b|])
      ((a - b) ^ 2).toNNReal μ := by
  have hm' : AEMeasurable (fun ω => |e ω - a| - |e ω - b|) μ :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).sub
      (continuous_abs.comp (continuous_id.sub continuous_const))).measurable.comp_aemeasurable hm
  have h := hasSubgaussianMGF_of_mem_Icc hm' (ae_of_all _ fun ω =>
    abs_sub_sub_abs_sub_mem_Icc (e ω) a b)
  convert h using 1
  refine NNReal.eq ?_
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  push_cast
  rw [Real.norm_eq_abs, show |a - b| - -|a - b| = 2 * |a - b| by ring, abs_mul,
    abs_two, abs_abs, show 2 * |a - b| / 2 = |a - b| by ring, sq_abs]

/-- The sum of independent centered LAD increments is sub-Gaussian with parameter
`∑ (aᵢ − bᵢ)²`. -/
theorem hasSubgaussianMGF_sum_ladIncrement [IsProbabilityMeasure μ] {e : ι → Ω → ℝ}
    (hind : iIndepFun e μ) (hm : ∀ i, Measurable (e i)) (a b : ι → ℝ) (s : Finset ι) :
    HasSubgaussianMGF (fun ω => ∑ i ∈ s, ((|e i ω - a i| - |e i ω - b i|) -
        μ[fun ω => |e i ω - a i| - |e i ω - b i|]))
      (∑ i ∈ s, ((a i - b i) ^ 2).toNNReal) μ := by
  let c : ι → ℝ := fun i => μ[fun ω => |e i ω - a i| - |e i ω - b i|]
  have hind' : iIndepFun (fun i => (fun y => (|y - a i| - |y - b i|) - c i) ∘ e i) μ :=
    hind.comp _ fun i => (((continuous_abs.comp (continuous_id.sub continuous_const)).sub
        (continuous_abs.comp (continuous_id.sub continuous_const))).sub
          continuous_const).measurable
  exact HasSubgaussianMGF.sum_of_iIndepFun hind'
    fun i _ => hasSubgaussianMGF_ladIncrement (hm i).aemeasurable _ _

/-- **Sub-Gaussian tail of the LAD increments** (p. 450, via Hoeffding; the book's appeal to
Proposition A.1.6): for independent measurable errors `eᵢ` and constants `aᵢ, bᵢ`, with
`Zᵢ = |eᵢ − aᵢ| − |eᵢ − bᵢ|`,
`P(|∑ᵢ (Zᵢ − E Zᵢ)| > x) ≤ 2 exp(−x²/(2 ∑ᵢ (aᵢ − bᵢ)²))`, `x ≥ 0`.
No moment or tail condition on the errors is needed. -/
theorem measure_lt_abs_ladIncrement_le [IsProbabilityMeasure μ] {e : ι → Ω → ℝ}
    (hind : iIndepFun e μ) (hm : ∀ i, Measurable (e i)) (a b : ι → ℝ) (s : Finset ι) {x : ℝ}
    (hx : 0 ≤ x) :
    μ {ω | x < |∑ i ∈ s, ((|e i ω - a i| - |e i ω - b i|) -
        μ[fun ω => |e i ω - a i| - |e i ω - b i|])|} ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * ∑ i ∈ s, (a i - b i) ^ 2))) := by
  have h := hasSubgaussianMGF_sum_ladIncrement hind hm a b s
  have hc : ((∑ i ∈ s, ((a i - b i) ^ 2).toNNReal : ℝ≥0) : ℝ) = ∑ i ∈ s, (a i - b i) ^ 2 := by
    rw [NNReal.coe_sum]
    exact Finset.sum_congr rfl fun i _ => Real.coe_toNNReal _ (sq_nonneg _)
  set S := fun ω => ∑ i ∈ s, ((|e i ω - a i| - |e i ω - b i|) -
    μ[fun ω => |e i ω - a i| - |e i ω - b i|]) with hS
  have h1 := h.measure_ge_le hx
  have h2 := h.neg.measure_ge_le hx
  rw [hc] at h1 h2
  set E := Real.exp (-x ^ 2 / (2 * ∑ i ∈ s, (a i - b i) ^ 2))
  have hsub : {ω | x < |S ω|} ⊆ {ω | x ≤ S ω} ∪ {ω | x ≤ (-S) ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union, Pi.neg_apply] at hω ⊢
    rcases lt_abs.1 hω with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  calc μ {ω | x < |S ω|} ≤ μ {ω | x ≤ S ω} + μ {ω | x ≤ (-S) ω} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = ENNReal.ofReal (μ.real {ω | x ≤ S ω}) + ENNReal.ofReal (μ.real {ω | x ≤ (-S) ω}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal E + ENNReal.ofReal E := by gcongr
    _ = ENNReal.ofReal (2 * E) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
        congr 1
        ring

end SubGaussian

/-! ### The centered LAD criterion -/

section Criterion

variable {𝒳 : Type*} {n : ℕ}

/-- The centered LAD criterion at `θ` for one sample of errors `e` and a centring `g`:
`n⁻¹ ∑ᵢ ((|eᵢ − tᵢ| − |eᵢ|) − gᵢ(tᵢ))`, `tᵢ = θ(xᵢ) − θ₀(xᵢ)`. With `gᵢ(t) = E(|eᵢ − t| − |eᵢ|)`
it is `(Mₙ − M̄ₙ)(θ)` up to sign for the criterion `Mₙ(θ) = −n⁻¹ ∑ (|Yᵢ − θ(xᵢ)| − |eᵢ|)`
(p. 450). -/
noncomputable def ladCentered (x : Fin n → 𝒳) (e : Fin n → ℝ) (g : Fin n → ℝ → ℝ)
    (θ0 θ : 𝒳 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ((|e i - (θ (x i) - θ0 (x i))| - |e i|) - g i (θ (x i) - θ0 (x i)))

/-- The modulus of the LAD criterion: `sup {s |ladCentered θ| : θ ∈ Θ, ‖θ − θ₀‖_{ℙₙ,2} < δ}`
in `[0, ∞]`; with `s = √n` it is the supremum of p. 450,
`sup |n^{-1/2} ∑ ((|eᵢ − (θ − θ₀)(xᵢ)| − |eᵢ|) − E(…))|`. -/
noncomputable def ladSup (Θ : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (e : Fin n → ℝ)
    (g : Fin n → ℝ → ℝ) (θ0 : 𝒳 → ℝ) (s δ : ℝ) : ℝ≥0∞ :=
  ⨆ (θ : 𝒳 → ℝ) (_ : θ ∈ Θ ∧ empNorm x θ θ0 < δ), ENNReal.ofReal (s * |ladCentered x e g θ0 θ|)

/-- The expected LAD increment `t ↦ E(|eᵢ − t| − |eᵢ|)` of the `i`-th error. -/
noncomputable def ladMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (e : Fin n → Ω → ℝ)
    (i : Fin n) (t : ℝ) : ℝ :=
  μ[fun ω => |e i ω - t| - |e i ω|]

theorem ladMean_eq_ladDrift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (e : Fin n → Ω → ℝ) (hm : ∀ i, Measurable (e i)) (i : Fin n) (t : ℝ) :
    ladMean μ e i t = ladDrift (μ.map (e i)) t := by
  unfold ladMean ladDrift
  exact (integral_map (hm i).aemeasurable (f := fun y : ℝ => |y - t| - |y|)
    (by fun_prop : Continuous fun y : ℝ => |y - t| - |y|).aestronglyMeasurable).symm

/-- **The LAD process is sub-Gaussian** for the empirical `L₂`-distance of the design points
(p. 450, the display after "In view of Proposition A.1.6"): for independent measurable errors,
any index set `T` carrying the semimetric `‖θ_s − θ_t‖_{ℙₙ,2}` and the true centring
`gᵢ(t) = E(|eᵢ − t| − |eᵢ|)`, the process `t ↦ √n ladCentered(θ_t)` satisfies
`P(|X_s − X_t| > x) ≤ 2 exp(−x²/(2‖θ_s − θ_t‖²_{ℙₙ,2}))` (`IsSubGaussianProcess`, p. 151).
The book states the equivalent `ψ₂`-norm bound up to a constant. The hypotheses hold, for
example, for `T = 𝒳 → ℝ` with the pseudometric `‖θ − θ'‖_{ℙₙ,2}` and any independent
measurable errors. -/
theorem isSubGaussianProcess_ladProc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : Fin n → 𝒳) {e : Fin n → Ω → ℝ} (hind : iIndepFun e μ)
    (hm : ∀ i, Measurable (e i)) (θ0 : 𝒳 → ℝ) {T : Type*} [PseudoEMetricSpace T]
    (θ : T → 𝒳 → ℝ) (hedist : ∀ s t, edist s t = ENNReal.ofReal (empNorm x (θ s) (θ t))) :
    IsSubGaussianProcess (fun t ω => Real.sqrt n *
      ladCentered x (fun i => e i ω) (ladMean μ e) θ0 (θ t)) μ := by
  intro s t y hy
  set a : Fin n → ℝ := fun i => θ s (x i) - θ0 (x i)
  set b : Fin n → ℝ := fun i => θ t (x i) - θ0 (x i)
  have hint : ∀ i (c : ℝ), Integrable (fun ω => |e i ω - c| - |e i ω|) μ := fun i c =>
    (integrable_const |c|).mono' ((((continuous_abs.comp (continuous_id.sub
      continuous_const)).sub continuous_abs).measurable.comp (hm i)).aestronglyMeasurable)
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using abs_abs_sub_sub_abs_le (e i ω) c)
  have hmean : ∀ i, ladMean μ e i (a i) - ladMean μ e i (b i) =
      μ[fun ω => |e i ω - a i| - |e i ω - b i|] := fun i => by
    unfold ladMean
    rw [← integral_sub (hint i (a i)) (hint i (b i))]
    congr 1; funext ω; ring
  set S : Ω → ℝ := fun ω => ∑ i, ((|e i ω - a i| - |e i ω - b i|) -
    μ[fun ω => |e i ω - a i| - |e i ω - b i|]) with hS
  have hinc : ∀ ω, Real.sqrt n * ladCentered x (fun i => e i ω) (ladMean μ e) θ0 (θ s) -
      Real.sqrt n * ladCentered x (fun i => e i ω) (ladMean μ e) θ0 (θ t) =
        Real.sqrt n * (n : ℝ)⁻¹ * S ω := by
    intro ω
    simp only [ladCentered, hS, ← mul_sub, ← Finset.sum_sub_distrib, mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hmean i
    simp only [a, b] at this ⊢
    linarith
  simp only [hinc]
  set D := ∑ i, (a i - b i) ^ 2 with hD
  have hab : ∀ i, a i - b i = θ s (x i) - θ t (x i) := fun i => by simp only [a, b]; ring
  have hsq : empSq x (θ s) (θ t) = (n : ℝ)⁻¹ * D := by
    simp only [empSq, hD, hab]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : {ω | y < |Real.sqrt ((0 : ℕ) : ℝ) * ((0 : ℕ) : ℝ)⁻¹ * S ω|} = ∅ := by
      ext ω; simp [hy.le]
    rw [this, measure_empty]; exact zero_le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hD0.eq_or_lt with hD0 | hDpos
  · -- all increments vanish
    have hzero : ∀ i, a i = b i := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (a i - b i)).1 hD0.symm i
        (Finset.mem_univ i)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have hS0 : ∀ ω, S ω = 0 := fun ω => by
      simp only [hS, hzero, sub_self, integral_zero, Finset.sum_const_zero]
    have : {ω | y < |Real.sqrt n * (n : ℝ)⁻¹ * S ω|} = ∅ := by
      ext ω; simp [hS0 ω, hy.le]
    rw [this, measure_empty]; exact zero_le
  have hset : {ω | y < |Real.sqrt n * (n : ℝ)⁻¹ * S ω|} = {ω | y * Real.sqrt n < |S ω|} := by
    ext ω
    simp only [mem_ofPred_eq]
    have hc : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
      calc Real.sqrt n * (n : ℝ)⁻¹ = Real.sqrt n * (Real.sqrt n * Real.sqrt n)⁻¹ := by
            rw [Real.mul_self_sqrt hn'.le]
        _ = (Real.sqrt n)⁻¹ := by field_simp
    rw [hc, abs_mul, abs_of_pos (inv_pos.2 hsn), inv_mul_eq_div, lt_div_iff₀ hsn]
  rw [hset]
  refine (measure_lt_abs_ladIncrement_le hind hm a b Finset.univ (by positivity)).trans
    (le_of_eq ?_)
  have hne : ENNReal.ofReal (empNorm x (θ s) (θ t)) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff, empNorm, hsq]
    exact Real.sqrt_pos.2 (by positivity)
  simp only [subGaussianTail, hedist, hne, ↓reduceIte]
  rw [empNorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (empSq_nonneg _ _ _),
    hsq, ← hD]
  congr 3
  rw [mul_pow, Real.sq_sqrt hn'.le]
  field_simp

end Criterion


/-! ### The rate of convergence (p. 451) -/

section Rate

/-- Gluing `O*_P(1)` statements: if for every `ε > 0` the sequence `Xₙ` agrees, outside sets
of outer probability eventually at most `ε`, with some `Yₙ = O*_P(1)`, then `Xₙ = O*_P(1)`. -/
theorem _root_.EmpiricalProcess.MEstimators.boundedOuterProb_of_forall_eventually_eq
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ}
    (h : ∀ ε, 0 < ε → ∃ Y : ∀ n, Ω n → ℝ, BoundedOuterProb μ Y ∧
      ∀ᶠ n in atTop, μ n {ω | X n ω ≠ Y n ω} ≤ ENNReal.ofReal ε) :
    BoundedOuterProb μ X := by
  intro ε hε
  obtain ⟨Y, hY, hXY⟩ := h (ε / 2) (by positivity)
  obtain ⟨K, hK⟩ := hY (ε / 2) (by positivity)
  refine ⟨K, ?_⟩
  filter_upwards [hK, hXY] with n hKn hXYn
  have hsub : {ω | K < |X n ω|} ⊆ {ω | K < |Y n ω|} ∪ {ω | X n ω ≠ Y n ω} := by
    intro ω hω
    by_cases he : X n ω = Y n ω
    · exact Or.inl (by simpa [he] using hω)
    · exact Or.inr he
  calc μ n {ω | K < |X n ω|} ≤ μ n {ω | K < |Y n ω|} + μ n {ω | X n ω ≠ Y n ω} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hKn hXYn
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

variable {𝒳 : Type*}

/-- The LAD criterion `∑ᵢ |Yᵢ − θ(xᵢ)|` (p. 450). -/
def ladSum {n : ℕ} (x : Fin n → 𝒳) (Y : Fin n → ℝ) (θ : 𝒳 → ℝ) : ℝ := ∑ i, |Y i - θ (x i)|

theorem abs_response_sub {n : ℕ} (x : Fin n → 𝒳) (θ0 θ : 𝒳 → ℝ) (e : Fin n → ℝ) (i : Fin n) :
    |response x θ0 e i - θ (x i)| = |e i - (θ (x i) - θ0 (x i))| := by
  simp only [response]; congr 1; ring

theorem ladCentered_self {n : ℕ} (x : Fin n → 𝒳) (e : Fin n → ℝ) {g : Fin n → ℝ → ℝ}
    (hg0 : ∀ i, g i 0 = 0) (θ0 : 𝒳 → ℝ) : ladCentered x e g θ0 θ0 = 0 := by
  simp [ladCentered, hg0]

/-- **Rate of convergence of the LAD estimator** (§3.4.8, pp. 450–451, via Theorem 3.4.1).
Fixed design `xₙ`, arbitrary (possibly dependent, non-identically distributed) errors `eₙ`,
`Yᵢ = θ₀(xᵢ) + eᵢ`, parameter sets `Θₙ ∋ θ₀`, and `θ̂ₙ ∈ Θₙ` nearly minimizing the LAD criterion:
`n⁻¹ (∑ |Yᵢ − θ̂ₙ(xᵢ)| − ∑ |Yᵢ − θ₀(xᵢ)|) = O*_P(δₙ²)`. Let `gₙ,ᵢ` be a centring with
`gₙ,ᵢ(0) = 0` (the book's `gₙ,ᵢ(t) = E(|eᵢ − t| − |eᵢ|)`, see `ladMean`). Assume

* (local quadratic drift) for every `M` some `c_M > 0` has `c_M t² ≤ gₙ,ᵢ(t)` for `|t| ≤ M`
  and large `n` (`ladDrift_ge_sq` gives this from a median and small-ball condition);
* (boundedness) `max_i |θ̂ₙ − θ₀|(xᵢ) = O*_P(1)`;
* (modulus) `E* sup_{θ ∈ Θₙ, ‖θ − θ₀‖ₙ < δ} sₙ |ladCentered(θ)| ≤ φₙ(δ)` for `δ > δₙ`, with
  `φₙ(tδₙ) ≤ t^α φₙ(δₙ)` (`t > 1`, `α < 2`) and `φₙ(δₙ) ≤ C sₙ δₙ²`.

Then `‖θ̂ₙ − θ₀‖_{ℙₙ,2} = O*_P(δₙ)`.

With `sₙ = √n`, `isSubGaussianProcess_ladProc` and Corollary 2.2.9 give the book's modulus
(p. 451) without any tail condition on the errors: `exists_outerLIntegral_ladSup_le` bounds it
by `K ∫₀^δ √(log(1 + D(ε, Θₙ,δ, L₂(ℙₙ)))) dε` on the localized class, and
`boundedOuterProb_lad_entropy` is the resulting rate theorem.
The book reduces to `‖θ̂ₙ − θ₀‖_∞ = O_P(1)`; boundedness at the design points suffices. -/
theorem boundedOuterProb_lad {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)] (x : ∀ n, Fin n → 𝒳)
    (e : ∀ n, Ω n → Fin n → ℝ) (g : ∀ n, Fin n → ℝ → ℝ) (hg0 : ∀ n i, g n i 0 = 0)
    (θ0 : 𝒳 → ℝ) (Θ : ℕ → Set (𝒳 → ℝ)) (hθ0 : ∀ n, θ0 ∈ Θ n) (θh : ∀ n, Ω n → 𝒳 → ℝ)
    (hθh : ∀ n ω, θh n ω ∈ Θ n) (δ s : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) {α C : ℝ} (hα : α < 2)
    (hC : 0 ≤ C) (hδ : ∀ᶠ n in atTop, 0 < δ n) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hquad : ∀ M : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ i t, |t| ≤ M → c * t ^ 2 ≤ g n i t)
    (hbdd : ∀ ε, 0 < ε → ∃ M : ℝ, ∀ᶠ n in atTop,
      μ n {ω | ∃ i, M < |θh n ω (x n i) - θ0 (x n i)|} ≤ ENNReal.ofReal ε)
    (hmod : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → outerLIntegral (μ n) (fun ω =>
      ladSup (Θ n) (x n) (e n ω) (g n) θ0 (s n) δ') ≤ ENNReal.ofReal (φ n δ'))
    (hφ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ n (t * δ n) ≤ t ^ α * φ n (δ n))
    (hrate : ∀ᶠ n in atTop, φ n (δ n) ≤ C * s n * δ n ^ 2)
    (hnear : BoundedOuterProb μ fun n ω => max 0 ((n : ℝ)⁻¹ *
      (ladSum (x n) (response (x n) θ0 (e n ω)) (θh n ω) -
        ladSum (x n) (response (x n) θ0 (e n ω)) θ0) / δ n ^ 2)) :
    BoundedOuterProb μ fun n ω => empNorm (x n) (θh n ω) θ0 / δ n := by
  classical
  refine MEstimators.boundedOuterProb_of_forall_eventually_eq fun ε hε => ?_
  obtain ⟨M, hM⟩ := hbdd ε hε
  set M' := max M 0
  obtain ⟨c, hc, hcq⟩ := hquad M'
  set E : ∀ n, Set (Ω n) := fun n => {ω | ∀ i, |θh n ω (x n i) - θ0 (x n i)| ≤ M'}
  set θh' : ∀ n, Ω n → 𝒳 → ℝ := fun n ω => if ω ∈ E n then θh n ω else θ0
  set S : ℕ → Set (𝒳 → ℝ) := fun n => {θ | θ ∈ Θ n ∧ ∀ i, |θ (x n i) - θ0 (x n i)| ≤ M'}
  have hS : ∀ n ω, θh' n ω ∈ S n := by
    intro n ω
    by_cases hω : ω ∈ E n
    · simp only [θh', hω, ↓reduceIte]; exact ⟨hθh n ω, hω⟩
    · simp only [θh', hω, ↓reduceIte]
      exact ⟨hθ0 n, fun i => by simp [M']⟩
  refine ⟨fun n ω => empNorm (x n) (θh' n ω) θ0 / δ n, ?_, ?_⟩
  swap
  · filter_upwards [hM] with n hn
    refine le_trans (measure_mono fun ω hω => ?_) hn
    simp only [mem_ofPred_eq] at hω ⊢
    by_contra hcon
    push Not at hcon
    have hE : ω ∈ E n := fun i => (hcon i).trans (le_max_left _ _)
    exact hω (by simp only [θh', hE, ↓reduceIte])
  -- the criteria, divided by `c`
  set Mn : ∀ n, Ω n → (𝒳 → ℝ) → ℝ := fun n ω θ =>
    -((n : ℝ)⁻¹ * ∑ i, (|e n ω i - (θ (x n i) - θ0 (x n i))| - |e n ω i|)) / c
  set Mb : ∀ n, Ω n → (𝒳 → ℝ) → ℝ := fun n ω θ =>
    -((n : ℝ)⁻¹ * ∑ i, g n i (θ (x n i) - θ0 (x n i))) / c
  have hW : ∀ n ω θ, Mn n ω θ - Mb n ω θ = -ladCentered (x n) (e n ω) (g n) θ0 θ / c := by
    intro n ω θ
    simp only [Mn, Mb, ladCentered, Finset.sum_sub_distrib]
    ring
  have hMb0 : ∀ n ω, Mb n ω θ0 = 0 := fun n ω => by simp [Mb, hg0]
  have hMn0 : ∀ n ω, Mn n ω θ0 = 0 := fun n ω => by simp [Mn]
  refine boundedOuterProb_sieve_rate μ S (fun _ => θ0) (fun _ => θ0) θh' hS Mn Mb
    (fun n _ θ => empNorm (x n) θ θ0) (fun _ _ _ => Real.sqrt_nonneg _) (fun _ => 0) δ s
    (fun n δ' => φ n δ' / c) hα (C := C / c) (by positivity)
    (Eventually.of_forall fun n => ⟨hθ0 n, fun i => by simp [M']⟩) hδ hs
    (hδ.mono fun n h => h.le) ?_ ?_ ?_ ?_ ?_ ?_
  · -- quadratic drift on the sieve
    filter_upwards [hcq] with n hn ω θ hθ _
    rw [hMb0 n ω, sub_zero, sq_empNorm]
    simp only [Mb, empSq]
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hc, mul_assoc, Finset.sum_mul]
    gcongr with i
    exact (mul_comm _ _).le.trans (hn i _ (hθ.2 i))
  · exact Eventually.of_forall fun n ω => by rw [sub_self]; positivity
  · -- the modulus
    filter_upwards [hmod, hs] with n hn hsn δ' hδ'
    have hpt : ∀ ω, ENNReal.ofReal (s n) * penLocSup (S n) (fun θ => empNorm (x n) θ θ0)
        (fun _ => 0) 0 (fun θ => Mn n ω θ - Mb n ω θ) θ0 δ' ≤
          ENNReal.ofReal c⁻¹ * ladSup (Θ n) (x n) (e n ω) (g n) θ0 (s n) δ' := by
      intro ω
      unfold penLocSup
      rw [ENNReal.mul_iSup]
      refine iSup_le fun θ => ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun hθ => ?_
      have hle : ENNReal.ofReal (s n * |ladCentered (x n) (e n ω) (g n) θ0 θ|) ≤
          ladSup (Θ n) (x n) (e n ω) (g n) θ0 (s n) δ' :=
        le_iSup₂_of_le (f := fun θ (_ : θ ∈ Θ n ∧ empNorm (x n) θ θ0 < δ') =>
          ENNReal.ofReal (s n * |ladCentered (x n) (e n ω) (g n) θ0 θ|)) θ
          ⟨hθ.1.1, hθ.2.1⟩ le_rfl
      refine le_trans ?_ (mul_le_mul_right hle _)
      rw [← ENNReal.ofReal_mul hsn.le, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      simp only [hW, ladCentered_self _ _ (hg0 n), neg_zero, zero_div, sub_zero, abs_div,
        abs_neg, abs_of_pos hc]
      field_simp
    calc outerLIntegral (μ n) (fun ω => ENNReal.ofReal (s n) * penLocSup (S n)
          (fun θ => empNorm (x n) θ θ0) (fun _ => 0) 0 (fun θ => Mn n ω θ - Mb n ω θ) θ0 δ')
        ≤ outerLIntegral (μ n) (fun ω => ENNReal.ofReal c⁻¹ *
            ladSup (Θ n) (x n) (e n ω) (g n) θ0 (s n) δ') := outerLIntegral_mono hpt
      _ ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (φ n δ') :=
          (outerLIntegral_const_mul_le _ _).trans (by gcongr; exact hn δ' hδ')
      _ = ENNReal.ofReal (φ n δ' / c) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_eq_div]
  · filter_upwards [hφ] with n hn t ht
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (hn t ht) hc.le
  · filter_upwards [hrate] with n hn
    rw [show C / c * s n * δ n ^ 2 = C * s n * δ n ^ 2 / c by ring]
    exact div_le_div_of_nonneg_right hn hc.le
  · refine hnear.of_abs_le_mul (inv_nonneg.2 hc.le) fun n ω => ?_
    rw [hMn0, abs_of_nonneg (le_max_left _ _), abs_of_nonneg (le_max_left _ _)]
    by_cases hω : ω ∈ E n
    · have hθ' : θh' n ω = θh n ω := by simp only [θh', hω, ↓reduceIte]
      rw [hθ']
      have hkey : (0 - Mn n ω (θh n ω)) / δ n ^ 2 = c⁻¹ * ((n : ℝ)⁻¹ *
          (ladSum (x n) (response (x n) θ0 (e n ω)) (θh n ω) -
            ladSum (x n) (response (x n) θ0 (e n ω)) θ0) / δ n ^ 2) := by
        simp only [Mn, ladSum, abs_response_sub, sub_self, sub_zero, ← Finset.sum_sub_distrib]
        ring
      rw [hkey, mul_max_of_nonneg _ _ (inv_nonneg.2 hc.le), mul_zero]
    · have hθ' : θh' n ω = θ0 := by simp only [θh', hω, ↓reduceIte]
      rw [hθ', hMn0, sub_zero, zero_div, max_self]
      exact mul_nonneg (inv_nonneg.2 hc.le) (le_max_left _ _)

end Rate


/-! ### Non-vacuity -/

section NonVacuity

/-- The uniform law on `[−1, 1]`. -/
noncomputable def unifPM : Measure ℝ := ProbabilityTheory.cond volume (Icc (-1 : ℝ) 1)

theorem volume_Icc_neg_one_one : volume (Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 := by
  rw [Real.volume_Icc]; norm_num

instance : IsProbabilityMeasure unifPM :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [volume_Icc_neg_one_one]; simp) (by rw [volume_Icc_neg_one_one]; simp)

theorem unifPM_real {s : Set ℝ} {a : ℝ}
    (h : volume (Icc (-1 : ℝ) 1 ∩ s) = ENNReal.ofReal a) (ha : 0 ≤ a) :
    unifPM.real s = a / 2 := by
  rw [measureReal_def, unifPM, ProbabilityTheory.cond_apply measurableSet_Icc, h,
    volume_Icc_neg_one_one, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal zero_le_two]
  ring

/-- **Non-vacuity of `ladDrift_ge_sq`**: the uniform law on `[−1, 1]` satisfies its hypotheses
with `c = 1/2`, `M = 1`, so `P|e − t| − P|e| ≥ t²/4` for `|t| ≤ 2`. -/
theorem ladDrift_uniform_ge {t : ℝ} (ht : |t| ≤ 2) : 1 / 4 * t ^ 2 ≤ ladDrift unifPM t := by
  have key := ladDrift_ge_sq unifPM (c := 1 / 2) (M := 1) ?_ ?_ ?_ ?_ (by linarith)
  · linarith
  · have hI : Icc (-1 : ℝ) 1 ∩ Iic 0 = Icc (-1) 0 := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Iic]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, by linarith⟩, h3⟩⟩
    rw [unifPM_real (a := 1) (by rw [hI, Real.volume_Icc]; norm_num)
      zero_le_one]
  · have hI : Icc (-1 : ℝ) 1 ∩ Ici 0 = Icc 0 1 := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ici]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h3, h2⟩ => ⟨⟨by linarith, h2⟩, h3⟩⟩
    rw [unifPM_real (a := 1) (by rw [hI, Real.volume_Icc]; norm_num)
      zero_le_one]
  · intro u hu hu1
    have hI : Icc (-1 : ℝ) 1 ∩ Ioc 0 u = Ioc 0 u := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ioc]
      exact ⟨fun h => h.2, fun h => ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩⟩
    rw [unifPM_real (a := u) (by rw [hI, Real.volume_Ioc, sub_zero])
      hu.le]
    linarith
  · intro u hu hu1
    have hI : Icc (-1 : ℝ) 1 ∩ Ico (-u) 0 = Ico (-u) 0 := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ico]
      exact ⟨fun h => h.2, fun h => ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩⟩
    rw [unifPM_real (a := u) (by rw [hI, Real.volume_Ico, zero_sub, neg_neg])
      hu.le]
    linarith



/-- The centered LAD criterion is at most `2 n⁻¹ ∑ |tᵢ|` when `|gᵢ(t)| ≤ |t|` (as for
`gᵢ = ladMean`, `abs_ladDrift_le`). -/
theorem abs_ladCentered_le {𝒳 : Type*} {n : ℕ} (x : Fin n → 𝒳) (e : Fin n → ℝ)
    {g : Fin n → ℝ → ℝ} (hg : ∀ i t, |g i t| ≤ |t|) (θ0 θ : 𝒳 → ℝ) :
    |ladCentered x e g θ0 θ| ≤ 2 * ((n : ℝ)⁻¹ * ∑ i, |θ (x i) - θ0 (x i)|) := by
  have h4 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  unfold ladCentered
  rw [abs_mul, abs_of_nonneg h4]
  have hsum : |∑ i, ((|e i - (θ (x i) - θ0 (x i))| - |e i|) - g i (θ (x i) - θ0 (x i)))| ≤
      ∑ i, 2 * |θ (x i) - θ0 (x i)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h1 := abs_abs_sub_sub_abs_le (e i) (θ (x i) - θ0 (x i))
    have h2 := hg i (θ (x i) - θ0 (x i))
    have h3 := abs_sub (|e i - (θ (x i) - θ0 (x i))| - |e i|) (g i (θ (x i) - θ0 (x i)))
    linarith
  rw [← Finset.mul_sum] at hsum
  calc (n : ℝ)⁻¹ * |∑ i, ((|e i - (θ (x i) - θ0 (x i))| - |e i|) - g i (θ (x i) - θ0 (x i)))|
      ≤ (n : ℝ)⁻¹ * (2 * ∑ i, |θ (x i) - θ0 (x i)|) := mul_le_mul_of_nonneg_left hsum h4
    _ = 2 * ((n : ℝ)⁻¹ * ∑ i, |θ (x i) - θ0 (x i)|) := by ring

/-- **Non-vacuity of `boundedOuterProb_lad`**: the location model on the one-point design space
`𝒳 = Unit`, `θ₀ = 0`, with arbitrary errors `eₙ` (no moment, tail or independence condition),
parameter sets `Θₙ = {θ : |θ| ≤ n^{-1/2}}`, the centring `gₙ,ᵢ(t) = min(t², |t|)`, and an
arbitrary random estimator `θ̂ₙ = u/√n`, `|u| ≤ 1`, satisfy all hypotheses with `sₙ = √n`,
`δₙ = n^{-1/4}`, `φₙ = 2`, `α = 0`, `C = 2`.

This example only shows that the hypotheses can hold together: the centring is not the
expected LAD increment, the parameter sets shrink at rate `n^{-1/2}`, and the conclusion can
be read off directly. `ladDrift_uniform_ge` separately shows that the drift hypothesis holds
for the genuine centring `ladDrift` of the uniform law. -/
theorem lad_nonvacuous {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (e : ∀ n, Ω → Fin n → ℝ) (u : Ω → ℝ) (hu : ∀ ω, |u ω| ≤ 1) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      empNorm (fun _ : Fin n => ()) (fun _ => (Real.sqrt n)⁻¹ * u ω) 0 /
        Real.sqrt (Real.sqrt n)⁻¹ := by
  have hθb : ∀ (n : ℕ) (ω : Ω), |(Real.sqrt n)⁻¹ * u ω| ≤ (Real.sqrt n)⁻¹ := fun n ω => by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _)) (hu ω)
  have hsinv : ∀ n : ℕ, (Real.sqrt n)⁻¹ ≤ 1 := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hn))
  have hg : ∀ t : ℝ, |min (t ^ 2) (|t|)| ≤ |t| := fun t => by
    rw [abs_of_nonneg (le_min (sq_nonneg _) (abs_nonneg _))]; exact min_le_right _ _
  refine boundedOuterProb_lad (fun _ => Pr) (fun n _ => ()) e (fun _ _ t => min (t ^ 2) (|t|))
    (fun _ _ => by simp) 0 (fun n => {θ | |θ ()| ≤ (Real.sqrt n)⁻¹})
    (fun n => by simp) (fun n ω _ => (Real.sqrt n)⁻¹ * u ω) (fun n ω => hθb n ω)
    (fun n => Real.sqrt (Real.sqrt n)⁻¹) (fun n => Real.sqrt n) (fun _ _ => 2) (α := 0) (C := 2)
    (by norm_num) zero_le_two ?_ ?_ ?_ ?_ ?_
    (Eventually.of_forall fun n t _ => by rw [Real.rpow_zero, one_mul]) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn)))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · intro M
    refine ⟨1 / (|M| + 1), by positivity, Eventually.of_forall fun n i t ht => ?_⟩
    have hM : |t| ≤ |M| := ht.trans (le_abs_self M)
    have hc1 : 1 / (|M| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [abs_nonneg M]
    refine le_min (by nlinarith [sq_nonneg t]) ?_
    rw [← sq_abs t, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg t]
  · intro ε hε
    refine ⟨1, Eventually.of_forall fun n => ?_⟩
    have : {ω | ∃ i : Fin n, 1 < |(Real.sqrt n)⁻¹ * u ω - (0 : Unit → ℝ) ()|} = ∅ := by
      ext ω
      simp only [Pi.zero_apply, sub_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_exists, not_lt]
      exact fun _ => (hθb n ω).trans (hsinv n)
    rw [this, measure_empty]; exact zero_le
  · filter_upwards [eventually_ge_atTop 1] with n hn δ' _
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    refine outerLIntegral_le_ofReal_of_le Pr fun ω => iSup₂_le fun θ hθ =>
      ENNReal.ofReal_le_ofReal ?_
    have h1 := abs_ladCentered_le (fun _ : Fin n => ()) (e n ω) (fun _ t => hg t) 0 θ
    simp only [Pi.zero_apply, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [show 2 * ((n : ℝ)⁻¹ * (n * |θ ()|)) = 2 * |θ ()| by field_simp] at h1
    have h2 : Real.sqrt n * |θ ()| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (show |θ ()| ≤ (Real.sqrt n)⁻¹ from hθ.1) hsn.le
      rwa [mul_inv_cancel₀ hsn.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_left h1 hsn.le]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [Real.sq_sqrt (inv_nonneg.2 hsn.le), mul_assoc, mul_inv_cancel₀ hsn.ne', mul_one]
  · refine boundedOuterProb_of_abs_le 1 fun n ω => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [abs_of_nonneg (le_max_left _ _), max_le_iff]
    refine ⟨zero_le_one, ?_⟩
    rw [Real.sq_sqrt (inv_nonneg.2 hsn.le), div_le_one (inv_pos.2 hsn)]
    simp only [ladSum, ← Finset.sum_sub_distrib]
    have hterm : ∀ i, |response (fun _ : Fin n => ()) 0 (e n ω) i - (Real.sqrt n)⁻¹ * u ω| -
        |response (fun _ : Fin n => ()) 0 (e n ω) i - (0 : Unit → ℝ) ()| ≤ (Real.sqrt n)⁻¹ :=
      fun i => by
        rw [Pi.zero_apply, sub_zero]
        exact (le_abs_self _).trans ((abs_abs_sub_sub_abs_le _ _).trans (hθb n ω))
    calc (n : ℝ)⁻¹ * ∑ i, (|response (fun _ : Fin n => ()) 0 (e n ω) i -
          (Real.sqrt n)⁻¹ * u ω| - |response (fun _ : Fin n => ()) 0 (e n ω) i -
            (0 : Unit → ℝ) ()|)
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (Real.sqrt n)⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i)
            (inv_nonneg.2 (Nat.cast_nonneg n))
      _ = (Real.sqrt n)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

end NonVacuity

end EmpiricalProcess.LeastAbsoluteDeviation
