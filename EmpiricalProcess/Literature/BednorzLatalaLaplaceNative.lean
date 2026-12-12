/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaSeriesNative

/-!
# Concentration on native finite or infinite coordinate spaces

Bednorz and Latała (2014), *On the boundedness of Bernoulli processes*,
Ann. Math. 180, Theorem 2.5, p. 1176, treats a countable shifted family.
Here a fixed injection gives a single interface for finite, infinite and
empty coordinate sets. The median tail has the paper's constants `4` and `16`.
The Laplace constant `4` and mean-tail constant `16` are proved refinements
of its unspecified universal-constant mean form, with no optimality claim.
The coefficient family remains countable and its shifted supremum is assumed
almost surely bounded above. No uncountable supremum or simultaneous agreement
over every possible coordinate order is asserted.
-/

namespace EmpiricalProcess.BednorzLatala

open Real MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {I τ : Type*}

/-- The shifted Bernoulli supremum on its actual native product space,
using the countable-family convention of Bednorz–Latała (2014), Theorem 2.5, p. 1176. -/
noncomputable def seriesShiftedSupOn (e : I ↪ ℕ) (a : τ → ℝ) (y : τ → I → ℝ)
    (ω : I → Bool) : ℝ := ⨆ t, a t + signSeriesOn e (y t) ω

private theorem shiftedSupOn_restrict (e : I ↪ ℕ) (a : τ → ℝ) (y : τ → I → ℝ)
    (ω : ℕ → Bool) :
    seriesShiftedSupOn e a y (ω ∘ e) = seriesShiftedSup a (fun t ↦ seriesZeroPad e (y t)) ω := by
  simp only [seriesShiftedSupOn, seriesShiftedSup, signSeriesOn_restrict]

private theorem bounded_native (e : I ↪ ℕ) (a : τ → ℝ) (y : τ → I → ℝ)
    (hbdd : ∀ᵐ ω ∂signFamilyMeasure I,
      BddAbove (Set.range fun t ↦ a t + signSeriesOn e (y t) ω)) :
    ∀ᵐ ω ∂signSeqMeasure,
      BddAbove (Set.range fun t ↦ a t + signSeries (seriesZeroPad e (y t)) ω) := by
  have h := (measurePreserving_restrict_sign e).quasiMeasurePreserving.ae hbdd
  simpa only [signSeriesOn_restrict] using h

private theorem sq_native (e : I ↪ ℕ) (y : τ → I → ℝ) {σ : ℝ}
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    ∀ t, ∑' n, seriesZeroPad e (y t) n ^ 2 ≤ σ ^ 2 := by
  intro t
  rw [tsum_seriesZeroPad_sq]
  exact hyσ t

private theorem integral_native (e : I ↪ ℕ) (f : (I → Bool) → ℝ) (hf : Measurable f) :
    (∫ ω, f ω ∂signFamilyMeasure I) = ∫ ω, f (ω ∘ e) ∂signSeqMeasure := by
  have hp := measurePreserving_restrict_sign e
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]

private theorem measureReal_native (e : I ↪ ℕ) (s : Set (I → Bool)) (hs : MeasurableSet s) :
    (signFamilyMeasure I).real s = signSeqMeasure.real ((fun ω ↦ ω ∘ e) ⁻¹' s) := by
  have hp := measurePreserving_restrict_sign e
  simp only [measureReal_def]
  rw [← hp.map_eq, Measure.map_apply hp.measurable hs]

variable [Countable τ]

/-- Measurability of the countable shifted supremum in the native form of
Bednorz–Latała (2014), Theorem 2.5, p. 1176. -/
theorem measurable_seriesShiftedSupOn (e : I ↪ ℕ) (a : τ → ℝ) (y : τ → I → ℝ) :
    Measurable (seriesShiftedSupOn e a y) :=
  Measurable.iSup fun t ↦ measurable_const.add (measurable_signSeriesOn e (y t))

private theorem mean_native (e : I ↪ ℕ) (a : τ → ℝ) (y : τ → I → ℝ) :
    (∫ ω, seriesShiftedSupOn e a y ω ∂signFamilyMeasure I) =
      ∫ ω, seriesShiftedSup a (fun t ↦ seriesZeroPad e (y t)) ω ∂signSeqMeasure := by
  simpa only [shiftedSupOn_restrict] using
    integral_native e _ (measurable_seriesShiftedSupOn e a y)

variable [Nonempty τ]

/-- Proper integrability of the native shifted supremum, under the countable
family and square-radius hypotheses of Bednorz–Latała (2014), Theorem 2.5, p. 1176.
The same interface covers finite, infinite and empty coordinate sets. -/
theorem integrable_seriesShiftedSupOn (e : I ↪ ℕ) (a : τ → ℝ) (y : τ → I → ℝ)
    (hbdd : ∀ᵐ ω ∂signFamilyMeasure I,
      BddAbove (Set.range fun t ↦ a t + signSeriesOn e (y t) ω))
    {σ : ℝ} (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    Integrable (seriesShiftedSupOn e a y) (signFamilyMeasure I) := by
  apply ((measurePreserving_restrict_sign e).integrable_comp
    (measurable_seriesShiftedSupOn e a y).aestronglyMeasurable).1
  change Integrable (fun ω : ℕ → Bool ↦ seriesShiftedSupOn e a y (ω ∘ e)) signSeqMeasure
  simp_rw [shiftedSupOn_restrict]
  exact integrable_seriesShiftedSup a (fun t ↦ seriesZeroPad e (y t)) (bounded_native e a y hbdd)
    (fun t ↦ (summable_seriesZeroPad_sq e (y t)).2 (hy2 t)) (sq_native e y hyσ)

/-- A native-product Laplace refinement of Bednorz–Latała (2014), Theorem 2.5,
p. 1176: proper exponential integrability and `E exp(λ(S−ES)) ≤ exp(4λ²σ²)`.
The displayed constant is a proved refinement, not a source optimality claim. -/
theorem integral_exp_mul_seriesShiftedSupOn_sub_le (e : I ↪ ℕ) (a : τ → ℝ)
    (y : τ → I → ℝ)
    (hbdd : ∀ᵐ ω ∂signFamilyMeasure I,
      BddAbove (Set.range fun t ↦ a t + signSeriesOn e (y t) ω))
    {σ : ℝ} (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) (l : ℝ) :
    Integrable (fun ω ↦ exp (l * (seriesShiftedSupOn e a y ω -
      ∫ ω', seriesShiftedSupOn e a y ω' ∂signFamilyMeasure I))) (signFamilyMeasure I) ∧
    ∫ ω, exp (l * (seriesShiftedSupOn e a y ω -
      ∫ ω', seriesShiftedSupOn e a y ω' ∂signFamilyMeasure I)) ∂signFamilyMeasure I ≤
      exp (4 * l ^ 2 * σ ^ 2) := by
  have h := integral_exp_mul_seriesShiftedSup_sub_le a (fun t ↦ seriesZeroPad e (y t))
    (bounded_native e a y hbdd) (fun t ↦ (summable_seriesZeroPad_sq e (y t)).2 (hy2 t))
    (sq_native e y hyσ) l
  rw [mean_native]
  let μ := ∫ ω, seriesShiftedSup a (fun t ↦ seriesZeroPad e (y t)) ω ∂signSeqMeasure
  have hm : Measurable (fun ω ↦ exp (l * (seriesShiftedSupOn e a y ω - μ))) :=
    ((measurable_seriesShiftedSupOn e a y).sub measurable_const).const_mul l |>.exp
  constructor
  · apply ((measurePreserving_restrict_sign e).integrable_comp hm.aestronglyMeasurable).1
    change Integrable (fun ω : ℕ → Bool ↦ exp (l * (seriesShiftedSupOn e a y (ω ∘ e) - μ)))
      signSeqMeasure
    simpa only [shiftedSupOn_restrict] using h.1
  · have hi := integral_native e (fun ω ↦ exp (l * (seriesShiftedSupOn e a y ω - μ))) hm
    simp only [shiftedSupOn_restrict] at hi
    exact hi.le.trans h.2

/-- The mean-centred upper tail with constant `16` on the actual native
product space; a refinement of Bednorz–Latała (2014), Theorem 2.5, p. 1176. -/
theorem measureReal_seriesShiftedSupOn_sub_ge_le (e : I ↪ ℕ) (a : τ → ℝ)
    (y : τ → I → ℝ)
    (hbdd : ∀ᵐ ω ∂signFamilyMeasure I,
      BddAbove (Set.range fun t ↦ a t + signSeriesOn e (y t) ω))
    {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    (signFamilyMeasure I).real {ω | u ≤ seriesShiftedSupOn e a y ω -
      ∫ ω', seriesShiftedSupOn e a y ω' ∂signFamilyMeasure I} ≤
      exp (-u ^ 2 / (16 * σ ^ 2)) := by
  rw [mean_native]
  let μ := ∫ ω, seriesShiftedSup a (fun t ↦ seriesZeroPad e (y t)) ω ∂signSeqMeasure
  have hs : MeasurableSet {ω | u ≤ seriesShiftedSupOn e a y ω - μ} :=
    measurableSet_le measurable_const ((measurable_seriesShiftedSupOn e a y).sub measurable_const)
  rw [measureReal_native e _ hs]
  simpa only [Set.preimage_ofPred_eq, shiftedSupOn_restrict] using
    measureReal_seriesShiftedSup_sub_ge_le a (fun t ↦ seriesZeroPad e (y t))
      (bounded_native e a y hbdd) hσ hu
      (fun t ↦ (summable_seriesZeroPad_sq e (y t)).2 (hy2 t)) (sq_native e y hyσ)

/-- The two-sided mean-centred native tail, with constant `16`, refining
Bednorz–Latała (2014), Theorem 2.5, p. 1176. -/
theorem measureReal_abs_seriesShiftedSupOn_sub_ge_le (e : I ↪ ℕ) (a : τ → ℝ)
    (y : τ → I → ℝ)
    (hbdd : ∀ᵐ ω ∂signFamilyMeasure I,
      BddAbove (Set.range fun t ↦ a t + signSeriesOn e (y t) ω))
    {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    (signFamilyMeasure I).real {ω | u ≤ |seriesShiftedSupOn e a y ω -
      ∫ ω', seriesShiftedSupOn e a y ω' ∂signFamilyMeasure I|} ≤
      2 * exp (-u ^ 2 / (16 * σ ^ 2)) := by
  rw [mean_native]
  let μ := ∫ ω, seriesShiftedSup a (fun t ↦ seriesZeroPad e (y t)) ω ∂signSeqMeasure
  have hm : Measurable (fun ω ↦ |seriesShiftedSupOn e a y ω - μ|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      ((measurable_seriesShiftedSupOn e a y).sub (measurable_const (a := μ))).norm
  rw [measureReal_native e _ (measurableSet_le measurable_const hm)]
  simpa only [Set.preimage_ofPred_eq, shiftedSupOn_restrict] using
    measureReal_abs_seriesShiftedSup_sub_ge_le a (fun t ↦ seriesZeroPad e (y t))
      (bounded_native e a y hbdd) hσ hu
      (fun t ↦ (summable_seriesZeroPad_sq e (y t)).2 (hy2 t)) (sq_native e y hyσ)

/-- The mean-centred native lower tail, with constant `16`, refining
Bednorz–Latała (2014), Theorem 2.5, p. 1176. -/
theorem measureReal_seriesShiftedSupOn_sub_le_le (e : I ↪ ℕ) (a : τ → ℝ)
    (y : τ → I → ℝ)
    (hbdd : ∀ᵐ ω ∂signFamilyMeasure I,
      BddAbove (Set.range fun t ↦ a t + signSeriesOn e (y t) ω))
    {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    (signFamilyMeasure I).real {ω | seriesShiftedSupOn e a y ω -
      ∫ ω', seriesShiftedSupOn e a y ω' ∂signFamilyMeasure I ≤ -u} ≤
      exp (-u ^ 2 / (16 * σ ^ 2)) := by
  rw [mean_native]
  let μ := ∫ ω, seriesShiftedSup a (fun t ↦ seriesZeroPad e (y t)) ω ∂signSeqMeasure
  have hs : MeasurableSet {ω | seriesShiftedSupOn e a y ω - μ ≤ -u} :=
    measurableSet_le ((measurable_seriesShiftedSupOn e a y).sub measurable_const) measurable_const
  rw [measureReal_native e _ hs]
  simpa only [Set.preimage_ofPred_eq, shiftedSupOn_restrict] using
    measureReal_seriesShiftedSup_sub_le_le a (fun t ↦ seriesZeroPad e (y t))
      (bounded_native e a y hbdd) hσ hu
      (fun t ↦ (summable_seriesZeroPad_sq e (y t)).2 (hy2 t)) (sq_native e y hyσ)

/-- The paper's median bound on the native product law:
`P(|S−m| ≥ u) ≤ 4 exp(−u²/(16σ²))`. Bednorz–Latała (2014), Theorem 2.5,
p. 1176. The premises are the actual two median half-probabilities. -/
theorem measureReal_abs_seriesShiftedSupOn_sub_median_le (e : I ↪ ℕ) (a : τ → ℝ)
    (y : τ → I → ℝ)
    (hbdd : ∀ᵐ ω ∂signFamilyMeasure I,
      BddAbove (Set.range fun t ↦ a t + signSeriesOn e (y t) ω))
    {σ u m : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2)
    (hm₁ : 1 / 2 ≤ (signFamilyMeasure I).real {ω | m ≤ seriesShiftedSupOn e a y ω})
    (hm₂ : 1 / 2 ≤ (signFamilyMeasure I).real {ω | seriesShiftedSupOn e a y ω ≤ m}) :
    (signFamilyMeasure I).real {ω | u ≤ |seriesShiftedSupOn e a y ω - m|} ≤
      4 * exp (-u ^ 2 / (16 * σ ^ 2)) := by
  have h := measurable_seriesShiftedSupOn e a y
  have hm : Measurable (fun ω ↦ |seriesShiftedSupOn e a y ω - m|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (h.sub (measurable_const (a := m))).norm
  rw [measureReal_native e _ (measurableSet_le measurable_const hm)]
  simp only [Set.preimage_ofPred_eq, shiftedSupOn_restrict]
  apply measureReal_abs_seriesShiftedSup_sub_median_le a (fun t ↦ seriesZeroPad e (y t))
    (bounded_native e a y hbdd) hσ hu
    (fun t ↦ (summable_seriesZeroPad_sq e (y t)).2 (hy2 t)) (sq_native e y hyσ)
  · simpa only [Set.preimage_ofPred_eq, shiftedSupOn_restrict] using
      hm₁.trans_eq (measureReal_native e _ (measurableSet_le measurable_const h))
  · simpa only [Set.preimage_ofPred_eq, shiftedSupOn_restrict] using
      hm₂.trans_eq (measureReal_native e _ (measurableSet_le h measurable_const))

/-- A quantitative mean–median consequence on the native product law,
`|m−ES| ≤ sqrt(16σ² log 2)`, following the universal-constant mean–median
statement in Bednorz–Latała (2014), Theorem 2.5, p. 1176. No optimality is claimed. -/
theorem abs_median_sub_integral_seriesShiftedSupOn_le (e : I ↪ ℕ) (a : τ → ℝ)
    (y : τ → I → ℝ)
    (hbdd : ∀ᵐ ω ∂signFamilyMeasure I,
      BddAbove (Set.range fun t ↦ a t + signSeriesOn e (y t) ω))
    {σ m : ℝ} (hσ : 0 < σ) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2)
    (hm₁ : 1 / 2 ≤ (signFamilyMeasure I).real {ω | m ≤ seriesShiftedSupOn e a y ω})
    (hm₂ : 1 / 2 ≤ (signFamilyMeasure I).real {ω | seriesShiftedSupOn e a y ω ≤ m}) :
    |m - ∫ ω, seriesShiftedSupOn e a y ω ∂signFamilyMeasure I| ≤
      √(16 * σ ^ 2 * Real.log 2) := by
  have h := measurable_seriesShiftedSupOn e a y
  rw [mean_native]
  apply abs_median_sub_integral_seriesShiftedSup_le a (fun t ↦ seriesZeroPad e (y t))
    (bounded_native e a y hbdd) hσ
    (fun t ↦ (summable_seriesZeroPad_sq e (y t)).2 (hy2 t)) (sq_native e y hyσ)
  · simpa only [Set.preimage_ofPred_eq, shiftedSupOn_restrict] using
      hm₁.trans_eq (measureReal_native e _ (measurableSet_le measurable_const h))
  · simpa only [Set.preimage_ofPred_eq, shiftedSupOn_restrict] using
      hm₂.trans_eq (measureReal_native e _ (measurableSet_le h measurable_const))

end EmpiricalProcess.BednorzLatala
