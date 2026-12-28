/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.MeansSigned

/-!
# Dominated weak convergence of outer means

van der Vaart and Wellner (2023), Example 1.11.6, p. 68, second assertion: if `Xα ⇝ X` in `ℝ`
and `|Xα| ≤ Z` for every `α` and some `Z` with `E* Z < ∞`, then `E* Xα → E X`.

The first assertion of Example 1.11.6 (domination by an asymptotically uniformly integrable
net) is `unifIntegrable_of_abs_le` in `EmpiricalProcess.Weak.ExtendedContinuousMapping`. Here a
single dominating map `Z` with finite outer expectation is shown to be (asymptotically) uniformly
integrable, `tendsto_outerLIntegral_tail_zero`, by passing to its measurable cover; the
convergence of means then follows from Theorem 1.11.3 (i) for signed maps,
`tendsto_erealOuterExp_of_unifIntegrable` in `EmpiricalProcess.Weak.MeansSigned`, with the
book's extended-real outer expectation `E*` of a signed map (`erealOuterExp`).

## Main declarations

* `tendsto_outerLIntegral_tail_zero`: `E* |Z| 1{|Z| > M} → 0` as `M → ∞` when `E* |Z| < ∞`.
* `tendsto_erealOuterExp_of_abs_le`: Example 1.11.6, second assertion.

## Conventions

All `Xα` are defined on one probability space `(Ω, μ)`, on which `Z` lives, as the single
dominating map `Z` requires.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Uniform integrability of one map with finite outer expectation** (used for Example
1.11.6, p. 68): if `E* |Z| < ∞`, then `E* |Z| 1{|Z| > M} → 0` as `M → ∞`. The map `Z` need not
be measurable. -/
theorem tendsto_outerLIntegral_tail_zero {Z : Ω → ℝ}
    (hZ : outerLIntegral μ (fun ω => ENNReal.ofReal |Z ω|) ≠ ∞) :
    Tendsto (fun M : ℝ => outerLIntegral μ fun ω =>
      {ω' | M < |Z ω'|}.indicator (fun ω' => ENNReal.ofReal |Z ω'|) ω) atTop (𝓝 0) := by
  set U := measurableCover μ (fun ω => ENNReal.ofReal |Z ω|) with hU
  have hUm : Measurable U := measurable_measurableCover _ _
  have hUfin : ∫⁻ ω, U ω ∂μ ≠ ∞ := by
    rwa [hU, ← outerLIntegral_eq_lintegral_measurableCover]
  have hlim : Tendsto (fun M : ℝ => ∫⁻ ω, {ω' | ENNReal.ofReal M < U ω'}.indicator U ω ∂μ)
      atTop (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (F := fun (M : ℝ) ω => {ω' | ENNReal.ofReal M < U ω'}.indicator U ω) (f := fun _ => 0) U
      (Eventually.of_forall fun M => hUm.indicator (measurableSet_lt measurable_const hUm))
      (Eventually.of_forall fun M => Eventually.of_forall fun ω => indicator_le_self _ _ ω)
      hUfin ?_
    · simpa only [lintegral_zero] using h
    filter_upwards [ae_lt_top hUm hUfin] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (U ω).toReal] with M hM
    rw [indicator_of_notMem]
    simp only [mem_ofPred_eq, not_lt]
    calc U ω = ENNReal.ofReal (U ω).toReal := (ENNReal.ofReal_toReal hω.ne).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hM
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 0] with M hM
  refine (outerLIntegral_mono fun ω => ?_).trans_eq (outerLIntegral_of_measurable
    (hUm.indicator (measurableSet_lt measurable_const hUm)))
  by_cases hω : M < |Z ω|
  · have hle := le_measurableCover μ (fun ω => ENNReal.ofReal |Z ω|) ω
    rw [indicator_of_mem (show ω ∈ {ω' | M < |Z ω'|} from hω),
      indicator_of_mem (show ω ∈ {ω' | ENNReal.ofReal M < U ω'} from
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hM.trans_lt hω)).2 hω) hle)]
    exact hle
  · rw [indicator_of_notMem (show ω ∉ {ω' | M < |Z ω'|} from hω)]
    exact zero_le

end Tail

section Dominated

variable {ι : Type*} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {l : Filter ι}

/-- **Example 1.11.6** (p. 68), second assertion (dominated weak convergence): if `Xα ⇝ L` in
`ℝ` and `|Xα| ≤ Z` for every `α`, with `E* Z < ∞`, then `E* Xα → ∫ x dL(x)`, with the
extended-real outer expectation of the signed maps `Xα`. Neither `Xα` nor `Z` need be
measurable. The hypotheses force `L` to be integrable (`lintegral_lt_top_of_unifIntegrable`), so
the limit is the genuine mean of `L`. -/
theorem tendsto_erealOuterExp_of_abs_le {X : ι → Ω → ℝ} {L : Measure ℝ} [IsProbabilityMeasure L]
    {Z : Ω → ℝ} (hX : WeakConv (fun _ : ι => μ) X l L) (hXZ : ∀ i ω, |X i ω| ≤ Z ω)
    (hZ : outerLIntegral μ (fun ω => ENNReal.ofReal (Z ω)) ≠ ∞) :
    Tendsto (fun i => erealOuterExp μ fun ω => (X i ω : EReal)) l
      (𝓝 ((∫ x, x ∂L : ℝ) : EReal)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  obtain ⟨i0⟩ := nonempty_of_neBot l
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => (abs_nonneg _).trans (hXZ i0 ω)
  have hZ' : outerLIntegral μ (fun ω => ENNReal.ofReal |Z ω|) ≠ ∞ := by
    simpa only [abs_of_nonneg (hZ0 _)] using hZ
  have hUI := unifIntegrable_of_abs_le (μ := fun _ : ι => μ) (l := l) (G := fun _ => Z) hXZ
    (by simpa only [limsup_const] using tendsto_outerLIntegral_tail_zero hZ')
  have hXm : WeakConv (fun _ : ι => μ) X l (L.map id) := by rwa [Measure.map_id]
  have h := tendsto_erealOuterExp_of_unifIntegrable (f := fun x : ℝ => x) (D0 := univ)
    (fun x _ => continuousAt_id) measurable_id (fun _ => mem_univ _) hXm hUI
  simpa only [id] using h

end Dominated

end EmpiricalProcess
