/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Prohorov
import EmpiricalProcess.Weak.ProductMeasurability

/-!
# Weak convergence in product spaces through products of functions

van der Vaart and Wellner (2023), Corollary 1.4.5 and Example 1.4.6 (p. 31).

## Main declarations

* **Corollary 1.4.5**: `weakConv_prod_of_tendsto_mul`: if `E* f(Xα) g(Yα) → ∫ f(x) g(y) dL` for
  all bounded continuous `f`, `g` and a tight Borel probability measure `L` on `D × E`, then
  `(Xα, Yα) ⇝ L`.
* **Example 1.4.6** (asymptotic independence): `weakConv_prod_of_asymptoticallyIndependent`.

For Borel measurable maps, the Lipschitz form of Corollary 1.4.5 (bounded Lipschitz `f`, `g`)
is `weakConv_prod_of_tendsto_integral_mul_lipschitz` in `Weak.ConditionalHoeffding`; the
restriction to bounded continuous `f`, `g` noted below is thus lifted for measurable maps.

## Deviations from the book

* **These results are weaker than the book's.** The book assumes only that `L` (in 1.4.6, `L₁`
  and `L₂`) is separable, on possibly incomplete `D`, `E`, and needs the convergence only for
  nonnegative Lipschitz `f`, `g`. Here `L` is assumed tight and the convergence is assumed for
  all bounded continuous `f`, `g` (the form in which Lemma 1.4.2 is available,
  `ext_of_integral_mul_bcf`); both hypotheses are stronger. Closing the gap needs a Lipschitz
  form of Lemma 1.4.2 and the passage to the completion of `D` and `E` (where separable limits
  are tight), neither of which is formalized. For Borel measurable maps the restriction to
  bounded continuous `f`, `g` is lifted by `weakConv_prod_of_tendsto_integral_mul_lipschitz`
  (`Weak.ConditionalHoeffding`); for arbitrary maps it remains. For complete `D`, `E`, Example
  1.4.6 with separable limits is `weakConv_prod_of_asymptoticallyIndependent_of_isSeparable`
  (`Weak.SeparableLimits`, through Ulam's theorem).
* `D × E` carries Mathlib's product σ-field, assumed Borel (`[BorelSpace (D × E)]`). This holds
  when one factor is separable (Mathlib's `Prod.borelSpace` under `SecondCountableTopologyEither`;
  Lemma 1.4.1 is the case of two separable factors); in a nonseparable product the two σ-fields
  can differ.
* The limit `L` is a probability measure (`[IsProbabilityMeasure L]`) where the book says "Borel
  measure": taking `f = g = 1` in the hypothesis forces total mass `1`.
* The proof is the book's: the joint maps are asymptotically tight (Lemma 1.4.3) and
  asymptotically measurable (Lemma 1.4.4, `AsymptoticallyMeasurable.prod`), hence relatively
  compact (Theorem 1.3.9), and every limit point is identified by Lemma 1.4.2
  (`weakConv_of_forall_ultrafilter_eq`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {D E : Type*} [MetricSpace D]
  [MeasurableSpace D] [BorelSpace D] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [BorelSpace (D × E)] {X : ∀ i, Ω i → D} {Y : ∀ i, Ω i → E}

/-- **Corollary 1.4.5** (p. 31): if `E* f(Xα) g(Yα) → ∫ f(x) g(y) dL(x, y)` for all bounded
continuous `f` and `g`, with `L` a tight Borel probability measure on `D × E`, then
`(Xα, Yα) ⇝ L`. (`[IsProbabilityMeasure L]` replaces "Borel measure": `f = g = 1` forces mass
`1`.) -/
theorem weakConv_prod_of_tendsto_mul {L : Measure (D × E)} [IsProbabilityMeasure L]
    (hL : ∀ ε : ℝ, 0 < ε → ∃ K : Set (D × E), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (h : ∀ (f : D →ᵇ ℝ) (g : E →ᵇ ℝ), Tendsto (fun i => outerExp (μ i) fun ω =>
      f (X i ω) * g (Y i ω)) l (𝓝 (∫ p, f p.1 * g p.2 ∂L))) :
    WeakConv μ (fun i ω => (X i ω, Y i ω)) l L := by
  have hX : WeakConv μ X l (L.map Prod.fst) := fun f => by
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    simpa using h f 1
  have hY : WeakConv μ Y l (L.map Prod.snd) := fun g => by
    rw [integral_map measurable_snd.aemeasurable g.continuous.aestronglyMeasurable]
    simpa using h 1 g
  have hXt := hX.asymptoticallyTight_of_isTight (isTight_map_of_continuous hL continuous_fst)
  have hYt := hY.asymptoticallyTight_of_isTight (isTight_map_of_continuous hL continuous_snd)
  refine weakConv_of_forall_ultrafilter_eq (asymptoticallyTight_prod_iff.1 ⟨hXt, hYt⟩)
    (AsymptoticallyMeasurable.prod hXt hYt hX.asymptoticallyMeasurable
      hY.asymptoticallyMeasurable)
    fun U hU ν hν _ hc => ?_
  refine ext_of_integral_mul_bcf fun f g => ?_
  exact tendsto_nhds_unique (hc (bcfTensor f g)) ((h f g).mono_left hU)

omit [BorelSpace D] [BorelSpace E] [BorelSpace (D × E)] in
/-- The product of two tight Borel probability measures is tight. -/
theorem isTight_prod {L₁ : Measure D} {L₂ : Measure E} [IsProbabilityMeasure L₁]
    [IsProbabilityMeasure L₂]
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L₁ K)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L₂ K) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set (D × E), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ L₁.prod L₂ K := by
  intro ε hε
  obtain ⟨K₁, hK₁, hL₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂, hL₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, ?_⟩
  rw [Measure.prod_prod]
  rcases le_or_gt 1 ε with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]
    exact zero_le
  calc ENNReal.ofReal (1 - ε) ≤ ENNReal.ofReal ((1 - ε / 2) * (1 - ε / 2)) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
    _ = ENNReal.ofReal (1 - ε / 2) * ENNReal.ofReal (1 - ε / 2) :=
        ENNReal.ofReal_mul (by linarith)
    _ ≤ L₁ K₁ * L₂ K₂ := mul_le_mul' hL₁ hL₂

/-- **Example 1.4.6** (asymptotic independence, p. 31): if `Xα ⇝ L₁` and `Yα ⇝ L₂` with tight
limits and `E* f(Xα) g(Yα) − E* f(Xα) E* g(Yα) → 0` for all bounded continuous `f` and `g`,
then `(Xα, Yα) ⇝ L₁ × L₂`. -/
theorem weakConv_prod_of_asymptoticallyIndependent {L₁ : Measure D}
    {L₂ : Measure E} [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂]
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L₁ K)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L₂ K)
    (hX : WeakConv μ X l L₁) (hY : WeakConv μ Y l L₂)
    (hind : ∀ (f : D →ᵇ ℝ) (g : E →ᵇ ℝ), Tendsto (fun i => (outerExp (μ i) fun ω =>
      f (X i ω) * g (Y i ω)) - (outerExp (μ i) fun ω => f (X i ω)) *
        outerExp (μ i) fun ω => g (Y i ω)) l (𝓝 0)) :
    WeakConv μ (fun i ω => (X i ω, Y i ω)) l (L₁.prod L₂) := by
  refine weakConv_prod_of_tendsto_mul (isTight_prod h₁ h₂) fun f g => ?_
  rw [integral_prod_mul (f := fun x => f x) (g := fun y => g y)]
  have := (hind f g).add ((hX f).mul (hY g))
  rw [zero_add] at this
  exact this.congr fun i => by ring

end EmpiricalProcess
