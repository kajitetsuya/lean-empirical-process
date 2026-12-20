/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.Real
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Weak convergence of arbitrary maps

van der Vaart and Wellner (2023), §1.3. A net of arbitrary (not necessarily measurable) maps
`Xα : Ωα → D` into a topological space converges weakly to a Borel measure `L` if
`E*f(Xα) → ∫ f dL` for every `f ∈ C_b(D)` (Definition 1.3.3, p. 16). Nets are indexed by a
filter `l` on an index type `ι`, as in Mathlib's `TendstoInDistribution`; sequences are
`l = atTop` on `ℕ`.

## Main declarations

* `WeakConv μ X l L` (Definition 1.3.3); `AsymptoticallyMeasurable` and `AsymptoticallyTight`
  (Definition 1.3.7, p. 20).
* `WeakConv.asymptoticallyMeasurable` (Lemma 1.3.8 (i)).
* `WeakConv.unique`: weak limits are unique (Lemma 1.3.12 (i), p. 23).
* `WeakConv.map`: the continuous mapping theorem for continuous maps (Theorem 1.3.6, p. 19, for
  `g` continuous everywhere).
* `weakConv_iff_tendstoInDistribution`: for measurable maps, weak convergence is Mathlib's
  convergence in distribution (p. 17).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {D : Type*}
  [TopologicalSpace D] [MeasurableSpace D]

/-- **Weak convergence** (Definition 1.3.3, p. 16): `Xα ⇝ L` if `E*f(Xα) → ∫ f dL` for every
bounded continuous `f`. This is the book's definition when `D` carries its Borel σ-field and
the `μ i` are probability measures; neither is a hypothesis of the definition, and the theorems
below assume what they need (`BorelSpace`, `OpensMeasurableSpace`). -/
def WeakConv (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → D) (l : Filter ι) (L : Measure D) :
    Prop :=
  ∀ f : D →ᵇ ℝ, Tendsto (fun i => outerExp (μ i) fun ω => f (X i ω)) l (𝓝 (∫ x, f x ∂L))

/-- **Asymptotic measurability** (Definition 1.3.7, p. 20): `E*f(Xα) − E_*f(Xα) → 0` for every
bounded continuous `f`. -/
def AsymptoticallyMeasurable (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → D) (l : Filter ι) :
    Prop :=
  ∀ f : D →ᵇ ℝ, Tendsto (fun i => outerExp (μ i) (fun ω => f (X i ω)) -
    innerExp (μ i) fun ω => f (X i ω)) l (𝓝 0)

/-- **Asymptotic tightness** (Definition 1.3.7, p. 20): for every `ε > 0` there is a compact `K`
with `liminf P_*(Xα ∈ K^δ) ≥ 1 − ε` for every `δ > 0`, written through outer probabilities of
the complements: `limsup P*(Xα ∉ K^δ) ≤ ε`. The two forms agree for probability measures,
since `P_*(A) = 1 − P*(Aᶜ)` (p. 6); `Metric.thickening δ K` is the open enlargement `K^δ`. -/
def AsymptoticallyTight {E : Type*} [PseudoMetricSpace E] (μ : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E) (l : Filter ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ δ : ℝ, 0 < δ →
    limsup (fun i => μ i {ω | X i ω ∉ Metric.thickening δ K}) l ≤ ENNReal.ofReal ε

variable {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω i → D}
  {l : Filter ι} {L : Measure D}

theorem innerExp_comp_neg (f : D →ᵇ ℝ) (i : ι) :
    innerExp (μ i) (fun ω => f (X i ω)) = -outerExp (μ i) fun ω => (-f) (X i ω) := by
  simp [innerExp]

/-- **Lemma 1.3.8 (i)** (p. 20): a weakly convergent net is asymptotically measurable. -/
theorem WeakConv.asymptoticallyMeasurable (h : WeakConv μ X l L) :
    AsymptoticallyMeasurable μ X l := by
  intro f
  have h1 := h f
  have h2 := h (-f)
  simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg] at h2
  have : Tendsto (fun i => outerExp (μ i) (fun ω => f (X i ω)) -
      innerExp (μ i) fun ω => f (X i ω)) l (𝓝 ((∫ x, f x ∂L) - ∫ x, f x ∂L)) := by
    refine h1.sub ?_
    have := h2.neg
    simp only [neg_neg] at this
    refine this.congr fun i => ?_
    simp [innerExp]
  simpa using this

/-- **Weak limits are unique** (Lemma 1.3.12 (i), p. 23), for finite Borel limits on a space
with closed sets approximable from outside (for instance a pseudo-metrizable space). -/
theorem WeakConv.unique [HasOuterApproxClosed D] [BorelSpace D] [l.NeBot] {L₁ L₂ : Measure D}
    [IsFiniteMeasure L₁] [IsFiniteMeasure L₂] (h₁ : WeakConv μ X l L₁) (h₂ : WeakConv μ X l L₂) :
    L₁ = L₂ :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => tendsto_nhds_unique (h₁ f) (h₂ f)

/-- **The continuous mapping theorem** for a continuous `g` (Theorem 1.3.6, p. 19, with `g`
continuous everywhere): `Xα ⇝ L` implies `g(Xα) ⇝ L ∘ g⁻¹`. -/
theorem WeakConv.map {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [BorelSpace D] (h : WeakConv μ X l L) {g : D → E} (hg : Continuous g) :
    WeakConv μ (fun i ω => g (X i ω)) l (L.map g) := by
  intro f
  rw [integral_map hg.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact h (f.compContinuous ⟨g, hg⟩)

/-- **For measurable maps, weak convergence is convergence in distribution** (p. 17): if each
`Xα` is measurable, `Xα ⇝ P' ∘ Z⁻¹` iff `Xα → Z` in distribution. -/
theorem weakConv_iff_tendstoInDistribution [OpensMeasurableSpace D] (hX : ∀ i, Measurable (X i))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → D}
    (hZ : Measurable Z) :
    WeakConv μ X l (μ'.map Z) ↔ TendstoInDistribution X l Z μ μ' := by
  have hint : ∀ (f : D →ᵇ ℝ) i,
      outerExp (μ i) (fun ω => f (X i ω)) = ∫ x, f x ∂((μ i).map (X i)) := fun f i => by
    rw [outerExp_eq_integral (isBoundedMap_comp f (X i)) (f.continuous.measurable.comp (hX i)),
      integral_map (hX i).aemeasurable f.continuous.aestronglyMeasurable]
  constructor
  · intro h
    refine ⟨fun i => (hX i).aemeasurable, hZ.aemeasurable, ?_⟩
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    simpa only [Measure.coe_toProbabilityMeasure, hint] using h f
  · intro h f
    have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h.tendsto f
    simpa only [Measure.coe_toProbabilityMeasure, hint] using this

end EmpiricalProcess
