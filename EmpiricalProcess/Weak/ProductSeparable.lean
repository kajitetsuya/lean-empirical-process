/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ProductLipschitz

/-!
# Corollary 1.4.5 with a separable limit on complete spaces

van der Vaart and Wellner (2023), Corollary 1.4.5 (p. 31), assumes the limit `L` on `D × E` only
**separable**. The library's versions (`weakConv_prod_of_tendsto_mul`,
`weakConv_prod_of_tendsto_mul_lipschitz`) assume `L` tight. When `D` and `E` are complete, so is
`D × E`, and a separable Borel probability measure on it is tight by Ulam's theorem
(`isTight_of_isSeparable`). This file states Corollary 1.4.5 with the book's hypothesis on `L`
for complete `D`, `E`, in both the bounded continuous and the book's (bounded, nonnegative,
Lipschitz) form.

A Borel probability measure `L` is *separable* if `L(Sᶜ) = 0` for a separable set `S` (outer
measure; `S` need not be measurable).

## Main declarations

* `weakConv_prod_of_tendsto_mul_lipschitz_of_isSeparable`: **Corollary 1.4.5** in the book's
  form for complete `D`, `E` (arbitrary maps, separable `L`, nonnegative Lipschitz `f`, `g`).
* `weakConv_prod_of_tendsto_mul_of_isSeparable`: the same with bounded continuous `f`, `g`.

## Deviations

* `D` and `E` are assumed complete. The book reduces to the completions of `D` and `E`; that
  reduction is not formalized here, so for incomplete spaces the tight-limit versions apply.
* `D × E` carries the product σ-field, assumed Borel, and `L` is a probability measure, as in
  the underlying tight-limit theorems.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped BoundedContinuousFunction

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {D E : Type*} [MetricSpace D]
  [MeasurableSpace D] [BorelSpace D] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [BorelSpace (D × E)] [CompleteSpace D] [CompleteSpace E] {X : ∀ i, Ω i → D}
  {Y : ∀ i, Ω i → E}

/-- **Corollary 1.4.5** (p. 31) in the book's form for complete `D`, `E`: if
`E* f(Xα) g(Yα) → ∫ f(x) g(y) dL(x, y)` for all bounded, nonnegative, Lipschitz `f` and `g`, with
`L` a separable Borel probability measure on `D × E`, then `(Xα, Yα) ⇝ L`. -/
theorem weakConv_prod_of_tendsto_mul_lipschitz_of_isSeparable {L : Measure (D × E)}
    [IsProbabilityMeasure L] {S : Set (D × E)} (hS : TopologicalSpace.IsSeparable S)
    (hLS : L Sᶜ = 0)
    (h : ∀ (f : D →ᵇ ℝ) (g : E →ᵇ ℝ), (∃ K, LipschitzWith K f) → (∃ K, LipschitzWith K g) →
      (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      Tendsto (fun i => outerExp (μ i) fun ω => f (X i ω) * g (Y i ω)) l
        (𝓝 (∫ p, f p.1 * g p.2 ∂L))) :
    WeakConv μ (fun i ω => (X i ω, Y i ω)) l L :=
  weakConv_prod_of_tendsto_mul_lipschitz (isTight_of_isSeparable L hS hLS) h

/-- **Corollary 1.4.5** (p. 31) with bounded continuous `f`, `g`, for complete `D`, `E` and a
separable limit `L`. -/
theorem weakConv_prod_of_tendsto_mul_of_isSeparable {L : Measure (D × E)}
    [IsProbabilityMeasure L] {S : Set (D × E)} (hS : TopologicalSpace.IsSeparable S)
    (hLS : L Sᶜ = 0)
    (h : ∀ (f : D →ᵇ ℝ) (g : E →ᵇ ℝ), Tendsto (fun i => outerExp (μ i) fun ω =>
      f (X i ω) * g (Y i ω)) l (𝓝 (∫ p, f p.1 * g p.2 ∂L))) :
    WeakConv μ (fun i ω => (X i ω, Y i ω)) l L :=
  weakConv_prod_of_tendsto_mul (isTight_of_isSeparable L hS hLS) h

end EmpiricalProcess
