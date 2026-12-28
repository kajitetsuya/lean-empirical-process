/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.BallHilbertCriteria

/-!
# The Cramér–Wold device for nets of arbitrary maps

van der Vaart and Wellner (2023), Example 1.3.5, remark after characterization (ix) (p. 19):
"weak convergence of vectors in `ℝ^k` is equivalent to weak convergence of all linear
combinations in `ℝ`", the Cramér–Wold device; it is used again on p. 25 to reduce weak
convergence of marginals `(g₁(Xα), …, g_k(Xα))` to that of `∑ tᵢ gᵢ(Xα)`.

Here `ℝ^k` is any finite-dimensional real inner product space `H` (for example
`EuclideanSpace ℝ (Fin k)`, where `⟪x, t⟫ = ∑ tᵢ xᵢ`), and the maps `Xα` are arbitrary (not
necessarily measurable), in the library's Hoffmann-Jørgensen sense of weak convergence. The
proof specializes Theorem 1.8.4 (`weakConv_iff_asymptoticallyFiniteDim_inner`): in finite
dimensions every net is asymptotically finite-dimensional (take `V = H`), and every Borel
probability measure is tight. The book derives the device from characteristic functions
(characterization (ix), stated for measurable sequences); the statement here is the book's, for
nets of arbitrary maps as used on p. 25.

## Main declarations

* `asymptoticallyFiniteDim_of_finiteDimensional`: every net in a finite-dimensional space is
  asymptotically finite-dimensional.
* `weakConv_iff_forall_inner`: the Cramér–Wold device.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι}

/-- Every net in a finite-dimensional real normed space is asymptotically finite-dimensional:
take `V` the whole space. -/
theorem asymptoticallyFiniteDim_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (X : ∀ i, Ω i → E) :
    AsymptoticallyFiniteDim μ X l := by
  intro ε δ hε hδ
  refine ⟨⊤, inferInstance, ?_⟩
  have h0 : ∀ i, {ω | δ < infDist (X i ω) ((⊤ : Submodule ℝ E) : Set E)} = ∅ := fun i => by
    ext ω
    simp only [Submodule.top_coe, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    rw [infDist_zero_of_mem (mem_univ _)]
    exact hδ.le
  simp only [h0, measure_empty]
  exact (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => zero_le)).trans
    zero_le

variable [∀ i, IsProbabilityMeasure (μ i)] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
  {X : ∀ i, Ω i → H}

/-- **The Cramér–Wold device** (Example 1.3.5, p. 19): a net of arbitrary maps into a
finite-dimensional real inner product space converges weakly to a Borel probability measure `L`
if and only if `⟪Xα, t⟫ ⇝ ⟪X, t⟫` for every `t`, the limit of `⟪Xα, t⟫` being the image of `L`
under `x ↦ ⟪x, t⟫`. -/
theorem weakConv_iff_forall_inner {L : Measure H} [IsProbabilityMeasure L] :
    WeakConv μ X l L ↔
      ∀ t : H, WeakConv μ (fun i ω => ⟪X i ω, t⟫) l (L.map fun x => ⟪x, t⟫) := by
  rcases l.eq_or_neBot with rfl | _
  · exact ⟨fun _ _ _ => tendsto_bot, fun _ _ => tendsto_bot⟩
  rw [weakConv_iff_asymptoticallyFiniteDim_inner (isTight_of_polishSpace L)]
  exact ⟨fun h => h.2, fun h => ⟨asymptoticallyFiniteDim_of_finiteDimensional X, h⟩⟩

end EmpiricalProcess
