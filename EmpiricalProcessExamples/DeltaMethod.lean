/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess

/-!
# Example: the directional delta method for the positive part

The positive part `φ(x) = max(x, 0)` on `ℝ` has a kink at `θ₀ = 0` and is not differentiable
there (`not_hadamardDiff_max_zero`), so the classical delta method (van der Vaart and Wellner
(2023), Theorem 3.10.4) does not apply. It is Hadamard directionally differentiable at `0` with the
nonlinear derivative `φ'(h) = max(h, 0)` (`hadamardDirDiff_posPart`). The directional delta method
of Fang and Santos (2019), Theorem 2.1, p. 384, then gives `r_n max(θ̂_n, 0) ⇝ max(G, 0)` whenever
`r_n θ̂_n ⇝ G` and `r_n → ∞` (`weakConv_posPart`). With the central limit theorem, the sample mean
of an i.i.d. sample with mean `0` and variance `v` satisfies `√n max(X̄_n, 0) ⇝ max(Z, 0)`,
`Z ∼ N(0, v)` (`weakConv_sqrt_mul_posPart_sampleMean`).

This is the simplest kink, chosen to show how the theorem is applied. At `θ₀ = 0` the positive
part is positively homogeneous, so here the conclusion also follows from the continuous mapping
theorem; at a map without that property the directional delta method is needed.

The library theorem applied is `HadamardDirDiff.deltaMethod_dugundji_of_isClosed`; its hypotheses
are discharged as follows.

* Directional differentiability at `θ₀ = 0` tangentially to `D₀ = ℝ`: `hadamardDirDiff_posPart`.
* `D₀` closed, `L(D₀ᶜ) = 0`, and `θ̂_n ∈ D_φ = ℝ`: trivial, since `D₀ = D_φ = univ`.
* `r_n → ∞` and `r_n (θ̂_n − θ₀) ⇝ L`: the hypotheses of `weakConv_posPart`.
* Tightness of `L`: `L` is a probability measure, being a weak limit, and every probability
  measure on `ℝ` is inner regular (`exists_isCompact_ofReal_one_sub_le`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open EmpiricalProcess

namespace EmpiricalProcessExamples.DeltaMethod

/-- `x ↦ max(x, 0)` is Hadamard directionally differentiable at `0`, tangentially to `ℝ`, with
derivative `h ↦ max(h, 0)` (Fang and Santos (2019), Example 2.1, p. 381, with the derivative (12),
p. 384). -/
theorem hadamardDirDiff_posPart :
    HadamardDirDiff (fun x : ℝ => max x 0) univ 0 univ (fun h => max h 0) := by
  have e : maxZeroDeriv 0 = fun h => max h 0 := by
    funext h
    simp [maxZeroDeriv]
  exact e ▸ hadamardDirDiff_max_zero 0

/-- Every probability measure on `ℝ` is tight, in the form used by the library's delta method:
for every `ε > 0` there is a compact `K` with `1 − ε ≤ L(K)`. -/
theorem exists_isCompact_ofReal_one_sub_le (L : Measure ℝ) [IsProbabilityMeasure L] :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set ℝ, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K := by
  intro ε hε
  obtain ⟨K, -, hK, hLK⟩ := MeasurableSet.univ.exists_isCompact_lt_add (μ := L)
    (measure_ne_top L univ) (ENNReal.ofReal_pos.2 hε).ne'
  refine ⟨K, hK, ?_⟩
  rw [measure_univ] at hLK
  rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
  exact tsub_le_iff_right.2 hLK.le

/-- **The delta method for the positive part at the kink.** If `r_n → ∞` and
`r_n θ̂_n ⇝ L` (weak convergence in the sense of Hoffmann-Jørgensen, for arbitrary maps
`θ̂_n : Ω_n → ℝ`), then `r_n max(θ̂_n, 0) ⇝ L ∘ φ'⁻¹`, the law of `max(G, 0)` for `G ∼ L`.
This is Fang and Santos (2019), Theorem 2.1, p. 384, at `θ₀ = 0`, where
`r_n (θ̂_n − θ₀) = r_n θ̂_n` and `r_n (φ(θ̂_n) − φ(θ₀)) = r_n max(θ̂_n, 0)`. -/
theorem weakConv_posPart {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {θh : ∀ n, Ω n → ℝ} {L : Measure ℝ}
    (hconv : WeakConv μ (fun n ω => r n * θh n ω) atTop L) :
    WeakConv μ (fun n ω => r n * max (θh n ω) 0) atTop (L.map fun h => max h 0) := by
  have := hconv.isProbabilityMeasure
  have hconv' : WeakConv μ (fun n ω => r n • (θh n ω - 0)) atTop L := by
    simpa only [sub_zero, smul_eq_mul] using hconv
  obtain ⟨_, -, -, -, -, h⟩ := hadamardDirDiff_posPart.deltaMethod_dugundji_of_isClosed
    isClosed_univ hr (fun _ _ => mem_univ _) hconv' (exists_isCompact_ofReal_one_sub_le L)
    (by simp)
  simpa only [max_self, sub_zero, smul_eq_mul] using h

/-- **The positive part of a sample mean at the kink.** Let `X₀, X₁, …` be i.i.d. real random
variables with mean `0` and variance `v`, and `X̄_n = n⁻¹ ∑_{k<n} X_k` (with `X̄_0 = 0`). Then
`√n max(X̄_n, 0) ⇝ max(Z, 0)` with `Z ∼ N(0, v)`. The central limit theorem gives
`√n X̄_n ⇝ N(0, v)`, and `weakConv_posPart` does the rest. -/
theorem weakConv_sqrt_mul_posPart_sampleMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hXm : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX2 : MemLp (X 0) 2 P) (hmean : ∫ x, X 0 x ∂P = 0) {v : ℝ≥0} (hvar : Var[X 0; P] = v) :
    WeakConv (fun _ : ℕ => P)
      (fun n ω => Real.sqrt n * max ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω) 0) atTop
      ((gaussianReal 0 v).map fun h => max h 0) := by
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (Y := id)
    (P' := gaussianReal 0 Var[X 0; P].toNNReal) HasLaw.id hX2 hindep hident
  have hmeas : ∀ n : ℕ, Measurable fun ω =>
      (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * ∫ x, X 0 x ∂P) := fun n =>
    ((Finset.measurable_sum _ fun k _ => hXm k).sub_const _).const_mul _
  have hw := (weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => P) hmeas
    measurable_id).2 hclt
  rw [Measure.map_id, hvar, Real.toNNReal_coe] at hw
  have key : ∀ x : ℝ, 0 ≤ x → Real.sqrt x * x⁻¹ = (Real.sqrt x)⁻¹ := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hpos
    · simp
    · have h : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      have e : x⁻¹ = (Real.sqrt x * Real.sqrt x)⁻¹ := by rw [Real.mul_self_sqrt hx]
      rw [e, mul_inv, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  have heq : (fun (n : ℕ) (ω : Ω) =>
      Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω)) =
      fun (n : ℕ) (ω : Ω) =>
        (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * ∫ x, X 0 x ∂P) := by
    funext n ω
    rw [hmean, mul_zero, sub_zero, ← mul_assoc, key _ (Nat.cast_nonneg n)]
  have hconv : WeakConv (fun _ : ℕ => P)
      (fun n ω => Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω)) atTop
      (gaussianReal 0 v) := by
    rw [heq]
    exact hw
  exact weakConv_posPart (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hconv

end EmpiricalProcessExamples.DeltaMethod
