/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess

/-!
# Independent sequences

An independent sequence is absolutely regular with the smallest possible coefficients: `1` at lag `0` and `0` at every
later lag (`isAbsolutelyRegular_of_iIndepFun`). So the theorems for absolutely regular sequences contain the case of independent and identically distributed
variables. The uniform confidence band from the moving block bootstrap applies as soon as the distribution function takes a
value strictly between `0` and `1` (`tendsto_measure_not_forall_moving_Iic_iid`), and so does the bootstrap test for a break in
the distribution (`tendsto_measure_upperQuantile_lt_cusum_Iic_iid`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set EmpiricalProcess StrongMixing DependentEmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcessExamples.IndependentSequence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {P : Measure ℝ}

/-- For independent observations the long-run variance of an indicator is `p (1 - p)`. -/
theorem longRunCovariance_Iic (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) {𝓕 : Set (ℝ → ℝ)}
    (u : ℝ) (hf : (Iic u).indicator (1 : ℝ → ℝ) ∈ 𝓕) :
    longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : ℝ → ℝ)) ⟨_, hf⟩ ⟨_, hf⟩ =
      μ.real (X 0 ⁻¹' Iic u) * (1 - μ.real (X 0 ⁻¹' Iic u)) := by
  have hg : Measurable ((Iic u).indicator (1 : ℝ → ℝ)) := measurable_one.indicator measurableSet_Iic
  have hc : ∀ k, cov[fun ω => (Iic u).indicator (1 : ℝ → ℝ) (X 0 ω), fun ω => (Iic u).indicator (1 : ℝ → ℝ) (X (k + 1) ω); μ] = 0 :=
    fun k => by
      have hL : ∀ i, MemLp (fun ω => (Iic u).indicator (1 : ℝ → ℝ) (X i ω)) 2 μ := fun i =>
        MemLp.of_bound (hg.comp (hm i)).aestronglyMeasurable 1 (.of_forall fun ω => by
          simp only [indicator]; split_ifs <;> simp)
      exact ((hi.indepFun (show 0 ≠ k + 1 by omega)).comp hg hg).covariance_eq_zero (hL _) (hL _)
  have hs : MeasurableSet (X 0 ⁻¹' Iic u) := hm 0 measurableSet_Iic
  have e : (fun ω => (Iic u).indicator (1 : ℝ → ℝ) (X 0 ω)) = (X 0 ⁻¹' Iic u).indicator 1 := rfl
  have h0 : cov[fun ω => (Iic u).indicator (1 : ℝ → ℝ) (X 0 ω), fun ω => (Iic u).indicator (1 : ℝ → ℝ) (X 0 ω); μ] =
      μ.real (X 0 ⁻¹' Iic u) * (1 - μ.real (X 0 ⁻¹' Iic u)) := by
    have hL : MemLp ((X 0 ⁻¹' Iic u).indicator (1 : Ω → ℝ)) 2 μ := (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
    have hsq : (X 0 ⁻¹' Iic u).indicator (1 : Ω → ℝ) * (X 0 ⁻¹' Iic u).indicator 1 = (X 0 ⁻¹' Iic u).indicator 1 := by
      ext ω; by_cases h : ω ∈ X 0 ⁻¹' Iic u <;> simp [h]
    rw [e, covariance_eq_sub hL hL, hsq, integral_indicator_one hs]
    ring
  simp only [longRunCovariance, lagCovariance, Matrix.of_apply, hc, h0, add_zero, tsum_zero]

/-- **The uniform confidence band from the moving block bootstrap**, for independent observations whose distribution function
takes a value strictly between `0` and `1`. -/
theorem tendsto_measure_not_forall_moving_Iic_iid (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (hP : ∀ i, μ.map (X i) = P) {u : ℝ}
    (h0 : 0 < μ.real (X 0 ⁻¹' Iic u)) (h1 : μ.real (X 0 ⁻¹' Iic u) < 1) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 = range fun u : ℝ => (Iic u).indicator (1 : ℝ → ℝ)) (hf1 : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ℓ : ℕ → ℕ}
    (hℓ : Tendsto ℓ atTop atTop) (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ {ω | ¬ ∀ u : ℝ, |(n : ℝ)⁻¹ * ∑ i : Fin n, (Iic u).indicator (1 : ℝ → ℝ) (X i ω) -
      (μ.map (X 0)).real (Iic u)| ≤ upperQuantile ((blockBootLawLInf (F := fun _ => 1) hf1
        (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n) fun i => X i ω).map (‖·‖)) p / √n}) atTop
      (𝓝 (ENNReal.ofReal p)) := by
  have hu : (Iic u).indicator (1 : ℝ → ℝ) ∈ 𝓕 := h𝓕 ▸ mem_range_self u
  refine tendsto_measure_not_forall_moving_Iic (isAbsolutelyRegular_of_iIndepFun hm hi).isStronglyMixing
    (isStationary_of_iIndepFun hm hi hP) one_lt_two (c := 1) (fun k => ?_) h𝓕 hf1 ⟨⟨_, hu⟩, ?_⟩ hp0 hp1 hℓ hℓn
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · simp only [hk.ne', ite_false, zero_div, one_mul]; positivity
  · rw [longRunCovariance_Iic hm hi u hu]; exact mul_pos h0 (by linarith)

/-- **The bootstrap test for a break in the distribution**, for independent observations whose distribution function takes a
value strictly between `0` and `1`. -/
theorem tendsto_measure_upperQuantile_lt_cusum_Iic_iid (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hP : ∀ i, μ.map (X i) = P) {u : ℝ} (h0 : 0 < μ.real (X 0 ⁻¹' Iic u)) (h1 : μ.real (X 0 ⁻¹' Iic u) < 1) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 = range fun u : ℝ => (Iic u).indicator (1 : ℝ → ℝ)) (hf1 : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ 1) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop) (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ {ω | ∃ m ≤ n, ∃ u : ℝ,
      upperQuantile (blockBootCusumLaw (F := fun _ => 1) hf1 (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n)
        fun i => X i ω) α < (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range m, (Iic u).indicator (1 : ℝ → ℝ) (X i ω) -
          (m : ℝ) / n * ∑ i ∈ Finset.range n, (Iic u).indicator (1 : ℝ → ℝ) (X i ω)|}) atTop
      (𝓝 (ENNReal.ofReal α)) := by
  have hu : (Iic u).indicator (1 : ℝ → ℝ) ∈ 𝓕 := h𝓕 ▸ mem_range_self u
  refine tendsto_measure_upperQuantile_lt_cusum_Iic (isAbsolutelyRegular_of_iIndepFun hm hi).isStronglyMixing
    (isStationary_of_iIndepFun hm hi hP) one_lt_two (c := 1) (fun k => ?_) h𝓕 hf1 ⟨⟨_, hu⟩, ?_⟩ hα0 hα1 hℓ hℓn
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · simp only [hk.ne', ite_false, zero_div, one_mul]; positivity
  · rw [longRunCovariance_Iic hm hi u hu]; exact mul_pos h0 (by linarith)

end DependentEmpiricalProcessExamples.IndependentSequence
