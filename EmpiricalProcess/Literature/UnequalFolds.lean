/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleML
import EmpiricalProcess.Donsker.Elliptical

/-!
# Cross-fitting with unequal and growing folds

A quantitative extension of Chernozhukov et al. (2018), Theorem 3.1,
Step 3 of the DML2 proof, p. C56. For pooled scores the coefficients are
√(nⱼ/N). The bias of a fitted score is separate from the centered terms here.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-- L² version of the conditional fold step in Chernozhukov et al. (2018),
p. C56. Include the good event in the training statistic U, independent
of its evaluation fold. No moment assumption outside the event. -/
theorem eLpNorm_crossFit_indicator_le {Ω T Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (P : Measure Z) [IsProbabilityMeasure P]
    {n : ℕ} {S : Ω → Fin n → Z} (hS : Measurable S) (hlaw : μ.map S = Measure.pi fun _ => P)
    {U : Ω → T} (hU : Measurable U) (hi : IndepFun U S μ)
    {g : T → Z → ℝ} (hg : Measurable (Function.uncurry g))
    {A : Set T} (ha : MeasurableSet A) {v : ℝ} (hv : 0 ≤ v)
    (hb : ∀ u ∈ A, MemLp (g u) 2 P ∧ (∫ z, g u z ^ 2 ∂P) ≤ v ^ 2) :
    eLpNorm ((U ⁻¹' A).indicator (fun ω => empProc P (g (U ω)) (S ω))) 2 μ ≤
      ENNReal.ofReal v := by
  let f : T × (Fin n → Z) → ℝ :=
    (Prod.fst ⁻¹' A).indicator (fun x => empProc P (g x.1) x.2)
  have hf : Measurable f := (measurable_empProc_uncurry P hg).indicator (measurable_fst ha)
  let Q := Measure.pi fun _ : Fin n => P
  have h : eLpNorm f 2 ((μ.map U).prod Q) ≤ ENNReal.ofReal v := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    have h2 : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(μ.map U).prod Q) ≤ ENNReal.ofReal (v ^ 2) := by
      rw [lintegral_prod _ (hf.eNorm.pow_const _).aemeasurable]
      have : IsProbabilityMeasure (μ.map U) := ⟨by rw [Measure.map_apply hU MeasurableSet.univ]; simp⟩
      refine (lintegral_mono (g := fun _ => ENNReal.ofReal (v ^ 2)) ?_).trans_eq (by simp)
      intro u
      by_cases hu : u ∈ A
      · refine le_trans (le_of_eq ?_) ((lintegral_ofReal_empProc_sq_le (hb u hu).1 n).trans
          (ENNReal.ofReal_le_ofReal (hb u hu).2))
        apply lintegral_congr
        intro x
        simp only [f, indicator_of_mem (show (u,x) ∈ Prod.fst ⁻¹' A from hu),
          ENNReal.rpow_two, ← ofReal_norm, Real.norm_eq_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      · simp [f, hu]
    refine (ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hv]
  rw [show (μ.map U).prod Q = μ.map (fun ω => (U ω, S ω)) from by
    rw [hi.map_prod_eq_prod_map_map hU.aemeasurable hS.aemeasurable, hlaw],
    eLpNorm_map_measure hf.aestronglyMeasurable (hU.prodMk hS).aemeasurable] at h
  have he : (U ⁻¹' A).indicator (fun ω => empProc P (g (U ω)) (S ω)) =
      f ∘ (fun ω => (U ω, S ω)) := by
    funext ω
    by_cases hu : U ω ∈ A <;> simp [f, hu]
  rwa [he]

/-- Weighted pooling with arbitrary dependence between folds. For observation
weighting extending Chernozhukov et al. (2018), pp. C55–C56, take w j = √(nⱼ/N).
The bound allows zero weights, distinct variances and overlapping training sets. -/
theorem measure_weighted_folds_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (R : ι → Ω → ℝ) (A : ι → Set Ω) (w : ι → ℝ) (v : ι → ℝ≥0∞)
    (hv : ∀ i, eLpNorm ((A i).indicator (R i)) 2 μ ≤ v i)
    {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε < |∑ i, w i * R i ω|} ≤ (∑ i, μ (A i)ᶜ) +
      (ENNReal.ofReal ε)⁻¹ ^ 2 * (∑ i, ‖w i‖ₑ * v i) ^ 2 := by
  let f (i : ι) := w i • (A i).indicator (R i)
  let Y := ∑ i, f i
  have hY : eLpNorm Y 2 μ ≤ ∑ i, ‖w i‖ₑ * v i := by
    refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [show f i = w i • (A i).indicator (R i) from rfl, eLpNorm_const_smul]
    exact mul_le_mul_right (hv i) _
  have hE : {ω | ε < |∑ i, w i * R i ω|} ⊆
      (⋃ i, (A i)ᶜ) ∪ {ω | ENNReal.ofReal ε ≤ ‖Y ω‖ₑ} := by
    intro ω hω
    by_cases h : ∀ i, ω ∈ A i
    · right
      have he : Y ω = ∑ i, w i * R i ω := by
        simp [Y, f, Finset.sum_apply, h]
      change ENNReal.ofReal ε ≤ ‖Y ω‖ₑ
      rw [he, ← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hω)
    · push Not at h
      exact Or.inl (mem_iUnion.mpr h)
  refine (measure_mono hE).trans ((measure_union_le _ _).trans
    (add_le_add (measure_iUnion_fintype_le _ _) ?_))
  have h := meas_ge_le_mul_pow_eLpNorm_eNorm μ (p := 2) (f := Y) two_ne_zero
    ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.mpr hε).ne' (fun h => (ENNReal.ofReal_ne_top h).elim)
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
  exact h.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le hY 2) _)

/-- Observation-weighted centered DML2 with varying numbers of folds and
unequal sizes, extending Chernozhukov et al. (2018), pp. C55–C56. Neither
independence between fitted scores nor a bound on the fold count is needed. -/
theorem tendsto_measure_pooled_folds {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) {k : ℕ → ℕ} (m : ∀ n, Fin (k n) → ℕ)
    (R : ∀ n, Fin (k n) → Ω n → ℝ) (A : ∀ n, Fin (k n) → Set (Ω n))
    (v : ∀ n, Fin (k n) → ℝ≥0∞)
    (hv : ∀ᶠ n in atTop, ∀ j, eLpNorm ((A n j).indicator (R n j)) 2 (μ n) ≤ v n j)
    (ha : Tendsto (fun n => ∑ j, μ n (A n j)ᶜ) atTop (𝓝 0))
    (hb : Tendsto (fun n => ∑ j, ‖Real.sqrt ((m n j : ℝ) / ∑ i, (m n i : ℝ))‖ₑ * v n j)
      atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => μ n {ω | ε < |∑ j, Real.sqrt ((m n j : ℝ) /
      ∑ i, (m n i : ℝ)) * R n j ω|}) atTop (𝓝 0) := by
  have h := ha.add (ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal ε)⁻¹ ^ 2)
    (ENNReal.Tendsto.pow (n := 2) hb) (Or.inr (by have := ENNReal.ofReal_pos.mpr he; finiteness)))
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) (hv.mono fun n hn =>
      measure_weighted_folds_le (μ n) (R n) (A n)
        (fun j => Real.sqrt ((m n j : ℝ) / ∑ i, (m n i : ℝ))) (v n) hn he)

end EmpiricalProcess.DoubleML
