/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.SequentialResampling
import EmpiricalProcess.Bootstrap.Assembly

/-!
# Oscillation of the partial sums of resampled elements

* `sum_ite_exists_le_sum`: **a maximal inequality of Doob for resampling**. For a convex function `N` and a population with mean
  zero, the maximum of `N` over the partial sums of the draws exceeds `c` with probability at most `1 / c` times the mean of
  `N` at the last sum.
* `integral_min_norm_sub_pullback_seqResampledMeanLaw_le`: the partial sum process varies little within the cells of a partition
  if the last partial sum does.
* `dBL_le_add_dBL_map_pullbackLInf_add`: comparison of two laws on `ℓ^∞(T)` through their restrictions to a subset of `T`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

section Doob

variable {E : Type*} [AddCommGroup E] {M : ℕ} {w : Fin M → E} {N : E → ℝ}

theorem sum_fin_succ_draws {β : Type*} [AddCommMonoid β] (k : ℕ) (g : (Fin (k + 1) → Fin M) → β) :
    ∑ I, g I = ∑ m, ∑ J : Fin k → Fin M, g (Fin.cons m J) := by
  rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ : Fin (k + 1) => Fin M).sum_comp]
  rfl

/-- The mean of a convex function does not decrease if more draws are added. -/
theorem pow_mul_le_sum_draws (hN : ∀ a, M * N a ≤ ∑ m, N (a + w m)) (k : ℕ) (a : E) :
    (M : ℝ) ^ k * N a ≤ ∑ I : Fin k → Fin M, N (a + ∑ j, w (I j)) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [sum_fin_succ_draws]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc]
    calc (M : ℝ) ^ (k + 1) * N a = M ^ k * (M * N a) := by ring
      _ ≤ M ^ k * ∑ m, N (a + w m) := by gcongr; exact hN a
      _ = ∑ m, M ^ k * N (a + w m) := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun m _ => ih (a + w m)

open scoped Classical in
/-- **Doob's maximal inequality for resampling.** The sums run over all resamples `I`. The hypothesis on `N` holds for a convex
function if the members `w m` of the population have the sum zero. -/
theorem sum_ite_exists_le_sum (hN : ∀ a, M * N a ≤ ∑ m, N (a + w m)) (hN0 : ∀ a, 0 ≤ N a) (c : ℝ) (k : ℕ) (a : E) :
    ∑ I : Fin k → Fin M, (if ∃ i ≤ k, c ≤ N (a + ∑ j ∈ Finset.univ.filter fun j : Fin k => (j : ℕ) < i, w (I j)) then c else 0) ≤
      ∑ I : Fin k → Fin M, N (a + ∑ j, w (I j)) := by
  induction k generalizing a with
  | zero =>
    refine Finset.sum_le_sum fun I _ => ?_
    split_ifs with h
    · obtain ⟨i, -, h⟩ := h; simpa using h
    · exact hN0 _
  | succ k ih =>
    by_cases ha : c ≤ N a
    · refine le_trans ?_ (pow_mul_le_sum_draws hN (k + 1) a)
      calc _ ≤ ∑ I : Fin (k + 1) → Fin M, N a := Finset.sum_le_sum fun I _ => by
            split_ifs <;> [exact ha; exact hN0 _]
        _ = _ := by simp
    · rw [sum_fin_succ_draws, sum_fin_succ_draws]
      refine Finset.sum_le_sum fun m _ => ?_
      refine le_trans (Finset.sum_le_sum fun J _ => ?_) ((ih (a + w m)).trans (le_of_eq ?_))
      · have himp : (∃ i ≤ k + 1, c ≤ N (a + ∑ j ∈ Finset.univ.filter fun j : Fin (k + 1) => (j : ℕ) < i,
            w ((Fin.cons m J : Fin (k + 1) → Fin M) j))) →
            ∃ i ≤ k, c ≤ N (a + w m + ∑ j ∈ Finset.univ.filter fun j : Fin k => (j : ℕ) < i, w (J j)) := by
          rintro ⟨i, hi, h⟩
          rcases i with _ | i
          · exact absurd (by simpa using h) ha
          · refine ⟨i, by omega, ?_⟩
            rw [Finset.sum_filter, Fin.sum_univ_succ] at h
            simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
              Nat.add_lt_add_iff_right] at h
            rwa [Finset.sum_filter, add_assoc]
        by_cases h1 : ∃ i ≤ k + 1, c ≤ N (a + ∑ j ∈ Finset.univ.filter fun j : Fin (k + 1) => (j : ℕ) < i,
            w ((Fin.cons m J : Fin (k + 1) → Fin M) j))
        · rw [ite_eq_left h1, ite_eq_left (himp h1)]
        · rw [ite_eq_right h1]
          split_ifs with h2
          · obtain ⟨i, hi, h⟩ := h2
            refine absurd ⟨i + 1, by omega, ?_⟩ h1
            rw [Finset.sum_filter, Fin.sum_univ_succ]
            simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
              Nat.add_lt_add_iff_right]
            rwa [Finset.sum_filter, add_assoc] at h
          · exact le_rfl
      · refine Finset.sum_congr rfl fun J _ => ?_
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc]

end Doob

section Osc

variable {T : Type*} {M k : ℕ}

/-- The oscillation is convex. -/
theorem mul_oscSup_le_sum (ρ : T → T → ℝ) (δ : ℝ) {w : Fin M → LInf T} (hw : ∑ m, w m = 0) (a : LInf T) :
    M * oscSup ρ δ a ≤ ∑ m, oscSup ρ δ (a + w m) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [← le_div_iff₀' hM']
  refine Real.iSup_le (fun p => ?_) (div_nonneg (Finset.sum_nonneg fun _ _ => oscSup_nonneg _ _ _) hM'.le)
  rw [le_div_iff₀' hM']
  have h0 : ∀ t, ∑ m, w m t = 0 := fun t => by
    have h := congrArg (fun z : LInf T => z t) hw
    rw [FunLike.coe_sum, Finset.sum_apply] at h; exact h
  have h1 : (M : ℝ) * (a p.1.1 - a p.1.2) = ∑ m, ((a + w m) p.1.1 - (a + w m) p.1.2) := by
    simp only [FunLike.coe_add, Pi.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, h0, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
    ring
  calc (M : ℝ) * |a p.1.1 - a p.1.2| = |∑ m, ((a + w m) p.1.1 - (a + w m) p.1.2)| := by
        rw [← h1, abs_mul, abs_of_pos hM']
    _ ≤ ∑ m, |(a + w m) p.1.1 - (a + w m) p.1.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun m _ => abs_sub_le_oscSup _ p.2

theorem sum_sub_populationMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NeZero M] (y : Fin M → E) :
    ∑ m, (y m - populationMean y) = 0 := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, populationMean, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ hM, one_smul, sub_self]

theorem oscSup_smul {c : ℝ} (hc : 0 ≤ c) (ρ : T → T → ℝ) (δ : ℝ) (z : LInf T) : oscSup ρ δ (c • z) = c * oscSup ρ δ z := by
  simp only [oscSup, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hc]
  exact (Real.mul_iSup_of_nonneg hc _).symm

/-- **The oscillation of the partial sum process within the cells of a partition.** The map `g` takes a point to a point with
`ρ t (g t) < δ`. The process and its values at the points `g t` differ by more than `x` for some `s` with probability at most
`1 / x` times the mean oscillation of the normalized sum of all draws. -/
theorem integral_min_norm_sub_pullback_seqResampledMeanLaw_le [NeZero M] (y : Fin M → LInf T) (hk : 0 < k) {ρ : T → T → ℝ} {δ : ℝ}
    {g : T → T} (hg : ∀ t, ρ t (g t) < δ) {x : ℝ} (hx : 0 < x) :
    ∫ z, min 2 ‖z - pullbackLInf (Prod.map id g) z‖ ∂(seqResampledMeanLaw y k) ≤
      x + 2 / x * ∫ z, oscSup ρ δ z ∂(resampledMeanLaw y k) := by
  classical
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hk0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  let w : Fin M → LInf T := fun m => y m - populationMean y
  let S : (Fin k → Fin M) → ℕ → LInf T := fun I i => 0 + ∑ j ∈ Finset.univ.filter fun j : Fin k => (j : ℕ) < i, w (I j)
  have hdoob := sum_ite_exists_le_sum (N := oscSup ρ δ) (w := w) (fun a => mul_oscSup_le_sum ρ δ (sum_sub_populationMean y) a)
    (fun a => oscSup_nonneg _ _ _) (x * √k) k 0
  have hfin : ∀ I : Fin k → Fin M, oscSup ρ δ (0 + ∑ j, w (I j)) = √k * oscSup ρ δ (resampledMean y I) := fun I => by
    rw [resampledMean, oscSup_smul (by positivity), ← mul_assoc, mul_inv_cancel₀ hk0.ne', one_mul, zero_add]
  -- the difference for one resample
  have h1 : ∀ I : Fin k → Fin M, min 2 ‖seqResampledMean y I - pullbackLInf (Prod.map id g) (seqResampledMean y I)‖ ≤
      x + 2 / (x * √k) * (if ∃ i ≤ k, x * √k ≤ oscSup ρ δ (S I i) then x * √k else 0) := fun I => by
    split_ifs with h
    · rw [div_mul_cancel₀ _ (by positivity)]
      exact (min_le_left _ _).trans (by linarith)
    · rw [mul_zero, add_zero]
      push Not at h
      refine (min_le_right _ _).trans (lp.norm_le_of_forall_le hx.le fun p => ?_)
      have h2 := h ⌊(k : ℝ) * p.1⌋₊ (natFloor_mul_le_self p.1.2.2)
      have h3 : (seqResampledMean y I - pullbackLInf (Prod.map id g) (seqResampledMean y I)) p =
          (√(k : ℝ))⁻¹ * (S I ⌊(k : ℝ) * p.1⌋₊ p.2 - S I ⌊(k : ℝ) * p.1⌋₊ (g p.2)) := by
        have hS : ∀ t, S I ⌊(k : ℝ) * p.1⌋₊ t =
            ∑ j ∈ Finset.univ.filter fun j : Fin k => (j : ℕ) < ⌊(k : ℝ) * p.1⌋₊, (y (I j) t - populationMean y t) := fun t => by
          simp only [S, w, zero_add, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sub, Pi.sub_apply]
        rw [hS, hS, mul_sub]
        rfl
      rw [h3, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk0), inv_mul_le_iff₀ hk0]
      have h4 := abs_sub_le_oscSup (ρ := ρ) (δ := δ) (S I ⌊(k : ℝ) * p.1⌋₊) (hg p.2)
      linarith
  rw [seqResampledMeanLaw, integral_unifLaw, resampledMeanLaw, integral_unifLaw]
  simp only [smul_eq_mul]
  have hW : (0 : ℝ) < Fintype.card (Fin k → Fin M) := by exact_mod_cast Fintype.card_pos
  rw [inv_mul_le_iff₀ hW]
  calc ∑ I, min 2 ‖seqResampledMean y I - pullbackLInf (Prod.map id g) (seqResampledMean y I)‖
      ≤ ∑ I : Fin k → Fin M, (x + 2 / (x * √k) * (if ∃ i ≤ k, x * √k ≤ oscSup ρ δ (S I i) then x * √k else 0)) :=
        Finset.sum_le_sum fun I _ => h1 I
    _ = Fintype.card (Fin k → Fin M) * x +
        2 / (x * √k) * ∑ I : Fin k → Fin M, (if ∃ i ≤ k, x * √k ≤ oscSup ρ δ (S I i) then x * √k else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ Fintype.card (Fin k → Fin M) * x + 2 / (x * √k) * ∑ I : Fin k → Fin M, √k * oscSup ρ δ (resampledMean y I) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [Finset.sum_congr rfl fun I _ => (hfin I).symm]
        convert hdoob
    _ = _ := by
        rw [← Finset.mul_sum]; field_simp

end Osc

section Comparison

variable {S T : Type*}

/-- The error of a restriction in the integral of a bounded Lipschitz function. -/
theorem abs_integral_sub_integral_pullback_le {κ : Measure (LInf T)} [IsProbabilityMeasure κ] {f : LInf T → ℝ} (hf : f ∈ BL1 (LInf T))
    (e : S → T) (g : T → S) : |∫ z, f z ∂κ - ∫ z, f (pullbackLInf g (pullbackLInf e z)) ∂κ| ≤
      ∫ z, min 2 ‖z - pullbackLInf g (pullbackLInf e z)‖ ∂κ := by
  have hc : Continuous fun z : LInf T => pullbackLInf g (pullbackLInf e z) :=
    (continuous_pullbackLInf g).comp (continuous_pullbackLInf e)
  have hfi : Integrable f κ := (BL1.toBCF hf).integrable κ
  have hgi : Integrable (fun z => f (pullbackLInf g (pullbackLInf e z))) κ :=
    ((BL1.toBCF hf).compContinuous ⟨_, hc⟩).integrable κ
  have hmi : Integrable (fun z : LInf T => min 2 ‖z - pullbackLInf g (pullbackLInf e z)‖) κ :=
    (integrable_const (2 : ℝ)).mono' (continuous_const.min (continuous_id.sub hc).norm).aestronglyMeasurable
      (.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_two (norm_nonneg _))]; exact min_le_left _ _)
  rw [← integral_sub hfi hgi]
  exact abs_integral_le_integral_abs.trans (integral_mono (hfi.sub hgi).abs hmi fun z => abs_sub_BL1_le_min hf _ _)

/-- **Comparison through a restriction.** The distance between two laws on `ℓ^∞(T)` is at most the distance between the laws of
the restrictions `z ∘ e`, plus the mean errors of the approximation of `z` by `z ∘ e ∘ g`. -/
theorem dBL_le_add_dBL_map_pullbackLInf_add (κ ν : Measure (LInf T)) [IsProbabilityMeasure κ] [IsProbabilityMeasure ν] (e : S → T)
    (g : T → S) : dBL κ ν ≤ ∫ z, min 2 ‖z - pullbackLInf g (pullbackLInf e z)‖ ∂κ +
      dBL (κ.map (pullbackLInf e)) (ν.map (pullbackLInf e)) + ∫ z, min 2 ‖z - pullbackLInf g (pullbackLInf e z)‖ ∂ν := by
  have hem := (continuous_pullbackLInf (S := S) (T := T) e).measurable
  have hκ : IsProbabilityMeasure (κ.map (pullbackLInf e)) := (Measure.isProbabilityMeasure_map_iff hem.aemeasurable).2 inferInstance
  have hν : IsProbabilityMeasure (ν.map (pullbackLInf e)) := (Measure.isProbabilityMeasure_map_iff hem.aemeasurable).2 inferInstance
  have h0 : ∀ κ : Measure (LInf T), 0 ≤ ∫ z, min 2 ‖z - pullbackLInf g (pullbackLInf e z)‖ ∂κ := fun κ =>
    integral_nonneg fun z => le_min zero_le_two (norm_nonneg _)
  refine Real.iSup_le (fun f => ?_) (add_nonneg (add_nonneg (h0 _) (dBL_nonneg _ _)) (h0 _))
  obtain ⟨f, hf⟩ := f
  have hg : (f ∘ pullbackLInf g) ∈ BL1 (LInf S) := ⟨fun z => hf.1 _, by simpa using hf.2.comp (lipschitzWith_pullbackLInf g)⟩
  have hmap : ∀ κ : Measure (LInf T), ∫ z, (f ∘ pullbackLInf g) z ∂(κ.map (pullbackLInf e)) =
      ∫ z, f (pullbackLInf g (pullbackLInf e z)) ∂κ := fun κ =>
    integral_map hem.aemeasurable hg.2.continuous.aestronglyMeasurable
  have h1 := abs_integral_sub_integral_pullback_le (κ := κ) hf e g
  have h2 := abs_integral_sub_le_dBL (μ := κ.map (pullbackLInf e)) (ν := ν.map (pullbackLInf e)) hg
  rw [hmap, hmap] at h2
  have h3 := abs_integral_sub_integral_pullback_le (κ := ν) hf e g
  simp only
  set a := ∫ z, f z ∂κ
  set b := ∫ z, f z ∂ν
  set a' := ∫ z, f (pullbackLInf g (pullbackLInf e z)) ∂κ
  set b' := ∫ z, f (pullbackLInf g (pullbackLInf e z)) ∂ν
  have h4 := abs_sub_le a a' b
  have h5 := abs_sub_le a' b' b
  rw [abs_sub_comm b' b] at h5
  linarith

/-- The error of a restriction for a law with small oscillation. -/
theorem integral_min_norm_sub_pullback_le {κ : Measure (LInf T)} [IsProbabilityMeasure κ] {g : T → T} {x : ℝ} (hx : 0 ≤ x)
    (h : κ {z | ∃ t, x < |z t - z (g t)|} ≤ ENNReal.ofReal x) : ∫ z, min 2 ‖z - pullbackLInf g z‖ ∂κ ≤ 3 * x := by
  set A := toMeasurable κ {z : LInf T | ∃ t, x < |z t - z (g t)|} with hA
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hAx : κ.real A ≤ x := by
    rw [measureReal_def, hA, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hx h
  have h1 : ∀ z : LInf T, min 2 ‖z - pullbackLInf g z‖ ≤ A.indicator (fun _ => 2) z + x := fun z => by
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]; exact (min_le_left _ _).trans (by linarith)
    · rw [indicator_of_notMem hz, zero_add]
      refine (min_le_right _ _).trans (lp.norm_le_of_forall_le hx fun t => ?_)
      by_contra hcon
      exact hz (subset_toMeasurable _ _ ⟨t, not_le.1 hcon⟩)
  have h2 : Integrable (fun z : LInf T => A.indicator (fun _ => (2 : ℝ)) z + x) κ :=
    ((integrable_const (2 : ℝ)).indicator hAm).add (integrable_const x)
  refine (integral_mono_of_nonneg (.of_forall fun z => le_min zero_le_two (norm_nonneg _)) h2 (.of_forall h1)).trans ?_
  rw [integral_add ((integrable_const (2 : ℝ)).indicator hAm) (integrable_const x), integral_indicator_const _ hAm]
  simp only [smul_eq_mul, integral_const, probReal_univ, one_mul]
  linarith

end Comparison

end DependentEmpiricalProcess
