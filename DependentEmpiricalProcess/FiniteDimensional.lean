/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BetaNormAdd
import DependentEmpiricalProcess.Chain
import EmpiricalProcess.Donsker.Predicates
import StrongMixing.OneSided

/-!
# Finite-dimensional limits of empirical processes under mixing

* `IsStronglyMixing`: a sequence that is strongly mixing with given rates.
* `IsPairwiseStationary`: the pairs `(X s, X (s + k))` have the same distribution as `(X 0, X k)`.
* `tendstoInDistribution_empProc_of_isStronglyMixing`: the finite-dimensional distributions of the empirical process
  converge to normal distributions, with the long-run covariances of the functions.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology StrongMixing EmpiricalProcess LongRunVariance
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝒳 : Type*} [MeasurableSpace 𝒳]
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {a b : ℕ → ℝ}

/-- The process `X` is adapted to the past `𝒢` and to the future `ℱ`, and the past up to time `t` and the future from
time `t + k` on are strongly mixing with coefficient `a k`. Stationarity is not assumed. -/
structure IsStronglyMixing (μ : Measure Ω) (𝒢 ℱ : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → 𝒳) (a : ℕ → ℝ) : Prop where
  past_mono : Monotone 𝒢
  past_le : ∀ t, 𝒢 t ≤ mΩ
  future_anti : Antitone ℱ
  future_le : ∀ t, ℱ t ≤ mΩ
  measurable_past : ∀ i, Measurable[𝒢 i] (X i)
  measurable_future : ∀ i, Measurable[ℱ i] (X i)
  mixing : ∀ t k, AlphaMixingLE μ (𝒢 t) (ℱ (t + k)) (a k)
  rate_anti : Antitone a

theorem IsStronglyMixing.measurable (hX : IsStronglyMixing μ 𝒢 ℱ X a) (i : ℕ) : Measurable (X i) :=
  (hX.measurable_past i).mono (hX.past_le i) le_rfl

/-- The pairs `(X s, X (s + k))` have the same distribution as `(X 0, X k)`. -/
def IsPairwiseStationary (μ : Measure Ω) (X : ℕ → Ω → 𝒳) : Prop :=
  ∀ s k, IdentDistrib (fun ω => (X s ω, X (s + k) ω)) (fun ω => (X 0 ω, X k ω)) μ μ

theorem IsPairwiseStationary.identDistrib (h : IsPairwiseStationary μ X) (s : ℕ) :
    IdentDistrib (X s) (X 0) μ μ := (h s 0).comp measurable_fst

theorem IsPairwiseStationary.map_eq (h : IsPairwiseStationary μ X) (s : ℕ) : μ.map (X s) = μ.map (X 0) :=
  (h.identDistrib s).map_eq

/-- The covariances `Cov(f i (X 0), f j (X k))`. -/
noncomputable def lagCovariance (μ : Measure Ω) (X : ℕ → Ω → 𝒳) {ι : Type*} (f : ι → 𝒳 → ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => cov[fun ω => f i (X 0 ω), fun ω => f j (X k ω); μ]

variable [IsProbabilityMeasure μ]

theorem IsAbsolutelyRegular.isStronglyMixing (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) :
    IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2 where
  past_mono := hX.past_mono
  past_le := hX.past_le
  future_anti := hX.future_anti
  future_le := hX.future_le
  measurable_past := hX.measurable_past
  measurable_future := hX.measurable_future
  mixing t k := (hX.mixing t k).alphaMixingLE (hX.past_le _) (hX.future_le _)
  rate_anti _ _ h := div_le_div_of_nonneg_right (hX.rate_anti h) zero_le_two

/-- **Finite-dimensional central limit theorem for the empirical process** of a strongly mixing sequence, for functions
that satisfy the condition of Doukhan, Massart, and Rio (1994). -/
theorem tendstoInDistribution_empProc_of_isStronglyMixing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2) (hst : IsPairwiseStationary μ X) {f : ι → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (f i)) (hfb : ∀ i, betaNormSq (μ.map (X 0)) b (f i) ≠ ∞) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 fun j =>
      empProc (μ.map (X 0)) (f j) fun i : Fin n => X i ω) atTop id (fun _ => μ)
      (multivariateGaussian 0 (longRunCovariance (lagCovariance μ X f))) := by
  set P := μ.map (X 0) with hP
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  set z : 𝒳 → EuclideanSpace ℝ ι := fun x => WithLp.toLp 2 fun i => f i x - ∫ y, f i y ∂P with hz
  have hzm : Measurable z := (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => (hf i).sub_const _)
  have hfc : ∀ i, betaNormSq P b (fun x => f i x - ∫ y, f i y ∂P) ≠ ∞ := fun i =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (hfb i)) (betaNormSq_sub_integral_le (hf i))
  have hnz : ∀ x, ‖‖z x‖‖ₑ ^ 2 = ∑ i, ‖f i x - ∫ y, f i y ∂P‖ₑ ^ 2 := fun x => by
    rw [eNorm_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hzb : betaNormSq P b (fun x => ‖z x‖) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.one_ne_top (ENNReal.sum_ne_top.2 fun i _ => hfc i))
      (betaNormSq_le_mul_sum Finset.univ (fun i _ => (hf i).sub_const _) one_ne_zero ENNReal.one_ne_top
        fun x => by rw [one_mul, hnz])
  have hL2 : ∀ {h : 𝒳 → ℝ}, Measurable h → betaNormSq P b h ≠ ∞ → MemLp h 2 P := fun hm h =>
    memLp_two_of_betaNorm_ne_top hm (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h)
  have hz2 : MemLp z 2 P := (memLp_norm_iff hzm.aestronglyMeasurable).1 (hL2 hzm.norm hzb)
  have hfi : ∀ i s, MemLp (fun ω => f i (X s ω)) 2 μ := fun i s =>
    ((hst.identDistrib s).comp (hf i)).memLp_iff.2 ((hL2 (hf i) (hfb i)).comp_of_map (hX.measurable 0).aemeasurable)
  have hmean : ∀ i s, ∫ ω, f i (X s ω) ∂μ = ∫ y, f i y ∂P := fun i s => by
    rw [hP, integral_map (hX.measurable 0).aemeasurable (hf i).aestronglyMeasurable]
    exact ((hst.identDistrib s).comp (hf i)).integral_eq
  have hmi : mixingIntegral μ (fun k => b k / 2) (fun ω => z (X 0 ω)) ≠ ∞ := by
    have e : normQuantile μ (fun ω => z (X 0 ω)) = normQuantile P fun x => ‖z x‖ :=
      tailQuantile_eq_of_tail_eq fun t => by
        rw [Measure.map_apply (hX.measurable 0) (measurableSet_lt measurable_const hzm.norm.eNorm)]
        simp only [eNorm_norm]; rfl
    have h1 := mixingIntegral_le_two_mul_betaNormSq (P := P) (b := b) hzm.norm
    simp only [mixingIntegral, e]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hzb) h1
  have h := tendstoInDistribution_sum_range_multivariateGaussian (X := fun t ω => z (X t ω))
    (Γ := lagCovariance μ X f) hX.past_mono hX.past_le hX.future_anti (fun t => hzm.comp (hX.measurable_past t))
    (fun t => hzm.comp (hX.measurable_future t)) hX.mixing hmi (fun t => (hst.identDistrib t).comp hzm)
    (hz2.comp_of_map (hX.measurable 0).aemeasurable) ?_ ?_
  · convert h using 3 with n ω
    ext j
    simp only [empProc, hz, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    rw [Fin.sum_univ_eq_sum_range (fun i => f j (X i ω) - ∫ y, f j y ∂P)]
  · rw [← integral_map (hX.measurable 0).aemeasurable hzm.aestronglyMeasurable]
    ext i
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hz2.integrable one_le_two)
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ x, z x ∂P) = 0
    rw [← h1]
    change ∫ x, (f i x - ∫ y, f i y ∂P) ∂P = 0
    rw [integral_sub ((hL2 (hf i) (hfb i)).integrable one_le_two) (integrable_const _)]
    simp
  · intro s k i j
    have h1 := (hst s k).comp (u := fun p : 𝒳 × 𝒳 => (f i p.1 - ∫ y, f i y ∂P) * (f j p.2 - ∫ y, f j y ∂P))
      ((((hf i).comp measurable_fst).sub_const _).mul (((hf j).comp measurable_snd).sub_const _))
    refine h1.integral_eq.trans ?_
    rw [lagCovariance, Matrix.of_apply, covariance, hmean, hmean]
    rfl

end DependentEmpiricalProcess
