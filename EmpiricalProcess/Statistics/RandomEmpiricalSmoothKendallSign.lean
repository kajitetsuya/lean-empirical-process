/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalCopula
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableSpikes
import EmpiricalProcess.Statistics.ZEstimatorMedianConsistency
import EmpiricalProcess.Probability.BrownianBridgeExists
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Weak.SkorokhodExponentialJump
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Closed empirical ranks and the sine Kendall statistic

Local deterministic ingredients for the smooth Kendall-process remark in
van der Vaart and Wellner (2023), p. 582. An injective real row
has closed empirical self-ranks `1/n, ..., 1`, so its sine rank mean is the right
Riemann sum. A cellwise Lipschitz estimate bounds its error by `1/n` for positive
sample size. The empty row and the original square-root-normalized statistic are
kept literally separate.

These finite-row identities do not assert a stochastic sign counterexample or
verify all hypotheses of Lemmas 3.13.15--3.13.16, pp. 576--577. The smooth remark's
influence sign is separate from the indicator formula on p. 581 and the smooth
copula formula in Corollary 3.13.21, p. 583.
-/

namespace EmpiricalProcess.RandomEmpirical.SmoothKendallSign

open MeasureTheory Set
open scoped BigOperators

/-- The real empirical CDF with CLOSED comparison and the observation itself counted.
This is the finite-row CDF in the smooth Kendall remark, vdV--Wellner (2023), p. 582. -/
noncomputable def rowEmpCdf {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, if x i ≤ t then 1 else 0

/-- The grid `k/n` for the right Riemann sum used in the local finite-row derivation
of the smooth Kendall statistic in vdV--Wellner (2023), p. 582. At `n = 0` Lean's
ordinary real division convention is retained; positive-size estimates are separate. -/
noncomputable def grid (n k : ℕ) : ℝ := (k : ℝ) / (n : ℝ)

/-- The ORIGINAL same-row average of sine evaluated at the empirical self-ranks.
This specializes the smooth Kendall statistic of vdV--Wellner (2023), p. 582,
to the singleton sine criterion, before population centering and normalization. -/
noncomputable def sineRankMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, Real.sin (rowEmpCdf x (x i))

/-- The right Riemann mean with endpoints `1/n, ..., n/n`, used to derive the
uniform/sine finite-row behavior of the smooth Kendall remark, vdV--Wellner (2023), p. 582. -/
noncomputable def sineRightMean (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin n, Real.sin (grid n (k.val + 1))

/-- The square-root-normalized sine rank mean centered at its uniform population
integral. This is a deterministic finite-row ingredient for vdV--Wellner (2023), p. 582;
identification with an actual uniform probability model is a separate statement. -/
noncomputable def normalizedSineRankStatistic {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt n * (sineRankMean x - ∫ u in (0 : ℝ)..1, Real.sin u)

/-- Exact finite-row agreement with the PUBLIC original marginal empirical CDF in
dimension one. Both use CLOSED comparisons, as in vdV--Wellner (2023), p. 582.
This holds even for the empty row and does not claim its empirical measure is a probability. -/
theorem rowEmpCdf_eq_margEmpCdf {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    rowEmpCdf x t = EmpiricalProcess.RandomEmpirical.margEmpCdf
      (fun i : Fin n ↦ fun _j : Fin 1 ↦ x i) (fun _j : Fin 1 ↦ t) 0 := by
  classical
  simp only [rowEmpCdf, EmpiricalProcess.RandomEmpirical.margEmpCdf,
    Set.indicator_apply, Set.mem_Iic, Pi.one_apply]

private noncomputable def rowImageEquiv {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) :
    Fin n ≃ (Finset.univ.image x : Finset ℝ) := by
  classical
  let f : Fin n → (Finset.univ.image x : Finset ℝ) := fun i ↦
    ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    apply hx
    exact congrArg Subtype.val hij
  · intro y
    obtain ⟨i, _hi, hxy⟩ := Finset.mem_image.mp y.property
    exact ⟨i, Subtype.ext hxy⟩

/-- An injective real row's CLOSED empirical self-ranks are a permutation of
`1/n, ..., n/n`. This derives the rank identity needed for the smooth Kendall remark,
vdV--Wellner (2023), p. 582, with no rank or probability premise. For `n = 0`
the assertion over `Fin 0` is vacuous; positive-size integration is treated separately. -/
theorem exists_row_rank_permutation {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) :
    ∃ e : Fin n ≃ Fin n, ∀ k : Fin n,
      rowEmpCdf x (x (e k)) = grid n (k.val + 1) := by
  classical
  let s : Finset ℝ := Finset.univ.image x
  have hs : s.card = n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_of_injective (f := x) (s := Finset.univ) hx)
  let order : Fin n ≃o s := s.orderIsoOfFin hs
  let ex : Fin n ≃ s := rowImageEquiv x hx
  let e : Fin n ≃ Fin n := order.toEquiv.trans ex.symm
  have he (k : Fin n) : x (e k) = (order k : ℝ) := by
    change x (ex.symm (order k)) = (order k : ℝ)
    have hv := congrArg Subtype.val (ex.apply_symm_apply (order k))
    change x (ex.symm (order k)) = (order k : ℝ) at hv
    exact hv
  have hcmp (l k : Fin n) : x (e l) ≤ x (e k) ↔ l ≤ k := by
    rw [he l, he k]
    change order l ≤ order k ↔ l ≤ k
    exact map_le_map_iff order
  have hcount (k : Fin n) :
      (∑ i : Fin n, if x i ≤ x (e k) then (1 : ℝ) else 0) =
        ((k.val + 1 : ℕ) : ℝ) := by
    have hI : Finset.univ.filter (fun l : Fin n ↦ l ≤ k) = Finset.Iic k := by
      ext l
      simp
    calc
      _ = ∑ l : Fin n, if x (e l) ≤ x (e k) then (1 : ℝ) else 0 :=
        (e.sum_comp (fun i : Fin n ↦ if x i ≤ x (e k) then (1 : ℝ) else 0)).symm
      _ = ∑ l : Fin n, if l ≤ k then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro l _hl
        simp only [hcmp]
      _ = ((Finset.univ.filter (fun l : Fin n ↦ l ≤ k)).card : ℝ) :=
        Finset.sum_boole (R := ℝ) (fun l : Fin n ↦ l ≤ k) Finset.univ
      _ = ((k.val + 1 : ℕ) : ℝ) := by rw [hI, Fin.card_Iic]
  refine ⟨e, fun k ↦ ?_⟩
  change (n : ℝ)⁻¹ *
      (∑ i : Fin n, if x i ≤ x (e k) then (1 : ℝ) else 0) =
    ((k.val + 1 : ℕ) : ℝ) / (n : ℝ)
  rw [hcount k, div_eq_mul_inv, mul_comm]

/-- The ORIGINAL sine empirical-rank mean is the right Riemann mean for every
injective finite row. This local derivation for vdV--Wellner (2023), p. 582,
uses the proved permutation identity and preserves the empty-row convention. -/
theorem sineRankMean_eq_rightMean {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) : sineRankMean x = sineRightMean n := by
  classical
  obtain ⟨e, he⟩ := exists_row_rank_permutation x hx
  have hsum : (∑ i : Fin n, Real.sin (rowEmpCdf x (x i))) =
      ∑ k : Fin n, Real.sin (grid n (k.val + 1)) := by
    calc
      _ = ∑ k : Fin n, Real.sin (rowEmpCdf x (x (e k))) :=
        (e.sum_comp (fun i : Fin n ↦ Real.sin (rowEmpCdf x (x i)))).symm
      _ = _ := Finset.sum_congr rfl (fun k _hk ↦ congrArg Real.sin (he k))
  exact congrArg (fun v : ℝ ↦ (n : ℝ)⁻¹ * v) hsum

/-- The sine right Riemann mean differs from its uniform population integral by at
most `1/n` for positive `n`. This quantitative local ingredient for vdV--Wellner (2023),
p. 582, follows from sine's Lipschitz bound and adjacent-cell integration; no limit
or Riemann estimate is supplied as an assumption. -/
theorem sineRightMean_error_le {n : ℕ} (hn : 0 < n) :
    |sineRightMean n - ∫ u in (0 : ℝ)..1, Real.sin u| ≤ (n : ℝ)⁻¹ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hnR.le
  have hstep (k : ℕ) : grid n (k + 1) - grid n k = (n : ℝ)⁻¹ := by
    simp only [grid, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring
  have hord (k : ℕ) : grid n k ≤ grid n (k + 1) := by
    linarith [hstep k]
  have hcell (k : ℕ) :
      |(n : ℝ)⁻¹ * Real.sin (grid n (k + 1)) -
        ∫ u in grid n k..grid n (k + 1), Real.sin u| ≤ (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
    have hsin : IntervalIntegrable Real.sin volume (grid n k) (grid n (k + 1)) :=
      Real.lipschitzWith_sin.continuous.intervalIntegrable _ _
    have hEq :
        (∫ u in grid n k..grid n (k + 1), Real.sin (grid n (k + 1)) - Real.sin u) =
          (n : ℝ)⁻¹ * Real.sin (grid n (k + 1)) -
            ∫ u in grid n k..grid n (k + 1), Real.sin u := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hsin,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul, hstep]
    rw [← hEq]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := grid n k) (b := grid n (k + 1)) (C := (n : ℝ)⁻¹)
      (f := fun u : ℝ ↦ Real.sin (grid n (k + 1)) - Real.sin u) (by
        intro u hu
        have hu' : grid n k < u ∧ u ≤ grid n (k + 1) := by
          simpa only [Set.uIoc_of_le (hord k), Set.mem_Ioc] using hu
        have hl : |Real.sin (grid n (k + 1)) - Real.sin u| ≤
            |grid n (k + 1) - u| := by
          simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
            (Real.lipschitzWith_sin.dist_le_mul (grid n (k + 1)) u)
        have hd : |grid n (k + 1) - u| ≤ (n : ℝ)⁻¹ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hu'.2)]
          linarith [hu'.1.le, hstep k]
        simpa only [Real.norm_eq_abs] using hl.trans hd)
    simpa only [Real.norm_eq_abs, hstep, abs_of_nonneg hi] using hb
  have hzero : grid n 0 = 0 := by simp [grid]
  have hone : grid n n = 1 := by
    change (n : ℝ) / (n : ℝ) = 1
    exact div_self (ne_of_gt hnR)
  have hsum : (∑ k ∈ Finset.range n,
      ∫ u in grid n k..grid n (k + 1), Real.sin u) =
        ∫ u in (0 : ℝ)..1, Real.sin u := by
    simpa only [hzero, hone] using
      (intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ grid n k) (n := n) (f := Real.sin)
        (μ := (volume : Measure ℝ))
        (fun k _hk ↦ Real.lipschitzWith_sin.continuous.intervalIntegrable _ _))
  have hsplit : sineRightMean n - (∫ u in (0 : ℝ)..1, Real.sin u) =
      ∑ k ∈ Finset.range n, ((n : ℝ)⁻¹ * Real.sin (grid n (k + 1)) -
        ∫ u in grid n k..grid n (k + 1), Real.sin u) := by
    rw [sineRightMean,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Real.sin (grid n (k + 1))) n]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  rw [hsplit]
  calc
    _ ≤ ∑ k ∈ Finset.range n,
        |(n : ℝ)⁻¹ * Real.sin (grid n (k + 1)) -
          ∫ u in grid n k..grid n (k + 1), Real.sin u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) :=
      Finset.sum_le_sum (fun k _hk ↦ hcell k)
    _ = (n : ℝ)⁻¹ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hnR), one_mul]

/-- For an injective row and positive sample size, the ORIGINAL sine rank mean has
error at most `1/n` from its uniform population integral. This is the deterministic
quantitative ingredient for vdV--Wellner (2023), p. 582, under ONLY injectivity and `n > 0`. -/
theorem sineRankMean_error_le {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (hn : 0 < n) :
    |sineRankMean x - ∫ u in (0 : ℝ)..1, Real.sin u| ≤ (n : ℝ)⁻¹ := by
  rw [sineRankMean_eq_rightMean x hx]
  exact sineRightMean_error_le hn

/-- The literal empty-row empirical CDF is zero. This fixes the finite-size convention
for the smooth Kendall statistic of vdV--Wellner (2023), p. 582, without treating the
zero empirical measure as a probability. -/
theorem rowEmpCdf_zero (x : Fin 0 → ℝ) (t : ℝ) : rowEmpCdf x t = 0 := by
  simp [rowEmpCdf]

/-- The literal empty sine rank mean is zero, preserving the original empty-sum
convention in the finite-row smooth Kendall statistic of vdV--Wellner (2023), p. 582. -/
theorem sineRankMean_zero (x : Fin 0 → ℝ) : sineRankMean x = 0 := by
  simp [sineRankMean]

/-- The ORIGINAL square-root-normalized empty-row sine rank statistic is zero.
This is the separate `n = 0` convention for vdV--Wellner (2023), p. 582, and does not
cancel a zero sample size or invoke an empirical-probability CDF theorem. -/
theorem normalizedSineRankStatistic_zero (x : Fin 0 → ℝ) :
    normalizedSineRankStatistic x = 0 := by
  simp [normalizedSineRankStatistic]

open ProbabilityTheory Filter Topology

/-- The actual atomless uniform probability law used for the smooth Kendall
remark of van der Vaart and Wellner (2023), p. 582. -/
noncomputable abbrev modelLaw : Measure ℝ := SingletonSpikes.uniformLaw

/-- Properness of the actual uniform law for the p. 582 smooth Kendall example. -/
instance isProbabilityMeasure_modelLaw : IsProbabilityMeasure modelLaw := by
  change IsProbabilityMeasure SingletonSpikes.uniformLaw
  infer_instance

/-- Atomlessness of the actual uniform law for the p. 582 smooth Kendall example. -/
instance nullSingletonClass_modelLaw : NullSingletonClass modelLaw := by
  change NullSingletonClass SingletonSpikes.uniformLaw
  infer_instance

/-- The actual GLOBAL CDF of the uniform model for the smooth Kendall remark,
vdV--Wellner (2023), p. 582; it is not replaced by the identity off the support. -/
noncomputable def modelCdf (x : ℝ) : ℝ := cdf modelLaw x

/-- The actual uniform CDF is globally clipped to `[0,1]`, as required for the
bounded raw baseline in Lemma 3.13.15, vdV--Wellner (2023), pp. 576 and 582. -/
theorem modelCdf_eq_clamp (x : ℝ) : modelCdf x = max (min x 1) 0 := by
  exact cdf_volume_restrict_unitInterval x

/-- Continuity of the actual global uniform CDF in the p. 582 smooth example. -/
theorem continuous_modelCdf : Continuous modelCdf := by
  have h : modelCdf = fun x : ℝ ↦ max (min x 1) 0 := funext modelCdf_eq_clamp
  rw [h]
  exact ((continuous_id.min continuous_const).max continuous_const)

/-- The actual uniform CDF has values in `[0,1]` on ALL real inputs. This retains
the bounded raw baseline convention of vdV--Wellner (2023), pp. 576 and 582. -/
theorem modelCdf_mem_Icc (x : ℝ) : modelCdf x ∈ Icc (0 : ℝ) 1 := by
  rw [modelCdf_eq_clamp]
  exact ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩

/-- The uniform CDF equals the identity only on its support, for the p. 582
smooth Kendall model; the global CDF is kept literal. -/
theorem modelCdf_eq_self {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : modelCdf x = x := by
  rw [modelCdf_eq_clamp]
  exact max_min_one_zero_of_mem_Icc hx

/-- The actual uniform support event for the smooth Kendall model,
vdV--Wellner (2023), p. 582. -/
theorem ae_modelLaw_mem_support : ∀ᵐ x ∂modelLaw, x ∈ Icc (0 : ℝ) 1 := by
  change ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), x ∈ Icc (0 : ℝ) 1
  exact ae_restrict_mem measurableSet_Icc

/-- Proper square integrability of the actual sine-of-CDF criterion for the
smooth Kendall remark, vdV--Wellner (2023), p. 582. -/
theorem memLp_modelSine : MemLp (fun x : ℝ ↦ Real.sin (modelCdf x)) 2 modelLaw := by
  apply MemLp.of_bound
    (Real.measurable_sin.comp continuous_modelCdf.measurable).aestronglyMeasurable 1
  exact Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs, Function.comp_apply] using Real.abs_sin_le_one (modelCdf x)

/-- The ACTUAL population centering of the original uniform/sine Kendall
statistic in vdV--Wellner (2023), p. 582. -/
noncomputable def modelPopulationMean : ℝ := ∫ x, Real.sin (modelCdf x) ∂modelLaw

/-- The actual uniform/sine population centering equals its interval integral.
Support equality and endpoint nullity justify the identification for p. 582. -/
theorem modelPopulationMean_eq_interval :
    modelPopulationMean = ∫ u in (0 : ℝ)..1, Real.sin u := by
  have h : (fun x : ℝ ↦ Real.sin (modelCdf x)) =ᵐ[modelLaw] Real.sin := by
    filter_upwards [ae_modelLaw_mem_support] with x hx
    exact congrArg Real.sin (modelCdf_eq_self hx)
  change (∫ x, Real.sin (modelCdf x) ∂modelLaw) = _
  rw [integral_congr_ae h]
  change (∫ x in Icc (0 : ℝ) 1, Real.sin x) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- The ORIGINAL canonical same-row sine Kendall statistic with actual population
centering, vdV--Wellner (2023), p. 582; it is defined on every sample and every `n`. -/
noncomputable def modelStatistic (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  Real.sqrt n * (sineRankMean (fun i : Fin n ↦ ω i) - modelPopulationMean)

/-- Exact centering bridge from the actual uniform statistic to the derived
finite-row statistic, for the smooth Kendall remark, vdV--Wellner (2023), p. 582. -/
theorem modelStatistic_eq_normalized (n : ℕ) (ω : ℕ → ℝ) :
    modelStatistic n ω = normalizedSineRankStatistic (fun i : Fin n ↦ ω i) := by
  simp only [modelStatistic, normalizedSineRankStatistic, modelPopulationMean_eq_interval]

/-- Literal zero-sample value of the ORIGINAL uniform/sine statistic,
vdV--Wellner (2023), p. 582; no empirical probability at zero is invoked. -/
theorem modelStatistic_zero (ω : ℕ → ℝ) : modelStatistic 0 ω = 0 := by
  rw [modelStatistic_eq_normalized]
  exact normalizedSineRankStatistic_zero _

private theorem measurable_selfEmpCdf (n : ℕ) (i : Fin n) :
    Measurable (fun x : Fin n → ℝ ↦ rowEmpCdf x (x i)) := by
  classical
  change Measurable (fun x : Fin n → ℝ ↦
    (n : ℝ)⁻¹ * ∑ j : Fin n, if x j ≤ x i then (1 : ℝ) else 0)
  refine measurable_const.mul (Finset.measurable_sum Finset.univ
    (f := fun j (x : Fin n → ℝ) => if x j ≤ x i then (1 : ℝ) else 0) fun j _ => ?_)
  exact Measurable.ite
    (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i))
    measurable_const measurable_const

/-- Measurability of the ACTUAL adaptive finite-row sine rank average. The
comparisons are same-row comparisons, as in vdV--Wellner (2023), p. 582. -/
theorem measurable_sineRankMean (n : ℕ) :
    Measurable (sineRankMean (n := n)) := by
  classical
  change Measurable (fun x : Fin n → ℝ ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sin (rowEmpCdf x (x i)))
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _hi ↦
    Real.measurable_sin.comp (measurable_selfEmpCdf n i))

/-- Measurability of every ORIGINAL canonical uniform/sine statistic,
vdV--Wellner (2023), p. 582, including `n = 0`. -/
theorem measurable_modelStatistic (n : ℕ) : Measurable (modelStatistic n) := by
  have hrow : Measurable (fun ω : ℕ → ℝ ↦ fun i : Fin n ↦ ω i) := by
    exact Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  exact measurable_const.mul (((measurable_sineRankMean n).comp hrow).sub measurable_const)

/-- ONE countable canonical full event carries both injectivity and support of
ALL observations, for the actual uniform model in vdV--Wellner (2023), p. 582. -/
theorem ae_modelSequence_good :
    ∀ᵐ ω ∂canonLaw modelLaw, Function.Injective ω ∧ ∀ i, ω i ∈ Icc (0 : ℝ) 1 := by
  have hinj : ∀ᵐ ω ∂canonLaw modelLaw, Function.Injective ω := by
    simpa only [canonSample] using ZEstimator.ae_injective_of_noAtoms
      (μ := canonLaw modelLaw) (X := canonSample (𝒳 := ℝ))
      (fun i ↦ measurable_canonSample i)
      (fun i j hij ↦ (iIndepFun_canonSample modelLaw).indepFun hij)
      (fun i ↦ identDistrib_canonSample modelLaw i)
      (fun x ↦ by rw [map_canonSample]; exact measure_singleton x)
  have hsupport : ∀ i : ℕ, ∀ᵐ ω ∂canonLaw modelLaw, ω i ∈ Icc (0 : ℝ) 1 := by
    intro i
    apply ae_of_ae_map (measurable_canonSample (𝒳 := ℝ) i).aemeasurable
    rw [map_canonSample]
    exact ae_modelLaw_mem_support
  filter_upwards [hinj, ae_all_iff.2 hsupport] with ω hi hs
  exact ⟨hi, hs⟩

/-- The original deterministic square-root statistic has error at most
`1/sqrt(n)` for injective rows and positive `n`, from the derived `1/n` rank bound.
This is the quantitative local ingredient for vdV--Wellner (2023), p. 582. -/
theorem abs_normalizedSineRankStatistic_le {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (hn : 0 < n) :
    |normalizedSineRankStatistic x| ≤ (Real.sqrt n)⁻¹ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hnR)
  have hN : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
    (Real.mul_self_sqrt hnR.le).symm
  calc
    |normalizedSineRankStatistic x| =
        Real.sqrt n * |sineRankMean x - ∫ u in (0 : ℝ)..1, Real.sin u| := by
      rw [normalizedSineRankStatistic, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ Real.sqrt n * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (sineRankMean_error_le x hx hn) (Real.sqrt_nonneg _)
    _ = Real.sqrt n * (Real.sqrt n * Real.sqrt n)⁻¹ :=
      congrArg (fun r : ℝ ↦ Real.sqrt n * r⁻¹) hN
    _ = (Real.sqrt n)⁻¹ := by
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- The single common no-ties/support event gives the ORIGINAL normalized bound
for ALL positive sample sizes at once, vdV--Wellner (2023), p. 582. -/
theorem ae_modelStatistic_bound :
    ∀ᵐ ω ∂canonLaw modelLaw, ∀ n : ℕ, 0 < n →
      |modelStatistic n ω| ≤ (Real.sqrt n)⁻¹ := by
  filter_upwards [ae_modelSequence_good] with ω hω
  intro n hn
  rw [modelStatistic_eq_normalized]
  exact abs_normalizedSineRankStatistic_le _ (hω.1.comp Fin.val_injective) hn

/-- The ORIGINAL uniform/sine statistic tends to zero in outer probability by
the explicit rank/Riemann bound, not by a supplied influence limit. This is a scalar
ingredient for the smooth Kendall remark, vdV--Wellner (2023), p. 582. -/
theorem tendsto_measure_modelStatistic {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (canonLaw modelLaw) {ω | ε < |modelStatistic n ω|})
      atTop (𝓝 0) := by
  have hsmall : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hzero : ∀ᶠ n : ℕ in atTop,
      (canonLaw modelLaw) {ω | ε < |modelStatistic n ω|} = 0 := by
    filter_upwards [hsmall.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with n hs hn
    apply measure_mono_null ?_ (ae_iff.1 ae_modelStatistic_bound)
    intro ω hω
    change ¬(∀ m : ℕ, 0 < m → |modelStatistic m ω| ≤ (Real.sqrt m)⁻¹)
    intro hbound
    exact (not_lt_of_ge ((hbound n hn).trans hs.le)) hω
  exact Tendsto.congr' (Filter.EventuallyEq.symm hzero) tendsto_const_nhds

/-- The ACTUAL scalar weak limit of the ORIGINAL centered uniform/sine statistic
is Dirac zero, derived from closed self-ranks and the quantitative Riemann estimate.
This is a scalar ingredient, not the full singleton-process/model certificate for
the smooth Kendall remark, vdV--Wellner (2023), p. 582. -/
theorem weakConv_modelStatistic_dirac :
    WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) modelStatistic atTop (Measure.dirac (0 : ℝ)) := by
  apply (weakConv_dirac_iff (0 : ℝ)).2
  intro ε hε
  simpa only [Real.dist_eq, sub_zero] using tendsto_measure_modelStatistic hε

open scoped ProbabilityTheory ENNReal NNReal

/-- The literal moving tail integral of the sine derivative in the smooth
Kendall influence, vdV--Wellner (2023), p. 582, under the actual uniform law. -/
noncomputable def modelTailCos (x : ℝ) : ℝ :=
  ∫ z in Ici x, Real.cos (modelCdf z) ∂modelLaw

/-- The literal MINUS influence printed in the smooth Kendall remark,
vdV--Wellner (2023), p. 582. The actual global clipped CDF is retained. -/
noncomputable def minusInfluence (x : ℝ) : ℝ :=
  Real.sin (modelCdf x) - modelTailCos x

/-- The PLUS influence consistent with the smooth copula formula,
vdV--Wellner (2023), Corollary 3.13.21, p. 583, in the same uniform/sine model. -/
noncomputable def plusInfluence (x : ℝ) : ℝ :=
  Real.sin (modelCdf x) + modelTailCos x

/-- Exact evaluation of the literal tail integral for ALL real inputs.
The CDF remains clipped off `[0,1]`; this local identity underlies the smooth
influence comparison on pp. 582--583 of vdV--Wellner (2023). -/
theorem modelTailCos_eq (x : ℝ) :
    modelTailCos x = Real.sin 1 - Real.sin (modelCdf x) := by
  have h : (fun z : ℝ ↦ Real.cos (modelCdf z)) =ᵐ[modelLaw] Real.cos := by
    filter_upwards [ae_modelLaw_mem_support] with z hz
    exact congrArg Real.cos (modelCdf_eq_self hz)
  rw [modelTailCos, integral_congr_ae (ae_restrict_of_ae h)]
  change (∫ z in Ici x, Real.cos z ∂volume.restrict (Icc (0 : ℝ) 1)) = _
  rw [Measure.restrict_restrict measurableSet_Ici]
  have hset : Ici x ∩ Icc (0 : ℝ) 1 = Icc (max x 0) 1 := by
    ext z
    simp only [mem_inter_iff, mem_Ici, mem_Icc, max_le_iff]
    tauto
  rw [hset]
  by_cases hx : x ≤ 1
  · rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (max_le hx zero_le_one), integral_cos]
    rw [modelCdf_eq_clamp, min_eq_left hx]
  · have hx' : 1 < x := lt_of_not_ge hx
    have hempty : Icc (max x 0) (1 : ℝ) = ∅ :=
      Icc_eq_empty_of_lt (hx'.trans_le (le_max_left _ _))
    rw [hempty]
    simp only [setIntegral_empty, modelCdf_eq_clamp, min_eq_right hx'.le,
      max_eq_left zero_le_one, sub_self]

/-- Global evaluation of the printed smooth MINUS influence with the ACTUAL
clipped CDF, vdV--Wellner (2023), p. 582. The un-clipped formula is not global. -/
theorem minusInfluence_eq_clipped (x : ℝ) :
    minusInfluence x = 2 * Real.sin (modelCdf x) - Real.sin 1 := by
  rw [minusInfluence, modelTailCos_eq]
  ring

/-- On the actual uniform support the literal printed MINUS influence is
`2 sin(x) - sin(1)`, vdV--Wellner (2023), p. 582. -/
theorem minusInfluence_eq_on_support {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    minusInfluence x = 2 * Real.sin x - Real.sin 1 := by
  rw [minusInfluence_eq_clipped, modelCdf_eq_self hx]

/-- In the actual uniform model the literal PLUS influence is constant, including
off-support inputs through the clipped CDF. This is a local consistency check
against Corollary 3.13.21, vdV--Wellner (2023), p. 583. -/
theorem plusInfluence_eq_const (x : ℝ) : plusInfluence x = Real.sin 1 := by
  rw [plusInfluence, modelTailCos_eq]
  ring

/-- Continuity, hence scalar measurability, of the actual printed MINUS influence
in the uniform example of the smooth remark, vdV--Wellner (2023), p. 582. -/
theorem continuous_minusInfluence : Continuous minusInfluence := by
  have h : minusInfluence = fun x : ℝ ↦ 2 * Real.sin (modelCdf x) - Real.sin 1 :=
    funext minusInfluence_eq_clipped
  rw [h]
  exact (continuous_const.mul (Real.continuous_sin.comp continuous_modelCdf)).sub
    continuous_const

/-- A global bound for the actual printed MINUS influence; the p. 582 uniform
example therefore has proper moments before variance-zero arguments are used. -/
theorem abs_minusInfluence_le (x : ℝ) : |minusInfluence x| ≤ 3 := by
  rw [minusInfluence_eq_clipped]
  calc
    _ ≤ |2 * Real.sin (modelCdf x)| + |Real.sin 1| := abs_sub _ _
    _ ≤ 3 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [Real.abs_sin_le_one (modelCdf x), Real.abs_sin_le_one 1]

/-- Proper square integrability of the literal MINUS influence for the actual
uniform law, in the smooth remark of vdV--Wellner (2023), p. 582. -/
theorem memLp_minusInfluence : MemLp minusInfluence 2 modelLaw := by
  apply MemLp.of_bound continuous_minusInfluence.measurable.aestronglyMeasurable 3
  exact Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs] using abs_minusInfluence_le x

/-- Proper square integrability of the literal PLUS influence in the same
uniform model, consistent with vdV--Wellner (2023), p. 583. -/
theorem memLp_plusInfluence : MemLp plusInfluence 2 modelLaw := by
  have h : plusInfluence = fun _ : ℝ ↦ Real.sin 1 := funext plusInfluence_eq_const
  rw [h]
  exact memLp_const _

/-- The actual uniform law assigns the Lebesgue interval mass to intervals lying
inside `[0,1]`. This supplies positive events for the p. 582 smooth example. -/
theorem modelLaw_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    modelLaw (Icc a b) = ENNReal.ofReal (b - a) := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
  change (volume.restrict (Icc (0 : ℝ) 1)) (Icc a b) = _
  rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub, Real.volume_Icc]

/-- Two separated intervals have ACTUAL positive uniform mass. These are used
to prove positive printed-MINUS variance without numerical sine estimates,
vdV--Wellner (2023), smooth Kendall remark, p. 582. -/
theorem modelLaw_separated_intervals_positive :
    0 < modelLaw (Icc (0 : ℝ) (1 / 4)) ∧
      0 < modelLaw (Icc (3 / 4 : ℝ) 1) := by
  constructor
  · rw [modelLaw_Icc (by norm_num) (by norm_num)]
    norm_num
  · rw [modelLaw_Icc (by norm_num) (by norm_num)]
    norm_num

/-- Sine is strictly increasing on the actual uniform support. This local fact
provides the separated influence ranges for vdV--Wellner (2023), p. 582. -/
theorem strictMonoOn_sin_unitInterval : StrictMonoOn Real.sin (Icc (0 : ℝ) 1) := by
  apply Real.strictMonoOn_sin.mono
  intro x hx
  exact ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.two_le_pi]⟩

/-- The literal printed MINUS influence is not almost surely ANY constant under
the ACTUAL uniform law. Positive separated interval masses, not a supplied
variance condition, prove this local p. 582 witness. -/
theorem minusInfluence_not_ae_constant (c : ℝ) :
    ¬∀ᵐ x ∂modelLaw, minusInfluence x = c := by
  intro h
  have hq : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  by_cases hc : c ≤ minusInfluence (1 / 4)
  · have hsub : Icc (3 / 4 : ℝ) 1 ⊆ {x | ¬minusInfluence x = c} := by
      intro x hx
      have hx0 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      have hs : Real.sin (1 / 4 : ℝ) < Real.sin x :=
        strictMonoOn_sin_unitInterval hq hx0 (by linarith [hx.1])
      have hm : minusInfluence (1 / 4) < minusInfluence x := by
        rw [minusInfluence_eq_on_support hq, minusInfluence_eq_on_support hx0]
        linarith
      exact ne_of_gt (hc.trans_lt hm)
    exact (ne_of_gt modelLaw_separated_intervals_positive.2)
      (measure_mono_null hsub (ae_iff.1 h))
  · have hsub : Icc (0 : ℝ) (1 / 4) ⊆ {x | ¬minusInfluence x = c} := by
      intro x hx
      have hx0 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
      have hs : Real.sin x ≤ Real.sin (1 / 4 : ℝ) :=
        strictMonoOn_sin_unitInterval.monotoneOn hx0 hq hx.2
      have hm : minusInfluence x ≤ minusInfluence (1 / 4) := by
        rw [minusInfluence_eq_on_support hx0, minusInfluence_eq_on_support hq]
        linarith
      exact ne_of_lt (hm.trans_lt (lt_of_not_ge hc))
    exact (ne_of_gt modelLaw_separated_intervals_positive.1)
      (measure_mono_null hsub (ae_iff.1 h))

/-- Strict positivity of the ACTUAL MINUS-influence variance, after proper
square integrability. This is a local ingredient for the smooth Kendall
counterexample in vdV--Wellner (2023), p. 582, not a variance premise. -/
theorem variance_minusInfluence_pos : 0 < Var[minusInfluence; modelLaw] := by
  have hne : Var[minusInfluence; modelLaw] ≠ 0 := by
    intro hzero
    exact minusInfluence_not_ae_constant _
      (ae_eq_integral_of_variance_eq_zero memLp_minusInfluence hzero)
  exact lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hne)

/-- The actual PLUS influence has centered variance zero in the same model,
consistent with the positive derivative formula of vdV--Wellner (2023), p. 583. -/
theorem variance_plusInfluence_zero : Var[plusInfluence; modelLaw] = 0 := by
  have h : plusInfluence = fun _ : ℝ ↦ Real.sin 1 := funext plusInfluence_eq_const
  rw [h]
  simp [ProbabilityTheory.variance, ProbabilityTheory.evariance]

/-- The NONNEGATIVE-real variance parameter is derived from the actual proper
MINUS influence of the smooth remark, vdV--Wellner (2023), p. 582. -/
noncomputable def wrongVariance : ℝ≥0 := (Var[minusInfluence; modelLaw]).toNNReal

/-- The actual printed-MINUS Gaussian variance parameter is strictly positive;
no nondegeneracy premise is added to the p. 582 model. -/
theorem wrongVariance_pos : 0 < wrongVariance := by
  exact Real.toNNReal_pos.2 variance_minusInfluence_pos

/-- The actual centered Gaussian law with the variance prescribed by the printed
smooth MINUS influence, vdV--Wellner (2023), p. 582. -/
noncomputable def wrongLaw : Measure ℝ := gaussianReal 0 wrongVariance

/-- Properness of the actual wrong Gaussian marginal specified by the p. 582
printed smooth influence. -/
instance isProbabilityMeasure_wrongLaw : IsProbabilityMeasure wrongLaw := by
  change IsProbabilityMeasure (gaussianReal 0 wrongVariance)
  infer_instance

/-- Gaussianity of the actual variance-matched law; this is derived from its
explicit Gaussian definition for the smooth p. 582 marginal. -/
instance isGaussian_wrongLaw : IsGaussian wrongLaw := by
  change IsGaussian (gaussianReal 0 wrongVariance)
  infer_instance

/-- The explicitly constructed p. 582 wrong Gaussian is centered. -/
theorem integral_wrongLaw_id : (∫ x : ℝ, x ∂wrongLaw) = 0 := by
  exact integral_id_gaussianReal

/-- Its variance is THAT actual proper MINUS-influence variance, not an
unrelated Gaussian parameter, for vdV--Wellner (2023), p. 582. -/
theorem variance_wrongLaw_id : Var[id; wrongLaw] = Var[minusInfluence; modelLaw] := by
  change Var[id; gaussianReal 0 wrongVariance] = _
  rw [variance_id_gaussianReal]
  change ((Var[minusInfluence; modelLaw]).toNNReal : ℝ) = _
  exact Real.coe_toNNReal _ (variance_nonneg _ _)

/-- The variance-matched centered Gaussian is not Dirac zero in the actual
uniform/sine model of the smooth Kendall remark, vdV--Wellner (2023), p. 582. -/
theorem wrongLaw_ne_dirac : wrongLaw ≠ Measure.dirac (0 : ℝ) := by
  exact gaussianReal_ne_dirac (ne_of_gt wrongVariance_pos) 0

/-- The ORIGINAL scalar statistic cannot have the printed-MINUS Gaussian law:
its actual rank/Riemann limit is Dirac zero and the variance-matched Gaussian is
nondegenerate. This scalar ingredient for vdV--Wellner (2023), p. 582, does not
by itself certify the full singleton-process or smooth-model hypotheses. -/
theorem not_weakConv_modelStatistic_wrongLaw :
    ¬WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) modelStatistic atTop wrongLaw := by
  intro h
  exact wrongLaw_ne_dirac (WeakConv.unique weakConv_modelStatistic_dirac h).symm

end EmpiricalProcess.RandomEmpirical.SmoothKendallSign
