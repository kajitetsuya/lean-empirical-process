/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKSourceBootstrap
import EmpiricalProcess.Literature.CCKSourceCovering
import EmpiricalProcess.Literature.CCKOrdinaryApproximation
import EmpiricalProcess.Literature.CCKJointSparseExample
import EmpiricalProcess.Literature.CCKSigmaExample

/-!
# Native-source CCK couplings on a distinct uncountable class

For CCK (2016), Definition 2.1 and conditions (A)–(C), p. 3635, the sparse
interval slope class has native internal-cover constants A12,v1 and envelope
Lq norm1. The source-input consumers therefore use packing constant24.
The ordinary and bootstrap statistics have the same pinned folded Gaussian
target. Ordinary randomization gives its marginal law on data^n×I; the bootstrap
couplings retain their data-times-target joint laws. The supplied grid and
each consumer's stated numerical sample conditions are discharged.
-/

namespace EmpiricalProcess.CCKSourceSparseExample

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric CCKModuli
  CCKPopulationNet CCKPopulationModulus CCKBootstrapRates CCKSigmaCoupling
  CCKJointApproximation CCKAllPairsModulus CCKSigmaExample CCKBootstrapRateExample
  CCKBootstrap CCKEmpiricalBootstrap CCKEmpiricalBootstrapCoupling SupremumGaussianApprox
  CCKEnvelopeEfronRates CCKEnvelopeEfronExact CCKEnvelopeRates
  CCKEfronPaper CCKMultiplierCoupling CCKJointSparseExample
  CCKSourceInputs CCKSourceBootstrap CCKSourceCovering
open scoped ENNReal NNReal unitInterval

local notation "Slope" => (Subtype fun t : ℝ => -1 ≤ t ∧ t ≤ 1)

private instance : Nonempty Slope := ⟨⟨0, by constructor <;> norm_num⟩⟩

private theorem abs_slope_le (t : Slope) : |t.1| ≤ 1 := abs_le.2 t.2

private theorem abs_slopeClass_le (t : Slope) (x : ℝ) : |slopeClass t x| ≤ 1 := by
  rw [slopeClass, abs_mul]
  exact (mul_le_mul (abs_slope_le t) (abs_rateClip_le x) (abs_nonneg _) zero_le_one).trans
    (by norm_num)

private theorem measurable_slopeClass (t : Slope) : Measurable (slopeClass t) :=
  measurable_const.mul measurable_rateClip

private theorem integrable_sparse (f : ℝ → ℝ) : Integrable f sparseRad := by
  unfold sparseRad
  exact (integrable_dirac (by simp)).smul_measure_nnreal.add_measure
    (((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure_nnreal)

private theorem integral_sparse (f : ℝ → ℝ) :
    ∫ x, f x ∂sparseRad = (15 / 16 : ℝ) * f 0 + (f 1 + f (-1)) / 32 := by
  rw [sparseRad, integral_add_measure (integrable_dirac (by simp)).smul_measure_nnreal
    (((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure_nnreal),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, integral_dirac]
  simp only [NNReal.smul_def, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one, smul_eq_mul]
  ring

private theorem integral_slope (t : Slope) : ∫ x, slopeClass t x ∂sparseRad = 0 := by
  rw [integral_sparse]
  norm_num [slopeClass, rateClip]

private theorem integral_slope_sq (t : Slope) :
    ∫ x, slopeClass t x ^ 2 ∂sparseRad = t.1 ^ 2 / 16 := by
  rw [integral_sparse]
  norm_num [slopeClass, rateClip]
  ring

private theorem slope_second_le (t : Slope) :
    ∫ x, slopeClass t x ^ 2 ∂sparseRad ≤ (4⁻¹ : ℝ) ^ 2 := by
  rw [integral_slope_sq]
  nlinarith [(sq_le_one_iff_abs_le_one t.1).2 (abs_slope_le t)]

private theorem slope_third_le (t : Slope) :
    ∫ x, |slopeClass t x| ^ 3 ∂sparseRad ≤ (4⁻¹ : ℝ) ^ 2 * 1 := by
  rw [integral_sparse]
  norm_num [slopeClass, rateClip]
  have h := pow_le_pow_left₀ (abs_nonneg t.1) (abs_slope_le t) 3
  norm_num at h
  nlinarith

private theorem slope_fourth_le (t : Slope) :
    ∫ x, slopeClass t x ^ 4 ∂sparseRad ≤ (4⁻¹ : ℝ) ^ 2 * 1 ^ 2 := by
  rw [integral_sparse]
  norm_num [slopeClass, rateClip]
  have ht2 : t.1 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t.1).2 (abs_slope_le t)
  have h4 := pow_le_pow_left₀ (sq_nonneg t.1) ht2 2
  nlinarith

private theorem memLp_slope (t : Slope) : MemLp (slopeClass t) 2 sparseRad :=
  (memLp_const (1 : ℝ)).of_le (measurable_slopeClass t).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one]
      exact abs_slopeClass_le t x)

private theorem eLpNorm_slope_sub (s t : Slope) :
    eLpNorm (slopeClass s - slopeClass t) 2 sparseRad = ENNReal.ofReal (|s.1 - t.1| / 4) := by
  rw [eLpNorm_two_eq_ofReal_sqrt ((memLp_slope s).sub (memLp_slope t))]
  have hi : (∫ x, (slopeClass s x - slopeClass t x) ^ 2 ∂sparseRad) = (s.1 - t.1) ^ 2 / 16 := by
    rw [integral_sparse]
    norm_num [slopeClass, rateClip, Pi.sub_apply]
    ring
  simp only [Pi.sub_apply]
  rw [hi, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs,
    show √(16 : ℝ) = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]]

private theorem isVCType_slopeClass : IsVCType (range slopeClass) (fun _ => 1) 6 1 := by
  have h := isVCType_of_lipschitz_param (𝒳 := ℝ) (Θ := Metric.closedBall (0 : Fin 1 → ℝ) 1)
    (θ₀ := 0) (R := 1) (fun θ hθ => mem_closedBall_iff_norm.1 hθ)
    (f := fun θ x => θ 0 * rateClip x) (fun _ _ => measurable_const.mul measurable_rateClip)
    (F := fun _ => 1) measurable_const
    (fun θ _ θ' _ x => by
      have hi := norm_le_pi_norm (θ - θ') 0
      rw [Real.norm_eq_abs, Pi.sub_apply] at hi
      rw [← sub_mul, abs_mul, mul_one]
      exact (mul_le_mul hi (abs_rateClip_le x) (abs_nonneg _) (norm_nonneg _)).trans
        (by rw [mul_one]))
    (G := fun _ => 1) measurable_const (fun _ => by simp)
  simp only [Nat.cast_one] at h
  refine h.mono ?_
  rintro _ ⟨t, rfl⟩
  refine ⟨fun _ => t.1, ?_, rfl⟩
  rw [mem_closedBall_iff_norm, sub_zero]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by
    rw [Real.norm_eq_abs]
    exact abs_slope_le t

private theorem hasJointApproximation_slopeClass :
    HasJointApproximation slopeClass (fun t : Slope => t.1) := by
  obtain ⟨D, hD, hdense⟩ := TopologicalSpace.exists_countable_dense Slope
  refine ⟨D, hD, fun t => ?_⟩
  obtain ⟨a, haD, ha⟩ := mem_closure_iff_seq_limit.1 (hdense.closure_eq ▸ mem_univ t)
  have ht : Tendsto (fun k => (a k).1) atTop (𝓝 t.1) :=
    (continuous_subtype_val.tendsto t).comp ha
  exact ⟨fun k => ⟨a k, haD k⟩, fun x => ht.mul_const (rateClip x), ht⟩

private theorem isGaussianProcess_slope :
    IsGaussianProcess (fun t : Slope => fun ω : ℝ => t.1 * ω)
      (gaussianReal 0 (16⁻¹ : ℝ≥0)) := by
  have h : IsGaussianProcess (fun _ : Slope => fun ω : ℝ => ω)
      (gaussianReal 0 (16⁻¹ : ℝ≥0)) := by
    constructor
    intro J
    let L : ℝ →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
    exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 (16⁻¹ : ℝ≥0))).map L
  exact h.smul fun t => t.1

private theorem mean_slope_gaussian (t : Slope) :
    ∫ ω, t.1 * ω ∂gaussianReal 0 (16⁻¹ : ℝ≥0) = 0 := by
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

private theorem covariance_slope (s t : Slope) :
    cov[fun ω : ℝ => s.1 * ω, fun ω : ℝ => t.1 * ω; gaussianReal 0 (16⁻¹ : ℝ≥0)] =
      ∫ x, slopeClass s x * slopeClass t x ∂sparseRad -
        (∫ x, slopeClass s x ∂sparseRad) * ∫ x, slopeClass t x ∂sparseRad := by
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_self (X := fun ω : ℝ => ω) measurable_id.aemeasurable,
    variance_fun_id_gaussianReal, integral_slope, integral_slope, zero_mul, sub_zero,
    integral_sparse]
  norm_num [slopeClass, rateClip]
  ring

private theorem uniformContinuous_slope :
    HasUniformL2ContinuousPaths sparseRad slopeClass (fun ω : ℝ => fun t : Slope => t.1 * ω)
      (gaussianReal 0 (16⁻¹ : ℝ≥0)) := by
  apply ae_of_all
  intro ω ε hε
  let δ := ε / (4 * (|ω| + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, fun s t hst => ?_⟩
  rw [eLpNorm_slope_sub] at hst
  have hd : |s.1 - t.1| / 4 < δ := (ENNReal.ofReal_lt_ofReal_iff hδ).1 hst
  rw [← sub_mul, abs_mul]
  have hm := mul_lt_mul_of_pos_right (show |s.1 - t.1| < 4 * δ by linarith)
    (show 0 < |ω| + 1 by positivity)
  have he : 4 * δ * (|ω| + 1) = ε := by
    dsimp [δ]
    field_simp [show |ω| + 1 ≠ 0 by positivity]
  nlinarith [abs_nonneg (s.1 - t.1)]

private theorem shiftedSup_slope (a : ℝ) :
    shiftedSup (fun t : Slope => t.1) (fun t : Slope => t.1 * a) = |1 + a| := by
  have hupper : ∀ t : Slope, t.1 + t.1 * a ≤ |1 + a| := by
    intro t
    calc t.1 + t.1 * a = t.1 * (1 + a) := by ring
      _ ≤ |t.1 * (1 + a)| := le_abs_self _
      _ ≤ |1 + a| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_slope_le t)
  have hb : BddAbove (range fun t : Slope => t.1 + t.1 * a) := by
    refine ⟨|1 + a|, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hupper t
  unfold shiftedSup
  refine le_antisymm (ciSup_le hupper) ?_
  by_cases ha : 0 ≤ 1 + a
  · have h := le_ciSup hb (⟨1, by constructor <;> norm_num⟩ : Slope)
    simpa [abs_of_nonneg ha] using h
  · have h := le_ciSup hb (⟨-1, by constructor <;> norm_num⟩ : Slope)
    change (-1 : ℝ) + (-1) * a ≤ _ at h
    rw [abs_of_neg (lt_of_not_ge ha)]
    linarith only [h]

private def slopeNet (n : ℕ) (hn : 0 < n) (j : Fin (2 * n + 1)) : Slope :=
  ⟨-1 + (j : ℝ) / n, by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hj : (j : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (Nat.le_of_lt_succ j.isLt)
    constructor
    · have : (0 : ℝ) ≤ (j : ℝ) / n := by positivity
      linarith
    · have : (j : ℝ) / n ≤ 2 := (div_le_iff₀ hn').2 (by linarith)
      linarith⟩

private theorem slopeNet_approximates (n : ℕ) (hn : 0 < n) (t : Slope) :
    ∃ j : Fin (2 * n + 1), |t.1 - (slopeNet n hn j).1| ≤ (n : ℝ)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let k := ⌊(n : ℝ) * (t.1 + 1)⌋₊
  have hx : 0 ≤ (n : ℝ) * (t.1 + 1) := mul_nonneg hn'.le (by linarith [t.2.1])
  have hlo : (k : ℝ) ≤ (n : ℝ) * (t.1 + 1) := Nat.floor_le hx
  have hhi : (n : ℝ) * (t.1 + 1) < k + 1 := Nat.lt_floor_add_one _
  have hk : k ≤ 2 * n := by
    have hnt := mul_le_mul_of_nonneg_left t.2.2 hn'.le
    have : (k : ℝ) ≤ (2 * n : ℕ) := by push_cast; nlinarith
    exact_mod_cast this
  let j : Fin (2 * n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  refine ⟨j, ?_⟩
  change |t.1 - (-1 + (k : ℝ) / n)| ≤ (n : ℝ)⁻¹
  have hkn : (k : ℝ) / n ≤ t.1 + 1 := (div_le_iff₀ hn').2 (by nlinarith)
  rw [abs_of_nonneg (by linarith)]
  have hround : t.1 + 1 - (k : ℝ) / n < 1 / (n : ℝ) := by
    apply (lt_div_iff₀ hn').2
    rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
    nlinarith
  calc t.1 - (-1 + (k : ℝ) / n) = t.1 + 1 - (k : ℝ) / n := by ring
    _ ≤ (n : ℝ)⁻¹ := by simpa only [one_div] using hround.le

private theorem eventually_slope_sample_bounds :
    ∃ N : ℕ, ∀ n, N ≤ n → 0 < n ∧
      (34 * cckKn (2 * n + 1) n 24 1 (4⁻¹ : ℝ) 1) ^ 3 ≤ n ∧
        etaConst * (34 * cckKn (2 * n + 1) n 24 1 (4⁻¹ : ℝ) 1) ≤ n := by
  have hlog1 : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
  have hlinear := (tendsto_order.1 (hlog1.const_mul (etaConst * 102))).2 1 (by norm_num)
  have hlog : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have hsmall := (tendsto_order.1 hlog).2 (1 / 102) (by norm_num)
  have hlarge : ∀ᶠ n : ℕ in atTop, Real.log 96 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((hsmall.and hlarge).and hlinear).and
    (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hn0⟩ := hN n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_iff.mpr hn0)
  have hln : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h3n : Real.log 3 ≤ Real.log n := (Real.log_le_log (by norm_num)
    (by norm_num : (3 : ℝ) ≤ 96)).trans h2
  have hm : Real.log (2 * n + 1 : ℕ) ≤ 2 * Real.log n := by
    calc Real.log (2 * n + 1 : ℕ) ≤ Real.log (3 * (n : ℝ)) :=
        Real.log_le_log (by positivity) (by push_cast; linarith)
      _ = Real.log 3 + Real.log n := Real.log_mul (by norm_num) hn'.ne'
      _ ≤ _ := by linarith
  have hk : cckKn (2 * n + 1) n 24 1 (4⁻¹ : ℝ) 1 ≤ 3 * Real.log n := by
    have he : (24 : ℝ) * 1 / 4⁻¹ = 96 := by norm_num
    simp only [cckKn, one_mul, he, max_eq_left h2]
    linarith
  have hk0 : 0 ≤ cckKn (2 * n + 1) n 24 1 (4⁻¹ : ℝ) 1 :=
    zero_le_one.trans (one_le_cckKn (by linarith [Real.exp_one_lt_d9]) le_rfl
      (by norm_num) (by norm_num))
  refine ⟨hn0, ?_, ?_⟩
  · have hpos : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn' _
    rw [div_lt_iff₀ hpos] at h1
    calc (34 * cckKn (2 * n + 1) n 24 1 (4⁻¹ : ℝ) 1) ^ 3 ≤
          ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 3
      _ = n := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  · have he : etaConst * (102 * Real.log n) / n < 1 := by
      convert h3 using 1; ring
    have hsmall' := (div_le_one hn').mp he.le
    have hη : 0 ≤ etaConst := zero_le_one.trans CCKBootstrapRates.one_le_etaConst
    exact (mul_le_mul_of_nonneg_left
      (show 34 * cckKn (2 * n + 1) n 24 1 (4⁻¹ : ℝ) 1 ≤ 102 * Real.log n by nlinarith)
      hη).trans hsmall'

private theorem map_slope_sup :
    (gaussianReal 0 (16⁻¹ : ℝ≥0)).map (fun ω => shiftedSup (fun t : Slope => t.1)
      (fun t : Slope => t.1 * ω)) =
        (gaussianReal 0 (16⁻¹ : ℝ≥0)).map (fun ω => |1 + ω|) := by
  congr 1
  funext ω
  exact shiftedSup_slope ω

/-- The distinct uncountable sparse slope class satisfies the NATIVE internal
open-cover condition of CCK (2016), Definition 2.1, p. 3635, over every finitely
discrete probability law, with A12,v1. Its global envelope is1. The factor12
is a sufficient covering constant, not a claim of an optimal constant. -/
theorem hasSourceVCType_slopeClass :
    HasSourceVCType (range slopeClass) (fun _ => 1) 12 1 := by
  have h := hasSourceVCType_of_isVCType isVCType_slopeClass (by norm_num)
    measurable_const (by rintro _ ⟨t, rfl⟩; exact measurable_slopeClass t)
  simpa only [show (2 : ℝ) * 6 = 12 by norm_num] using h

/-- The source envelope norm in CCK (2016), condition (C), p. 3635, is
exactly1 for every real q≥4 in the sparse slope model. This is a genuine Lq
norm statement under its actual probability law, rather than a supplied
integrability or moment hypothesis. -/
theorem envelopeNorm_sparse (q : ℝ) (hq : 4 ≤ q) :
    eLpNorm (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal q) sparseRad = 1 := by
  have hq0 : 0 < q := by linarith
  rw [eLpNorm_const' (1 : ℝ) (by positivity) ENNReal.ofReal_ne_top]
  simp

/-- CCK (2016), Theorem 2.3, p. 3637, applied through the native-source
covering/q≥4 consumer to the DISTINCT UNCOUNTABLE sparse interval slope class.
All hypotheses are discharged, including source(A), every finitely discrete
probability cover, the actual envelope norm, and eventual numerical bounds.
The output joint law is data^n times the law of |1+N(0,variance1/16)|. The grid
is supplied and need not be a minimal shift cover; packing24 and stronger34K
sample conditions remain visible, so literal source admissibility is not asserted. -/
theorem exists_efronSup_coupled_source_sparse {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ W : ((Fin n → ℝ) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
        (efronSpace sparseRad n).map (fun ω => (ω.1.1, W ω)) =
          (Measure.pi fun _ : Fin n => sparseRad).prod
            ((gaussianReal 0 (16⁻¹ : ℝ≥0)).map (fun z => |1 + z|)) ∧
        (efronSpace sparseRad n).real {ω |
            4 * (2 * (n : ℝ)⁻¹) +
            (5 * (subGaussianConst.{0, 0} : ℝ) + 2) * ((4⁻¹ : ℝ) * (√(n : ℝ))⁻¹) *
              √(cckKn (2 * n + 1) n 24 1 (4⁻¹ : ℝ) 1) +
            2 * efronTailRateConst.{0} *
              cckDelta3 1 (4⁻¹ : ℝ) (34 * cckKn (2 * n + 1) n 24 1 (4⁻¹ : ℝ) 1) γ 4 n <
                |efronSupMap (fun t : Slope => t.1) slopeClass ω.1 - W ω|} ≤
          (4 + CCKNonnegSums.nonnegDevConst 1 (4 / 3)) * γ + efronSmallSampleConst / n +
            (n : ℝ)⁻¹ := by
  obtain ⟨N, hN⟩ := eventually_slope_sample_bounds
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn0, hKn, hnL⟩ := hN n hn
  have : NeZero n := ⟨hn0.ne'⟩
  have hA : Real.exp 1 ≤ 12 := by linarith [Real.exp_one_lt_d9]
  obtain ⟨W, hW, hlaw, hbad⟩ :=
    exists_efronSup_coupled_of_sourceInputs (μ := sparseRad)
      (Q := gaussianReal 0 (16⁻¹ : ℝ≥0)) (n := n) (f := slopeClass)
      measurable_slopeClass (F := fun _ => 1) measurable_const (fun _ => zero_le_one)
      abs_slopeClass_le (q := 4) (by norm_num) one_pos
      (by rw [envelopeNorm_sparse 4 (by norm_num)]; norm_num)
      (sig := (4⁻¹ : ℝ)) (by norm_num) (by norm_num)
      slope_second_le slope_third_le slope_fourth_le hA le_rfl
      hasSourceVCType_slopeClass (c := fun t : Slope => t.1) (slopeNet n hn0)
      (slopeNet_approximates n hn0) (by norm_num at hKn ⊢; exact hKn) hγ hγ1
      isGaussianProcess_slope mean_slope_gaussian covariance_slope
      hasJointApproximation_slopeClass uniformContinuous_slope
  exact ⟨W, hW, by rwa [map_slope_sup] at hlaw, by norm_num at hbad ⊢; exact hbad⟩

/-- CCK (2016), Theorem 2.2, p. 3637, applied through the native-source
covering/q≥4 consumer to the DISTINCT UNCOUNTABLE sparse interval slope class.
All hypotheses are discharged, including source(A), every finitely discrete
probability cover, the actual envelope norm, and eventual numerical bounds.
The output joint law is data^n times the law of |1+N(0,variance1/16)|. The grid
is supplied and need not be a minimal shift cover; packing24 and stronger34K
sample conditions remain visible, so literal source admissibility is not asserted. -/
theorem exists_multiplierSup_coupled_source_sparse {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ W : ((Fin n → ℝ) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
        (multiplierSpace sparseRad n).map (fun ω => (ω.1.1, W ω)) =
          (Measure.pi fun _ : Fin n => sparseRad).prod
            ((gaussianReal 0 (16⁻¹ : ℝ≥0)).map (fun z => |1 + z|)) ∧
        (multiplierSpace sparseRad n).real {ω |
            2 * (2 * (n : ℝ)⁻¹) +
            (5 * (subGaussianConst.{0, 0} : ℝ) + 2) * ((4⁻¹ : ℝ) * (√(n : ℝ))⁻¹) *
              √(cckKn (2 * n + 1) n 24 1 (4⁻¹ : ℝ) 1) +
            envMultRateConst.{0} *
              cckDelta2 1 (4⁻¹ : ℝ) (34 * cckKn (2 * n + 1) n 24 1 (4⁻¹ : ℝ) 1) γ 4 n <
                |shiftedSup (fun t : Slope => t.1)
                  (fun t => multiplierProc ω.1.1 slopeClass t ω.1.2) - W ω|} ≤
          2 * γ + 4 / n + (n : ℝ)⁻¹ := by
  obtain ⟨N, hN⟩ := eventually_slope_sample_bounds
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn0, hKn, hnL⟩ := hN n hn
  have : NeZero n := ⟨hn0.ne'⟩
  have hA : Real.exp 1 ≤ 12 := by linarith [Real.exp_one_lt_d9]
  obtain ⟨W, hW, hlaw, hbad⟩ :=
    exists_multiplierSup_coupled_of_sourceInputs (μ := sparseRad)
      (Q := gaussianReal 0 (16⁻¹ : ℝ≥0)) (n := n) (f := slopeClass)
      measurable_slopeClass (F := fun _ => 1) measurable_const (fun _ => zero_le_one)
      abs_slopeClass_le (q := 4) (by norm_num) one_pos
      (by rw [envelopeNorm_sparse 4 (by norm_num)]; norm_num)
      (sig := (4⁻¹ : ℝ)) (by norm_num) (by norm_num)
      slope_second_le slope_fourth_le hA le_rfl hasSourceVCType_slopeClass
      (c := fun t : Slope => t.1) (slopeNet n hn0) (slopeNet_approximates n hn0)
      (by norm_num at hnL ⊢; exact hnL) hγ hγ1
      isGaussianProcess_slope mean_slope_gaussian covariance_slope
      hasJointApproximation_slopeClass uniformContinuous_slope
  exact ⟨W, hW, by rwa [map_slope_sup] at hlaw, by norm_num at hbad ⊢; exact hbad⟩


private theorem ordinary_slope_statistic (n : ℕ) (y : Fin n → ℝ) :
    shiftedSup (fun t : Slope => t.1) (fun t => empProc sparseRad (slopeClass t) y) =
      |1 + (√(n : ℝ))⁻¹ * ∑ i, rateClip (y i)| := by
  rw [← shiftedSup_slope ((√(n : ℝ))⁻¹ * ∑ i, rateClip (y i))]
  congr 1
  funext t
  unfold empProc
  rw [integral_slope]
  simp only [sub_zero, slopeClass, ← Finset.mul_sum]
  ring

private theorem eventually_ordinary_slope_sample :
    ∃ N : ℕ, ∀ n, N ≤ n → 0 < n ∧ cckKn (2 * n + 1) n 12 1 (4⁻¹ : ℝ) 1 ^ 3 ≤ n := by
  obtain ⟨N, hN⟩ := eventually_slope_sample_bounds
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn0, hKn, _⟩ := hN n hn
  have hA12 : Real.exp 1 ≤ 12 := by linarith [Real.exp_one_lt_d9]
  have hA24 : Real.exp 1 ≤ 24 := by linarith [Real.exp_one_lt_d9]
  have hK12 : 0 ≤ cckKn (2 * n + 1) n 12 1 (4⁻¹ : ℝ) 1 :=
    zero_le_one.trans (one_le_cckKn hA12 le_rfl (by norm_num) (by norm_num))
  have hK24 : 0 ≤ cckKn (2 * n + 1) n 24 1 (4⁻¹ : ℝ) 1 :=
    zero_le_one.trans (one_le_cckKn hA24 le_rfl (by norm_num) (by norm_num))
  have hle : cckKn (2 * n + 1) n 12 1 (4⁻¹ : ℝ) 1 ≤
      cckKn (2 * n + 1) n 24 1 (4⁻¹ : ℝ) 1 := by
    unfold cckKn
    simp only [one_mul]
    exact add_le_add le_rfl (max_le_max le_rfl
      (Real.log_le_log (by norm_num) (by norm_num)))
  have hle34 : cckKn (2 * n + 1) n 12 1 (4⁻¹ : ℝ) 1 ≤
      34 * cckKn (2 * n + 1) n 24 1 (4⁻¹ : ℝ) 1 := by linarith
  exact ⟨hn0, (pow_le_pow_left₀ hK12 hle34 3).trans hKn⟩

/-- A fully discharged ordinary CCK (2016), Theorem 2.1, p. 3636, coupling
for the DISTINCT UNCOUNTABLE interval class f_t=t*clip and B(t)=t. Sparse
atomic data have b1,sigma1/4,q4 and native internal-cover constant A12,v1.
The original full empirical supremum equals the displayed data-dependent
folded normalized sum. The target is |1+N(0,variance1/16)|. The single
threshold N works for every 0<gamma≤1; every source input and the eventual
SOURCE K³≤n premise is proved. A fresh uniform on data^n×I supplies the
measurable coupling. Its Gaussian-supremum law is a MARGINAL, with no
independence of W from the original data asserted. The supplied grid need
not minimize the shift-cover count, and constants are not claimed optimal. -/
theorem exists_ordinarySup_coupled_source_sparse :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      ∃ W : (Fin n → ℝ) × I → ℝ, Measurable W ∧
        ((Measure.pi fun _ : Fin n => sparseRad).prod (volume : Measure I)).map W =
          (gaussianReal 0 (16⁻¹ : ℝ≥0)).map (fun z => |1 + z|) ∧
        ((Measure.pi fun _ : Fin n => sparseRad).prod (volume : Measure I)).real {ω |
          CCKOrdinaryApproximation.ordinaryCouplingConst.{0, 0} 4 *
            ((n : ℝ)⁻¹ + CCKOrdinaryApproximation.sourceDelta1 1 (4⁻¹ : ℝ)
              (cckKn (2 * n + 1) n 12 1 (4⁻¹ : ℝ) 1) γ 4 n) <
            |(|1 + (√(n : ℝ))⁻¹ * ∑ i, rateClip (ω.1 i)|) - W ω|} ≤
          CCKOrdinaryApproximation.ordinaryCouplingConst.{0, 0} 4 * (γ + (n : ℝ)⁻¹) := by
  obtain ⟨N, hN⟩ := eventually_ordinary_slope_sample
  refine ⟨N, fun n hn γ hγ hγ1 => ?_⟩
  obtain ⟨hn0, hSample⟩ := hN n hn
  have hA12 : Real.exp 1 ≤ 12 := by linarith [Real.exp_one_lt_d9]
  obtain ⟨W, hW, hlaw, hbad⟩ :=
    CCKOrdinaryApproximation.exists_ordinarySup_coupled_of_sourceInputs sparseRad
      (Q := gaussianReal 0 (16⁻¹ : ℝ≥0)) (f := slopeClass) measurable_slopeClass
      (F := fun _ => 1) measurable_const abs_slopeClass_le (q := 4) (by norm_num) one_pos
      (by rw [envelopeNorm_sparse 4 (by norm_num)]; norm_num)
      (sig := (4⁻¹ : ℝ)) (by norm_num) (by norm_num)
      (fun t => ⟨slope_second_le t, slope_third_le t, slope_fourth_le t⟩)
      hA12 le_rfl hasSourceVCType_slopeClass hasJointApproximation_slopeClass
      (slopeNet n hn0) (slopeNet_approximates n hn0) isGaussianProcess_slope
      mean_slope_gaussian covariance_slope uniformContinuous_slope hSample hγ hγ1
  refine ⟨W, hW, ?_, ?_⟩
  · rwa [map_slope_sup] at hlaw
  · simpa only [ordinary_slope_statistic] using hbad

end

end EmpiricalProcess.CCKSourceSparseExample
