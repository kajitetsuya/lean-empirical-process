/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKSigmaCoupling

/-!
# A sparse Rademacher model with genuine b greater than sigma

The data law gives mass `15/16` to zero and mass `1/32` to each of `±1`.
Clipped coordinates have moments two through four equal to `1/16`, with
`σ=1/4` and `b=1`. The third-moment condition forces b at least1 at this sigma,
so the distinction is not obtained merely by inflating an arbitrary envelope.
The model uses the complete sigma-scale couplings for CCK (2016), Theorems
2.2-2.3, p. 3637, and the selected-net scale from Step 1, p. 3639.
-/

namespace EmpiricalProcess.CCKSigmaExample

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric CCKModuli CCKPopulationNet
  CCKBootstrapRates CCKEnvelopeRates CCKEnvelopeEfronRates CCKEnvelopeEfronExact CCKEfronPaper
  CCKMultiplierCoupling CCKEmpiricalBootstrapCoupling SupremumGaussianApprox CCKBootstrap
  CCKGaussianLaws CCKSigmaCoupling
open scoped ENNReal NNReal Matrix unitInterval

/-- The sparse data law for the source moment parameters b1 and sigma1/4 in
CCK (2016), condition(C), p. 3635. This is a constructed nondegenerate example. -/
noncomputable def sparseRad : Measure ℝ :=
  (15 / 16 : ℝ≥0) • Measure.dirac 0 +
    (1 / 32 : ℝ≥0) • (Measure.dirac 1 + Measure.dirac (-1))

/-- The displayed sparse masses sum to one. This certifies the constructed
data model used for the CCK (2016), Theorems 2.2-2.3, p. 3637, applications. -/
instance instIsProbabilityMeasureSparseRad : IsProbabilityMeasure sparseRad := by
  constructor
  simp only [sparseRad, Measure.add_apply, Measure.smul_apply, measure_univ]
  change ((15 / 16 : ℝ≥0) : ℝ≥0∞) * 1 +
    ((1 / 32 : ℝ≥0) : ℝ≥0∞) * (1 + 1) = 1
  exact_mod_cast (by norm_num : (15 / 16 : ℝ≥0) * 1 + (1 / 32 : ℝ≥0) * (1 + 1) = 1)

private theorem integrable_sparseRad (f : ℝ → ℝ) : Integrable f sparseRad := by
  unfold sparseRad
  exact (integrable_dirac (by simp)).smul_measure_nnreal.add_measure
    (((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure_nnreal)

private theorem integral_sparseRad (f : ℝ → ℝ) :
    ∫ x, f x ∂sparseRad = (15 / 16 : ℝ) * f 0 + (f 1 + f (-1)) / 32 := by
  rw [sparseRad, integral_add_measure (integrable_dirac (by simp)).smul_measure_nnreal
    (((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure_nnreal),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, integral_dirac]
  simp only [NNReal.smul_def, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one, smul_eq_mul]
  ring

private theorem integral_sparseClip :
    ∫ x, CCKBootstrapRateExample.rateClip x ∂sparseRad = 0 := by
  rw [integral_sparseRad]
  norm_num [CCKBootstrapRateExample.rateClip]

private theorem integral_sparseClip_sq :
    ∫ x, CCKBootstrapRateExample.rateClip x ^ 2 ∂sparseRad = (16⁻¹ : ℝ) := by
  rw [integral_sparseRad]
  norm_num [CCKBootstrapRateExample.rateClip]

private theorem integral_abs_sparseClip_three :
    ∫ x, |CCKBootstrapRateExample.rateClip x| ^ 3 ∂sparseRad = (16⁻¹ : ℝ) := by
  rw [integral_sparseRad]
  norm_num [CCKBootstrapRateExample.rateClip]

private theorem integral_sparseClip_four :
    ∫ x, CCKBootstrapRateExample.rateClip x ^ 4 ∂sparseRad = (16⁻¹ : ℝ) := by
  rw [integral_sparseRad]
  norm_num [CCKBootstrapRateExample.rateClip]

/-- At sigma1/4 the actual third moment forces b>=1, so b cannot be replaced
by sigma in condition(C) of CCK (2016), p. 3635. The sigma-scale improvement is
therefore a genuine distinction for the constructed law, not an inflated proxy. -/
theorem one_le_b_of_sparse_thirdMoment {b : ℝ}
    (h : (∫ x, |CCKBootstrapRateExample.rateClip x| ^ 3 ∂sparseRad) ≤ (4⁻¹ : ℝ) ^ 2 * b) :
    1 ≤ b := by
  rw [integral_abs_sparseClip_three] at h
  nlinarith

private theorem isGaussianProcess_sparseReference :
    IsGaussianProcess (fun (_ : ℕ) (ω : ℝ) => ω) (gaussianReal 0 (16⁻¹ : ℝ≥0)) where
  hasGaussianLaw J := by
    let L : ℝ →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
    exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 (16⁻¹ : ℝ≥0))).map L

private theorem covariance_sparseReference (s t : ℕ) :
    cov[(fun ω : ℝ => (fun (_ : ℕ) => ω) s), (fun ω : ℝ => (fun (_ : ℕ) => ω) t);
      gaussianReal 0 (16⁻¹ : ℝ≥0)] = (16⁻¹ : ℝ) := by
  change cov[(fun ω : ℝ => ω), (fun ω : ℝ => ω); gaussianReal 0 (16⁻¹ : ℝ≥0)] = _
  rw [covariance_self (X := fun ω : ℝ => ω) measurable_id.aemeasurable,
    variance_fun_id_gaussianReal]
  norm_num

private theorem map_sparseReference_sup :
    (gaussianReal 0 (16⁻¹ : ℝ≥0)).map
      (fun ω => shiftedSup (fun _ : ℕ => (0 : ℝ)) (fun _ : ℕ => ω)) =
      gaussianReal 0 (16⁻¹ : ℝ≥0) := by
  have he : (fun ω : ℝ => shiftedSup (fun _ : ℕ => (0 : ℝ)) (fun _ : ℕ => ω)) = id := by
    funext ω
    simp [shiftedSup]
  rw [he, Measure.map_id]

local notation "sparseClass" => (fun (_ : ℕ) (x : ℝ) => CCKBootstrapRateExample.rateClip x)

private theorem isVCType_sparseClass : IsVCType (range sparseClass) (fun _ => 1) 6 1 :=
  CCKUnboundedEnvelope.isVCType_of_encard_le (k := 6) (by norm_num [range_const]) _

private theorem sparseReference_covariance_data (s t : ℕ) :
    cov[(fun ω : ℝ => (fun (_ : ℕ) => ω) s), (fun ω : ℝ => (fun (_ : ℕ) => ω) t);
      gaussianReal 0 (16⁻¹ : ℝ≥0)] =
      (∫ x, sparseClass s x * sparseClass t x ∂sparseRad) -
        (∫ x, sparseClass s x ∂sparseRad) * ∫ x, sparseClass t x ∂sparseRad := by
  rw [covariance_sparseReference s t]
  change (16⁻¹ : ℝ) =
    (∫ x, CCKBootstrapRateExample.rateClip x * CCKBootstrapRateExample.rateClip x ∂sparseRad) -
      (∫ x, CCKBootstrapRateExample.rateClip x ∂sparseRad) *
        ∫ x, CCKBootstrapRateExample.rateClip x ∂sparseRad
  rw [integral_sparseClip, zero_mul, sub_zero]
  simpa only [← sq] using integral_sparseClip_sq.symm

private theorem eventually_sparse_sample_bounds :
    ∃ N : ℕ, ∀ n, N ≤ n → 0 < n ∧
      (34 * cckKn 1 n 6 1 (4⁻¹ : ℝ) 1) ^ 3 ≤ n ∧
        etaConst * (34 * cckKn 1 n 6 1 (4⁻¹ : ℝ) 1) ≤ n := by
  have hlog1 : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
  have hlinear := (tendsto_order.1 (hlog1.const_mul (etaConst * 34))).2 1 (by norm_num)
  have hlog : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have hsmall := (tendsto_order.1 hlog).2 (1 / 34) (by norm_num)
  have hlarge : ∀ᶠ n : ℕ in atTop, Real.log 24 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((hsmall.and hlarge).and hlinear).and
    (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hn0⟩ := hN n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hk : cckKn 1 n 6 1 (4⁻¹ : ℝ) 1 = Real.log n := by
    have he : (6 : ℝ) * 1 / 4⁻¹ = 24 := by norm_num
    simp only [cckKn, Nat.cast_one, Real.log_one, zero_add, one_mul, he, max_eq_left h2]
  refine ⟨hn0, ?_, ?_⟩
  · have hpos : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn' _
    rw [div_lt_iff₀ hpos] at h1
    have hl0 := Real.log_natCast_nonneg n
    rw [hk]
    calc (34 * Real.log n) ^ 3 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = n := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  · rw [hk]
    have he : etaConst * (34 * Real.log n) / n < 1 := by
      convert h3 using 1; ring
    exact (div_le_one hn').mp he.le

/-- A complete sigma-scale Efron coupling for the sparse data law, in the form
of CCK (2016), Theorem 2.3, p. 3637. The global envelope is1, b1, sigma1/4,
q4, A6,v1; `one_le_b_of_sparse_thirdMoment` proves the b-sigma gap is genuine.
All Gaussian/data/entropy/modulus and eventual sample hypotheses are discharged.
The actual joint output law is data^n times N(0,1/16). The Gaussian term in the
COMPLETE bound is at source sigma scale; it comes from selected-net increments,
not a claim of the literal all-pairs assertion in display (11), p. 3639. -/
theorem exists_efronSup_coupled_sparse_sigma {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ W : ((Fin n → ℝ) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
        (efronSpace sparseRad n).map (fun ω => (ω.1.1, W ω)) =
          (Measure.pi fun _ : Fin n => sparseRad).prod (gaussianReal 0 (16⁻¹ : ℝ≥0)) ∧
        (efronSpace sparseRad n).real {ω |
            (5 * (subGaussianConst.{0, 0} : ℝ) + 2) * ((4⁻¹ : ℝ) * (√(n : ℝ))⁻¹) *
              √(cckKn 1 n 6 1 (4⁻¹ : ℝ) 1) +
            2 * efronTailRateConst.{0} *
              cckDelta3 1 (4⁻¹ : ℝ) (34 * cckKn 1 n 6 1 (4⁻¹ : ℝ) 1) γ 4 n <
                |efronSupMap (fun _ : ℕ => (0 : ℝ)) sparseClass ω.1 - W ω|} ≤
          (4 + CCKNonnegSums.nonnegDevConst 1 (4 / 3)) * γ + efronSmallSampleConst / n +
            (n : ℝ)⁻¹ := by
  obtain ⟨N, hN⟩ := eventually_sparse_sample_bounds
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn0, hKn, _⟩ := hN n hn
  have : NeZero n := ⟨hn0.ne'⟩
  have hF2 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 sparseRad := memLp_const 1
  have hA : Real.exp 1 ≤ 6 := by
    have h := Real.exp_one_lt_d9
    norm_num at h
    linarith
  have hG0 : ∀ t : ℕ, ∫ ω, (fun _ : ℕ => ω) t ∂gaussianReal 0 (16⁻¹ : ℝ≥0) = 0 := by
    intro t
    exact integral_id_gaussianReal
  have hbdd : ∀ᵐ ω ∂gaussianReal 0 (16⁻¹ : ℝ≥0),
      BddAbove (range fun t : ℕ => |(fun _ : ℕ => ω) t|) := by
    exact ae_of_all _ fun ω => ⟨|ω|, by simp⟩
  have hZ : AEMeasurable (fun ω => shiftedSup (fun _ : ℕ => (0 : ℝ)) (fun _ : ℕ => ω))
      (gaussianReal 0 (16⁻¹ : ℝ≥0)) := by
    have hid : AEMeasurable (fun ω : ℝ => ω) (gaussianReal 0 (16⁻¹ : ℝ≥0)) :=
      measurable_id.aemeasurable
    simpa only [shiftedSup, zero_add, ciSup_const] using hid
  obtain ⟨_, _, _, _, _, _, _, _, W, hW, hlaw, hbad⟩ :=
    exists_efronSup_coupled_sigma_gaussian_ae (μ := sparseRad)
      (Q := gaussianReal 0 (16⁻¹ : ℝ≥0)) (n := n) (f := sparseClass)
      (fun _ => CCKBootstrapRateExample.measurable_rateClip) (F := fun _ => 1)
      measurable_const (fun _ => zero_le_one) (fun _ => CCKBootstrapRateExample.abs_rateClip_le)
      hF2 (q := 4) (by norm_num) one_pos (by simp) (by norm_num)
      (sig := (4⁻¹ : ℝ)) (by norm_num) (by norm_num)
      (fun _ => by rw [integral_sparseClip_sq]; norm_num)
      (fun _ => by rw [integral_abs_sparseClip_three]; norm_num)
      (fun _ => integrable_sparseRad _) (fun _ => by rw [integral_sparseClip_four]; norm_num)
      hA le_rfl isVCType_sparseClass (c := fun _ => 0) (fun _ : Fin 1 => 0) (η := 0)
      (fun _ => ⟨0, by simp⟩) hKn hγ hγ1 isGaussianProcess_sparseReference hG0
      sparseReference_covariance_data hbdd hZ
  refine ⟨W, hW, ?_, ?_⟩
  · rwa [map_sparseReference_sup] at hlaw
  · simpa only [mul_zero, zero_add] using hbad

/-- The complete multiplier sigma-scale bound for the same sparse model,
corresponding to CCK (2016), Theorem 2.2, p. 3637. Both b1 and sigma1/4 are
verified from actual moments; all eventual sample conditions, Gaussian covariance
and input laws are discharged. The actual joint output law is data^n times
N(0,1/16). The selected-net sigma modulus of Step 2, p. 3639, is propagated
through the entire coupling output, with the disclosed library constants and
sample condition retained. -/
theorem exists_multiplierSup_coupled_sparse_sigma {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ W : ((Fin n → ℝ) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
        (multiplierSpace sparseRad n).map (fun ω => (ω.1.1, W ω)) =
          (Measure.pi fun _ : Fin n => sparseRad).prod (gaussianReal 0 (16⁻¹ : ℝ≥0)) ∧
        (multiplierSpace sparseRad n).real {ω |
            (5 * (subGaussianConst.{0, 0} : ℝ) + 2) * ((4⁻¹ : ℝ) * (√(n : ℝ))⁻¹) *
              √(cckKn 1 n 6 1 (4⁻¹ : ℝ) 1) +
            envMultRateConst.{0} *
              cckDelta2 1 (4⁻¹ : ℝ) (34 * cckKn 1 n 6 1 (4⁻¹ : ℝ) 1) γ 4 n <
                |shiftedSup (fun _ : ℕ => (0 : ℝ))
                  (fun t => multiplierProc ω.1.1 sparseClass t ω.1.2) - W ω|} ≤
          2 * γ + 4 / n + (n : ℝ)⁻¹ := by
  obtain ⟨N, hN⟩ := eventually_sparse_sample_bounds
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn0, _, hnL⟩ := hN n hn
  have : NeZero n := ⟨hn0.ne'⟩
  have hF2 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 sparseRad := memLp_const 1
  have hA : Real.exp 1 ≤ 6 := by
    have h := Real.exp_one_lt_d9
    norm_num at h
    linarith
  have hG0 : ∀ t : ℕ, ∫ ω, (fun _ : ℕ => ω) t ∂gaussianReal 0 (16⁻¹ : ℝ≥0) = 0 := by
    intro t
    exact integral_id_gaussianReal
  have hbdd : ∀ᵐ ω ∂gaussianReal 0 (16⁻¹ : ℝ≥0),
      BddAbove (range fun t : ℕ => |(fun _ : ℕ => ω) t|) := by
    exact ae_of_all _ fun ω => ⟨|ω|, by simp⟩
  have hZ : AEMeasurable (fun ω => shiftedSup (fun _ : ℕ => (0 : ℝ)) (fun _ : ℕ => ω))
      (gaussianReal 0 (16⁻¹ : ℝ≥0)) := by
    have hid : AEMeasurable (fun ω : ℝ => ω) (gaussianReal 0 (16⁻¹ : ℝ≥0)) :=
      measurable_id.aemeasurable
    simpa only [shiftedSup, zero_add, ciSup_const] using hid
  obtain ⟨_, _, _, _, _, _, _, _, W, hW, hlaw, hbad⟩ :=
    exists_multiplierSup_coupled_sigma_gaussian_ae (μ := sparseRad)
      (Q := gaussianReal 0 (16⁻¹ : ℝ≥0)) (n := n) (f := sparseClass)
      (fun _ => CCKBootstrapRateExample.measurable_rateClip) (F := fun _ => 1)
      measurable_const (fun _ => zero_le_one) (fun _ => CCKBootstrapRateExample.abs_rateClip_le)
      hF2 (q := 4) (by norm_num) one_pos (by simp) (by norm_num)
      (sig := (4⁻¹ : ℝ)) (by norm_num) (by norm_num)
      (fun _ => by rw [integral_sparseClip_sq]; norm_num) (fun _ => integrable_sparseRad _)
      (fun _ => by rw [integral_sparseClip_four]; norm_num) hA le_rfl isVCType_sparseClass
      (c := fun _ => 0) (fun _ : Fin 1 => 0) (η := 0) (fun _ => ⟨0, by simp⟩)
      hnL hγ hγ1 isGaussianProcess_sparseReference hG0 sparseReference_covariance_data hbdd hZ
  refine ⟨W, hW, ?_, ?_⟩
  · rwa [map_sparseReference_sup] at hlaw
  · simpa only [mul_zero, zero_add] using hbad

end

end EmpiricalProcess.CCKSigmaExample
