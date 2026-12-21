/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScorePopulationExample
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrapExample
import EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessianBootstrap
import EmpiricalProcess.Literature.CubeRootKernelSecantEnvelope
import EmpiricalProcess.Probability.BrownianBridgeExists
import EmpiricalProcess.Bootstrap.Mixture
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Actual global Cauchy maximum-score sampling

Cattaneo, Jansson and Nagasawa (2020), Section 4.1, pp. 2211–2212 and
supplement MS/Corollary MS, pp. 14–18. The selected ACTUAL index-density
version and feature probabilities determine the full Cauchy covariance.
Spatial reindexing of the proved two-Brownian process supplies a continuous
centered Gaussian process and a measurable strict unique argmax with the
source drift. No Gaussian/covariance/argmax conclusion is an input.
This is a nondegenerate global Cauchy MODEL construction, not all generic MS,
CMS, Honoré–Kyriazidou or optimality. Generic nearby population C2 remains
its separate source MS(iv) assumption.
-/

namespace EmpiricalProcess.CubeRoot.CauchySampling

open MeasureTheory ProbabilityTheory Set Filter Topology Real Metric MSPrimitive
open scoped ENNReal NNReal RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private theorem cdf_standardCauchy (t : ℝ) :
    cdf (cauchyMeasure 0 1) t = 1 / 2 + Real.arctan t / Real.pi := by
  rw [cdf_eq_real, cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hfm : AEMeasurable (cauchyPDF 0 1) (volume.restrict (Iic t)) :=
    (measurable_cauchyPDF 0 1).aemeasurable
  have hft : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Iic t → cauchyPDF 0 1 x < ⊤ :=
    ae_of_all _ fun x _ ↦ ENNReal.ofReal_lt_top
  rw [withDensity_real_apply_eq_integral (μ := volume) (f := cauchyPDF 0 1) (s := Iic t)
    hfm hft measurableSet_Iic.nullMeasurableSet]
  have he : ∀ x : ℝ, (cauchyPDF 0 1 x).toReal = Real.pi⁻¹ * (1 + x ^ 2)⁻¹ := by
    intro x
    rw [cauchyPDF, ENNReal.toReal_ofReal (cauchyPDF_pos 0 (by norm_num) x).le]
    simp only [cauchyPDFReal, NNReal.coe_one, sub_zero, one_pow, mul_one, add_comm]
  simp_rw [he]
  rw [integral_const_mul, integral_Iic_inv_one_add_sq]
  field_simp [Real.pi_ne_zero]
  ring

private theorem hasDerivAt_cdf_standardCauchy (t : ℝ) :
    HasDerivAt (cdf (cauchyMeasure 0 1)) (Real.pi⁻¹ * (1 + t ^ 2)⁻¹) t := by
  have he : (cdf (cauchyMeasure 0 1) : ℝ → ℝ) =
      fun x ↦ 1 / 2 + Real.arctan x / Real.pi := funext cdf_standardCauchy
  rw [he]
  simpa only [div_eq_mul_inv, mul_comm] using
    ((Real.hasDerivAt_arctan' t).div_const Real.pi).const_add (1 / 2 : ℝ)


private theorem forall_basis_of_ae {p : E2 → Prop}
    (h : ∀ᵐ v ∂cauchyFeatureLaw, p v) : ∀ j : Fin 2, p (msVecBasis j) := by
  rw [cauchyFeatureLaw, unifLaw, Measure.ae_ennreal_smul_measure_iff (by simp)] at h
  rw [ae_finsetSum_measure_iff] at h
  intro j
  have hj := h j (Finset.mem_univ j)
  simpa only [ae_dirac_eq, Filter.Eventually, Filter.mem_pure, Set.mem_ofPred_eq] using! hj

private theorem ae_cauchy_density_zero {f : E2 → ℝ → ℝ}
    (hc : ∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t) :
    ∀ᵐ v ∂cauchyFeatureLaw, f v 0 = Real.pi⁻¹ := by
  filter_upwards [hc] with v hv
  rw [hv 0]
  change deriv (cdf (cauchyMeasure 0 1)) 0 = Real.pi⁻¹
  simpa only [zero_pow (by norm_num : 2 ≠ 0), add_zero, inv_one, mul_one] using
    (hasDerivAt_cdf_standardCauchy 0).deriv

/-- The SAME continuous canonical density has value1/pi on BOTH actual
positive feature atoms. This follows from the ACTUAL Cauchy CDF derivative,
not from an AE density-law identity evaluated at a null index point.
CJN (2020), Corollary MS covariance, supplement p. 15. -/
theorem canonical_cauchy_density_at_basis {f : E2 → ℝ → ℝ}
    (hc : ∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t)
    (j : Fin 2) : f (msVecBasis j) 0 = Real.pi⁻¹ :=
  forall_basis_of_ae (ae_cauchy_density_zero hc) j

/-- Full model covariance in the exact two-sided Brownian normalization.
The variance parameter is1/(2pi), including the actual feature mass1/2.
CJN (2020), Corollary MS, supplement p. 15. -/
noncomputable def cauchyGaussianCov (s t : E2) : ℝ :=
  ∑ j : Fin 2, twoSidedBrownianCov (1 / (2 * Real.pi)) ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫

/-- ACTUAL msCov for the SAME selected canonical density. All cross-covariance
entries are pinned, not merely separate variances. CJN (2020), main p. 2212
and Corollary MS, supplement p. 15. -/
theorem msCov_cauchy {f : E2 → ℝ → ℝ} (hfm : Measurable (Function.uncurry f))
    (hc : ∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t)
    (s t : E2) : msCov cauchyMsLaw f 0 s t = cauchyGaussianCov s t := by
  let g : E2 → ℝ := fun v ↦ f v 0 * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫
  have hgs : Measurable (fun v : E2 ↦ ⟪v, s⟫) := (continuous_id.inner continuous_const).measurable
  have hgt : Measurable (fun v : E2 ↦ ⟪v, t⟫) := (continuous_id.inner continuous_const).measurable
  have hg : Measurable g := by
    refine (hfm.comp (measurable_id.prodMk measurable_const)).mul ?_
    exact measurable_const.mul (((hgs.min hgt).sub (hgs.min (measurable_const (a := (0 : ℝ))))).sub
      ((measurable_const (a := (0 : ℝ))).min hgt))
  have hx : Measurable (fun z : Bool × ℝ × E2 ↦ z.2.2) := measurable_snd.comp measurable_snd
  have hQ : cauchyMsLaw.map (fun z : Bool × ℝ × E2 ↦ z.2.2) = cauchyFeatureLaw :=
    observedLaw_feature_map _ _ _ _
  have hm := integral_map (μ := cauchyMsLaw) hx.aemeasurable hg.aestronglyMeasurable
  rw [hQ] at hm
  rw [msCov]
  simp only [inner_zero_right, neg_zero]
  change (∫ z, g z.2.2 ∂cauchyMsLaw) = _
  rw [← hm]
  calc (∫ v, g v ∂cauchyFeatureLaw) =
      ∫ v, Real.pi⁻¹ * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫ ∂cauchyFeatureLaw := by
        apply integral_congr_ae
        filter_upwards [ae_cauchy_density_zero hc] with v hv
        change f v 0 * _ = _
        rw [hv]
    _ = cauchyGaussianCov s t := by
      rw [cauchyFeatureLaw, integral_unifLaw]
      simp only [Fintype.card_fin, Fin.sum_univ_two, smul_eq_mul, cauchyGaussianCov,
        twoSidedBrownianCov]
      field_simp [Real.pi_ne_zero]
      ring

private theorem twoSidedBrownianCov_pi_dilate (a b : ℝ) :
    twoSidedBrownianCov 2⁻¹ (Real.pi⁻¹ * a) (Real.pi⁻¹ * b) =
      twoSidedBrownianCov (1 / (2 * Real.pi)) a b := by
  have hc : (0 : ℝ) ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  have hab : min (Real.pi⁻¹ * a) (Real.pi⁻¹ * b) = Real.pi⁻¹ * min a b :=
    (mul_min_of_nonneg a b hc).symm
  have ha : min (Real.pi⁻¹ * a) 0 = Real.pi⁻¹ * min a 0 := by
    simpa only [mul_zero] using (mul_min_of_nonneg a 0 hc).symm
  have hb : min 0 (Real.pi⁻¹ * b) = Real.pi⁻¹ * min 0 b := by
    simpa only [mul_zero] using (mul_min_of_nonneg 0 b hc).symm
  simp only [twoSidedBrownianCov, hab, ha, hb]
  field_simp [Real.pi_ne_zero]

/-- Spatial dilation supplies the FULL actual Cauchy Gaussian process and
strict argmax. Its objective is EXACTLY the proved old objective at s/pi,
so the new argmax is pi times the old one on the SAME probability space.
No Brownian self-similarity or supplied Gaussian law is assumed.
CJN (2020), Theorem1 displays9/10, main p. 2210 and Section4.1 p. 2212. -/
theorem exists_cauchyLimit :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Gold : Ω → E2 → ℝ) (slold : Ω → E2) (G : Ω → E2 → ℝ),
      IsProbabilityMeasure P ∧ (∀ s, Measurable (fun ω ↦ Gold ω s)) ∧
      (∀ ω, Continuous (Gold ω)) ∧
      IsCenteredGaussianProcess (fun s ω ↦ Gold ω s)
        (fun s t ↦ ∑ j : Fin 2, twoSidedBrownianCov 2⁻¹ ⟪msVecBasis j, s⟫
          ⟪msVecBasis j, t⟫) P ∧ Measurable slold ∧
      (∀ᵐ ω ∂P, ∀ s, s ≠ slold ω → Gold ω s - ‖s‖ ^ 2 / 2 <
        Gold ω (slold ω) - ‖slold ω‖ ^ 2 / 2) ∧
      (∀ ω s, G ω s = Gold ω (Real.pi⁻¹ • s)) ∧
      (∀ s, Measurable (fun ω ↦ G ω s)) ∧ (∀ ω, Continuous (G ω)) ∧
      IsCenteredGaussianProcess (fun s ω ↦ G ω s) cauchyGaussianCov P ∧
      Measurable (fun ω ↦ Real.pi • slold ω) ∧
      ∀ᵐ ω ∂P, ∀ s, s ≠ Real.pi • slold ω →
        G ω s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2) <
          G ω (Real.pi • slold ω) - ‖Real.pi • slold ω‖ ^ 2 / (2 * Real.pi ^ 2) := by
  obtain ⟨Ω, _, P, Gold, slold, hP, hGm, hGc, hGold, hslm, hsl⟩ := exists_msVecLimit
  let : IsProbabilityMeasure P := hP
  let G : Ω → E2 → ℝ := fun ω s ↦ Gold ω (Real.pi⁻¹ • s)
  have hGN := hGold.comp_right (fun s : E2 ↦ Real.pi⁻¹ • s)
  have he : (fun s t : E2 ↦ ∑ j : Fin 2, twoSidedBrownianCov 2⁻¹
      ⟪msVecBasis j, Real.pi⁻¹ • s⟫ ⟪msVecBasis j, Real.pi⁻¹ • t⟫) = cauchyGaussianCov := by
    funext s t
    unfold cauchyGaussianCov
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_right, inner_smul_right]
    exact twoSidedBrownianCov_pi_dilate _ _
  rw [he] at hGN
  have hquad (s : E2) : ‖Real.pi⁻¹ • s‖ ^ 2 / 2 = ‖s‖ ^ 2 / (2 * Real.pi ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    field_simp [Real.pi_ne_zero]
  have hscale : Continuous (fun s : E2 ↦ Real.pi⁻¹ • s) :=
    (continuous_const : Continuous (fun _ : E2 ↦ (Real.pi⁻¹ : ℝ))).smul
      (continuous_id : Continuous (fun s : E2 ↦ s))
  refine ⟨Ω, inferInstance, P, Gold, slold, G, hP, hGm, hGc, hGold, hslm, hsl,
    fun _ _ ↦ rfl, fun s ↦ hGm _, fun ω ↦ (hGc ω).comp hscale,
    hGN, hslm.const_smul Real.pi, ?_⟩
  filter_upwards [hsl] with ω hv s hs
  have hne : Real.pi⁻¹ • s ≠ slold ω := by
    intro heq
    apply hs
    calc s = Real.pi • (Real.pi⁻¹ • s) := by simp [smul_smul, Real.pi_ne_zero]
      _ = Real.pi • slold ω := by rw [heq]
  have h := hv (Real.pi⁻¹ • s) hne
  simpa only [G, ← hquad, smul_smul, inv_mul_cancel₀ Real.pi_ne_zero, one_smul] using h

/-- NEW measurable finite-row near maximizers of the actual tilted Cauchy
score over the source compact parameter set. All rows, including n=0, are
handled pointwise. The original-score transfer is established separately.
CJN (2020), Theorem1 display9 and Section4.1, pp.2210–2212. -/
theorem exists_measurable_cauchySample :
    ∃ hat : ∀ n, (Fin n → Bool × ℝ × E2) → E2,
      (∀ n, Measurable (hat n)) ∧ (∀ (n : ℕ) x, hat n x ∈ closedBall (0 : E2) 1) ∧
      ∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hat n x) (x i) + ermBootTol n := by
  obtain ⟨d, hdΘ, hdapprox⟩ := exists_msTilt_candidates (0 : E2)
    (convex_closedBall 0 1) (by norm_num : (0 : ℝ) < 1) ball_subset_closedBall
  have hsel : ∀ n : ℕ, ∃ g : (Fin n → Bool × ℝ × E2) → E2,
      Measurable g ∧ (∀ x, g x ∈ closedBall (0 : E2) 1) ∧
      ∀ x, ∀ θ ∈ closedBall (0 : E2) 1,
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (g x) (x i) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ ↦ d k)
      (f := fun (x : Fin n → Bool × ℝ × E2) θ ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i))
      (fun _ ↦ measurable_const) (fun k _ ↦ hdΘ k) (fun k ↦ ?_)
      (fun x θ hθ τ hτ ↦ ?_) (fun x ↦ ⟨1, ?_⟩) (ermBootTol_pos n)
    · exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
        (measurable_msTiltCrit 0 (d k)).comp (measurable_pi_apply i))
    · obtain ⟨u, -, hu⟩ := hdapprox θ hθ
      obtain ⟨j, hj⟩ := (eventually_all.2 fun i : Fin n ↦ hu (x i)).exists
      refine ⟨u j, ?_⟩
      simp only [hj]
      linarith
    · rintro _ ⟨k, rfl⟩
      exact (le_abs_self _).trans (abs_inv_mul_sum_le_one
        (fun z ↦ abs_msTiltCrit_le_one 0 (d k) z) fun i : Fin n ↦ x i)
  choose hat hm hΘ hmax using hsel
  exact ⟨hat, hm, hΘ, hmax⟩

/-- Nearby population derivatives for THIS global Cauchy model are derived
from the proper actual score formula, not assumed from generic SF1. The
center second derivative is the negative of the SAME source H=I/pi².
CJN (2020), source MS(iv), supplement pp.14–15. -/
theorem exists_cauchyPopulationDerivatives :
    ∃ (DM : E2 → E2 →L[ℝ] ℝ) (D2M : E2 → E2 →L[ℝ] E2 →L[ℝ] ℝ),
      (∀ b, HasFDerivAt (fun b : E2 ↦ ∫ z, msCritVec b z ∂cauchyMsLaw) (DM b) b) ∧
      (∀ b, HasFDerivAt DM (D2M b) b) ∧ Continuous D2M ∧
      D2M 0 = -((Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)) ∧
      ∀ b : E2, b ≠ 0 → (∫ z, msCritVec b z ∂cauchyMsLaw) <
        ∫ z, msCritVec (0 : E2) z ∂cauchyMsLaw := by
  let M : E2 → ℝ := fun b ↦ ∫ z, msCritVec b z ∂cauchyMsLaw
  have hM : ContDiff ℝ 3 M :=
    MSPopulation.contDiff_population_cauchy.of_le (by norm_num)
  have hDM : ContDiff ℝ 2 (fderiv ℝ M) := hM.fderiv_right (by norm_num)
  have hD2M : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ M)) := hDM.fderiv_right (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, _, hSecond, hUnique, _⟩ :=
    MSPopulation.exists_population_geometry_cauchy
  exact ⟨fderiv ℝ M, fderiv ℝ (fderiv ℝ M),
    fun b ↦ (hM.differentiable (by norm_num) b).hasFDerivAt,
    fun b ↦ (hDM.differentiable (by norm_num) b).hasFDerivAt,
    hD2M.continuous, hSecond.fderiv, hUnique⟩

private theorem eventually_cauchy_tie_error_le (k ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      2 * k / (n : ℝ) ≤ ε / 2 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hr.eventually_ge_atTop (4 * |k| / ε + 1), eventually_gt_atTop 0] with n hn hn0
  set r := (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0' _
  have hr3 : r ^ 3 = n := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hεr : 4 * |k| ≤ ε * r := by
    have : 4 * |k| / ε ≤ r := by linarith
    have h := (div_le_iff₀ hε).mp this
    linarith
  rw [← hr3, div_le_div_iff₀ (by positivity) (by positivity)]
  have hk : k ≤ |k| := le_abs_self k
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hεr), sq_nonneg r, abs_nonneg k]

/-- The NEW finite-row selector is a near maximizer for the ORIGINAL score.
The tilted/original gap is controlled simultaneously for all parameters by
the actual null many-ties set, without a union over uncountably many ties.
CJN (2020), near-maximization and Corollary MS, pp.2209–2212/supplement p.15. -/
theorem tendsto_near_cauchySample
    (hat : ∀ n, (Fin n → Bool × ℝ × E2) → E2)
    (hmax : ∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hat n x) (x i) + ermBootTol n) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ cauchyMsLaw) {x | ∃ θ ∈ closedBall (0 : E2) 1,
        (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (hat n x) (x i) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
            (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (x i)}) atTop (𝓝 0) := by
  obtain ⟨f, d, _, _, _, _, _, _, _, hd, _, hfB, _⟩ :=
    exists_cauchy_positive_boundary_operator
  have hnull : ∀ θ : E2, cauchyMsLaw {z | msIndex θ z = 0} = 0 :=
    measure_msIndex_eq_zero hd (fun v t ↦ (le_abs_self _).trans (hfB v t).2)
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_cauchy_tie_error_le (Module.finrank ℝ E2 : ℝ) ε hε,
    eventually_ermBootTol_le (by linarith : 0 < ε / 2)] with n hdim htol
  symm
  refine measure_mono_null (t := msManyTies n) ?_ (measure_msManyTies hnull n)
  rintro x ⟨θ, hθ, hlt⟩
  by_contra hx
  have h1 := abs_le.mp (abs_sampleMean_msTiltCrit_sub_le hx (0 : E2) (hat n x))
  have h2 := abs_le.mp (abs_sampleMean_msTiltCrit_sub_le hx (0 : E2) θ)
  have hm := hmax n x θ hθ
  have he : ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 =
      ε / 2 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 +
        ε / 2 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by ring
  have hd : 2 * (Module.finrank ℝ E2 : ℝ) / n =
      (Module.finrank ℝ E2 : ℝ) / n + (Module.finrank ℝ E2 : ℝ) / n := by ring
  linarith

/-- The SAME finite-prefix estimator has the original-score near-maximizing
property on the ACTUAL canonical IID space. Exact finite-prefix laws include
the totalized n=0 product. CJN (2020), display9, main p.2210. -/
theorem tendsto_near_cauchySample_canon
    (hat : ∀ n, (Fin n → Bool × ℝ × E2) → E2)
    (hmax : ∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hat n x) (x i) + ermBootTol n) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (canonLaw cauchyMsLaw)
      {ω | ∃ θ ∈ closedBall (0 : E2) 1,
        (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (hat n (fun i ↦ ω i)) (ω i) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
            (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (ω i)}) atTop (𝓝 0) := by
  obtain ⟨f, d, _, _, _, _, _, _, _, hd, _, hfB, _⟩ :=
    exists_cauchy_positive_boundary_operator
  have hnull : ∀ θ : E2, cauchyMsLaw {z | msIndex θ z = 0} = 0 :=
    measure_msIndex_eq_zero hd (fun v t ↦ (le_abs_self _).trans (hfB v t).2)
  apply tendsto_near_msCritVec_of_msTilt_iid hnull (0 : E2)
    (fun i ↦ measurable_pi_apply i) (fun n ↦ Measure.map_infinitePi_fin_eq_pi cauchyMsLaw n)
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ermBootTol_le hε] with n hn
  symm
  refine measure_mono_null (fun ω ⟨θ, hθ, hlt⟩ ↦ ?_) measure_empty
  have hm := hmax n (fun i ↦ ω i) θ hθ
  linarith

private theorem cauchy_open_interval_pos {a b : ℝ} (hab : a < b) :
    0 < cauchyMeasure 0 1 (Ioo a b) := by
  have hAC : (volume : Measure ℝ) ≪ cauchyMeasure 0 1 := by
    rw [cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    apply withDensity_absolutelyContinuous' (measurable_cauchyPDF 0 1).aemeasurable
    apply ae_of_all
    intro x
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (cauchyPDF_pos 0 (by norm_num) x))
  apply pos_iff_ne_zero.mpr
  intro hz
  have hv := hAC hz
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hv
  linarith

private theorem cauchy_feature_atom_pos :
    0 < cauchyFeatureLaw {msVecBasis 0} := by
  apply pos_iff_ne_zero.mpr
  intro hz
  have hAE : ∀ᵐ v ∂cauchyFeatureLaw, v ≠ msVecBasis 0 := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using hz
  exact forall_basis_of_ae hAE 0 rfl

private theorem cauchy_observed_rectangle_pos (y : Bool) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d)
    (hsign : ∀ t ∈ Ioo a b, ∀ u ∈ Ioo c d,
      (if 0 ≤ t + u then true else false) = y) :
    0 < cauchyMsLaw ({y} ×ˢ (Ioo a b ×ˢ {msVecBasis 0})) := by
  let A : Set ((E2 × ℝ) × ℝ) := ({msVecBasis 0} ×ˢ Ioo a b) ×ˢ Ioo c d
  have hA : 0 < latentLaw cauchyFeatureLaw cauchyIndexKernel cauchyErrorKernel A := by
    simp only [A, latentLaw, cauchyIndexKernel, cauchyErrorKernel, Measure.compProd_const,
      Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (ne_of_gt cauchy_feature_atom_pos)
      (ne_of_gt (cauchy_open_interval_pos hab))) (ne_of_gt (cauchy_open_interval_pos hcd)))
  rw [cauchyMsLaw, observedLaw, Measure.map_apply (measurable_observed 0)
    ((measurableSet_singleton y).prod (measurableSet_Ioo.prod (measurableSet_singleton _)))]
  refine hA.trans_le (measure_mono ?_)
  rintro ⟨⟨v, t⟩, u⟩ ⟨⟨hv, ht⟩, hu⟩
  change observed (0 : E2) ((v, t), u) ∈ ({y} ×ˢ (Ioo a b ×ˢ {msVecBasis 0}))
  simp only [observed, inner_zero_right, add_zero, mem_prod, mem_singleton_iff]
  exact ⟨hsign t ht u hu, ht, hv⟩

/-- Two disjoint ACTUAL positive-probability observations force opposite
directions for every selected tilted near maximizer at n=1. This rules out
an almost surely constant/oracle estimator. The probability certificates use
independent latent Cauchy rectangles, not off-support synthetic rows.
CJN (2020), source near-maximization convention, main pp.2209–2212. -/
theorem cauchySample_nonconstant_witness
    (hat : ∀ n, (Fin n → Bool × ℝ × E2) → E2)
    (hmax : ∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hat n x) (x i) + ermBootTol n) :
    0 < cauchyMsLaw ({true} ×ˢ (Ioo (-3 / 4 : ℝ) (-1 / 2) ×ˢ {msVecBasis 0})) ∧
    0 < cauchyMsLaw ({false} ×ˢ (Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ {msVecBasis 0})) ∧
    (∀ x : Fin 1 → Bool × ℝ × E2,
      x 0 ∈ ({true} ×ˢ (Ioo (-3 / 4 : ℝ) (-1 / 2) ×ˢ {msVecBasis 0})) →
        1 / 2 < ⟪msVecBasis 0, hat 1 x⟫) ∧
    (∀ x : Fin 1 → Bool × ℝ × E2,
      x 0 ∈ ({false} ×ˢ (Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ {msVecBasis 0})) →
        ⟪msVecBasis 0, hat 1 x⟫ < -1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply cauchy_observed_rectangle_pos true (c := 3 / 4) (d := 1)
      (by norm_num) (by norm_num)
    intro t ht u hu
    rw [ite_eq_left (by linarith [ht.1, hu.1])]
  · apply cauchy_observed_rectangle_pos false (c := -1) (d := -3 / 4)
      (by norm_num) (by norm_num)
    intro t ht u hu
    rw [ite_eq_right (by linarith [ht.2, hu.2])]
  · intro x hx
    obtain ⟨hy, ht, hv⟩ := hx
    by_contra hn
    have hi : msIndex (hat 1 x) (x 0) < 0 := by
      change (x 0).2.1 + ⟪(x 0).2.2, hat 1 x⟫ < 0
      rw [hv]
      linarith [ht.2, not_lt.mp hn]
    have hic : 0 < msIndex (msVecBasis 0) (x 0) := by
      change 0 < (x 0).2.1 + ⟪(x 0).2.2, msVecBasis 0⟫
      rw [hv, msVec_inner_basis_basis]
      norm_num
      linarith [ht.1]
    have hm := hmax 1 x (msVecBasis 0) (by simp [mem_closedBall])
    have hs : msTiltCrit (0 : E2) (hat 1 x) (x 0) = 0 := by
      rw [msTiltCrit, msTiltInd_of_neg hi, mul_zero]
    have hc : msTiltCrit (0 : E2) (msVecBasis 0) (x 0) = 1 := by
      rw [msTiltCrit, msTiltInd_of_pos hic, hy]
      norm_num [boolSign]
    simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul] at hm
    rw [hc, hs] at hm
    norm_num [ermBootTol] at hm
  · intro x hx
    obtain ⟨hy, ht, hv⟩ := hx
    by_contra hn
    have hi : 0 < msIndex (hat 1 x) (x 0) := by
      change 0 < (x 0).2.1 + ⟪(x 0).2.2, hat 1 x⟫
      rw [hv]
      linarith [ht.1, not_lt.mp hn]
    have hic : msIndex (-msVecBasis 0) (x 0) < 0 := by
      change (x 0).2.1 + ⟪(x 0).2.2, -msVecBasis 0⟫ < 0
      rw [hv, inner_neg_right, msVec_inner_basis_basis]
      norm_num
      linarith [ht.2]
    have hm := hmax 1 x (-msVecBasis 0) (by simp [mem_closedBall])
    have hs : msTiltCrit (0 : E2) (hat 1 x) (x 0) = -1 := by
      rw [msTiltCrit, msTiltInd_of_pos hi, hy]
      norm_num [boolSign]
    have hc : msTiltCrit (0 : E2) (-msVecBasis 0) (x 0) = 0 := by
      rw [msTiltCrit, msTiltInd_of_neg hic, mul_zero]
    simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul] at hm
    rw [hc, hs] at hm
    norm_num [ermBootTol] at hm

/-- Positive ACTUAL canonical-sample probabilities force opposite n=1
outputs for the SAME finite-prefix estimator. In particular its first-row
value is not almost surely constant. CJN (2020), actual IID sampling law. -/
theorem cauchySample_nonconstant_canon
    (hat : ∀ n, (Fin n → Bool × ℝ × E2) → E2)
    (hmax : ∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hat n x) (x i) + ermBootTol n) :
    0 < (canonLaw cauchyMsLaw)
      {ω | 1 / 2 < ⟪msVecBasis 0, hat 1 (fun i ↦ ω i)⟫} ∧
    0 < (canonLaw cauchyMsLaw)
      {ω | ⟪msVecBasis 0, hat 1 (fun i ↦ ω i)⟫ < -1 / 2} := by
  obtain ⟨hA, hB, hforceA, hforceB⟩ := cauchySample_nonconstant_witness hat hmax
  have hpre (s : Set (Bool × ℝ × E2)) (hs : MeasurableSet s) :
      (canonLaw cauchyMsLaw) {ω | ω 0 ∈ s} = cauchyMsLaw s := by
    have he := congrArg (fun ν : Measure (Bool × ℝ × E2) ↦ ν s)
      (map_canonSample cauchyMsLaw 0)
    rw [Measure.map_apply (measurable_canonSample 0) hs] at he
    exact he
  constructor
  · have hs : MeasurableSet
        ({true} ×ˢ (Ioo (-3 / 4 : ℝ) (-1 / 2) ×ˢ {msVecBasis 0})) :=
      (measurableSet_singleton true).prod
      (measurableSet_Ioo.prod (measurableSet_singleton (msVecBasis 0)))
    rw [← hpre _ hs] at hA
    exact hA.trans_le (measure_mono fun ω hω ↦ hforceA (fun i ↦ ω i) hω)
  · have hs : MeasurableSet
        ({false} ×ˢ (Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ {msVecBasis 0})) :=
      (measurableSet_singleton false).prod
      (measurableSet_Ioo.prod (measurableSet_singleton (msVecBasis 0)))
    rw [← hpre _ hs] at hB
    exact hB.trans_le (measure_mono fun ω hω ↦ hforceB (fun i ↦ ω i) hω)

/-- Consistency and the cube-root rate are DERIVED for the SAME NEW finite
row estimator on the ACTUAL canonical Cauchy sample. No estimator rate or
curvature conclusion is an input. CJN (2020), Lemmas A.1/A.3 and Corollary MS. -/
theorem cauchySample_consistency_and_rate
    (hat : ∀ n, (Fin n → Bool × ℝ × E2) → E2)
    (hΘ : ∀ (n : ℕ) x, hat n x ∈ closedBall (0 : E2) 1)
    (hmax : ∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hat n x) (x i) + ermBootTol n) :
    TendstoOuterProb (canonLaw cauchyMsLaw) (fun n ω ↦ hat n (fun i ↦ ω i))
      atTop (fun _ ↦ (0 : E2)) ∧
    MEstimators.BoundedOuterProb (fun _ : ℕ ↦ canonLaw cauchyMsLaw)
      (fun n ω ↦ (n : ℝ) ^ (1 / 3 : ℝ) * ‖hat n (fun i ↦ ω i)‖) := by
  obtain ⟨f, d, _, _, _, _, _, _, _, hd, _, hfB, _, _, _, _, _, _, hM6, _⟩ :=
    exists_cauchy_positive_boundary_operator
  have hx : Integrable (fun z : Bool × ℝ × E2 ↦ ‖z.2.2‖) cauchyMsLaw := by
    simpa only [pow_one, cauchyMsLaw] using
      integrable_feature_norm_pow_of_six hM6 (by decide : 1 ≤ 6)
  obtain ⟨DM, D2M, hDM, hD2M, hD2c, hD0, hUnique⟩ := exists_cauchyPopulationDerivatives
  have hpd (h : E2) (hne : h ≠ 0) : D2M 0 h h < 0 := by
    rw [hD0]
    change -((Real.pi ^ 2)⁻¹ * ⟪h, h⟫) < 0
    exact neg_lt_zero.mpr (mul_pos (by positivity) (real_inner_self_pos.mpr hne))
  have hr := tendstoOuterProb_and_boundedOuterProb_msVec cauchyMsLaw hd
    (fun v t ↦ (hfB v t).1) (fun v t ↦ (le_abs_self _).trans (hfB v t).2) hx
    (isCompact_closedBall (0 : E2) 1) (convex_closedBall 0 1)
    (by norm_num : (0 : ℝ) < 1) ball_subset_closedBall
    (fun b _ ↦ hDM b) (fun b _ ↦ hD2M b) hD2c.continuousAt hpd
    (fun b _ hb ↦ hUnique b hb) (fun i ↦ measurable_pi_apply i)
    (fun n ↦ Measure.map_infinitePi_fin_eq_pi cauchyMsLaw n)
    (fun n ω ↦ hΘ n (fun i ↦ ω i)) (tendsto_near_cauchySample_canon hat hmax)
  simpa only [sub_zero] using hr

/-- The ACTUAL sampling display9, with the NEW measurable finite-row
estimator and the FULL constructed Cauchy Gaussian process. The measurable
strict argmax has law pi times the old unit-curvature argmax, through spatial
reindexing; no desired Gaussian or limit law is supplied as a premise.
CJN (2020), Theorem1 display9 and Corollary MS. -/
theorem weakConv_cauchySample_argmax
    (hat : ∀ n, (Fin n → Bool × ℝ × E2) → E2)
    (hΘ : ∀ (n : ℕ) x, hat n x ∈ closedBall (0 : E2) 1)
    (hmax : ∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hat n x) (x i) + ermBootTol n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (slold : Ω → E2) (G : Ω → E2 → ℝ), IsProbabilityMeasure P ∧
      (∀ s, Measurable (fun ω ↦ G ω s)) ∧ (∀ ω, Continuous (G ω)) ∧
      IsCenteredGaussianProcess (fun s ω ↦ G ω s) cauchyGaussianCov P ∧
      Measurable (fun ω ↦ Real.pi • slold ω) ∧
      (∀ᵐ ω ∂P, ∀ s, s ≠ Real.pi • slold ω →
        G ω s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2) <
          G ω (Real.pi • slold ω) - ‖Real.pi • slold ω‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
      WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hat n x) atTop
          (P.map (fun ω ↦ Real.pi • slold ω)) := by
  obtain ⟨f, d, _, hfm, _, _, _, hcanon, _, hd, _, hfB, _, _, _, _, hfc, _, hM6, _⟩ :=
    exists_cauchy_positive_boundary_operator
  have hx : Integrable (fun z : Bool × ℝ × E2 ↦ ‖z.2.2‖) cauchyMsLaw := by
    simpa only [pow_one, cauchyMsLaw] using
      integrable_feature_norm_pow_of_six hM6 (by decide : 1 ≤ 6)
  obtain ⟨DM, D2M, hDM, hD2M, hD2c, hD0, hUnique⟩ := exists_cauchyPopulationDerivatives
  have hpd (h : E2) (hne : h ≠ 0) : D2M 0 h h < 0 := by
    rw [hD0]
    change -((Real.pi ^ 2)⁻¹ * ⟪h, h⟫) < 0
    exact neg_lt_zero.mpr (mul_pos (by positivity) (real_inner_self_pos.mpr hne))
  obtain ⟨Ω, _, P, Gold, slold, G, hP, _, _, _, _, _, _, hGm, hGc, hGP, hslm, hsl⟩ :=
    exists_cauchyLimit
  let : IsProbabilityMeasure P := hP
  have hcov : msCov cauchyMsLaw f 0 = cauchyGaussianCov :=
    funext fun s ↦ funext fun t ↦ msCov_cauchy hfm hcanon s t
  have hq (s : E2) : D2M 0 s s / 2 = -‖s‖ ^ 2 / (2 * Real.pi ^ 2) := by
    rw [hD0]
    change -((Real.pi ^ 2)⁻¹ * ⟪s, s⟫) / 2 = _
    rw [real_inner_self_eq_norm_sq]
    field_simp [Real.pi_ne_zero]
  have hsl' : ∀ᵐ ω ∂P, ∀ s, s ≠ Real.pi • slold ω →
      G ω s + D2M 0 s s / 2 < G ω (Real.pi • slold ω) +
        D2M 0 (Real.pi • slold ω) (Real.pi • slold ω) / 2 := by
    filter_upwards [hsl] with ω hω s hs
    simpa only [hq, sub_eq_add_neg, neg_div] using hω s hs
  have hfc' : ∀ᵐ z ∂cauchyMsLaw, ContinuousAt (f z.2.2) (-⟪z.2.2, (0 : E2)⟫) := by
    have hproj : Measurable (fun z : Bool × ℝ × E2 ↦ z.2.2) :=
      measurable_snd.comp measurable_snd
    simpa only [cauchyMsLaw] using
      ae_of_ae_map hproj.aemeasurable hfc
  refine ⟨Ω, inferInstance, P, slold, G, hP, hGm, hGc, hGP, hslm, hsl, ?_⟩
  rw [← hcov] at hGP
  simpa only [sub_zero] using weakConv_msVecEstimator_argmax cauchyMsLaw hd hfm
    (fun v t ↦ (hfB v t).1) (fun v t ↦ (le_abs_self _).trans (hfB v t).2) hx
    (isCompact_closedBall (0 : E2) 1) (convex_closedBall 0 1)
    (by norm_num : (0 : ℝ) < 1) ball_subset_closedBall hfc'
    (fun b _ ↦ hDM b) (fun b _ ↦ hD2M b) hD2c.continuousAt hpd
    (fun b _ hb ↦ hUnique b hb) hGm hGc hGP hslm hsl' hΘ
    (tendsto_near_cauchySample hat hmax)

/-- A hypothesis-free ACTUAL sampling client: NEW finite-prefix measurable
near maximizers, nonconstant positive-probability n=1 behavior, derived
consistency/cube-root rate and display9 for the full constructed Cauchy GP.
This is THIS global model, not generic MS/CRA or CMS/optimality closure.
CJN (2020), Theorem1 display9 and Section4.1, main pp.2210–2212. -/
theorem exists_cauchy_sampling :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (slold : Ω → E2) (G : Ω → E2 → ℝ)
      (hat : ∀ n, (Fin n → Bool × ℝ × E2) → E2), IsProbabilityMeasure P ∧
      (∀ s, Measurable (fun ω ↦ G ω s)) ∧ (∀ ω, Continuous (G ω)) ∧
      IsCenteredGaussianProcess (fun s ω ↦ G ω s) cauchyGaussianCov P ∧
      Measurable (fun ω ↦ Real.pi • slold ω) ∧
      (∀ᵐ ω ∂P, ∀ s, s ≠ Real.pi • slold ω →
        G ω s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2) <
          G ω (Real.pi • slold ω) - ‖Real.pi • slold ω‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
      (∀ n, Measurable (hat n)) ∧ (∀ (n : ℕ) x, hat n x ∈ closedBall (0 : E2) 1) ∧
      (∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hat n x) (x i) + ermBootTol n) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (canonLaw cauchyMsLaw)
        {ω | ∃ θ ∈ closedBall (0 : E2) 1,
          (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (hat n (fun i ↦ ω i)) (ω i) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
              (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (ω i)}) atTop (𝓝 0)) ∧
      TendstoOuterProb (canonLaw cauchyMsLaw) (fun n ω ↦ hat n (fun i ↦ ω i))
        atTop (fun _ ↦ (0 : E2)) ∧
      MEstimators.BoundedOuterProb (fun _ : ℕ ↦ canonLaw cauchyMsLaw)
        (fun n ω ↦ (n : ℝ) ^ (1 / 3 : ℝ) * ‖hat n (fun i ↦ ω i)‖) ∧
      (0 < (canonLaw cauchyMsLaw)
        {ω | 1 / 2 < ⟪msVecBasis 0, hat 1 (fun i ↦ ω i)⟫} ∧
       0 < (canonLaw cauchyMsLaw)
        {ω | ⟪msVecBasis 0, hat 1 (fun i ↦ ω i)⟫ < -1 / 2}) ∧
      WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hat n x) atTop
          (P.map (fun ω ↦ Real.pi • slold ω)) := by
  obtain ⟨hat, hm, hΘ, hmax⟩ := exists_measurable_cauchySample
  obtain ⟨Ω, _, P, slold, G, hP, hGm, hGc, hGP, hslm, hsl, hw⟩ :=
    weakConv_cauchySample_argmax hat hΘ hmax
  obtain ⟨hcons, hrate⟩ := cauchySample_consistency_and_rate hat hΘ hmax
  exact ⟨Ω, inferInstance, P, slold, G, hat, hP, hGm, hGc, hGP, hslm, hsl,
    hm, hΘ, hmax, tendsto_near_cauchySample_canon hat hmax, hcons, hrate,
    cauchySample_nonconstant_canon hat hmax, hw⟩

end EmpiricalProcess.CubeRoot.CauchySampling
