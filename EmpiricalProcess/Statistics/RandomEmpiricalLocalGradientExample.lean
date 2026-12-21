/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalLocalGradientSource
import EmpiricalProcess.Probability.KleinRio
import EmpiricalProcess.Donsker.Elliptical
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A local non-polynomial scalar drift model

For Problem 3.13.5 of van der Vaart and Wellner (2023), p. 584, the actual
fair-Bool law and theta(u)=exp(u^2) give a local source example. True function
L2 and L-infinity balls of radius one control every indexed profile at both
positive-mass atoms. The RAW maximal-gradient moments are derived for the
whole original measurable profile class, without global polynomial growth.
-/

namespace EmpiricalProcess.RandomEmpiricalLocalGradientExp

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open RandomEmpiricalLocalGradient
open scoped ENNReal NNReal

local notation "P" => KleinRio.fairCoin

/-- The nonlinear source criterion has a non-polynomial derivative. -/
noncomputable def criterion (u : ℝ) : ℝ := Real.exp (u ^ 2)

/-- Its actual pointwise derivative as a continuous linear map. -/
noncomputable def derivative (u : ℝ) : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (u ^ 2) * (2 * u))

theorem hasFDerivAt_criterion (u : ℝ) : HasFDerivAt criterion (derivative u) u := by
  simpa [criterion, derivative] using! ((hasDerivAt_pow 2 u).exp).hasFDerivAt

theorem continuous_derivative : Continuous derivative := by
  apply (continuous_clm_apply (𝕜 := ℝ)).2
  intro v
  simp only [derivative, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  fun_prop

/-- The original center is zero at false and one at true. -/
def base (b : Bool) : ℝ := if b then 1 else 0

/-- The nonconstant tangent direction is the true indicator. -/
def direction (b : Bool) : ℝ := if b then 1 else 0

/-- A nonzero step sequence for actual varying-direction differentiation. -/
noncomputable def step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 10)

private theorem bool_memLp (p : ℝ≥0∞) (f : Bool → ℝ) : MemLp f p P := by
  apply MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable
    (max |f false| |f true|)
  filter_upwards with b
  rw [Real.norm_eq_abs]
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem atom_ne_zero (b : Bool) : P {b} ≠ 0 := by
  cases b <;> simp [KleinRio.fairCoin]

private theorem l2_toReal_eq (f : Bool → ℝ) :
    (eLpNorm f 2 P).toReal = Real.sqrt ((f true ^ 2 + f false ^ 2) / 2) := by
  rw [eLpNorm_two_eq_ofReal_sqrt (bool_memLp 2 f),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), KleinRio.integral_fairCoin]

private theorem abs_at_lt_two_of_l2_lt_one (f : Bool → ℝ) (hf : eLpNorm f 2 P < 1)
    (b : Bool) : |f b| < 2 := by
  have hr := (ENNReal.toReal_lt_toReal (bool_memLp 2 f).eLpNorm_ne_top
    ENNReal.one_ne_top).2 hf
  rw [ENNReal.toReal_one, l2_toReal_eq] at hr
  by_contra h
  have hge : 2 ≤ |f b| := le_of_not_gt h
  have hs : (4 : ℝ) ≤ f b ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.2 hge) (show 0 ≤ |f b| + 2 by positivity)
    nlinarith [sq_abs (f b)]
  have hI : (1 : ℝ) ≤ (f true ^ 2 + f false ^ 2) / 2 := by
    cases b <;> nlinarith [sq_nonneg (f true), sq_nonneg (f false)]
  have hsqrt := Real.sqrt_le_sqrt hI
  rw [Real.sqrt_one] at hsqrt
  linarith

private theorem abs_at_lt_one_of_top_lt_one (f : Bool → ℝ)
    (hf : eLpNorm f ⊤ P < 1) (b : Bool) : |f b| < 1 := by
  have hae : ∀ᵐ x ∂P, ‖f x‖ₑ ≤ eLpNorm f ⊤ P := by
    rw [eLpNorm_exponent_top (measurable_of_countable f).aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  have hb := ae_iff_of_countable.1 hae b (atom_ne_zero b)
  have hr := ENNReal.toReal_mono (bool_memLp ⊤ f).eLpNorm_ne_top hb
  have ht := (ENNReal.toReal_lt_toReal (bool_memLp ⊤ f).eLpNorm_ne_top
    ENNReal.one_ne_top).2 hf
  simp only [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_one] at hr ht
  exact hr.trans_lt ht

private theorem abs_profile_two_lt_three (η : Bool → ℝ)
    (hη : η ∈ measurableProfileBall P 2 base 1) (b : Bool) : |η b| < 3 := by
  have hn : eLpNorm (η - base) 2 P < 1 := by simpa only [ENNReal.ofReal_one] using hη.2.2
  have hd := abs_at_lt_two_of_l2_lt_one (η - base) hn b
  have hb : |base b| ≤ 1 := by cases b <;> norm_num [base]
  have htriangle : |η b| ≤ |η b - base b| + |base b| := by
    simpa only [Real.norm_eq_abs, sub_add_cancel] using!
      norm_add_le (η b - base b) (base b)
  simp only [Pi.sub_apply] at hd
  linarith

private theorem abs_profile_top_lt_three (η : Bool → ℝ)
    (hη : η ∈ measurableProfileBall P ⊤ base 1) (b : Bool) : |η b| < 3 := by
  have hn : eLpNorm (η - base) ⊤ P < 1 := by simpa only [ENNReal.ofReal_one] using hη.2.2
  have hd := abs_at_lt_one_of_top_lt_one (η - base) hn b
  have hb : |base b| ≤ 1 := by cases b <;> norm_num [base]
  have htriangle : |η b| ≤ |η b - base b| + |base b| := by
    simpa only [Real.norm_eq_abs, sub_add_cancel] using!
      norm_add_le (η b - base b) (base b)
  simp only [Pi.sub_apply] at hd
  linarith

private noncomputable def envelopeBound : ℝ := 6 * Real.exp 9

private theorem envelopeBound_nonneg : 0 ≤ envelopeBound := by
  unfold envelopeBound
  positivity

private theorem norm_derivative_le (u : ℝ) (hu : |u| ≤ 3) :
    ‖derivative u‖ ≤ envelopeBound := by
  have hs : u ^ 2 ≤ 9 := by nlinarith [sq_abs u, abs_nonneg u]
  have he : Real.exp (u ^ 2) ≤ Real.exp 9 := Real.exp_le_exp.2 hs
  rw [derivative, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs,
    abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc Real.exp (u ^ 2) * (2 * |u|) ≤ Real.exp 9 * (2 * 3) := by
        gcongr
    _ = envelopeBound := by unfold envelopeBound; ring

private theorem raw_moment_finite_of_profiles {p : ℝ≥0∞} {q : ℝ} (hq : 0 ≤ q)
    (hprofiles : ∀ η ∈ measurableProfileBall P p base 1, ∀ b, |η b| < 3) :
    outerLIntegral P (rawLocalGradientMoment P p base 1 derivative q) < ⊤ := by
  have hpoint (b : Bool) : rawLocalGradientMoment P p base 1 derivative q b ≤
      ENNReal.ofReal (envelopeBound ^ q) := by
    refine iSup₂_le fun η hη => ?_
    have hd := norm_derivative_le (η b) (hprofiles η hη b).le
    have hnorm : ‖derivative (η b)‖ₑ ≤ ENNReal.ofReal envelopeBound := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hd
    exact (ENNReal.rpow_le_rpow hnorm hq).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg envelopeBound_nonneg hq)
  calc outerLIntegral P (rawLocalGradientMoment P p base 1 derivative q) ≤
      ∫⁻ _b : Bool, ENNReal.ofReal (envelopeBound ^ q) ∂P :=
        outerLIntegral_le_lintegral measurable_const hpoint
    _ = ENNReal.ofReal (envelopeBound ^ q) := by
      rw [lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Every ACTUAL measurable L2 profile in the true radius-one ball is controlled;
the full RAW maximal-gradient second moment is therefore finite. -/
theorem rawMoment_two_finite :
    outerLIntegral P (rawLocalGradientMoment P 2 base 1 derivative 2) < ⊤ :=
  raw_moment_finite_of_profiles (by norm_num) abs_profile_two_lt_three

/-- The infinity/one endpoint retains the TRUE essential-norm function ball and
derives the full RAW maximal-gradient first moment at both positive-mass atoms. -/
theorem rawMoment_top_finite :
    outerLIntegral P (rawLocalGradientMoment P ⊤ base 1 derivative 1) < ⊤ :=
  raw_moment_finite_of_profiles (by norm_num) abs_profile_top_lt_three

/-- The ORIGINAL directions vary with n in both data coordinates. -/
noncomputable def varyingDirection (n : ℕ) (b : Bool) : ℝ := direction b + step n

/-- The original local profile in the scalar population statistic. -/
noncomputable def perturbed (n : ℕ) (b : Bool) : ℝ :=
  base b + step n • varyingDirection n b

private noncomputable def profile (p : ℝ≥0∞) (f : Bool → ℝ) : Lp ℝ p P :=
  (bool_memLp p f).toLp f

private theorem profile_ae (p : ℝ≥0∞) (f : Bool → ℝ) :
    (profile p f : Bool → ℝ) =ᵐ[P] f := MemLp.coeFn_toLp (bool_memLp p f)

private theorem profile_add_smul_ae {p : ℝ≥0∞} (a h : Lp ℝ p P) (t : ℝ) :
    (fun b => (a + t • h) b) =ᵐ[P] (fun b => a b + t • h b) := by
  filter_upwards [Lp.coeFn_add a (t • h), Lp.coeFn_smul t h] with b hb hs
  simpa only [Pi.add_apply, Pi.smul_apply, hs] using hb

private theorem norm_profile_le_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Bool → ℝ)
    (hf : ∀ b, |f b| ≤ 1) : ‖profile p f‖ ≤ 1 := by
  rw [profile, Lp.norm_toLp]
  have hbound := eLpNorm_le_of_ae_bound (p := p) (bool_memLp p f).aestronglyMeasurable
    (Eventually.of_forall fun b => by simpa only [Real.norm_eq_abs] using hf b)
  have he : eLpNorm f p P ≤ 1 := by
    simpa only [measure_univ, ENNReal.one_rpow, ENNReal.ofReal_one, one_mul] using! hbound
  have hr := ENNReal.toReal_mono ENNReal.one_ne_top he
  simpa only [ENNReal.toReal_one] using hr

private theorem step_pos (n : ℕ) : 0 < step n := by
  unfold step
  positivity

private theorem step_le (n : ℕ) : step n ≤ 1 / 10 := by
  unfold step
  apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10)
  nlinarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]

private theorem tendsto_step_zero : Tendsto step atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 10) atTop atTop :=
    tendsto_atTop_add_const_right atTop 10 tendsto_natCast_atTop_atTop
  refine (tendsto_inv_atTop_zero.comp hcast).congr fun n => ?_
  change ((n : ℝ) + 10)⁻¹ = 1 / ((n : ℝ) + 10)
  rw [one_div]

private theorem concrete_limit {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ} (hq : 1 ≤ q)
    [ENNReal.HolderTriple (ENNReal.ofReal q) p 1]
    (hM : outerLIntegral P (rawLocalGradientMoment P p base 1 derivative q) < ⊤) :
    Tendsto (fun n => ((∫ b, criterion (perturbed n b) ∂P) -
      ∫ b, criterion (base b) ∂P) / step n) atTop (𝓝 (Real.exp 1)) := by
  let f₀ : Lp ℝ p P := profile p base
  let h : Lp ℝ p P := profile p direction
  let e : Lp ℝ p P := profile p (fun _ => 1)
  let u : ℕ → Lp ℝ p P := fun n => h + step n • e
  have hh : ‖h‖ ≤ 1 := norm_profile_le_one (p := p) direction
    (by intro b; cases b <;> norm_num [direction])
  have he : ‖e‖ ≤ 1 := norm_profile_le_one (p := p) (fun _ => 1) (by intro b; norm_num)
  have hunorm (n : ℕ) : ‖u n‖ ≤ 2 := by
    calc ‖u n‖ ≤ ‖h‖ + ‖step n • e‖ := norm_add_le _ _
      _ = ‖h‖ + step n * ‖e‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (step_pos n)]
      _ ≤ 1 + (1 / 10 : ℝ) * 1 :=
        add_le_add hh (mul_le_mul (step_le n) he (norm_nonneg _) (by norm_num))
      _ ≤ 2 := by norm_num
  have hu : Tendsto u atTop (𝓝 h) := by
    have hc : Tendsto (fun _ : ℕ => h) atTop (𝓝 h) := tendsto_const_nhds
    have hec : Tendsto (fun _ : ℕ => e) atTop (𝓝 e) := tendsto_const_nhds
    simpa only [u, zero_smul, add_zero] using hc.add (tendsto_step_zero.smul hec)
  have hmem (n : ℕ) : f₀ + step n • u n ∈ ball f₀ 1 := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (step_pos n)]
    calc step n * ‖u n‖ ≤ (1 / 10 : ℝ) * 2 :=
        mul_le_mul (step_le n) (hunorm n) (norm_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  obtain ⟨L, hFormula, hHad, hBaseInt, hLocalInt⟩ :=
    hadamardDiff_mean_of_rawLocalGradient P hasFDerivAt_criterion continuous_derivative
      (bool_memLp p base) (ρ := 1) (by norm_num) hq hM
  have hL : L h = Real.exp 1 := by
    rw [hFormula h]
    calc (∫ b, derivative (base b) (h b) ∂P) =
        ∫ b, derivative (base b) (direction b) ∂P := by
          apply integral_congr_ae
          filter_upwards [profile_ae p direction] with b hb
          rw [show h b = direction b from hb]
      _ = Real.exp 1 := by
        rw [KleinRio.integral_fairCoin]
        norm_num [derivative, base, direction, ContinuousLinearMap.toSpanSingleton_apply]
  have huAE (n : ℕ) : (fun b => u n b) =ᵐ[P] (fun b => varyingDirection n b) := by
    filter_upwards [profile_add_smul_ae h e (step n), profile_ae p direction,
      profile_ae p (fun _ => 1)] with b hb hdir hone
    change h b = direction b at hdir
    change e b = 1 at hone
    simpa only [hdir, hone, smul_eq_mul, mul_one, varyingDirection, u] using hb
  have hηAE (n : ℕ) : (fun b => (f₀ + step n • u n) b) =ᵐ[P]
      (fun b => perturbed n b) := by
    filter_upwards [profile_add_smul_ae f₀ (u n) (step n), profile_ae p base,
      huAE n] with b hb hbase hdir
    change f₀ b = base b at hbase
    simpa only [hbase, hdir, perturbed] using hb
  have hmean (n : ℕ) : meanMap criterion (f₀ + step n • u n) =
      ∫ b, criterion (perturbed n b) ∂P := by
    apply integral_congr_ae
    filter_upwards [hηAE n] with b hb
    rw [hb]
  have hmean₀ : meanMap criterion f₀ = ∫ b, criterion (base b) ∂P :=
    meanMap_toLp criterion (bool_memLp p base)
  have hlim := hHad.tendsto step u h (by trivial) (fun n => (step_pos n).ne')
    tendsto_step_zero hu hmem
  change Tendsto (fun n => (step n)⁻¹ •
    (meanMap criterion (f₀ + step n • u n) - meanMap criterion f₀)) atTop (𝓝 (L h)) at hlim
  simpa only [hmean, hmean₀, hL, smul_eq_mul, div_eq_inv_mul] using! hlim

/-- The NEW literal-RAW source theorem is active at p=2 on the original scalar
statistic, with nonconstant varying directions and every source input discharged. -/
theorem tendsto_mean_diffQuot_two :
    Tendsto (fun n => ((∫ b, criterion (perturbed n b) ∂P) -
      ∫ b, criterion (base b) ∂P) / step n) atTop (𝓝 (Real.exp 1)) := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : ENNReal.HolderTriple (ENNReal.ofReal (2 : ℝ)) 2 1 := by
    simpa using (inferInstance : ENNReal.HolderTriple 2 2 1)
  exact concrete_limit (p := 2) (q := 2) (by norm_num) rawMoment_two_finite

/-- The SAME NEW source theorem is active at p=infinity,q=1, with the true
essential-norm function ball and actual varying-profile scalar statistic. -/
theorem tendsto_mean_diffQuot_top :
    Tendsto (fun n => ((∫ b, criterion (perturbed n b) ∂P) -
      ∫ b, criterion (base b) ∂P) / step n) atTop (𝓝 (Real.exp 1)) := by
  let : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  let : ENNReal.HolderTriple (ENNReal.ofReal (1 : ℝ)) ⊤ 1 := by
    simpa using (inferInstance : ENNReal.HolderTriple 1 ⊤ 1)
  exact concrete_limit (p := ⊤) (q := 1) (by norm_num) rawMoment_top_finite

/-- The derived source derivative limit is nonzero. -/
theorem source_derivative_positive : 0 < Real.exp 1 := Real.exp_pos 1

/-- This active p=2 local-gradient source example lies OUTSIDE the OLD global
linear derivative-growth interface. No nonnegative constants bound its derivative
by a+b|u| on all real inputs. This is a model separation, not a source error. -/
theorem not_global_linear_growth :
    ¬ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ u, ‖derivative u‖ ≤ a + b * |u| := by
  rintro ⟨a, b, ha, hb, hbound⟩
  let S := max (max a b) 1
  let u := S + 1
  have hS1 : 1 ≤ S := le_max_right _ _
  have hu1 : 1 ≤ u := by dsimp [u]; linarith
  have hu0 : 0 < u := by linarith
  have haS : a ≤ S := (le_max_left a b).trans (le_max_left _ _)
  have hbS : b ≤ S := (le_max_right a b).trans (le_max_left _ _)
  have hau : a ≤ u := by dsimp [u]; linarith
  have hbu : b ≤ u := by dsimp [u]; linarith
  have he : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
  have hlower := mul_le_mul_of_nonneg_right he (show 0 ≤ 2 * u by positivity)
  have hnorm : ‖derivative u‖ = Real.exp (u ^ 2) * (2 * u) := by
    rw [derivative, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.exp_pos _) (by positivity))]
  have hupper : Real.exp (u ^ 2) * (2 * u) ≤ a + b * u := by
    simpa only [hnorm, abs_of_pos hu0] using hbound u
  have hab : a + b * u ≤ u + u ^ 2 := by
    calc a + b * u ≤ u + u * u := add_le_add hau (mul_le_mul_of_nonneg_right hbu hu0.le)
      _ = u + u ^ 2 := by ring
  have hcubic : u ^ 2 ≤ u ^ 3 := by
    have hprod := mul_nonneg (sq_nonneg u) (sub_nonneg.2 hu1)
    nlinarith
  nlinarith [sq_nonneg u]

end EmpiricalProcess.RandomEmpiricalLocalGradientExp
