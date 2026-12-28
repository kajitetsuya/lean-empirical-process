/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniformDonskerIntrinsic
import EmpiricalProcess.Statistics.UniformDonskerIntrinsicConverse
import EmpiricalProcess.Donsker.UniformEntropyDiscrete
import EmpiricalProcess.Bracketing.L2Donsker
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Bernoulli slopes at the source intrinsic metric

An infinite slope class on Bool provides a nonzero model for Theorem 2.8.2
(van der Vaart and Wellner (2023), pp. 259–261). The Bernoulli parameter varies
in [1/4,3/4]. The envelope is one, and intrinsic distances and bridge covariance
come directly from the two-point moments, rather than from L2-only assumptions.
-/

namespace EmpiricalProcess.UniformBernoulliSlopes

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-- The varying data laws in the intrinsic Theorem 2.8.2 example (pp. 259–261). -/
noncomputable def bernoulliSlopeLaw (p : Icc (1 / 4 : ℝ) (3 / 4)) : Measure Bool :=
  ENNReal.ofReal (p : ℝ) • Measure.dirac true +
    ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac false

private theorem p_nonneg (p : Icc (1 / 4 : ℝ) (3 / 4)) : 0 ≤ (p : ℝ) := by
  linarith [p.2.1]

private theorem one_sub_p_nonneg (p : Icc (1 / 4 : ℝ) (3 / 4)) : 0 ≤ 1 - (p : ℝ) := by
  linarith [p.2.2]

/-- Probability structure of the Bernoulli family in the source-intrinsic
Theorem 2.8.2 (pp. 259–261) example. -/
instance isProbabilityMeasure_bernoulliSlopeLaw (p : Icc (1 / 4 : ℝ) (3 / 4)) :
    IsProbabilityMeasure (bernoulliSlopeLaw p) := by
  refine ⟨?_⟩
  simp only [bernoulliSlopeLaw, _root_.add_apply, _root_.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (p_nonneg p) (one_sub_p_nonneg p)]
  have he : (p : ℝ) + (1 - (p : ℝ)) = 1 := by ring
  rw [he, ENNReal.ofReal_one]

private theorem finite_bernoulliSlopeLaw (p : Icc (1 / 4 : ℝ) (3 / 4)) :
    IsFinitelyDiscrete (bernoulliSlopeLaw p) := by
  refine ⟨2, (fun j => if j = 0 then true else false),
    (fun j => if j = 0 then (p : ℝ).toNNReal else (1 - (p : ℝ)).toNNReal), ?_⟩
  simp [Fin.sum_univ_two, bernoulliSlopeLaw, ENNReal.ofReal]

private theorem bool_memLp (p : Icc (1 / 4 : ℝ) (3 / 4)) (f : Bool → ℝ) :
    MemLp f 2 (bernoulliSlopeLaw p) :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
  lt_top_iff_ne_top.2 ((finite_bernoulliSlopeLaw p).eLpNorm_ne_top
    (measurable_of_countable f) two_ne_zero ENNReal.ofNat_ne_top)

private theorem integral_coin (p : Icc (1 / 4 : ℝ) (3 / 4)) (f : Bool → ℝ) :
    ∫ x, f x ∂bernoulliSlopeLaw p = (p : ℝ) * f true + (1 - (p : ℝ)) * f false := by
  rw [bernoulliSlopeLaw, integral_add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  rw [ENNReal.toReal_ofReal (p_nonneg p), ENNReal.toReal_ofReal (one_sub_p_nonneg p)]
  rfl

private theorem covariance_coin (p : Icc (1 / 4 : ℝ) (3 / 4)) (f g : Bool → ℝ) :
    cov[f, g; bernoulliSlopeLaw p] = (p : ℝ) * (1 - (p : ℝ)) *
      (f true - f false) * (g true - g false) := by
  rw [covariance_eq_sub (bool_memLp p f) (bool_memLp p g)]
  simp only [integral_coin, Pi.mul_apply]
  ring

private theorem variance_coin (p : Icc (1 / 4 : ℝ) (3 / 4)) (f : Bool → ℝ) :
    Var[f; bernoulliSlopeLaw p] = (p : ℝ) * (1 - (p : ℝ)) * (f true - f false) ^ 2 := by
  rw [← covariance_self (bool_memLp p f).aemeasurable, covariance_coin]
  ring

/-- The infinite-class functions in the source Theorem 2.8.2 (pp. 259–261) model. -/
noncomputable def slope (t : Icc (0 : ℝ) 1) (x : Bool) : ℝ := if x then (t : ℝ) else 0

/-- All slopes in [0,1], retaining an infinite actual function class in the
Theorem 2.8.2 (pp. 259–261) model. -/
noncomputable def slopeClass : Set (Bool → ℝ) := range slope

private theorem slope_bound (t : Icc (0 : ℝ) 1) (x : Bool) : |slope t x| ≤ 1 := by
  cases x <;> simp [slope, abs_of_nonneg t.2.1, t.2.2]

private theorem class_bound : ∀ f ∈ slopeClass, ∀ x, |f x| ≤ (1 : ℝ) := by
  rintro f ⟨t, rfl⟩ x
  exact slope_bound t x

private theorem class_measurable : ∀ f ∈ slopeClass, Measurable f :=
  fun f _ => measurable_of_countable f

private theorem class_nonempty : slopeClass.Nonempty :=
  ⟨slope ⟨0, by norm_num⟩, ⟨⟨0, by norm_num⟩, rfl⟩⟩

/-- The nonzero standard deviation in the varying Bernoulli Theorem 2.8.2
(pp. 259–261) example. -/
noncomputable def coinStdDev (p : Icc (1 / 4 : ℝ) (3 / 4)) : ℝ :=
  Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))

private theorem coinStdDev_sq (p : Icc (1 / 4 : ℝ) (3 / 4)) :
    coinStdDev p ^ 2 = (p : ℝ) * (1 - (p : ℝ)) :=
  Real.sq_sqrt (mul_nonneg (p_nonneg p) (one_sub_p_nonneg p))

private theorem coin_variance_lower (p : Icc (1 / 4 : ℝ) (3 / 4)) :
    (1 / 16 : ℝ) ≤ (p : ℝ) * (1 - (p : ℝ)) := by
  have h := mul_le_mul p.2.1 (by linarith [p.2.2] : (1 / 4 : ℝ) ≤ 1 - (p : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (p_nonneg p)
  norm_num at h
  exact h

private theorem class_false {f : Bool → ℝ} (hf : f ∈ slopeClass) : f false = 0 := by
  obtain ⟨t, rfl⟩ := hf
  rfl

private theorem intrinsic_sq (p : Icc (1 / 4 : ℝ) (3 / 4)) (f g : Bool → ℝ) :
    (centeredL2Dist (bernoulliSlopeLaw p) f g).toReal ^ 2 =
      (p : ℝ) * (1 - (p : ℝ)) * (f true - g true - (f false - g false)) ^ 2 := by
  have hf := bool_memLp p f
  have hg := bool_memLp p g
  have hc : MemLp (fun x => (f - g) x - ∫ z, (f - g) z ∂bernoulliSlopeLaw p)
      2 (bernoulliSlopeLaw p) := (hf.sub hg).sub (memLp_const _)
  have he : centeredL2Dist (bernoulliSlopeLaw p) f g =
      eLpNorm (fun x => (f - g) x - ∫ z, (f - g) z ∂bernoulliSlopeLaw p)
        2 (bernoulliSlopeLaw p) := by
    unfold centeredL2Dist
    have hi : (∫ z, (f - g) z ∂bernoulliSlopeLaw p) =
        (∫ z, f z ∂bernoulliSlopeLaw p) - ∫ z, g z ∂bernoulliSlopeLaw p := by
      simpa only [Pi.sub_apply] using
        integral_sub (hf.integrable one_le_two) (hg.integrable one_le_two)
    rw [hi]
    rfl
  rw [he, eLpNorm_two_toReal_eq_sqrt hc, Real.sq_sqrt
    (integral_nonneg fun x => sq_nonneg _)]
  rw [← variance_eq_integral (hf.sub hg).aemeasurable, variance_coin]
  rfl

/-- Exact intrinsic distances for the nonzero infinite-class instance of
Theorem 2.8.2 (van der Vaart and Wellner (2023), pp. 259–261). -/
theorem centeredL2Dist_slope (p : Icc (1 / 4 : ℝ) (3 / 4)) (s t : Icc (0 : ℝ) 1) :
    centeredL2Dist (bernoulliSlopeLaw p) (slope s) (slope t) =
      ENNReal.ofReal (coinStdDev p * |(s : ℝ) - (t : ℝ)|) := by
  have hsq := intrinsic_sq p (slope s) (slope t)
  simp only [slope, Bool.false_eq_true, ↓reduceIte, sub_zero] at hsq
  have hσ : 0 ≤ coinStdDev p := Real.sqrt_nonneg _
  have hs : 0 ≤ (centeredL2Dist (bernoulliSlopeLaw p) (slope s) (slope t)).toReal :=
    ENNReal.toReal_nonneg
  have ht : 0 ≤ coinStdDev p * |(s : ℝ) - (t : ℝ)| := mul_nonneg hσ (abs_nonneg _)
  have he : (centeredL2Dist (bernoulliSlopeLaw p) (slope s) (slope t)).toReal =
      coinStdDev p * |(s : ℝ) - (t : ℝ)| := by
    have heq : (centeredL2Dist (bernoulliSlopeLaw p) (slope s) (slope t)).toReal ^ 2 =
        (coinStdDev p * |(s : ℝ) - (t : ℝ)|) ^ 2 := by
      rw [mul_pow, coinStdDev_sq, sq_abs]
      exact hsq
    nlinarith
  rw [← he, ENNReal.ofReal_toReal
    (centeredL2Dist_ne_top (bool_memLp p _) (bool_memLp p _))]

private theorem sigma_le_one (p : Icc (1 / 4 : ℝ) (3 / 4)) : coinStdDev p ≤ 1 := by
  have hs := coinStdDev_sq p
  have hp := p_nonneg p
  have hp' := one_sub_p_nonneg p
  nlinarith [sq_nonneg ((p : ℝ) - 1 / 2), Real.sqrt_nonneg
    ((p : ℝ) * (1 - (p : ℝ)))]

private theorem sigma_ge_quarter (p : Icc (1 / 4 : ℝ) (3 / 4)) :
    (1 / 4 : ℝ) ≤ coinStdDev p := by
  have hs := coinStdDev_sq p
  have hp := coin_variance_lower p
  have hn : 0 ≤ coinStdDev p := Real.sqrt_nonneg _
  nlinarith

private theorem slope_nets (r : ℝ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ p : Icc (1 / 4 : ℝ) (3 / 4), ∃ S : Finset (Bool → ℝ), S.card ≤ N ∧
      (∀ g ∈ S, Measurable g ∧ MemLp g 2 (bernoulliSlopeLaw p)) ∧
      ∀ f ∈ slopeClass, ∃ g ∈ S,
        centeredL2Dist (bernoulliSlopeLaw p) f g < ENNReal.ofReal r := by
  classical
  obtain ⟨G, hGfin, hG⟩ := Metric.totallyBounded_iff.1
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).totallyBounded r hr
  let S : Finset (Bool → ℝ) := hGfin.toFinset.image
    (fun u => fun x : Bool => if x then u else 0)
  refine ⟨S.card, fun p => ⟨S, le_rfl, fun g _ =>
    ⟨measurable_of_countable g, bool_memLp p g⟩, ?_⟩⟩
  rintro f ⟨t, rfl⟩
  obtain ⟨u, hu, htu⟩ := mem_iUnion₂.1 (hG t.2)
  let g : Bool → ℝ := fun x => if x then u else 0
  refine ⟨g, Finset.mem_image.2 ⟨u, hGfin.mem_toFinset.2 hu, rfl⟩, ?_⟩
  have hd : |(t : ℝ) - u| < r := by
    simpa only [Metric.mem_ball, Real.dist_eq] using htu
  have hsq := intrinsic_sq p (slope t) g
  simp only [slope, g, Bool.false_eq_true, ↓reduceIte, sub_zero] at hsq
  have hs : (centeredL2Dist (bernoulliSlopeLaw p) (slope t) g).toReal < r := by
    have hσ := sigma_le_one p
    have hσ0 : 0 ≤ coinStdDev p := Real.sqrt_nonneg _
    have hσsq := coinStdDev_sq p
    have hn : 0 ≤ (centeredL2Dist (bernoulliSlopeLaw p) (slope t) g).toReal :=
      ENNReal.toReal_nonneg
    have he : (centeredL2Dist (bernoulliSlopeLaw p) (slope t) g).toReal ≤ |(t : ℝ) - u| := by
      have hv : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 := by nlinarith
      have hb := mul_le_mul_of_nonneg_right hv (sq_nonneg ((t : ℝ) - u))
      nlinarith [sq_abs ((t : ℝ) - u), abs_nonneg ((t : ℝ) - u)]
    exact he.trans_lt hd
  rw [← ENNReal.ofReal_toReal
    (centeredL2Dist_ne_top (bool_memLp p _) (bool_memLp p _))]
  exact (ENNReal.ofReal_lt_ofReal_iff hr).2 hs

private def coin : Bool → ℝ := fun x => if x then 1 else 0

private theorem empirical_sub_eq (p : Icc (1 / 4 : ℝ) (3 / 4))
    {f g : Bool → ℝ} (hf : f ∈ slopeClass) (hg : g ∈ slopeClass)
    {n : ℕ} (y : Fin n → Bool) :
    empProc (bernoulliSlopeLaw p) (f - g) y =
      (f true - g true) * empProc (bernoulliSlopeLaw p) coin y := by
  have he : f - g = fun x => (f true - g true) * coin x := by
    funext x
    cases x <;> simp [coin, class_false hf, class_false hg]
  rw [he, empProc_const_mul]

private theorem coefficient_lt (p : Icc (1 / 4 : ℝ) (3 / 4))
    {f g : Bool → ℝ} (hf : f ∈ slopeClass) (hg : g ∈ slopeClass)
    {r : ℝ} (hr : 0 < r)
    (hfg : centeredL2Dist (bernoulliSlopeLaw p) f g < ENNReal.ofReal r) :
    |f true - g true| < 4 * r := by
  obtain ⟨s, rfl⟩ := hf
  obtain ⟨t, rfl⟩ := hg
  rw [centeredL2Dist_slope] at hfg
  have hst := (ENNReal.ofReal_lt_ofReal_iff hr).1 hfg
  change |(s : ℝ) - (t : ℝ)| < 4 * r
  have hs := mul_le_mul_of_nonneg_right (sigma_ge_quarter p)
    (abs_nonneg ((s : ℝ) - (t : ℝ)))
  nlinarith

private theorem sample_coin_tail (p : Icc (1 / 4 : ℝ) (3 / 4)) (n : ℕ)
    {a : ℝ} (ha : 0 < a) :
    (Measure.pi fun _ : Fin n => bernoulliSlopeLaw p)
      {y | a ≤ |empProc (bernoulliSlopeLaw p) coin y|} ≤ ENNReal.ofReal (1 / a ^ 2) := by
  let Q := bernoulliSlopeLaw p
  have hc : Measurable coin := measurable_of_countable coin
  have hm : MemLp (coin ∘ canonSample 0) 2 (canonLaw Q) := by
    apply (memLp_map_measure_iff hc.aestronglyMeasurable
      (measurable_canonSample 0).aemeasurable).1
    simpa only [map_canonSample] using bool_memLp p coin
  obtain ⟨hY, hY0, hYv⟩ := integral_variance_empProc
    measurable_canonSample (iIndepFun_canonSample Q) (identDistrib_canonSample Q) hc hm n
  simp only [map_canonSample] at hY hY0 hYv
  have hv : Var[coin ∘ canonSample 0; canonLaw Q] ≤ 1 := by
    have hvar : Var[coin ∘ canonSample 0; canonLaw Q] = Var[coin; Q] := by
      rw [← variance_map (by rw [map_canonSample]; exact hc.aemeasurable)
        (measurable_canonSample 0).aemeasurable, map_canonSample]
    rw [hvar, variance_coin]
    simp only [coin, Bool.false_eq_true, ↓reduceIte, sub_zero, one_pow, mul_one]
    have hs := sigma_le_one p
    have hn : 0 ≤ coinStdDev p := Real.sqrt_nonneg _
    nlinarith [coinStdDev_sq p]
  have hb := meas_ge_le_variance_div_sq hY ha
  rw [hY0] at hb
  simp only [sub_zero] at hb
  have hba : Measurable (fun y : Fin n → Bool => |empProc Q coin y|) :=
    measurable_of_countable _
  have hmap : Measurable (fun (ω : ℕ → Bool) (j : Fin n) => canonSample (j : ℕ) ω) :=
    measurable_pi_iff.2 (fun j : Fin n => measurable_canonSample (𝒳 := Bool) (j : ℕ))
  rw [← map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample Q)
    (map_canonSample Q) n, Measure.map_apply hmap (measurableSet_le measurable_const hba)]
  exact hb.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (hYv.trans hv) (sq_nonneg a)))

private theorem intrinsic_empirical_equicontinuity :
    ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ p : Icc (1 / 4 : ℝ) (3 / 4),
        (Measure.pi fun _ : Fin n => bernoulliSlopeLaw p)
          {y | ∃ f ∈ slopeClass, ∃ g ∈ slopeClass,
            centeredL2Dist (bernoulliSlopeLaw p) f g < ENNReal.ofReal δ ∧
              x < |empProc (bernoulliSlopeLaw p) (f - g) y|} ≤ η := by
  intro x hx η hη
  obtain ⟨q, hq0, hqη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
  have hq : 0 < (q : ℝ) := by exact_mod_cast hq0
  let δ : ℝ := x * Real.sqrt q / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, Eventually.of_forall fun n p => ?_⟩
  have hsub : {y : Fin n → Bool | ∃ f ∈ slopeClass, ∃ g ∈ slopeClass,
      centeredL2Dist (bernoulliSlopeLaw p) f g < ENNReal.ofReal δ ∧
        x < |empProc (bernoulliSlopeLaw p) (f - g) y|} ⊆
      {y | x / (4 * δ) ≤ |empProc (bernoulliSlopeLaw p) coin y|} := by
    rintro y ⟨f, hf, g, hg, hfg, hlarge⟩
    rw [empirical_sub_eq p hf hg, abs_mul] at hlarge
    have hcoef := coefficient_lt p hf hg hδ hfg
    change x / (4 * δ) ≤ |empProc (bernoulliSlopeLaw p) coin y|
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right hcoef.le
      (abs_nonneg (empProc (bernoulliSlopeLaw p) coin y))
    linarith
  refine (measure_mono hsub).trans ((sample_coin_tail p n (by positivity)).trans ?_)
  apply le_trans _ hqη.le
  change ENNReal.ofReal (1 / (x / (4 * δ)) ^ 2) ≤ (q : ℝ≥0∞)
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  have hs : Real.sqrt (q : ℝ) ^ 2 = q := Real.sq_sqrt q.2
  have hs0 : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hq
  dsimp [δ]
  field_simp [hx.ne', hs0.ne']
  nlinarith

private noncomputable def slopeCoefficient : LInf slopeClass :=
  ⟨(fun f => (f : Bool → ℝ) true), memℓp_infty_iff.2 ⟨1, by
    rintro _ ⟨f, rfl⟩
    show ‖(f : Bool → ℝ) true‖ ≤ 1
    rw [Real.norm_eq_abs]
    exact class_bound f.1 f.2 true⟩⟩

private noncomputable def gaussianSlopePath (p : Icc (1 / 4 : ℝ) (3 / 4))
    (z : ℝ) : LInf slopeClass := (coinStdDev p * z) • slopeCoefficient

private theorem continuous_gaussianSlopePath (p : Icc (1 / 4 : ℝ) (3 / 4)) :
    Continuous (gaussianSlopePath p) :=
  (continuous_const.mul continuous_id).smul continuous_const

/-- A pinned, nonzero tight Gaussian path law for the infinite-class
Theorem 2.8.2 example (van der Vaart and Wellner (2023), pp. 259–261): the
continuous LInf image z↦(t↦sqrt(p(1-p))tz) of N(0,1). -/
noncomputable def gaussianSlopeLaw (p : Icc (1 / 4 : ℝ) (3 / 4)) :
    Measure (LInf slopeClass) := (gaussianReal 0 1).map (gaussianSlopePath p)

/-- Probability structure of the pinned Theorem 2.8.2 (pp. 259–261) model. -/
instance isProbabilityMeasure_gaussianSlopeLaw (p : Icc (1 / 4 : ℝ) (3 / 4)) :
    IsProbabilityMeasure (gaussianSlopeLaw p) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_gaussianSlopePath p).measurable.aemeasurable).2 inferInstance

private theorem tight_gaussianSlopeLaw (p : Icc (1 / 4 : ℝ) (3 / 4)) :
    IsTightMeasureSet {gaussianSlopeLaw p} := by
  have ht : IsTightMeasureSet {gaussianReal (0 : ℝ) 1} :=
    isTightMeasureSet_singleton_of_isSeparable (S := univ)
      (TopologicalSpace.IsSeparable.of_separableSpace (univ : Set ℝ)) (by simp)
  simpa only [image_singleton, gaussianSlopeLaw] using
    ht.map (continuous_gaussianSlopePath p)

private theorem gaussianSlopePath_apply (p : Icc (1 / 4 : ℝ) (3 / 4))
    (z : ℝ) (f : slopeClass) : gaussianSlopePath p z f =
      (coinStdDev p * (f : Bool → ℝ) true) * z := by
  change (coinStdDev p * z) * (f : Bool → ℝ) true = _
  ring

private theorem centered_gaussianSlopes (p : Icc (1 / 4 : ℝ) (3 / 4)) :
    IsCenteredGaussianProcess (fun f : slopeClass => fun z : ℝ => gaussianSlopePath p z f)
      (fun f g => cov[(f : Bool → ℝ), (g : Bool → ℝ); bernoulliSlopeLaw p])
        (gaussianReal 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have hbase : IsGaussianProcess (fun _ : slopeClass => fun z : ℝ => z)
        (gaussianReal 0 1) := by
      constructor
      intro J
      let L : ℝ →L[ℝ] (J → ℝ) :=
        ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
      exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal (0 : ℝ) 1)).map L
    have h := hbase.smul
        (fun f : slopeClass => coinStdDev p * (f : Bool → ℝ) true)
    simpa only [gaussianSlopePath_apply, smul_eq_mul] using h
  · intro f
    simp only [gaussianSlopePath_apply]
    rw [MeasureTheory.integral_const_mul, integral_id_gaussianReal, mul_zero]
  · intro f g
    simp only [gaussianSlopePath_apply]
    rw [ProbabilityTheory.covariance_const_mul_left,
      ProbabilityTheory.covariance_const_mul_right]
    rw [covariance_self (X := fun z : ℝ => z) aemeasurable_id,
      variance_fun_id_gaussianReal, covariance_coin]
    rw [class_false f.2, class_false g.2]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    rw [← coinStdDev_sq p]
    ring

private theorem pinned_marginals (p : Icc (1 / 4 : ℝ) (3 / 4))
    (k : ℕ) (c : Fin k → slopeClass) : (gaussianSlopeLaw p).map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l =>
        cov[(c j : Bool → ℝ), (c l : Bool → ℝ); bernoulliSlopeLaw p]) := by
  rw [gaussianSlopeLaw, Measure.map_map (continuous_coordVec c).measurable
    (continuous_gaussianSlopePath p).measurable]
  exact (centered_gaussianSlopes p).map_toLp_eq c

private theorem tight_law_unique {ν : Measure (LInf slopeClass)}
    [IsProbabilityMeasure ν] (p : Icc (1 / 4 : ℝ) (3 / 4))
    (ht : IsTightMeasureSet {ν})
    (hm : ∀ k (c : Fin k → slopeClass), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l =>
        cov[(c j : Bool → ℝ), (c l : Bool → ℝ); bernoulliSlopeLaw p])) :
    ν = gaussianSlopeLaw p := by
  have hcompact : ∀ {Q : Measure (LInf slopeClass)}, IsTightMeasureSet {Q} →
      ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf slopeClass), IsCompact K ∧
        Q Kᶜ ≤ ENNReal.ofReal ε := by
    intro Q hQ ε hε
    obtain ⟨K, hK, hQK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hQ
      _ (ENNReal.ofReal_pos.2 hε)
    exact ⟨K, hK, hQK Q (mem_singleton Q)⟩
  exact measure_eq_of_map_coordVec_eq (hcompact ht) (hcompact (tight_gaussianSlopeLaw p))
    (fun k c => (hm k c).trans (pinned_marginals p k c).symm)

/-- The pinned Gaussian limit in the infinite-class Theorem 2.8.2 example
(van der Vaart and Wellner (2023), pp. 259–261) has a coordinate of variance
at least 1/16 for every Bernoulli parameter in [1/4,3/4]. -/
theorem variance_gaussianSlopeLaw_unit (p : Icc (1 / 4 : ℝ) (3 / 4)) :
    (1 / 16 : ℝ) ≤ Var[fun z : LInf slopeClass =>
      z ⟨slope ⟨1, by norm_num⟩, ⟨⟨1, by norm_num⟩, rfl⟩⟩; gaussianSlopeLaw p] := by
  let t : slopeClass := ⟨slope ⟨1, by norm_num⟩, ⟨⟨1, by norm_num⟩, rfl⟩⟩
  change (1 / 16 : ℝ) ≤ Var[fun z : LInf slopeClass => z t; gaussianSlopeLaw p]
  rw [gaussianSlopeLaw, variance_map (continuous_apply_linf t).measurable.aemeasurable
    (continuous_gaussianSlopePath p).measurable.aemeasurable]
  have he : (fun z : ℝ => gaussianSlopePath p z t) = fun z => coinStdDev p * z := by
    funext z
    rw [gaussianSlopePath_apply]
    simp only [t, slope, ↓reduceIte, mul_one]
  change (1 / 16 : ℝ) ≤ Var[fun z : ℝ => gaussianSlopePath p z t; gaussianReal 0 1]
  rw [he, variance_const_mul, variance_fun_id_gaussianReal]
  simpa only [NNReal.coe_one, mul_one, coinStdDev_sq] using coin_variance_lower p

/-- The covariance in the pinned Theorem 2.8.2 (van der Vaart and Wellner
(2023), pp. 259–261) example is p(1-p)st. The unit slope has variance at least
1/16 throughout the parameter family, so the Gaussian laws are nonzero. -/
theorem covariance_slope (p : Icc (1 / 4 : ℝ) (3 / 4)) (s t : Icc (0 : ℝ) 1) :
    cov[slope s, slope t; bernoulliSlopeLaw p] =
      (p : ℝ) * (1 - (p : ℝ)) * (s : ℝ) * (t : ℝ) ∧
      (1 / 16 : ℝ) ≤ Var[slope ⟨1, by norm_num⟩; bernoulliSlopeLaw p] := by
  constructor
  · simp only [covariance_coin, slope, Bool.false_eq_true, ↓reduceIte, sub_zero]
  · simpa only [variance_coin, slope, Bool.false_eq_true, ↓reduceIte, sub_zero,
      one_pow, mul_one] using coin_variance_lower p

/-- The source-intrinsic Theorem 2.8.2 example (van der Vaart and Wellner
(2023), pp. 259–261) retains an infinite actual function class. -/
theorem slopeClass_infinite : slopeClass.Infinite := by
  have hi : Function.Injective slope := by
    intro s t h
    apply Subtype.ext
    have he := congrFun h true
    simpa only [slope, ↓reduceIte] using he
  have hI : (Icc (0 : ℝ) 1).Infinite := Icc_infinite (by norm_num : (0 : ℝ) < 1)
  have : Infinite (Icc (0 : ℝ) 1) := hI.to_subtype
  exact infinite_range_of_injective hi

/-- A fully discharged, infinite-class instance of the forward source-intrinsic
Theorem 2.8.2 (van der Vaart and Wellner (2023), pp. 259–261). Bernoulli laws
vary over p∈[1/4,3/4]. The intrinsic nets and empirical equicontinuity are derived
from their actual two-point moments. The constructed limit is identified with
the continuous LInf image sqrt(p(1-p))tZ of a standard normal variable.
The conclusion includes expected intrinsic moduli, integrable uniformly bounded
expected path norms, and the actual uniform bounded-Lipschitz convergence. -/
theorem uniform_intrinsic_bernoulli_slopes :
    ∃ hFi : ∀ p : Icc (1 / 4 : ℝ) (3 / 4),
        Integrable (fun _ : Bool => (1 : ℝ)) (bernoulliSlopeLaw p),
      (∀ p, WeakConv (fun n => Measure.pi fun _ : Fin n => bernoulliSlopeLaw p)
        (fun _n y => empProcLInf (bernoulliSlopeLaw p) (hFi p) class_bound y)
          atTop (gaussianSlopeLaw p)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ p,
        Integrable (fun z => (lInfModulus (fun f g : slopeClass =>
          centeredL2Dist (bernoulliSlopeLaw p) (f : Bool → ℝ) g)
            (ENNReal.ofReal r) z).toReal) (gaussianSlopeLaw p) ∧
          ∫ z, (lInfModulus (fun f g : slopeClass =>
            centeredL2Dist (bernoulliSlopeLaw p) (f : Bool → ℝ) g)
              (ENNReal.ofReal r) z).toReal ∂gaussianSlopeLaw p ≤ ε) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ p,
        Integrable (fun z : LInf slopeClass => ‖z‖) (gaussianSlopeLaw p) ∧
          ∫ z : LInf slopeClass, ‖z‖ ∂gaussianSlopeLaw p ≤ C) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ p,
        outerBLDist (Measure.pi fun _ : Fin n => bernoulliSlopeLaw p)
          (fun y => empProcLInf (bernoulliSlopeLaw p) (hFi p) class_bound y)
            (gaussianSlopeLaw p) ≤ ε := by
  obtain ⟨hFi, L, hLp, hLt, hm, hW, he, hn, hBL⟩ :=
    exists_uniformPreGaussian_intrinsic_expected (P := bernoulliSlopeLaw)
      class_nonempty class_measurable measurable_const (fun _ => zero_le_one)
        class_bound (isUniformlySqIntegrable_one bernoulliSlopeLaw)
          slope_nets intrinsic_empirical_equicontinuity
  have hL : L = gaussianSlopeLaw := by
    funext p
    have : IsProbabilityMeasure (L p) := hLp p
    exact tight_law_unique p (hLt p) (hm p)
  subst L
  exact ⟨hFi, hW, he, hn, hBL⟩

/-- A fully discharged instance of the converse source-intrinsic Theorem 2.8.2
(van der Vaart and Wellner (2023), pp. 259–261). The pinned Gaussian family and
actual empirical convergence from `uniform_intrinsic_bernoulli_slopes` supply
the expectation and convergence premises; the converse produces the intrinsic
finite nets and empirical equicontinuity for this infinite, nonzero model. -/
theorem uniform_intrinsic_bernoulli_slopes_converse :
    (∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ p : Icc (1 / 4 : ℝ) (3 / 4),
      ∃ S : Finset (Bool → ℝ), S.card ≤ N ∧
        (∀ g ∈ S, Measurable g ∧ MemLp g 2 (bernoulliSlopeLaw p)) ∧
          ∀ f ∈ slopeClass, ∃ g ∈ S,
            centeredL2Dist (bernoulliSlopeLaw p) f g < ENNReal.ofReal r) ∧
    (∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ p : Icc (1 / 4 : ℝ) (3 / 4),
        (Measure.pi fun _ : Fin n => bernoulliSlopeLaw p)
          {y | ∃ f ∈ slopeClass, ∃ g ∈ slopeClass,
            centeredL2Dist (bernoulliSlopeLaw p) f g < ENNReal.ofReal δ ∧
              x < |empProc (bernoulliSlopeLaw p) (f - g) y|} ≤ η) := by
  obtain ⟨hFi, -, hE, hN, hBL⟩ := uniform_intrinsic_bernoulli_slopes
  exact uniform_intrinsic_conditions_of_uniformDonsker (P := bernoulliSlopeLaw)
    class_measurable measurable_const (fun _ => zero_le_one) class_bound
    (isUniformlySqIntegrable_one bernoulliSlopeLaw) hFi gaussianSlopeLaw pinned_marginals
    hN (fun ε hε => by
      obtain ⟨δ, hδ, hEδ⟩ := hE ε hε
      exact ⟨δ, hδ, hEδ δ hδ le_rfl⟩) hBL

end EmpiricalProcess.UniformBernoulliSlopes
