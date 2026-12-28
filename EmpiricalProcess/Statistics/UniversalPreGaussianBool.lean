/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniversalPreGaussianDonsker
import EmpiricalProcess.Statistics.UniformIntrinsicBernoulli

/-!
# An all-law Bernoulli model of uniform pre-Gaussianity

For every probability law on Bool, the slopes t times the true indicator,
0 ≤ t ≤ 1, have the explicit tight Gaussian bridge sqrt(p(1-p))tZ.
Uniform proper norm and intrinsic modulus bounds discharge the universal
pre-Gaussian remark of van der Vaart and Wellner (2023), p. 262, through
the all-law consumer, with its actual empirical process and SAME given laws.
Both endpoint laws are included; endpoint zero statements are almost sure
under their own sample laws, without restrictions on off-support samples.
-/

namespace EmpiricalProcess.UniversalPreGaussianBool

open MeasureTheory ProbabilityTheory Set Filter Topology
open UniformBernoulliSlopes
open scoped ENNReal NNReal

private theorem bool_memLp (Q : ProbabilityMeasure Bool) (f : Bool → ℝ) :
    MemLp f 2 (Q : Measure Bool) := by
  refine MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable
    (max |f false| |f true|) (Eventually.of_forall fun x => ?_)
  cases x
  · exact le_max_left _ _
  · exact le_max_right _ _

private noncomputable def parameter (Q : ProbabilityMeasure Bool) : ℝ :=
  (Q : Measure Bool).real {true}

private theorem parameter_bounds (Q : ProbabilityMeasure Bool) :
    0 ≤ parameter Q ∧ parameter Q ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  exact (measureReal_le_one : (Q : Measure Bool).real {true} ≤ 1)

private theorem integral_coin (Q : ProbabilityMeasure Bool) (f : Bool → ℝ) :
    ∫ x, f x ∂(Q : Measure Bool) = parameter Q * f true +
      (1 - parameter Q) * f false := by
  have hfalse : (Q : Measure Bool).real {false} = 1 - parameter Q := by
    have he : ({true} : Set Bool)ᶜ = {false} := by ext x; cases x <;> simp
    rw [← he, measureReal_compl (measurableSet_singleton true), probReal_univ]
    rfl
  rw [integral_fintype ((bool_memLp Q f).integrable one_le_two)]
  simp only [Fintype.sum_bool, smul_eq_mul]
  rw [hfalse]
  unfold parameter
  ring

private theorem covariance_coin (Q : ProbabilityMeasure Bool) (f g : Bool → ℝ) :
    cov[f, g; (Q : Measure Bool)] = parameter Q * (1 - parameter Q) *
      (f true - f false) * (g true - g false) := by
  rw [covariance_eq_sub (bool_memLp Q f) (bool_memLp Q g)]
  simp only [integral_coin, Pi.mul_apply]
  ring

private theorem variance_coin (Q : ProbabilityMeasure Bool) (f : Bool → ℝ) :
    Var[f; (Q : Measure Bool)] = parameter Q * (1 - parameter Q) *
      (f true - f false) ^ 2 := by
  rw [← covariance_self (bool_memLp Q f).aemeasurable, covariance_coin]
  ring

private theorem class_bound : ∀ f ∈ slopeClass, ∀ x, |f x| ≤ (1 : ℝ) := by
  rintro f ⟨t, rfl⟩ x
  cases x <;> simp [UniformBernoulliSlopes.slope, abs_of_nonneg t.2.1, t.2.2]

private theorem class_false {f : Bool → ℝ} (hf : f ∈ slopeClass) : f false = 0 := by
  obtain ⟨t, rfl⟩ := hf
  rfl

private noncomputable def stdDev (Q : ProbabilityMeasure Bool) : ℝ :=
  Real.sqrt (parameter Q * (1 - parameter Q))

private theorem stdDev_sq (Q : ProbabilityMeasure Bool) :
    stdDev Q ^ 2 = parameter Q * (1 - parameter Q) :=
  Real.sq_sqrt (mul_nonneg (parameter_bounds Q).1 (sub_nonneg.2 (parameter_bounds Q).2))

private theorem stdDev_le_one (Q : ProbabilityMeasure Bool) : stdDev Q ≤ 1 := by
  have hs := stdDev_sq Q
  have hn : 0 ≤ stdDev Q := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (parameter Q - 1 / 2)]

private theorem intrinsic_sq (Q : ProbabilityMeasure Bool) (f g : Bool → ℝ) :
    (centeredL2Dist (Q : Measure Bool) f g).toReal ^ 2 =
      parameter Q * (1 - parameter Q) *
        (f true - g true - (f false - g false)) ^ 2 := by
  have hf := bool_memLp Q f
  have hg := bool_memLp Q g
  have hc : MemLp (fun x => (f - g) x - ∫ z, (f - g) z ∂(Q : Measure Bool))
      2 (Q : Measure Bool) := (hf.sub hg).sub (memLp_const _)
  have he : centeredL2Dist (Q : Measure Bool) f g =
      eLpNorm (fun x => (f - g) x - ∫ z, (f - g) z ∂(Q : Measure Bool))
        2 (Q : Measure Bool) := by
    unfold centeredL2Dist
    have hi : (∫ z, (f - g) z ∂(Q : Measure Bool)) =
        (∫ z, f z ∂(Q : Measure Bool)) - ∫ z, g z ∂(Q : Measure Bool) := by
      simpa only [Pi.sub_apply] using
        integral_sub (hf.integrable one_le_two) (hg.integrable one_le_two)
    rw [hi]
    rfl
  rw [he, eLpNorm_two_toReal_eq_sqrt hc, Real.sq_sqrt
    (integral_nonneg fun x => sq_nonneg _)]
  rw [← variance_eq_integral (hf.sub hg).aemeasurable, variance_coin]
  rfl

private theorem intrinsic_eq (Q : ProbabilityMeasure Bool) (f g : slopeClass) :
    centeredL2Dist (Q : Measure Bool) (f : Bool → ℝ) g =
      ENNReal.ofReal (stdDev Q * |(f : Bool → ℝ) true - (g : Bool → ℝ) true|) := by
  have hsq := intrinsic_sq Q f g
  rw [class_false f.2, class_false g.2, sub_self, sub_zero] at hsq
  have h0 : 0 ≤ stdDev Q := Real.sqrt_nonneg _
  have he : (centeredL2Dist (Q : Measure Bool) (f : Bool → ℝ) g).toReal =
      stdDev Q * |(f : Bool → ℝ) true - (g : Bool → ℝ) true| := by
    have heq : (centeredL2Dist (Q : Measure Bool) (f : Bool → ℝ) g).toReal ^ 2 =
        (stdDev Q * |(f : Bool → ℝ) true - (g : Bool → ℝ) true|) ^ 2 := by
      rw [mul_pow, stdDev_sq, sq_abs]
      exact hsq
    nlinarith [ENNReal.toReal_nonneg
      (a := centeredL2Dist (Q : Measure Bool) (f : Bool → ℝ) g),
      mul_nonneg h0 (abs_nonneg ((f : Bool → ℝ) true - (g : Bool → ℝ) true))]
  rw [← he, ENNReal.ofReal_toReal
    (centeredL2Dist_ne_top (bool_memLp Q _) (bool_memLp Q _))]

private noncomputable def slopeCoefficient : LInf slopeClass :=
  ⟨(fun f => (f : Bool → ℝ) true), memℓp_infty_iff.2 ⟨1, by
    rintro _ ⟨f, rfl⟩
    show ‖(f : Bool → ℝ) true‖ ≤ 1
    rw [Real.norm_eq_abs]
    exact class_bound f.1 f.2 true⟩⟩

private noncomputable def bridgePath (p : ProbabilityMeasure Bool)
    (z : ℝ) : LInf slopeClass := (stdDev p * z) • slopeCoefficient

private theorem continuous_bridgePath (p : ProbabilityMeasure Bool) :
    Continuous (bridgePath p) :=
  (continuous_const.mul continuous_id).smul continuous_const

/-- The explicit all-law bridge in the universal pre-Gaussian remark
(van der Vaart and Wellner (2023), p. 262). Here p is the probability of
true under Q, including p=0 and p=1, and the path is sqrt(p(1-p))tZ. -/
noncomputable def bridgeLaw (p : ProbabilityMeasure Bool) :
    Measure (LInf slopeClass) := (gaussianReal 0 1).map (bridgePath p)

/-- Probability structure of the explicit all-law Gaussian bridge for
the universal pre-Gaussian remark (van der Vaart and Wellner (2023), p. 262). -/
instance isProbabilityMeasure_bridgeLaw (p : ProbabilityMeasure Bool) :
    IsProbabilityMeasure (bridgeLaw p) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_bridgePath p).measurable.aemeasurable).2 inferInstance

private theorem tight_bridgeLaw (p : ProbabilityMeasure Bool) :
    IsTightMeasureSet {bridgeLaw p} := by
  have ht : IsTightMeasureSet {gaussianReal (0 : ℝ) 1} :=
    isTightMeasureSet_singleton_of_isSeparable (S := univ)
      (TopologicalSpace.IsSeparable.of_separableSpace (univ : Set ℝ)) (by simp)
  simpa only [image_singleton, bridgeLaw] using
    ht.map (continuous_bridgePath p)

private theorem bridgePath_apply (p : ProbabilityMeasure Bool)
    (z : ℝ) (f : slopeClass) : bridgePath p z f =
      (stdDev p * (f : Bool → ℝ) true) * z := by
  change (stdDev p * z) * (f : Bool → ℝ) true = _
  ring

private theorem centered_gaussianSlopes (p : ProbabilityMeasure Bool) :
    IsCenteredGaussianProcess (fun f : slopeClass => fun z : ℝ => bridgePath p z f)
      (fun f g => cov[(f : Bool → ℝ), (g : Bool → ℝ); (p : Measure Bool)])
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
        (fun f : slopeClass => stdDev p * (f : Bool → ℝ) true)
    simpa only [bridgePath_apply, smul_eq_mul] using h
  · intro f
    simp only [bridgePath_apply]
    rw [MeasureTheory.integral_const_mul, integral_id_gaussianReal, mul_zero]
  · intro f g
    simp only [bridgePath_apply]
    rw [ProbabilityTheory.covariance_const_mul_left,
      ProbabilityTheory.covariance_const_mul_right]
    rw [covariance_self (X := fun z : ℝ => z) aemeasurable_id,
      variance_fun_id_gaussianReal, covariance_coin]
    rw [class_false f.2, class_false g.2]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    rw [← stdDev_sq p]
    ring

private theorem pinned_marginals (p : ProbabilityMeasure Bool)
    (k : ℕ) (c : Fin k → slopeClass) : (bridgeLaw p).map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l =>
        cov[(c j : Bool → ℝ), (c l : Bool → ℝ); (p : Measure Bool)]) := by
  rw [bridgeLaw, Measure.map_map (continuous_coordVec c).measurable
    (continuous_bridgePath p).measurable]
  exact (centered_gaussianSlopes p).map_toLp_eq c

private theorem norm_bridgePath_le (Q : ProbabilityMeasure Bool) (z : ℝ) :
    ‖bridgePath Q z‖ ≤ |z| := by
  refine lp.norm_le_of_forall_le (abs_nonneg _) fun f => ?_
  rw [bridgePath_apply, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ stdDev Q from Real.sqrt_nonneg _)]
  have hc : |(f : Bool → ℝ) true| ≤ 1 := class_bound f f.2 true
  have hs : stdDev Q * |(f : Bool → ℝ) true| ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul (stdDev_le_one Q) hc (abs_nonneg _)
        (by norm_num)
      _ = 1 := one_mul _
  nlinarith [abs_nonneg z]

private theorem stdGaussian_abs_mean_le_one :
    (∫⁻ z : ℝ, ‖z‖ₑ ∂gaussianReal 0 1) ≤ 1 := by
  have hi : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl).abs
  simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall abs_nonneg),
    BernoulliProcess.integral_abs_gaussianReal]
  have hratio : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 Real.two_le_pi
  have hs : Real.sqrt (2 / Real.pi) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hratio
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs

private theorem bridge_norm_mean (Q : ProbabilityMeasure Bool) :
    (∫⁻ z, ‖z‖ₑ ∂bridgeLaw Q) ≤ 1 := by
  rw [bridgeLaw, lintegral_map measurable_eNorm (continuous_bridgePath Q).measurable]
  refine (lintegral_mono fun z => ?_).trans stdGaussian_abs_mean_le_one
  rw [← ofReal_norm, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (norm_bridgePath_le Q z)

private theorem bridge_modulus_le (Q : ProbabilityMeasure Bool) {r : ℝ} (hr : 0 < r)
    (z : ℝ) :
    lInfModulus (fun f g : slopeClass =>
      centeredL2Dist (Q : Measure Bool) (f : Bool → ℝ) g)
      (ENNReal.ofReal r) (bridgePath Q z) ≤ ENNReal.ofReal r * ‖z‖ₑ := by
  refine iSup_le fun f => iSup_le fun g => iSup_le fun hfg => ?_
  have hd : stdDev Q * |(f : Bool → ℝ) true - (g : Bool → ℝ) true| < r := by
    change centeredL2Dist (Q : Measure Bool) (f : Bool → ℝ) g < ENNReal.ofReal r at hfg
    rw [intrinsic_eq] at hfg
    exact (ENNReal.ofReal_lt_ofReal_iff hr).1 hfg
  have he : |bridgePath Q z f - bridgePath Q z g| =
      (stdDev Q * |(f : Bool → ℝ) true - (g : Bool → ℝ) true|) * |z| := by
    rw [bridgePath_apply, bridgePath_apply]
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ stdDev Q from Real.sqrt_nonneg _)]
  rw [he, ENNReal.ofReal_mul
    (mul_nonneg (show 0 ≤ stdDev Q from Real.sqrt_nonneg _) (abs_nonneg _)),
    ← Real.eNorm_eq_ofReal_abs]
  gcongr

private theorem bridge_modulus_mean (Q : ProbabilityMeasure Bool) {r : ℝ} (hr : 0 < r) :
    (∫⁻ z, lInfModulus (fun f g : slopeClass =>
      centeredL2Dist (Q : Measure Bool) (f : Bool → ℝ) g)
      (ENNReal.ofReal r) z ∂bridgeLaw Q) ≤ ENNReal.ofReal r := by
  have hm : Measurable (fun z : LInf slopeClass => lInfModulus
      (fun f g : slopeClass => centeredL2Dist (Q : Measure Bool) (f : Bool → ℝ) g)
      (ENNReal.ofReal r) z) := by
    exact measurable_of_Ioi fun a => (isOpen_lt_lInfModulus _ _ a).measurableSet
  rw [bridgeLaw, lintegral_map hm (continuous_bridgePath Q).measurable]
  calc
    _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal r * ‖z‖ₑ ∂gaussianReal 0 1 :=
      lintegral_mono (bridge_modulus_le Q hr)
    _ = ENNReal.ofReal r * ∫⁻ z : ℝ, ‖z‖ₑ ∂gaussianReal 0 1 :=
      lintegral_const_mul _ measurable_eNorm
    _ ≤ ENNReal.ofReal r * 1 := by gcongr; exact stdGaussian_abs_mean_le_one
    _ = _ := mul_one _

private theorem bridge_uniform_modulus :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ Q : ProbabilityMeasure Bool,
      (∫⁻ z, lInfModulus (fun f g : slopeClass =>
        centeredL2Dist (Q : Measure Bool) (f : Bool → ℝ) g)
        (ENNReal.ofReal r) z ∂bridgeLaw Q) ≤ ε := by
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  refine ⟨(r : ℝ), by exact_mod_cast hr, fun Q => ?_⟩
  exact (bridge_modulus_mean Q (by exact_mod_cast hr)).trans (by simpa using hrε.le)

private theorem every_class_pm (Q : ProbabilityMeasure Bool) (G : Set (Bool → ℝ)) :
    IsPMeasurableClass (Q : Measure Bool) G :=
  ⟨fun f _ => measurable_of_countable f, fun _n _e =>
    (measurable_of_countable _).aemeasurable⟩

private theorem bridge_tight (Q : ProbabilityMeasure Bool) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set (LInf slopeClass), IsCompact K ∧ bridgeLaw Q Kᶜ ≤ ENNReal.ofReal ε := by
  obtain ⟨K, hK, hν⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (tight_bridgeLaw Q) _ (ENNReal.ofReal_pos.2 hε)
  exact ⟨K, hK, hν _ (mem_singleton _)⟩

/-- For ALL probability laws on Bool, the infinite slope class discharges
the universal pre-Gaussian remark of van der Vaart and Wellner (2023), p. 262.
The full original empirical process converges to the SAME explicit bridge law,
uniformly in outer bounded-Lipschitz distance, with proper intrinsic expected
moduli and norm bounds. Endpoint laws are included. No entropy, empirical
equicontinuity or Gaussian conclusion is supplied as an input hypothesis. -/
theorem uniformDonsker_all_bool :
    ∃ hFi : ∀ Q : ProbabilityMeasure Bool, Integrable (fun _ : Bool => (1 : ℝ))
        (Q : Measure Bool),
      (∀ Q : ProbabilityMeasure Bool,
        WeakConv (fun n => Measure.pi fun _ : Fin n => (Q : Measure Bool))
        (fun _n y => empProcLInf (Q : Measure Bool) (hFi Q) class_bound y)
          atTop (bridgeLaw Q)) ∧
      (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
        ∀ Q : ProbabilityMeasure Bool,
        Integrable (fun z => (lInfModulus (fun f g : slopeClass =>
          centeredL2Dist (Q : Measure Bool) (f : Bool → ℝ) g)
          (ENNReal.ofReal r) z).toReal) (bridgeLaw Q) ∧
        ∫ z, (lInfModulus (fun f g : slopeClass =>
          centeredL2Dist (Q : Measure Bool) (f : Bool → ℝ) g)
          (ENNReal.ofReal r) z).toReal ∂bridgeLaw Q ≤ η) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ Q : ProbabilityMeasure Bool,
        Integrable (fun z : LInf slopeClass => ‖z‖) (bridgeLaw Q) ∧
        ∫ z : LInf slopeClass, ‖z‖ ∂bridgeLaw Q ≤ B) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ Q : ProbabilityMeasure Bool,
        outerBLDist (Measure.pi fun _ : Fin n => (Q : Measure Bool))
          (fun y => empProcLInf (Q : Measure Bool) (hFi Q) class_bound y)
          (bridgeLaw Q) ≤ ε := by
  exact uniformDonsker_of_allLawPreGaussian (G := slopeClass) (F := fun _ : Bool => 1)
    ⟨UniformBernoulliSlopes.slope ⟨0, by norm_num⟩, ⟨⟨0, by norm_num⟩, rfl⟩⟩
    (fun f _ => measurable_of_countable f) measurable_const (fun _ => by norm_num)
    class_bound (isUniformlySqIntegrable_one (fun Q : ProbabilityMeasure Bool =>
      (Q : Measure Bool))) (fun Q _ _ => every_class_pm Q _) (fun Q => every_class_pm Q _)
    bridgeLaw (fun Q => inferInstance) bridge_tight pinned_marginals
    ENNReal.one_ne_top bridge_norm_mean bridge_uniform_modulus

/-- The fair-Bool instance of the all-law pre-Gaussian model (van der Vaart
and Wellner (2023), p. 262) has exact nonzero unit-slope variance 1/4. -/
theorem fair_variance :
    Var[UniformBernoulliSlopes.slope ⟨1, by norm_num⟩;
      bernoulliSlopeLaw ⟨1 / 2, by norm_num⟩] = (1 / 4 : ℝ) := by
  have h := (covariance_slope ⟨1 / 2, by norm_num⟩
    ⟨1, by norm_num⟩ ⟨1, by norm_num⟩).1
  rw [covariance_self (measurable_of_countable _).aemeasurable] at h
  norm_num at h ⊢
  exact h

/-- The SAME explicit Gaussian bridge of the fair-Bool model has a unit
coordinate of variance exactly 1/4. This pins nondegeneracy of the target
law in the universal pre-Gaussian remark (van der Vaart and Wellner (2023),
p. 262), in addition to the original-law variance. -/
theorem fair_bridge_variance :
    Var[fun z : LInf slopeClass =>
      z ⟨UniformBernoulliSlopes.slope ⟨1, by norm_num⟩, ⟨⟨1, by norm_num⟩, rfl⟩⟩;
      bridgeLaw ⟨bernoulliSlopeLaw ⟨1 / 2, by norm_num⟩, inferInstance⟩] =
        (1 / 4 : ℝ) := by
  let Q : ProbabilityMeasure Bool :=
    ⟨bernoulliSlopeLaw ⟨1 / 2, by norm_num⟩, inferInstance⟩
  let t : slopeClass :=
    ⟨UniformBernoulliSlopes.slope ⟨1, by norm_num⟩, ⟨⟨1, by norm_num⟩, rfl⟩⟩
  change Var[fun z : LInf slopeClass => z t; bridgeLaw Q] = (1 / 4 : ℝ)
  rw [bridgeLaw, variance_map (continuous_apply_linf t).measurable.aemeasurable
    (continuous_bridgePath Q).measurable.aemeasurable]
  have he : (fun z : ℝ => bridgePath Q z t) = fun z => stdDev Q * z := by
    funext z
    rw [bridgePath_apply]
    simp only [t, UniformBernoulliSlopes.slope, ↓reduceIte, mul_one]
  change Var[fun z : ℝ => bridgePath Q z t; gaussianReal 0 1] = (1 / 4 : ℝ)
  rw [he, variance_const_mul, variance_fun_id_gaussianReal, stdDev_sq]
  have hp : parameter Q = 1 / 2 := by
    norm_num [parameter, Q, bernoulliSlopeLaw, measureReal_def,
      _root_.add_apply, _root_.smul_apply]
  norm_num [hp]

/-- At either endpoint law, the original full empirical process in the
all-law model (van der Vaart and Wellner (2023), p. 262) vanishes almost
surely under THAT endpoint's finite product law. Off-support tuples are
not asserted to have zero process. -/
theorem endpoint_empProc_ae_zero (b : Bool) (n : ℕ) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin n => Measure.dirac b),
      empProcLInf (Measure.dirac b) (integrable_const (1 : ℝ)) class_bound y = 0 := by
  have hx : ∀ᵐ y ∂Measure.pi (fun _ : Fin n => Measure.dirac b),
      ∀ i : Fin n, y i = b := by
    refine eventually_all.2 fun i => ?_
    have hb : ∀ᵐ x ∂Measure.dirac b, x = b := by simp
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin n => Measure.dirac b) (i := i)).eventually hb
  filter_upwards [hx] with y hy
  apply lp.ext
  funext f
  simp only [empProcLInf_apply]
  change empProc (Measure.dirac b) (f : Bool → ℝ) y = 0
  simp [empProc, hy, integral_dirac]

end EmpiricalProcess.UniversalPreGaussianBool

