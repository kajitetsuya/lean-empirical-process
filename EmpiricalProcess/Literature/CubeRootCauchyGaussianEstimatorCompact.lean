/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootGaussianEstimatorCompact
import EmpiricalProcess.Literature.CubeRootCauchyGaussianEstimator

/-!
# An actual Cauchy estimator on a disconnected compact parameter set

Cattaneo, Jansson and Nagasawa (2020), Theorem 1, display (9), p.2210,
Section 4.1, pp.2211–2212, and supplement MS(iii)/Corollary MS, pp.14–17.
The parameter set is a closed unit ball together with one remote point. An actual
finite-row score comparison extends one inherited sampler to this disconnected set.
The compact sampling engine uses that same Gaussian process and strict selector.
The selected density agrees with an auxiliary bounded version for every index on
one full-feature event. Actual population derivatives identify the retained H.
This Cauchy model supplies concrete nonconstant sampling events and retains all
Gaussian calibration fields. Wider source conditions and inference conclusions
remain subject to their separate hypotheses.
-/

namespace EmpiricalProcess.CubeRoot.CauchyEstimatorCompact

universe uCauchyCompactIid

open MeasureTheory ProbabilityTheory Set Filter Topology Metric MSPrimitive
open EmpiricalProcess.WeightedGlobal EmpiricalProcess.StationaryArgmax
open EmpiricalProcess.WeightedGaussianLaw
open EmpiricalProcess.CubeRoot.CauchySampling
open scoped ENNReal NNReal RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ZMS" => Bool × ℝ × E2

/-- The remote parameter is three times the first feature basis vector.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
noncomputable def remotePoint : E2 := (3 : ℝ) • msVecBasis 0

/-- The parameter set is the closed unit ball together with the remote point.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
noncomputable def disconnectedTheta : Set E2 := closedBall (0 : E2) 1 ∪ {remotePoint}

/-- The union of the closed unit ball and the remote singleton is compact.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem disconnectedTheta_compact : IsCompact disconnectedTheta :=
  (isCompact_closedBall (0 : E2) 1).union isCompact_singleton

/-- The open unit ball about the true point is contained in the parameter set.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem ball_subset_disconnectedTheta : ball (0 : E2) 1 ⊆ disconnectedTheta :=
  ball_subset_closedBall.trans subset_union_left

/-- The midpoint of the first basis vector and the remote point is excluded.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem disconnectedTheta_not_convex : ¬Convex ℝ disconnectedTheta := by
  intro hc
  have hb : msVecBasis 0 ∈ disconnectedTheta := by
    exact Or.inl (by simp [mem_closedBall])
  have hr : remotePoint ∈ disconnectedTheta := Or.inr rfl
  have hm := hc.midpoint_mem hb hr
  have heq : midpoint ℝ (msVecBasis 0) remotePoint = (2 : ℝ) • msVecBasis 0 := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    unfold remotePoint
    module
  rw [heq] at hm
  rcases hm with hm | hm
  · have hn : ‖(2 : ℝ) • msVecBasis 0‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using hm
    norm_num [norm_smul, msVecBasis.norm_eq_one] at hn
  · have hn := congrArg norm (show (2 : ℝ) • msVecBasis 0 = remotePoint from hm)
    norm_num [remotePoint, norm_smul, msVecBasis.norm_eq_one] at hn

/-- The actual finite-row tilted score is totalized by the reciprocal sample size.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
noncomputable def tiltedMean (n : ℕ) (x : Fin n → ZMS) (θ : E2) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, msTiltCrit 0 θ (x i)

/-- The new statistic chooses the remote point exactly when its actual score is larger.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
noncomputable def finiteWinner (hat : ∀ n, (Fin n → ZMS) → E2)
    (n : ℕ) (x : Fin n → ZMS) : E2 := by
  classical
  exact if tiltedMean n x (hat n x) < tiltedMean n x remotePoint
    then remotePoint else hat n x

/-- Adaptive tilted scores are measurable by the finite lexicographic tie rule.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem measurable_adaptive_msTiltCrit
    {A : Type*} [MeasurableSpace A] (θ : A → E2) (hθ : Measurable θ)
    (z : A → ZMS) (hz : Measurable z) :
    Measurable (fun x ↦ msTiltCrit (0 : E2) (θ x) (z x)) := by
  classical
  have hv : Measurable (fun x ↦ (z x).2.2) :=
    measurable_snd.comp (measurable_snd.comp hz)
  have ht : Measurable (fun x ↦ (z x).2.1) :=
    measurable_fst.comp (measurable_snd.comp hz)
  have hi : Measurable (fun x ↦ msIndex (θ x) (z x)) := ht.add (hv.inner hθ)
  have hframe : ∀ j : Fin (Module.finrank ℝ E2 + 1),
      Measurable (fun x ↦ msFrame (0 : E2) (θ x) j) := by
    intro j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · have heq : (fun x : A ↦ msFrame (0 : E2) (θ x) 0) =
          (fun _ : A ↦ (0 : E2)) - θ := by
        funext x
        rfl
      rw [heq]
      exact (measurable_const : Measurable (fun _ : A ↦ (0 : E2))).sub hθ
    · simpa only [msFrame, Fin.cons_succ] using
        (measurable_const : Measurable (fun _ : A ↦ (Module.finBasis ℝ E2) k))
  have hl : MeasurableSet {x | lexNonneg
      (fun j ↦ ⟪(z x).2.2, msFrame (0 : E2) (θ x) j⟫)} :=
    measurableSet_lexNonneg (fun j ↦ hv.inner (hframe j))
  have hind : Measurable (fun x ↦ msTiltInd (0 : E2) (θ x) (z x)) := by
    unfold msTiltInd
    exact Measurable.ite (measurableSet_lt measurable_const hi) measurable_const
      (Measurable.ite ((measurableSet_eq_fun hi measurable_const).inter hl)
        measurable_const measurable_const)
  exact ((measurable_of_countable boolSign).comp (measurable_fst.comp hz)).mul hind

/-- Measurability of the inherited sampler implies measurability of the score winner.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem measurable_finiteWinner (hat : ∀ n, (Fin n → ZMS) → E2)
    (hm : ∀ n, Measurable (hat n)) (n : ℕ) : Measurable (finiteWinner hat n) := by
  classical
  have hOld : Measurable (fun x ↦ tiltedMean n x (hat n x)) := by
    exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
      measurable_adaptive_msTiltCrit (hat n) (hm n)
        (fun x ↦ x i) (measurable_pi_apply i))
  have hRemote : Measurable (fun x ↦ tiltedMean n x remotePoint) := by
    exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
      (measurable_msTiltCrit 0 remotePoint).comp (measurable_pi_apply i))
  exact Measurable.ite (measurableSet_lt hOld hRemote) measurable_const (hm n)

/-- Every row, including the empty row, returns a parameter in the disconnected set.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem finiteWinner_mem (hat : ∀ n, (Fin n → ZMS) → E2)
    (hΘ : ∀ n x, hat n x ∈ closedBall (0 : E2) 1) (n : ℕ) (x : Fin n → ZMS) :
    finiteWinner hat n x ∈ disconnectedTheta := by
  classical
  unfold finiteWinner
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl (hΘ n x)

/-- At sample size zero the score winner retains the inherited empty-row value.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem finiteWinner_zero (hat : ∀ n, (Fin n → ZMS) → E2) (x : Fin 0 → ZMS) :
    finiteWinner hat 0 x = hat 0 x := by
  classical
  unfold finiteWinner
  have hn : ¬tiltedMean 0 x (hat 0 x) < tiltedMean 0 x remotePoint := by
    simp only [tiltedMean, Nat.cast_zero, inv_zero, zero_mul, lt_self_iff_false,
      not_false_eq_true]
  exact ite_eq_right hn

/-- Pointwise near maximization on the unit ball extends to the union at the same tolerance.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem finiteWinner_nearMax (hat : ∀ n, (Fin n → ZMS) → E2)
    (hmax : ∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
      tiltedMean n x θ ≤ tiltedMean n x (hat n x) + ermBootTol n)
    (n : ℕ) (x : Fin n → ZMS) (θ : E2) (hθ : θ ∈ disconnectedTheta) :
    tiltedMean n x θ ≤ tiltedMean n x (finiteWinner hat n x) + ermBootTol n := by
  classical
  have he : 0 ≤ ermBootTol n := (ermBootTol_pos n).le
  rcases hθ with hθ | hθ
  · have hm := hmax n x θ hθ
    unfold finiteWinner
    split_ifs with h
    · linarith [h.le]
    · exact hm
  · have hθ' : θ = remotePoint := hθ
    subst θ
    unfold finiteWinner
    split_ifs with h
    · exact le_add_of_nonneg_right he
    · exact (not_lt.mp h).trans (le_add_of_nonneg_right he)

private theorem positive_cauchy_interval {a b : ℝ} (hab : a < b) :
    0 < cauchyMeasure 0 1 (Ioo a b) := by
  have hAC : (volume : Measure ℝ) ≪ cauchyMeasure 0 1 := by
    rw [cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    apply withDensity_absolutelyContinuous' (measurable_cauchyPDF 0 1).aemeasurable
    exact ae_of_all _ fun x ↦
      ne_of_gt (ENNReal.ofReal_pos.mpr (cauchyPDF_pos 0 (by norm_num) x))
  apply pos_iff_ne_zero.mpr
  intro hz
  have hv := hAC hz
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hv
  linarith

private theorem positive_feature_atom : 0 < cauchyFeatureLaw {msVecBasis 0} := by
  apply pos_iff_ne_zero.mpr
  intro hz
  have hAE : ∀ᵐ v ∂cauchyFeatureLaw, v ≠ msVecBasis 0 := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using hz
  rw [cauchyFeatureLaw, unifLaw, Measure.ae_ennreal_smul_measure_iff (by simp)] at hAE
  rw [ae_finsetSum_measure_iff] at hAE
  have h0 := hAE 0 (Finset.mem_univ 0)
  have hn : msVecBasis 0 ≠ msVecBasis 0 := by
    simpa only [ae_dirac_eq, Filter.Eventually, Filter.mem_pure,
      Set.mem_ofPred_eq] using! h0
  exact hn rfl

/-- An actual latent Cauchy rectangle gives positive observed remote-forcing mass.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem remote_rectangle_positive :
    0 < cauchyMsLaw ({true} ×ˢ (Ioo (-3 : ℝ) (-1) ×ˢ {msVecBasis 0})) := by
  let A : Set ((E2 × ℝ) × ℝ) :=
    ({msVecBasis 0} ×ˢ Ioo (-3 : ℝ) (-1)) ×ˢ Ioo (3 : ℝ) 4
  have hA : 0 < latentLaw cauchyFeatureLaw cauchyIndexKernel cauchyErrorKernel A := by
    simp only [A, latentLaw, cauchyIndexKernel, cauchyErrorKernel,
      Measure.compProd_const, Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (ne_of_gt positive_feature_atom)
        (ne_of_gt (positive_cauchy_interval (by norm_num : (-3 : ℝ) < -1))))
      (ne_of_gt (positive_cauchy_interval (by norm_num : (3 : ℝ) < 4))))
  rw [cauchyMsLaw, observedLaw, Measure.map_apply (measurable_observed 0)
    ((measurableSet_singleton true).prod
      (measurableSet_Ioo.prod (measurableSet_singleton _)))]
  refine hA.trans_le (measure_mono ?_)
  rintro ⟨⟨v, t⟩, u⟩ ⟨⟨hv, ht⟩, hu⟩
  change observed (0 : E2) ((v, t), u) ∈
    ({true} ×ˢ (Ioo (-3 : ℝ) (-1) ×ˢ {msVecBasis 0}))
  simp only [observed, inner_zero_right, add_zero, mem_prod, mem_singleton_iff]
  exact ⟨ite_eq_left (by linarith [ht.1, hu.1]), ht, hv⟩

/-- On the specified positive-response rectangle the score winner is the remote point.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem finiteWinner_remote (hat : ∀ n, (Fin n → ZMS) → E2)
    (hΘ : ∀ n x, hat n x ∈ closedBall (0 : E2) 1)
    (x : Fin 1 → ZMS)
    (hx : x 0 ∈ ({true} ×ˢ (Ioo (-3 : ℝ) (-1) ×ˢ {msVecBasis 0}))) :
    finiteWinner hat 1 x = remotePoint := by
  classical
  obtain ⟨hy, ht, hv⟩ := hx
  have hyEq : (x 0).1 = true := Set.mem_singleton_iff.mp hy
  have hn : ‖hat 1 x‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using hΘ 1 x
  have hb : ⟪msVecBasis 0, hat 1 x⟫ ≤ 1 :=
    (real_inner_le_norm _ _).trans (by simpa [msVecBasis.norm_eq_one] using hn)
  have hi : msIndex (hat 1 x) (x 0) < 0 := by
    change (x 0).2.1 + ⟪(x 0).2.2, hat 1 x⟫ < 0
    rw [hv]
    linarith [ht.2]
  have hr : 0 < msIndex remotePoint (x 0) := by
    change 0 < (x 0).2.1 + ⟪(x 0).2.2, remotePoint⟫
    rw [hv, remotePoint, inner_smul_right, msVec_inner_basis_basis]
    norm_num
    linarith [ht.1]
  have ho : tiltedMean 1 x (hat 1 x) = 0 := by
    simp only [tiltedMean, Fin.sum_univ_one, Nat.cast_one, inv_one,
      msTiltCrit, msTiltInd_of_neg hi, mul_zero]
  have hrr : tiltedMean 1 x remotePoint = 1 := by
    simp only [tiltedMean, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul,
      msTiltCrit, msTiltInd_of_pos hr, mul_one]
    rw [hyEq]
    norm_num [boolSign]
  unfold finiteWinner
  exact ite_eq_left (by rw [ho, hrr]; norm_num)

/-- On the specified negative-response rectangle the winner remains in the closed unit ball.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem finiteWinner_inBall (hat : ∀ n, (Fin n → ZMS) → E2)
    (hΘ : ∀ n x, hat n x ∈ closedBall (0 : E2) 1)
    (hmax : ∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
      tiltedMean n x θ ≤ tiltedMean n x (hat n x) + ermBootTol n)
    (x : Fin 1 → ZMS)
    (hx : x 0 ∈ ({false} ×ˢ (Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ {msVecBasis 0}))) :
    finiteWinner hat 1 x ∈ closedBall (0 : E2) 1 := by
  classical
  obtain ⟨hy, ht, hv⟩ := hx
  have hyEq : (x 0).1 = false := Set.mem_singleton_iff.mp hy
  have hi : msIndex (-msVecBasis 0) (x 0) < 0 := by
    change (x 0).2.1 + ⟪(x 0).2.2, -msVecBasis 0⟫ < 0
    rw [hv, inner_neg_right, msVec_inner_basis_basis]
    norm_num
    linarith [ht.2]
  have hr : 0 < msIndex remotePoint (x 0) := by
    change 0 < (x 0).2.1 + ⟪(x 0).2.2, remotePoint⟫
    rw [hv, remotePoint, inner_smul_right, msVec_inner_basis_basis]
    norm_num
    linarith [ht.1]
  have hz : tiltedMean 1 x (-msVecBasis 0) = 0 := by
    simp only [tiltedMean, Fin.sum_univ_one, Nat.cast_one, inv_one,
      msTiltCrit, msTiltInd_of_neg hi, mul_zero]
  have hrr : tiltedMean 1 x remotePoint = -1 := by
    simp only [tiltedMean, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul,
      msTiltCrit, msTiltInd_of_pos hr, mul_one]
    rw [hyEq]
    norm_num [boolSign]
  have hm := hmax 1 x (-msVecBasis 0) (by simp [mem_closedBall])
  rw [hz] at hm
  have hn : ¬tiltedMean 1 x (hat 1 x) < tiltedMean 1 x remotePoint := by
    rw [hrr]
    norm_num [ermBootTol] at hm
    linarith
  simpa only [finiteWinner, ite_eq_right hn] using hΘ 1 x

/-- Actual canonical sampling gives positive remote and in-ball selection probabilities.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem finiteWinner_positive_events (hat : ∀ n, (Fin n → ZMS) → E2)
    (hΘ : ∀ n x, hat n x ∈ closedBall (0 : E2) 1)
    (hmax : ∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
      tiltedMean n x θ ≤ tiltedMean n x (hat n x) + ermBootTol n) :
    0 < (canonLaw cauchyMsLaw)
      {ω | finiteWinner hat 1 (fun i ↦ ω i) = remotePoint} ∧
    0 < (canonLaw cauchyMsLaw)
      {ω | finiteWinner hat 1 (fun i ↦ ω i) ∈ closedBall (0 : E2) 1} := by
  have hpre (B : Set ZMS) (hB : MeasurableSet B) :
      (canonLaw cauchyMsLaw) {ω | ω 0 ∈ B} = cauchyMsLaw B := by
    have he := congrArg (fun ν : Measure ZMS ↦ ν B) (map_canonSample cauchyMsLaw 0)
    rw [Measure.map_apply (measurable_canonSample 0) hB] at he
    exact he
  constructor
  · have h := remote_rectangle_positive
    rw [← hpre _ ((measurableSet_singleton true).prod
      (measurableSet_Ioo.prod (measurableSet_singleton _)))] at h
    exact h.trans_le (measure_mono fun ω hω ↦ finiteWinner_remote hat hΘ _ hω)
  · obtain ⟨_, h, _, _⟩ := cauchySample_nonconstant_witness hat hmax
    rw [← hpre _ ((measurableSet_singleton false).prod
      (measurableSet_Ioo.prod (measurableSet_singleton _)))] at h
    exact h.trans_le (measure_mono fun ω hω ↦ finiteWinner_inBall hat hΘ hmax _ hω)

/-- The two positive separated selection events exclude every almost-sure constant.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem finiteWinner_not_ae_constant (hat : ∀ n, (Fin n → ZMS) → E2)
    (hΘ : ∀ n x, hat n x ∈ closedBall (0 : E2) 1)
    (hmax : ∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
      tiltedMean n x θ ≤ tiltedMean n x (hat n x) + ermBootTol n) :
    ∀ c : E2, ¬∀ᵐ ω ∂canonLaw cauchyMsLaw,
      finiteWinner hat 1 (fun i ↦ ω i) = c := by
  obtain ⟨hRemote, hBall⟩ := finiteWinner_positive_events hat hΘ hmax
  intro c hc
  have hbad : (canonLaw cauchyMsLaw)
      {ω | finiteWinner hat 1 (fun i ↦ ω i) ≠ c} = 0 := ae_iff.mp hc
  have heq : remotePoint = c := by
    by_contra hn
    have hsub :
        {ω : ℕ → ZMS | finiteWinner hat 1 (fun i ↦ ω i) = remotePoint} ⊆
        {ω : ℕ → ZMS | finiteWinner hat 1 (fun i ↦ ω i) ≠ c} := by
      intro ω hω hgood
      change finiteWinner hat 1 (fun i ↦ ω i) = remotePoint at hω
      change finiteWinner hat 1 (fun i ↦ ω i) = c at hgood
      exact hn (hω.symm.trans hgood)
    exact (ne_of_gt hRemote) (measure_mono_null hsub hbad)
  have hsub :
      {ω : ℕ → ZMS | finiteWinner hat 1 (fun i ↦ ω i) ∈ closedBall (0 : E2) 1} ⊆
      {ω : ℕ → ZMS | finiteWinner hat 1 (fun i ↦ ω i) ≠ c} := by
    intro ω hω hgood
    change finiteWinner hat 1 (fun i ↦ ω i) ∈ closedBall (0 : E2) 1 at hω
    change finiteWinner hat 1 (fun i ↦ ω i) = c at hgood
    have hb : remotePoint ∈ closedBall (0 : E2) 1 := by
      rw [heq]
      rwa [hgood] at hω
    have hn : ‖remotePoint‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using hb
    norm_num [remotePoint, norm_smul, msVecBasis.norm_eq_one] at hn
  exact (ne_of_gt hBall) (measure_mono_null hsub hbad)

private theorem eventually_tieBudget (k ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      2 * k / (n : ℝ) ≤ ε / 2 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [hr.eventually_ge_atTop (4 * |k| / ε + 1),
    eventually_gt_atTop 0] with n hn hn0
  set r := (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0' _
  have hr3 : r ^ 3 = n := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hεr : 4 * |k| ≤ ε * r := by
    have h : 4 * |k| / ε ≤ r := by linarith
    have hh := (div_le_iff₀ hε).mp h
    linarith
  rw [← hr3, div_le_div_iff₀ (by positivity) (by positivity)]
  have hk : k ≤ |k| := le_abs_self k
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hεr), sq_nonneg r, abs_nonneg k]

/-- The null many-ties set transfers pointwise tilted near maximization to the original score.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem original_nearMax_of_tilted_cauchy
    {Θ : Set E2} (hat : ∀ n, (Fin n → ZMS) → E2)
    (hmax : ∀ (n : ℕ) x, ∀ θ ∈ Θ,
      tiltedMean n x θ ≤ tiltedMean n x (hat n x) + ermBootTol n) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, msCritVec (hat n x) (x i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)})
      atTop (𝓝 0) := by
  obtain ⟨g, dg, _, _, _, _, _, _, _, hd, _, hgB, _⟩ :=
    exists_cauchy_positive_boundary_operator
  have hnull : ∀ θ : E2, cauchyMsLaw {z | msIndex θ z = 0} = 0 :=
    measure_msIndex_eq_zero hd (fun v t ↦ (le_abs_self _).trans (hgB v t).2)
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_tieBudget (Module.finrank ℝ E2 : ℝ) ε hε,
    eventually_ermBootTol_le (by linarith : 0 < ε / 2)] with n hdim htol
  symm
  refine measure_mono_null (t := msManyTies n) ?_ (measure_msManyTies hnull n)
  rintro x ⟨θ, hθ, hlt⟩
  by_contra hx
  have h1 := abs_le.mp (abs_sampleMean_msTiltCrit_sub_le hx (0 : E2) (hat n x))
  have h2 := abs_le.mp (abs_sampleMean_msTiltCrit_sub_le hx (0 : E2) θ)
  have hm := hmax n x θ hθ
  change (n : ℝ)⁻¹ * ∑ i, msTiltCrit 0 θ (x i) ≤
    (n : ℝ)⁻¹ * ∑ i, msTiltCrit 0 (hat n x) (x i) + ermBootTol n at hm
  have he : ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 =
      ε / 2 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 +
        ε / 2 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by ring
  have hd : 2 * (Module.finrank ℝ E2 : ℝ) / n =
      (Module.finrank ℝ E2 : ℝ) / n + (Module.finrank ℝ E2 : ℝ) / n := by ring
  linarith

/-- An auxiliary ALL-t density equality and actual Hessian identity feed the compact engine.
The SAME supplied process/selector and actual source H are retained.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem retainedCauchy_compact_limits
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (f : E2 → ℝ → ℝ)
    (hcanon : ∀ᵐ v ∂cauchyFeatureLaw, ∀ t,
      f v t = deriv (cdf (cauchyIndexKernel v)) t)
    (H : E2 →L[ℝ] E2 →L[ℝ] ℝ)
    (hH : H = (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ))
    (hPD : ∀ s : E2, s ≠ 0 → 0 < H s s)
    (F : A → C(E2, ℝ)) (hFm : Measurable F)
    (hGD : IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov cauchyMsLaw f 0) μ)
    (S : A → E2) (hSm : Measurable S)
    (hStrict : ∀ᵐ x ∂μ, ∀ s : E2, s ≠ S x →
      F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2) <
        F x (S x) - ‖S x‖ ^ 2 / (2 * Real.pi ^ 2))
    {Θ : Set E2} (hΘ : IsCompact Θ) (hint : ball (0 : E2) 1 ⊆ Θ)
    (hat : ∀ n, (Fin n → ZMS) → E2) (hhatΘ : ∀ n x, hat n x ∈ Θ)
    (hmax : ∀ (n : ℕ) x, ∀ θ ∈ Θ,
      tiltedMean n x θ ≤ tiltedMean n x (hat n x) + ermBootTol n) :
    WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hat n x) atTop (μ.map S) ∧
    (∀ (B : Type uCauchyCompactIid) [MeasurableSpace B] (ν : Measure B)
      [IsProbabilityMeasure ν] (X : ℕ → B → ZMS)
      (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
      (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
      WeakConv (fun _ : ℕ ↦ ν)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hat n (fun i ↦ X i x))
        atTop (μ.map S)) := by
  obtain ⟨g, dg, _, hgm, _, _, _, hgcanon, _, hd, _, hgB, _, _, _, _, hgc, _, hM6, _⟩ :=
    exists_cauchy_positive_boundary_operator
  have hfg : ∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = g v t := by
    filter_upwards [hcanon, hgcanon] with v hf hg t
    exact (hf t).trans (hg t).symm
  have hproj : Measurable (fun z : ZMS ↦ z.2.2) :=
    measurable_snd.comp measurable_snd
  have hfgMap : ∀ᵐ v ∂cauchyMsLaw.map (fun z : ZMS ↦ z.2.2),
      ∀ t, f v t = g v t := by
    simpa only [cauchyMsLaw, observedLaw_feature_map] using hfg
  have hfgData := ae_of_ae_map hproj.aemeasurable hfgMap
  have hCov (s t : E2) : msCov cauchyMsLaw f 0 s t = msCov cauchyMsLaw g 0 s t := by
    apply integral_congr_ae
    filter_upwards [hfgData] with z hz
    rw [hz]
  have hGG : IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov cauchyMsLaw g 0) μ :=
    ⟨hGD.isGaussianProcess, hGD.integral_eq_zero, fun s t ↦
      (hGD.covariance_eq s t).trans (hCov s t)⟩
  have hx : Integrable (fun z : ZMS ↦ ‖z.2.2‖) cauchyMsLaw := by
    simpa only [pow_one, cauchyMsLaw] using
      integrable_feature_norm_pow_of_six hM6 (by decide : 1 ≤ 6)
  obtain ⟨DM, D2M, hDM, hD2M, hD2c, hD0, hUnique⟩ := exists_cauchyPopulationDerivatives
  have hDActual : -D2M 0 = H := by
    rw [hD0, hH]
    simp only [neg_neg]
  have hDiag (s : E2) : D2M 0 s s = -(H s s) := by
    have he := congrArg (fun L : E2 →L[ℝ] E2 →L[ℝ] ℝ ↦ L s s) hDActual
    simp only [neg_apply] at he
    exact neg_eq_iff_eq_neg.mp he
  have hpd (s : E2) (hs : s ≠ 0) : D2M 0 s s < 0 := by
    rw [hDiag]
    exact neg_lt_zero.mpr (hPD s hs)
  have hq (s : E2) : D2M 0 s s / 2 = -‖s‖ ^ 2 / (2 * Real.pi ^ 2) := by
    rw [hDiag, hH]
    change -((Real.pi ^ 2)⁻¹ * ⟪s, s⟫) / 2 = _
    rw [real_inner_self_eq_norm_sq]
    field_simp [Real.pi_ne_zero]
  have hsl : ∀ᵐ x ∂μ, ∀ s : E2, s ≠ S x →
      F x s + D2M 0 s s / 2 < F x (S x) + D2M 0 (S x) (S x) / 2 := by
    filter_upwards [hStrict] with x hx s hs
    simpa only [hq, sub_eq_add_neg, neg_div] using hx s hs
  have hfc : ∀ᵐ z ∂cauchyMsLaw, ContinuousAt (g z.2.2) (-⟪z.2.2, (0 : E2)⟫) := by
    simpa only [cauchyMsLaw] using ae_of_ae_map hproj.aemeasurable hgc
  have hLimits :
      WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hat n x - 0)) atTop (μ.map S) ∧
      (∀ (B : Type uCauchyCompactIid) [MeasurableSpace B] (ν : Measure B)
        [IsProbabilityMeasure ν] (X : ℕ → B → ZMS)
        (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
        (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
        WeakConv (fun _ : ℕ ↦ ν)
          (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hat n (fun i ↦ X i x) - 0))
          atTop (μ.map S)) :=
    GaussianEstimatorCompact.weakConv_msVecEstimator_of_isCompact cauchyMsLaw hd hgm
      (fun v t ↦ (hgB v t).1) (fun v t ↦ (le_abs_self _).trans (hgB v t).2) hx
      hΘ (by norm_num : (0 : ℝ) < 1) hint hfc
      (fun b _ ↦ hDM b) (fun b _ ↦ hD2M b) hD2c.continuousAt hpd
      (fun b _ hb ↦ hUnique b hb)
      (fun s ↦ (continuous_eval_const s).measurable.comp hFm)
      (fun x ↦ (F x).continuous) hGG hSm hsl hhatΘ
      (original_nearMax_of_tilted_cauchy hat hmax)
  constructor
  · simpa only [sub_zero] using hLimits.1
  · intro B _ ν _ X hXm hInd hXLaw
    simpa only [sub_zero] using hLimits.2 B ν X hXm hInd hXLaw

/-- ONE inherited process, selector and sampler give an actual disconnected-set estimator.
Every old field is retained; the new limit calls the compact engine with that witness.
Local ingredient for Cattaneo, Jansson and Nagasawa (2020), display (9), p.2210,
and supplement Condition MS(iii)/Corollary MS, pp.14–17. -/
theorem exists_cauchyGaussianEstimator_compact :
    ∃ (f : E2 → ℝ → ℝ) (d : E2 → ℝ),
      Measurable (Function.uncurry f) ∧ Measurable d ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, cauchyIndexKernel v =
        volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, d v =
        2 * fderiv ℝ (errorCDF cauchyErrorKernel v) (0, -⟪v, (0 : E2)⟫) (1, 0)) ∧
      Integrable (fun v : E2 ↦ (-(d v * f v 0)) • innerRankOne v) cauchyFeatureLaw ∧
      let H := -indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0
      H = (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) ∧
      (∀ s : E2, s ≠ 0 → 0 < H s s) ∧
      Integrable (fun v ↦ GaussianSkeleton.sourceBoundaryWeight f (0 : E2) v * ‖v‖)
        cauchyFeatureLaw ∧
      ∃ μ : Measure (Π n, weightedGlobalState (E := E2) n), IsProbabilityMeasure μ ∧
        ∃ F : (Π n, weightedGlobalState (E := E2) n) → C(E2, ℝ),
          Measurable F ∧ (∀ x, F x 0 = 0) ∧
          F =ᵐ[μ] weightedGlobalGlue ∧ μ.map F = μ.map weightedGlobalGlue ∧
          IsCenteredGaussianProcess (fun s x ↦ F x s) CauchySampling.cauchyGaussianCov μ ∧
          IsCenteredGaussianProcess (fun s x ↦ F x s)
            (fun s t ↦ msCov cauchyMsLaw f 0 s t) μ ∧
          (∀ (K : Set E2), IsCompact K →
            Integrable (fun x ↦ (⨆ b : K, |F x b.1|) ^ 2) μ) ∧
          IsTightMeasureSet {μ.map F} ∧
          (∀ (m : ℕ) (c : Fin m → E2), μ.map
            (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (c j) : EuclideanSpace ℝ (Fin m))) =
              multivariateGaussian 0 (Matrix.of fun i j ↦ msCov cauchyMsLaw f 0 (c i) (c j))) ∧
          (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E2, |F x s| ≤ C * (1 + ‖s‖)) ∧
          (∀ x, Tendsto (fun s : E2 ↦ F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2))
            (cocompact E2) atBot) ∧
          (∀ x, ∃ s : E2, ∀ t : E2,
            F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) ≤
              F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
          (μ.map F).map (spatialProfileDilate 4) =
            (μ.map F).map (amplitudeProfileDilate 4) ∧
          (μ.map F).map (normalizedProfileDilate 4) = μ.map F ∧
          (μ.map F).map (anchoredProfileShift (msVecBasis 0)) = μ.map F ∧
          IsCenteredGaussianProcess (fun s x ↦ normalizedProfileDilate 4 (F x) s)
            CauchySampling.cauchyGaussianCov μ ∧
          IsCenteredGaussianProcess (fun s x ↦ anchoredProfileShift (msVecBasis 0) (F x) s)
            CauchySampling.cauchyGaussianCov μ ∧
          (∀ h : E2, (μ.map F).map (anchoredProfileShift h) = μ.map F) ∧
          (∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
            ∀ s : E2, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2) ∧
          ∃ S : (Π n, weightedGlobalState (E := E2) n) → E2, Measurable S ∧
            (∀ᵐ x ∂μ, ∃! s : E2, ∀ t : E2,
              F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) ≤
                F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
            (∀ᵐ x ∂μ, ∀ t : E2, t ≠ S x →
              F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) <
                F x (S x) - ‖S x‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
            IsTightMeasureSet {μ.map S} ∧
          ∃ hatOld : ∀ n, (Fin n → Bool × ℝ × E2) → E2,
            (∀ n, Measurable (hatOld n)) ∧
            (∀ n x, hatOld n x ∈ closedBall (0 : E2) 1) ∧
            (∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
              (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
                (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hatOld n x) (x i) + ermBootTol n) ∧
            WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
              (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatOld n x) atTop (μ.map S) ∧
            (∀ (A : Type uCauchyCompactIid) [MeasurableSpace A]
              (ν : Measure A) [IsProbabilityMeasure ν]
              (X : ℕ → A → Bool × ℝ × E2) (_hXm : ∀ i, Measurable (X i))
              (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
              WeakConv (fun _ : ℕ ↦ ν)
                (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hatOld n (fun i ↦ X i x)))
                atTop (μ.map S)) ∧
            (0 < (canonLaw cauchyMsLaw)
              {x | 1 / 2 < ⟪msVecBasis 0, hatOld 1 (fun i ↦ x i)⟫} ∧
             0 < (canonLaw cauchyMsLaw)
              {x | ⟪msVecBasis 0, hatOld 1 (fun i ↦ x i)⟫ < -1 / 2}) ∧
          let q := (1 / 4 : ℝ) • msVecBasis 0
          let t := (2 : ℝ) • msVecBasis 0
          let GN := fun s x ↦ normalizedProfileDilate 4 (F x) s
          let GI := fun s x ↦ anchoredProfileShift (msVecBasis 0) (F x) s
          (μ.map (fun x ↦ (WithLp.toLp 2 fun j : Fin 2 ↦ GN ((![q, t]) j) x :
            EuclideanSpace ℝ (Fin 2))) = multivariateGaussian 0
              (Matrix.of fun i j : Fin 2 ↦
                CauchySampling.cauchyGaussianCov ((![q, t]) i) ((![q, t]) j))) ∧
          (μ.map (fun x ↦ (WithLp.toLp 2 fun j : Fin 2 ↦ GI ((![q, t]) j) x :
            EuclideanSpace ℝ (Fin 2))) = multivariateGaussian 0
              (Matrix.of fun i j : Fin 2 ↦
                CauchySampling.cauchyGaussianCov ((![q, t]) i) ((![q, t]) j))) ∧
          (Var[GN q; μ] = 1 / (8 * Real.pi) ∧ Var[GN t; μ] = 1 / Real.pi ∧
            cov[GN q, GN t; μ] = 1 / (8 * Real.pi) ∧ 0 < cov[GN q, GN t; μ] ∧
            Var[GN q; μ] * Var[GN t; μ] - cov[GN q, GN t; μ] ^ 2 =
              7 / (64 * Real.pi ^ 2) ∧
            0 < Var[GN q; μ] * Var[GN t; μ] - cov[GN q, GN t; μ] ^ 2) ∧
          (Var[GI q; μ] = 1 / (8 * Real.pi) ∧ Var[GI t; μ] = 1 / Real.pi ∧
            cov[GI q, GI t; μ] = 1 / (8 * Real.pi) ∧ 0 < cov[GI q, GI t; μ] ∧
            Var[GI q; μ] * Var[GI t; μ] - cov[GI q, GI t; μ] ^ 2 =
              7 / (64 * Real.pi ^ 2) ∧
            0 < Var[GI q; μ] * Var[GI t; μ] - cov[GI q, GI t; μ] ^ 2) ∧
          IsCompact disconnectedTheta ∧ ball (0 : E2) 1 ⊆ disconnectedTheta ∧
          ¬Convex ℝ disconnectedTheta ∧
          ∃ hatNew : ∀ n, (Fin n → ZMS) → E2,
            hatNew = finiteWinner hatOld ∧ (∀ n, Measurable (hatNew n)) ∧
            (∀ n x, hatNew n x ∈ disconnectedTheta) ∧
            (∀ x : Fin 0 → ZMS, hatNew 0 x = hatOld 0 x) ∧
            (∀ (n : ℕ) x, ∀ θ ∈ disconnectedTheta,
              tiltedMean n x θ ≤ tiltedMean n x (hatNew n x) + ermBootTol n) ∧
            (∀ ε : ℝ, 0 < ε → Tendsto
              (fun n ↦ (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
                {x | ∃ θ ∈ disconnectedTheta,
                  (n : ℝ)⁻¹ * ∑ i, msCritVec (hatNew n x) (x i) +
                    ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
                      (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) ∧
            WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
              (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n x) atTop (μ.map S) ∧
            (∀ (A : Type uCauchyCompactIid) [MeasurableSpace A]
              (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
              (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
              (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
              WeakConv (fun _ : ℕ ↦ ν)
                (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n (fun i ↦ X i x))
                atTop (μ.map S)) ∧
            (0 < (canonLaw cauchyMsLaw) {ω | hatNew 1 (fun i ↦ ω i) = remotePoint} ∧
             0 < (canonLaw cauchyMsLaw)
               {ω | hatNew 1 (fun i ↦ ω i) ∈ closedBall (0 : E2) 1}) ∧
            (∀ c : E2, ¬∀ᵐ ω ∂canonLaw cauchyMsLaw,
              hatNew 1 (fun i ↦ ω i) = c) := by
  obtain ⟨f, d, hfm, hdm, hcanon, hden, hdcanon, hOp, hH, hPD, hW,
    μ, hμ, F, hFm, hF0, he, hLaw, hGC, hGD, hM, hT, hFD, hAff, hDown, hMax,
    hA4, hN4, hI0, hGN, hGI, hAllI, hSub, S, hSm, hUnique, hStrict, hST,
    hatOld, hOldm, hOldΘ, hOldMax, hOldWeak, hOldAny, hOldNonconstant, hJoint⟩ :=
    GaussianEstimator.exists_cauchyGaussianEstimator.{uCauchyCompactIid}
  let _ := hμ
  let H : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
    -indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0
  let hatNew : ∀ n, (Fin n → ZMS) → E2 := finiteWinner hatOld
  have hNewm : ∀ n, Measurable (hatNew n) := measurable_finiteWinner hatOld hOldm
  have hNewΘ : ∀ n x, hatNew n x ∈ disconnectedTheta := finiteWinner_mem hatOld hOldΘ
  have hNewMax : ∀ (n : ℕ) x, ∀ θ ∈ disconnectedTheta,
      tiltedMean n x θ ≤ tiltedMean n x (hatNew n x) + ermBootTol n :=
    finiteWinner_nearMax hatOld hOldMax
  have hNear := original_nearMax_of_tilted_cauchy hatNew hNewMax
  have hLimits :
      WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n x) atTop (μ.map S) ∧
      (∀ (A : Type uCauchyCompactIid) [MeasurableSpace A]
        (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
        (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
        (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
        WeakConv (fun _ : ℕ ↦ ν)
          (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n (fun i ↦ X i x))
          atTop (μ.map S)) :=
    retainedCauchy_compact_limits μ f hcanon H hH hPD F hFm hGD S hSm hStrict
      disconnectedTheta_compact ball_subset_disconnectedTheta hatNew hNewΘ hNewMax
  have hEvents := finiteWinner_positive_events hatOld hOldΘ hOldMax
  have hNonconstant := finiteWinner_not_ae_constant hatOld hOldΘ hOldMax
  exact ⟨f, d, hfm, hdm, hcanon, hden, hdcanon, hOp, hH, hPD, hW,
    μ, hμ, F, hFm, hF0, he, hLaw, hGC, hGD, hM, hT, hFD, hAff, hDown, hMax,
    hA4, hN4, hI0, hGN, hGI, hAllI, hSub, S, hSm, hUnique, hStrict, hST,
    hatOld, hOldm, hOldΘ, hOldMax, hOldWeak, hOldAny, hOldNonconstant,
    hJoint.1, hJoint.2.1, hJoint.2.2.1, hJoint.2.2.2,
    disconnectedTheta_compact, ball_subset_disconnectedTheta, disconnectedTheta_not_convex,
    hatNew, rfl, hNewm, hNewΘ, finiteWinner_zero hatOld, hNewMax, hNear,
    hLimits.1, hLimits.2, hEvents, hNonconstant⟩

end EmpiricalProcess.CubeRoot.CauchyEstimatorCompact
