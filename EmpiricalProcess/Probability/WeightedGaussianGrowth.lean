/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.WeightedGaussianGlobal
import EmpiricalProcess.Probability.BrownianBridgeExists
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Growth from actual compact-profile second moments

The Markov, first Borel–Cantelli and dyadic arguments here are local derivations from
proper compact second moments. They require no independence, Gaussian concentration or
pathwise scaling. The Gaussian application concerns the covariance in Cattaneo, Jansson and
Nagasawa (2020), main p.2212 and Corollary MS, supplement p.15. Growth is not attributed to a
separate printed theorem, and no argmax uniqueness, measurable selector or FCLT is asserted.
-/

namespace EmpiricalProcess.WeightedGrowth

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The ACTUAL full compact-ball supremum norm of a continuous global profile. It is not
an essential supremum or a global norm on the unbounded index space. -/
noncomputable def growthBallNorm (R : ℝ) (f : C(E, ℝ)) : ℝ :=
  ‖WeightedGlobal.globalProfileRestriction R f‖

/-- Actual compact-ball supremum norms are nonnegative, including empty balls. -/
theorem growthBallNorm_nonneg (R : ℝ) (f : C(E, ℝ)) : 0 ≤ growthBallNorm R f :=
  norm_nonneg _

/-- Restriction is continuous for the compact-open topology, hence so is its compact norm. -/
theorem continuous_growthBallNorm (R : ℝ) : Continuous (growthBallNorm (E := E) R) :=
  continuous_norm.comp (WeightedGlobal.globalProfileRestriction R).continuous

/-- WHOLE measurable profiles give actual measurable compact suprema. -/
theorem measurable_growthBallNorm_comp {A : Type*} [MeasurableSpace A]
    {F : A → C(E, ℝ)} (hF : Measurable F) (R : ℝ) :
    Measurable (fun a ↦ growthBallNorm R (F a)) :=
  (continuous_growthBallNorm R).measurable.comp hF

/-- The dyadic event uses one common process sample, without independent ball restrictions. -/
def growthDyadicEvent {A : Type*} (F : A → C(E, ℝ)) (n : ℕ) : Set A :=
  {a | (2 : ℝ) ^ n < growthBallNorm ((2 : ℝ) ^ n) (F a)}

/-- Dyadic growth events are measurable from the whole profile map. -/
theorem measurableSet_growthDyadicEvent {A : Type*} [MeasurableSpace A]
    {F : A → C(E, ℝ)} (hF : Measurable F) (n : ℕ) :
    MeasurableSet (growthDyadicEvent F n) :=
  measurableSet_lt measurable_const (measurable_growthBallNorm_comp hF _)

/-- Proper second-moment Markov bound for an ACTUAL compact-profile supremum. The strict
threshold is handled by inclusion in a non-strict square event, not by atomlessness. -/
theorem measure_gt_growthBallNorm_le {A : Type*} [MeasurableSpace A]
    (P : Measure A) {F : A → C(E, ℝ)} (hF : Measurable F) {R c : ℝ} (hR : 0 < R)
    (hI : Integrable (fun a ↦ growthBallNorm R (F a) ^ 2) P)
    (hM : (∫ a, growthBallNorm R (F a) ^ 2 ∂P) ≤ R * c) :
    P {a | R < growthBallNorm R (F a)} ≤ ENNReal.ofReal (c / R) := by
  have hm := (measurable_growthBallNorm_comp hF R).pow_const 2
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hsub : {a | R < growthBallNorm R (F a)} ⊆
      {a | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (growthBallNorm R (F a) ^ 2)} := by
    intro a ha
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR.le ha.le 2)
  have hratio : R * c / R ^ 2 = c / R := by
    field_simp [ne_of_gt hR]
  calc
    P {a | R < growthBallNorm R (F a)} ≤
        P {a | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (growthBallNorm R (F a) ^ 2)} :=
      measure_mono hsub
    _ ≤ (∫⁻ a, ENNReal.ofReal (growthBallNorm R (F a) ^ 2) ∂P) /
        ENNReal.ofReal (R ^ 2) :=
      meas_ge_le_lintegral_div hm.ennreal_ofReal.aemeasurable
        (ENNReal.ofReal_pos.2 hR2).ne' ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((∫ a, growthBallNorm R (F a) ^ 2 ∂P) / R ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ sq_nonneg _),
        ← ENNReal.ofReal_div_of_pos hR2]
    _ ≤ ENNReal.ofReal (R * c / R ^ 2) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hM hR2.le)
    _ = ENNReal.ofReal (c / R) := congrArg ENNReal.ofReal hratio

/-- Dyadic probabilities have a geometric majorant under ONE common finite moment constant. -/
theorem measure_growthDyadicEvent_le {A : Type*} [MeasurableSpace A]
    (P : Measure A) {F : A → C(E, ℝ)} (hF : Measurable F) (c : ℝ)
    (hI : ∀ R : ℝ, 0 < R → Integrable (fun a ↦ growthBallNorm R (F a) ^ 2) P)
    (hM : ∀ R : ℝ, 0 < R → (∫ a, growthBallNorm R (F a) ^ 2 ∂P) ≤ R * c)
    (n : ℕ) : P (growthDyadicEvent F n) ≤ ENNReal.ofReal (c * (1 / 2 : ℝ) ^ n) := by
  have hR : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have h := measure_gt_growthBallNorm_le P hF hR (hI _ hR) (hM _ hR)
  simpa only [growthDyadicEvent, div_eq_mul_inv, inv_pow, one_div, one_mul] using h

/-- The actual real geometric majorant is summable; a real totalized tsum value alone is
not used as evidence that event measures have a finite ENNReal sum. -/
theorem summable_growthDyadicMajorant (c : ℝ) :
    Summable (fun n : ℕ ↦ c * (1 / 2 : ℝ) ^ n) :=
  (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left c

/-- An explicit NONINFINITE ENNReal sum of event probabilities, including common c=0. -/
theorem tsum_measure_growthDyadicEvent_ne_top {A : Type*} [MeasurableSpace A]
    (P : Measure A) {F : A → C(E, ℝ)} (hF : Measurable F) {c : ℝ} (hc : 0 ≤ c)
    (hI : ∀ R : ℝ, 0 < R → Integrable (fun a ↦ growthBallNorm R (F a) ^ 2) P)
    (hM : ∀ R : ℝ, 0 < R → (∫ a, growthBallNorm R (F a) ^ 2 ∂P) ≤ R * c) :
    (∑' n : ℕ, P (growthDyadicEvent F n)) ≠ ∞ := by
  have hs : (∑' n : ℕ, ENNReal.ofReal (c * (1 / 2 : ℝ) ^ n)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg hc (pow_nonneg (by norm_num) n)) (summable_growthDyadicMajorant c)]
    exact ENNReal.ofReal_ne_top
  exact ne_of_lt ((ENNReal.tsum_le_tsum fun n ↦
    measure_growthDyadicEvent_le P hF c hI hM n).trans_lt (lt_top_iff_ne_top.2 hs))

/-- First Borel–Cantelli gives an eventual dyadic bound on ONE actual probability space.
No independence or Gaussian concentration theorem is assumed. -/
theorem ae_eventually_growthDyadicBound {A : Type*} [MeasurableSpace A]
    (P : Measure A) {F : A → C(E, ℝ)} (hF : Measurable F) {c : ℝ} (hc : 0 ≤ c)
    (hI : ∀ R : ℝ, 0 < R → Integrable (fun a ↦ growthBallNorm R (F a) ^ 2) P)
    (hM : ∀ R : ℝ, 0 < R → (∫ a, growthBallNorm R (F a) ^ 2 ∂P) ≤ R * c) :
    ∀ᵐ a ∂P, ∀ᶠ n : ℕ in atTop, growthBallNorm ((2 : ℝ) ^ n) (F a) ≤ (2 : ℝ) ^ n := by
  have h := ae_eventually_notMem (tsum_measure_growthDyadicEvent_ne_top P hF hc hI hM)
  simpa only [growthDyadicEvent, mem_ofPred_eq, not_lt] using h


/-- Point evaluation is bounded by the ACTUAL compact-ball norm whenever the point lies in
that ball. The bound holds on all paths, including all boundary points. -/
theorem abs_apply_le_growthBallNorm (f : C(E, ℝ)) (R : ℝ) (s : E) (hs : ‖s‖ ≤ R) :
    |f s| ≤ growthBallNorm R f := by
  have hmem : s ∈ Metric.closedBall (0 : E) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hs
  have h := (WeightedGlobal.globalProfileRestriction R f).norm_coe_le_norm ⟨s, hmem⟩
  change ‖f s‖ ≤ growthBallNorm R f at h
  simpa only [Real.norm_eq_abs] using h

/-- Adjacent powers cover every sufficiently large radius. This deterministic argument
uses no logarithmic selection and keeps the threshold boundary in the closed ball. -/
theorem abs_apply_le_two_norm_of_dyadic (f : C(E, ℝ)) (N : ℕ)
    (hN : ∀ n : ℕ, N ≤ n → growthBallNorm ((2 : ℝ) ^ n) f ≤ (2 : ℝ) ^ n)
    (s : E) (hs : (2 : ℝ) ^ N ≤ ‖s‖) : |f s| ≤ 2 * ‖s‖ := by
  have hone : 1 ≤ ‖s‖ := (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ))).trans hs
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hone (by norm_num : 1 < (2 : ℝ))
  have hindex : N ≤ n + 1 := by
    by_contra h
    have hle : n + 1 ≤ N := Nat.le_of_lt (lt_of_not_ge h)
    have hp := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hle
    exact (not_lt_of_ge (hp.trans hs)) hn'
  calc
    |f s| ≤ growthBallNorm ((2 : ℝ) ^ (n + 1)) f :=
      abs_apply_le_growthBallNorm f _ s hn'.le
    _ ≤ (2 : ℝ) ^ (n + 1) := hN _ hindex
    _ = 2 * (2 : ℝ) ^ n := by rw [pow_succ, mul_comm]
    _ ≤ 2 * ‖s‖ := mul_le_mul_of_nonneg_left hn (by norm_num)

/-- Eventual dyadic control gives a GLOBAL AFFINE envelope, not a homogeneous bound near
zero. The constant is only an existence witness; no measurable selection is required. -/
theorem exists_affine_bound_of_dyadic (f : C(E, ℝ))
    (hf : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → growthBallNorm ((2 : ℝ) ^ n) f ≤ (2 : ℝ) ^ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : E, |f s| ≤ C * (1 + ‖s‖) := by
  obtain ⟨N, hN⟩ := hf
  refine ⟨max ((2 : ℝ) ^ N) 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro s
  have hC2 : (2 : ℝ) ≤ max ((2 : ℝ) ^ N) 2 := le_max_right _ _
  have hCR : (2 : ℝ) ^ N ≤ max ((2 : ℝ) ^ N) 2 := le_max_left _ _
  have hs0 := norm_nonneg s
  by_cases hs : (2 : ℝ) ^ N ≤ ‖s‖
  · have hb := abs_apply_le_two_norm_of_dyadic f N hN s hs
    have hm := mul_le_mul_of_nonneg_right hC2 hs0
    nlinarith
  · have hb := (abs_apply_le_growthBallNorm f ((2 : ℝ) ^ N) s (le_of_not_ge hs)).trans
      (hN N le_rfl)
    have hm := mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 2) hC2) hs0
    nlinarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A single affine envelope implies uniform subquadratic growth outside a large ball.
This is a simultaneous statement for ALL spatial indices, not a fixed-index limit. -/
theorem subquadratic_of_affine_bound (f : C(E, ℝ)) {C : ℝ} (hC : 0 < C)
    (hf : ∀ s : E, |f s| ≤ C * (1 + ‖s‖)) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |f s| ≤ ε * ‖s‖ ^ 2 := by
  intro ε hε
  refine ⟨max 1 (2 * C / ε), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro s hs
  have h1 : 1 ≤ ‖s‖ := (le_max_left _ _).trans hs
  have hdiv : 2 * C / ε ≤ ‖s‖ := (le_max_right _ _).trans hs
  have hprod : 2 * C ≤ ‖s‖ * ε := (div_le_iff₀ hε).1 hdiv
  calc
    |f s| ≤ C * (1 + ‖s‖) := hf s
    _ ≤ 2 * C * ‖s‖ := by
      have hm := mul_le_mul_of_nonneg_left h1 hC.le
      nlinarith
    _ ≤ ε * ‖s‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hprod (norm_nonneg s)]

/-- The ONE countable growth event on which all sufficiently large dyadic compact norms
are controlled. Its complement is repaired as an entire continuous profile. -/
def growthEvent {A : Type*} (F : A → C(E, ℝ)) : Set A :=
  {a | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → growthBallNorm ((2 : ℝ) ^ n) (F a) ≤ (2 : ℝ) ^ n}

/-- The growth event is measurable using only countable unions and intersections. -/
theorem measurableSet_growthEvent {A : Type*} [MeasurableSpace A]
    {F : A → C(E, ℝ)} (hF : Measurable F) : MeasurableSet (growthEvent F) := by
  have he : growthEvent F = ⋃ N : ℕ, ⋂ n : ℕ,
      {a | N ≤ n → growthBallNorm ((2 : ℝ) ^ n) (F a) ≤ (2 : ℝ) ^ n} := by
    ext a
    simp only [growthEvent, mem_ofPred_eq, mem_iUnion, mem_iInter]
  rw [he]
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro n
  by_cases h : N ≤ n
  · simpa only [h, true_implies] using
      (measurableSet_le (measurable_growthBallNorm_comp hF _) measurable_const)
  · simp only [h, false_implies, ofPred_true]
    exact MeasurableSet.univ

/-- The probability argument places the actual process in this ONE measurable growth event
almost surely, without independent radii or any uncountable null-set union. -/
theorem ae_mem_growthEvent {A : Type*} [MeasurableSpace A]
    (P : Measure A) {F : A → C(E, ℝ)} (hF : Measurable F) {c : ℝ} (hc : 0 ≤ c)
    (hI : ∀ R : ℝ, 0 < R → Integrable (fun a ↦ growthBallNorm R (F a) ^ 2) P)
    (hM : ∀ R : ℝ, 0 < R → (∫ a, growthBallNorm R (F a) ^ 2 ∂P) ≤ R * c) :
    ∀ᵐ a ∂P, a ∈ growthEvent F := by
  filter_upwards [ae_eventually_growthDyadicBound P hF hc hI hM] with a ha
  exact eventually_atTop.1 ha

/-- Whole-profile repair: keep the original continuous path on the single measurable
countable growth event, and use the zero continuous function on its complement. -/
noncomputable def growthRepair {A : Type*} (F : A → C(E, ℝ)) (a : A) : C(E, ℝ) := by
  classical
  exact if a ∈ growthEvent F then F a else 0

/-- The ACTUAL compact-open profile map remains measurable under the whole-event repair. -/
theorem measurable_growthRepair {A : Type*} [MeasurableSpace A]
    {F : A → C(E, ℝ)} (hF : Measurable F) : Measurable (growthRepair F) := by
  classical
  exact Measurable.ite (measurableSet_growthEvent hF) hF measurable_const

/-- The repaired and original maps agree almost surely AS CONTINUOUS PROFILES, rather than
only separately at each spatial index. -/
theorem growthRepair_ae_eq {A : Type*} [MeasurableSpace A]
    (P : Measure A) {F : A → C(E, ℝ)} (hF : Measurable F) {c : ℝ} (hc : 0 ≤ c)
    (hI : ∀ R : ℝ, 0 < R → Integrable (fun a ↦ growthBallNorm R (F a) ^ 2) P)
    (hM : ∀ R : ℝ, 0 < R → (∫ a, growthBallNorm R (F a) ^ 2 ∂P) ≤ R * c) :
    growthRepair F =ᵐ[P] F := by
  filter_upwards [ae_mem_growthEvent P hF hc hI hM] with a ha
  simp only [growthRepair, ite_eq_left ha]

/-- Exact WHOLE compact-open law preservation follows from profile-valued AE equality. -/
theorem map_growthRepair_eq {A : Type*} [MeasurableSpace A]
    (P : Measure A) {F : A → C(E, ℝ)} (hF : Measurable F) {c : ℝ} (hc : 0 ≤ c)
    (hI : ∀ R : ℝ, 0 < R → Integrable (fun a ↦ growthBallNorm R (F a) ^ 2) P)
    (hM : ∀ R : ℝ, 0 < R → (∫ a, growthBallNorm R (F a) ^ 2 ∂P) ≤ R * c) :
    P.map (growthRepair F) = P.map F :=
  Measure.map_congr (growthRepair_ae_eq P hF hc hI hM)

/-- EVERY repaired path has an affine envelope, including every exceptional original
sample. The fallback requires no measurable growth-constant choice. -/
theorem growthRepair_affine_bound {A : Type*} (F : A → C(E, ℝ)) (a : A) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : E, |growthRepair F a s| ≤ C * (1 + ‖s‖) := by
  classical
  by_cases ha : a ∈ growthEvent F
  · simpa only [growthRepair, ite_eq_left ha] using exists_affine_bound_of_dyadic (F a) ha
  · refine ⟨1, zero_lt_one, ?_⟩
    intro s
    simp only [growthRepair, ite_eq_right ha, ContinuousMap.zero_apply, abs_zero, one_mul]
    exact add_nonneg zero_le_one (norm_nonneg s)

/-- EVERY repaired path is uniformly subquadratic at spatial infinity. -/
theorem growthRepair_subquadratic {A : Type*} (F : A → C(E, ℝ)) (a : A) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |growthRepair F a s| ≤ ε * ‖s‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := growthRepair_affine_bound F a
  exact subquadratic_of_affine_bound (growthRepair F a) hC hbound

/-- Every repaired path is continuous by construction in the compact-open path space. -/
theorem continuous_growthRepair {A : Type*} (F : A → C(E, ℝ)) (a : A) :
    Continuous (fun s : E ↦ growthRepair F a s) :=
  (growthRepair F a).continuous

/-- Literal zero at the origin is inherited from the actual original paths and zero
fallback. Covariance zero is not used to infer an all-path assertion. -/
theorem growthRepair_zero {A : Type*} (F : A → C(E, ℝ))
    (hF0 : ∀ a : A, F a 0 = 0) (a : A) : growthRepair F a 0 = 0 := by
  classical
  by_cases ha : a ∈ growthEvent F
  · simp only [growthRepair, ite_eq_left ha, hF0 a]
  · simp only [growthRepair, ite_eq_right ha, ContinuousMap.zero_apply]


/-- The ball norm is the actual supremum on the FULL compact ball, with the usual zero
convention for an empty set. This identity is pointwise on the continuous-profile space. -/
theorem growthBallNorm_eq_iSup_abs (R : ℝ) (f : C(E, ℝ)) :
    growthBallNorm R f = ⨆ b : Metric.closedBall (0 : E) R, |f b.1| := by
  rw [growthBallNorm, ContinuousMap.norm_eq_iSup_norm]
  congr 1

section WeightedHeadline

variable [MeasurableSpace E] [BorelSpace E]

/-- Minimal-weight global Gaussian growth: obtain ONE actual global trajectory and its
SAME unit witness, derive the common compact second-moment constant, then repair the WHOLE
continuous profile on one measurable event. ALL finite Gaussian laws, exact whole law,
positive-radius restriction laws and SAME-unit radius-scaled moments are retained.
No bounded weight, weighted-square moment, rank, growth or Gaussian-law input is assumed.
This is a local growth derivation for the CJN (2020) covariance, main p.2212 and supplement
p.15; it does not prove argmax uniqueness, a measurable selector or the original-noise FCLT. -/
theorem exists_weightedGaussianGrowth (Q : Measure E) {w : E → ℝ}
    (hwm : Measurable w) (hw : ∀ v, 0 ≤ w v)
    (hW : Integrable (fun v ↦ w v * ‖v‖) Q) :
    ∃ μ : Measure (Π n, WeightedGlobal.weightedGlobalState (E := E) n),
      IsProbabilityMeasure μ ∧
      ∃ F : (Π n, WeightedGlobal.weightedGlobalState (E := E) n) → C(E, ℝ),
        Measurable F ∧ (∀ x, F x 0 = 0) ∧
        F =ᵐ[μ] WeightedGlobal.weightedGlobalGlue ∧
        μ.map F = μ.map WeightedGlobal.weightedGlobalGlue ∧
        IsCenteredGaussianProcess (fun s x ↦ F x s)
          (WeightedGaussian.gaussianWeightedCov Q w) μ ∧
        (∀ (K : Set E), IsCompact K →
          Integrable (fun x ↦ (⨆ b : K, |F x b.1|) ^ 2) μ) ∧
        IsTightMeasureSet {μ.map F} ∧
        (∀ (m : ℕ) (c : Fin m → E),
          μ.map (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (c j) :
            EuclideanSpace ℝ (Fin m))) = multivariateGaussian 0
              (Matrix.of fun i j ↦ WeightedGaussian.gaussianWeightedCov Q w (c i) (c j))) ∧
        (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E, |F x s| ≤ C * (1 + ‖s‖)) ∧
        (∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
          ∀ s : E, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2) ∧
        ∃ (T : Set E) (ν : Measure (LInf (WeightedGaussian.skeletonFunctionClass T)))
          (hν : IsProbabilityMeasure ν),
          let _ := hν
          ∃ U : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) →
              C(Metric.closedBall (0 : E) 1, ℝ),
            Measurable U ∧ (∀ p, U p ⟨0, by simp⟩ = 0) ∧
            Integrable (fun p ↦ ‖U p‖ ^ 2) (ν.prod (gaussianReal 0 1)) ∧
            IsCenteredGaussianProcess (fun s p ↦ U p s)
              (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1)
              (ν.prod (gaussianReal 0 1)) ∧
            μ = WeightedGlobal.weightedGlobalTrajectoryLaw (ν.prod (gaussianReal 0 1)) U ∧
            ∀ (r : ℝ) (hr : 0 < r),
              (μ.map F).map (WeightedGlobal.globalProfileRestriction r) =
                WeightedGlobal.scaledGlobalBallLaw (ν.prod (gaussianReal 0 1)) U r hr ∧
              (∫ x, (⨆ b : Metric.closedBall (0 : E) r, |F x b.1|) ^ 2 ∂μ) =
                r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1) := by
  obtain ⟨μ, hμ, hFm, hF0, hG, hM, hT, hFD, T, ν, hν, U, hUm, hU0,
    hU2, hUg, hμtraj, hRad⟩ :=
    WeightedGlobal.exists_weightedGaussianGlobal Q hwm hw hW
  let _ := hμ
  let _ := hν
  let c : ℝ := ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1)
  have hc : 0 ≤ c := integral_nonneg fun _ ↦ sq_nonneg _
  have hBall : ∀ r : ℝ, 0 < r →
      Integrable (fun x ↦ growthBallNorm r (WeightedGlobal.weightedGlobalGlue x) ^ 2) μ := by
    intro r _
    simpa only [growthBallNorm_eq_iSup_abs] using
      hM (Metric.closedBall (0 : E) r) (isCompact_closedBall _ _)
  have hBound : ∀ r : ℝ, 0 < r →
      (∫ x, growthBallNorm r (WeightedGlobal.weightedGlobalGlue x) ^ 2 ∂μ) ≤ r * c := by
    intro r hr
    exact le_of_eq (by simpa only [growthBallNorm_eq_iSup_abs] using (hRad r hr).2)
  let F := growthRepair (WeightedGlobal.weightedGlobalGlue (E := E))
  have he : F =ᵐ[μ] WeightedGlobal.weightedGlobalGlue :=
    growthRepair_ae_eq μ hFm hc hBall hBound
  have hLaw : μ.map F = μ.map WeightedGlobal.weightedGlobalGlue := Measure.map_congr he
  refine ⟨μ, hμ, F, measurable_growthRepair hFm,
    growthRepair_zero _ hF0, he, hLaw, ?_, ?_, ?_, ?_,
    growthRepair_affine_bound _, growthRepair_subquadratic _, T, ν, hν,
    U, hUm, hU0, hU2, hUg, hμtraj, ?_⟩
  · exact hG.congr fun s ↦ he.symm.mono fun x hx ↦ congrArg (fun g : C(E, ℝ) ↦ g s) hx
  · intro K hK
    apply (hM K hK).congr
    exact he.symm.mono fun x hx ↦
      congrArg (fun g : C(E, ℝ) ↦ (⨆ b : K, |g b.1|) ^ 2) hx
  · rw [hLaw]
    exact hT
  · intro m points
    have heV : (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (points j) :
        EuclideanSpace ℝ (Fin m))) =ᵐ[μ]
        (fun x ↦ (WithLp.toLp 2 fun j ↦ WeightedGlobal.weightedGlobalGlue x (points j) :
          EuclideanSpace ℝ (Fin m))) := he.mono fun x hx ↦
            congrArg (fun g : C(E, ℝ) ↦
              (WithLp.toLp 2 fun j : Fin m ↦ g (points j) : EuclideanSpace ℝ (Fin m))) hx
    exact (Measure.map_congr heV).trans (hFD m points)
  · intro r hr
    refine ⟨?_, ?_⟩
    · rw [hLaw]
      exact (hRad r hr).1
    · exact (integral_congr_ae (he.mono fun x hx ↦ by rw [hx])).trans (hRad r hr).2

end WeightedHeadline

end EmpiricalProcess.WeightedGrowth
