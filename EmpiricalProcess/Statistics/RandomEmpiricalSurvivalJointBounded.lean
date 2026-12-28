/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.JointDensityThinSlabs
import EmpiricalProcess.Statistics.RandomEmpiricalSurvivalMulti
import EmpiricalProcess.Statistics.RandomEmpiricalShrinking
import EmpiricalProcess.Statistics.RandomEmpiricalCompactCarriers
import EmpiricalProcess.Statistics.RandomEmpiricalJointDensityCounterexample
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Donsker.Predicates
import Mathlib.MeasureTheory.Measure.Tight

/-!
# Bounded-raw joint survival empirical processes

The bounded-raw positive interpretation of van der Vaart and Wellner (2023),
Lemma 3.13.17, pp. 577–578, in the measurable-criterion and Banach context of
pp. 569, 572–575. The density is genuinely joint and each carrier direction has an
actual weakly continuous conditional law given the WHOLE baseline vector. No
coordinate-conditioned kernel or positive marginal-density premise is assumed.

The proof derives properness, the fixed-direction and window empirical conditions,
and the SUM-of-faces population envelope bound before applying the original
weak-estimator theorem. Threshold families are arbitrary and may charge atoms.
Only admitted scalar criteria and actual carrier directions need be measurable;
there is no all-ambient-profile or joint parameter/data measurability premise.

This positive theorem assumes bounded RAW baseline values and continuous uniform
control by the parameter embedding. It does not cover unbounded raw baselines by
retyping them as bounded profiles, change the original empirical statistic, or
assert an unqualified error or unrestricted reading of the printed lemma.
-/

namespace EmpiricalProcess.RandomEmpiricalSurvivalJointBounded

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

/-- The coordinatewise open threshold box consists of vectors satisfying a_j<u_j<b_j for EVERY
coordinate. It is not the strict-order interval of the Pi ordered space.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
def openThresholdBox {ι : Type*} (a b : ι → ℝ) : Set (ι → ℝ) :=
  {u | ∀ j, a j < u j ∧ u j < b j}


section PropernessEnvelope

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

variable {Data H ι Θ : Type*} [MeasurableSpace Data] [Fintype ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The positive coefficient max(norm(E),1) converts the actual continuous-linear pointwise-uniform
perturbation norm to a coordinate window width, including E=0.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
noncomputable def coeff (E : H →L[ℝ] lp (fun _ : Data ↦ ι → ℝ) ∞) : ℝ := max ‖E‖ 1

/-- The local RAW vector is U plus inverse sqrt(n) times the pointwise evaluation of E(h). The
formula keeps the literal inverse value at n=0.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
noncomputable def localRaw (U : Data → ι → ℝ)
    (E : H →L[ℝ] lp (fun _ : Data ↦ ι → ℝ) ∞) (n : ℕ) (h : H) (x : Data) : ι → ℝ :=
  U x + (Real.sqrt n)⁻¹ • (E h) x

/-- The admitted survival criterion is the real mass of the closed upper orthant above the original
RAW vector plus E(h). Threshold measures and the RAW baseline remain unchanged.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
noncomputable def criterion (ν : Θ → Measure (ι → ℝ)) (U : Data → ι → ℝ)
    (E : H →L[ℝ] lp (fun _ : Data ↦ ι → ℝ) ∞) (θ : Θ) (h : H) (x : Data) : ℝ :=
  (ν θ).real (Ici (U x + (E h) x))

/-- The envelope is the SUM of threshold-coordinate marginal masses of windows around the local RAW
center. Each width is max(norm(E),1)*delta/sqrt(n); a small full-vector box is not substituted
for this face sum.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
noncomputable def envelope (ν : Θ → Measure (ι → ℝ)) (U : Data → ι → ℝ)
    (E : H →L[ℝ] lp (fun _ : Data ↦ ι → ℝ) ∞)
    (n : ℕ) (θ : Θ) (h : H) (δ : ℝ) (x : Data) : ℝ :=
  ∑ j, ((ν θ).map fun s ↦ s j).real
    (Icc (localRaw U E n h x j - coeff E * δ * (Real.sqrt n)⁻¹)
      (localRaw U E n h x j + coeff E * δ * (Real.sqrt n)⁻¹))

omit [Fintype ι] in
/-- A threshold measure of total mass at most one is finite.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem finite_threshold_measure (ν : Θ → Measure (ι → ℝ))
    (hν1 : ∀ θ, ν θ univ ≤ 1) (θ : Θ) : IsFiniteMeasure (ν θ) :=
  ⟨(hν1 θ).trans_lt ENNReal.one_lt_top⟩

/-- Measurability of each admitted scalar survival composition and the subprobability mass bound
derive its proper integrability under the data probability. No measurability of every ambient
bounded profile is required.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem criterion_integrable (P : Measure Data) [IsProbabilityMeasure P]
    (ν : Θ → Measure (ι → ℝ)) (hν1 : ∀ θ, ν θ univ ≤ 1)
    (U : Data → ι → ℝ) (E : H →L[ℝ] lp (fun _ : Data ↦ ι → ℝ) ∞)
    (hm : ∀ θ h, Measurable (criterion ν U E θ h)) (θ : Θ) (h : H) :
    Integrable (criterion ν U E θ h) P := by
  let : IsFiniteMeasure (ν θ) := finite_threshold_measure ν hν1 θ
  have hmass : (ν θ).real univ ≤ 1 := by
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hν1 θ)
  apply Integrable.of_bound (hm θ h).aestronglyMeasurable 1
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs]
  change |(ν θ).real (Ici (U x + (E h) x))| ≤ 1
  rw [abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (subset_univ _)).trans hmass

/-- An actual joint density law relative to the explicit product reference gives absolutely
continuous RAW coordinate laws. This asserts no coordinate-conditioned kernel or
marginal-density positivity.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem coordinate_absoluteContinuous (P : Measure Data) [IsProbabilityMeasure P]
    (U : Data → ι → ℝ) (hU : Measurable U) (f : (ι → ℝ) → ℝ)
    (hlaw : P.map U = JointDensityThinSlabs.reference.withDensity
      (fun v ↦ ENNReal.ofReal (f v))) (j : ι) :
    P.map (fun x ↦ U x j) ≪ volume := by
  have hAC : P.map U ≪ JointDensityThinSlabs.reference := by
    rw [hlaw]
    exact withDensity_absolutelyContinuous _ _
  have hp : QuasiMeasurePreserving (Function.eval j)
      (JointDensityThinSlabs.reference (ι := ι)) (volume : Measure ℝ) :=
    Measure.quasiMeasurePreserving_eval (fun _ : ι ↦ (volume : Measure ℝ)) j
  have h := (hp.mono_left hAC).absolutelyContinuous
  rw [Measure.map_map (measurable_pi_apply j) hU] at h
  exact h

/-- The actual probability density law and a continuous nonnegative density derive proper L1
integrability over the product reference, using its nonnegative integral rather than a totalized
real integral.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem density_integrable (P : Measure Data) [IsProbabilityMeasure P]
    (U : Data → ι → ℝ) (hU : Measurable U) (f : (ι → ℝ) → ℝ)
    (hf : Continuous f) (hf0 : ∀ v, 0 ≤ f v)
    (hlaw : P.map U = JointDensityThinSlabs.reference.withDensity
      (fun v ↦ ENNReal.ofReal (f v))) :
    Integrable f (JointDensityThinSlabs.reference (ι := ι)) := by
  have hn : (∫⁻ v, ENNReal.ofReal (f v)
      ∂JointDensityThinSlabs.reference (ι := ι)) = 1 :=
    JointDensityThinSlabs.lintegral_density_eq_one hU hlaw
  have hlt : (∫⁻ v, ENNReal.ofReal (f v)
      ∂JointDensityThinSlabs.reference (ι := ι)) < ∞ := by
    rw [hn]
    exact ENNReal.one_lt_top
  exact ⟨hf.measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).2 hlt⟩

omit [MeasurableSpace Data] in
/-- Pointwise evaluation of the uniform lp perturbation has each coordinate bounded by
norm(E)*norm(h), uniformly over the data point.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem operator_coordinate_bound (E : H →L[ℝ] lp (fun _ : Data ↦ ι → ℝ) ∞)
    (h : H) (x : Data) (j : ι) : |(E h) x j| ≤ ‖E‖ * ‖h‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ j).trans
    ((lp.norm_apply_le_norm ENNReal.top_ne_zero _ x).trans (E.le_opNorm h))

omit [MeasurableSpace Data] in
/-- Differences of pointwise perturbation coordinates are bounded by max(norm(E),1)*norm(h-k),
including the zero operator.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem operator_coordinate_difference (E : H →L[ℝ] lp (fun _ : Data ↦ ι → ℝ) ∞)
    (h k : H) (x : Data) (j : ι) :
    |(E h) x j - (E k) x j| ≤ coeff E * ‖h - k‖ := by
  have he : (E (h - k)) x j = (E h) x j - (E k) x j := by
    rw [map_sub, FunLike.coe_sub]
    rfl
  rw [← he]
  exact (operator_coordinate_bound E (h - k) x j).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

omit [MeasurableSpace Data] in
/-- Linearity of E identifies the criterion at the inverse-sqrt-scaled parameter with the survival
criterion evaluated on the local RAW vector.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem criterion_scaled (ν : Θ → Measure (ι → ℝ)) (U : Data → ι → ℝ)
    (E : H →L[ℝ] lp (fun _ : Data ↦ ι → ℝ) ∞)
    (n : ℕ) (θ : Θ) (h : H) (x : Data) :
    criterion ν U E θ ((Real.sqrt n)⁻¹ • h) x =
      (ν θ).real (Ici (localRaw U E n h x)) := by
  rw [criterion, map_smul, FunLike.coe_smul]
  rfl

/-- For a fixed direction with measurable evaluation, every finite sum of marginal threshold-window
masses is properly integrable for every sample index, threshold and real radius.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem envelope_integrable (P : Measure Data) [IsProbabilityMeasure P]
    (ν : Θ → Measure (ι → ℝ)) (hν1 : ∀ θ, ν θ univ ≤ 1)
    (U : Data → ι → ℝ) (hU : Measurable U)
    (E : H →L[ℝ] lp (fun _ : Data ↦ ι → ℝ) ∞)
    (h : H) (hev : Measurable fun x ↦ (E h) x) (n : ℕ) (θ : Θ) (δ : ℝ) :
    Integrable (envelope ν U E n θ h δ) P := by
  let : IsFiniteMeasure (ν θ) := finite_threshold_measure ν hν1 θ
  have hm : Measurable (localRaw U E n h) := by
    apply measurable_pi_iff.2
    intro j
    have hj : Measurable (fun x : Data ↦ U x j + (Real.sqrt n)⁻¹ * (E h) x j) :=
      ((measurable_pi_apply j).comp hU).add
        ((measurable_const : Measurable (fun _ : Data ↦ (Real.sqrt n)⁻¹)).mul
          ((measurable_pi_apply j).comp hev))
    simpa only [localRaw, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hj
  exact integrable_finsetSum _ fun j _ ↦
    integrable_measureReal_Icc_sub_add_comp ((measurable_pi_apply j).comp hm) _

omit [MeasurableSpace Data] in
/-- The sum of coordinate marginal windows dominates the absolute survival increment between two
local directions whose parameter distance is less than delta. This is a pointwise uniform bound.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem envelope_domination (ν : Θ → Measure (ι → ℝ))
    (hν1 : ∀ θ, ν θ univ ≤ 1) (U : Data → ι → ℝ)
    (E : H →L[ℝ] lp (fun _ : Data ↦ ι → ℝ) ∞)
    (n : ℕ) (θ : Θ) (h h₀ : H) (δ : ℝ) (hd : ‖h - h₀‖ < δ) (x : Data) :
    |(ν θ).real (Ici (localRaw U E n h x)) -
      (ν θ).real (Ici (localRaw U E n h₀ x))| ≤ envelope ν U E n θ h₀ δ x := by
  let : IsFiniteMeasure (ν θ) := finite_threshold_measure ν hν1 θ
  apply abs_measureReal_Ici_pi_sub_le
  intro j
  change |U x j + (Real.sqrt n)⁻¹ * (E h) x j -
    (U x j + (Real.sqrt n)⁻¹ * (E h₀) x j)| ≤ _
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  have hL : 0 ≤ coeff E := (norm_nonneg E).trans (le_max_left _ _)
  have he := (operator_coordinate_difference E h h₀ x j).trans
    (mul_le_mul_of_nonneg_left hd.le hL)
  simpa only [mul_comm, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left he (inv_nonneg.2 (Real.sqrt_nonneg _))


end PropernessEnvelope

section EmpiricalConditions

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

variable {Data Ω H ι Θ : Type*} [MeasurableSpace Data] [MeasurableSpace Ω]
  [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
  (P : Measure Data) (μ : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  (obs : ℕ → Ω → Data) (hobs : ∀ i, Measurable (obs i))
  (hind : iIndepFun obs μ) (hid : ∀ i, IdentDistrib (obs i) (obs 0) μ μ)
  (hP : μ.map (obs 0) = P) (U : Data → ι → ℝ) (hU : Measurable U)
  (hac : ∀ j, P.map (fun x ↦ U x j) ≪ volume)
  (E : H →L[ℝ] lp (fun _ : Data ↦ ι → ℝ) ∞)
  (ν : Θ → Measure (ι → ℝ)) (hν1 : ∀ θ, ν θ univ ≤ 1)

include hU in
/-- A measurable RAW vector and a fixed direction with measurable pointwise evaluation give a
measurable local RAW vector at each sample index.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem localRaw_measurable (h : H) (hev : Measurable fun x ↦ (E h) x) (n : ℕ) :
    Measurable (localRaw U E n h) := by
  apply measurable_pi_iff.2
  intro j
  have hj : Measurable (fun x : Data ↦ U x j + (Real.sqrt n)⁻¹ * (E h) x j) :=
    ((measurable_pi_apply j).comp hU).add
      ((measurable_const : Measurable (fun _ : Data ↦ (Real.sqrt n)⁻¹)).mul
        ((measurable_pi_apply j).comp hev))
  simpa only [localRaw, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hj

omit [MeasurableSpace Data] in
/-- The coordinate deviation of a local RAW vector from its original baseline is bounded pointwise
by inverse sqrt(n)*norm(E)*norm(h), including sample index zero.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem localRaw_coordinate_deviation (h : H) (n : ℕ) (x : Data) (j : ι) :
    |localRaw U E n h x j - U x j| ≤
      (Real.sqrt n)⁻¹ * (‖E‖ * ‖h‖) := by
  change |U x j + (Real.sqrt n)⁻¹ * (E h) x j - U x j| ≤ _
  rw [add_sub_cancel_left, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left (operator_coordinate_bound E h x j)
    (inv_nonneg.2 (Real.sqrt_nonneg _))

include hobs hind hid hP hU hac hν1 in
omit [IsProbabilityMeasure P] in
/-- For the stated measurable iid sample and actual absolutely continuous RAW coordinate laws, a
fixed measurable direction gives condition (i) of Theorem 3.13.9 uniformly over the admitted
survival measures. Population centering uses the original data law.

Local ingredient for van der Vaart and Wellner (2023), Theorem 3.13.9 and Addendum 3.13.10, pp.
572–573. -/
theorem tendsto_measure_abs_empProc_direction (h : H) (hev : Measurable fun x ↦ (E h) x)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ {ω | ∃ θ, ε < |empProc P
      ((fun x ↦ (ν θ).real (Ici (localRaw U E n h x))) -
        fun x ↦ (ν θ).real (Ici (U x)))
      (fun i : Fin n ↦ obs i ω)|}) atTop (𝓝 0) := by
  let : ∀ θ, IsFiniteMeasure (ν θ) := finite_threshold_measure ν hν1
  have hac' : ∀ j, (μ.map (obs 0)).map (fun x ↦ U x j) ≪ volume := by
    simpa only [hP] using hac
  have ht : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_sqrt_nhdsGT_zero.mono_right nhdsWithin_le_nhds
  have hc : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ * (‖E‖ * ‖h‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const (‖E‖ * ‖h‖)
  have hi := tendsto_measure_sup_empProc_survival_pi_comp_sub hobs hind hid hU hac'
    (g := fun n ↦ localRaw U E n h)
    (fun n ↦ localRaw_measurable U hU E h hev n) hc
    (fun n ↦ ae_of_all _ fun x j ↦ localRaw_coordinate_deviation U E h n x j)
    ν hν1 hε
  simpa only [hP] using hi

include hobs hind hid hP hU hac hν1 in
/-- For the stated iid sample and absolutely continuous RAW coordinate laws, the empirical process
of the SUM-window envelope vanishes uniformly over threshold measures at every fixed measurable
direction and fixed radius.

Local ingredient for van der Vaart and Wellner (2023), Theorem 3.13.9 and Addendum 3.13.10, pp.
572–573. -/
theorem tendsto_measure_abs_empProc_envelope (h : H) (hev : Measurable fun x ↦ (E h) x)
    (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ {ω | ∃ θ,
      ε < |empProc P (envelope ν U E n θ h δ)
        (fun i : Fin n ↦ obs i ω)|}) atTop (𝓝 0) := by
  let : ∀ θ, IsFiniteMeasure (ν θ) := finite_threshold_measure ν hν1
  have ht : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_sqrt_nhdsGT_zero.mono_right nhdsWithin_le_nhds
  have hc : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ * (‖E‖ * ‖h‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const (‖E‖ * ‖h‖)
  have he : Tendsto (fun n : ℕ ↦ coeff E * δ * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (coeff E * δ)
  have hterm (j : ι) {x : ℝ} (hx : 0 < x) :
      Tendsto (fun n ↦ μ {ω | ∃ θ, x < |empProc P
        (fun z ↦ ((ν θ).map fun s ↦ s j).real
          (Icc (localRaw U E n h z j - coeff E * δ * (Real.sqrt n)⁻¹)
            (localRaw U E n h z j + coeff E * δ * (Real.sqrt n)⁻¹)))
        (fun i : Fin n ↦ obs i ω)|}) atTop (𝓝 0) := by
    have hac' : (μ.map (obs 0)).map (fun z ↦ U z j) ≪ volume := by
      simpa only [hP] using hac j
    have hi := tendsto_measure_sup_empProc_survival_window hobs hind hid
      ((measurable_pi_apply j).comp hU) hac'
      (U := fun n z ↦ localRaw U E n h z j)
      (fun n ↦ (measurable_pi_apply j).comp (localRaw_measurable U hU E h hev n)) hc
      (fun n ↦ ae_of_all _ fun z ↦ localRaw_coordinate_deviation U E h n z j) he
      (fun θ ↦ (ν θ).map fun s ↦ s j)
      (fun θ ↦ (map_eval_univ_le (ν θ) j).trans (hν1 θ)) hx
    simpa only [hP] using hi
  change Tendsto (fun n : ℕ ↦ μ {ω | ∃ θ, ε < |empProc P
    (fun z : Data ↦ ∑ j : ι, ((ν θ).map fun s ↦ s j).real
      (Icc (localRaw U E n h z j - coeff E * δ * (Real.sqrt n)⁻¹)
        (localRaw U E n h z j + coeff E * δ * (Real.sqrt n)⁻¹)))
    (fun i : Fin n ↦ obs i ω)|}) atTop (𝓝 0)
  exact tendsto_measure_sup_empProc_finset_sum Finset.univ
    (F := fun j n θ z ↦ ((ν θ).map fun s ↦ s j).real
      (Icc (localRaw U E n h z j - coeff E * δ * (Real.sqrt n)⁻¹)
        (localRaw U E n h z j + coeff E * δ * (Real.sqrt n)⁻¹)))
    (fun j _ n θ ↦ integrable_measureReal_Icc_sub_add_comp
      ((measurable_pi_apply j).comp (localRaw_measurable U hU E h hev n)) _)
    (fun j _ x hx ↦ hterm j hx) hε


end EmpiricalConditions

section FaceIntegration

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

variable {Data H ι Θ : Type*} [MeasurableSpace Data] [Fintype ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Proper Fubini identifies the population mean of a finite threshold measure's closed
window with the threshold integral of the actual data slab probability. Here g is a
fixed data function and the population integral uses fresh data; no stochastic
independence hypothesis is asserted.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem window_integral_eq_face_integral
    (P : Measure Data) [IsProbabilityMeasure P] (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (g : Data → ℝ) (hg : Measurable g) (w : ℝ) :
    (∫ x, ρ.real (Icc (g x - w) (g x + w)) ∂P) =
      ∫ s, P.real {x | |g x - s| ≤ w} ∂ρ := by
  let k : Data → ℝ → ℝ := fun x s ↦
    (Icc (s - w) (s + w)).indicator (1 : ℝ → ℝ) (g x)
  have hkm : Measurable (Function.uncurry k) := measurable_indicator_Icc_param hg w
  have hki : Integrable (Function.uncurry k) (P.prod ρ) :=
    Integrable.of_bound hkm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]
      simp only [Function.uncurry, k, indicator_apply]
      split_ifs <;> norm_num)
  have he (s : ℝ) : (∫ x, k x s ∂P) = P.real {x | |g x - s| ≤ w} := by
    have hset : g ⁻¹' Icc (s - w) (s + w) = {x | |g x - s| ≤ w} := by
      ext x
      simp only [mem_preimage, mem_Icc, mem_ofPred_eq, abs_le]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    change (∫ x, (g ⁻¹' Icc (s - w) (s + w)).indicator (fun _ ↦ (1 : ℝ)) x ∂P) = _
    calc
      _ = P.real (g ⁻¹' Icc (s - w) (s + w)) := by
        simpa only [smul_eq_mul, mul_one] using!
          (integral_indicator_const (μ := P) (1 : ℝ) (measurableSet_Icc.preimage hg))
      _ = _ := congrArg (fun A : Set Data ↦ P.real A) hset
  calc
    _ = ∫ x, ∫ s, k x s ∂ρ ∂P := by
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ (integral_indicator_Icc_param ρ (g x) w).symm
    _ = ∫ s, ∫ x, k x s ∂P ∂ρ := integral_integral_swap hki
    _ = _ := integral_congr_ae (ae_of_all _ he)

/-- Proper Fubini transfers a uniform scaled slab-probability bound on a closed threshold interval
to the scaled mean window mass of any subprobability threshold measure supported there. The real
scaling and nonnegative tolerance are those stated in the hypotheses.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem scaled_window_integral_le
    (P : Measure Data) [IsProbabilityMeasure P] (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : ρ univ ≤ 1) (g : Data → ℝ) (hg : Measurable g)
    (a b w r ε : ℝ) (hε : 0 ≤ ε) (hab : ρ (Icc a b)ᶜ = 0)
    (hface : ∀ s ∈ Icc a b, r * P.real {x | |g x - s| ≤ w} ≤ ε) :
    r * ∫ x, ρ.real (Icc (g x - w) (g x + w)) ∂P ≤ ε := by
  let k : Data → ℝ → ℝ := fun x s ↦
    (Icc (s - w) (s + w)).indicator (1 : ℝ → ℝ) (g x)
  have hki : Integrable (Function.uncurry k) (P.prod ρ) :=
    Integrable.of_bound (measurable_indicator_Icc_param hg w).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]
        simp only [Function.uncurry, k, indicator_apply]
        split_ifs <;> norm_num)
  have he (s : ℝ) : (∫ x, k x s ∂P) = P.real {x | |g x - s| ≤ w} := by
    have hset : g ⁻¹' Icc (s - w) (s + w) = {x | |g x - s| ≤ w} := by
      ext x
      simp only [mem_preimage, mem_Icc, mem_ofPred_eq, abs_le]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    change (∫ x, (g ⁻¹' Icc (s - w) (s + w)).indicator (fun _ ↦ (1 : ℝ)) x ∂P) = _
    calc
      _ = P.real (g ⁻¹' Icc (s - w) (s + w)) := by
        simpa only [smul_eq_mul, mul_one] using!
          (integral_indicator_const (μ := P) (1 : ℝ) (measurableSet_Icc.preimage hg))
      _ = _ := congrArg (fun A : Set Data ↦ P.real A) hset
  have hproper : Integrable (fun s ↦ r * P.real {x | |g x - s| ≤ w}) ρ := by
    have hi := (hki.integral_prod_right).const_mul r
    change Integrable (fun s : ℝ ↦ r * (∫ x : Data, k x s ∂P)) ρ at hi
    exact hi.congr (ae_of_all ρ fun s ↦ congrArg (fun z : ℝ ↦ r * z) (he s))
  have hAE : ∀ᵐ s ∂ρ, s ∈ Icc a b := by
    rw [ae_iff]
    exact hab
  have hmass : ρ.real univ ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hρ)
  calc
    _ = ∫ s, r * P.real {x | |g x - s| ≤ w} ∂ρ := by
      rw [window_integral_eq_face_integral P ρ g hg w, integral_const_mul]
    _ ≤ ∫ _s, ε ∂ρ := integral_mono_ae hproper (integrable_const _)
      (hAE.mono fun s hs ↦ hface s hs)
    _ = ε * ρ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
    _ ≤ ε := by nlinarith [measureReal_nonneg (μ := ρ) (s := univ)]

/-- The actual joint shrinking-face bound, integrated against threshold marginals and summed over
coordinates, derives condition (iii) uniformly on each compact direction carrier and over all
admitted thresholds. The width may be any null path, and threshold atoms are retained.

Local ingredient for van der Vaart and Wellner (2023), Theorem 3.13.9 and Addendum 3.13.10, pp.
572–573. -/
theorem eventually_integral_envelope_le [DecidableEq ι]
    (P : Measure Data) [IsProbabilityMeasure P]
    (U : Data → ι → ℝ) (hU : Measurable U) (f : (ι → ℝ) → ℝ)
    (hf : Continuous f) (hf0 : ∀ v, 0 ≤ f v)
    (hlaw : P.map U = JointDensityThinSlabs.reference.withDensity
      (fun v ↦ ENNReal.ofReal (f v)))
    {B : ℝ} (hUb : ∀ x j, |U x j| ≤ B)
    (E : H →L[ℝ] lp (fun _ : Data ↦ ι → ℝ) ∞)
    (ν : Θ → Measure (ι → ℝ)) (hν1 : ∀ θ, ν θ univ ≤ 1)
    (a b : ι → ℝ) (hνab : ∀ θ, ν θ (Icc a b)ᶜ = 0)
    {K : Set H} (hK : IsCompact K) (hev : ∀ h ∈ K, Measurable fun x ↦ (E h) x)
    (κ : H → Kernel (ι → ℝ) (ι → ℝ)) (hκM : ∀ h ∈ K, IsMarkovKernel (κ h))
    (hjoint : ∀ h ∈ K, P.map (fun x ↦ (U x, (E h) x)) = P.map U ⊗ₘ κ h)
    (hκ : ∀ h ∈ K, IsWeaklyContinuous (κ h))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ, ∀ h ∈ K,
      Real.sqrt n * ∫ x, envelope ν U E n θ h (δ n) x ∂P ≤ ε := by
  let : ∀ θ, IsFiniteMeasure (ν θ) := finite_threshold_measure ν hν1
  let m : ℝ := (Fintype.card ι : ℝ) + 1
  have hm : 0 < m := by dsimp [m]; positivity
  have hεm : 0 < ε / m := div_pos hε hm
  have hwidth : Tendsto (fun n ↦ coeff E * δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul (coeff E)
  have hface : ∀ j : ι, ∀ᶠ n : ℕ in atTop,
      ∀ s ∈ Icc (a j) (b j), ∀ h ∈ K,
      Real.sqrt n * P.real {x | |localRaw U E n h x j - s| ≤
        coeff E * δ n * (Real.sqrt n)⁻¹} ≤ ε / m := by
    intro j
    simpa only [localRaw, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      JointDensityThinSlabs.eventually_uniform_sqrt_mul_joint_face_le
        hU hf hf0 hlaw hUb E hK hev κ hκM hjoint hκ j (a j) (b j) hwidth (ε / m) hεm
  filter_upwards [Filter.eventually_all.2 hface] with n hn θ h hh
  have hgm : Measurable (localRaw U E n h) :=
    localRaw_measurable U hU E h (hev h hh) n
  let W : ι → Data → ℝ := fun j x ↦ ((ν θ).map fun s ↦ s j).real
    (Icc (localRaw U E n h x j - coeff E * δ n * (Real.sqrt n)⁻¹)
      (localRaw U E n h x j + coeff E * δ n * (Real.sqrt n)⁻¹))
  have hWi (j : ι) : Integrable (W j) P := by
    exact integrable_measureReal_Icc_sub_add_comp
      ((measurable_pi_apply j).comp hgm) (coeff E * δ n * (Real.sqrt n)⁻¹)
  have hsum : (∫ x : Data, ∑ j : ι, W j x ∂P) =
      ∑ j : ι, ∫ x : Data, W j x ∂P :=
    integral_finsetSum (μ := P) Finset.univ (f := W) (fun j _ ↦ hWi j)
  change Real.sqrt n * (∫ x : Data, ∑ j : ι, W j x ∂P) ≤ ε
  rw [hsum, Finset.mul_sum]
  calc
    _ ≤ ∑ _j : ι, ε / m := Finset.sum_le_sum fun j _ ↦
      scaled_window_integral_le P ((ν θ).map fun s ↦ s j)
        ((map_eval_univ_le (ν θ) j).trans (hν1 θ))
        (fun x ↦ localRaw U E n h x j) ((measurable_pi_apply j).comp hgm)
        (a j) (b j) (coeff E * δ n * (Real.sqrt n)⁻¹) (Real.sqrt n) (ε / m) hεm.le
        (map_eval_compl_Icc_eq_zero (hνab θ) j) (fun s hs ↦ hn j s hs h hh)
    _ = (Fintype.card ι : ℝ) * (ε / m) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ hm]; dsimp [m]; nlinarith


end FaceIntegration

/-- Bounded-RAW joint-density survival substitution follows from the original centered
empirical-process theorem. Finite-coordinate RAW data are ordinarily uniformly bounded;
perturbations act through a Banach parameter and pointwise-uniform continuous-linear evaluation.
Actual proper whole-conditioned kernels are weakly continuous for every carrier direction, and
the normalized parameter has a tight weak limit on an actual full-mass sigma-compact carrier.
The threshold box is coordinatewise open and every admitted scalar criterion is measurable. The
conclusion keeps the SAME iid observations and original estimates; means integrate a fresh data
point with the sample fixed. The SUM-window conditions are derived. This bounded-RAW
interpretation differs from an affine perturbation space with an unbounded baseline.

Local ingredient for van der Vaart and Wellner (2023), Theorem 3.13.9 and Addendum 3.13.10, pp.
572–573. Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem tendsto_measure_sup_empProc_survival_joint_bounded
    {Data Ω H ι Θ : Type*} [MeasurableSpace Data] [MeasurableSpace Ω]
    [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (P : Measure Data) (μ : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (obs : ℕ → Ω → Data) (hobs : ∀ i, Measurable (obs i))
    (hind : iIndepFun obs μ) (hid : ∀ i, IdentDistrib (obs i) (obs 0) μ μ)
    (hP : μ.map (obs 0) = P)
    (U : Data → ι → ℝ) (hU : Measurable U)
    (f : (ι → ℝ) → ℝ) (hf : Continuous f) (hf0 : ∀ v, 0 ≤ f v)
    (hlaw : P.map U = (JointDensityThinSlabs.reference (ι := ι)).withDensity
      (fun v ↦ ENNReal.ofReal (f v)))
    (hUb : ∃ B : ℝ, ∀ x j, |U x j| ≤ B)
    (E : H →L[ℝ] lp (fun _ : Data ↦ ι → ℝ) ∞)
    (ν : Θ → Measure (ι → ℝ)) (hν1 : ∀ θ, ν θ univ ≤ 1)
    (a b : ι → ℝ) (hνab : ∀ θ, ν θ (openThresholdBox a b)ᶜ = 0)
    (hcriterion : ∀ θ h, Measurable fun x ↦ (ν θ).real (Ici (U x + (E h) x)))
    (bh : ℕ → Ω → H) (L : Measure H) [IsProbabilityMeasure L]
    (_hTight : IsTightMeasureSet ({L} : Set (Measure H)))
    (hw : WeakConv (fun _ : ℕ ↦ μ) (fun n ω ↦ Real.sqrt n • bh n ω) atTop L)
    (H0 : Set H) (hH0 : IsSigmaCompact H0) (hLH0 : L H0ᶜ = 0)
    (hev : ∀ h ∈ H0, Measurable fun x ↦ (E h) x)
    (κ : H → Kernel (ι → ℝ) (ι → ℝ))
    (hκMarkov : ∀ h ∈ H0, IsMarkovKernel (κ h))
    (hjoint : ∀ h ∈ H0, P.map (fun x ↦ (U x, (E h) x)) = P.map U ⊗ₘ κ h)
    (hκ : ∀ h ∈ H0, ∀ v, IsWeaklyContinuousAt (κ h) v)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ {ω | ∃ θ,
      ε < |empProc P
        ((fun x ↦ (ν θ).real (Ici (U x + (E (bh n ω)) x))) -
          fun x ↦ (ν θ).real (Ici (U x)))
        (fun i : Fin n ↦ obs i ω)|}) atTop (𝓝 0) := by
  classical
  let : ∀ θ, IsFiniteMeasure (ν θ) := finite_threshold_measure ν hν1
  obtain ⟨B, hUb'⟩ := hUb
  have _hnorm : ∫⁻ v, ENNReal.ofReal (f v) ∂JointDensityThinSlabs.reference = 1 :=
    JointDensityThinSlabs.lintegral_density_eq_one hU hlaw
  have _hproperDensity := density_integrable P U hU f hf hf0 hlaw
  have hac : ∀ j, P.map (fun x ↦ U x j) ≪ volume :=
    coordinate_absoluteContinuous P U hU f hlaw
  have hνclosed : ∀ θ, ν θ (Icc a b)ᶜ = 0 := by
    intro θ
    apply measure_mono_null _ (hνab θ)
    apply Set.compl_subset_compl.mpr
    intro s hs
    exact ⟨fun j ↦ (hs j).1.le, fun j ↦ (hs j).2.le⟩
  obtain ⟨K, hK, hcover⟩ := hH0
  have hH0m : MeasurableSet H0 := by
    rw [← hcover]
    exact MeasurableSet.iUnion fun i ↦ (hK i).measurableSet
  have hfull : L (⋃ i, K i) = 1 := by
    have hmass := measure_add_measure_compl (μ := L) hH0m
    rw [hLH0, add_zero, measure_univ] at hmass
    simpa only [hcover] using hmass
  let 𝒦 : Set (Set H) := {A | IsCompact A ∧ A ⊆ H0}
  have h𝒦 : ∀ A ∈ 𝒦, IsCompact A := fun A hA ↦ hA.1
  have hcarrier : ⋃₀ 𝒦 ⊆ H0 := by
    intro h hh
    obtain ⟨A, hA, hh⟩ := Set.mem_sUnion.mp hh
    exact hA.2 hh
  have hmass : ∀ ε > 0, ∃ A ∈ 𝒦, ENNReal.ofReal (1 - ε) ≤ L A := by
    intro ε hε
    obtain ⟨M, hM⟩ := CompactCarriers.exists_finiteCompactUnion_mass L K hfull hε
    refine ⟨CompactCarriers.finiteCompactUnion K M,
      ⟨CompactCarriers.isCompact_finiteCompactUnion hK M, ?_⟩, hM⟩
    intro h hh
    obtain ⟨i, hh⟩ := Set.mem_iUnion.mp hh
    obtain ⟨hi, hh⟩ := Set.mem_iUnion.mp hh
    rw [← hcover]
    exact Set.mem_iUnion.mpr ⟨i, hh⟩
  have hfi : ∀ θ h, Integrable (criterion ν U E θ h) P :=
    criterion_integrable P ν hν1 U E hcriterion
  have hzero (θ : Θ) : criterion ν U E θ (0 : H) =
      fun x ↦ (ν θ).real (Ici (U x)) := by
    funext x
    simp only [criterion, map_zero, FunLike.coe_zero, Pi.zero_apply, add_zero]
  have hscaled (n : ℕ) (θ : Θ) (h : H) :
      criterion ν U E θ ((Real.sqrt n)⁻¹ • h) =
        fun x : Data ↦ (ν θ).real (Ici (localRaw U E n h x)) := by
    funext x
    exact criterion_scaled ν U E n θ h x
  have hliteral (θ : Θ) (h : H) : criterion ν U E θ h =
      fun x : Data ↦ (ν θ).real (Ici (U x + (E h) x)) := rfl
  have hmain := RandomEmpiricalShrinking.tendsto_measure_sup_empProc_of_weakConv_antitone
    (f := criterion ν U E) (η₀ := (0 : H)) (ηh := bh) (𝒦 := 𝒦)
    (F := envelope ν U E) P μ hfi (by simpa only [sub_zero] using hw) h𝒦 hmass
    (fun n θ h₀ hh δ h hd x ↦ by
      simpa only [zero_add, criterion_scaled] using
        envelope_domination ν hν1 U E n θ h h₀ δ hd x)
    (fun n θ h₀ hh δ ↦ envelope_integrable P ν hν1 U hU E h₀
      (hev h₀ (hcarrier hh)) n θ δ)
    (fun h₀ hh x hx ↦ by
      have hi := tendsto_measure_abs_empProc_direction (P := P) (μ := μ) (obs := obs) (hobs := hobs)
        (hind := hind) (hid := hid) (hP := hP) (U := U) (hU := hU) (hac := hac)
        (E := E) (ν := ν) (hν1 := hν1) h₀ (hev h₀ (hcarrier hh)) hx
      simpa only [zero_add, hscaled, hzero] using hi)
    (fun h₀ hh δ _hδ x hx ↦
      tendsto_measure_abs_empProc_envelope (P := P) (μ := μ) (obs := obs) (hobs := hobs)
        (hind := hind) (hid := hid) (hP := hP) (U := U) (hU := hU) (hac := hac)
        (E := E) (ν := ν) (hν1 := hν1) h₀ (hev h₀ (hcarrier hh)) δ hx)
    (fun A hA ε hε δ _hδ _hanti hlim ↦
      eventually_integral_envelope_le P U hU f hf hf0 hlaw hUb' E ν hν1 a b hνclosed hA.1
        (fun h hh ↦ hev h (hA.2 hh)) κ
        (fun h hh ↦ hκMarkov h (hA.2 hh))
        (fun h hh ↦ hjoint h (hA.2 hh))
        (fun h hh ↦ hκ h (hA.2 hh)) hlim hε) hε
  -- Population centering in hmain integrates a FRESH x while omega is held fixed.
  -- No finite-n bh lies in H0 assumption or nuisance/sample independence was used.
  simpa only [hzero, hliteral] using hmain


/-! ## An actual compact-mixture application

This constructed probability model checks the bounded-RAW positive contract; it is
not asserted to be an example printed in the book. Conditional output atoms are
present. The conditional law is defined and weakly continuous at EVERY full raw
conditioning point, including points outside the compact raw law's support.
-/

namespace CompactMixture

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open JointDensityCounterexample (phi psi phi_eq psi_eq continuous_phi continuous_psi
  phi_nonneg psi_nonneg integrable_phi integrable_psi integral_phi integral_psi
  phi_eq_zero_of_le_one phi_eq_zero_of_two_le psi_eq_zero_of_half_le)

/-- Two real coordinates with their ordinary Pi measurable and uniform-norm structures.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
abbrev Vec := Fin 2 → ℝ
/-- The measurable equivalence between two-coordinate real functions and an ordered real pair.
Reference measures are transported explicitly through this recoding.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def e : Vec ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)

/-- The equal mixture of the two translated products phi(s+2)*psi(r+1) and phi(s+1)*psi(r-1), giving
separated negative- and positive-quadrant density components.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def pairDensity (p : ℝ × ℝ) : ℝ :=
  (phi (p.1 + 2) * psi (p.2 + 1) + phi (p.1 + 1) * psi (p.2 - 1)) / 2

/-- The translated bump mixture density is nonnegative at every pair point.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem pairDensity_nonneg (p : ℝ × ℝ) : 0 ≤ pairDensity p := by
  exact div_nonneg (add_nonneg (mul_nonneg (phi_nonneg _) (psi_nonneg _))
    (mul_nonneg (phi_nonneg _) (psi_nonneg _))) (by norm_num)

/-- The translated pair mixture density is continuous.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem continuous_pairDensity : Continuous pairDensity := by
  exact (((continuous_phi.comp (continuous_fst.add_const 2)).mul
    (continuous_psi.comp (continuous_snd.add_const 1))).add
      ((continuous_phi.comp (continuous_fst.add_const 1)).mul
        (continuous_psi.comp (continuous_snd.sub continuous_const)))).div_const 2

/-- The translated bump products give proper integrability of the pair mixture density under product
Lebesgue measure.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem integrable_pairDensity : Integrable pairDensity (volume.prod volume) := by
  exact (((integrable_phi.comp_add_right 2).mul_prod
    (integrable_psi.comp_add_right 1)).add
      ((integrable_phi.comp_add_right 1).mul_prod
        (integrable_psi.comp_sub_right 1))).div_const 2

/-- The proper pair density has real integral one, derived from the two bump normalizations and
translation invariance.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem integral_pairDensity : (∫ p, pairDensity p ∂volume.prod volume) = 1 := by
  have hp₁ : (∫ p : ℝ × ℝ, phi (p.1 + 2) * psi (p.2 + 1) ∂volume.prod volume) =
      (∫ s : ℝ, phi (s + 2)) * (∫ r : ℝ, psi (r + 1)) :=
    integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun s : ℝ ↦ phi (s + 2)) (fun r : ℝ ↦ psi (r + 1))
  have hp₂ : (∫ p : ℝ × ℝ, phi (p.1 + 1) * psi (p.2 - 1) ∂volume.prod volume) =
      (∫ s : ℝ, phi (s + 1)) * (∫ r : ℝ, psi (r - 1)) :=
    integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun s : ℝ ↦ phi (s + 1)) (fun r : ℝ ↦ psi (r - 1))
  change (∫ p : ℝ × ℝ,
    (phi (p.1 + 2) * psi (p.2 + 1) + phi (p.1 + 1) * psi (p.2 - 1)) / 2
    ∂volume.prod volume) = 1
  rw [integral_div, integral_add
    ((integrable_phi.comp_add_right 2).mul_prod (integrable_psi.comp_add_right 1))
    ((integrable_phi.comp_add_right 1).mul_prod (integrable_psi.comp_sub_right 1)),
    hp₁, hp₂,
    integral_add_right_eq_self, integral_add_right_eq_self,
    integral_add_right_eq_self, integral_sub_right_eq_self, integral_phi, integral_psi]
  norm_num

/-- The nonnegative pair density has extended integral one; this supplies the probability
normalization directly.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem lintegral_pairDensity :
    (∫⁻ p, ENNReal.ofReal (pairDensity p) ∂volume.prod volume) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_pairDensity
    (ae_of_all _ pairDensity_nonneg), integral_pairDensity]
  norm_num

/-- The actual pair measure has the translated mixture density relative to product Lebesgue measure.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def pairLaw : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (pairDensity p))

/-- The constructed pair density measure is a probability measure by its derived nonnegative
integral one.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
instance isProbabilityMeasure_pairLaw : IsProbabilityMeasure pairLaw := by
  constructor
  rw [pairLaw, withDensity_apply _ MeasurableSet.univ]
  simpa only [Measure.restrict_univ] using lintegral_pairDensity

/-- The actual pair density expressed in the two-coordinate vector representation.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def vectorDensity (v : Vec) : ℝ := pairDensity (v 0, v 1)
/-- The actual vector data law is the measurable-equivalence pushforward of the proper pair mixture
law.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def vectorLaw : Measure Vec := pairLaw.map e.symm

/-- The actual pair-to-vector measurable pushforward is a probability measure.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
instance isProbabilityMeasure_vectorLaw : IsProbabilityMeasure vectorLaw := by
  unfold vectorLaw
  exact (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).2 inferInstance

/-- The actual vector density is continuous in its two coordinates.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem continuous_vectorDensity : Continuous vectorDensity :=
  continuous_pairDensity.comp ((continuous_apply 0).prodMk (continuous_apply 1))

/-- The actual vector density is nonnegative.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem vectorDensity_nonneg (v : Vec) : 0 ≤ vectorDensity v := pairDensity_nonneg _

/-- The actual vector law has the stated density over the EXPLICIT product reference, derived by
pair-to-vector measure transport.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem vectorLaw_density : vectorLaw =
    JointDensityThinSlabs.reference.withDensity (fun v ↦ ENNReal.ofReal (vectorDensity v)) := by
  have hp : (JointDensityThinSlabs.reference (ι := Fin 2)).map e = volume.prod volume :=
    (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ (volume : Measure ℝ))).map_eq
  have hi : (volume.prod volume).map e.symm = JointDensityThinSlabs.reference := by
    rw [← hp]
    exact e.map_symm_map
  rw [vectorLaw, pairLaw, JointDensityThinSlabs.map_withDensity_equiv, hi]
  rfl

/-- The vertical bump vanishes at and below its lower support endpoint -1/2.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem psi_eq_zero_of_le_neg_half {x : ℝ} (hx : x ≤ -(1 / 2)) : psi x = 0 := by
  rw [psi_eq, max_eq_right (by linarith : x + 1 / 2 ≤ 0)]
  ring

/-- The closed pair box [-2,2] times [-2,2] used as a common support bound.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
def pairBox : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2

/-- The pair mixture density vanishes pointwise outside the common closed pair box.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem pairDensity_zero_off_box (p : ℝ × ℝ) (hp : p ∉ pairBox) : pairDensity p = 0 := by
  by_cases hs₀ : -2 ≤ p.1
  · by_cases hs₁ : p.1 ≤ 2
    · by_cases hr₀ : -2 ≤ p.2
      · have hr₁ : ¬ p.2 ≤ 2 := fun h ↦ hp ⟨⟨hs₀, hs₁⟩, ⟨hr₀, h⟩⟩
        have h₁ := psi_eq_zero_of_half_le (x := p.2 + 1) (by linarith)
        have h₂ := psi_eq_zero_of_half_le (x := p.2 - 1) (by linarith)
        simp only [pairDensity, h₁, h₂, mul_zero, add_zero, zero_div]
      · have h₁ := psi_eq_zero_of_le_neg_half (x := p.2 + 1) (by linarith)
        have h₂ := psi_eq_zero_of_le_neg_half (x := p.2 - 1) (by linarith)
        simp only [pairDensity, h₁, h₂, mul_zero, add_zero, zero_div]
    · have h₁ := phi_eq_zero_of_two_le (x := p.1 + 2) (by linarith)
      have h₂ := phi_eq_zero_of_two_le (x := p.1 + 1) (by linarith)
      simp only [pairDensity, h₁, h₂, zero_mul, add_zero, zero_div]
  · have h₁ := phi_eq_zero_of_le_one (x := p.1 + 2) (by linarith)
    have h₂ := phi_eq_zero_of_le_one (x := p.1 + 1) (by linarith)
    simp only [pairDensity, h₁, h₂, zero_mul, add_zero, zero_div]

/-- The actual pair mixture law is carried by the common closed pair box on one full event.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem ae_pair_mem_box : ∀ᵐ p ∂pairLaw, p ∈ pairBox := by
  have hm : MeasurableSet pairBox := measurableSet_Icc.prod measurableSet_Icc
  have hz : pairLaw pairBoxᶜ = 0 := by
    rw [pairLaw, withDensity_apply _ hm.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem hm.compl] with p hp
    simp only [pairDensity_zero_off_box p hp, ENNReal.ofReal_zero, Pi.zero_apply]
  rw [ae_iff]
  exact hz

/-- The actual RAW data map clips both vector coordinates at radius2, so its bound holds at every
input point.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def raw (v : Vec) : Vec := JointDensityThinSlabs.clip 2 v

/-- The bounded RAW clipping map is continuous.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem continuous_raw : Continuous raw := JointDensityThinSlabs.continuous_clip 2

/-- Each coordinate of the actual RAW map has absolute value at most2 everywhere.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem raw_bounded (v : Vec) (j : Fin 2) : |raw v j| ≤ 2 :=
  JointDensityThinSlabs.abs_clip_le (by norm_num) v j

/-- The actual RAW map equals the identity vector on one event of full vector-law probability.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem ae_raw_eq_id : raw =ᵐ[vectorLaw] id := by
  have hm : MeasurableSet {v : Vec | raw v = v} :=
    measurableSet_eq_fun continuous_raw.measurable measurable_id
  change ∀ᵐ v ∂vectorLaw, raw v = v
  rw [vectorLaw, ae_map_iff e.symm.measurable.aemeasurable hm]
  filter_upwards [ae_pair_mem_box] with p hp
  apply JointDensityThinSlabs.clip_eq_self
  intro j
  fin_cases j
  · change |p.1| ≤ 2
    exact abs_le.mpr hp.1
  · change |p.2| ≤ 2
    exact abs_le.mpr hp.2

/-- Clipping preserves the ACTUAL vector data law by its full-event identity.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem raw_pushforward : vectorLaw.map raw = vectorLaw := by
  rw [Measure.map_congr ae_raw_eq_id, Measure.map_id]

/-- The ACTUAL RAW pushforward has the constructed continuous joint density over the explicit
product reference.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem raw_density_law : vectorLaw.map raw =
    JointDensityThinSlabs.reference.withDensity (fun v ↦ ENNReal.ofReal (vectorDensity v)) :=
  raw_pushforward.trans vectorLaw_density


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-- The bounded direction is (-raw(v)_1,0), a continuous function of the actual RAW data.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def direction (v : Vec) : Vec := ![-raw v 1, 0]

/-- The actual two-coordinate direction is continuous.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem continuous_direction : Continuous direction := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact ((continuous_apply 1).comp continuous_raw).neg
  · exact continuous_const

/-- The actual direction has pointwise Pi norm at most2.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem direction_norm_le (v : Vec) : ‖direction v‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).2
  intro j
  fin_cases j
  · change ‖-(raw v 1)‖ ≤ (2 : ℝ)
    simpa only [Real.norm_eq_abs, abs_neg] using raw_bounded v 1
  · change ‖(0 : ℝ)‖ ≤ (2 : ℝ)
    norm_num

/-- The bounded direction is an actual pointwise uniform lp profile, not an almost-everywhere
quotient of an unbounded RAW function.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def directionProfile : lp (fun _ : Vec ↦ Vec) ∞ :=
  ⟨direction, memℓp_infty_iff.2 ⟨2, by
    rintro _ ⟨v, rfl⟩
    exact direction_norm_le v⟩⟩

/-- A real Banach parameter acts by scalar multiplication on the one constructed bounded direction
through a continuous-linear pointwise-uniform map.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def embedding : ℝ →L[ℝ] lp (fun _ : Vec ↦ Vec) ∞ :=
  ContinuousLinearMap.toSpanSingleton ℝ directionProfile

/-- Evaluation of the constructed continuous-linear map is exactly scalar multiplication of the
actual direction.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem embedding_apply (a : ℝ) (v : Vec) : (embedding a) v = a • direction v := by
  rw [embedding, ContinuousLinearMap.toSpanSingleton_apply, FunLike.coe_smul]
  rfl

/-- For each fixed real parameter, the actual perturbation evaluated on data is continuous.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem continuous_embedding_apply (a : ℝ) : Continuous fun v : Vec ↦ (embedding a) v := by
  have he : (fun v : Vec ↦ (embedding a) v) = fun v ↦ a • direction v :=
    funext (embedding_apply a)
  rw [he]
  exact (continuous_const : Continuous (fun _ : Vec ↦ a)).smul continuous_direction

/-- The whole conditioning vector v determines the output (-a*v_1,0). The formula is defined at
every whole-vector point.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def kernelFun (a : ℝ) (v : Vec) : Vec := ![-a * v 1, 0]

/-- For each fixed scalar parameter, the whole-vector conditional output map is continuous.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem continuous_kernelFun (a : ℝ) : Continuous (kernelFun a) := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact continuous_const.mul (continuous_apply 1)
  · exact continuous_const

/-- The actual whole-conditioned kernel is the Dirac probability at (-a*v_1,0). It retains the full
conditioning vector.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def wholeKernel (a : ℝ) : Kernel Vec Vec :=
  Kernel.deterministic (kernelFun a) (continuous_kernelFun a).measurable

/-- The constructed deterministic whole-conditioned kernel is proper Markov at every conditioning
point.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem wholeKernel_markov (a : ℝ) : IsMarkovKernel (wholeKernel a) := by
  unfold wholeKernel
  infer_instance

/-- The constructed whole-conditioned Dirac kernel is globally weakly continuous for every fixed
scalar parameter.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem wholeKernel_weak (a : ℝ) : IsWeaklyContinuous (wholeKernel a) :=
  EmpiricalProcess.isWeaklyContinuous_deterministic (continuous_kernelFun a).measurable
    (continuous_kernelFun a)

/-- The actual perturbation evaluated on data factors EXACTLY through the bounded RAW vector and its
whole conditional output map.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem embedding_factors_raw (a : ℝ) (v : Vec) :
    (embedding a) v = kernelFun a (raw v) := by
  rw [embedding_apply]
  ext j
  fin_cases j
  · change a * (-raw v 1) = -a * raw v 1
    ring
  · change a * (0 : ℝ) = 0
    ring

/-- The ACTUAL joint law of RAW data and the constructed perturbation equals the RAW law composed
with the proper whole-conditioned Dirac kernel.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem joint_law (a : ℝ) :
    vectorLaw.map (fun v ↦ (raw v, (embedding a) v)) =
      vectorLaw.map raw ⊗ₘ wholeKernel a := by
  have hm : Measurable (fun v : Vec ↦ (v, kernelFun a v)) :=
    measurable_id.prodMk (continuous_kernelFun a).measurable
  have hmap : vectorLaw.map (fun v : Vec ↦ (raw v, (embedding a) v)) =
      vectorLaw.map (fun v : Vec ↦ (raw v, kernelFun a (raw v))) := by
    apply Measure.map_congr
    filter_upwards [] with v
    exact Prod.ext rfl (embedding_factors_raw a v)
  calc
    vectorLaw.map (fun v : Vec ↦ (raw v, (embedding a) v)) =
        vectorLaw.map (fun v : Vec ↦ (raw v, kernelFun a (raw v))) := hmap
    _ = (vectorLaw.map raw).map (fun v : Vec ↦ (v, kernelFun a v)) :=
      (Measure.map_map hm continuous_raw.measurable).symm
    _ = vectorLaw.map raw ⊗ₘ wholeKernel a := by
      unfold wholeKernel
      exact (Measure.compProd_deterministic (continuous_kernelFun a).measurable).symm

/-- The singleton threshold family consists of the Dirac probability at the zero vector, allowing an
atomic survival threshold.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def ν (_ : Unit) : Measure Vec := Measure.dirac 0

/-- Every fixed admitted singleton-survival composition is measurable, by continuity of this
specific RAW and perturbation map.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem criterion_measurable (θ : Unit) (a : ℝ) :
    Measurable fun v ↦ (ν θ).real (Ici (raw v + (embedding a) v)) := by
  have : IsFiniteMeasure (ν θ) := by unfold ν; infer_instance
  exact (measurable_measureReal_Ici_pi (ν θ)).comp
    (continuous_raw.add (continuous_embedding_apply a)).measurable

/-- The actual limiting direction carrier is the singleton {1}.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
def H0 : Set ℝ := {1}

/-- The singleton limiting carrier is sigma compact.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem H0_sigmaCompact : IsSigmaCompact H0 := isCompact_singleton.isSigmaCompact

/-- The constructed Dirac1 limiting law gives zero mass to the complement of the actual carrier {1}.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem dirac_H0_full : (Measure.dirac (1 : ℝ)) H0ᶜ = 0 := by
  rw [Measure.dirac_apply]
  exact Set.indicator_of_notMem (by simp [H0]) (1 : ℝ → ℝ≥0∞)

/-- The parameter estimates are the deterministic inverse-sqrt(n) scalars on the given sample space,
with the literal inverse convention at n0.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def bn {Ω : Type*} (n : ℕ) (_ω : Ω) : ℝ := (Real.sqrt n)⁻¹

/-- The constructed parameter estimate at sample index zero is exactly zero.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem bn_zero {Ω : Type*} (ω : Ω) : bn 0 ω = 0 := by simp [bn]

/-- For every n at least1, the actual normalized parameter sqrt(n)*bn is exactly1.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem normalized_bn_one {Ω : Type*} (n : ℕ) (hn : 1 ≤ n) (ω : Ω) :
    Real.sqrt n • bn n ω = (1 : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  simp only [bn, smul_eq_mul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hn'))]

/-- The ACTUAL normalized parameters converge weakly to Dirac1 on any measurable probability sample
space, by eventual equality while retaining their n0 value.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem normalized_bn_weak {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    WeakConv (fun _ : ℕ ↦ μ) (fun n ω ↦ Real.sqrt n • bn n ω) atTop
      (Measure.dirac (1 : ℝ)) := by
  have hw := weakConv_const_dirac (μ := fun _ : ℕ ↦ μ) (l := atTop) (1 : ℝ)
  intro f
  apply (hw f).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1
  funext ω
  rw [normalized_bn_one n hn ω]


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open JointDensityCounterexample (phi psi phi_eq psi_eq phi_nonneg psi_nonneg)

/-- The horizontal bump is at least3/8 on the closed inner interval [5/4,7/4].

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem phi_inner_lower {x : ℝ} (hx : x ∈ Icc (5 / 4 : ℝ) (7 / 4)) :
    (3 / 8 : ℝ) ≤ phi x := by
  rw [phi_eq, max_eq_left (by linarith [hx.1] : 0 ≤ x - 1),
    max_eq_left (by linarith [hx.2] : 0 ≤ 2 - x)]
  have h₁ : (1 / 4 : ℝ) ≤ x - 1 := by linarith [hx.1]
  have h₂ : (1 / 4 : ℝ) ≤ 2 - x := by linarith [hx.2]
  have h := mul_le_mul h₁ h₂ (by norm_num) (by linarith : 0 ≤ x - 1)
  nlinarith

/-- The vertical bump is at least3/8 on the closed inner interval [-1/4,1/4].

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem psi_inner_lower {x : ℝ} (hx : x ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) :
    (3 / 8 : ℝ) ≤ psi x := by
  rw [psi_eq, max_eq_left (by linarith [hx.1] : 0 ≤ x + 1 / 2),
    max_eq_left (by linarith [hx.2] : 0 ≤ 1 / 2 - x)]
  have h₁ : (1 / 4 : ℝ) ≤ x + 1 / 2 := by linarith [hx.1]
  have h₂ : (1 / 4 : ℝ) ≤ 1 / 2 - x := by linarith [hx.2]
  have h := mul_le_mul h₁ h₂ (by norm_num) (by linarith : 0 ≤ x + 1 / 2)
  nlinarith

/-- The closed negative-quadrant rectangle [-3/4,-1/4] times [-5/4,-3/4] lies strictly inside the
left mixture component.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def leftRectangle : Set (ℝ × ℝ) :=
  Icc (-3 / 4 : ℝ) (-1 / 4) ×ˢ Icc (-5 / 4 : ℝ) (-3 / 4)
/-- The closed positive-quadrant rectangle [1/4,3/4] times [3/4,5/4] lies strictly inside the right
mixture component.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def rightRectangle : Set (ℝ × ℝ) :=
  Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (3 / 4 : ℝ) (5 / 4)

/-- The ACTUAL pair mixture density is at least9/128 throughout the negative inner rectangle.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem left_density_lower (p : ℝ × ℝ) (hp : p ∈ leftRectangle) :
    (9 / 128 : ℝ) ≤ pairDensity p := by
  have hφ := phi_inner_lower (x := p.1 + 2) ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hψ := psi_inner_lower (x := p.2 + 1) ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have h := mul_le_mul hφ hψ (by norm_num) (phi_nonneg _)
  have hother := mul_nonneg (phi_nonneg (p.1 + 1)) (psi_nonneg (p.2 - 1))
  dsimp only [pairDensity]
  nlinarith

/-- The ACTUAL pair mixture density is at least9/128 throughout the positive inner rectangle.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem right_density_lower (p : ℝ × ℝ) (hp : p ∈ rightRectangle) :
    (9 / 128 : ℝ) ≤ pairDensity p := by
  have hφ := phi_inner_lower (x := p.1 + 1) ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hψ := psi_inner_lower (x := p.2 - 1) ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have h := mul_le_mul hφ hψ (by norm_num) (phi_nonneg _)
  have hother := mul_nonneg (phi_nonneg (p.1 + 2)) (psi_nonneg (p.2 + 1))
  dsimp only [pairDensity]
  nlinarith

/-- A measurable pair set of positive product-Lebesgue mass and a strictly positive lower density
bound has positive ACTUAL pair-law probability.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem pairLaw_pos_of_density_lower {R : Set (ℝ × ℝ)} (hR : MeasurableSet R)
    (hvol : 0 < (volume.prod volume) R) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ p ∈ R, c ≤ pairDensity p) : 0 < pairLaw R := by
  have hb : ENNReal.ofReal c * (volume.prod volume) R ≤ pairLaw R := by
    rw [pairLaw, withDensity_apply _ hR]
    calc
      _ = ∫⁻ _p, ENNReal.ofReal c ∂(volume.prod volume).restrict R := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := lintegral_mono_ae
        ((ae_restrict_mem hR).mono fun p hp ↦ ENNReal.ofReal_le_ofReal (hbound p hp))
  exact (ENNReal.mul_pos_iff.2 ⟨ENNReal.ofReal_pos.mpr hc, hvol⟩).trans_le hb

/-- The negative inner rectangle has positive ACTUAL pair-law probability.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem pairLaw_left_pos : 0 < pairLaw leftRectangle := by
  have hR : MeasurableSet leftRectangle := measurableSet_Icc.prod measurableSet_Icc
  have hvol : 0 < (volume.prod volume) leftRectangle := by
    change 0 < (volume.prod volume)
      (Icc (-3 / 4 : ℝ) (-1 / 4) ×ˢ Icc (-5 / 4 : ℝ) (-3 / 4))
    simp only [Measure.prod_prod, Real.volume_Icc]
    norm_num
  exact pairLaw_pos_of_density_lower hR hvol (by norm_num : (0 : ℝ) < 9 / 128)
    left_density_lower

/-- The positive inner rectangle has positive ACTUAL pair-law probability.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem pairLaw_right_pos : 0 < pairLaw rightRectangle := by
  have hR : MeasurableSet rightRectangle := measurableSet_Icc.prod measurableSet_Icc
  have hvol : 0 < (volume.prod volume) rightRectangle := by
    change 0 < (volume.prod volume)
      (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (3 / 4 : ℝ) (5 / 4))
    simp only [Measure.prod_prod, Real.volume_Icc]
    norm_num
  exact pairLaw_pos_of_density_lower hR hvol (by norm_num : (0 : ℝ) < 9 / 128)
    right_density_lower

/-- The ACTUAL vector-data event corresponding to the negative inner pair rectangle through the
explicit measurable recoding.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def leftEvent : Set Vec := e ⁻¹' leftRectangle
/-- The ACTUAL vector-data event corresponding to the positive inner pair rectangle through the
explicit measurable recoding.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def rightEvent : Set Vec := e ⁻¹' rightRectangle

/-- Recoding the ACTUAL vector law back to pair coordinates recovers the same proper pair mixture
law.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem vectorLaw_map_pair : vectorLaw.map e = pairLaw := e.symm.map_symm_map

/-- The negative inner-rectangle event has positive ACTUAL vector-law probability.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem leftEvent_pos : 0 < vectorLaw leftEvent := by
  change 0 < vectorLaw (e ⁻¹' leftRectangle)
  have hmap : (vectorLaw.map e) leftRectangle = pairLaw leftRectangle :=
    congrArg (fun M : Measure (ℝ × ℝ) ↦ M leftRectangle) vectorLaw_map_pair
  have he : vectorLaw (e ⁻¹' leftRectangle) = pairLaw leftRectangle :=
    (e.map_apply (μ := vectorLaw) leftRectangle).symm.trans hmap
  rw [he]
  exact pairLaw_left_pos

/-- The positive inner-rectangle event has positive ACTUAL vector-law probability.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem rightEvent_pos : 0 < vectorLaw rightEvent := by
  change 0 < vectorLaw (e ⁻¹' rightRectangle)
  have hmap : (vectorLaw.map e) rightRectangle = pairLaw rightRectangle :=
    congrArg (fun M : Measure (ℝ × ℝ) ↦ M rightRectangle) vectorLaw_map_pair
  have he : vectorLaw (e ⁻¹' rightRectangle) = pairLaw rightRectangle :=
    (e.map_apply (μ := vectorLaw) rightRectangle).symm.trans hmap
  rw [he]
  exact pairLaw_right_pos

/-- The RAW clipping map fixes every vector whose pair representation lies in the common closed
support box.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem raw_eq_of_pairBox (v : Vec) (hv : e v ∈ pairBox) : raw v = v := by
  apply JointDensityThinSlabs.clip_eq_self
  intro j
  fin_cases j
  · exact abs_le.mpr hv.1
  · exact abs_le.mpr hv.2

/-- The admitted atomic survival criterion at zero is the indicator that every coordinate of the
bounded RAW vector is nonpositive, including ties.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
noncomputable def survival0 (v : Vec) : ℝ := (ν ()).real (Ici (raw v))

/-- The admitted survival criterion equals1 at every point of the negative inner-rectangle event.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem survival0_left (v : Vec) (hv : v ∈ leftEvent) : survival0 v = 1 := by
  change v 0 ∈ Icc (-3 / 4 : ℝ) (-1 / 4) ∧
    v 1 ∈ Icc (-5 / 4 : ℝ) (-3 / 4) at hv
  have hv₀ : v 0 ≤ (0 : ℝ) := by linarith [hv.1.2]
  have hv₁ : v 1 ≤ (0 : ℝ) := by linarith [hv.2.2]
  have hb : e v ∈ pairBox := by
    change v 0 ∈ Icc (-2 : ℝ) 2 ∧ v 1 ∈ Icc (-2 : ℝ) 2
    exact ⟨⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩,
      ⟨by linarith [hv.2.1], by linarith [hv.2.2]⟩⟩
  have hvin : v ∈ Iic (0 : Vec) := by
    intro j
    fin_cases j
    · change v 0 ≤ (0 : ℝ)
      exact hv₀
    · change v 1 ≤ (0 : ℝ)
      exact hv₁
  rw [survival0, ν, measureReal_dirac_Ici_pi, raw_eq_of_pairBox v hb]
  exact Set.indicator_of_mem hvin (1 : Vec → ℝ)

/-- The admitted survival criterion equals0 at every point of the positive inner-rectangle event.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem survival0_right (v : Vec) (hv : v ∈ rightEvent) : survival0 v = 0 := by
  change v 0 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
    v 1 ∈ Icc (3 / 4 : ℝ) (5 / 4) at hv
  have hv₀ : (0 : ℝ) < v 0 := by linarith [hv.1.1]
  have hb : e v ∈ pairBox := by
    change v 0 ∈ Icc (-2 : ℝ) 2 ∧ v 1 ∈ Icc (-2 : ℝ) 2
    exact ⟨⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩,
      ⟨by linarith [hv.2.1], by linarith [hv.2.2]⟩⟩
  have hvout : v ∉ Iic (0 : Vec) := by
    intro h
    have h₀ : v 0 ≤ (0 : ℝ) := by
      simpa only [Pi.zero_apply] using h (0 : Fin 2)
    exact (not_le_of_gt hv₀) h₀
  rw [survival0, ν, measureReal_dirac_Ici_pi, raw_eq_of_pairBox v hb]
  exact Set.indicator_of_notMem hvout (1 : Vec → ℝ)

/-- The ACTUAL vector law gives positive probability to both values0 and1 of the admitted survival
criterion.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem survival0_nonconstant :
    0 < vectorLaw {v | survival0 v = 1} ∧ 0 < vectorLaw {v | survival0 v = 0} :=
  ⟨leftEvent_pos.trans_le (measure_mono fun v hv ↦ survival0_left v hv),
    rightEvent_pos.trans_le (measure_mono fun v hv ↦ survival0_right v hv)⟩

/-- The constructed direction at parameter1 is nonzero at almost every ACTUAL vector-data point,
using the proper coordinate law and the common RAW identity event.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem embedding_one_nonzero_ae : ∀ᵐ v ∂vectorLaw, (embedding 1) v ≠ 0 := by
  have hAC : vectorLaw ≪ JointDensityThinSlabs.reference := by
    rw [vectorLaw_density]
    exact withDensity_absolutelyContinuous _ _
  have hcoord := ((Measure.quasiMeasurePreserving_eval
    (fun _ : Fin 2 ↦ (volume : Measure ℝ)) 1).mono_left hAC).absolutelyContinuous
  have hz : vectorLaw {v | v 1 = 0} = 0 := by
    have hz := hcoord (by simp : (volume : Measure ℝ) {0} = 0)
    rw [Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton 0)] at hz
    exact hz
  have hne : ∀ᵐ v ∂vectorLaw, v 1 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hz
  filter_upwards [ae_raw_eq_id, hne] with v hr hv
  change raw v = v at hr
  intro h
  have he : -(v 1) = 0 := by
    simpa only [embedding_apply, one_smul, direction, Matrix.cons_val_zero, hr,
      Pi.zero_apply] using congrArg (fun w : Vec ↦ w 0) h
  exact hv (neg_eq_zero.mp he)


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-- The original centered survival empirical-process replacement holds for the constructed
compact-density model on ANY measurable iid sample of its ACTUAL vector law. The RAW clipping,
continuous joint density, pointwise-uniform perturbation, proper whole Dirac kernels, singleton
atomic threshold and actual Dirac1 parameter limit are derived from the construction. Population
means integrate a fresh data point with the SAME observations fixed.

Local compact-density application of van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578, and Theorem 3.13.9, pp. 572–573. -/
theorem compactMixture_example
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (obs : ℕ → Ω → Vec) (hobs : ∀ i, Measurable (obs i))
    (hind : iIndepFun obs μ) (hid : ∀ i, IdentDistrib (obs i) (obs 0) μ μ)
    (hP : μ.map (obs 0) = vectorLaw) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ {ω | ∃ θ : Unit,
      ε < |empProc vectorLaw
        ((fun x ↦ (ν θ).real (Ici (raw x + (embedding (bn n ω)) x))) -
          fun x ↦ (ν θ).real (Ici (raw x)))
        (fun i : Fin n ↦ obs i ω)|}) atTop (𝓝 0) := by
  let a : Vec := fun _ ↦ -1
  let b : Vec := fun _ ↦ 1
  have hν1 : ∀ θ, ν θ univ ≤ 1 := by intro θ; simp [ν]
  have hνab : ∀ θ, ν θ
      (EmpiricalProcess.RandomEmpiricalSurvivalJointBounded.openThresholdBox a b)ᶜ = 0 := by
    intro θ
    change (Measure.dirac (0 : Vec))
      (EmpiricalProcess.RandomEmpiricalSurvivalJointBounded.openThresholdBox a b)ᶜ = 0
    have hzero : (0 : Vec) ∈
        EmpiricalProcess.RandomEmpiricalSurvivalJointBounded.openThresholdBox a b := by
      intro j
      norm_num [a, b]
    rw [Measure.dirac_apply]
    exact Set.indicator_of_notMem
      (by simpa only [Set.mem_compl_iff, not_not] using hzero) (1 : Vec → ℝ≥0∞)
  have hTight : IsTightMeasureSet ({Measure.dirac (1 : ℝ)} : Set (Measure ℝ)) :=
    isTightMeasureSet_singleton
  exact RandomEmpiricalSurvivalJointBounded.tendsto_measure_sup_empProc_survival_joint_bounded
    vectorLaw μ obs hobs hind hid hP raw continuous_raw.measurable
    vectorDensity continuous_vectorDensity vectorDensity_nonneg raw_density_law
    ⟨2, raw_bounded⟩ embedding ν hν1 a b hνab criterion_measurable
    bn (Measure.dirac 1) hTight (normalized_bn_weak μ) H0 H0_sigmaCompact dirac_H0_full
    (fun h _ ↦ (continuous_embedding_apply h).measurable) wholeKernel
    (fun h _ ↦ wholeKernel_markov h) (fun h _ ↦ joint_law h)
    (fun h _ v ↦ wholeKernel_weak h v) hε



/-- The original compact-mixture empirical statistic is exactly zero at sample size zero,
with the literal zero perturbation. No finite-prefix statistic is replaced.

Local boundary identity for van der Vaart and Wellner (2023), Lemma 3.13.17, p. 577. -/
theorem empProc_example_zero (ω : ℕ → Vec) (θ : Unit) :
    empProc vectorLaw
      ((fun x ↦ (ν θ).real (Ici (raw x + (embedding (bn 0 ω)) x))) -
        fun x ↦ (ν θ).real (Ici (raw x)))
      (fun i : Fin 0 ↦ ω i) = 0 := by
  simp only [empProc, Nat.cast_zero, Real.sqrt_zero, inv_zero, zero_mul]

/-- The actual compact-mixture law and its canonical iid observations instantiate the
bounded-raw joint survival replacement theorem. Positive actual-law zero/one criterion
events and a nonzero limiting direction are derived; no probability normalization,
conditional law or empirical-limit conclusion is supplied. Population centering
integrates a fresh data point while the original sample fixes the perturbation.

Local model for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem compactMixture_canonLaw {ε : ℝ} (hε : 0 < ε) :
    (0 < vectorLaw {v | survival0 v = 1} ∧ 0 < vectorLaw {v | survival0 v = 0}) ∧
    (∀ᵐ v ∂vectorLaw, (embedding 1) v ≠ 0) ∧
    Tendsto (fun n ↦ canonLaw vectorLaw {ω | ∃ θ : Unit,
      ε < |empProc vectorLaw
        ((fun x ↦ (ν θ).real (Ici (raw x + (embedding (bn n ω)) x))) -
          fun x ↦ (ν θ).real (Ici (raw x)))
        (fun i : Fin n ↦ canonSample i ω)|}) atTop (𝓝 0) := by
  refine ⟨survival0_nonconstant, embedding_one_nonzero_ae, ?_⟩
  exact compactMixture_example (canonLaw vectorLaw) canonSample
    (fun i ↦ measurable_canonSample i) (iIndepFun_canonSample vectorLaw)
    (identDistrib_canonSample vectorLaw) (map_canonSample vectorLaw 0) hε

end CompactMixture

end EmpiricalProcess.RandomEmpiricalSurvivalJointBounded
