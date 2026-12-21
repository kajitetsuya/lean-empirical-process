/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalSmoothKendallSign
import EmpiricalProcess.Weak.Marginals
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Probability.Moments.Covariance
import EmpiricalProcess.Literature.WeightedBrownianBridge
import EmpiricalProcess.Maximal.TailBoundsPowerV
import EmpiricalProcess.Weak.UlamTight
import EmpiricalProcess.Donsker.Unions
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Statistics.DeltaMethodExamplesCov
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The original singleton smooth Kendall process

The smooth Kendall remark of van der Vaart and Wellner (2023), p. 582, applied to
the singleton sine family and the actual uniform distribution. The process below
is defined by the original same-sample empirical-CDF sum and actual population
integral. Explicit linear embedding, coordinate, norm and pushforward identities
connect it to the scalar statistic; it is not an unrelated scalar proxy.

The variance-matched MINUS Gaussian is a proper centered Gaussian law on the
actual singleton process space. The original process has Dirac-zero limit and
cannot converge to that law.

The model section uses the closed Banach space of bounded Borel raw profiles
and derives the actual empirical-CDF weak law, admissibility, entropy and
population derivative. The signed collector couples the base sine, literal
MINUS and raw CDF on ONE proper Borel law with joint Gaussian finite-dimensional
laws and actual covariances, preserving full carriers. It identifies the
printed-MINUS prediction with the actual variance-matched singleton law.
Indicator Corollary 3.13.20 and the scalar survival derivative are separate
mathematical statements.
-/

namespace EmpiricalProcess.RandomEmpirical.SmoothKendallSign

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ProbabilityTheory

/-- The actual singleton sine family in the smooth Kendall remark,
vdV--Wellner (2023), p. 582. -/
noncomputable def unitCriterion (_t : Unit) (y : ℝ) : ℝ := Real.sin y

/-- Uniform boundedness of the actual singleton criterion, as required in the
smooth model of vdV--Wellner (2023), Lemma 3.13.15, pp. 576 and 582. -/
theorem abs_unitCriterion_le (t : Unit) (y : ℝ) : |unitCriterion t y| ≤ 1 :=
  Real.abs_sin_le_one y

/-- The actual singleton family is uniformly Lipschitz, for the smooth model
of vdV--Wellner (2023), pp. 576 and 582. -/
theorem lipschitzWith_unitCriterion (t : Unit) : LipschitzWith 1 (unitCriterion t) :=
  Real.lipschitzWith_sin

/-- Continuous differentiability of the actual singleton sine criterion,
vdV--Wellner (2023), Lemma 3.13.16 and smooth remark, pp. 576 and 582. -/
theorem contDiff_unitCriterion (t : Unit) : ContDiff ℝ 1 (unitCriterion t) :=
  Real.contDiff_sin

/-- The actual derivative of the singleton criterion in the smooth p. 582 model. -/
theorem hasDerivAt_unitCriterion (t : Unit) (y : ℝ) :
    HasDerivAt (unitCriterion t) (Real.cos y) y := Real.hasDerivAt_sin y

/-- The singleton derivative is globally Lipschitz, hence satisfies a common
equicontinuity modulus stronger than pointwise C1 for pp. 576 and 582. -/
theorem lipschitzWith_unitCriterion_deriv (t : Unit) :
    LipschitzWith 1 (deriv (unitCriterion t)) := by
  have h : deriv (unitCriterion t) = Real.cos :=
    funext fun y ↦ (hasDerivAt_unitCriterion t y).deriv
  rw [h]
  exact Real.lipschitzWith_cos

/-- The actual singleton derivatives have the printed common bound one,
vdV--Wellner (2023), Lemma 3.13.16 and smooth remark, pp. 576 and 582. -/
theorem abs_unitCriterion_deriv_le (t : Unit) (y : ℝ) :
    |deriv (unitCriterion t) y| ≤ 1 := by
  rw [(hasDerivAt_unitCriterion t y).deriv]
  exact Real.abs_cos_le_one y

/-- The scalar-to-singleton RAW `ℓ∞` embedding for the actual p. 582 process.
No almost-everywhere quotient or nonseparable-profile measurability is assumed. -/
noncomputable def unitEmbed (r : ℝ) : LInf Unit :=
  ⟨fun _ : Unit ↦ r, memℓp_infty_iff.2 ⟨‖r‖, by
    rintro _ ⟨u, rfl⟩
    exact le_rfl⟩⟩

/-- Exact coordinate evaluation of the singleton embedding for the p. 582 process. -/
theorem unitEmbed_apply (r : ℝ) (t : Unit) : unitEmbed r t = r := rfl

/-- The singleton embedding preserves zero, for the original p. 582 process. -/
theorem unitEmbed_zero : unitEmbed 0 = (0 : LInf Unit) := by
  apply lp.ext
  rfl

/-- Exact RAW uniform norm of the actual singleton embedding,
vdV--Wellner (2023), smooth Kendall process, p. 582. -/
theorem norm_unitEmbed (r : ℝ) : ‖unitEmbed r‖ = |r| := by
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (abs_nonneg r)
    intro t
    rw [unitEmbed_apply, Real.norm_eq_abs]
  · simpa only [unitEmbed_apply] using abs_apply_le_norm (unitEmbed r) ()

private noncomputable def unitEmbedLinear : ℝ →ₗ[ℝ] LInf Unit where
  toFun := unitEmbed
  map_add' a b := by
    apply lp.ext
    funext t
    change a + b = a + b
    rfl
  map_smul' a b := by
    apply lp.ext
    funext t
    change a * b = a * b
    rfl

/-- The legitimate continuous LINEAR singleton embedding used to transport
the actual scalar Gaussian and original process laws, vdV--Wellner (2023), p. 582. -/
noncomputable def unitEmbedCLM : ℝ →L[ℝ] LInf Unit :=
  unitEmbedLinear.mkContinuous 1 (fun r ↦ by
    change ‖unitEmbed r‖ ≤ 1 * ‖r‖
    rw [norm_unitEmbed, one_mul, Real.norm_eq_abs])

/-- The continuous linear map is the actual coordinatewise embedding,
for the original singleton process of vdV--Wellner (2023), p. 582. -/
theorem unitEmbedCLM_apply (r : ℝ) : unitEmbedCLM r = unitEmbed r := rfl

/-- The ORIGINAL singleton smooth Kendall process: its literal same-sample
empirical-CDF average and ACTUAL population centering, vdV--Wellner (2023), p. 582. -/
noncomputable def originalUnitProcess (n : ℕ) (ω : ℕ → ℝ) : LInf Unit :=
  ⟨fun t : Unit ↦ Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, unitCriterion t (rowEmpCdf (fun j : Fin n ↦ ω j) (ω i)) -
        ∫ x, unitCriterion t (modelCdf x) ∂modelLaw),
    memℓp_infty_iff.2 ⟨‖modelStatistic n ω‖, by
      rintro _ ⟨t, rfl⟩
      change ‖modelStatistic n ω‖ ≤ ‖modelStatistic n ω‖
      exact le_rfl⟩⟩

/-- Every coordinate is the literal ORIGINAL p. 582 finite-row statistic. -/
theorem originalUnitProcess_apply (n : ℕ) (ω : ℕ → ℝ) (t : Unit) :
    originalUnitProcess n ω t = Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, unitCriterion t (rowEmpCdf (fun j : Fin n ↦ ω j) (ω i)) -
        ∫ x, unitCriterion t (modelCdf x) ∂modelLaw) := rfl

/-- Exact scalar/WHOLE-process bridge, not a scalar proxy assumption,
for the singleton smooth Kendall statistic, vdV--Wellner (2023), p. 582. -/
theorem originalUnitProcess_eq_embedCLM (n : ℕ) (ω : ℕ → ℝ) :
    originalUnitProcess n ω = unitEmbedCLM (modelStatistic n ω) := by
  apply lp.ext
  funext t
  rfl

/-- The ORIGINAL singleton process has literal zero-sample value zero,
vdV--Wellner (2023), p. 582, without division by zero or an empty empirical probability. -/
theorem originalUnitProcess_zero (ω : ℕ → ℝ) : originalUnitProcess 0 ω = 0 := by
  rw [originalUnitProcess_eq_embedCLM, modelStatistic_zero]
  exact unitEmbedCLM.map_zero

/-- Exact RAW process norm bridge for the ORIGINAL singleton statistic,
vdV--Wellner (2023), p. 582. -/
theorem norm_originalUnitProcess (n : ℕ) (ω : ℕ → ℝ) :
    ‖originalUnitProcess n ω‖ = |modelStatistic n ω| := by
  rw [originalUnitProcess_eq_embedCLM, unitEmbedCLM_apply, norm_unitEmbed]

/-- Borel measurability of the actual singleton process, derived from its finite
adaptive scalar statistic and continuous embedding. This does NOT assert Borel
measurability of the full raw empirical-CDF Banach map in the p. 582 model. -/
theorem measurable_originalUnitProcess (n : ℕ) : Measurable (originalUnitProcess n) := by
  have h : originalUnitProcess n = fun ω : ℕ → ℝ ↦ unitEmbedCLM (modelStatistic n ω) :=
    funext fun ω ↦ originalUnitProcess_eq_embedCLM n ω
  rw [h]
  exact unitEmbedCLM.continuous.measurable.comp (measurable_modelStatistic n)

/-- The ONE common sample event gives the quantitative bound in the WHOLE
singleton-process norm, vdV--Wellner (2023), p. 582. -/
theorem ae_originalUnitProcess_norm_bound :
    ∀ᵐ ω ∂canonLaw modelLaw, ∀ n : ℕ, 0 < n →
      ‖originalUnitProcess n ω‖ ≤ (Real.sqrt n)⁻¹ := by
  filter_upwards [ae_modelStatistic_bound] with ω hω
  intro n hn
  rw [norm_originalUnitProcess]
  exact hω n hn

/-- The ACTUAL weak limit of the ORIGINAL singleton process is Dirac zero,
derived by the proved continuous linear bridge from the rank/Riemann result.
This concerns the full `ℓ∞(Unit)` process of vdV--Wellner (2023), p. 582. -/
theorem weakConv_originalUnitProcess_dirac :
    WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) originalUnitProcess atTop
      (Measure.dirac (0 : LInf Unit)) := by
  have h := weakConv_modelStatistic_dirac.map unitEmbedCLM.continuous
  have hm : (Measure.dirac (0 : ℝ)).map unitEmbedCLM = Measure.dirac (0 : LInf Unit) := by
    rw [Measure.map_dirac, unitEmbedCLM.map_zero]
  rw [hm] at h
  simpa only [← originalUnitProcess_eq_embedCLM] using h

/-- The variance-matched printed-MINUS law on the ACTUAL singleton process space,
obtained from the SAME explicit scalar Gaussian by a proved linear embedding,
vdV--Wellner (2023), p. 582. -/
noncomputable def unitWrongLaw : Measure (LInf Unit) := wrongLaw.map unitEmbedCLM

/-- Properness of the actual singleton Gaussian marginal for p. 582. Its mapping
function is a genuine continuous linear map, not a nonmeasurable totalization. -/
instance isProbabilityMeasure_unitWrongLaw : IsProbabilityMeasure unitWrongLaw := by
  refine ⟨?_⟩
  change (wrongLaw.map unitEmbedCLM) Set.univ = 1
  rw [Measure.map_apply unitEmbedCLM.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- The actual singleton wrong law is Gaussian by the SAME continuous linear
pushforward, vdV--Wellner (2023), p. 582. -/
instance isGaussian_unitWrongLaw : IsGaussian unitWrongLaw := by
  change IsGaussian (wrongLaw.map unitEmbedCLM)
  infer_instance

/-- Exact evaluation-pushforward identity: the singleton wrong law's coordinate
is THAT same scalar variance-matched Gaussian, vdV--Wellner (2023), p. 582. -/
theorem unitWrongLaw_map_eval :
    unitWrongLaw.map (fun z : LInf Unit ↦ z ()) = wrongLaw := by
  rw [unitWrongLaw, Measure.map_map (continuous_apply_linf ()).measurable
    unitEmbedCLM.continuous.measurable]
  have h : (fun z : LInf Unit ↦ z ()) ∘ unitEmbedCLM = (id : ℝ → ℝ) := by
    funext r
    exact unitEmbed_apply r ()
  rw [h, Measure.map_id]

/-- Every actual singleton Gaussian coordinate is centered; the law is not an
independently selected process witness, vdV--Wellner (2023), p. 582. -/
theorem integral_unitWrongLaw_eval (t : Unit) :
    (∫ z : LInf Unit, z t ∂unitWrongLaw) = 0 := by
  rw [unitWrongLaw, integral_map unitEmbedCLM.continuous.measurable.aemeasurable
    (continuous_apply_linf t).aestronglyMeasurable]
  change (∫ r : ℝ, r ∂wrongLaw) = 0
  exact integral_wrongLaw_id

/-- ALL singleton Gaussian coordinate covariances equal the ACTUAL proper
MINUS-influence variance, vdV--Wellner (2023), p. 582. -/
theorem covariance_unitWrongLaw (s t : Unit) :
    cov[fun z : LInf Unit ↦ z s, fun z : LInf Unit ↦ z t; unitWrongLaw] =
      Var[minusInfluence; modelLaw] := by
  rw [unitWrongLaw, covariance_map (continuous_apply_linf s).aestronglyMeasurable
    (continuous_apply_linf t).aestronglyMeasurable
    unitEmbedCLM.continuous.measurable.aemeasurable]
  have hs : (fun z : LInf Unit ↦ z s) ∘ unitEmbedCLM = (id : ℝ → ℝ) := by
    funext r
    exact unitEmbed_apply r s
  rw [hs, covariance_self measurable_id.aemeasurable, variance_wrongLaw_id]

/-- The ORIGINAL singleton process cannot converge to the actual printed-MINUS
Gaussian law. Evaluation would give the already excluded scalar convergence.
This process fact for vdV--Wellner (2023), p. 582, is not by itself a discharge
of every smooth15/16 Banach/raw empirical-CDF model condition. -/
theorem not_weakConv_originalUnitProcess_unitWrongLaw :
    ¬WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) originalUnitProcess atTop unitWrongLaw := by
  intro h
  have hm := h.map (continuous_apply_linf ())
  rw [unitWrongLaw_map_eval] at hm
  have he : (fun n ω ↦ originalUnitProcess n ω ()) = modelStatistic := by
    funext n ω
    rw [originalUnitProcess_eq_embedCLM]
    exact unitEmbed_apply (modelStatistic n ω) ()
  rw [he] at hm
  exact not_weakConv_modelStatistic_wrongLaw hm

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ProbabilityTheory

/-- The legitimate raw supnorm Banach parameter space for the actual smooth
uniform/sine model, vdV--Wellner (2023), Lemmas 3.13.15--3.13.16, pp. 576--577. -/
abbrev ModelProfile := BoundedMeasurable ℝ

/-- Completeness is derived from the existing CLOSED bounded-measurable raw
submodule, not assumed in the p. 576 smooth model.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
instance completeSpace_ModelProfile : CompleteSpace ModelProfile :=
  (isClosed_boundedMeasurableSubmodule (α := ℝ)).completeSpace_coe

/-- EVERY admitted raw profile is scalar-measurable. This is the actual
admissible-family condition of the p. 576 smooth model, not an allambient claim.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem measurable_modelProfile (h : ModelProfile) :
    Measurable (boundedMeasurableEval ℝ h) := measurable_boundedMeasurableEval h

/-- Pointwise evaluation is bounded in the TRUE raw sup norm, for the
Banach model of vdV--Wellner (2023), pp. 576--577. -/
theorem abs_modelProfile_apply_le (h : ModelProfile) (x : ℝ) :
    |boundedMeasurableEval ℝ h x| ≤ ‖h‖ :=
  (isBoundedEval_boundedMeasurableEval modelLaw).abs_le h x

/-- The actual singleton criterion is scalar-measurable for ALL admissible
profiles, vdV--Wellner (2023), Lemma 3.13.15, p. 576. -/
theorem measurable_unitCriterion_modelProfile (t : Unit) (h : ModelProfile) :
    Measurable (fun x : ℝ ↦ unitCriterion t (boundedMeasurableEval ℝ h x)) :=
  Real.measurable_sin.comp (measurable_modelProfile h)

/-- Suitable measurability for the actual finite criterion index and data,
for EVERY admitted nuisance profile. No joint variable over all profiles is
asserted, vdV--Wellner (2023), p. 576. -/
theorem measurable_unitCriterion_modelProfile_pair (h : ModelProfile) :
    Measurable (fun p : Unit × ℝ ↦ unitCriterion p.1 (boundedMeasurableEval ℝ h p.2)) :=
  Real.measurable_sin.comp ((measurable_modelProfile h).comp measurable_snd)

/-- The original actual criterion class at an admitted nuisance profile,
vdV--Wellner (2023), p. 576. -/
noncomputable def modelAdmittedClass (h : ModelProfile) : Set (ℝ → ℝ) :=
  range (fun t : Unit ↦ fun x : ℝ ↦ unitCriterion t (boundedMeasurableEval ℝ h x))

/-- ALL admitted original criterion classes are pointwise measurable; finite
indexing supplies the actual countable subclass, vdV--Wellner (2023), p. 576. -/
theorem isPointwiseMeasurable_modelAdmittedClass (h : ModelProfile) :
    IsPointwiseMeasurable (modelAdmittedClass h) := by
  refine ⟨?_, modelAdmittedClass h, subset_rfl, (finite_range _).countable, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact measurable_unitCriterion_modelProfile t h
  · intro f hf
    exact ⟨fun _ ↦ f, fun _ ↦ hf, fun _ ↦ tendsto_const_nhds⟩

/-- Proper square integrability for ALL actual admitted criteria in the
uniform/sine model, vdV--Wellner (2023), p. 576. -/
theorem memLp_unitCriterion_modelProfile (t : Unit) (h : ModelProfile) :
    MemLp (fun x : ℝ ↦ unitCriterion t (boundedMeasurableEval ℝ h x)) 2 modelLaw := by
  apply MemLp.of_bound (f := fun x : ℝ ↦ unitCriterion t (boundedMeasurableEval ℝ h x))
    (measurable_unitCriterion_modelProfile t h).aestronglyMeasurable 1
  exact Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs] using abs_unitCriterion_le t (boundedMeasurableEval ℝ h x)

/-- Global raw boundedness of the actual CDF, vdV--Wellner (2023), pp. 576 and 582. -/
theorem abs_modelCdf_le_one (x : ℝ) : |modelCdf x| ≤ 1 := by
  rw [abs_of_nonneg (modelCdf_mem_Icc x).1]
  exact (modelCdf_mem_Icc x).2

/-- Global raw boundedness of the actual CLOSED empirical CDF for ALL n,
including zero, vdV--Wellner (2023), p. 582. -/
theorem abs_empiricalCDF_le_one (n : ℕ) (ω : ℕ → ℝ) (x : ℝ) :
    |empiricalCDF n ω x| ≤ 1 := by
  rw [abs_of_nonneg (empiricalCDF_mem_Icc n ω x).1]
  exact (empiricalCDF_mem_Icc n ω x).2

/-- The actual GLOBAL baseline CDF as a bounded Borel raw Banach profile,
vdV--Wellner (2023), Lemma 3.13.15 and smooth remark, pp. 576 and 582. -/
noncomputable def modelBaselineProfile : ModelProfile :=
  ⟨linfOfFun modelCdf, by
    change Measurable (⇑(linfOfFun modelCdf) : ℝ → ℝ)
    have h : (⇑(linfOfFun modelCdf) : ℝ → ℝ) = modelCdf :=
      funext fun x ↦ linfOfFun_apply (M := 1) abs_modelCdf_le_one x
    rw [h]
    exact continuous_modelCdf.measurable⟩

/-- Exact pointwise baseline identity, with no almost-everywhere quotient,
for the raw p. 576 model.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem modelBaselineProfile_apply (x : ℝ) :
    boundedMeasurableEval ℝ modelBaselineProfile x = modelCdf x := by
  exact linfOfFun_apply (M := 1) abs_modelCdf_le_one x

/-- The actual finite-row empirical CDF as an admitted bounded Borel profile.
This asserts scalar measurability in x, not Borel measurability of the map into
the nonseparable Banach space, vdV--Wellner (2023), pp. 576 and 582. -/
noncomputable def modelEmpiricalProfile (n : ℕ) (ω : ℕ → ℝ) : ModelProfile :=
  ⟨linfOfFun (empiricalCDF n ω), by
    change Measurable (⇑(linfOfFun (empiricalCDF n ω)) : ℝ → ℝ)
    have h : (⇑(linfOfFun (empiricalCDF n ω)) : ℝ → ℝ) = empiricalCDF n ω :=
      funext fun x ↦ linfOfFun_apply (M := 1) (abs_empiricalCDF_le_one n ω) x
    rw [h]
    exact measurable_empiricalCDF n ω⟩

/-- Exact empirical profile identity for ALL n and samples, including n0,
vdV--Wellner (2023), p. 582. -/
theorem modelEmpiricalProfile_apply (n : ℕ) (ω : ℕ → ℝ) (x : ℝ) :
    boundedMeasurableEval ℝ (modelEmpiricalProfile n ω) x = empiricalCDF n ω x := by
  exact linfOfFun_apply (M := 1) (abs_empiricalCDF_le_one n ω) x

/-- The existing public empirical CDF is the SAME original CLOSED finite-row
CDF used in the p. 582 statistic, for ALL n including the empty row.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem empiricalCDF_eq_rowEmpCdf (n : ℕ) (ω : ℕ → ℝ) (x : ℝ) :
    empiricalCDF n ω x = rowEmpCdf (fun i : Fin n ↦ ω i) x := by
  classical
  simp only [empiricalCDF, rowEmpCdf, Set.indicator_apply, mem_Iic]

/-- The ACTUAL normalized raw nuisance map in the Banach space of bounded
Borel profiles, vdV--Wellner (2023), Lemma 3.13.15, p. 576. -/
noncomputable def modelNormalizedProfile (n : ℕ) (ω : ℕ → ℝ) : ModelProfile :=
  Real.sqrt n • (modelEmpiricalProfile n ω - modelBaselineProfile)

/-- Exact raw pointwise normalization, for ALL samples and ALL n. No finite-n
carrier or Borel measurability of the Banach-valued map is imposed, p. 576.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem modelNormalizedProfile_apply (n : ℕ) (ω : ℕ → ℝ) (x : ℝ) :
    boundedMeasurableEval ℝ (modelNormalizedProfile n ω) x =
      Real.sqrt n * (rowEmpCdf (fun i : Fin n ↦ ω i) x - modelCdf x) := by
  simp only [modelNormalizedProfile, map_smul, Pi.smul_apply,
    map_sub, Pi.sub_apply, modelEmpiricalProfile_apply, modelBaselineProfile_apply,
    empiricalCDF_eq_rowEmpCdf, smul_eq_mul]

/-- Literal n0 normalization of the actual raw nuisance, vdV--Wellner (2023), p. 576. -/
theorem modelNormalizedProfile_zero (ω : ℕ → ℝ) : modelNormalizedProfile 0 ω = 0 := by
  simp only [modelNormalizedProfile, Nat.cast_zero, Real.sqrt_zero, zero_smul]

/-- The unweighted half-line class is ACTUALLY Donsker under the proper uniform
law; none of the p. 576 empirical-CDF weak law is supplied as a premise.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem isDonsker_modelWeightedClass :
    IsDonsker modelLaw (weightedIndicatorClass (fun _ : ℝ ↦ (1 : ℝ))) := by
  apply isDonsker_weightedIndicatorClass_of_integrable_sq modelLaw continuous_const
    (fun _ ↦ zero_le_one) (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl)
  simpa only [one_pow] using (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ ↦ (1 : ℝ)) modelLaw)

/-- The actual raw normalization equals the existing weighted empirical process
with weight ONE, pointwise as a Banach value for ALL n. This removes its fallback
branch using a DERIVED Donsker bound, vdV--Wellner (2023), pp. 576 and 582. -/
theorem modelNormalizedProfile_eq_weightedEmpProc (n : ℕ) (ω : ℕ → ℝ) :
    modelNormalizedProfile n ω = weightedEmpProc modelLaw (fun _ : ℝ ↦ 1) n ω := by
  apply Subtype.ext
  apply lp.ext
  funext x
  change boundedMeasurableEval ℝ (modelNormalizedProfile n ω) x =
    boundedMeasurableEval ℝ (weightedEmpProc modelLaw (fun _ : ℝ ↦ 1) n ω) x
  rw [modelNormalizedProfile_apply,
    weightedEmpProc_apply modelLaw measurable_const isDonsker_modelWeightedClass.1]
  simp only [weightedEmpProcFun, one_mul, empiricalCDF_eq_rowEmpCdf, modelCdf]

/-- Actual proper integrability of the derivative weight for the p. 576
population map. This is a scalar integrand, not a dual-operator-valued field.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem integrable_modelCos : Integrable (fun x : ℝ ↦ Real.cos (modelCdf x)) modelLaw := by
  apply Integrable.of_bound (f := fun x : ℝ ↦ Real.cos (modelCdf x))
    (Real.measurable_cos.comp continuous_modelCdf.measurable).aestronglyMeasurable 1
  exact Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (modelCdf x)

/-- The legitimate actual population derivative CLM for the smooth singleton
model, vdV--Wellner (2023), Lemma 3.13.16, p. 576. It is built from scalar
integrals and norm bounds, without a Bochner integral of dual evaluations. -/
noncomputable def modelPopulationDerivative : ModelProfile →L[ℝ] ℝ :=
  weightedIntegralOf (isBoundedEval_boundedMeasurableEval modelLaw) integrable_modelCos

/-- The population derivative is the literal scalar integral of cos(F) times
the raw direction, for ALL admitted profiles, vdV--Wellner (2023), p. 576. -/
theorem modelPopulationDerivative_apply (h : ModelProfile) :
    modelPopulationDerivative h =
      ∫ x, Real.cos (modelCdf x) * boundedMeasurableEval ℝ h x ∂modelLaw := rfl

/-- The actual admitted raw domain contains ALL bounded Borel profiles and no
unmeasurable ambient profiles, vdV--Wellner (2023), Lemma 3.13.15, p. 576. -/
noncomputable def modelProfileDomain : Set (ℝ → ℝ) := range (boundedMeasurableEval ℝ)

/-- The ACTUAL baseline belongs to the admitted domain; the p. 576 derivative
statement is not made vacuous by an empty model.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem modelCdf_mem_modelProfileDomain : modelCdf ∈ modelProfileDomain := by
  refine ⟨modelBaselineProfile, ?_⟩
  funext x
  exact modelBaselineProfile_apply x

/-- EVERY actual empirical CDF belongs to the admitted model, including n0,
vdV--Wellner (2023), pp. 576 and 582. -/
theorem empiricalCDF_mem_modelProfileDomain (n : ℕ) (ω : ℕ → ℝ) :
    empiricalCDF n ω ∈ modelProfileDomain := by
  refine ⟨modelEmpiricalProfile n ω, ?_⟩
  funext x
  exact modelEmpiricalProfile_apply n ω x

/-- ALL bounded measurable Banach perturbations of the actual baseline remain
admitted, so the p. 576 directional limits have genuine model sequences.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem modelCdf_add_smul_mem_modelProfileDomain (t : ℝ) (h : ModelProfile) :
    modelCdf + t • boundedMeasurableEval ℝ h ∈ modelProfileDomain := by
  refine ⟨modelBaselineProfile + t • h, ?_⟩
  funext x
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    modelBaselineProfile_apply]

/-- The actual population map for the singleton sine family, p. 576.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
noncomputable def modelPopulationFunctional (η : ℝ → ℝ) : ℝ :=
  ∫ x, Real.sin (η x) ∂modelLaw

/-- Actual two-sided linear Hadamard limits in the TRUE uniform-norm Banach
directions, the uniform-norm form noted on p. 577 after Lemma 3.13.16. No
derivative or drift outcome is assumed in the actual uniform/sine model.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem quasiHadamard_modelPopulationFunctional :
    QuasiHadamardDiff modelPopulationFunctional modelProfileDomain modelCdf
      (boundedMeasurableEval ℝ) (Set.univ : Set ModelProfile) modelPopulationDerivative := by
  have h := quasiHadamardDiff_distortionFunctional_eval
    (ν := modelLaw) (E₀ := ModelProfile) (e := boundedMeasurableEval ℝ)
    (g := Real.sin) (K := 1) (w := fun _ : ℝ ↦ 1) (F := modelCdf)
    (b := fun _ : ℝ ↦ 0) (d := fun x : ℝ ↦ Real.cos (modelCdf x))
    (isBoundedEval_boundedMeasurableEval modelLaw) Real.lipschitzWith_sin
    (integrable_const (1 : ℝ)) continuous_modelCdf.measurable.aestronglyMeasurable
    (by simpa only [sub_zero] using memLp_modelSine.integrable one_le_two)
    (Eventually.of_forall fun x ↦ Real.hasDerivAt_sin (modelCdf x))
    modelProfileDomain (Set.univ : Set ModelProfile)
  have hφ : distortionFunctional modelLaw Real.sin (fun _ : ℝ ↦ 0) =
      modelPopulationFunctional := by
    funext η
    simp only [distortionFunctional, modelPopulationFunctional, sub_zero]
  have hι : weightedEmbedOf (fun _ : ℝ ↦ 1) (boundedMeasurableEval ℝ) =
      boundedMeasurableEval ℝ := by
    apply LinearMap.ext
    intro h
    funext x
    simp only [weightedEmbedOf_apply, one_mul]
  have hL : (fun h : ModelProfile ↦ ∫ x, Real.cos (modelCdf x) *
      (1 * boundedMeasurableEval ℝ h x) ∂modelLaw) =
      (fun h : ModelProfile ↦ modelPopulationDerivative h) := by
    funext h
    rw [modelPopulationDerivative_apply]
    simp only [one_mul]
  rwa [hφ, hι, hL] at h

/-- The actual population map into the WHOLE singleton process space,
vdV--Wellner (2023), Lemma 3.13.16, pp. 576--577. -/
noncomputable def modelPopulationUnit (η : ℝ → ℝ) : LInf Unit :=
  unitEmbedCLM (modelPopulationFunctional η)

/-- The actual whole-process population derivative CLM, p. 576.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
noncomputable def modelPopulationUnitDerivative : ModelProfile →L[ℝ] LInf Unit :=
  unitEmbedCLM.comp modelPopulationDerivative

/-- The FULL singleton population map has the actual two-sided uniform-norm
Hadamard derivative, not just a scalar proxy, vdV--Wellner (2023), pp. 576--577. -/
theorem quasiHadamard_modelPopulationUnit :
    QuasiHadamardDiff modelPopulationUnit modelProfileDomain modelCdf
      (boundedMeasurableEval ℝ) (Set.univ : Set ModelProfile) modelPopulationUnitDerivative := by
  have houter : HadamardDiff (unitEmbedCLM : ℝ → LInf Unit) Set.univ
      (modelPopulationFunctional modelCdf)
      ((modelPopulationDerivative : ModelProfile → ℝ) '' (Set.univ : Set ModelProfile))
      unitEmbedCLM :=
    HasFDerivWithinAt.hadamardDiff unitEmbedCLM.hasFDerivAt.hasFDerivWithinAt _
  have h := QuasiHadamardDiff.comp houter quasiHadamard_modelPopulationFunctional
    (fun _ _ ↦ mem_univ _)
  have hφ : (unitEmbedCLM : ℝ → LInf Unit) ∘ modelPopulationFunctional =
      modelPopulationUnit := by
    funext η
    rfl
  rw [hφ] at h
  have hder : (fun y : ModelProfile ↦ modelPopulationUnitDerivative y) =
      (fun y : ModelProfile ↦ unitEmbedCLM (modelPopulationDerivative y)) := by
    funext y
    rfl
  change QuasiHadamardDiff modelPopulationUnit modelProfileDomain modelCdf
    (boundedMeasurableEval ℝ) (Set.univ : Set ModelProfile)
      (fun y : ModelProfile ↦ modelPopulationUnitDerivative y)
  rw [hder]
  simpa only [Function.comp_def] using h

/-- Restrictions of the actual Unit criterion family form a singleton on
EVERY compact domain (indeed every domain), vdV--Wellner (2023), p. 576. -/
noncomputable def unitRestrictionClass (K : Set ℝ) : Set (K → ℝ) :=
  range (fun t : Unit ↦ fun x : K ↦ unitCriterion t x)

/-- Exact restriction-family identity, with no nonempty-domain assumption,
for the native entropy in the smooth p. 576 model.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem unitRestrictionClass_eq_singleton (K : Set ℝ) :
    unitRestrictionClass K = {fun x : K ↦ Real.sin x} := by
  ext f
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro hf
    have he : f = fun x : K ↦ Real.sin x := by simpa only [mem_singleton_iff] using hf
    subst f
    exact ⟨(), rfl⟩

/-- Native normalized packing entropy is bounded by the singleton entropy,
with actual constant envelope ONE. This is not an external-cover equality or
a zero-normalizer shortcut, vdV--Wellner (2023), Lemma 3.13.15, p. 576. -/
theorem uniformEntropyIntegral_unitRestriction_le (K : Set ℝ) :
    uniformEntropyIntegral (unitRestrictionClass K) (fun _ : K ↦ (1 : ℝ)) 1 ≤
      youngInv (psiExp 2) 1 := by
  rw [unitRestrictionClass_eq_singleton]
  refine iSup_le fun n ↦ iSup_le fun y ↦ iSup_le fun _hn ↦ ?_
  unfold sampleEntropyIntegral
  calc
    _ ≤ ∫⁻ _u in Ioc (0 : ℝ) 1, youngInv (psiExp 2) 1 := by
      refine lintegral_mono fun u ↦ youngInv_mono _ ?_
      have hp : lpPackingNumber 2 (empiricalMeasure y)
          ((u * (eLpNorm (fun _ : K ↦ (1 : ℝ)) 2 (empiricalMeasure y)).toReal).toNNReal :
            ℝ≥0∞) ({fun x : K ↦ Real.sin x} : Set (K → ℝ)) ≤ 1 :=
        SamplingWithoutReplacement.lpPackingNumber_singleton_le_one _ _ _ _
      exact_mod_cast hp
    _ = youngInv (psiExp 2) 1 := by simp

/-- Finite native entropy on EVERY compact restriction, with the true envelope,
for the actual singleton model, vdV--Wellner (2023), p. 576. -/
theorem uniformEntropyIntegral_unitRestriction_ne_top (K : Set ℝ) :
    uniformEntropyIntegral (unitRestrictionClass K) (fun _ : K ↦ (1 : ℝ)) 1 ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (uniformEntropyIntegral_unitRestriction_le K)
  rw [youngInv_psiExp (by norm_num : 1 ≤ (2 : ℝ)) ENNReal.one_ne_top]
  exact ENNReal.ofReal_ne_top

/-- The actual base sine class is L2-Donsker, with properness already proved,
for the smooth p. 576 model; no base empirical-process limit is supplied.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem isDonskerL2_modelBaseClass :
    IsDonskerL2 modelLaw ({fun x : ℝ ↦ Real.sin (modelCdf x)} : Set (ℝ → ℝ)) := by
  apply isDonskerL2_of_finite (finite_singleton _)
  intro f hf
  rw [mem_singleton_iff] at hf
  subst f
  exact memLp_modelSine

/-- The covariance of the actual normalized RAW CDF in the uniform model,
vdV--Wellner (2023), smooth Kendall discussion, pp. 581--582. -/
noncomputable def modelCDFBridgeCov (s t : ℝ) : ℝ :=
  modelCdf (min s t) - modelCdf s * modelCdf t

/-- Exact unweighted covariance transport; no Gaussian law is selected here,
for the actual p. 576 raw CDF model.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem weightedBridgeCov_one_eq_modelCDFBridgeCov :
    weightedBridgeCov modelLaw (fun _ : ℝ ↦ 1) = modelCDFBridgeCov := by
  funext s t
  rw [weightedBridgeCov]
  simp only [one_mul]
  change cdfBridgeCov (cdf modelLaw) s t =
    cdf modelLaw (min s t) - cdf modelLaw s * cdf modelLaw t
  exact (sub_mul_eq_cdfBridgeCov (cdf modelLaw) s t).symm

/-- ONE actual proper Borel law supplies the Banach RAW CDF weak law, ALL joint
Gaussian coordinate laws/covariances, tightness and a full sigma-compact carrier.
It is constructed from the actual class, not given as a model premise. The
Banach-valued empirical map need not be Borel measurable, pp. 576 and 581--582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem exists_modelRawCDFLaw :
    ∃ W : Measure ModelProfile, IsProbabilityMeasure W ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set ModelProfile, IsCompact K ∧ W Kᶜ ≤ ENNReal.ofReal ε) ∧
      IsCenteredGaussianProcess
        (fun t (h : ModelProfile) ↦ boundedMeasurableEval ℝ h t) modelCDFBridgeCov W ∧
      WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) modelNormalizedProfile atTop W ∧
      WeakConv (fun _ : ℕ ↦ canonLaw modelLaw)
        (fun n ω ↦ (modelNormalizedProfile n ω : LInf ℝ)) atTop (W.map Subtype.val) ∧
      (∃ H0 : Set ModelProfile, IsSigmaCompact H0 ∧ MeasurableSet H0 ∧
        TopologicalSpace.IsSeparable H0 ∧ W H0ᶜ = 0 ∧ W H0 = 1) ∧
      ∀ L : Measure ModelProfile, IsProbabilityMeasure L →
        WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) modelNormalizedProfile atTop L → L = W := by
  obtain ⟨W, hW, hWt, hG, hweak, huniq⟩ :=
    exists_weakConv_weightedEmpProc_weightedBridge modelLaw
      (φ := fun _ : ℝ ↦ 1) measurable_const isDonsker_modelWeightedClass
  let : IsProbabilityMeasure W := hW
  rw [weightedBridgeCov_one_eq_modelCDFBridgeCov] at hG
  have he : modelNormalizedProfile = weightedEmpProc modelLaw (fun _ : ℝ ↦ 1) := by
    funext n ω
    exact modelNormalizedProfile_eq_weightedEmpProc n ω
  rw [← he] at hweak
  have hambient := hweak.map (continuous_subtypeVal :
    Continuous (Subtype.val : ModelProfile → LInf ℝ))
  have hT : IsTightMeasureSet ({W} : Set (Measure ModelProfile)) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨r, _hr, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    obtain ⟨K, hK, hWK⟩ := hWt r (ENNReal.ofReal_pos.1 hr0)
    refine ⟨K, hK, ?_⟩
    rintro μ rfl
    exact hWK.trans hrε.le
  obtain ⟨H0, hHσ, hHs, hHc⟩ :=
    exists_isSeparable_measure_compl_eq_zero_of_isTightMeasureSet hT
  have hHm : MeasurableSet H0 := by
    obtain ⟨K, hK, rfl⟩ := hHσ
    exact MeasurableSet.iUnion fun n ↦ (hK n).isClosed.measurableSet
  have hH1 : W H0 = 1 := by
    calc
      W H0 = W H0ᶜᶜ := by rw [compl_compl]
      _ = W univ - W H0ᶜ := measure_compl hHm.compl (measure_ne_top _ _)
      _ = 1 := by rw [measure_univ, hHc, tsub_zero]
  refine ⟨W, hW, hWt, hG, hweak, hambient,
    ⟨H0, hHσ, hHm, hHs, hHc, hH1⟩, ?_⟩
  intro L hL hLweak
  rw [he] at hLweak
  exact huniq L hL hLweak

/-- ONE actual empirical class contains both sine and literal MINUS influences
and the full half-line process. It couples the actual p. 582 model fields.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
noncomputable def modelJointClass : Set (ℝ → ℝ) :=
  ({fun x : ℝ ↦ Real.sin (modelCdf x), minusInfluence} : Set (ℝ → ℝ)) ∪
    weightedIndicatorClass (fun _ : ℝ ↦ 1)

/-- The actual base-sine coordinate in the SAME joint p. 582 class.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
noncomputable def modelJointSinIndex : modelJointClass :=
  ⟨fun x : ℝ ↦ Real.sin (modelCdf x), Or.inl (by simp)⟩

/-- The actual literal-MINUS coordinate in the SAME joint p. 582 class.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
noncomputable def modelJointMinusIndex : modelJointClass :=
  ⟨minusInfluence, Or.inl (by simp)⟩

/-- The actual centered half-line coordinate for the raw CDF, in the SAME joint
class as the p. 582 sine and MINUS coordinates.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
noncomputable def modelJointCDFIndex (t : ℝ) : modelJointClass :=
  ⟨weightedIndicator (fun _ : ℝ ↦ 1) t, Or.inr ⟨t, rfl⟩⟩

/-- The actual joint empirical class is nonempty without a model premise.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
instance nonempty_modelJointClass : Nonempty modelJointClass := ⟨modelJointCDFIndex 0⟩

/-- Every member of the actual joint class is scalar-measurable, p. 582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem measurable_modelJoint_member {f : ℝ → ℝ} (hf : f ∈ modelJointClass) : Measurable f := by
  rcases hf with hf | hf
  · simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact Real.measurable_sin.comp continuous_modelCdf.measurable
    · exact continuous_minusInfluence.measurable
  · obtain ⟨t, rfl⟩ := hf
    exact measurable_weightedIndicator _ t

/-- A single actual envelope THREE bounds ALL joint-class members, p. 582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem abs_modelJoint_member_le {f : ℝ → ℝ} (hf : f ∈ modelJointClass) (x : ℝ) :
    |f x| ≤ 3 := by
  rcases hf with hf | hf
  · simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact (Real.abs_sin_le_one _).trans (by norm_num)
    · exact abs_minusInfluence_le x
  · obtain ⟨t, rfl⟩ := hf
    simpa only [weightedIndicator, one_mul] using
      (abs_indicator_Iic_sub_indicator_Ici_le t x).trans (by norm_num : (1 : ℝ) ≤ 3)

/-- ALL actual joint-class second moments are proper, p. 582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem memLp_modelJoint_member {f : ℝ → ℝ} (hf : f ∈ modelJointClass) :
    MemLp f 2 modelLaw :=
  MemLp.of_bound (measurable_modelJoint_member hf).aestronglyMeasurable 3
    (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using abs_modelJoint_member_le hf x)

/-- The finite base/MINUS class and the ACTUAL half-line class give ONE joint
Donsker class. No joint Gaussian or nuisance weak-law result is a premise, p. 582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem isDonskerL2_modelJointClass : IsDonskerL2 modelLaw modelJointClass := by
  have hfinite : IsDonskerL2 modelLaw
      ({fun x : ℝ ↦ Real.sin (modelCdf x), minusInfluence} : Set (ℝ → ℝ)) := by
    apply isDonskerL2_of_finite ((finite_singleton _).insert _)
    intro f hf
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact memLp_modelSine
    · exact memLp_minusInfluence
  have : Nonempty (weightedIndicatorClass (fun _ : ℝ ↦ (1 : ℝ))) :=
    ⟨weightedIndicatorFn (fun _ : ℝ ↦ 1) 0⟩
  have hm : ∀ f ∈ weightedIndicatorClass (fun _ : ℝ ↦ (1 : ℝ)), Measurable f := by
    rintro _ ⟨t, rfl⟩
    exact measurable_weightedIndicator _ t
  have h2 : ∀ f ∈ weightedIndicatorClass (fun _ : ℝ ↦ (1 : ℝ)), MemLp f 2 modelLaw := by
    rintro _ ⟨t, rfl⟩
    exact memLp_weightedIndicator modelLaw _ t
  have hb : ∀ f ∈ weightedIndicatorClass (fun _ : ℝ ↦ (1 : ℝ)), ∀ x, |f x| ≤ 1 := by
    rintro _ ⟨t, rfl⟩ x
    simpa only [weightedIndicator, one_mul] using abs_indicator_Iic_sub_indicator_Ici_le t x
  have hweighted : IsDonskerL2 modelLaw (weightedIndicatorClass (fun _ : ℝ ↦ (1 : ℝ))) :=
    (isDonsker_iff_isDonskerL2 hm h2 (integrable_const (1 : ℝ)) hb).1
      isDonsker_modelWeightedClass
  exact hfinite.union hweighted

/-- The actual centered joint empirical process on the SAME canonical data.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
noncomputable def modelJointEmpProc (n : ℕ) (ω : ℕ → ℝ) : LInf modelJointClass :=
  empProcLInf modelLaw (integrable_const (3 : ℝ))
    (fun _ hf x ↦ abs_modelJoint_member_le hf x) (fun i : Fin n ↦ ω i)

/-- The actual P-covariance of ANY two coordinates of the joint p. 582 class.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
noncomputable def modelJointCov (f g : modelJointClass) : ℝ :=
  cov[(f : ℝ → ℝ), (g : ℝ → ℝ); modelLaw]

/-- The raw CDF projection is a continuous supnorm reindexing of the SAME joint
process, with no data/dual-operator measurability assertion, p. 582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
noncomputable def modelJointCDFProjection : LInf modelJointClass → LInf ℝ :=
  lInfPrecomp modelJointCDFIndex

/-- Continuity of the actual raw CDF projection from the SAME joint process.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem continuous_modelJointCDFProjection : Continuous modelJointCDFProjection :=
  continuous_lInfPrecomp _

/-- Exact ALL-n raw CDF projection of the actual joint empirical process.
This includes n0 and is not an asymptotic or supplied map identity, p. 582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem modelJointEmpProc_CDF_projection (n : ℕ) (ω : ℕ → ℝ) :
    modelJointCDFProjection (modelJointEmpProc n ω) =
      (modelNormalizedProfile n ω : LInf ℝ) := by
  apply lp.ext
  funext t
  change modelJointEmpProc n ω (modelJointCDFIndex t) =
    boundedMeasurableEval ℝ (modelNormalizedProfile n ω) t
  rw [modelJointEmpProc, empProcLInf_apply, modelNormalizedProfile_apply]
  change empProc modelLaw (weightedIndicator (fun _ : ℝ ↦ 1) t)
    (fun i : Fin n ↦ ω i) = _
  rw [empProc_weightedIndicator]
  simp only [one_mul, rowEmpCdf, Set.indicator_apply, mem_Iic, modelCdf]

/-- ONE actual tight Borel joint law has ALL finite Gaussian vectors and the
actual P-covariance for base sine, MINUS and ALL raw CDF coordinates, p. 582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem exists_modelJointClassLaw :
    ∃ ν : Measure (LInf modelJointClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf modelJointClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      IsCenteredGaussianProcess (fun f (z : LInf modelJointClass) ↦ z f) modelJointCov ν ∧
      WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) modelJointEmpProc atTop ν := by
  obtain ⟨ν, hν, ht, hw, hFDD⟩ := isDonskerL2_modelJointClass.exists_weakConv
    (fun _ hf ↦ measurable_modelJoint_member hf) (integrable_const (3 : ℝ))
    (fun _ hf x ↦ abs_modelJoint_member_le hf x)
  let : IsProbabilityMeasure ν := hν
  have hmaps : ∀ k (c : Fin k → modelJointClass),
      ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun i j ↦ modelJointCov (c i) (c j)) := by
    intro k c
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_map (continuous_coordVec c).measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
    have h := hFDD k c g
    have hm : empiricalCovMatrix (canonLaw modelLaw) canonSample
        (fun j ↦ (c j : ℝ → ℝ)) = Matrix.of fun i j ↦ modelJointCov (c i) (c j) := by
      ext i j
      exact empiricalCovMatrix_canonLaw_apply modelLaw
        (fun j ↦ measurable_modelJoint_member (c j).property) i j
    rwa [hm] at h
  have hG : IsCenteredGaussianProcess (fun f (z : LInf modelJointClass) ↦ z f)
      modelJointCov ν := isCenteredGaussianProcess_coord_of_map_coordVec_eq
    (fun _ c ↦ posSemidef_of_covariance (P := modelLaw)
      (f := fun f : modelJointClass ↦ (f : ℝ → ℝ))
      (fun f : modelJointClass ↦ memLp_modelJoint_member f.property) c) hmaps
  exact ⟨ν, hν, ht, hG, hw⟩

/-- The original centered empirical-process coordinate, for actual p. 582 data.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
noncomputable def modelCentredStatistic (f : ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  empProc modelLaw f (fun i : Fin n ↦ ω i)

/-- Exact scalar CLT normal form, ALL n including zero, for p. 582 coordinates.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem modelCentredStatistic_eq_sum (f : ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    modelCentredStatistic f n ω = (Real.sqrt n)⁻¹ *
      (∑ k ∈ Finset.range n, f (ω k) - n * ∫ x, f x ∂modelLaw) := by
  unfold modelCentredStatistic empProc
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f (ω k)) n]

/-- The centered MINUS empirical coordinate has the explicit variance-matched
Gaussian limit on the SAME canonical data. It is not a given limit premise.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem weakConv_modelCentredMinus :
    WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) (modelCentredStatistic minusInfluence)
      atTop wrongLaw := by
  have h := weakConv_inv_sqrt_mul_sum_sub_gaussianReal modelLaw
    continuous_minusInfluence.measurable memLp_minusInfluence
  have he : (fun (n : ℕ) (ω : ℕ → ℝ) ↦ (Real.sqrt n)⁻¹ *
      (∑ k ∈ Finset.range n, minusInfluence (ω k) -
        n * ∫ x, minusInfluence x ∂modelLaw)) = modelCentredStatistic minusInfluence := by
    funext n ω
    exact (modelCentredStatistic_eq_sum minusInfluence n ω).symm
  rw [he] at h
  exact h

/-- ONE joint Gaussian class law supplies the actual raw-profile law and the
ACTUAL centered-MINUS marginal. The raw Banach law is identified by proved maps
and weak-law uniqueness, never by choosing unrelated limit witnesses, p. 582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem exists_coupled_modelLaws :
    ∃ ν : Measure (LInf modelJointClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf modelJointClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      IsCenteredGaussianProcess (fun f (z : LInf modelJointClass) ↦ z f) modelJointCov ν ∧
      WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) modelJointEmpProc atTop ν ∧
      ν.map (fun z : LInf modelJointClass ↦ z modelJointMinusIndex) = wrongLaw ∧
      ν.map (fun z : LInf modelJointClass ↦ unitEmbedCLM (z modelJointMinusIndex)) =
        unitWrongLaw ∧
      ∃ W : Measure ModelProfile, IsProbabilityMeasure W ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set ModelProfile, IsCompact K ∧ W Kᶜ ≤ ENNReal.ofReal ε) ∧
        IsCenteredGaussianProcess
          (fun t (h : ModelProfile) ↦ boundedMeasurableEval ℝ h t) modelCDFBridgeCov W ∧
        WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) modelNormalizedProfile atTop W ∧
        W.map Subtype.val = ν.map modelJointCDFProjection ∧
        W = (ν.map modelJointCDFProjection).comap
          (Subtype.val : ModelProfile → LInf ℝ) ∧
        (∃ H0 : Set ModelProfile, IsSigmaCompact H0 ∧ MeasurableSet H0 ∧
          TopologicalSpace.IsSeparable H0 ∧ W H0ᶜ = 0 ∧ W H0 = 1) := by
  obtain ⟨ν, hν, htν, hGν, hweakν⟩ := exists_modelJointClassLaw
  let : IsProbabilityMeasure ν := hν
  have heMinus : (fun n ω ↦ modelJointEmpProc n ω modelJointMinusIndex) =
      modelCentredStatistic minusInfluence := by
    funext n ω
    rfl
  have hwMinus := hweakν.map (continuous_apply_linf modelJointMinusIndex)
  rw [heMinus] at hwMinus
  have : IsProbabilityMeasure
      (ν.map (fun z : LInf modelJointClass ↦ z modelJointMinusIndex)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_apply_linf modelJointMinusIndex).measurable.aemeasurable).2 hν
  have hMinus : ν.map (fun z : LInf modelJointClass ↦ z modelJointMinusIndex) = wrongLaw :=
    WeakConv.unique hwMinus weakConv_modelCentredMinus
  have hUnit : ν.map (fun z : LInf modelJointClass ↦
      unitEmbedCLM (z modelJointMinusIndex)) = unitWrongLaw := by
    calc
      _ = (ν.map (fun z : LInf modelJointClass ↦ z modelJointMinusIndex)).map
          unitEmbedCLM := (Measure.map_map unitEmbedCLM.continuous.measurable
        (continuous_apply_linf modelJointMinusIndex).measurable).symm
      _ = unitWrongLaw := by rw [hMinus]; rfl
  have heRaw : (fun n ω ↦ modelJointCDFProjection (modelJointEmpProc n ω)) =
      fun n ω ↦ (modelNormalizedProfile n ω : LInf ℝ) := by
    funext n ω
    exact modelJointEmpProc_CDF_projection n ω
  have hwRaw := hweakν.map continuous_modelJointCDFProjection
  rw [heRaw] at hwRaw
  have : IsProbabilityMeasure (ν.map modelJointCDFProjection) :=
    (Measure.isProbabilityMeasure_map_iff
      continuous_modelJointCDFProjection.measurable.aemeasurable).2 hν
  obtain ⟨W, hW, hWt, hGW, hweakW, hambientW, hcarrier, _hunique⟩ := exists_modelRawCDFLaw
  let : IsProbabilityMeasure W := hW
  have : IsProbabilityMeasure (W.map (Subtype.val : ModelProfile → LInf ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).2 hW
  have hmap : W.map (Subtype.val : ModelProfile → LInf ℝ) = ν.map modelJointCDFProjection :=
    WeakConv.unique hambientW hwRaw
  have hEmbed : MeasurableEmbedding (Subtype.val : ModelProfile → LInf ℝ) :=
    MeasurableEmbedding.subtypeVal isClosed_boundedMeasurableSubmodule.measurableSet
  have hcomap : W = (ν.map modelJointCDFProjection).comap
      (Subtype.val : ModelProfile → LInf ℝ) := by
    rw [← hmap]
    exact (hEmbed.comap_map W).symm
  exact ⟨ν, hν, htν, hGν, hweakν, hMinus, hUnit,
    W, hW, hWt, hGW, hweakW, hmap, hcomap, hcarrier⟩

/-- The ORIGINAL process is exactly the plug-in statistic of the ACTUAL admitted
empirical and baseline profiles, not a surrogate raw process, p. 582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem originalUnitProcess_model_identity (n : ℕ) (ω : ℕ → ℝ) (t : Unit) :
    originalUnitProcess n ω t = Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, unitCriterion t
        (boundedMeasurableEval ℝ (modelEmpiricalProfile n ω) (ω i)) -
          modelPopulationUnit modelCdf t) := by
  simp only [originalUnitProcess_apply, modelEmpiricalProfile_apply,
    empiricalCDF_eq_rowEmpCdf, modelPopulationUnit, unitEmbedCLM_apply,
    unitEmbed_apply, modelPopulationFunctional, unitCriterion]

/-- The actual bounded uniform/sine model satisfies the smooth15/16 criterion,
admissibility, entropy and uniform-norm derivative conditions. All model fields
are derived; no nuisance FCLT, properness or derivative result is a premise.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem uniformSine_model_conditions :
    (∀ h : ModelProfile, IsPointwiseMeasurable (modelAdmittedClass h)) ∧
    (∀ h : ModelProfile, ∀ t : Unit,
      Measurable (fun x : ℝ ↦ unitCriterion t (boundedMeasurableEval ℝ h x)) ∧
        MemLp (fun x : ℝ ↦ unitCriterion t (boundedMeasurableEval ℝ h x)) 2 modelLaw) ∧
    (∀ t : Unit, ContDiff ℝ 1 (unitCriterion t) ∧ LipschitzWith 1 (unitCriterion t) ∧
      LipschitzWith 1 (deriv (unitCriterion t)) ∧
      (∀ y : ℝ, |unitCriterion t y| ≤ 1 ∧ |deriv (unitCriterion t) y| ≤ 1)) ∧
    (∀ K : Set ℝ, IsCompact K →
      uniformEntropyIntegral (unitRestrictionClass K) (fun _ : K ↦ (1 : ℝ)) 1 ≠ ∞) ∧
    modelCdf ∈ modelProfileDomain ∧
    (∀ n ω, empiricalCDF n ω ∈ modelProfileDomain) ∧
    (∀ t : ℝ, ∀ h : ModelProfile,
      modelCdf + t • boundedMeasurableEval ℝ h ∈ modelProfileDomain) ∧
    QuasiHadamardDiff modelPopulationUnit modelProfileDomain modelCdf
      (boundedMeasurableEval ℝ) (Set.univ : Set ModelProfile) modelPopulationUnitDerivative ∧
    IsDonskerL2 modelLaw ({fun x : ℝ ↦ Real.sin (modelCdf x)} : Set (ℝ → ℝ)) := by
  refine ⟨isPointwiseMeasurable_modelAdmittedClass, ?_, ?_, ?_,
    modelCdf_mem_modelProfileDomain, empiricalCDF_mem_modelProfileDomain,
    modelCdf_add_smul_mem_modelProfileDomain, quasiHadamard_modelPopulationUnit,
    isDonskerL2_modelBaseClass⟩
  · intro h t
    exact ⟨measurable_unitCriterion_modelProfile t h, memLp_unitCriterion_modelProfile t h⟩
  · intro t
    exact ⟨contDiff_unitCriterion t, lipschitzWith_unitCriterion t,
      lipschitzWith_unitCriterion_deriv t,
      fun y ↦ ⟨abs_unitCriterion_le t y, abs_unitCriterion_deriv_le t y⟩⟩
  · intro K _hK
    exact uniformEntropyIntegral_unitRestriction_ne_top K

/-- The actual compactly supported scalar derivative coefficient for the
uniform/sine smooth model, vdV--Wellner (2023), pp. 576 and 582. -/
noncomputable def modelDerivativeCoefficient (x : ℝ) : ℝ :=
  (Icc (0 : ℝ) 1).indicator (fun t ↦ Real.cos (modelCdf t)) x

/-- Scalar measurability of the actual derivative coefficient, p. 582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem measurable_modelDerivativeCoefficient : Measurable modelDerivativeCoefficient :=
  (Real.measurable_cos.comp continuous_modelCdf.measurable).indicator measurableSet_Icc

/-- The scalar coefficient has the actual global bound one, p. 582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem abs_modelDerivativeCoefficient_le (x : ℝ) : |modelDerivativeCoefficient x| ≤ 1 := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · simpa only [modelDerivativeCoefficient, indicator_of_mem hx] using
      Real.abs_cos_le_one (modelCdf x)
  · simp only [modelDerivativeCoefficient, Set.indicator_of_notMem hx, abs_zero, zero_le_one]

/-- The uniform data have an ACTUAL proper first moment for the finite-row
Fubini identity; no moment outcome is assumed, p. 582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem integrable_id_modelLaw : Integrable (id : ℝ → ℝ) modelLaw := by
  apply Integrable.of_bound (f := (id : ℝ → ℝ)) measurable_id.aestronglyMeasurable 1
  filter_upwards [ae_modelLaw_mem_support] with x hx
  change ‖x‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

/-- The actual population derivative is the same scalar volume integral with
the restricted-uniform coefficient, for EVERY admitted profile, p. 576.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem modelPopulationDerivative_eq_volume (h : ModelProfile) :
    modelPopulationDerivative h =
      ∫ x, modelDerivativeCoefficient x * boundedMeasurableEval ℝ h x := by
  rw [modelPopulationDerivative_apply]
  change (∫ x in Icc (0 : ℝ) 1,
    Real.cos (modelCdf x) * boundedMeasurableEval ℝ h x) = _
  have he : (fun x : ℝ ↦ modelDerivativeCoefficient x * boundedMeasurableEval ℝ h x) =
      (Icc (0 : ℝ) 1).indicator
        (fun x ↦ Real.cos (modelCdf x) * boundedMeasurableEval ℝ h x) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [modelDerivativeCoefficient, hx]
  rw [he, integral_indicator measurableSet_Icc]

/-- Exact GLOBAL kernel evaluation for the ACTUAL coefficient. The support
constant is retained and will cancel after centering; no unclipped sine formula
is asserted outside `[0,1]`, vdV--Wellner (2023), p. 582. -/
theorem iicKernelIntegral_modelDerivativeCoefficient (y : ℝ) :
    iicKernelIntegral modelDerivativeCoefficient y =
      (Real.sin 1 - ∫ x, Real.cos (modelCdf x) ∂modelLaw) - Real.sin (modelCdf y) := by
  rw [iicKernelIntegral]
  have he : (fun x : ℝ ↦ modelDerivativeCoefficient x *
      ((Iic x).indicator (fun _ ↦ (1 : ℝ)) y -
        (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x)) =
      (Icc (0 : ℝ) 1).indicator (fun x ↦ Real.cos (modelCdf x) *
        ((Iic x).indicator (fun _ ↦ (1 : ℝ)) y -
          (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [modelDerivativeCoefficient, hx]
  rw [he, integral_indicator measurableSet_Icc]
  change (∫ x, Real.cos (modelCdf x) *
    ((Iic x).indicator (fun _ ↦ (1 : ℝ)) y -
      (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x) ∂modelLaw) = _
  have hae : (fun x : ℝ ↦ Real.cos (modelCdf x) *
      ((Iic x).indicator (fun _ ↦ (1 : ℝ)) y -
        (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x)) =ᵐ[modelLaw]
      (fun x ↦ (Ici y).indicator (fun z ↦ Real.cos (modelCdf z)) x -
        Real.cos (modelCdf x)) := by
    filter_upwards [ae_modelLaw_mem_support] with x hx
    by_cases hy : y ≤ x
    · simp only [indicator_apply, mem_Iic, mem_Ici, hy, hx.1, ite_true]
      ring
    · simp only [indicator_apply, mem_Iic, mem_Ici, hy, hx.1, ite_true, ite_false]
      ring
  rw [integral_congr_ae hae,
    integral_sub (integrable_modelCos.indicator measurableSet_Ici) integrable_modelCos,
    integral_indicator measurableSet_Ici]
  change modelTailCos y - (∫ x, Real.cos (modelCdf x) ∂modelLaw) = _
  rw [modelTailCos_eq]
  ring

/-- The ACTUAL scalar population derivative of the ACTUAL raw empirical-CDF
normalization is minus the centered sine empirical coordinate, for ALL rows,
including n0. This is the signed finite-row bridge in the p. 582 smooth model.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem modelPopulationDerivative_normalized (n : ℕ) (ω : ℕ → ℝ) :
    modelPopulationDerivative (modelNormalizedProfile n ω) =
      -modelCentredStatistic (fun x : ℝ ↦ Real.sin (modelCdf x)) n ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [modelNormalizedProfile_zero, map_zero]
    simp [modelCentredStatistic, empProc]
  · let C : ℝ := Real.sin 1 - ∫ x, Real.cos (modelCdf x) ∂modelLaw
    have hψ : iicKernelIntegral modelDerivativeCoefficient =
        fun y : ℝ ↦ C - Real.sin (modelCdf y) :=
      funext iicKernelIntegral_modelDerivativeCoefficient
    have hmean : (∫ y, iicKernelIntegral modelDerivativeCoefficient y ∂modelLaw) =
        C - modelPopulationMean := by
      rw [hψ, integral_sub (integrable_const C) (memLp_modelSine.integrable one_le_two)]
      simp only [integral_const, probReal_univ, one_smul, modelPopulationMean]
    have hsum : (∑ i : Fin n, iicKernelIntegral modelDerivativeCoefficient (ω i)) =
        (n : ℝ) * C - ∑ i : Fin n, Real.sin (modelCdf (ω i)) := by
      simp only [hψ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have he : (fun x : ℝ ↦ modelDerivativeCoefficient x *
        boundedMeasurableEval ℝ (modelNormalizedProfile n ω) x) =
        fun x ↦ Real.sqrt n * (modelDerivativeCoefficient x *
          (empiricalCDF n ω x - cdf modelLaw x)) := by
      funext x
      rw [modelNormalizedProfile_apply, ← empiricalCDF_eq_rowEmpCdf]
      change modelDerivativeCoefficient x *
        (Real.sqrt n * (empiricalCDF n ω x - cdf modelLaw x)) = _
      ring
    rw [modelPopulationDerivative_eq_volume, he, integral_const_mul,
      integral_mul_empiricalCDF_sub modelLaw measurable_modelDerivativeCoefficient
        abs_modelDerivativeCoefficient_le integrable_id_modelLaw hn ω, hsum, hmean]
    unfold modelCentredStatistic empProc
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    let r : ℝ := Real.sqrt n
    have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hn))
    have hN : (n : ℝ) = r * r := (Real.mul_self_sqrt (by positivity)).symm
    change r * ((n : ℝ)⁻¹ * ((n : ℝ) * C -
      ∑ i : Fin n, Real.sin (modelCdf (ω i))) - (C - modelPopulationMean)) =
        -(r⁻¹ * ((∑ i : Fin n, Real.sin (modelCdf (ω i))) -
          (n : ℝ) * modelPopulationMean))
    rw [hN]
    field_simp [hr]
    ring

/-- The globally clipped MINUS influence gives EXACTLY twice the centered sine
coordinate for ALL n and rows; the centered constant cancels, p. 582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem modelCentredMinus_eq_two_sin (n : ℕ) (ω : ℕ → ℝ) :
    modelCentredStatistic minusInfluence n ω =
      2 * modelCentredStatistic (fun x : ℝ ↦ Real.sin (modelCdf x)) n ω := by
  have he : minusInfluence = fun x : ℝ ↦ -Real.sin 1 +
      ∑ _j : Fin 1, (2 : ℝ) * Real.sin (modelCdf x) := by
    funext x
    rw [minusInfluence_eq_clipped]
    simp only [Fin.sum_univ_one]
    ring
  have h := empProc_const_add_sum (P := modelLaw) (k := 1) (-Real.sin 1)
    (fun _ : Fin 1 ↦ (2 : ℝ)) (g := fun _ : Fin 1 ↦ fun x : ℝ ↦ Real.sin (modelCdf x))
    (fun _ ↦ memLp_modelSine.integrable one_le_two) (fun i : Fin n ↦ ω i)
  unfold modelCentredStatistic
  rw [he]
  simpa only [Fin.sum_univ_one] using h

/-- The literal p. 582 printed-MINUS prediction is the centered MINUS empirical
coordinate on the SAME data: base sine MINUS the actual population derivative
of the raw nuisance. This is an ALL-row identity, not an asymptotic premise.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem modelFinite_predictedMinus_identity (n : ℕ) (ω : ℕ → ℝ) :
    modelCentredStatistic (fun x : ℝ ↦ Real.sin (modelCdf x)) n ω -
        modelPopulationDerivative (modelNormalizedProfile n ω) =
      modelCentredStatistic minusInfluence n ω := by
  rw [modelPopulationDerivative_normalized, modelCentredMinus_eq_two_sin]
  ring

/-- A genuine Hahn--Banach extension of the ACTUAL real population CLM to the
ambient raw supnorm space. Only its restriction to admitted profiles is an
integral; no integral or operator-field measurability is claimed for allambient
profiles, vdV--Wellner (2023), smooth model, pp. 576 and 582. -/
noncomputable def modelPopulationExtension : LInf ℝ →L[ℝ] ℝ :=
  Classical.choose (exists_extension_norm_eq (boundedMeasurableSubmodule ℝ)
    modelPopulationDerivative)

/-- The extension agrees with the actual scalar integral on EVERY admitted
profile, not merely on a selected full event, pp. 576 and 582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem modelPopulationExtension_apply (h : ModelProfile) :
    modelPopulationExtension (h : LInf ℝ) = modelPopulationDerivative h :=
  (Classical.choose_spec (exists_extension_norm_eq (boundedMeasurableSubmodule ℝ)
    modelPopulationDerivative)).1 h

/-- The literal printed MINUS prediction on the SAME joint limit, using a
legitimate continuous scalar extension of the actual population derivative,
vdV--Wellner (2023), p. 582. -/
noncomputable def modelPredictedMinus (z : LInf modelJointClass) : ℝ :=
  z modelJointSinIndex - modelPopulationExtension (modelJointCDFProjection z)

/-- Continuity is genuine on the ambient joint space; no discontinuous
zero-extension of a subtype inverse is used in the p. 582 model.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem continuous_modelPredictedMinus : Continuous modelPredictedMinus :=
  (continuous_apply_linf modelJointSinIndex).sub
    (modelPopulationExtension.continuous.comp continuous_modelJointCDFProjection)

/-- The PLUS counterpart on the SAME joint limit, for the sign consistency
check with vdV--Wellner (2023), Corollary 3.13.21, p. 583. -/
noncomputable def modelPredictedPlus (z : LInf modelJointClass) : ℝ :=
  z modelJointSinIndex + modelPopulationExtension (modelJointCDFProjection z)

/-- Continuity of the actual PLUS counterpart, p. 583.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem continuous_modelPredictedPlus : Continuous modelPredictedPlus :=
  (continuous_apply_linf modelJointSinIndex).add
    (modelPopulationExtension.continuous.comp continuous_modelJointCDFProjection)

/-- The printed-MINUS joint functional is EXACTLY the MINUS empirical
coordinate at EVERY finite row, including zero, vdV--Wellner (2023), p. 582. -/
theorem modelPredictedMinus_finite (n : ℕ) (ω : ℕ → ℝ) :
    modelPredictedMinus (modelJointEmpProc n ω) =
      modelJointEmpProc n ω modelJointMinusIndex := by
  unfold modelPredictedMinus
  rw [modelJointEmpProc_CDF_projection, modelPopulationExtension_apply]
  change modelCentredStatistic (fun x : ℝ ↦ Real.sin (modelCdf x)) n ω -
    modelPopulationDerivative (modelNormalizedProfile n ω) =
      modelCentredStatistic minusInfluence n ω
  exact modelFinite_predictedMinus_identity n ω

/-- The actual PLUS joint functional vanishes at EVERY finite row, pp. 582--583.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem modelPredictedPlus_finite (n : ℕ) (ω : ℕ → ℝ) :
    modelPredictedPlus (modelJointEmpProc n ω) = 0 := by
  unfold modelPredictedPlus
  rw [modelJointEmpProc_CDF_projection, modelPopulationExtension_apply]
  change modelCentredStatistic (fun x : ℝ ↦ Real.sin (modelCdf x)) n ω +
    modelPopulationDerivative (modelNormalizedProfile n ω) = 0
  rw [modelPopulationDerivative_normalized]
  ring

private theorem modelJoint_zero_map {ν : Measure (LInf modelJointClass)}
    [IsProbabilityMeasure ν]
    (hν : WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) modelJointEmpProc atTop ν)
    {q : LInf modelJointClass → ℝ} (hq : Continuous q)
    (hzero : ∀ n ω, q (modelJointEmpProc n ω) = 0) :
    ν.map q = Measure.dirac (0 : ℝ) := by
  have hw := hν.map hq
  have he : (fun n ω ↦ q (modelJointEmpProc n ω)) = fun _ : ℕ ↦ fun _ : ℕ → ℝ ↦ (0 : ℝ) :=
    funext fun n ↦ funext fun ω ↦ hzero n ω
  rw [he] at hw
  have : IsProbabilityMeasure (ν.map q) :=
    (Measure.isProbabilityMeasure_map_iff hq.measurable.aemeasurable).2 inferInstance
  exact WeakConv.unique hw (weakConv_const_dirac (μ := fun _ : ℕ ↦ canonLaw modelLaw) 0)

/-- The exact finite-row relation survives on the SAME joint limit. The scalar
closed-relation/CMT argument needs no Gaussianity of an unproved path integral,
vdV--Wellner (2023), p. 582. -/
theorem modelJointLaw_predictedMinus_ae {ν : Measure (LInf modelJointClass)}
    [IsProbabilityMeasure ν]
    (hν : WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) modelJointEmpProc atTop ν) :
    ∀ᵐ z ∂ν, modelPredictedMinus z = z modelJointMinusIndex := by
  let q : LInf modelJointClass → ℝ := fun z ↦ modelPredictedMinus z - z modelJointMinusIndex
  have hq : Continuous q := continuous_modelPredictedMinus.sub
    (continuous_apply_linf modelJointMinusIndex)
  have hzero : ∀ n ω, q (modelJointEmpProc n ω) = 0 := by
    intro n ω
    dsimp only [q]
    rw [modelPredictedMinus_finite, sub_self]
  have hmap := modelJoint_zero_map hν hq hzero
  have hzeroMap : ∀ᵐ r : ℝ ∂ν.map q, r = 0 := by
    rw [hmap]
    simp
  have hae : ∀ᵐ z ∂ν, q z = 0 :=
    ae_of_ae_map hq.measurable.aemeasurable hzeroMap
  filter_upwards [hae] with z hz
  exact sub_eq_zero.1 hz

/-- The literal printed-MINUS prediction has the SAME law as the actual MINUS
coordinate on the SAME joint process, vdV--Wellner (2023), p. 582. -/
theorem modelJointLaw_predictedMinus_map {ν : Measure (LInf modelJointClass)}
    [IsProbabilityMeasure ν]
    (hν : WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) modelJointEmpProc atTop ν) :
    ν.map modelPredictedMinus =
      ν.map (fun z : LInf modelJointClass ↦ z modelJointMinusIndex) :=
  Measure.map_congr (modelJointLaw_predictedMinus_ae hν)

/-- The PLUS prediction is Dirac zero on the SAME joint law, not an independently
selected Gaussian process, vdV--Wellner (2023), pp. 582--583. -/
theorem modelJointLaw_predictedPlus_map {ν : Measure (LInf modelJointClass)}
    [IsProbabilityMeasure ν]
    (hν : WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) modelJointEmpProc atTop ν) :
    ν.map modelPredictedPlus = Measure.dirac (0 : ℝ) :=
  modelJoint_zero_map hν continuous_modelPredictedPlus modelPredictedPlus_finite

/-- The FULL JOINT law, not just its raw projection, has an actual measurable
sigma-compact separable full-mass carrier. No Polish premise is added, p. 582.
Derived ingredient for vdV--Wellner (2023), Section 3.13, pp. 576--577 and 582--583. -/
theorem modelJointLaw_full_carrier {ν : Measure (LInf modelJointClass)}
    [IsProbabilityMeasure ν]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf modelJointClass), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K) :
    ∃ H : Set (LInf modelJointClass), IsSigmaCompact H ∧ MeasurableSet H ∧
      TopologicalSpace.IsSeparable H ∧ ν Hᶜ = 0 ∧ ν H = 1 := by
  have hcomp : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf modelJointClass),
      IsCompact K ∧ ν Kᶜ ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨K, hK, _hsub, hνK⟩ := exists_isCompact_subset_measure_compl_le
      (D₀ := Set.univ) isClosed_univ ht (Eventually.of_forall fun _ ↦ mem_univ _) ε hε
    exact ⟨K, hK, hνK⟩
  have hT : IsTightMeasureSet ({ν} : Set (Measure (LInf modelJointClass))) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨r, _hr, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    obtain ⟨K, hK, hνK⟩ := hcomp r (ENNReal.ofReal_pos.1 hr0)
    refine ⟨K, hK, ?_⟩
    rintro μ rfl
    exact hνK.trans hrε.le
  obtain ⟨H, hσ, hsep, hnull⟩ :=
    exists_isSeparable_measure_compl_eq_zero_of_isTightMeasureSet hT
  have hm : MeasurableSet H := by
    obtain ⟨K, hK, rfl⟩ := hσ
    exact MeasurableSet.iUnion fun n ↦ (hK n).isClosed.measurableSet
  refine ⟨H, hσ, hm, hsep, hnull, ?_⟩
  calc
    ν H = ν Hᶜᶜ := by rw [compl_compl]
    _ = ν univ - ν Hᶜ := measure_compl hm.compl (measure_ne_top _ _)
    _ = 1 := by rw [measure_univ, hnull, tsub_zero]

/-- Exact source prediction on ONE actual joint Gaussian law. On the full
admitted raw-profile event the scalar extension is the actual population CLM;
the printed-MINUS law is THAT variance-matched law, vdV--Wellner (2023), p. 582. -/
theorem exists_exact_modelPrediction :
    ∃ ν : Measure (LInf modelJointClass), IsProbabilityMeasure ν ∧
      (∃ H : Set (LInf modelJointClass), IsSigmaCompact H ∧ MeasurableSet H ∧
        TopologicalSpace.IsSeparable H ∧ ν Hᶜ = 0 ∧ ν H = 1) ∧
      IsCenteredGaussianProcess (fun f (z : LInf modelJointClass) ↦ z f) modelJointCov ν ∧
      WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) modelJointEmpProc atTop ν ∧
      ν.map (fun z : LInf modelJointClass ↦ z modelJointMinusIndex) = wrongLaw ∧
      ν.map modelPredictedMinus = wrongLaw ∧
      ν.map (fun z : LInf modelJointClass ↦ unitEmbedCLM (modelPredictedMinus z)) =
        unitWrongLaw ∧
      ν.map modelPredictedPlus = Measure.dirac (0 : ℝ) ∧
      (∀ᵐ z ∂ν, ∃ h : ModelProfile, (h : LInf ℝ) = modelJointCDFProjection z ∧
        z modelJointMinusIndex = z modelJointSinIndex - modelPopulationDerivative h) ∧
      ∃ W : Measure ModelProfile, IsProbabilityMeasure W ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set ModelProfile, IsCompact K ∧ W Kᶜ ≤ ENNReal.ofReal ε) ∧
        IsCenteredGaussianProcess
          (fun t (h : ModelProfile) ↦ boundedMeasurableEval ℝ h t) modelCDFBridgeCov W ∧
        WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) modelNormalizedProfile atTop W ∧
        WeakConv (fun _ : ℕ ↦ canonLaw modelLaw)
          (fun n ω ↦ (modelNormalizedProfile n ω : LInf ℝ)) atTop (W.map Subtype.val) ∧
        W.map Subtype.val = ν.map modelJointCDFProjection ∧
        W = (ν.map modelJointCDFProjection).comap
          (Subtype.val : ModelProfile → LInf ℝ) ∧
        (∃ H0 : Set ModelProfile, IsSigmaCompact H0 ∧ MeasurableSet H0 ∧
          TopologicalSpace.IsSeparable H0 ∧ W H0ᶜ = 0 ∧ W H0 = 1) := by
  obtain ⟨ν, hν, htν, hGν, hweakν, hMinus, _hUnitMinus,
    W, hW, hWt, hGW, hweakW, hmap, hcomap, hcarrier⟩ := exists_coupled_modelLaws
  let : IsProbabilityMeasure ν := hν
  let : IsProbabilityMeasure W := hW
  have hPred : ν.map modelPredictedMinus = wrongLaw :=
    (modelJointLaw_predictedMinus_map hweakν).trans hMinus
  have hPredUnit : ν.map (fun z : LInf modelJointClass ↦
      unitEmbedCLM (modelPredictedMinus z)) = unitWrongLaw := by
    calc
      _ = (ν.map modelPredictedMinus).map unitEmbedCLM :=
        (Measure.map_map unitEmbedCLM.continuous.measurable
          continuous_modelPredictedMinus.measurable).symm
      _ = unitWrongLaw := by rw [hPred]; rfl
  let S : Set (LInf ℝ) := (boundedMeasurableSubmodule ℝ : Set (LInf ℝ))
  have hSc : IsClosed S := isClosed_boundedMeasurableSubmodule
  have hBmap : ∀ᵐ r ∂W.map (Subtype.val : ModelProfile → LInf ℝ), r ∈ S :=
    (ae_map_iff measurable_subtypeVal.aemeasurable hSc.measurableSet).2
      (Eventually.of_forall fun h : ModelProfile ↦ h.property)
  have hB : ∀ᵐ z ∂ν, modelJointCDFProjection z ∈ S := by
    apply ae_of_ae_map continuous_modelJointCDFProjection.measurable.aemeasurable
    rw [← hmap]
    exact hBmap
  have hActual : ∀ᵐ z ∂ν, ∃ h : ModelProfile,
      (h : LInf ℝ) = modelJointCDFProjection z ∧
        z modelJointMinusIndex = z modelJointSinIndex - modelPopulationDerivative h := by
    filter_upwards [hB, modelJointLaw_predictedMinus_ae hweakν] with z hz hrel
    let h : ModelProfile := ⟨modelJointCDFProjection z, hz⟩
    refine ⟨h, rfl, ?_⟩
    rw [← modelPopulationExtension_apply h]
    exact hrel.symm
  have hambient := hweakW.map (continuous_subtypeVal :
    Continuous (Subtype.val : ModelProfile → LInf ℝ))
  exact ⟨ν, hν, modelJointLaw_full_carrier htν, hGν, hweakν, hMinus,
    hPred, hPredUnit, modelJointLaw_predictedPlus_map hweakν, hActual,
    W, hW, hWt, hGW, hweakW, hambient, hmap, hcomap, hcarrier⟩

/-- Exact finite source countercollector for the smooth Kendall MINUS sign,
vdV--Wellner (2023), p. 582. ALL primitive smooth-model fields, actual normalized
raw CDF, ONE coupled proper Borel law with joint Gaussian finite-dimensional
laws, full carriers and the literal signed
population-derivative prediction are derived. The ORIGINAL process converges
to zero and not to the actual printed-MINUS marginal. Indicator Corollary20,
scalar survival signs and other chapter statements are not part of this concrete
smooth-formula counterexample. -/
theorem uniformSine_smoothKendall_counterexample :
    (∀ h : ModelProfile, IsPointwiseMeasurable (modelAdmittedClass h)) ∧
    (∀ h : ModelProfile, ∀ t : Unit,
      Measurable (fun x : ℝ ↦ unitCriterion t (boundedMeasurableEval ℝ h x)) ∧
        MemLp (fun x : ℝ ↦ unitCriterion t (boundedMeasurableEval ℝ h x)) 2 modelLaw) ∧
    (∀ t : Unit, ContDiff ℝ 1 (unitCriterion t) ∧ LipschitzWith 1 (unitCriterion t) ∧
      LipschitzWith 1 (deriv (unitCriterion t)) ∧
      (∀ y : ℝ, |unitCriterion t y| ≤ 1 ∧ |deriv (unitCriterion t) y| ≤ 1)) ∧
    (∀ K : Set ℝ, IsCompact K →
      uniformEntropyIntegral (unitRestrictionClass K) (fun _ : K ↦ (1 : ℝ)) 1 ≠ ∞) ∧
    modelCdf ∈ modelProfileDomain ∧
    (∀ n ω, empiricalCDF n ω ∈ modelProfileDomain) ∧
    (∀ t : ℝ, ∀ h : ModelProfile,
      modelCdf + t • boundedMeasurableEval ℝ h ∈ modelProfileDomain) ∧
    QuasiHadamardDiff modelPopulationUnit modelProfileDomain modelCdf
      (boundedMeasurableEval ℝ) (Set.univ : Set ModelProfile) modelPopulationUnitDerivative ∧
    IsDonskerL2 modelLaw ({fun x : ℝ ↦ Real.sin (modelCdf x)} : Set (ℝ → ℝ)) ∧
    (∀ n ω x, boundedMeasurableEval ℝ (modelNormalizedProfile n ω) x =
      Real.sqrt n * (rowEmpCdf (fun i : Fin n ↦ ω i) x - modelCdf x)) ∧
    (∀ ω, modelNormalizedProfile 0 ω = 0) ∧
    (∀ n ω t, originalUnitProcess n ω t = Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, unitCriterion t
        (boundedMeasurableEval ℝ (modelEmpiricalProfile n ω) (ω i)) -
          modelPopulationUnit modelCdf t)) ∧
    (∀ ω, originalUnitProcess 0 ω = 0) ∧
    (∀ n ω, modelCentredStatistic (fun x : ℝ ↦ Real.sin (modelCdf x)) n ω -
      modelPopulationDerivative (modelNormalizedProfile n ω) =
        modelCentredStatistic minusInfluence n ω) ∧
    MemLp minusInfluence 2 modelLaw ∧ 0 < Var[minusInfluence; modelLaw] ∧
    Var[plusInfluence; modelLaw] = 0 ∧
    IsProbabilityMeasure unitWrongLaw ∧ IsGaussian unitWrongLaw ∧
    (∀ t : Unit, (∫ z : LInf Unit, z t ∂unitWrongLaw) = 0) ∧
    (∀ s t : Unit,
      cov[fun z : LInf Unit ↦ z s, fun z : LInf Unit ↦ z t; unitWrongLaw] =
        Var[minusInfluence; modelLaw]) ∧
    WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) originalUnitProcess atTop
      (Measure.dirac (0 : LInf Unit)) ∧
    (¬WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) originalUnitProcess atTop unitWrongLaw) ∧
    ∃ ν : Measure (LInf modelJointClass), IsProbabilityMeasure ν ∧
      (∃ H : Set (LInf modelJointClass), IsSigmaCompact H ∧ MeasurableSet H ∧
        TopologicalSpace.IsSeparable H ∧ ν Hᶜ = 0 ∧ ν H = 1) ∧
      IsCenteredGaussianProcess (fun f (z : LInf modelJointClass) ↦ z f) modelJointCov ν ∧
      WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) modelJointEmpProc atTop ν ∧
      ν.map (fun z : LInf modelJointClass ↦ z modelJointMinusIndex) = wrongLaw ∧
      ν.map modelPredictedMinus = wrongLaw ∧
      ν.map (fun z : LInf modelJointClass ↦ unitEmbedCLM (modelPredictedMinus z)) =
        unitWrongLaw ∧
      ν.map modelPredictedPlus = Measure.dirac (0 : ℝ) ∧
      (∀ᵐ z ∂ν, ∃ h : ModelProfile, (h : LInf ℝ) = modelJointCDFProjection z ∧
        z modelJointMinusIndex = z modelJointSinIndex - modelPopulationDerivative h) ∧
      ∃ W : Measure ModelProfile, IsProbabilityMeasure W ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set ModelProfile, IsCompact K ∧ W Kᶜ ≤ ENNReal.ofReal ε) ∧
        IsCenteredGaussianProcess
          (fun t (h : ModelProfile) ↦ boundedMeasurableEval ℝ h t) modelCDFBridgeCov W ∧
        WeakConv (fun _ : ℕ ↦ canonLaw modelLaw) modelNormalizedProfile atTop W ∧
        WeakConv (fun _ : ℕ ↦ canonLaw modelLaw)
          (fun n ω ↦ (modelNormalizedProfile n ω : LInf ℝ)) atTop (W.map Subtype.val) ∧
        W.map Subtype.val = ν.map modelJointCDFProjection ∧
        W = (ν.map modelJointCDFProjection).comap
          (Subtype.val : ModelProfile → LInf ℝ) ∧
        (∃ H0 : Set ModelProfile, IsSigmaCompact H0 ∧ MeasurableSet H0 ∧
          TopologicalSpace.IsSeparable H0 ∧ W H0ᶜ = 0 ∧ W H0 = 1) := by
  obtain ⟨hPm, hAdm, hSmooth, hEntropy, hBase, hEmp, hPerturb, hDiff, hDon⟩ :=
    uniformSine_model_conditions
  exact ⟨hPm, hAdm, hSmooth, hEntropy, hBase, hEmp, hPerturb, hDiff, hDon,
    modelNormalizedProfile_apply, modelNormalizedProfile_zero,
    originalUnitProcess_model_identity, originalUnitProcess_zero,
    modelFinite_predictedMinus_identity,
    memLp_minusInfluence, variance_minusInfluence_pos, variance_plusInfluence_zero,
    inferInstance, inferInstance, integral_unitWrongLaw_eval, covariance_unitWrongLaw,
    weakConv_originalUnitProcess_dirac, not_weakConv_originalUnitProcess_unitWrongLaw,
    exists_exact_modelPrediction⟩

end EmpiricalProcess.RandomEmpirical.SmoothKendallSign
