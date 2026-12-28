/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalObservableComposition
import EmpiricalProcess.Statistics.RandomEmpiricalObservableExample
import EmpiricalProcess.Statistics.RandomEmpiricalConditional
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A hidden raw profile with an observable singular criterion

The criterion reads only the Uniform coordinate.
The hidden coordinate has the trivial sigma-field. The first positive row has
an integrable criterion with infinite second moment; later rows are uniformly
bounded. This is an example for the eventual-envelope observable refinement of
van der Vaart and Wellner (2023), Lemma 3.13.14, p.575, with standing conditions
on pp.569–570. No raw-profile measurability is asserted.
-/

namespace EmpiricalProcess.ObservableCompositionExample

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

/-- Visible Bool/hidden data are paired with an independent Uniform coordinate.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
abbrev Data := ObservableExample.Data × ℝ
/-- The raw profile has one visible real coordinate and one hidden real coordinate.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
abbrev Value := ℝ × ℝ

/-- The actual Uniform measure is restricted Lebesgue measure on [0,1].
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
noncomputable def uniform : Measure ℝ := volume.restrict (Icc 0 1)

/-- The actual Uniform measure has total mass one.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
instance uniformProbability : IsProbabilityMeasure uniform := by
  exact EmpiricalProcess.isProbabilityMeasure_restrict_Icc_zero_one

/-- The data law is the actual product of the hidden-coordinate law and Uniform law.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
noncomputable def law : Measure Data := ObservableExample.law.prod uniform

/-- The product data law is a probability measure.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
instance lawProbability : IsProbabilityMeasure law := by
  unfold law
  infer_instance

private noncomputable def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private theorem clamp_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp t = t := by
  simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]

/-- The raw baseline is bounded and retains the nonmeasurable hidden coordinate.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
noncomputable def eta0 (z : Data) : Value :=
  (1, ObservableExample.hiddenValue z.1.2)

/-- The bounded direction moves only the visible Uniform coordinate.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
noncomputable def direction (z : Data) : Value := (clamp z.2 - 1, 0)

/-- The ORIGINAL deterministic fixed path uses inverse sqrt(n), including inverse zero.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
noncomputable def row (n : ℕ) : Data → Value :=
  ObservableComposition.perturbedPath eta0 direction n

private noncomputable def scalarRow (n : ℕ) (t : ℝ) : ℝ :=
  1 + (Real.sqrt n)⁻¹ * (clamp t - 1)

private theorem row_fst (n : ℕ) (z : Data) : (row n z).1 = scalarRow n z.2 := by
  rfl

private theorem row_snd (n : ℕ) (z : Data) :
    (row n z).2 = ObservableExample.hiddenValue z.1.2 := by
  simp [row, ObservableComposition.perturbedPath, eta0, direction]

/-- The ORIGINAL fixed path equals its baseline at n=0.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem row_zero : row 0 = eta0 := by
  exact ObservableComposition.perturbedPath_zero eta0 direction

private theorem scalarRow_one (t : ℝ) : scalarRow 1 t = clamp t := by
  simp [scalarRow]

private theorem continuous_scalarRow (n : ℕ) : Continuous (scalarRow n) :=
  continuous_const.add (continuous_const.mul (continuous_clamp.sub continuous_const))

/-- Every raw row remains nonmeasurable, without deleting a hidden-coordinate event.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem row_not_measurable (n : ℕ) : ¬ Measurable (row n) := by
  intro hm
  have hs : Measurable (fun z : ObservableExample.Data => (z, (1 : ℝ))) :=
    measurable_id.prodMk measurable_const
  have hsub : Measurable (fun z : ObservableExample.Data =>
      row n (z, 1) - ((1, 0) : Value)) :=
    (hm.comp hs).sub measurable_const
  apply ObservableExample.profile_hidden_not_measurable
  have heq : (fun z : ObservableExample.Data => row n (z, 1) - ((1, 0) : Value)) =
      ObservableExample.profile (0, 1) := by
    funext z
    apply Prod.ext
    · simp [row, ObservableComposition.perturbedPath, eta0, direction, clamp,
        ObservableExample.profile]
    · simp [row, ObservableComposition.perturbedPath, eta0, direction,
        ObservableExample.profile]
  exact heq ▸ hsub

/-- The raw baseline has ordinary pointwise norm at most one.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem eta0_bounded : ∀ z : Data, ‖eta0 z‖ ≤ 1 := by
  rintro ⟨⟨b, ⟨u⟩⟩, t⟩
  cases u <;> norm_num [eta0, ObservableExample.hiddenValue, Prod.norm_def]

/-- The raw direction has ordinary pointwise norm at most one.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem direction_bounded : ∀ z : Data, ‖direction z‖ ≤ 1 := by
  intro z
  have hc := clamp_mem z.2
  have hh : |clamp z.2 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  simpa only [direction, Prod.norm_def, Real.norm_eq_abs, norm_zero, max_le_iff] using
    And.intro hh (by norm_num : (0 : ℝ) ≤ 1)

/-- All raw rows are ordinary pointwise bounded, including the first positive row.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem row_bounded (n : ℕ) : ∀ z : Data, ‖row n z‖ ≤ 2 := by
  have ha0 : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have ha : (Real.sqrt n)⁻¹ ≤ 1 := by
    cases n with
    | zero => simp
    | succ m =>
        apply inv_le_one_of_one_le₀
        apply Real.one_le_sqrt.mpr
        have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
        exact_mod_cast hm
  intro z
  calc ‖row n z‖ ≤ ‖eta0 z‖ + ‖(Real.sqrt n)⁻¹ • direction z‖ := norm_add_le _ _
    _ = ‖eta0 z‖ + (Real.sqrt n)⁻¹ * ‖direction z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
    _ ≤ 2 := by nlinarith [eta0_bounded z, direction_bounded z, norm_nonneg (direction z)]

private noncomputable def power (t : ℝ) : ℝ :=
  if 0 < t then Real.exp (Real.log t * (-3 / 4 : ℝ)) else 0

private theorem power_eq_rpow {t : ℝ} (ht : 0 < t) : power t = t ^ (-3 / 4 : ℝ) := by
  rw [power, ite_eq_left ht, Real.rpow_def_of_pos ht]

private theorem measurable_power : Measurable power := by
  exact Measurable.ite measurableSet_Ioi
    (Real.measurable_exp.comp (Real.measurable_log.mul_const _)) measurable_const

private theorem power_nonneg (t : ℝ) : 0 ≤ power t := by
  unfold power
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem power_one : power 1 = 1 := by
  simp [power]

/-- The observable criterion is the positive power of the first raw coordinate.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
noncomputable def criterion (u : Value) : ℝ := power u.1
/-- The actual nonnegative envelope equals the singleton criterion.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
noncomputable def envelope : Value → ℝ := criterion
/-- The value-space function class is the singleton observable criterion.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
noncomputable def criterionClass : Set (Value → ℝ) := {criterion}

/-- The value-space scalar criterion is Borel measurable.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem measurable_criterion : Measurable criterion :=
  measurable_power.comp measurable_fst

/-- The scalar criterion of the raw baseline is measurable and constant.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem measurable_criterion_eta0 : Measurable (criterion ∘ eta0) := by
  have heq : criterion ∘ eta0 = fun _ : Data => (1 : ℝ) := by
    funext z
    exact power_one
  rw [heq]
  exact measurable_const

/-- Every scalar row criterion is measurable despite the nonmeasurable raw row.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem measurable_criterion_row (n : ℕ) : Measurable (criterion ∘ row n) := by
  have heq : criterion ∘ row n = fun z : Data => power (scalarRow n z.2) := by
    rfl
  rw [heq]
  exact measurable_power.comp ((continuous_scalarRow n).measurable.comp measurable_snd)

private theorem envelope_nonneg (u : Value) : 0 ≤ envelope u := power_nonneg _

private theorem criterion_abs_le_envelope (u : Value) : |criterion u| ≤ envelope u := by
  exact le_of_eq (abs_of_nonneg (power_nonneg _))

private theorem criterion_row_one (z : Data) : criterion (row 1 z) = power (clamp z.2) := by
  change power (scalarRow 1 z.2) = _
  rw [scalarRow_one]

private theorem scalarRow_mem_late {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    scalarRow n t ∈ Icc (1 / 4 : ℝ) 1 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hs2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn0
  have hs : (4 / 3 : ℝ) ≤ Real.sqrt n := by nlinarith
  have ha0 : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.mpr hs0
  have ha : (Real.sqrt n)⁻¹ ≤ (3 / 4 : ℝ) := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4 / 3) hs
    norm_num [one_div] at hh ⊢
    exact hh
  have hc := clamp_mem t
  constructor
  · dsimp only [scalarRow]
    nlinarith [mul_nonneg ha0 hc.1]
  · dsimp only [scalarRow]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha0 (sub_nonpos.mpr hc.2)]

private theorem measurePreserving_snd : MeasurePreserving (Prod.snd : Data → ℝ) law uniform := by
  exact MeasureTheory.measurePreserving_snd

private theorem power_integrableOn_Ioo : IntegrableOn power (Ioo (0 : ℝ) 1) := by
  have hp : IntegrableOn (fun t : ℝ => t ^ (-3 / 4 : ℝ)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr
      (by norm_num)
  exact (integrableOn_congr_fun (s := Ioo (0 : ℝ) 1) (fun t ht => power_eq_rpow ht.1) measurableSet_Ioo).mpr hp

private theorem power_integrable_uniform : Integrable power uniform := by
  exact (integrableOn_Icc_iff_integrableOn_Ioo (μ := (volume : Measure ℝ))
    (f := power) (a := 0) (b := 1)).mpr power_integrableOn_Ioo

private theorem square_power_not_integrableOn_Ioo :
    ¬ IntegrableOn (fun t => power t ^ 2) (Ioo (0 : ℝ) 1) := by
  intro hi
  have heq : EqOn (fun t : ℝ => power t ^ 2)
      (fun t : ℝ => t ^ (-3 / 2 : ℝ)) (Ioo 0 1) := by
    intro t ht
    change power t ^ 2 = t ^ (-3 / 2 : ℝ)
    rw [power_eq_rpow ht.1, ← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]
    norm_num
  have hr := (integrableOn_congr_fun heq measurableSet_Ioo).mp hi
  have hbad := (intervalIntegral.integrableOn_Ioo_rpow_iff
    (by norm_num : (0 : ℝ) < 1)).mp hr
  norm_num at hbad

private theorem square_power_not_integrable_uniform :
    ¬ Integrable (fun t => power t ^ 2) uniform := by
  exact fun hi => square_power_not_integrableOn_Ioo
    ((integrableOn_Icc_iff_integrableOn_Ioo (μ := (volume : Measure ℝ))
      (f := fun t : ℝ => power t ^ 2) (a := 0) (b := 1)).mp hi)

private theorem power_clamp_ae : (fun t => power (clamp t)) =ᵐ[uniform] power := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [clamp_eq ht]

/-- The first positive row criterion is properly integrable under the actual law.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem criterion_row_one_integrable : Integrable (criterion ∘ row 1) law := by
  have hc : Integrable (fun t => power (clamp t)) uniform :=
    power_integrable_uniform.congr power_clamp_ae.symm
  have hp := measurePreserving_snd.integrable_comp_of_integrable hc
  simpa only [Function.comp_def, criterion_row_one] using hp

/-- The first positive row has infinite L2 norm under the actual law.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem criterion_row_one_eLpNorm_eq_top : eLpNorm (criterion ∘ row 1) 2 law = ⊤ := by
  have hc : eLpNorm (fun t => power (clamp t)) 2 uniform = ⊤ := by
    by_contra htop
    have hp : MemLp (fun t => power (clamp t)) 2 uniform :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.mpr htop)
    apply square_power_not_integrable_uniform
    exact hp.integrable_sq.congr (power_clamp_ae.mono fun t ht => congrArg (fun r => r ^ 2) ht)
  have heq : criterion ∘ row 1 = (fun t => power (clamp t)) ∘ Prod.snd := by
    funext z
    exact criterion_row_one z
  have hm : AEStronglyMeasurable (fun t : ℝ => power (clamp t)) uniform := by
    simpa only [Function.comp_def] using
      (measurable_power.comp continuous_clamp.measurable).aestronglyMeasurable
  have hnorm := eLpNorm_comp_measurePreserving
    (g := fun t : ℝ => power (clamp t)) (p := (2 : ℝ≥0∞)) hm measurePreserving_snd
  rw [heq]
  exact hnorm.trans hc

private theorem continuousOn_power_late : ContinuousOn power (Icc (1 / 4 : ℝ) 1) := by
  have hp : ContinuousOn (fun t : ℝ => Real.exp (Real.log t * (-3 / 4 : ℝ)))
      (Icc (1 / 4 : ℝ) 1) := by
    have hlog : ContinuousOn Real.log (Icc (1 / 4 : ℝ) 1) :=
      continuousOn_id.log (fun t ht => by
        change t ≠ (0 : ℝ)
        exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) ht.1))
    exact Real.continuous_exp.comp_continuousOn' (hlog.mul_const (-3 / 4 : ℝ))
  apply hp.congr
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  simp only [power, ite_eq_left ht0]

private theorem exists_uniform_late_bound : ∃ M : ℝ, 1 ≤ M ∧
    ∀ n : ℕ, 2 ≤ n → ∀ z : Data, |criterion (row n z)| ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn continuousOn_power_late
  refine ⟨max B 1, le_max_right _ _, ?_⟩
  intro n hn z
  have hh := (hB _ (scalarRow_mem_late hn z.2)).trans (le_max_left B 1)
  simpa only [criterion, row_fst, Real.norm_eq_abs] using hh

/-- Every ORIGINAL scalar row is properly L1, including the singular first row.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem criterion_row_integrable (n : ℕ) : Integrable (criterion ∘ row n) law := by
  by_cases hn0 : n = 0
  · subst n
    have hb : criterion ∘ eta0 = fun _ : Data => (1 : ℝ) := by
      funext z
      exact power_one
    rw [row_zero, hb]
    exact integrable_const _
  by_cases hn1 : n = 1
  · subst n
    exact criterion_row_one_integrable
  have hn : 2 ≤ n := by omega
  obtain ⟨M, _hM, hbound⟩ := exists_uniform_late_bound
  apply Integrable.of_bound (measurable_criterion_row n).aestronglyMeasurable M
  exact Eventually.of_forall fun z => by
    simpa only [Function.comp_def, Real.norm_eq_abs] using hbound n hn z

/-- Every ORIGINAL centered difference is properly L1; the first-row infinite
L2 norm does not rely on a default nonintegrable Bochner integral.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem difference_row_integrable (n : ℕ) :
    Integrable (criterion ∘ row n - criterion ∘ eta0) law := by
  have hb : criterion ∘ eta0 = fun _ : Data => (1 : ℝ) := by
    funext z
    exact power_one
  rw [hb]
  exact (criterion_row_integrable n).sub (integrable_const _)

/-- The ORIGINAL envelope has an eventual L2 bound; no all-n bound is claimed.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem envelope_eventually_eLpNorm_bounded : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    eLpNorm (envelope ∘ row n) 2 law ≤ ENNReal.ofReal C := by
  obtain ⟨M, hM, hbound⟩ := exists_uniform_late_bound
  refine ⟨M, (eventually_ge_atTop 2).mono fun n hn => ?_⟩
  calc eLpNorm (envelope ∘ row n) 2 law ≤ eLpNorm (fun _ : Data => M) 2 law := by
        apply eLpNorm_mono_real (measurable_criterion_row n).aestronglyMeasurable
        intro z
        simpa only [Function.comp_def, Real.norm_eq_abs] using hbound n hn z
    _ = ENNReal.ofReal M := by
        rw [eLpNorm_const' M (by norm_num) (by norm_num)]
        simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by linarith : 0 ≤ M)]

private theorem tendsto_scalarRow (t : ℝ) : Tendsto (fun n => scalarRow n t) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [scalarRow, zero_mul, add_zero] using hc.add (hi.mul_const (clamp t - 1))

private theorem tendsto_criterion_row (z : Data) :
    Tendsto (fun n => criterion (row n z)) atTop (𝓝 1) := by
  have hc : ContinuousAt power 1 := by
    have he : power =ᶠ[𝓝 (1 : ℝ)]
        (fun t => Real.exp (Real.log t * (-3 / 4 : ℝ))) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
      exact ite_eq_left ht
    exact ((Real.continuous_exp.continuousAt.comp
      ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).mul_const _))).congr he.symm
  simpa only [criterion, Function.comp_def, row_fst, power_one] using
    hc.tendsto.comp (tendsto_scalarRow z.2)

private theorem tendsto_real_squared_risk :
    Tendsto (fun n => ∫ z, (criterion (row n z) - criterion (eta0 z)) ^ 2 ∂law)
      atTop (𝓝 0) := by
  obtain ⟨M, hM, hbound⟩ := exists_uniform_late_bound
  have hD : Tendsto
      (fun n => ∫ z, (criterion (row n z) - criterion (eta0 z)) ^ 2 ∂law)
      atTop (𝓝 (∫ _ : Data, (0 : ℝ) ∂law)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : Data => (M + 1) ^ 2)
    · exact Eventually.of_forall fun n => by
        have hm : Measurable (fun z : Data =>
            (criterion (row n z) - criterion (eta0 z)) ^ 2) := by
          simpa only [Function.comp_def, Pi.sub_apply] using
            (((measurable_criterion_row n).sub measurable_criterion_eta0).pow_const (2 : ℕ))
        exact hm.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact Eventually.of_forall fun z => by
        have hz := hbound n hn z
        have he : criterion (eta0 z) = 1 := power_one
        rw [he, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hh : |criterion (row n z) - 1| ≤ M + 1 := by
          have htri := abs_sub (criterion (row n z)) (1 : ℝ)
          simp only [abs_one] at htri
          linarith
        nlinarith [sq_abs (criterion (row n z) - 1),
          abs_nonneg (criterion (row n z) - 1)]
    · exact integrable_const _
    · exact Eventually.of_forall fun z => by
        have he : criterion (eta0 z) = 1 := power_one
        have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
        simpa only [he, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
          ((tendsto_criterion_row z).sub hc).pow 2
  simpa only [integral_zero] using hD

private theorem pMeasurable_singleton {f : Data → ℝ} (hf : Measurable f) :
    IsPMeasurableClass law ({f} : Set (Data → ℝ)) := by
  apply IsPointwiseMeasurable.isPMeasurableClass
  refine ⟨?_, {f}, subset_rfl, countable_singleton _, ?_⟩
  · intro g hg
    have hg' : g = f := mem_singleton_iff.mp hg
    exact hg' ▸ hf
  · intro g hg
    refine ⟨fun _ => g, (fun _ => hg), fun _ => tendsto_const_nhds⟩

private theorem difference_pMeasurable (n : ℕ) : IsPMeasurableClass law
    ((fun φ => φ ∘ row n - φ ∘ eta0) '' criterionClass) := by
  simp only [criterionClass, image_singleton]
  exact pMeasurable_singleton
    ((measurable_criterion_row n).sub measurable_criterion_eta0)

private theorem squared_difference_pMeasurable (n : ℕ) : IsPMeasurableClass law
    ((fun f z => f z ^ 2) '' ((fun φ => φ ∘ row n - φ ∘ eta0) '' criterionClass)) := by
  simp only [criterionClass, image_singleton]
  exact pMeasurable_singleton
    (((measurable_criterion_row n).sub measurable_criterion_eta0).pow_const 2)

private theorem criterionClass_measurable : ∀ φ ∈ criterionClass, Measurable φ := by
  intro φ hφ
  have hφ' : φ = criterion := mem_singleton_iff.mp hφ
  exact hφ' ▸ measurable_criterion

private theorem coveringEntropy_finite : finitelyDiscreteCoveringEntropyIntegral criterionClass
    criterionClass_measurable envelope measurable_criterion 1 ≠ ⊤ := by
  let S : Submodule ℝ (Value → ℝ) := Submodule.span ℝ {criterion}
  have : FiniteDimensional ℝ S := inferInstance
  have hsub : criterionClass ⊆ S := by
    intro f hf
    exact Submodule.subset_span hf
  have hvc := isVCSubgraph_of_subset_finiteDimensional S hsub
  have hbound : ∀ f ∈ criterionClass, ∀ u, |f u| ≤ envelope u := by
    intro f hf u
    have hf' : f = criterion := mem_singleton_iff.mp hf
    rw [hf']
    exact criterion_abs_le_envelope u
  have hlim := tendsto_uniformEntropyIntegral_of_isVCClass hvc
    criterionClass_measurable measurable_criterion hbound
  have hJ := uniformEntropyIntegral_ne_top_of_tendsto hlim (1 / 2)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (by norm_num) hJ⟩)
    (finitelyDiscreteCoveringEntropyIntegral_le criterionClass
      criterionClass_measurable measurable_criterion 1)

private theorem envelope_baseline_eLpNorm_finite : eLpNorm (envelope ∘ eta0) 2 law ≠ ⊤ := by
  have heq : envelope ∘ eta0 = fun _ : Data => (1 : ℝ) := by
    funext z
    exact power_one
  rw [heq, eLpNorm_const' (1 : ℝ) (by norm_num) (by norm_num)]
  simp

private theorem envelope_lindeberg {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < envelope (row n z)}.indicator
        (fun z => ENNReal.ofReal (envelope (row n z) ^ 2)) z ∂law) atTop (𝓝 0) := by
  obtain ⟨M, _hM, hbound⟩ := exists_uniform_late_bound
  have ht : Tendsto (fun n : ℕ => ε * Real.sqrt n) atTop atTop :=
    Tendsto.const_mul_atTop' hε (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have heq : (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < envelope (row n z)}.indicator
        (fun z => ENNReal.ofReal (envelope (row n z) ^ 2)) z ∂law) =ᶠ[atTop]
      (fun _ : ℕ => (0 : ℝ≥0∞)) := by
    filter_upwards [eventually_ge_atTop 2, (tendsto_atTop.1 ht) M] with n hn hnt
    have hnone : {z | ε * Real.sqrt n < envelope (row n z)} = (∅ : Set Data) := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact (not_lt_of_ge ((le_abs_self _).trans ((hbound n hn z).trans hnt))) hz
    simp only [hnone, indicator_empty, lintegral_zero]
  exact tendsto_const_nhds.congr' heq.symm

private theorem tendsto_class_real_risk : Tendsto (fun n => ⨆ φ : criterionClass,
    ∫ z, (φ.1 (row n z) - φ.1 (eta0 z)) ^ 2 ∂law) atTop (𝓝 0) := by
  have : Nonempty criterionClass := ⟨⟨criterion, mem_singleton _⟩⟩
  have heq : (fun n => ⨆ φ : criterionClass,
      ∫ z, (φ.1 (row n z) - φ.1 (eta0 z)) ^ 2 ∂law) =
      (fun n => ∫ z, (criterion (row n z) - criterion (eta0 z)) ^ 2 ∂law) := by
    funext n
    have hfun : (fun φ : criterionClass =>
        ∫ z, (φ.1 (row n z) - φ.1 (eta0 z)) ^ 2 ∂law) =
        (fun _ : criterionClass =>
          ∫ z, (criterion (row n z) - criterion (eta0 z)) ^ 2 ∂law) := by
      funext φ
      rw [show φ.1 = criterion from mem_singleton_iff.mp φ.2]
    rw [hfun, ciSup_const]
  rw [heq]
  exact tendsto_real_squared_risk

/-- An actual singular Uniform criterion on a bounded nonmeasurable raw path
satisfies the NEW eventual/source consumer on the SAME arbitrary iid sample.
The first positive row has infinite envelope L2 norm. No convergence, entropy,
integrability, or Lindeberg outcome is assumed. Observable source refinement of
van der Vaart and Wellner (2023), Lemma 3.13.14, p.575; condition(i) of Theorem
3.13.9, p.572, with the standing measurability conventions on pp.569–570. -/
theorem tendsto_measure_sup_criterion_path {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ℕ → Ω → Data}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = law) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | x <
      |empProc law (criterion ∘ row n - criterion ∘ eta0) (fun i : Fin n => X i ω)|})
      atTop (𝓝 0) := by
  have hm0 : ∀ φ ∈ criterionClass, Measurable (φ ∘ eta0) := by
    intro φ hφ
    rw [show φ = criterion from mem_singleton_iff.mp hφ]
    exact measurable_criterion_eta0
  have hmn : ∀ n, ∀ φ ∈ criterionClass, Measurable (φ ∘ row n) := by
    intro n φ hφ
    rw [show φ = criterion from mem_singleton_iff.mp hφ]
    exact measurable_criterion_row n
  have hbound : ∀ φ ∈ criterionClass, ∀ u, |φ u| ≤ envelope u := by
    intro φ hφ u
    rw [show φ = criterion from mem_singleton_iff.mp hφ]
    exact criterion_abs_le_envelope u
  have hmain := ObservableComposition.tendsto_measure_sup_empProc_comp_perturbedPath
    law μ hX hind hlaw criterionClass_measurable measurable_criterion envelope_nonneg
    hbound coveringEntropy_finite eta0 direction hm0 hmn measurable_criterion_eta0
    measurable_criterion_row difference_pMeasurable squared_difference_pMeasurable
    envelope_baseline_eLpNorm_finite envelope_eventually_eLpNorm_bounded
    (fun _ hε => envelope_lindeberg hε) tendsto_class_real_risk hx
  simpa only [criterionClass, row, Set.mem_singleton_iff, exists_eq_left] using hmain

/-- The canonical iid sample obeys the same ORIGINAL centered outer-event limit.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem tendsto_canonical_outer_event {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => canonLaw law {ω | x <
      |empProc law (criterion ∘ row n - criterion ∘ eta0)
        (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0) := by
  exact tendsto_measure_sup_criterion_path (canonLaw law) measurable_canonSample
    (iIndepFun_canonSample _) (fun i => map_canonSample law i) hx

/-- The statistic is the ORIGINAL empirical process with the actual population center.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
noncomputable def remainder (n : ℕ) (ω : ℕ → Data) : ℝ :=
  empProc law (criterion ∘ row n - criterion ∘ eta0) (fun i : Fin n => ω i)

/-- The ORIGINAL statistic is zero at n=0 by its numeric convention.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem remainder_zero (ω : ℕ → Data) : remainder 0 ω = 0 := by
  simp [remainder, empProc]

/-- Each actual finite-row statistic is measurable from scalar observability.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem measurable_remainder (n : ℕ) : Measurable (remainder n) := by
  exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
    (((measurable_criterion_row n).sub measurable_criterion_eta0).comp
      (measurable_pi_apply (i : ℕ))).sub measurable_const)

private theorem remainder_one (ω : ℕ → Data) : remainder 1 ω =
    power (clamp (ω 0).2) - ∫ z, criterion (row 1 z) ∂law := by
  have hi : Integrable (fun z => criterion (row 1 z)) law := criterion_row_one_integrable
  have hbPoint (z : Data) : criterion (eta0 z) = 1 := power_one
  have hm : (∫ z, criterion (row 1 z) - criterion (eta0 z) ∂law) =
      (∫ z, criterion (row 1 z) ∂law) - 1 := by
    simp_rw [hbPoint]
    exact (integral_sub hi (integrable_const (1 : ℝ))).trans (by simp)
  simp only [remainder, empProc, Nat.cast_one, Real.sqrt_one, inv_one, one_mul,
    Fin.sum_univ_one, Pi.sub_apply, Function.comp_apply, Fin.val_zero]
  change criterion (row 1 (ω 0)) - criterion (eta0 (ω 0)) -
    (∫ z, criterion (row 1 z) - criterion (eta0 z) ∂law) = _
  rw [hm, hbPoint (ω 0), criterion_row_one]
  ring

private theorem map_first_uniform :
    (canonLaw law).map (fun ω : ℕ → Data => (ω 0).2) = uniform := by
  calc (canonLaw law).map (fun ω : ℕ → Data => (ω 0).2) =
      ((canonLaw law).map (canonSample 0)).map Prod.snd := by
        exact (Measure.map_map measurable_snd (measurable_canonSample 0)).symm
    _ = uniform := by rw [map_canonSample, measurePreserving_snd.map_eq]

private theorem positive_first_interval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    0 < canonLaw law {ω : ℕ → Data | (ω 0).2 ∈ Ioo a b} := by
  have hm : Measurable (fun ω : ℕ → Data => (ω 0).2) :=
    measurable_snd.comp (measurable_canonSample 0)
  have he := Measure.map_apply (μ := canonLaw law) (s := Ioo a b) hm measurableSet_Ioo
  rw [map_first_uniform] at he
  change 0 < canonLaw law ((fun ω : ℕ → Data => (ω 0).2) ⁻¹' Ioo a b)
  rw [← he]
  change 0 < volume.restrict (Icc (0 : ℝ) 1) (Ioo a b)
  rw [Measure.restrict_apply measurableSet_Ioo]
  have hsub : Ioo a b ⊆ Icc (0 : ℝ) 1 := fun _ ht =>
    ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
  rw [inter_eq_left.mpr hsub, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- A deterministic threshold separates two positive-probability first-row events.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
noncomputable def firstThreshold : ℝ :=
  power (1 / 4) - ∫ z, criterion (row 1 z) ∂law

/-- Both strict threshold events have positive actual first-row probability.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem first_row_both_events_positive :
    0 < canonLaw law {ω | firstThreshold < remainder 1 ω} ∧
      0 < canonLaw law {ω | remainder 1 ω < firstThreshold} := by
  constructor
  · apply lt_of_lt_of_le (positive_first_interval (a := 0) (b := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num))
    apply measure_mono
    intro ω hω
    change (ω 0).2 ∈ Ioo (0 : ℝ) (1 / 4) at hω
    change firstThreshold < remainder 1 ω
    rw [remainder_one]
    dsimp only [firstThreshold]
    rw [clamp_eq ⟨hω.1.le, by linarith [hω.2]⟩]
    have hp : power (1 / 4) < power (ω 0).2 := by
      rw [power_eq_rpow (by norm_num), power_eq_rpow hω.1]
      exact Real.rpow_lt_rpow_of_neg hω.1 hω.2 (by norm_num)
    exact sub_lt_sub_right hp _
  · apply lt_of_lt_of_le (positive_first_interval (a := 1 / 2) (b := 1)
      (by norm_num) (by norm_num) (by norm_num))
    apply measure_mono
    intro ω hω
    change (ω 0).2 ∈ Ioo (1 / 2 : ℝ) 1 at hω
    change remainder 1 ω < firstThreshold
    have ht : (1 / 4 : ℝ) < (ω 0).2 := by linarith [hω.1]
    rw [remainder_one]
    dsimp only [firstThreshold]
    rw [clamp_eq ⟨by linarith [hω.1], hω.2.le⟩]
    have hp : power (ω 0).2 < power (1 / 4) := by
      rw [power_eq_rpow (by linarith [hω.1]), power_eq_rpow (by norm_num)]
      exact Real.rpow_lt_rpow_of_neg (by norm_num) ht (by norm_num)
    exact sub_lt_sub_right hp _

/-- The actual first-row statistic is not almost everywhere constant.
Concrete example for the observable refinement of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575; standing conditions pp.569–570. -/
theorem first_row_not_ae_constant :
    ¬ ∃ a : ℝ, ∀ᵐ ω ∂canonLaw law, remainder 1 ω = a := by
  rintro ⟨a, ha⟩
  have hpos := first_row_both_events_positive
  by_cases hA : a ≤ firstThreshold
  · have hz : canonLaw law {ω | firstThreshold < remainder 1 ω} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      exact ha.mono fun ω hω => by
        simpa only [Set.mem_ofPred_eq, hω] using not_lt_of_ge hA
    exact (ne_of_gt hpos.1) hz
  · have hz : canonLaw law {ω | remainder 1 ω < firstThreshold} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      exact ha.mono fun ω hω => by
        simpa only [Set.mem_ofPred_eq, hω] using not_lt_of_ge (not_le.mp hA).le
    exact (ne_of_gt hpos.2) hz

end EmpiricalProcess.ObservableCompositionExample
