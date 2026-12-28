/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalObservableInputs
import EmpiricalProcess.Probability.KleinRio
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# A linear raw-profile family with observable scalar criteria

For the observable-input form of van der Vaart and Wellner (2023),
Lemma 3.13.15, p. 576, visible fair-Bool data are paired with a fresh hidden
coordinate carrying the trivial sigma-field. The entire linear profile family
has measurable sine criteria. Its raw base and hidden direction are not
measurable vector-valued maps. No null hidden-coordinate event is presumed.
-/

namespace EmpiricalProcess.ObservableExample

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-- A fresh hidden two-point coordinate. Its sigma-field below is trivial. -/
structure Hidden where
  down : Bool

instance hiddenMeasurableSpace : MeasurableSpace Hidden := ⊥

abbrev Data := Bool × Hidden

def visible (z : Data) : ℝ := if z.1 then 1 else 0

def hiddenValue (u : Hidden) : ℝ := if u.down then 1 else 0

noncomputable def law : Measure Data :=
  KleinRio.fairCoin.prod (Measure.dirac (⟨false⟩ : Hidden))

instance lawProbability : IsProbabilityMeasure law := by
  unfold law
  infer_instance

def profile : (ℝ × ℝ) →ₗ[ℝ] (Data → ℝ × ℝ) where
  toFun c z := (c.1 * visible z, c.2 * hiddenValue z.2)
  map_add' c d := by
    funext z
    apply Prod.ext <;> simp [add_mul]
  map_smul' a c := by
    funext z
    apply Prod.ext <;> simp [smul_eq_mul, mul_assoc]

noncomputable def eta0 : Data → ℝ × ℝ := profile (1 / 4, 1)

noncomputable def criterion (_t : Unit) (u : ℝ × ℝ) : ℝ := Real.sin u.1

noncomputable def localParameter (_n : ℕ) (omega : ℕ → Data) : ℝ × ℝ :=
  ((1 + visible (omega 0)) / 4, 1)

private theorem measurable_visible : Measurable visible :=
  (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else 0)).comp measurable_fst

private theorem norm_profile_le (c : ℝ × ℝ) (z : Data) : ‖profile c z‖ ≤ ‖c‖ := by
  rcases z with ⟨b, ⟨u⟩⟩
  cases b <;> cases u <;>
    simp [profile, visible, hiddenValue, Prod.norm_def]

private theorem profile_nonexpansive (c d : ℝ × ℝ) (z : Data) :
    ‖profile c z - profile d z‖ ≤ dist c d := by
  simpa only [map_sub, Pi.sub_apply, dist_eq_norm] using norm_profile_le (c - d) z

private theorem hiddenValue_not_measurable : ¬ Measurable hiddenValue := by
  intro hm
  obtain ⟨c, hc⟩ := eq_const_of_measurable_bot hm
  have ht := congrFun hc (⟨true⟩ : Hidden)
  have hf := congrFun hc (⟨false⟩ : Hidden)
  norm_num [hiddenValue] at ht hf
  linarith

theorem eta0_not_measurable : ¬ Measurable eta0 := by
  intro hm
  have hs : Measurable (fun u : Hidden => (false, u) : Hidden → Data) :=
    measurable_const.prodMk measurable_id
  apply hiddenValue_not_measurable
  simpa [eta0, profile, Function.comp_def] using measurable_snd.comp (hm.comp hs)

theorem profile_hidden_not_measurable : ¬ Measurable (profile (0, 1)) := by
  intro hm
  have hs : Measurable (fun u : Hidden => (false, u) : Hidden → Data) :=
    measurable_const.prodMk measurable_id
  apply hiddenValue_not_measurable
  simpa [profile, Function.comp_def] using measurable_snd.comp (hm.comp hs)

private theorem measurable_criterion_profile (c : ℝ × ℝ) (t : Unit) :
    Measurable (fun z => criterion t (profile c z)) := by
  exact Real.measurable_sin.comp (measurable_const.mul measurable_visible)

private theorem measurable_criterion_local (n : ℕ) (c : ℝ × ℝ) (t : Unit) :
    Measurable (fun z => criterion t (eta0 z + (Real.sqrt n)⁻¹ • profile c z)) := by
  change Measurable (fun z => Real.sin
    ((1 / 4 : ℝ) * visible z + (Real.sqrt n)⁻¹ * (c.1 * visible z)))
  exact Real.measurable_sin.comp ((measurable_const.mul measurable_visible).add
    (measurable_const.mul (measurable_const.mul measurable_visible)))

private theorem lipschitzWith_criterion (t : Unit) : LipschitzWith 1 (criterion t) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  calc dist (criterion t u) (criterion t v) ≤ dist u.1 v.1 := by
        simpa only [criterion, NNReal.coe_one, one_mul] using
          Real.lipschitzWith_sin.dist_le_mul u.1 v.1
    _ ≤ (1 : NNReal) * dist u v := by
        simp only [NNReal.coe_one, one_mul, dist_eq_norm, Prod.norm_def]
        exact le_max_left _ _

private theorem abs_criterion_le_one (t : Unit) (u : ℝ × ℝ) : |criterion t u| ≤ 1 :=
  Real.abs_sin_le_one _

private theorem coveringEntropy_ne_top (A : Set (ℝ × ℝ)) :
    finitelyDiscreteCoveringEntropyIntegral
      (range fun t => fun u : A => criterion t u)
      (by
        rintro _ ⟨t, rfl⟩
        exact (lipschitzWith_criterion t).continuous.measurable.comp measurable_subtypeVal)
      (fun _ => (1 : ℝ)) measurable_const 1 ≠ ⊤ := by
  let Phi := range fun t => fun u : A => criterion t u
  let S : Submodule ℝ (A → ℝ) := Submodule.span ℝ {fun u : A => criterion () u}
  have : FiniteDimensional ℝ S := inferInstance
  have hsub : Phi ⊆ S := by
    rintro _ ⟨t, rfl⟩
    cases t
    exact Submodule.subset_span (by simp)
  have hm : ∀ f ∈ Phi, Measurable f := by
    rintro _ ⟨t, rfl⟩
    exact (lipschitzWith_criterion t).continuous.measurable.comp measurable_subtypeVal
  have hb : ∀ f ∈ Phi, ∀ u, |f u| ≤ (1 : ℝ) := by
    rintro _ ⟨t, rfl⟩ u
    exact abs_criterion_le_one t u
  have hvc := isVCSubgraph_of_subset_finiteDimensional S hsub
  have hlim := tendsto_uniformEntropyIntegral_of_isVCClass hvc hm measurable_const hb
  have hj := uniformEntropyIntegral_ne_top_of_tendsto hlim (1 / 2)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (by norm_num) hj⟩)
    (finitelyDiscreteCoveringEntropyIntegral_le Phi hm measurable_const 1)

private theorem map_fst_law : law.map Prod.fst = KleinRio.fairCoin := by
  simp [law, Measure.map_fst_prod]

private theorem measurable_localParameter (n : ℕ) : Measurable (localParameter n) := by
  exact ((measurable_const.add
    (measurable_visible.comp (measurable_canonSample (𝒳 := Data) 0))).div_const 4).prodMk
      measurable_const

/-- The actual same-sample local-parameter law. -/
noncomputable def parameterLaw : Measure (ℝ × ℝ) :=
  (canonLaw law).map (localParameter 0)

instance parameterLawProbability : IsProbabilityMeasure parameterLaw := by
  unfold parameterLaw
  infer_instance

private theorem weakConv_localParameter :
    WeakConv (fun _ : ℕ => canonLaw law) localParameter atTop parameterLaw := by
  intro f
  rw [parameterLaw, integral_map (measurable_localParameter 0).aemeasurable
    f.continuous.aestronglyMeasurable]
  have he : outerExp (canonLaw law) (fun omega => f (localParameter 0 omega)) =
      ∫ omega, f (localParameter 0 omega) ∂canonLaw law :=
    outerExp_eq_integral (isBoundedMap_comp f (localParameter 0))
      (f.continuous.measurable.comp (measurable_localParameter 0))
  rw [← he]
  exact tendsto_const_nhds

private theorem parameterLaw_compactMass (eps : ℝ) (heps : 0 < eps) :
    ∃ A ∈ {A : Set (ℝ × ℝ) | IsCompact A},
      ENNReal.ofReal (1 - eps) ≤ parameterLaw A := by
  let A := closedBall (0 : ℝ × ℝ) 2
  have hA : IsCompact A := isCompact_closedBall _ _
  have hmem : ∀ omega, localParameter 0 omega ∈ A := by
    intro omega
    cases hb : (omega 0).1 <;>
      norm_num [A, localParameter, visible, hb, mem_closedBall, dist_eq_norm, Prod.norm_def]
  have hpre : (localParameter 0) ⁻¹' A = univ := by
    ext omega
    simp only [mem_preimage, mem_univ, iff_true]
    exact hmem omega
  have hmass : parameterLaw A = 1 := by
    rw [parameterLaw, Measure.map_apply (measurable_localParameter 0) hA.measurableSet,
      hpre, measure_univ]
  refine ⟨A, hA, ?_⟩
  rw [hmass]
  calc ENNReal.ofReal (1 - eps) ≤ ENNReal.ofReal 1 :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = 1 := by norm_num

/-- The original coefficient estimator in the linear raw-profile family. -/
noncomputable def coefficientEstimator (n : ℕ) (omega : ℕ → Data) : ℝ × ℝ :=
  (1 / 4, 1) + (Real.sqrt n)⁻¹ • localParameter n omega

/-- The original signed empirical remainder, including the zero-size convention. -/
noncomputable def remainder (n : ℕ) (omega : ℕ → Data) : ℝ :=
  empProc law ((fun z => criterion () (profile (coefficientEstimator n omega) z)) -
    fun z => criterion () (eta0 z)) (fun i : Fin n => omega i)

private theorem integrable_criterion_profile (c : ℝ × ℝ) (t : Unit) :
    Integrable (fun z => criterion t (profile c z)) law :=
  Integrable.of_bound (measurable_criterion_profile c t).aestronglyMeasurable 1
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact abs_criterion_le_one t _)

/-- All inputs of the observable source frontend are derived for the original
coarse-sigma data and the nonmeasurable raw-profile family. -/
theorem tendsto_measure_remainder {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => canonLaw law {omega | x < |remainder n omega|}) atTop (𝓝 0) := by
  have h := RandomEmpirical.tendsto_measure_sup_empProc_comp_observable_weakConv
    (μ := canonLaw law) (obs := canonSample)
    measurable_canonSample (iIndepFun_canonSample _) (identDistrib_canonSample _)
    lipschitzWith_criterion abs_criterion_le_one (fun A _ => coveringEntropy_ne_top A)
    (η₀ := eta0) (measurable_criterion_profile (1 / 4, 1))
    ⟨‖((1 / 4, 1) : ℝ × ℝ)‖, fun z => norm_profile_le _ z⟩
    (ev := fun c z => profile c z) profile_nonexpansive measurable_criterion_local
    (𝒦 := {A : Set (ℝ × ℝ) | IsCompact A}) (fun A hA => hA)
    (fun c _ => ⟨‖c‖, norm_profile_le c⟩)
    weakConv_localParameter parameterLaw_compactMass hx
  simpa only [map_canonSample, remainder, coefficientEstimator, map_add, map_smul,
    Pi.add_apply, Pi.smul_apply, eta0, criterion, canonSample, exists_const] using h

theorem remainder_zero (omega : ℕ → Data) : remainder 0 omega = 0 := by
  simp [remainder, empProc]

private theorem measure_first_visible (b : Bool) :
    canonLaw law {omega | (omega 0).1 = b} = 1 / 2 := by
  have hm : Measurable (fun omega : ℕ → Data => (omega 0).1) :=
    measurable_fst.comp (measurable_canonSample (𝒳 := Data) 0)
  have hmap : (canonLaw law).map (fun omega => (omega 0).1) = KleinRio.fairCoin := by
    calc (canonLaw law).map (fun omega => (omega 0).1) =
        ((canonLaw law).map (canonSample 0)).map Prod.fst :=
          (Measure.map_map measurable_fst (measurable_canonSample (𝒳 := Data) 0)).symm
      _ = KleinRio.fairCoin := by rw [map_canonSample, map_fst_law]
  have he := Measure.map_apply (μ := canonLaw law) hm (measurableSet_singleton b)
  rw [hmap] at he
  have hs : (fun omega : ℕ → Data => (omega 0).1) ⁻¹' {b} =
      {omega | (omega 0).1 = b} := by ext omega; simp
  rw [hs] at he
  rw [← he]
  cases b <;> simp [KleinRio.fairCoin]

theorem measure_parameter_branches (n : ℕ) :
    canonLaw law {omega | localParameter n omega = ((1 / 4, 1) : ℝ × ℝ)} = 1 / 2 ∧
      canonLaw law {omega | localParameter n omega = ((1 / 2, 1) : ℝ × ℝ)} = 1 / 2 := by
  have hfalse : {omega | localParameter n omega = ((1 / 4, 1) : ℝ × ℝ)} =
      {omega | (omega 0).1 = false} := by
    ext omega
    cases hb : (omega 0).1 <;> norm_num [localParameter, visible, hb]
  have htrue : {omega | localParameter n omega = ((1 / 2, 1) : ℝ × ℝ)} =
      {omega | (omega 0).1 = true} := by
    ext omega
    cases hb : (omega 0).1 <;> norm_num [localParameter, visible, hb]
  rw [hfalse, htrue]
  exact ⟨measure_first_visible false, measure_first_visible true⟩

private theorem integral_visible_sine (a : ℝ) :
    ∫ z, Real.sin (a * visible z) ∂law = Real.sin a / 2 := by
  have hm : Measurable (fun b : Bool => Real.sin (a * (if b then 1 else 0))) :=
    measurable_of_countable _
  have he := integral_map (μ := law) measurable_fst.aemeasurable hm.aestronglyMeasurable
  rw [map_fst_law, KleinRio.integral_fairCoin] at he
  simpa [visible] using he.symm

private noncomputable def level (n : ℕ) (omega : ℕ → Data) : ℝ :=
  1 / 4 + (Real.sqrt n)⁻¹ * ((1 + visible (omega 0)) / 4)

private theorem remainder_eq (n : ℕ) (omega : ℕ → Data) :
    remainder n omega = empProc law
      ((fun z => Real.sin (level n omega * visible z)) -
        fun z => Real.sin ((1 / 4 : ℝ) * visible z))
      (fun i : Fin n => omega i) := rfl

theorem remainder_one_false {omega : ℕ → Data} (hb : (omega 0).1 = false) :
    remainder 1 omega = -(Real.sin (1 / 2) - Real.sin (1 / 4)) / 2 := by
  have hi (a : ℝ) : Integrable (fun z => Real.sin (a * visible z)) law :=
    integrable_criterion_profile (a, 0) ()
  rw [remainder_eq, empProc_eq_sqrt_mul]
  simp only [Pi.sub_apply]
  rw [integral_sub (hi _) (hi _), integral_visible_sine, integral_visible_sine]
  norm_num [level, visible, hb]; ring

theorem remainder_one_true {omega : ℕ → Data} (hb : (omega 0).1 = true) :
    remainder 1 omega = (Real.sin (3 / 4) - Real.sin (1 / 4)) / 2 := by
  have hi (a : ℝ) : Integrable (fun z => Real.sin (a * visible z)) law :=
    integrable_criterion_profile (a, 0) ()
  rw [remainder_eq, empProc_eq_sqrt_mul]
  simp only [Pi.sub_apply]
  rw [integral_sub (hi _) (hi _), integral_visible_sine, integral_visible_sine]
  norm_num [level, visible, hb]; ring

private theorem sin_half_sub_quarter_pos : 0 < Real.sin (1 / 2) - Real.sin (1 / 4) := by
  have hq : (1 / 4 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_gt_three]
  have hh : (1 / 2 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_gt_three]
  exact sub_pos.2 (Real.strictMonoOn_sin hq hh (by norm_num))

private theorem sin_three_quarters_sub_quarter_pos :
    0 < Real.sin (3 / 4) - Real.sin (1 / 4) := by
  have hq : (1 / 4 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_gt_three]
  have hh : (3 / 4 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_gt_three]
  exact sub_pos.2 (Real.strictMonoOn_sin hq hh (by norm_num))

theorem measure_remainder_one_positive_and_negative :
    canonLaw law {omega | 0 < remainder 1 omega} = 1 / 2 ∧
      canonLaw law {omega | remainder 1 omega < 0} = 1 / 2 := by
  have hpos : {omega | 0 < remainder 1 omega} = {omega | (omega 0).1 = true} := by
    ext omega
    by_cases hb : (omega 0).1 = true
    · have hp : 0 < remainder 1 omega := by
        rw [remainder_one_true hb]
        linarith [sin_three_quarters_sub_quarter_pos]
      exact iff_of_true hp hb
    · have hf := Bool.eq_false_of_not_eq_true hb
      have hp : ¬ 0 < remainder 1 omega := by
        rw [remainder_one_false hf]
        linarith [sin_half_sub_quarter_pos]
      exact iff_of_false hp hb
  have hneg : {omega | remainder 1 omega < 0} = {omega | (omega 0).1 = false} := by
    ext omega
    by_cases hb : (omega 0).1 = false
    · have hn : remainder 1 omega < 0 := by
        rw [remainder_one_false hb]
        linarith [sin_half_sub_quarter_pos]
      exact iff_of_true hn hb
    · have ht := Bool.eq_true_of_not_eq_false hb
      have hn : ¬ remainder 1 omega < 0 := by
        rw [remainder_one_true ht]
        linarith [sin_three_quarters_sub_quarter_pos]
      exact iff_of_false hn hb
  rw [hpos, hneg]
  exact ⟨measure_first_visible true, measure_first_visible false⟩

/-- Bounded vector-valued raw profiles, with the uniform norm. Their Borel
sigma-field is unrelated to measurability in the data argument. -/
abbrev RawProfiles := lp (fun _ : Data => ℝ × ℝ) ∞

noncomputable instance rawProfilesMeasurableSpace : MeasurableSpace RawProfiles := borel _

instance rawProfilesBorelSpace : BorelSpace RawProfiles := ⟨rfl⟩

private noncomputable def boundedProfile : (ℝ × ℝ) →ₗ[ℝ] RawProfiles where
  toFun c := ⟨profile c, memℓp_infty_iff.2 ⟨‖c‖, by
    rintro _ ⟨z, rfl⟩
    exact norm_profile_le c z⟩⟩
  map_add' c d := by
    apply lp.ext
    change profile (c + d) = profile c + profile d
    exact profile.map_add c d
  map_smul' a c := by
    apply lp.ext
    change profile (a • c) = a • profile c
    exact profile.map_smul a c

private theorem norm_boundedProfile_le (c : ℝ × ℝ) : ‖boundedProfile c‖ ≤ ‖c‖ :=
  lp.norm_le_of_forall_le (norm_nonneg c) (norm_profile_le c)

/-- The entire Banach coefficient space embeds linearly into bounded raw profiles. -/
noncomputable def embedding : (ℝ × ℝ) →L[ℝ] RawProfiles :=
  boundedProfile.mkContinuous 1 (fun c => by simpa only [one_mul] using norm_boundedProfile_le c)

theorem embedding_apply (c : ℝ × ℝ) (z : Data) : embedding c z = profile c z := rfl

theorem norm_embedding (c : ℝ × ℝ) : ‖embedding c‖ = ‖c‖ := by
  apply le_antisymm (norm_boundedProfile_le c)
  have hc : embedding c ((true, ⟨true⟩) : Data) = c := by
    simp [embedding_apply, profile, visible, hiddenValue]
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (embedding c) ((true, ⟨true⟩) : Data)
  rwa [hc] at h

theorem isometry_embedding : Isometry embedding := by
  rw [isometry_iff_dist_eq]
  intro c d
  calc dist (embedding c) (embedding d) = ‖embedding (c - d)‖ := by
        rw [map_sub, dist_eq_norm]
    _ = ‖c - d‖ := norm_embedding _
    _ = dist c d := by rw [dist_eq_norm]

/-- The original raw estimator as a random bounded profile, in its actual norm. -/
noncomputable def rawEstimator (n : ℕ) (omega : ℕ → Data) : RawProfiles :=
  embedding (1 / 4, 1) + (Real.sqrt n)⁻¹ • embedding (localParameter n omega)

theorem rawEstimator_apply (n : ℕ) (omega : ℕ → Data) (z : Data) :
    rawEstimator n omega z = profile (coefficientEstimator n omega) z := by
  simp only [rawEstimator, coefficientEstimator, map_add, map_smul, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, embedding_apply]

theorem rawEstimator_zero (omega : ℕ → Data) : rawEstimator 0 omega = embedding (1 / 4, 1) := by
  simp [rawEstimator]

theorem normalized_rawEstimator_zero (omega : ℕ → Data) :
    Real.sqrt (0 : ℝ) • (rawEstimator 0 omega - embedding (1 / 4, 1)) = 0 := by
  simp

theorem weakConv_rawDirection :
    WeakConv (fun _ : ℕ => canonLaw law)
      (fun n omega => embedding (localParameter n omega)) atTop (parameterLaw.map embedding) :=
  weakConv_localParameter.map embedding.continuous

theorem rawLimit_compactMass (eps : ℝ) (heps : 0 < eps) :
    ∃ A : Set RawProfiles, IsCompact A ∧
      ENNReal.ofReal (1 - eps) ≤ (parameterLaw.map embedding) A := by
  obtain ⟨A, hA, hmass⟩ := parameterLaw_compactMass eps heps
  have hcompact : IsCompact (embedding '' A) := hA.image embedding.continuous
  refine ⟨embedding '' A, hcompact, ?_⟩
  rw [Measure.map_apply embedding.continuous.measurable hcompact.measurableSet]
  exact hmass.trans (measure_mono (fun c hc => ⟨c, hc, rfl⟩))

theorem weakConv_normalized_rawEstimator :
    WeakConv (fun _ : ℕ => canonLaw law)
      (fun n omega => Real.sqrt n • (rawEstimator n omega - embedding (1 / 4, 1)))
      atTop (parameterLaw.map embedding) := by
  intro f
  refine (weakConv_rawDirection f).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : 0 < n := Nat.succ_le_iff.mp hn
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn0)).ne'
  congr 1
  funext omega
  congr 1
  rw [rawEstimator, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem norm_localParameter_le (n : ℕ) (omega : ℕ → Data) :
    ‖localParameter n omega‖ ≤ 1 := by
  cases hb : (omega 0).1 <;> norm_num [localParameter, visible, hb, Prod.norm_def]

/-- Uniform raw-profile consistency is derived from the deterministic inverse-root-n bound. -/
theorem consistent_rawEstimator :
    DistTendstoOuterProb (fun _ : ℕ => canonLaw law) rawEstimator
      (fun _ _ => embedding (1 / 4, 1)) atTop := by
  have hbound (n : ℕ) (omega : ℕ → Data) :
      dist (rawEstimator n omega) (embedding (1 / 4, 1)) ≤ (Real.sqrt n)⁻¹ := by
    rw [dist_eq_norm, rawEstimator, add_sub_cancel_left, norm_smul, norm_embedding,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _))
      (norm_localParameter_le n omega)
  have hrate : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  intro eps heps
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hrate.eventually (gt_mem_nhds heps)] with n hn
  have he : {omega | eps < dist (rawEstimator n omega) (embedding (1 / 4, 1))} = ∅ := by
    ext omega
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact not_lt_of_ge ((hbound n omega).trans hn.le)
  rw [he, measure_empty]

/-- A closed observable-input source client: the Banach profile family is linear
and isometric, all scalar criteria are proper and measurable, the old raw
measurability inputs fail, and the actual normalized raw estimator has a derived
tight weak law. The original empirical conclusion is active, with both signed
nonzero size-one branches of probability one half. -/
theorem isometry_embedding_and_not_measurable_eta0 :
    Isometry embedding ∧ ¬ Measurable eta0 ∧ ¬ Measurable (profile (0, 1)) ∧
      (∀ c t, Measurable (fun z => criterion t (profile c z)) ∧
        Integrable (fun z => criterion t (profile c z)) law) ∧
      WeakConv (fun _ : ℕ => canonLaw law)
        (fun n omega => Real.sqrt n • (rawEstimator n omega - embedding (1 / 4, 1)))
        atTop (parameterLaw.map embedding) ∧
      DistTendstoOuterProb (fun _ : ℕ => canonLaw law) rawEstimator
        (fun _ _ => embedding (1 / 4, 1)) atTop ∧
      (∀ x : ℝ, 0 < x → Tendsto
        (fun n => canonLaw law {omega | x < |remainder n omega|}) atTop (𝓝 0)) ∧
      (canonLaw law {omega | 0 < remainder 1 omega} = 1 / 2 ∧
        canonLaw law {omega | remainder 1 omega < 0} = 1 / 2) := by
  exact ⟨isometry_embedding, eta0_not_measurable, profile_hidden_not_measurable,
    fun c t => ⟨measurable_criterion_profile c t, integrable_criterion_profile c t⟩,
    weakConv_normalized_rawEstimator, consistent_rawEstimator,
    fun x hx => tendsto_measure_remainder hx, measure_remainder_one_positive_and_negative⟩

end EmpiricalProcess.ObservableExample
