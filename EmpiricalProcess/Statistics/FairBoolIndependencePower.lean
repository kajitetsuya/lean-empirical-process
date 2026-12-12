/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.FairBoolIndependenceOriginal
import EmpiricalProcess.Statistics.LANDQM

/-!
# Native critical convergence for the actual independence bootstrap

For Problem 3.11.4 (van der Vaart and Wellner (2023), p. 558), the actual
bootstrap CLT from Theorem 3.9.3, pp. 515–516, supplies its native critical
values. Positive strict-crossing Gaussian quantiles and all atomlessness
conditions are derived for every alpha in (0,1). Contiguity of the actual
quadratic-mean density alternatives transfers critical convergence.
Finite-sample bootstrap laws are discrete and need no crossing premise.
-/

namespace EmpiricalProcess.FairBoolIndependence

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-- The positive limiting upper critical quantile for the actual Bool
independence bootstrap (§3.9, p. 516; Problem 3.11.4, p. 558). -/
noncomputable def limitingCritical (α : ℝ) : ℝ := upperQuantile (gaussianLaw.map (‖·‖)) α

/-- The limiting critical value is the actual folded-N(0,1/16) upper
quantile (§3.9, p. 516), not a finite-sample Gaussian substitution. -/
theorem limitingCritical_eq_folded_quantile (α : ℝ) :
    limitingCritical α = upperQuantile
      ((gaussianReal 0 (1 / 16 : ℝ).toNNReal).map abs) α := by
  rw [limitingCritical, gaussianLaw_map_norm]

private theorem gaussian_marginal_form (k : ℕ) (c : Fin k → Unit) :
    ∃ S : Matrix (Fin k) (Fin k) ℝ, gaussianLaw.map (coordVec c) = multivariateGaussian 0 S :=
  ⟨Matrix.of fun _ _ => (1 / 16 : ℝ), gaussianLaw_marginals k c⟩

/-- For EVERY alpha in (0,1), the limiting native critical value is
positive, crosses strictly, has no atom and has upper-tail probability
exactly alpha (§3.9, p. 516; Corollary A.2.10, p. 610). These properties
are derived from the actual nonzero tight Gaussian limit. -/
theorem limitingCritical_properties {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < limitingCritical α ∧
      IsStrictUpperQuantile (gaussianLaw.map (‖·‖)) α (limitingCritical α) ∧
      gaussianLaw.map (‖·‖) {limitingCritical α} = 0 ∧
      gaussianLaw.map (‖·‖) (Ioi (limitingCritical α)) = ENNReal.ofReal α := by
  let : IsProbabilityMeasure (gaussianLaw.map (fun z : LInf Unit => ‖z‖)) :=
    (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).2 inferInstance
  have hc := isStrictUpperQuantile_upperQuantile_map_norm_of_isTight
    gaussianLaw_compact gaussian_marginal_form hα0 hα1
  have ha := measure_singleton_map_norm_eq_zero_of_isTight gaussianLaw_compact
    gaussian_marginal_form gaussianLaw_ne_dirac (limitingCritical α)
  exact ⟨upperQuantile_map_norm_pos_of_isTight gaussianLaw_compact gaussian_marginal_form
    gaussianLaw_ne_dirac hα0 hα1, hc, ha, hc.measure_Ioi_eq ha⟩

/-- Almost-sure convergence of the ACTUAL native bootstrap critical
values to the pinned Gaussian critical value, for every alpha in (0,1)
(Theorem 3.9.3 and its critical-value consequence, pp. 515–516). -/
theorem ae_tendsto_native_critical {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ᵐ z ∂canonLaw nullLaw,
      Tendsto (fun n => indepBootCritVal bootstrapProcess α n z) atTop
        (𝓝 (limitingCritical α)) :=
  ae_tendsto_indepBootCritVal_of_isTight gaussianLaw_compact gaussian_marginal_form
    ae_weakConv_actual_bootstrap hα0 hα1

private theorem native_critical_measurable {α : ℝ} (hα1 : α < 1) (n : ℕ) :
    AEStronglyMeasurable (indepBootCritVal bootstrapProcess α n) (canonLaw nullLaw) := by
  have he : indepBootCritVal bootstrapProcess α n =
      fun z => criticalValue α n (seqTake n z) :=
    funext (indepBootCritVal_eq_criticalValue hα1 n)
  rw [he]
  exact ((measurable_criticalValue α n).comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)).aestronglyMeasurable

/-- Critical-value convergence under BOTH the null and the ACTUAL
dependent local alternatives, for every alpha in (0,1). The finite-prefix
critical value is exactly the native conditional quantile (p. 515), and
quadratic-mean contiguity (p. 554) transfers its null convergence. -/
theorem tendsto_critical_probability {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (Measure.pi fun _ : Fin n => nullLaw)
        {y | ε < |criticalValue α n y - limitingCritical α|}) atTop (𝓝 0) ∧
      Tendsto (fun n => (Measure.pi fun _ : Fin n => alternativeLaw n)
        {y | ε < |criticalValue α n y - limitingCritical α|}) atTop (𝓝 0) := by
  have hst (n : ℕ) : Measurable (seqTake (𝒳 := Bool × Bool) n) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hmeas := tendstoInMeasure_iff_dist.1
    (tendstoInMeasure_of_tendsto_ae (g := fun _ => limitingCritical α)
      (native_critical_measurable hα1) (ae_tendsto_native_critical hα0 hα1))
  have hn : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => nullLaw)
      {y | ε < |criticalValue α n y - limitingCritical α|}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hmeas ε hε) (fun _ => bot_le) fun n => ?_
    have hset : MeasurableSet {y : Fin n → Bool × Bool |
        ε < |criticalValue α n y - limitingCritical α|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((measurable_criticalValue α n).sub_const _))
    calc
      _ = (canonLaw nullLaw).map (seqTake n)
          {y | ε < |criticalValue α n y - limitingCritical α|} := by
        rw [map_canonLaw_seqTake]
      _ = canonLaw nullLaw (seqTake n ⁻¹'
          {y | ε < |criticalValue α n y - limitingCritical α|}) :=
        Measure.map_apply (hst n) hset
      _ ≤ canonLaw nullLaw {z | ε ≤ dist (indepBootCritVal bootstrapProcess α n z)
          (limitingCritical α)} := measure_mono fun z hz => by
        change ε ≤ dist (indepBootCritVal bootstrapProcess α n z) (limitingCritical α)
        rw [indepBootCritVal_eq_criticalValue hα1, Real.dist_eq]
        exact hz.le
  have hmc := mutuallyContiguous_of_differentiableInQuadraticMean
    (measurable_of_countable score) differentiableInQuadraticMean_alternativeLaw
  intro ε hε
  exact ⟨hn ε hε, hmc.2.tendsto_measure le_rfl _ (hn ε hε)⟩

private theorem shifted_gaussian_boundary_zero (c : ℝ) :
    gaussianReal 0 (1 / 16 : ℝ).toNNReal {x : ℝ | |x + 1 / 4| = c} = 0 := by
  let : NullSingletonClass (gaussianReal (0 : ℝ) (1 / 16 : ℝ).toNNReal) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have hs : {x : ℝ | |x + 1 / 4| = c} ⊆ {c - 1 / 4} ∪ {-c - 1 / 4} := by
    intro x hx
    have hc : 0 ≤ c := hx ▸ abs_nonneg _
    rcases (abs_eq hc).1 hx with h | h
    · exact Or.inl (by simp only [mem_singleton_iff]; linarith)
    · exact Or.inr (by simp only [mem_singleton_iff]; linarith)
  have hz : gaussianReal 0 (1 / 16 : ℝ).toNNReal ({c - 1 / 4} ∪ {-c - 1 / 4}) = 0 := by
    apply le_antisymm ?_ bot_le
    calc
      _ ≤ gaussianReal 0 (1 / 16 : ℝ).toNNReal {c - 1 / 4} +
          gaussianReal 0 (1 / 16 : ℝ).toNNReal {-c - 1 / 4} := measure_union_le _ _
      _ = 0 := by simp only [measure_singleton, add_zero]
  exact measure_mono_null hs hz


private theorem norm_unit_path (z : LInf Unit) : ‖z‖ = |z ()| := by
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (abs_nonneg _)
    intro t
    cases t
    exact le_rfl
  · simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero z ()

/-- Fully discharged ACTUAL independence-bootstrap local power in
Problem 3.11.4 (van der Vaart and Wellner (2023), p. 558), using
Theorem 3.11.12 and Example 3.11.13 (p. 555). For EVERY alpha in (0,1),
native critical values converge under both actual law sequences, the
null rejection probability tends to alpha, and local power tends to
P(|N(1/4,1/16)|>c_alpha). The original `indepProc` is retained through
its proved exact norm identity. No conditional CLT, Gaussian target,
critical convergence or DQM conclusion is supplied as an assumption.
The shifted boundary is checked at the two scalar Gaussian points,
not by applying a centered-norm theorem to a translated law. -/
theorem bootstrap_local_power {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < limitingCritical α ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => (Measure.pi fun _ : Fin n => nullLaw)
          {y | ε < |criticalValue α n y - limitingCritical α|}) atTop (𝓝 0) ∧
        Tendsto (fun n => (Measure.pi fun _ : Fin n => alternativeLaw n)
          {y | ε < |criticalValue α n y - limitingCritical α|}) atTop (𝓝 0)) ∧
      (gaussianReal (1 / 4) (1 / 16 : ℝ).toNNReal).map abs {limitingCritical α} = 0 ∧
      Tendsto (fun n => (Measure.pi fun _ : Fin n => nullLaw)
        {y | criticalValue α n y < statistic y}) atTop (𝓝 (ENNReal.ofReal α)) ∧
      Tendsto (fun n => (Measure.pi fun _ : Fin n => alternativeLaw n)
        {y | criticalValue α n y < statistic y}) atTop
          (𝓝 (gaussianReal (1 / 4) (1 / 16 : ℝ).toNNReal
            {x : ℝ | limitingCritical α < |x|})) := by
  obtain ⟨hC, hA, hB⟩ := donsker_original_classes
  let hBC := hC.fst
  let hBA := hA.fst
  let hBB := hB.fst
  have hstat (n : ℕ) (y : Fin n → Bool × Bool) :
      ‖indepProc (H := fairLaw.prod fairLaw) hBC hBA hBB y‖ = statistic y :=
    norm_indepProc_eq_statistic hBC hBA hBB y
  have hm : ∀ f ∈ indicatorClass, Measurable f := fun _ _ => measurable_of_countable _
  have h2 : ∀ f ∈ indicatorClass, MemLp f 2 fairLaw := by
    intro f hf
    have he : f = indicatorTrue := hf
    subst f
    exact memLp_of_abs_le_one (measurable_of_countable _)
      (fun b => by cases b <;> norm_num [indicatorTrue]) 2
  have hv : 0 < Var[indicatorTrue; fairLaw] := by
    rw [indicator_fair_moments.2.2]
    norm_num
  have hvar : ∃ f ∈ indicatorClass, ∃ g ∈ indicatorClass,
      0 < Var[f; fairLaw] ∧ 0 < Var[g; fairLaw] :=
    ⟨indicatorTrue, rfl, indicatorTrue, rfl, hv, hv⟩
  obtain ⟨ν, hν, hnull, _hne, Δ, hΔ, hlimits⟩ :=
    tendsto_measure_norm_indepProc_gt_of_differentiableInQuadraticMean
      (P := fairLaw) (Q := fairLaw) (Hn := alternativeLaw)
      (𝓕 := indicatorClass) (𝓖 := indicatorClass)
      (measurable_of_countable score) differentiableInQuadraticMean_alternativeLaw
      hC hA hB hBC hBA hBB hm hm h2 h2 hvar
  have hcritical : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (Measure.pi fun _ : Fin n => fairLaw.prod fairLaw)
        {y | ε < |criticalValue α n y - limitingCritical α|}) atTop (𝓝 0) :=
    fun ε hε => (tendsto_critical_probability hα0 hα1 ε hε).1
  obtain ⟨hpower, hsize⟩ :=
    (hlimits (limitingCritical α)).2.2.2 (criticalValue α) hcritical
  let : IsProbabilityMeasure ν := hν
  let ρ : Measure (LInf (indicatorClass × indicatorClass)) :=
    ν.map (lInfPrecomp (centredProdIndex (fairLaw.prod fairLaw) indicatorClass indicatorClass))
  have hc : Continuous reindexOriginal := continuous_lInfPrecomp _
  have he : ρ.map reindexOriginal = gaussianLaw :=
    @original_limit_reindex_eq_gaussianLaw hBC ν hν hnull
  have hnorm : ρ.map (fun z => ‖z‖) = gaussianLaw.map (‖·‖) := by
    rw [← he, Measure.map_map continuous_norm.measurable hc.measurable]
    apply Measure.map_congr
    exact Eventually.of_forall fun z => (norm_reindexOriginal z).symm
  let p0 : indicatorClass × indicatorClass :=
    (⟨indicatorTrue, rfl⟩, ⟨indicatorTrue, rfl⟩)
  have hd : Δ p0 = 1 / 4 := (hΔ p0).trans centred_product_moments.2.2.1
  have hshift (z : LInf (indicatorClass × indicatorClass)) :
      ‖z + Δ‖ = |(reindexOriginal z) () + 1 / 4| := by
    rw [← norm_reindexOriginal (z + Δ), norm_unit_path]
    change |z p0 + Δ p0| = |z p0 + 1 / 4|
    rw [hd]
  have hscalar : ρ.map (fun z => (reindexOriginal z) ()) =
      gaussianReal 0 (1 / 16 : ℝ).toNNReal := by
    have h := congrArg (fun L : Measure (LInf Unit) => L.map (fun z => z ())) he
    rw [Measure.map_map (continuous_apply_linf ()).measurable hc.measurable] at h
    exact h.trans gaussianLaw_map_eval
  have hnormal : (gaussianReal 0 (1 / 16 : ℝ).toNNReal).map (fun x => x + 1 / 4) =
      gaussianReal (1 / 4) (1 / 16 : ℝ).toNNReal := by
    simpa only [zero_add] using
      gaussianReal_map_add_const (μ := 0) (v := (1 / 16 : ℝ).toNNReal) (1 / 4)
  have hnulltail :
      ρ {z : LInf (indicatorClass × indicatorClass) | limitingCritical α < ‖z‖} =
        ENNReal.ofReal α := by
    calc
      _ = ρ.map (fun z => ‖z‖) (Ioi (limitingCritical α)) :=
        (Measure.map_apply continuous_norm.measurable measurableSet_Ioi).symm
      _ = gaussianLaw.map (‖·‖) (Ioi (limitingCritical α)) := by rw [hnorm]
      _ = _ := (limitingCritical_properties hα0 hα1).2.2.2
  have hBorel : MeasurableSet {x : ℝ | limitingCritical α < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hshiftBorel : MeasurableSet {x : ℝ | limitingCritical α < |x + 1 / 4|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_id.add_const _))
  have halttail : (ρ.map (fun z : LInf (indicatorClass × indicatorClass) => z + Δ))
      {z | limitingCritical α < ‖z‖} =
      gaussianReal (1 / 4) (1 / 16 : ℝ).toNNReal
        {x : ℝ | limitingCritical α < |x|} := by
    calc
      _ = ρ {z | limitingCritical α < ‖z + Δ‖} :=
        Measure.map_apply (continuous_id.add continuous_const).measurable
          (measurableSet_lt measurable_const continuous_norm.measurable)
      _ = ρ {z | limitingCritical α < |(reindexOriginal z) () + 1 / 4|} := by
        congr 1
        ext z
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hshift]
      _ = (ρ.map (fun z => (reindexOriginal z) ()))
          {x : ℝ | limitingCritical α < |x + 1 / 4|} :=
        (Measure.map_apply ((continuous_apply_linf ()).comp hc).measurable hshiftBorel).symm
      _ = gaussianReal 0 (1 / 16 : ℝ).toNNReal
          {x : ℝ | limitingCritical α < |x + 1 / 4|} := by rw [hscalar]
      _ = ((gaussianReal 0 (1 / 16 : ℝ).toNNReal).map (fun x => x + 1 / 4))
          {x : ℝ | limitingCritical α < |x|} :=
        (Measure.map_apply (measurable_id.add_const _) hBorel).symm
      _ = _ := by rw [hnormal]
  have hatom : (gaussianReal (1 / 4) (1 / 16 : ℝ).toNNReal).map abs
      {limitingCritical α} = 0 := by
    have hadd : Measurable (fun x : ℝ => x + 1 / 4) := measurable_id.add_const _
    rw [← hnormal, Measure.map_map continuous_abs.measurable hadd,
      Measure.map_apply (continuous_abs.measurable.comp hadd)
        (measurableSet_singleton _)]
    exact shifted_gaussian_boundary_zero (limitingCritical α)
  have hpower' : Tendsto (fun n => (Measure.pi fun _ : Fin n => alternativeLaw n)
      {y | criticalValue α n y < statistic y}) atTop
      (𝓝 ((ρ.map (fun z : LInf (indicatorClass × indicatorClass) => z + Δ))
        {z | limitingCritical α < ‖z‖})) := by
    simpa only [hstat, ρ, limitingCritical, nullLaw] using hpower
  have hsize' : Tendsto (fun n => (Measure.pi fun _ : Fin n => nullLaw)
      {y | criticalValue α n y < statistic y}) atTop
      (𝓝 (ρ {z : LInf (indicatorClass × indicatorClass) | limitingCritical α < ‖z‖})) := by
    simpa only [hstat, ρ, limitingCritical, nullLaw] using hsize
  rw [halttail] at hpower'
  rw [hnulltail] at hsize'
  exact ⟨(limitingCritical_properties hα0 hα1).1,
    tendsto_critical_probability hα0 hα1, hatom, hsize', hpower'⟩

end EmpiricalProcess.FairBoolIndependence
