/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ExpectationConvergenceOuter
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# An unbounded nonmeasurable dominated-mean example

For van der Vaart and Wellner (2023), Example 1.10.10, p. 62, a visible standard Normal
coordinate is perturbed by a shrinking hidden coordinate with the trivial sigma-field.
Every original map is nonmeasurable, while weak convergence and convergence of the actual
nonnegative dominating outer means are derived. The arbitrary-map signed frontend then
applies. The hidden Dirac law does not make a hidden singleton measurably null.
-/

namespace EmpiricalProcess.OuterDominatedExample

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- A fresh hidden two-point space. -/
structure Hidden where
  down : Bool

instance hiddenMeasurableSpace : MeasurableSpace Hidden := ⊥

/-- The visible real coordinate and hidden coordinate. -/
abbrev Data := ℝ × Hidden

noncomputable def law : Measure Data :=
  (gaussianReal 0 1).prod (Measure.dirac (⟨false⟩ : Hidden))

instance lawProbability : IsProbabilityMeasure law := by
  unfold law
  infer_instance

noncomputable def step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def hiddenValue (h : Hidden) : ℝ := if h.down then 1 else 0

/-- The actual signed maps, including the nonzero perturbation at n=0. -/
noncomputable def perturbed (n : ℕ) (z : Data) : ℝ := z.1 + step n * hiddenValue z.2

/-- At n=0 the original hidden perturbation is still present. -/
theorem perturbed_zero (z : Data) :
    perturbed 0 z = z.1 + (if z.2.down then 1 else 0) := by
  simp [perturbed, step, hiddenValue]

theorem step_pos (n : ℕ) : 0 < step n := by
  unfold step
  positivity

private theorem step_le_one (n : ℕ) : step n ≤ 1 := by
  unfold step
  exact (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))])

private theorem tendsto_step : Tendsto step atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem law_map_visible : law.map (fun z : Data => z.1) = gaussianReal 0 1 := by
  simp [law, Measure.map_fst_prod]

theorem abs_perturbed_sub_visible_le (n : ℕ) (z : Data) :
    |perturbed n z - z.1| ≤ step n := by
  rcases z with ⟨x, ⟨b⟩⟩
  cases b <;> simp [perturbed, hiddenValue, abs_of_pos (step_pos n), (step_pos n).le]

/-- Each original map is nonmeasurable, even at n=0. -/
theorem perturbed_not_measurable (n : ℕ) : ¬ Measurable (perturbed n) := by
  intro hm
  have hs : Measurable (fun h : Hidden => (0, h) : Hidden → Data) :=
    measurable_const.prodMk measurable_id
  obtain ⟨c, hc⟩ := eq_const_of_measurable_bot (hm.comp hs)
  have ht := congrFun hc (⟨true⟩ : Hidden)
  have hf := congrFun hc (⟨false⟩ : Hidden)
  norm_num [perturbed, hiddenValue] at ht hf
  linarith [step_pos n]

/-- Both signed tails occur among the actual values for every sample size. -/
theorem perturbed_signed_unbounded (n : ℕ) (R : ℝ) :
    (∃ z : Data, R < perturbed n z) ∧ (∃ z : Data, perturbed n z < -R) := by
  constructor
  · refine ⟨(R + 1, ⟨false⟩), ?_⟩
    simp [perturbed, hiddenValue]
  · refine ⟨(-R - 1, ⟨false⟩), ?_⟩
    simp [perturbed, hiddenValue]

private theorem normal_Ioi_pos (r : ℝ) : 0 < (gaussianReal 0 1) (Ioi r) := by
  rw [pos_iff_ne_zero]
  intro h
  have hv := gaussianReal_absolutelyContinuous' (μ := 0) (v := 1) one_ne_zero h
  rw [Real.volume_Ioi] at hv
  exact ENNReal.top_ne_zero hv

/-- The upper signed tail has positive ACTUAL outer probability at every level. -/
theorem perturbed_outer_tail_pos (n : ℕ) (r : ℝ) :
    0 < law {z | r < perturbed n z} := by
  have hvisible : law {z : Data | r < z.1} = (gaussianReal 0 1) (Ioi r) := by
    rw [← law_map_visible, Measure.map_apply measurable_fst measurableSet_Ioi]
    rfl
  apply lt_of_lt_of_le (show 0 < law {z : Data | r < z.1} by
    rw [hvisible]; exact normal_Ioi_pos r)
  apply measure_mono
  intro z hz
  change r < z.1 at hz
  have hnonneg : 0 ≤ step n * hiddenValue z.2 := by
    cases h : z.2.down <;> simp [hiddenValue, h, (step_pos n).le]
  change r < z.1 + step n * hiddenValue z.2
  linarith

private theorem normal_Iio_pos (r : ℝ) : 0 < (gaussianReal 0 1) (Iio r) := by
  rw [pos_iff_ne_zero]
  intro h
  have hv := gaussianReal_absolutelyContinuous' (μ := 0) (v := 1) one_ne_zero h
  rw [Real.volume_Iio] at hv
  exact ENNReal.top_ne_zero hv

/-- The lower signed tail also has positive ACTUAL outer probability at every level. -/
theorem perturbed_outer_left_tail_pos (n : ℕ) (r : ℝ) :
    0 < law {z | perturbed n z < -r} := by
  have hvisible : law {z : Data | z.1 < -r - step n} =
      (gaussianReal 0 1) (Iio (-r - step n)) := by
    rw [← law_map_visible, Measure.map_apply measurable_fst measurableSet_Iio]
    rfl
  apply lt_of_lt_of_le (show 0 < law {z : Data | z.1 < -r - step n} by
    rw [hvisible]; exact normal_Iio_pos _)
  apply measure_mono
  intro z hz
  change z.1 < -r - step n at hz
  have hb := (le_abs_self (perturbed n z - z.1)).trans
    (abs_perturbed_sub_visible_le n z)
  change perturbed n z < -r
  linarith

/-- The visible limiting law is genuinely nondegenerate. -/
theorem normal_limit_variance : Var[id; gaussianReal (0 : ℝ) 1] = 1 := by
  exact variance_id_gaussianReal

/-- Weak convergence is derived from the actual uniform outer-distance bound. -/
theorem weakConv_perturbed :
    WeakConv (fun _ : ℕ => law) perturbed atTop (gaussianReal 0 1) := by
  apply weakConv_of_distTendstoOuterProb (Z := fun (_n : ℕ) (z : Data) => z.1)
    (fun _ => measurable_fst) (fun _ => law_map_visible)
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_step.eventually (gt_mem_nhds hε)] with n hn
  have he : {z : Data | ε < dist z.1 (perturbed n z)} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    change ε < dist z.1 (perturbed n z) at hz
    have hb := abs_perturbed_sub_visible_le n z
    rw [Real.dist_eq, abs_sub_comm] at hz
    exact (not_lt_of_ge (hb.trans hn.le)) hz
  simp only [he, measure_empty]

private theorem integrable_normal_dominator :
    Integrable (fun x : ℝ => 1 + |x|) (gaussianReal 0 1) := by
  have h : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).integrable
  simpa only [Real.norm_eq_abs, id_eq] using!
    (integrable_const (1 : ℝ)).add h.norm

private theorem integrable_visible_dominator :
    Integrable (fun z : Data => 1 + |z.1|) law := by
  change Integrable (fun z : Data => (fun x : ℝ => 1 + |x|) z.1)
    ((gaussianReal 0 1).prod (Measure.dirac (⟨false⟩ : Hidden)))
  exact integrable_normal_dominator.comp_fst _

private theorem abs_dominator_difference_le (n : ℕ) (z : Data) :
    |(1 + |perturbed n z|) - (1 + |z.1|)| ≤ step n := by
  have he : (1 + |perturbed n z|) - (1 + |z.1|) = |perturbed n z| - |z.1| := by ring
  rw [he]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_perturbed_sub_visible_le n z)

/-- The dominating outer means converge by actual measurable upper and lower bounds.
Measurability of the perturbed maps is neither used nor available. -/
theorem tendsto_dominating_outer_mean :
    Tendsto (fun n => outerLIntegral law
      (fun z => ENNReal.ofReal (1 + |perturbed n z|))) atTop
      (𝓝 (∫⁻ x : ℝ, ENNReal.ofReal (1 + |x|) ∂gaussianReal 0 1)) := by
  let b : ℝ := ∫ z : Data, 1 + |z.1| ∂law
  have hbase := integrable_visible_dominator
  have hm : Measurable (fun z : Data => 1 + |z.1|) :=
    measurable_const.add (continuous_abs.measurable.comp measurable_fst)
  have hb : b = ∫ x : ℝ, 1 + |x| ∂gaussianReal 0 1 := by
    dsimp only [b, law]
    rw [integral_fun_fst (fun x : ℝ => 1 + |x|)]
    simp
  have heq : ENNReal.ofReal b =
      ∫⁻ x : ℝ, ENNReal.ofReal (1 + |x|) ∂gaussianReal 0 1 := by
    rw [hb, ofReal_integral_eq_lintegral_ofReal integrable_normal_dominator
      (ae_of_all _ fun x => by positivity)]
  have hlo (n : ℕ) : ENNReal.ofReal (b - step n) ≤ outerLIntegral law
      (fun z => ENNReal.ofReal (1 + |perturbed n z|)) := by
    have hi : Integrable (fun z : Data => 1 + |z.1| - step n) law := by
      exact hbase.sub' (integrable_const (step n))
    have hn : ∀ z : Data, 0 ≤ 1 + |z.1| - step n := fun z => by
      linarith [abs_nonneg z.1, step_le_one n]
    calc ENNReal.ofReal (b - step n) =
          ∫⁻ z : Data, ENNReal.ofReal (1 + |z.1| - step n) ∂law := by
            rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
            simp [b, integral_sub hbase (integrable_const (step n))]
      _ = outerLIntegral law (fun z : Data =>
          ENNReal.ofReal (1 + |z.1| - step n)) := by
            exact (outerLIntegral_of_measurable
              ((hm.sub_const _).ennreal_ofReal)).symm
      _ ≤ _ := outerLIntegral_mono fun z => ENNReal.ofReal_le_ofReal (by
        have h := abs_le.mp (abs_dominator_difference_le n z)
        linarith)
  have hup (n : ℕ) : outerLIntegral law (fun z =>
      ENNReal.ofReal (1 + |perturbed n z|)) ≤ ENNReal.ofReal (b + step n) := by
    have hi : Integrable (fun z : Data => 1 + |z.1| + step n) law := by
      simpa only [Pi.add_apply] using! hbase.add (integrable_const (step n))
    calc outerLIntegral law _ ≤ ∫⁻ z : Data,
          ENNReal.ofReal (1 + |z.1| + step n) ∂law := by
            apply outerLIntegral_le_lintegral
            · exact ((hm.add_const _).ennreal_ofReal)
            · intro z
              apply ENNReal.ofReal_le_ofReal
              have h := abs_le.mp (abs_dominator_difference_le n z)
              linarith
      _ = ENNReal.ofReal (b + step n) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z =>
          add_nonneg (by positivity : (0 : ℝ) ≤ 1 + |z.1|) (step_pos n).le)]
        simp [b, integral_add hbase (integrable_const (step n))]
  have hl : Tendsto (fun n => ENNReal.ofReal (b - step n)) atTop (𝓝 (ENNReal.ofReal b)) := by
    simpa only [Function.comp_def, sub_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub tendsto_step)
  have hu : Tendsto (fun n => ENNReal.ofReal (b + step n)) atTop (𝓝 (ENNReal.ofReal b)) := by
    simpa only [Function.comp_def, add_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add tendsto_step)
  rw [← heq]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu hlo hup

/-- The NEW arbitrary-map signed frontend is active on these unbounded nonmeasurable maps. -/
theorem tendsto_signed_outer_mean :
    Tendsto (fun n => erealOuterExp law (fun z => (perturbed n z : EReal))) atTop (𝓝 0) := by
  have hfin : ∫⁻ x : ℝ, ENNReal.ofReal (1 + |x|) ∂gaussianReal 0 1 ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_normal_dominator
      (ae_of_all _ fun x => by positivity)]
    exact ENNReal.ofReal_ne_top
  have h := tendsto_erealOuterExp_of_weakConv_abs_le weakConv_perturbed
    (f := fun x : ℝ => x) (g := fun x : ℝ => 1 + |x|) continuous_id
    (continuous_const.add continuous_abs) (fun x => by linarith) tendsto_dominating_outer_mean hfin
  simpa only [integral_id_gaussianReal, EReal.coe_zero] using h

end EmpiricalProcess.OuterDominatedExample
