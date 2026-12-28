/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.FairBoolIndependenceCritical
import EmpiricalProcess.Statistics.ContiguousAlternativesCentered

/-!
# A genuine dependent local alternative with fair Bool marginals

For Problem 3.11.4 (van der Vaart and Wellner (2023), p. 558), use the
fair product null and the library's explicit linear density path satisfying
condition (3.11.10), p. 554. Its bounded score is the product of centered signs. The indicator
product has variance 1/16, score drift 1/4, and positive alternative
covariance 1/(4 sqrt(n)) for positive n. Both marginals remain fair.
Probability and quadratic-mean differentiability are derived, not supplied
as hypotheses about the desired alternative law.
-/

namespace EmpiricalProcess.FairBoolIndependence

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-- The fair Bool marginal of the concrete independence test in
Problem 3.11.4 (van der Vaart and Wellner (2023), p. 558). -/
noncomputable def fairLaw : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

/-- Probability of the fair marginal in the Problem 3.11.4 model (p. 558). -/
instance isProbabilityMeasure_fairLaw : IsProbabilityMeasure fairLaw := by
  constructor
  simp only [fairLaw, _root_.smul_apply, _root_.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- The independent fair-Bool null of Problem 3.11.4 (p. 558). -/
noncomputable def nullLaw : Measure (Bool × Bool) := fairLaw.prod fairLaw

/-- Probability of the product null in Problem 3.11.4 (p. 558). -/
instance isProbabilityMeasure_nullLaw : IsProbabilityMeasure nullLaw := by
  unfold nullLaw
  infer_instance

private theorem integral_fair (f : Bool → ℝ) :
    (∫ b, f b ∂fairLaw) = (f false + f true) / 2 := by
  have hi (b : Bool) : Integrable f (Measure.dirac b) :=
    integrable_dirac' (measurable_of_countable f).stronglyMeasurable eNorm_lt_top
  rw [fairLaw, integral_smul_measure, integral_add_measure (hi false) (hi true),
    integral_dirac, integral_dirac]
  norm_num
  ring

private theorem pair_memLp (P : Measure (Bool × Bool)) [IsFiniteMeasure P]
    (f : Bool × Bool → ℝ) : MemLp f 2 P := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun x : Bool × Bool => ‖f x‖).bddAbove
  exact MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable C
    (Eventually.of_forall fun x => hC (mem_range_self x))

private theorem integral_null (f : Bool × Bool → ℝ) :
    (∫ z, f z ∂nullLaw) =
      (f (false, false) + f (false, true) + f (true, false) + f (true, true)) / 4 := by
  have hi := (pair_memLp nullLaw f).integrable one_le_two
  change (∫ z, f z ∂fairLaw.prod fairLaw) = _
  rw [integral_prod f hi, integral_fair]
  simp_rw [integral_fair]
  ring

private theorem abs_indicatorTrue_le (b : Bool) : |indicatorTrue b| ≤ 1 := by
  cases b <;> norm_num [indicatorTrue]

/-- Proper fair-indicator mean, second moment and variance in the
Problem 3.11.4 model (p. 558), with the null variance used in §3.9, p. 514. -/
theorem indicator_fair_moments :
    (∫ b, indicatorTrue b ∂fairLaw) = 1 / 2 ∧
      (∫ b, indicatorTrue b ^ 2 ∂fairLaw) = 1 / 2 ∧
        Var[indicatorTrue; fairLaw] = 1 / 4 := by
  have hm : Measurable indicatorTrue := measurable_of_countable _
  have h2 : MemLp indicatorTrue 2 fairLaw := memLp_of_abs_le_one hm abs_indicatorTrue_le 2
  refine ⟨by norm_num [integral_fair, indicatorTrue],
    by norm_num [integral_fair, indicatorTrue], ?_⟩
  rw [variance_eq_sub h2]
  norm_num [integral_fair, indicatorTrue, Pi.pow_apply]

/-- The bounded centered-sign product score for the library's explicit
linear path satisfying (3.11.10), p. 554, used for Problem 3.11.4 (p. 558). -/
def score (z : Bool × Bool) : ℝ :=
  (2 * indicatorTrue z.1 - 1) * (2 * indicatorTrue z.2 - 1)

private theorem abs_score_le (z : Bool × Bool) : |score z| ≤ 1 := by
  obtain ⟨x, y⟩ := z
  cases x <;> cases y <;> norm_num [score, indicatorTrue]

private theorem integral_score : (∫ z, score z ∂nullLaw) = 0 := by
  norm_num [integral_null, score, indicatorTrue]

private theorem centered_prod_value (z : Bool × Bool) :
    centeredProd nullLaw indicatorTrue indicatorTrue z =
      (indicatorTrue z.1 - 1 / 2) * (indicatorTrue z.2 - 1 / 2) := by
  simp only [centeredProd, nullLaw, integral_fst_prod, integral_snd_prod,
    indicator_fair_moments.1]

/-- Exact centered-product mean, variance and score drift in Problem
3.11.4 (p. 558), from the independence-process covariance on p. 514 and
Theorem 3.11.12 (p. 555). The variance is 1/16 and the nonzero drift is 1/4. -/
theorem centered_product_moments :
    (∫ z, centeredProd nullLaw indicatorTrue indicatorTrue z ∂nullLaw) = 0 ∧
      Var[centeredProd nullLaw indicatorTrue indicatorTrue; nullLaw] = 1 / 16 ∧
      (∫ z, centeredProd nullLaw indicatorTrue indicatorTrue z * score z ∂nullLaw) = 1 / 4 ∧
      ∀ z, score z = 4 * centeredProd nullLaw indicatorTrue indicatorTrue z := by
  refine ⟨integral_centeredProd_prod (P := fairLaw) (Q := fairLaw)
    indicatorTrue indicatorTrue, ?_, ?_, ?_⟩
  · change Var[centeredProd (fairLaw.prod fairLaw) indicatorTrue indicatorTrue;
      fairLaw.prod fairLaw] = 1 / 16
    rw [variance_centeredProd_prod (measurable_of_countable _) (measurable_of_countable _),
      indicator_fair_moments.2.2]
    norm_num
  · simp_rw [centered_prod_value]
    norm_num [integral_null, score, indicatorTrue]
  · intro z
    rw [centered_prod_value]
    dsimp only [score]
    ring

/-- The library's explicit alternatives dH_n=(1+h/sqrt(n))dH_0 satisfying
condition (3.11.10), p. 554, in the independence model of Problem 3.11.4 (p. 558). -/
noncomputable def alternativeLaw (n : ℕ) : Measure (Bool × Bool) := linPath nullLaw score n

/-- The actual linear density alternatives in Problem 3.11.4 (p. 558)
are probabilities for EVERY sample size, including zero. -/
instance isProbabilityMeasure_alternativeLaw (n : ℕ) : IsProbabilityMeasure (alternativeLaw n) :=
  isProbabilityMeasure_linPath (measurable_of_countable score) abs_score_le integral_score n

/-- Quadratic-mean differentiability of the actual Bool alternative laws,
condition (3.11.10), p. 554, for Problem 3.11.4 (p. 558). This uses the bounded
score linear-path theorem; no desired DQM or contiguity premise is assumed. -/
theorem differentiableInQuadraticMean_alternativeLaw :
    DifferentiableInQuadraticMean nullLaw alternativeLaw score :=
  differentiableInQuadraticMean_linPath (measurable_of_countable score) abs_score_le

private theorem integral_alternative (n : ℕ) (f : Bool × Bool → ℝ) :
    (∫ z, f z ∂alternativeLaw n) = (∫ z, f z ∂nullLaw) +
      (Real.sqrt n)⁻¹ * ∫ z, f z * score z ∂nullLaw := by
  have hm : Measurable fun z => ENNReal.ofReal (1 + score z / Real.sqrt n) :=
    measurable_of_countable _
  have he : (∫ z, f z ∂alternativeLaw n) =
      ∫ z, (1 + score z / Real.sqrt n) * f z ∂nullLaw := by
    rw [alternativeLaw, linPath,
      integral_withDensity_eq_integral_toReal_smul hm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [] with z
    rw [ENNReal.toReal_ofReal (one_add_div_sqrt_nonneg abs_score_le n z), smul_eq_mul]
  rw [he]
  have hr : (fun z => (1 + score z / Real.sqrt n) * f z) =
      fun z => f z + (Real.sqrt n)⁻¹ * (f z * score z) := by
    funext z
    ring
  rw [hr, integral_add ((pair_memLp nullLaw f).integrable one_le_two)
    (((pair_memLp nullLaw (fun z => f z * score z)).integrable one_le_two).const_mul _),
    integral_const_mul]

private theorem fair_singleton (b : Bool) : fairLaw.real {b} = 1 / 2 := by
  cases b <;> norm_num [fairLaw, Measure.real, _root_.smul_apply, _root_.add_apply,
    smul_eq_mul]

private theorem bool_law_eq_fair (P : Measure Bool) [IsProbabilityMeasure P]
    (hm : (∫ b, indicatorTrue b ∂P) = 1 / 2) : P = fairLaw := by
  have hi : Integrable indicatorTrue P :=
    (memLp_of_abs_le_one (measurable_of_countable _) abs_indicatorTrue_le 1).integrable le_rfl
  have ht : P.real {true} = 1 / 2 := by
    rw [integral_fintype hi] at hm
    simpa [Fintype.sum_bool, indicatorTrue, smul_eq_mul] using hm
  have hf : P.real {false} = 1 / 2 := by
    have he : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
    rw [← he, measureReal_compl (measurableSet_singleton true), probReal_univ, ht]
    norm_num
  apply Measure.ext_of_measureReal_singleton
  intro b
  rw [fair_singleton]
  cases b
  · exact hf
  · exact ht

/-- The actual local alternatives in Problem 3.11.4 (p. 558) preserve
BOTH fair marginals for every n. Their dependence is therefore genuine,
rather than a marginal location change. -/
theorem alternative_marginals (n : ℕ) :
    (alternativeLaw n).map Prod.fst = fairLaw ∧ (alternativeLaw n).map Prod.snd = fairLaw := by
  have hm (j : Bool × Bool → Bool) (hjm : Measurable j)
      (hj : (∫ z, indicatorTrue (j z) ∂alternativeLaw n) = 1 / 2) :
      (alternativeLaw n).map j = fairLaw := by
    let : IsProbabilityMeasure ((alternativeLaw n).map j) :=
      (Measure.isProbabilityMeasure_map_iff hjm.aemeasurable).2 inferInstance
    apply bool_law_eq_fair
    rw [integral_map hjm.aemeasurable (measurable_of_countable indicatorTrue).aestronglyMeasurable]
    exact hj
  constructor
  · apply hm Prod.fst measurable_fst
    rw [integral_alternative]
    norm_num [integral_null, score, indicatorTrue]
  · apply hm Prod.snd measurable_snd
    rw [integral_alternative]
    norm_num [integral_null, score, indicatorTrue]

/-- The original indicator covariance under the actual linear local
alternatives in Problem 3.11.4 (p. 558) is 1/(4 sqrt(n)) for positive n.
The inverse-root expression also correctly gives zero at n=0. -/
theorem alternative_covariance (n : ℕ) :
    cov[(fun z : Bool × Bool => indicatorTrue z.1), (fun z => indicatorTrue z.2);
      alternativeLaw n] = (Real.sqrt n)⁻¹ / 4 := by
  rw [covariance_eq_sub (pair_memLp (alternativeLaw n) _) (pair_memLp (alternativeLaw n) _)]
  simp only [Pi.mul_apply]
  simp_rw [integral_alternative]
  norm_num [integral_null, score, indicatorTrue]
  ring

/-- Positive indicator covariance witnesses actual dependent local
alternatives for EVERY n>0 in Problem 3.11.4 (p. 558). -/
theorem alternative_covariance_pos {n : ℕ} (hn : 0 < n) :
    0 < cov[(fun z : Bool × Bool => indicatorTrue z.1), (fun z => indicatorTrue z.2);
      alternativeLaw n] := by
  rw [alternative_covariance]
  exact div_pos (inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))) (by norm_num)

end EmpiricalProcess.FairBoolIndependence
