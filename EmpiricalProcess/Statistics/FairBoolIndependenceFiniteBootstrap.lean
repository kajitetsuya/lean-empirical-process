/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.FairBoolIndependenceModel

/-!
# A finite nonconstant native independence-bootstrap witness

For the ACTUAL product-empirical-marginal bootstrap of van der Vaart and
Wellner (2023), §3.9, p. 515, compare two observed samples of size two.
All-false observations give a zero bootstrap statistic. Paired false/true
observations give sqrt(2)/4 with probability 1/4 and zero otherwise.
Consequently the conditional statistic laws genuinely vary with the data.
The finite critical-value witness uses alpha in (0,1/4); this restriction
does not apply to the all-alpha local-power theorem.
-/

namespace EmpiricalProcess.FairBoolIndependence

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-- All-false observed data for a finite witness of the native
independence bootstrap (§3.9, p. 515). -/
def falseSequence : ℕ → Bool × Bool := fun _ => (false, false)

/-- Paired false/true observations in the first two positions for a
finite native independence-bootstrap witness (§3.9, p. 515). -/
def pairedSequence (j : ℕ) : Bool × Bool :=
  if j = 0 then (false, false) else (true, true)

/-- The ACTUAL conditional image law of the sample statistic under
the native bootstrap product law (§3.9, pp. 515–516). -/
noncomputable def bootstrapStatisticLaw (z : ℕ → Bool × Bool) (n : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin n => indepBootLaw z n).map statistic

private def varyingSamples : Finset (Fin 2 → Bool × Bool) :=
  Finset.univ.filter fun y => (y 0).1 ≠ (y 1).1 ∧ (y 0).2 ≠ (y 1).2

private theorem varyingSamples_card : varyingSamples.card = 4 := by decide

private theorem statistic_two (y : Fin 2 → Bool × Bool) :
    statistic y = if (y 0).1 ≠ (y 1).1 ∧ (y 0).2 ≠ (y 1).2 then Real.sqrt 2 / 4 else 0 := by
  simp only [statistic, Fin.sum_univ_two]
  cases hx0 : (y 0).1 <;> cases hy0 : (y 0).2 <;>
    cases hx1 : (y 1).1 <;> cases hy1 : (y 1).2 <;>
      norm_num [indicatorTrue, hx0, hy0, hx1, hy1, div_eq_mul_inv]

private theorem witness_height_pos : 0 < Real.sqrt 2 / 4 := by positivity

private theorem statistic_two_pos (y : Fin 2 → Bool × Bool) :
    0 < statistic y ↔ y ∈ varyingSamples := by
  rw [statistic_two]
  by_cases h : (y 0).1 ≠ (y 1).1 ∧ (y 0).2 ≠ (y 1).2
  · simp only [ite_eq_left h, varyingSamples, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => h, fun _ => witness_height_pos⟩
  · simp [h, varyingSamples]

private theorem fair_atom_real (b : Bool) : fairLaw.real {b} = 1 / 2 := by
  cases b <;> norm_num [fairLaw, Measure.real, Measure.smul_apply, Measure.add_apply,
    smul_eq_mul]

private theorem null_atom_real (z : Bool × Bool) : nullLaw.real {z} = 1 / 4 := by
  obtain ⟨x, y⟩ := z
  rw [Measure.real, nullLaw, ← singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
  change fairLaw.real {x} * fairLaw.real {y} = 1 / 4
  rw [fair_atom_real, fair_atom_real]
  norm_num

private theorem null_two_atom (y : Fin 2 → Bool × Bool) :
    (Measure.pi fun _ : Fin 2 => nullLaw) {y} = ENNReal.ofReal (1 / 16 : ℝ) := by
  have hr : (Measure.pi fun _ : Fin 2 => nullLaw).real {y} = 1 / 16 := by
    rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    change (∏ i : Fin 2, nullLaw.real {y i}) = 1 / 16
    simp_rw [null_atom_real]
    norm_num [Fin.prod_univ_two]
  calc
    _ = ENNReal.ofReal ((Measure.pi fun _ : Fin 2 => nullLaw).real {y}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = _ := by rw [hr]

private theorem varying_probability :
    (Measure.pi fun _ : Fin 2 => nullLaw) (varyingSamples : Set (Fin 2 → Bool × Bool)) =
      ENNReal.ofReal (1 / 4 : ℝ) := by
  rw [← sum_measure_singleton]
  simp_rw [null_two_atom]
  rw [Finset.sum_const, varyingSamples_card, nsmul_eq_mul]
  change (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 16 : ℝ) = ENNReal.ofReal (1 / 4 : ℝ)
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private theorem empirical_false_two :
    empiricalMeasure (fun _ : Fin 2 => false) = Measure.dirac false := by
  ext s hs
  simp only [empiricalMeasure, Fin.sum_univ_two, Measure.smul_apply, Measure.add_apply,
    smul_eq_mul, Nat.cast_ofNat]
  rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

private theorem bootstrap_false_law :
    indepBootLaw falseSequence 2 = Measure.dirac (false, false) := by
  rw [indepBootLaw, indepBootMarginalFst, indepBootMarginalSnd,
    ite_eq_right (by decide), ite_eq_right (by decide)]
  change (empiricalMeasure (fun _ : Fin 2 => false)).prod
    (empiricalMeasure (fun _ : Fin 2 => false)) = _
  rw [empirical_false_two, Measure.dirac_prod_dirac]

private theorem bootstrap_paired_law : indepBootLaw pairedSequence 2 = nullLaw := by
  simp only [indepBootLaw, indepBootMarginalFst, indepBootMarginalSnd,
    ite_eq_right (by decide : (2 : ℕ) ≠ 0)]
  simp only [empiricalMeasure, Fin.sum_univ_two, pairedSequence, Fin.val_zero,
    Fin.val_one, ite_eq_left, Nat.one_ne_zero, fairLaw, nullLaw]
  norm_num

/-- At the all-false data sequence, the ACTUAL conditional bootstrap
statistic law at n=2 is a point mass at zero (§3.9, p. 515). -/
theorem bootstrapStatisticLaw_false : bootstrapStatisticLaw falseSequence 2 = Measure.dirac 0 := by
  unfold bootstrapStatisticLaw
  rw [bootstrap_false_law]
  have hx : ∀ᵐ y ∂Measure.pi (fun _ : Fin 2 => Measure.dirac (false, false)),
      ∀ i : Fin 2, y i = (false, false) := by
    refine eventually_all.2 fun i => ?_
    have hb : ∀ᵐ x ∂(Measure.dirac (false, false)), x = (false, false) := by simp
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin 2 => Measure.dirac (false, false)) (i := i)).eventually hb
  have he : (statistic : (Fin 2 → Bool × Bool) → ℝ) =ᵐ[
      Measure.pi fun _ : Fin 2 => Measure.dirac (false, false)] fun _ => 0 := by
    filter_upwards [hx] with y hy
    simp [statistic, hy, indicatorTrue]
  rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]

/-- At paired false/true observed data, the ACTUAL resampled statistic
is positive with probability exactly 1/4 at n=2 (§3.9, p. 515). This is a
finite-sample law computation, not a limiting Gaussian substitution. -/
theorem bootstrapStatisticLaw_paired_tail :
    bootstrapStatisticLaw pairedSequence 2 (Ioi 0) = ENNReal.ofReal (1 / 4 : ℝ) := by
  unfold bootstrapStatisticLaw
  rw [bootstrap_paired_law, Measure.map_apply (measurable_of_countable statistic) measurableSet_Ioi]
  have he : (statistic : (Fin 2 → Bool × Bool) → ℝ) ⁻¹' Ioi 0 =
      (varyingSamples : Set (Fin 2 → Bool × Bool)) := by
    ext y
    exact statistic_two_pos y
  rw [he]
  exact varying_probability

/-- The ACTUAL conditional independence-bootstrap statistic laws are
nonconstant in observed data at n=2 (§3.9, p. 515). Both data patterns
are possible under the fair product null, unlike an off-support witness. -/
theorem bootstrapStatisticLaw_nonconstant :
    bootstrapStatisticLaw falseSequence 2 ≠ bootstrapStatisticLaw pairedSequence 2 ∧
      (Measure.pi fun _ : Fin 2 => nullLaw) {seqTake 2 falseSequence} =
        ENNReal.ofReal (1 / 16 : ℝ) ∧
      (Measure.pi fun _ : Fin 2 => nullLaw) {seqTake 2 pairedSequence} =
        ENNReal.ofReal (1 / 16 : ℝ) := by
  refine ⟨?_, null_two_atom _, null_two_atom _⟩
  intro h
  have he := congrArg (fun μ : Measure ℝ => μ (Ioi 0)) h
  rw [bootstrapStatisticLaw_false, bootstrapStatisticLaw_paired_tail] at he
  have h0 : (Measure.dirac (0 : ℝ)) (Ioi 0) = 0 := by simp
  rw [h0] at he
  exact (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 1 / 4)).ne' he.symm

private theorem native_critical_as_law (z : ℕ → Bool × Bool) (n : ℕ) (α : ℝ) :
    indepBootCritVal bootstrapProcess α n z = upperQuantile (bootstrapStatisticLaw z n) α := by
  unfold indepBootCritVal bootstrapStatisticLaw
  simp_rw [norm_bootstrapProcess]
  exact outerUpperQuantile_eq_upperQuantile (measurable_of_countable statistic) α

private theorem paired_strict_quantile {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 4) :
    IsStrictUpperQuantile (bootstrapStatisticLaw pairedSequence 2) α (Real.sqrt 2 / 4) := by
  intro ε hε
  have hm : Measurable (statistic : (Fin 2 → Bool × Bool) → ℝ) := measurable_of_countable _
  have hup : {y : Fin 2 → Bool × Bool | Real.sqrt 2 / 4 + ε < statistic y} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    change Real.sqrt 2 / 4 + ε < statistic y at hy
    rw [statistic_two] at hy
    split_ifs at hy
    · linarith
    · linarith [witness_height_pos]
  constructor
  · rw [bootstrapStatisticLaw, bootstrap_paired_law, Measure.map_apply hm measurableSet_Ioi]
    rw [show (statistic : (Fin 2 → Bool × Bool) → ℝ) ⁻¹'
      Ioi (Real.sqrt 2 / 4 + ε) = ∅ from hup, measure_empty]
    exact ENNReal.ofReal_pos.2 hα0
  · have hs : (varyingSamples : Set (Fin 2 → Bool × Bool)) ⊆
        {y | Real.sqrt 2 / 4 - ε < statistic y} := by
      intro y hy
      have hv : (y 0).1 ≠ (y 1).1 ∧ (y 0).2 ≠ (y 1).2 :=
        (Finset.mem_filter.1 hy).2
      change Real.sqrt 2 / 4 - ε < statistic y
      rw [statistic_two, ite_eq_left hv]
      linarith
    have hα' : ENNReal.ofReal α < ENNReal.ofReal (1 / 4 : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hα
    refine hα'.trans_le ?_
    rw [← varying_probability, bootstrapStatisticLaw, bootstrap_paired_law,
      Measure.map_apply hm measurableSet_Ioi]
    exact measure_mono hs

/-- Native bootstrap critical values actually differ at n=2 for alpha
in (0,1/4), by exact finite conditional laws (§3.9, p. 515). This witness
restriction is separate from `bootstrap_local_power`, which covers EVERY
alpha in (0,1). -/
theorem native_critical_values_differ {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 4) :
    indepBootCritVal bootstrapProcess α 2 falseSequence = 0 ∧
      indepBootCritVal bootstrapProcess α 2 pairedSequence = Real.sqrt 2 / 4 ∧
      indepBootCritVal bootstrapProcess α 2 falseSequence ≠
        indepBootCritVal bootstrapProcess α 2 pairedSequence := by
  have hα1 : α < 1 := by linarith
  have hf : indepBootCritVal bootstrapProcess α 2 falseSequence = 0 := by
    rw [native_critical_as_law, bootstrapStatisticLaw_false]
    exact (isStrictUpperQuantile_dirac_zero hα0 hα1).upperQuantile_eq
  have hp : indepBootCritVal bootstrapProcess α 2 pairedSequence = Real.sqrt 2 / 4 := by
    rw [native_critical_as_law]
    exact (paired_strict_quantile hα0 hα).upperQuantile_eq
  exact ⟨hf, hp, by rw [hf, hp]; exact witness_height_pos.ne⟩

end EmpiricalProcess.FairBoolIndependence
