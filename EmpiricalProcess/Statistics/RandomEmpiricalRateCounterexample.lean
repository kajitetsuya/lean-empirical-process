/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalBaseCounterexample

/-!
# The missing base control in the literal random-process rate theorem

Theorem 3.13.8 of van der Vaart and Wellner (2023), p. 572, is false under its
literal hypotheses on the original classes. The finite-set family below uses
the bracketing branch: its source entropy equals the positive radius, its
population squared risks vanish identically, but its actual empirical supremum
equals sqrt(n). This failure does not concern the separately proved variants
with base inclusion or explicit control of the actual differences, and does
not depend on the separate radius-versus-squared-risk discrepancy in (3.13.7).
-/

namespace EmpiricalProcess.BaseClassCounterexample

open MeasureTheory ProbabilityTheory Set Filter Topology
open SingletonSpikes
open scoped ENNReal NNReal

/-- Positive decreasing radius for the literal Theorem 3.13.8 counterexample
(van der Vaart and Wellner (2023), pp. 571–572): delta_n=1/sqrt(n+1). -/
noncomputable def counterexampleRadius (n : ℕ) : ℝ := (Real.sqrt (n + 1))⁻¹

private theorem radius_pos (n : ℕ) : 0 < counterexampleRadius n := by
  exact inv_pos.2 (Real.sqrt_pos.2 (by positivity))

private theorem radius_antitone : Antitone counterexampleRadius := by
  intro m n hmn
  apply (inv_le_inv₀ (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < n + 1))
    (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < m + 1))).2
  exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hmn 1)

private theorem radius_tendsto : Tendsto counterexampleRadius atTop (𝓝 0) := by
  exact (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).inv_tendsto_atTop

/-- The exact source bracketing entropy of the original singleton class in
Theorem 3.13.8 (p. 572) is delta, using sqrt(1+log N) as on p. 337.
It is not zero. The unit envelope has population L2 norm one. -/
theorem bracketing_estimatedClass_eq (n : ℕ) (δ : ℝ) :
    l2BracketingIntegral uniformLaw δ (estimatedClass n) = ENNReal.ofReal δ := by
  apply le_antisymm
  · rw [estimatedClass_eq_zero]
    exact l2BracketingIntegral_singleton_le uniformLaw measurable_const (memLp_const 0) δ
  · exact ofReal_le_bracketingIntegral δ (estimatedClass n)

/-- The standardized source integral in the bracketing branch of Theorem 3.13.8
(p. 572) equals delta for the original zero class and its unit envelope. -/
theorem stdBracketing_estimatedClass_eq (n : ℕ) (δ : ℝ) :
    stdBracketingIntegral (L2Admissible uniformLaw) (l2BracketSize uniformLaw)
      1 δ (estimatedClass n) = ENNReal.ofReal δ := by
  simpa only [stdBracketingIntegral, l2BracketingIntegral, bracketingIntegral, mul_one] using
    bracketing_estimatedClass_eq n δ

/-- The exact source bracketing entropy satisfies the rate balance in
Theorem 3.13.8 (p. 572), with constant two for every n at least one. -/
theorem bracketing_rate_balance {n : ℕ} (hn : 1 ≤ n) :
    l2BracketingIntegral uniformLaw (counterexampleRadius n) (estimatedClass n) ≤
      ENNReal.ofReal (2 * Real.sqrt n * counterexampleRadius n ^ 2) := by
  rw [bracketing_estimatedClass_eq]
  apply ENNReal.ofReal_le_ofReal
  have hs0 : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.2 (by positivity)
  have hs : Real.sqrt (n + 1) ≤ 2 * Real.sqrt n := by
    have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1)
    have h2 := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have h3 := Real.sqrt_nonneg (n + 1 : ℝ)
    have h4 := Real.sqrt_nonneg (n : ℝ)
    have h5 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [h1, h2, h3, h4, h5]
  have hb : (1 / 2 : ℝ) ≤ Real.sqrt n * counterexampleRadius n := by
    change (1 / 2 : ℝ) ≤ Real.sqrt n * (Real.sqrt (n + 1))⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ hs0]
    linarith
  have h := mul_le_mul_of_nonneg_right hb (by linarith [radius_pos n] :
    0 ≤ 2 * counterexampleRadius n)
  convert h using 1 <;> ring

private theorem family_bound (A : Finset ℝ) (η x : ℝ) : |family A η x| ≤ 1 := by
  classical
  by_cases hη : η = 0 <;> by_cases hx : x ∈ A <;> simp [family, finiteIndicator, hη, hx]

private theorem population_squared_risk_rate : ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, canonLaw uniformLaw {_ω : ℕ → ℝ |
      M * counterexampleRadius n ≤ ⨆ A : Finset ℝ,
        ∫ x, (family A (eta n) x - family A 0 x) ^ 2 ∂uniformLaw} ≤ ε := by
  intro ε hε
  refine ⟨1, one_pos, fun n => ?_⟩
  have he : (⨆ A : Finset ℝ, ∫ x, (family A (eta n) x - family A 0 x) ^ 2
      ∂uniformLaw) = 0 := by simp only [integral_sq_difference_eq_zero, ciSup_const]
  simp only [he, one_mul]
  have hempty : {_ω : ℕ → ℝ | counterexampleRadius n ≤ 0} = ∅ :=
    eq_empty_of_forall_notMem (fun _ h => (not_le_of_gt (radius_pos n)) h)
  rw [hempty, measure_empty]
  exact bot_le

/-- Counterexample to the literal Theorem 3.13.8, bracketing branch
(van der Vaart and Wellner (2023), pp. 569–572). All printed hypotheses are
discharged on the canonical iid uniform sample: joint member measurability,
sure estimator membership and ordinary consistency, boundedness of the whole
family, positive decreasing radius, exact source entropy and its rate balance,
and the printed population squared-risk rate. The target supremum is exactly
sqrt(n), and its exceedance probabilities converge to one. No assertion is made
against an additional base-inclusion or actual-difference-control hypothesis. -/
theorem exists_entropy_rate_not_tendsto_sup_empProc :
    ((∀ i : ℕ, Measurable (canonSample i : (ℕ → ℝ) → ℝ)) ∧
      iIndepFun (canonSample : ℕ → (ℕ → ℝ) → ℝ) (canonLaw uniformLaw) ∧
      ∀ i : ℕ, (canonLaw uniformLaw).map (canonSample i) = uniformLaw) ∧
      (∀ A : Finset ℝ, Measurable (fun p : ℝ × ℝ => family A p.1 p.2)) ∧
      (∀ A η x, |family A η x| ≤ 1) ∧ (∀ n, estimatedClass n = {0}) ∧
      (∀ n, eta n ∈ Hn n) ∧ (∀ n, Measurable (fun _ : ℕ → ℝ => eta n)) ∧
      Tendsto eta atTop (𝓝 0) ∧ (∀ n, 0 < counterexampleRadius n) ∧
      Antitone counterexampleRadius ∧ Tendsto counterexampleRadius atTop (𝓝 0) ∧
      eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 uniformLaw = 1 ∧
      (∀ n δ, stdBracketingIntegral (L2Admissible uniformLaw) (l2BracketSize uniformLaw)
        1 δ (estimatedClass n) = ENNReal.ofReal δ) ∧
      Tendsto (fun n => l2BracketingIntegral uniformLaw (counterexampleRadius n)
        (estimatedClass n)) atTop (𝓝 0) ∧
      (∀ n : ℕ, 1 ≤ n → l2BracketingIntegral uniformLaw (counterexampleRadius n)
        (estimatedClass n) ≤ ENNReal.ofReal (2 * Real.sqrt n * counterexampleRadius n ^ 2)) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, canonLaw uniformLaw
        {_ω : ℕ → ℝ | M * counterexampleRadius n ≤ ⨆ A : Finset ℝ,
          ∫ x, (family A (eta n) x - family A 0 x) ^ 2 ∂uniformLaw} ≤ ε) ∧
      (∀ n : ℕ, ∀ y : Fin n → ℝ,
        (⨆ A : Finset ℝ, ENNReal.ofReal |empProc uniformLaw
          (family A (eta n) - family A 0) y|) = ENNReal.ofReal (Real.sqrt n)) ∧
      (∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw uniformLaw {ω | ∃ A : Finset ℝ,
        x < |empProc uniformLaw (family A (eta n) - family A 0)
          (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 (1 : ℝ≥0∞))) ∧
      ¬ Tendsto (fun n => canonLaw uniformLaw {ω | ∃ A : Finset ℝ,
        (1 : ℝ) < |empProc uniformLaw (family A (eta n) - family A 0)
          (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 (0 : ℝ≥0∞)) := by
  exact ⟨canonical_sample_conditions, measurable_family_joint, family_bound,
    estimatedClass_eq_zero, fun _ => mem_singleton _, fun _ => measurable_const,
    tendsto_eta, radius_pos, radius_antitone, radius_tendsto,
    RandomEmpirical.eLpNorm_one_two_eq_one uniformLaw, stdBracketing_estimatedClass_eq,
    tendsto_bracketing_estimatedClass radius_tendsto, fun _ hn => bracketing_rate_balance hn,
    population_squared_risk_rate, fun _ y => sup_eq_sqrt y,
    fun x _ => tendsto_measure_exceedance_one x, not_tendsto_measure_exceedance_zero⟩

end EmpiricalProcess.BaseClassCounterexample
