/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.IndependenceLocalPower
import EmpiricalProcess.Statistics.KSample

/-!
# Native independence-bootstrap critical values on Bool

The independence statistic and product-empirical-marginal bootstrap of
van der Vaart and Wellner (2023), §3.9, pp. 513–516, specialize to the
true indicator on Bool. The critical value is the actual generalized
conditional quantile, not a limiting Gaussian substitute. It factors
through the finite observed prefix for every sample size. At zero, only
the zero statistic and its critical value factor through the empty prefix;
the single-observation bootstrap law still depends on the initial datum.

The native library quantile takes its infimum over all real thresholds
and uses ENNReal.ofReal alpha. The book restricts thresholds to t > 0.
For the intended 0 < alpha < 1 and nonnegative bounded statistic these
infima agree, including a zero critical value. Identities stated for
arbitrary alpha concern the native library convention.
-/

namespace EmpiricalProcess.FairBoolIndependence

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-- The true indicator in the Bool instance of the independence statistic
of van der Vaart and Wellner (2023), §3.9, p. 513. -/
def indicatorTrue (b : Bool) : ℝ := if b then 1 else 0

/-- The signed, sample-only independence statistic for the singleton
indicator classes (§3.9, p. 513). -/
noncomputable def signedStatistic {n : ℕ} (y : Fin n → Bool × Bool) : ℝ :=
  Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, indicatorTrue (y i).1 * indicatorTrue (y i).2 -
    ((n : ℝ)⁻¹ * ∑ i, indicatorTrue (y i).1) *
      ((n : ℝ)⁻¹ * ∑ i, indicatorTrue (y i).2))

/-- The original absolute independence statistic for the singleton Bool
indicator classes (van der Vaart and Wellner (2023), §3.9, p. 513). -/
noncomputable def statistic {n : ℕ} (y : Fin n → Bool × Bool) : ℝ :=
  Real.sqrt n * |(n : ℝ)⁻¹ * ∑ i, indicatorTrue (y i).1 * indicatorTrue (y i).2 -
    ((n : ℝ)⁻¹ * ∑ i, indicatorTrue (y i).1) *
      ((n : ℝ)⁻¹ * ∑ i, indicatorTrue (y i).2)|

/-- The actual singleton independence-bootstrap process (§3.9, p. 515),
as a constant Unit-indexed LInf path. Its conditional sample law remains
the original product-of-empirical-marginals `indepBootLaw`. -/
noncomputable def bootstrapProcess (_z : ℕ → Bool × Bool) (n : ℕ)
    (y : Fin n → Bool × Bool) : LInf Unit :=
  lInfOfFintype fun _ => signedStatistic y

/-- Exact defining formula required by Theorem 3.9.3 (van der Vaart and
Wellner (2023), p. 515), including sample size zero. -/
theorem bootstrapProcess_apply (z : ℕ → Bool × Bool) (n : ℕ)
    (y : Fin n → Bool × Bool) (t : Unit) :
    bootstrapProcess z n y t = Real.sqrt n *
      ((n : ℝ)⁻¹ * ∑ i, indicatorTrue (y i).1 * indicatorTrue (y i).2 -
        ((n : ℝ)⁻¹ * ∑ i, indicatorTrue (y i).1) *
          ((n : ℝ)⁻¹ * ∑ i, indicatorTrue (y i).2)) := rfl

/-- The norm of the actual bootstrap process is the original absolute
sample independence statistic (§3.9, pp. 513 and 515). -/
theorem norm_bootstrapProcess (z : ℕ → Bool × Bool) (n : ℕ)
    (y : Fin n → Bool × Bool) : ‖bootstrapProcess z n y‖ = statistic y := by
  have he : ‖bootstrapProcess z n y‖ = |signedStatistic y| := by
    apply le_antisymm
    · apply lp.norm_le_of_forall_le (abs_nonneg _)
      intro t
      change |signedStatistic y| ≤ |signedStatistic y|
      exact le_rfl
    · have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (bootstrapProcess z n y) ()
      simpa only [bootstrapProcess, lInfOfFintype_apply, Real.norm_eq_abs] using h
  rw [he, signedStatistic, abs_mul, abs_of_nonneg (Real.sqrt_nonneg n)]
  rfl

private def extendSample {n : ℕ} (y : Fin n → Bool × Bool) (j : ℕ) : Bool × Bool :=
  if h : j < n then y ⟨j, h⟩ else (false, false)

private theorem seqTake_extendSample {n : ℕ} (y : Fin n → Bool × Bool) :
    seqTake n (extendSample y) = y := by
  funext i
  simp only [seqTake, extendSample, dite_eq_left i.isLt]

private theorem bootstrapProcess_zero (z : ℕ → Bool × Bool)
    (y : Fin 0 → Bool × Bool) : bootstrapProcess z 0 y = 0 := by
  ext t
  simp [bootstrapProcess_apply, Real.sqrt_zero]

private theorem bootLaw_eq_of_prefix {n : ℕ} (hn : 0 < n)
    (z w : ℕ → Bool × Bool) (hzw : seqTake n z = seqTake n w) :
    indepBootLaw z n = indepBootLaw w n := by
  have hn0 : n ≠ 0 := hn.ne'
  have hz : ∀ i : Fin n, z i = w i := fun i => congrFun hzw i
  simp only [indepBootLaw, indepBootMarginalFst, indepBootMarginalSnd, ite_eq_right hn0]
  congr 1 <;> congr 1 <;> funext i <;> rw [hz i]

/-- The actual conditional upper critical value of the Bool independence
bootstrap (§3.9, p. 515), expressed on the finite observed sample. This
uses the library's all-real-threshold, ENNReal.ofReal-totalized quantile;
agreement with the book's positive-threshold convention concerns its
intended 0 < alpha < 1 range and this nonnegative bounded statistic. -/
noncomputable def criticalValue (α : ℝ) (n : ℕ) (y : Fin n → Bool × Bool) : ℝ :=
  indepBootCritVal bootstrapProcess α n (extendSample y)

/-- Measurability of the actual finite-prefix critical value used in the
local-power theorem (Problem 3.11.4, p. 558). The concrete Bool and finite
product sigma algebras have measurable singletons; no arbitrary finite
measurable-space argument or quantile continuity premise is used. -/
theorem measurable_criticalValue (α : ℝ) (n : ℕ) : Measurable (criticalValue α n) := by
  have _hSingle : MeasurableSingletonClass (Fin n → Bool × Bool) := inferInstance
  exact measurable_of_countable _

private theorem indepBootCritVal_zero {α : ℝ} (hα1 : α < 1) (z : ℕ → Bool × Bool) :
    indepBootCritVal bootstrapProcess α 0 z = 0 := by
  unfold indepBootCritVal
  simp_rw [bootstrapProcess_zero]
  exact EmpiricalProcess.indepBootCritVal_zero (T := Unit) hα1 0 z

/-- Exact finite-prefix factorization of the NATIVE bootstrap critical
value (§3.9, p. 515), as required by Problem 3.11.4 (p. 558). This holds
for EVERY sample size, including zero, without finite-sample strict
crossing. At zero the STATISTIC is zero; its observation law is not
asserted to factor through the empty prefix. -/
theorem indepBootCritVal_eq_criticalValue {α : ℝ} (hα1 : α < 1)
    (n : ℕ) (z : ℕ → Bool × Bool) :
    indepBootCritVal bootstrapProcess α n z = criticalValue α n (seqTake n z) := by
  cases n with
  | zero =>
      rw [indepBootCritVal_zero hα1 z, criticalValue,
        indepBootCritVal_zero hα1 (extendSample (seqTake 0 z))]
  | succ n =>
      unfold criticalValue indepBootCritVal
      rw [bootLaw_eq_of_prefix (Nat.succ_pos n) z (extendSample (seqTake (n + 1) z))
        (seqTake_extendSample _).symm]
      rfl

/-- The actual generalized critical quantile is the upper quantile of
the conditional image law of the ORIGINAL sample statistic (§3.9,
pp. 515–516). Discrete finite-sample laws are permitted. -/
theorem criticalValue_eq_upperQuantile (α : ℝ) (n : ℕ) (y : Fin n → Bool × Bool) :
    criticalValue α n y = upperQuantile
      ((Measure.pi fun _ : Fin n => indepBootLaw (extendSample y) n).map statistic) α := by
  unfold criticalValue indepBootCritVal
  simp_rw [norm_bootstrapProcess]
  exact outerUpperQuantile_eq_upperQuantile (measurable_of_countable statistic) α

end EmpiricalProcess.FairBoolIndependence
