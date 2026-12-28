/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.HeterogeneousCLT

/-!
# Accounting for simulation noise

The index false denotes observed data and true denotes independent simulated
data. The two samples may live in different spaces. Both empirical vectors
subtract their own means. Multiplying the difference of the centered averages
by √n gives weights 1 and −√(n/m) on the empirical processes.

If n/m tends to r, the covariance is the data covariance plus r times the
simulation covariance. The formula includes r = 0. Independence of the two
sequences is used here. For paired observations, form a joint score instead.

This uses the finite-vector extension of van der Vaart and Wellner (2023),
§3.8, pp. 506–507.
-/

namespace EmpiricalProcessExamples.Simulation

open EmpiricalProcess MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- Limit law for the difference of two separately centered empirical means. -/
theorem tendstoInDistribution_simulatedMoments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Bool → Type*} [∀ j, MeasurableSpace (D j)] (X : ∀ j, ℕ → Ω → D j)
    (hX : ∀ j i, Measurable (X j i)) (hjoint : iIndepFun (fun j ω i => X j i ω) μ)
    (hi : ∀ j, iIndepFun (X j) μ) (hid : ∀ j i, IdentDistrib (X j i) (X j 0) μ μ)
    {k : ℕ} (f : ∀ j, Fin k → D j → ℝ) (hf : ∀ j l, Measurable (f j l))
    (h2 : ∀ j l, MemLp (f j l ∘ X j 0) 2 μ) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    {r : ℝ} (hr : 0 ≤ r) (hlim : Tendsto (fun n : ℕ => (n : ℝ) / m n) atTop (𝓝 r)) :
    TendstoInDistribution (fun n ω => empiricalVec μ (X false) (f false) n ω +
      (-Real.sqrt ((n : ℝ) / m n)) • empiricalVec μ (X true) (f true) (m n) ω)
      atTop id (fun _ => μ) (multivariateGaussian 0
        (empiricalCovMatrix μ (X false) (f false) + r • empiricalCovMatrix μ (X true) (f true))) := by
  let sizes (n : ℕ) (j : Bool) := if j then m n else n
  let w (n : ℕ) (j : Bool) := if j then -Real.sqrt ((n : ℝ) / m n) else 1
  let c (j : Bool) := if j then -Real.sqrt r else 1
  have hm' : ∀ j, Tendsto (fun n => sizes n j) atTop atTop := by
    intro j
    cases j
    · exact tendsto_id
    · exact hm
  have hw : ∀ j, Tendsto (fun n => w n j) atTop (𝓝 (c j)) := by
    intro j
    cases j
    · exact tendsto_const_nhds
    · exact hlim.sqrt.neg
  have h := tendstoInDistribution_heterogeneous_empiricalVec X hX hjoint hi hid f hf h2 hm' hw
  simpa only [Fintype.sum_bool, sizes, c, w, Bool.false_eq_true, ite_true, ite_false,
    one_smul, one_pow, neg_sq, Real.sq_sqrt hr, add_comm] using h

end EmpiricalProcessExamples.Simulation
