/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.TrimmedMeanCovariance

/-!
# The empirical trimmed mean with its double-integral covariance

The empirical Gaussian limit of Example 3.10.35 (van der Vaart and Wellner
(2023), printed pp. 542–543) is retained with its original statistic and the
same returned empirical-process law. Every finite matrix entry is identified
with the double surface integral derived from the polar derivative and the
trimming covariance. This covariance reduction is derived locally from the
source discussion, not a separately displayed formula there.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option hygiene false in
local notation "𝕊" => ↥(Metric.sphere (0 : E) (1 : ℝ))

variable (lam : Measure E) [lam.IsAddHaarMeasure]
  {μ : Measure E} [IsProbabilityMeasure μ] {α ε : ℝ}
  {V : 𝕊 → 𝕊} {p : 𝕊 → ℝ → ℝ}

/-- The ACTUAL empirical geometric trimmed mean of Example 3.10.35
(pp. 542–543) has the existing Gaussian limit, with EVERY covariance entry
given by the derived double surface integral. The same input-process law `L`
and the original trimmed-mean statistic are retained. Only the existing full
`TrimmingHyp` is required; no limit or covariance conclusion is supplied. -/
theorem weakConv_trimmedMean_empirical_doubleCovariance
    (H : TrimmingHyp μ α ε V p) :
    ∃ L : Measure (LInf (𝕊 × ℝ)), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw μ)
        (fun n ω => Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw μ) (fun n ω => Real.sqrt n •
        (trimmedMean lam α (empMeasureOr μ n ω) - trimmedMean lam α μ)) atTop
        (L.map (trimMeanDeriv lam (trimMap α (halfSpaceCdf μ)) ∘
          trimDeriv (trimRadius α (halfSpaceProb μ)) V p)) ∧
      ∀ k (a : Fin k → E),
        (L.map (trimMeanDeriv lam (trimMap α (halfSpaceCdf μ)) ∘
          trimDeriv (trimRadius α (halfSpaceProb μ)) V p)).map
            (fun y => WithLp.toLp 2 fun j => ⟪a j, y⟫) =
          multivariateGaussian 0 (Matrix.of fun j l =>
            trimMeanCovariance lam μ α V p (a j) (a l)) := by
  obtain ⟨L, hL, hinput, hmean, hgauss⟩ := weakConv_trimmedMean_empirical_gaussian lam H
  refine ⟨L, hL, hinput, hmean, fun k a => ?_⟩
  simpa only [H.covariance_inner_trimMeanInfl lam] using hgauss k a

end EmpiricalProcess
