/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootExamplesBootstrap
import EmpiricalProcess.Probability.BrownianContinuous

/-!
# Cattaneo, Jansson and Nagasawa (2020): the ERM bootstrap with the limit process constructed

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Theorem 1, display (10) (p. 2210), for the
empirical risk minimization example of Section 4.4 (p. 2214; online appendix, Section A.5,
pp. 24–25).

`condWeakConvOuterProb_ermExample_bootstrap_argmax` proves display (10) for the concrete law
`ermExample` with the limit process and the data model as hypotheses. Here the data are the
canonical i.i.d. sequence on `(ℕ → Bool × ℝ, ermExample^∞)` and the limit process is the
two-sided Brownian motion of `exists_twoSidedBrownianMotion_limit`, so that only Pollard's
maximal inequality (D. Pollard, *Asymptotics via empirical processes*, Statist. Sci. 4 (1989),
341–354, Theorem 4.2) for the sample and for the bootstrap sample remains as a hypothesis. It is
proved for these classes in `EmpiricalProcess.Literature.CubeRootPollard`
(`exists_pollard_ermCrit`), where
`condWeakConvOuterProb_ermExample_bootstrap_argmax_unconditional` states display (10) without it.

## Main declarations

* `condWeakConvOuterProb_ermExample_bootstrap_argmax_of_pollard`.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-- **Display (10) for the concrete model `ermExample`, with the data model and the limit process
constructed** (`x ~ Uniform[0, 1]`, `P(y = 1 | x) = x`, `Θ = [0, 1]`, `θ₀ = 1/2`): on the
canonical space `(ℕ → Bool × ℝ, ermExample^∞)` with `Xᵢ(ω) = ωᵢ`, the exact maximizer
`θ̂ₙ = ermSampleMax`, the numerical derivative estimator with `εₙ = n^{−1/4}` and the near
maximizer `θ̃*ₙ = ermBootMax`, given only Pollard's maximal inequality for the sample (`hmax0`,
`hmax`) and for the bootstrap sample (`hmax0b`, `hmaxb`; Pollard (1989), Theorem 4.2), there are a
probability space `(Ω', P')`, a standard two-sided Brownian motion `G₀` (covariance
`s ∧ t − s ∧ 0 − 0 ∧ t`, every path continuous) and a measurable `sl`, almost surely the unique
maximizer of `s ↦ G₀(s) − s²`, with `n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P sl` conditionally on the data. This
discharges the data-model and limit-process hypotheses of
`condWeakConvOuterProb_ermExample_bootstrap_argmax`. -/
theorem condWeakConvOuterProb_ermExample_bootstrap_argmax_of_pollard {K0 C K0b Cb : ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => ermExample)
      (fun x => ⨆ θ ∈ Icc (0 : ℝ) 1, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) -
        ∫ z, ermCrit θ z ∂ermExample|) ≤ ENNReal.ofReal (K0 * Real.sqrt (1 / n)))
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < 1 / 2 / 2 →
      outerLIntegral (Measure.pi fun _ : Fin n => ermExample) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - ∫ z, ermCrit θ z ∂ermExample)
        (fun θ => ‖θ - 1 / 2‖) (1 / 2) δ) ≤
        ENNReal.ofReal (C * Real.sqrt ((∫ z, ermEnv (1 / 2) δ z ^ 2 ∂ermExample) / n)))
    (hmax0b : ∀ᶠ n in atTop,
      outerLIntegral ((Measure.pi fun _ : Fin n => ermExample).prod (efronMeasure n))
        (fun p => ⨆ θ ∈ Icc (0 : ℝ) 1, ENNReal.ofReal
          |sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => ermCrit θ z) p.1 θ|) ≤
        ENNReal.ofReal (K0b * Real.sqrt (1 / n)))
    (hmaxb : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < 1 / 2 / 2 →
      outerLIntegral ((Measure.pi fun _ : Fin n => ermExample).prod (efronMeasure n))
        (fun p => MEstimators.locSup
          (fun θ => sampleMean (fun z θ => ermCrit θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => ermCrit θ z) p.1 θ) (fun θ => ‖θ - 1 / 2‖) (1 / 2) δ) ≤
        ENNReal.ofReal (Cb * Real.sqrt ((∫ z, ermEnv (1 / 2) δ z ^ 2 ∂ermExample) / n))) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → ℝ → ℝ) (sl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s) (twoSidedBrownianCov 1) P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - s ^ 2 < G0 ω (sl ω) - sl ω ^ 2) ∧
      CondWeakConvOuterProb (Measure.infinitePi fun _ : ℕ => ermExample)
        (fun n ω => (efronMeasure n).map fun w => (n : ℝ) ^ (1 / 3 : ℝ) •
          (ermBootMax zero_le_one n ((n : ℝ) ^ (-(1 / 4 : ℝ))) (ermBootTol n)
            (ermBootTol_pos n) ((fun i => ω i), w) - ermSampleMax zero_le_one n fun i => ω i))
        atTop (P'.map sl) := by
  obtain ⟨Ω', _, P', G0, G0K, sl, hP', hG0c, hG0, hG0K, hG0Km, hG0Kt, hG0Kmarg, hslm, hpath⟩ :=
    exists_twoSidedBrownianMotion_limit 1 1 zero_le_one one_pos
  have hpath' : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s - s ^ 2) ∧
      ∀ s, s ≠ sl ω → G0 ω s - s ^ 2 < G0 ω (sl ω) - sl ω ^ 2 := by
    filter_upwards [hpath] with ω h
    simpa only [one_mul] using h
  refine ⟨Ω', inferInstance, P', G0, sl, hP', hG0c, hG0, hslm, hpath'.mono fun ω h => h.2, ?_⟩
  have hX : ∀ i : ℕ, Measurable fun ω : ℕ → Bool × ℝ => ω i := fun i => measurable_pi_apply i
  have hlawn : ∀ n : ℕ, (Measure.infinitePi fun _ : ℕ => ermExample).map
      (fun ω (i : Fin n) => ω i) = Measure.pi fun _ => ermExample := fun n =>
    Measure.map_infinitePi_fin_eq_pi ermExample n
  have hmarg : ∀ K : Set ℝ, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) = ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun j l => min (c j : ℝ) (c l) - min (c j : ℝ) 0 - min 0 (c l : ℝ)) :=
    fun K hK k u => by simpa only [twoSidedBrownianCov, one_mul] using hG0Kmarg K hK k u
  have h := condWeakConvOuterProb_ermExample_bootstrap_argmax
    (Ω := ℕ → Bool × ℝ) (μ := Measure.infinitePi fun _ : ℕ => ermExample)
    (X := fun i ω => ω i) hX hlawn (P' := P') hmax0 hmax hmax0b hmaxb hG0K
    (fun K hK => (hG0Km K hK).aemeasurable) hG0Kt hmarg hslm hpath'
  exact h

end CubeRoot

end EmpiricalProcess
