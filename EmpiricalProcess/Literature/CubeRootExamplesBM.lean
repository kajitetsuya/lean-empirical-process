/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootExamples
import EmpiricalProcess.Probability.BrownianContinuous

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.4, with the limit process constructed

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Theorem 1, display (9) (p. 2210), for the
empirical risk minimizer of Section 4.4 (p. 2214) and Supplemental Material, Section A.5
(Condition ERM and Corollary ERM, pp. 24–25).

The theorems `weakConv_ermEstimator_argmax` and `weakConv_ermExample_argmax` take the limit
process as hypotheses: a two-sided Brownian motion `G₀` with tight Borel restrictions to
`ℓ^∞(K)` for compact `K` and with an almost surely unique maximizer of `G₀(s) − ½H₀s²`
(Kim and Pollard (1990), *Cube root asymptotics*, Ann. Statist. 18, Lemma 2.6). Here these
hypotheses are discharged by `exists_twoSidedBrownianMotion_limit`, which constructs the process
(from Donsker's theorem for the uniform empirical process, through the Brownian bridge) and
proves the uniqueness of the maximizer from van der Vaart and Wellner (2023), Proposition A.2.25
(p. 616). The only literature input left is Pollard's maximal inequality (proved in
`EmpiricalProcess.Literature.CubeRootPollard`).

## Main declarations

* `weakConv_ermEstimator_argmax_of_pollard`: **Theorem 1, display (9), for empirical risk
  minimization**, with the limit constructed: under the primitive conditions of
  `weakConv_ermEstimator_argmax`, `n^{1/3}(θ̂ₙ − θ₀) ⇝ sl`, where `sl` is the almost surely unique
  maximizer of `G₀(s) + ½ d'(θ₀) s²` and `G₀` is a two-sided Brownian motion with variance
  parameter `f(θ₀)`.
* `weakConv_ermExample_argmax_of_pollard`: the same for the concrete model `ermExample`
  (`x ~ Uniform[0, 1]`, `P(y = 1 | x) = x`), `G₀` a standard two-sided Brownian motion and drift
  `−s²`.

## Literature input

Pollard (1989), *Asymptotics via empirical processes*, Statist. Sci. 4, Theorem 4.2, enters as
the hypotheses `hmax0`, `hmax`, exactly as in `weakConv_ermEstimator_argmax`. It is proved for
these classes in `EmpiricalProcess.Literature.CubeRootPollard` (`exists_pollard_ermCrit`), where
`weakConv_ermEstimator_argmax_of_conditions` and `weakConv_ermExample_argmax_unconditional` state
display (9) without it.

## Deviations

* The conclusion is existential in the limit: it provides a probability space carrying a
  two-sided Brownian motion `G₀` with continuous paths and a measurable `sl` that is almost
  surely the unique maximizer, and states weak convergence to the law of `sl`. Any two such
  maximizers of processes with the same law have the same law, but that uniqueness in law is not
  stated here.
* `f(θ₀) ≥ 0` and `d'(θ₀) < 0` are derived (monotonicity of `F` and the second-order necessary
  condition); for `f(θ₀) = 0` the limit process is `0` and `sl = 0`.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory Filter Topology Set Metric

/-- **Theorem 1, display (9), for empirical risk minimization, with the limit process
constructed** (Cattaneo, Jansson and Nagasawa (2020), Section 4.4, p. 2214, and Corollary ERM,
Supplemental Material p. 25). Under the primitive conditions of `weakConv_ermEstimator_argmax`
(a form of Condition ERM), Pollard's maximal inequality (`hmax0`, `hmax`; Pollard (1989),
Theorem 4.2) and the near-maximization of `θ̂ₙ`, there are a probability space `(Ω', P')`, a
two-sided Brownian motion `G₀` with variance parameter `f(θ₀)` (centred Gaussian, covariance
`f(θ₀)(s ∧ t − s ∧ 0 − 0 ∧ t)`, every path continuous) and a measurable `sl`, almost surely the
unique maximizer of `s ↦ G₀(s) + ½ d'(θ₀) s²`, such that `n^{1/3}(θ̂ₙ − θ₀) ⇝ sl`. Compared with
`weakConv_ermEstimator_argmax`, the limit-process hypotheses `hG0K`, `hG0Km`, `hG0Ktight`,
`hG0Kmarg`, `hslm` and `hpath` (Kim and Pollard (1990), Lemma 2.6) are discharged.

**Non-vacuity.** `weakConv_ermExample_argmax_of_pollard` is the instance for `ermExample`, in
which every hypothesis other than Pollard's inequality is discharged; that inequality is
discharged in `weakConv_ermEstimator_argmax_of_conditions`. -/
theorem weakConv_ermEstimator_argmax_of_pollard (P : Measure (Bool × ℝ)) [IsProbabilityMeasure P]
    {Θ : Set ℝ} (hΘ : IsCompact Θ) {θ0 η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    (hF : Continuous (ermF P)) {f : ℝ → ℝ}
    (hFd : ∀ θ ∈ ball θ0 η, HasDerivAt (ermF P) (f θ) θ) (hfc : ContinuousOn f (ball θ0 η))
    {d d' : ℝ → ℝ} (hDd : ∀ θ ∈ ball θ0 η, HasDerivAt (fun θ => ermB P θ - ermA P θ) (d θ) θ)
    (hdd : ∀ θ ∈ ball θ0 η, HasDerivAt d (d' θ) θ) (hd'c : ContinuousAt d' θ0)
    (hd'0 : d' θ0 ≠ 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, ermCrit θ z ∂P < ∫ z, ermCrit θ0 z ∂P)
    {K0 C : ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) -
        ∫ z, ermCrit θ z ∂P|) ≤ ENNReal.ofReal (K0 * Real.sqrt (1 / n)))
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - ∫ z, ermCrit θ z ∂P)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (C * Real.sqrt ((∫ z, ermEnv θ0 δ z ^ 2 ∂P) / n)))
    {θhat : ∀ n, (Fin n → Bool × ℝ) → ℝ} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, ermCrit (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i)}) atTop (𝓝 0)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → ℝ → ℝ) (sl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s) (twoSidedBrownianCov (f θ0)) P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
        G0 ω s + d' θ0 * s ^ 2 / 2 < G0 ω (sl ω) + d' θ0 * sl ω ^ 2 / 2) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (P'.map sl) := by
  -- `f(θ₀) ≥ 0` and `d'(θ₀) < 0`
  have hf0 : 0 ≤ f θ0 := by
    rw [← (hFd θ0 (mem_ball_self hη)).deriv]
    exact Monotone.deriv_nonneg fun a b h => ermF_mono P h
  have hM0d : ∀ θ ∈ ball θ0 η, HasDerivAt (fun θ => ∫ z, ermCrit θ z ∂P) (d θ) θ := by
    intro θ hθ
    have : (fun θ => ∫ z, ermCrit θ z ∂P) =
        fun θ => ermB P θ - ermA P θ - P.real {z | z.1 = false} := funext (integral_ermCrit P)
    rw [this]
    exact (hDd θ hθ).sub_const _
  have hlocmax : IsLocalMax (fun θ => ∫ z, ermCrit θ z ∂P) θ0 := by
    filter_upwards [ball_mem_nhds θ0 hη] with θ hθ
    rcases eq_or_ne θ θ0 with h | hne
    · rw [h]
    · exact (huniq θ (hint hθ) hne).le
  have hd'neg : d' θ0 < 0 :=
    neg_of_isLocalMax_of_hasDerivAt (Filter.mem_of_superset (ball_mem_nhds θ0 hη) hM0d)
      (hdd θ0 (mem_ball_self hη)) hd'0 hlocmax
  -- the limit process
  obtain ⟨Ω', _, P', G0, G0K, sl, hP', hG0c, hG0, hG0K, hG0Km, hG0Kt, hG0Kmarg, hslm, hpath⟩ :=
    exists_twoSidedBrownianMotion_limit (f θ0) (-d' θ0 / 2) hf0 (by linarith)
  have e : ∀ ω s, G0 ω s - -d' θ0 / 2 * s ^ 2 = G0 ω s + d' θ0 * s ^ 2 / 2 :=
    fun ω s => by ring
  have hpath' : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s + d' θ0 * s ^ 2 / 2) ∧
      ∀ s, s ≠ sl ω → G0 ω s + d' θ0 * s ^ 2 / 2 < G0 ω (sl ω) + d' θ0 * sl ω ^ 2 / 2 := by
    filter_upwards [hpath] with ω h
    simpa only [e] using h
  refine ⟨Ω', inferInstance, P', G0, sl, hP', hG0c, hG0, hslm,
    hpath'.mono fun ω h => h.2, ?_⟩
  exact weakConv_ermEstimator_argmax P hΘ hη hint hF hFd hfc hDd hdd hd'c hd'0 huniq hmax0 hmax
    hG0K (fun K hK => (hG0Km K hK).aemeasurable) hG0Kt
    (fun K hK k u => by simpa only [twoSidedBrownianCov] using hG0Kmarg K hK k u)
    hθhatΘ hnear hslm hpath'

/-- **Display (9) for the concrete model `ermExample`, with the limit process constructed**
(`x ~ Uniform[0, 1]`, `P(y = 1 | x) = x`, `Θ = [0, 1]`, `θ₀ = 1/2`, the exact maximizer
`θ̂ₙ = ermEstimator`). Given only Pollard's maximal inequality (`hmax0`, `hmax`; Pollard (1989),
Theorem 4.2), there are a probability space `(Ω', P')`, a standard two-sided Brownian motion `G₀`
(covariance `s ∧ t − s ∧ 0 − 0 ∧ t`, every path continuous) and a measurable `sl`, almost
surely the unique maximizer of `s ↦ G₀(s) − s²`, with `n^{1/3}(θ̂ₙ − 1/2) ⇝ sl`. This discharges
the limit-process hypotheses of `weakConv_ermExample_argmax`; Pollard's inequality is also
discharged in `weakConv_ermExample_argmax_unconditional`. -/
theorem weakConv_ermExample_argmax_of_pollard {K0 C : ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => ermExample)
      (fun x => ⨆ θ ∈ Icc (0 : ℝ) 1, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) -
        ∫ z, ermCrit θ z ∂ermExample|) ≤ ENNReal.ofReal (K0 * Real.sqrt (1 / n)))
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < 1 / 2 / 2 →
      outerLIntegral (Measure.pi fun _ : Fin n => ermExample) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, ermCrit θ (x i) - ∫ z, ermCrit θ z ∂ermExample)
        (fun θ => ‖θ - 1 / 2‖) (1 / 2) δ) ≤
        ENNReal.ofReal (C * Real.sqrt ((∫ z, ermEnv (1 / 2) δ z ^ 2 ∂ermExample) / n))) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → ℝ → ℝ) (sl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s) (twoSidedBrownianCov 1) P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - s ^ 2 < G0 ω (sl ω) - sl ω ^ 2) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => ermExample)
        (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) •
          (ermEstimator (nonempty_Icc.2 zero_le_one) n x - 1 / 2)) atTop (P'.map sl) := by
  obtain ⟨Ω', _, P', G0, G0K, sl, hP', hG0c, hG0, hG0K, hG0Km, hG0Kt, hG0Kmarg, hslm, hpath⟩ :=
    exists_twoSidedBrownianMotion_limit 1 1 zero_le_one one_pos
  have hpath' : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s - s ^ 2) ∧
      ∀ s, s ≠ sl ω → G0 ω s - s ^ 2 < G0 ω (sl ω) - sl ω ^ 2 := by
    filter_upwards [hpath] with ω h
    simpa only [one_mul] using h
  refine ⟨Ω', inferInstance, P', G0, sl, hP', hG0c, hG0, hslm, hpath'.mono fun ω h => h.2, ?_⟩
  exact weakConv_ermExample_argmax hmax0 hmax hG0K (fun K hK => (hG0Km K hK).aemeasurable) hG0Kt
    (fun K hK k u => by simpa only [twoSidedBrownianCov, one_mul] using hG0Kmarg K hK k u)
    hslm hpath'

end CubeRoot

end EmpiricalProcess
