/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Reduction
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Cross-fitting in double/debiased machine learning

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

Cross-fitting estimates the nuisance parameter on an auxiliary sample and evaluates the score on
an independent main sample. Conditionally on the auxiliary sample the nuisance estimate is a
fixed function, so the empirical-process remainder is controlled by a conditional Chebyshev
inequality instead of a Donsker (or entropy) condition on the class of score functions (compare
van der Vaart and Wellner 2023, §3.3). This file formalizes that probabilistic core.

## Setting

`𝔾ₙ h = n^{-1/2} ∑_{i < n} (h(Wᵢ) − P h)` is the empirical process of the paper's display on
p. C50 (as intended; the typeset display is mis-parenthesized, compare `𝔾_{n,k}` on p. C55),
`empProc` in this library. Convergence in probability is Mathlib's `TendstoInMeasure`
along `atTop`, and `E[· | 𝓕]` is Mathlib's conditional expectation `μ[· | m]`. The paper's
conditioning on a random vector `Yₘ` is conditioning on `σ(Yₘ)`
(`MeasurableSpace.comap (Y m) _`); the general statements here allow an arbitrary
sub-σ-algebra.

## Main statements

* `tendsto_integral_of_tendstoInMeasure_of_le_one`: random variables with values in `[0, 1]`
  converging to `0` in probability have means converging to `0` (the uniform-integrability step
  in the proof of Lemma 6.1(a), p. C50).
* `tendsto_measure_of_condExp_indicator`, `tendsto_measure_of_condProb`: **Lemma 6.1(a), first
  part** (p. C50). If `Pr(Aₘ | 𝓕ₘ) → 0` in probability then `Pr(Aₘ) → 0`; in particular, if
  `Pr(‖Xₘ‖ > εₘ | Yₘ) → 0` in probability then `Pr(‖Xₘ‖ > εₘ) → 0`.
* `tendstoInMeasure_condProb_of_condExp_rpow`, `tendsto_measure_of_condExp_rpow`:
  **Lemma 6.1(a), second part** (p. C50), the conditional Markov inequality: if
  `E[‖Xₘ‖^q / εₘ^q | Yₘ] → 0` in probability for some `q > 0`, then so does
  `Pr(‖Xₘ‖ > εₘ | Yₘ)`, hence `Pr(‖Xₘ‖ > εₘ) → 0`.
* `tendsto_measure_of_condProb_OP`: **Lemma 6.1(b)** (p. C50), the `O_P(Aₘ)` form.
* `tendstoInMeasure_zero_of_condExp_min_one`, `tendstoInMeasure_zero_of_condExp_sq` (library
  forms): conditional convergence in probability implies unconditional convergence, stated through
  `E[|Xₙ| ∧ 1 | 𝓕ₙ] → 0` or `E[Xₙ² | 𝓕ₙ] → 0` in probability.
* `measure_abs_empProc_ge_le`: Chebyshev's inequality `Pⁿ(|𝔾ₙ g| ≥ ε) ≤ P g² / ε²`.
* `measure_abs_empProc_crossFit_ge_le`: with a nuisance estimate `η̂` independent of the main
  sample, `Pr(|𝔾ₙ h_{η̂}| ≥ ε) ≤ E[min(1, P h_{η̂}² / ε²)]`, the conditional Chebyshev bound
  at the heart of Step 3 of the proof of Theorem 3.1 (DML2 case), p. C56 (the bound on
  `I_{3,k}`), and of the bound on `I_{1,k}` in Step 2, p. C55.
* `tendstoInMeasure_empProc_crossFit_of_law` (law `Pₙ` varying with `n`) and
  `tendstoInMeasure_empProc_crossFit` (fixed `P`): if `P h_{n,η̂ₙ}² → 0` in probability then
  `𝔾ₙ h_{n,η̂ₙ} → 0` in probability.
* `tendsto_measure_empProc_crossFit_OP_of_law`, `tendsto_measure_empProc_crossFit_OP`: the rate
  form used on p. C56: if
  `P h_{n,η̂ₙ}² ≤ rₙ²` with probability tending to one, then `𝔾ₙ h_{n,η̂ₙ} = O_P(rₙ)`
  (the statement `I_{3,k} = O_{P_N}(r'_N)`).
* `tendstoInMeasure_avg_folds`: averaging over a fixed number `K` of folds preserves `o_P(1)`
  remainders (the reduction "because `K` is a fixed integer … it suffices to show … for any
  `k ∈ [K]`" in Steps 2 and 3, p. C55).

## Deviations and conventions (the library's own)

* The paper writes `Pr(‖Xₘ‖ > εₘ | Yₘ) ≤ E[‖Xₘ‖^q / εₘ^q | Yₘ] ∨ 1` in the proof of
  Lemma 6.1(a) (presumably `∧ 1` is meant); the inequality used is
  `Pr(· | Yₘ) ≤ E[‖Xₘ‖^q/εₘ^q | Yₘ]` almost surely, which is
  what `tendstoInMeasure_condProb_of_condExp_rpow` proves. The paper assumes `q ≥ 1`; `q > 0`
  suffices and is what is assumed here. Since Mathlib's `condExp` of a non-integrable function is
  `0`, the integrability of `‖Xₘ‖^q` is an explicit hypothesis.
* The sample in the cross-fitting statements is `(X₀, …, X_{n−1})` with joint law `Pⁿ`, and the
  nuisance estimate `η̂ₙ = Zₙ` takes values in a fixed measurable space `𝒵`; the paper's fold
  `I_k` of size `n` and auxiliary sample `(Wᵢ)_{i ∈ I_k^c}` are encoded by the hypothesis that
  `Zₙ` is independent of the main sample. The score difference `ψ(·; θ₀, η̂) − ψ(·; θ₀, η₀)` is a
  jointly measurable `h n : 𝒵 → 𝒳 → ℝ` with `h n z ∈ L²(P)` for every `z`. The paper's scores are
  vector valued; the statements here are for one coordinate, which suffices for a fixed
  dimension (apply them coordinatewise).
* The paper's proof conditions on `(Wᵢ)_{i ∈ I_k^c}` through `E[· | (Wᵢ)_{i∈I_k^c}]`; here the
  conditional probability given `η̂ₙ` is realized explicitly through independence, as the
  `Pⁿ`-probability of the event with the nuisance value frozen (Fubini on the product law),
  and the uniform-integrability argument of Lemma 6.1 is then applied to the `[0, 1]`-valued
  bound `min(1, P h_{η̂}² / ε²)`.
* Square-integrability `h n z ∈ L²(P)` is assumed for every nuisance value `z`, not only on the
  realization set `T_N`; Bochner-integral conventions make this necessary for the stated bound.
* The paper argues along an arbitrary sequence `P_N ∈ 𝒫_N` (p. C53). The `_of_law` versions of
  the asymptotic statements allow a law `Pₙ` varying with `n`; the versions without the suffix
  fix `P` and take the main sample from one i.i.d. sequence. The finite-`n` bound
  `measure_abs_empProc_crossFit_ge_le` applies verbatim with `P = P_N`.
* In the rate form the deterministic rates `rₙ` are required to be strictly positive. The
  version with square-integrability required only on `T_N` and the `O_P` notation is
  `isBigOInProbability_empProc_crossFit_of_mem` in `EmpiricalProcess.Literature.DoubleMLRates`.

## Formalized elsewhere; not formalized

Theorem 3.1 for a scalar parameter (DML2 and DML1) is in
`EmpiricalProcess.Literature.DoubleMLLinear`; Theorem 3.2 and Corollary 3.1 for a scalar
parameter are in `EmpiricalProcess.Literature.DoubleMLVariance`; the linear expansion of
Theorem 3.1 for a vector parameter (DML2) is in `EmpiricalProcess.Literature.DoubleMLVector`.
The `O_P(ρ_N)` rate of Theorem 3.1 (scalar) and the rate form of the cross-fitting bounds are
in `EmpiricalProcess.Literature.DoubleMLRates`; the von Bahr–Esseen inequality and the rate of
the step (A.25) of Theorem 3.2 in `EmpiricalProcess.Literature.DoubleMLVonBahrEsseen`; the
matrix-studentized form of Theorem 3.2 in `EmpiricalProcess.Literature.DoubleMLStudentized`.
Lemma 6.3 is in `EmpiricalProcess.Literature.DoubleMLNonlinear`; Lemma 6.2 (the maximal
inequality quoted from Chernozhukov et al. 2014), its conditional application in Lemma 6.3 and
Lemma 6.3 without the corresponding hypotheses are in
`EmpiricalProcess.Literature.DoubleMLMaximal`; Theorem 3.3 for the DML1 estimator is in
`EmpiricalProcess.Literature.DoubleMLNonlinearCLT`.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

section Conditional

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- Random variables with values in `[0, 1]` that converge to `0` in probability have means
converging to `0`. This is the uniform-integrability step in the proof of Lemma 6.1(a), p. C50
(proved here directly from `∫ g ≤ δ + Pr(g ≥ δ)`). -/
theorem tendsto_integral_of_tendstoInMeasure_of_le_one [IsProbabilityMeasure μ]
    {g : ℕ → Ω → ℝ} (hgm : ∀ n, Measurable (g n)) (hg0 : ∀ n, 0 ≤ᵐ[μ] g n)
    (hg1 : ∀ n, g n ≤ᵐ[μ] fun _ => 1) (hg : TendstoInMeasure μ g atTop 0) :
    Tendsto (fun n => ∫ ω, g n ω ∂μ) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hg
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hg (δ / 2) (half_pos hδ))) (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn => ?_⟩
  have hmeas := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hmeas
  set s := {x | δ / 2 ≤ dist (g n x) ((0 : Ω → ℝ) x)} with hs
  have hsm : MeasurableSet s :=
    measurableSet_le measurable_const ((hgm n).dist measurable_const)
  have hle : g n ≤ᵐ[μ] fun ω => δ / 2 + s.indicator (1 : Ω → ℝ) ω := by
    filter_upwards [hg0 n, hg1 n] with ω h0 h1
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω, Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem hω]
      have hω' : |g n ω| < δ / 2 := by simpa [hs, Real.dist_eq] using hω
      have := le_abs_self (g n ω); linarith
  have hgi : Integrable (g n) μ := by
    refine Integrable.of_bound (hgm n).aestronglyMeasurable 1 ?_
    filter_upwards [hg0 n, hg1 n] with ω h0 h1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hI : Integrable (s.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hsm
  have hint : ∫ ω, g n ω ∂μ ≤ δ / 2 + μ.real s := by
    calc ∫ ω, g n ω ∂μ ≤ ∫ ω, (δ / 2 + s.indicator (1 : Ω → ℝ) ω) ∂μ :=
          integral_mono_ae hgi ((integrable_const _).add hI) hle
      _ = δ / 2 + μ.real s := by
          rw [integral_add (integrable_const _) hI,
            integral_const, integral_indicator_one hsm]
          simp
  have hnn : 0 ≤ ∫ ω, g n ω ∂μ := integral_nonneg_of_ae (hg0 n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- If `0 ≤ fₙ ≤ gₙ` almost surely and `gₙ → 0` in probability, then `fₙ → 0` in
probability. -/
theorem tendstoInMeasure_zero_of_le {f g : ℕ → Ω → ℝ} (hf0 : ∀ n, 0 ≤ᵐ[μ] f n)
    (hfg : ∀ n, f n ≤ᵐ[μ] g n) (hg : TendstoInMeasure μ g atTop 0) :
    TendstoInMeasure μ f atTop 0 := by
  rw [tendstoInMeasure_iff_dist] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg ε hε)
    (fun _ => zero_le) (fun n => measure_mono_ae ?_)
  filter_upwards [hf0 n, hfg n] with ω h0 h1 hω
  simp only [Pi.zero_apply, Real.dist_eq, sub_zero] at hω ⊢
  rw [abs_of_nonneg h0] at hω
  exact hω.trans (h1.trans (le_abs_self _))

/-- Conditional expectations of `[0, 1]`-valued functions are `[0, 1]`-valued. -/
theorem condExp_mem_Icc [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f : Ω → ℝ} (hf : Measurable[mΩ] f) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) :
    (0 ≤ᵐ[μ] μ[f | m]) ∧ (μ[f | m] ≤ᵐ[μ] fun _ => 1) := by
  have hfi : Integrable f μ := by
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]; exact hf1 ω
  refine ⟨condExp_nonneg (Eventually.of_forall hf0), ?_⟩
  have h := condExp_mono (m := m) hfi (integrable_const (1 : ℝ)) (Eventually.of_forall hf1)
  rwa [condExp_const hm] at h

/-- **Lemma 6.1(a), first part** (p. C50), for events: if `Pr(Aₘ | 𝓕ₘ) → 0` in probability,
then `Pr(Aₘ) → 0`. The conditional probability is `E[1_{Aₘ} | 𝓕ₘ]`. -/
theorem tendsto_measure_of_condExp_indicator [IsProbabilityMeasure μ]
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ mΩ) {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n))
    (h : TendstoInMeasure μ (fun n => μ[(A n).indicator (1 : Ω → ℝ) | m n]) atTop 0) :
    Tendsto (fun n => μ (A n)) atTop (𝓝 0) := by
  have hb := fun n => condExp_mem_Icc (μ := μ) (hm n)
    ((measurable_const (a := (1 : ℝ))).indicator (hA n))
    (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    (fun ω => by by_cases hω : ω ∈ A n <;> simp [hω])
  have key := tendsto_integral_of_tendstoInMeasure_of_le_one
    (fun n => (stronglyMeasurable_condExp.mono (hm n)).measurable) (fun n => (hb n).1)
    (fun n => (hb n).2) h
  have hreal : Tendsto (fun n => μ.real (A n)) atTop (𝓝 0) := by
    refine key.congr fun n => ?_
    rw [integral_condExp (hm n)]
    exact integral_indicator_one (hA n)
  simpa [measureReal_def, ENNReal.tendsto_toReal_zero_iff (fun n => measure_ne_top μ (A n))]
    using hreal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {β : Type*} [mβ : MeasurableSpace β]

/-- **Lemma 6.1(a), first part** (p. C50), in the paper's form: for random vectors `Xₘ`,
`Yₘ` and constants `εₘ`, if `Pr(‖Xₘ‖ > εₘ | Yₘ) → 0` in probability, then
`Pr(‖Xₘ‖ > εₘ) → 0`. (The hypothesis `εₘ → 0` of the paper is not needed.) -/
theorem tendsto_measure_of_condProb [IsProbabilityMeasure μ] {X : ℕ → Ω → E}
    (hX : ∀ n, Measurable (X n)) {Y : ℕ → Ω → β} (hY : ∀ n, Measurable (Y n)) (ε : ℕ → ℝ)
    (h : TendstoInMeasure μ (fun n => μ[{ω | ε n < ‖X n ω‖}.indicator (1 : Ω → ℝ) |
      MeasurableSpace.comap (Y n) mβ]) atTop 0) :
    Tendsto (fun n => μ {ω | ε n < ‖X n ω‖}) atTop (𝓝 0) :=
  tendsto_measure_of_condExp_indicator (fun n => (hY n).comap_le)
    (fun n => measurableSet_lt measurable_const (hX n).norm) h

/-- **Lemma 6.1(a), second part** (p. C50), the conditional Markov inequality: if
`E[‖Xₘ‖^q / εₘ^q | 𝓕ₘ] → 0` in probability for some `q > 0` and `εₘ > 0`, then
`Pr(‖Xₘ‖ > εₘ | 𝓕ₘ) → 0` in probability. -/
theorem tendstoInMeasure_condProb_of_condExp_rpow [IsProbabilityMeasure μ]
    {m : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → E} (hX : ∀ n, Measurable (X n)) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) {q : ℝ} (hq : 0 < q)
    (hint : ∀ n, Integrable (fun ω => ‖X n ω‖ ^ q / ε n ^ q) μ)
    (h : TendstoInMeasure μ (fun n => μ[fun ω => ‖X n ω‖ ^ q / ε n ^ q | m n]) atTop 0) :
    TendstoInMeasure μ
      (fun n => μ[{ω | ε n < ‖X n ω‖}.indicator (1 : Ω → ℝ) | m n]) atTop 0 := by
  refine tendstoInMeasure_zero_of_le (fun n => ?_) (fun n => ?_) h
  · exact condExp_nonneg (Eventually.of_forall fun ω =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  · have hAm : MeasurableSet {ω | ε n < ‖X n ω‖} :=
      measurableSet_lt measurable_const (hX n).norm
    refine condExp_mono ((integrable_const (1 : ℝ)).indicator hAm) (hint n)
      (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ {ω | ε n < ‖X n ω‖}
    · rw [Set.indicator_of_mem hω, Pi.one_apply, one_le_div (Real.rpow_pos_of_pos (hε n) q)]
      exact Real.rpow_le_rpow (hε n).le (le_of_lt hω) hq.le
    · rw [Set.indicator_of_notMem hω]
      exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) q) (Real.rpow_nonneg (hε n).le q)

/-- **Lemma 6.1(a)** (p. C50), both parts combined: if `E[‖Xₘ‖^q / εₘ^q | Yₘ] → 0` in
probability for some `q > 0` and `εₘ > 0`, then `Pr(‖Xₘ‖ > εₘ) → 0`. -/
theorem tendsto_measure_of_condExp_rpow [IsProbabilityMeasure μ] {X : ℕ → Ω → E}
    (hX : ∀ n, Measurable (X n)) {Y : ℕ → Ω → β} (hY : ∀ n, Measurable (Y n)) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) {q : ℝ} (hq : 0 < q)
    (hint : ∀ n, Integrable (fun ω => ‖X n ω‖ ^ q / ε n ^ q) μ)
    (h : TendstoInMeasure μ (fun n => μ[fun ω => ‖X n ω‖ ^ q / ε n ^ q |
      MeasurableSpace.comap (Y n) mβ]) atTop 0) :
    Tendsto (fun n => μ {ω | ε n < ‖X n ω‖}) atTop (𝓝 0) :=
  tendsto_measure_of_condProb hX hY ε
    (tendstoInMeasure_condProb_of_condExp_rpow hX hε hq hint h)

/-- **Lemma 6.1(b)** (p. C50): if `‖Xₘ‖ = O_P(Aₘ)` conditionally on `Yₘ`, i.e.
`Pr(‖Xₘ‖ > ℓₘ Aₘ | Yₘ) → 0` in probability for every `ℓₘ → ∞`, then `‖Xₘ‖ = O_P(Aₘ)`
unconditionally. (Positivity of the constants `Aₘ` is not needed.) -/
theorem tendsto_measure_of_condProb_OP [IsProbabilityMeasure μ] {X : ℕ → Ω → E}
    (hX : ∀ n, Measurable (X n)) {Y : ℕ → Ω → β} (hY : ∀ n, Measurable (Y n)) (A : ℕ → ℝ)
    (h : ∀ ℓ : ℕ → ℝ, Tendsto ℓ atTop atTop →
      TendstoInMeasure μ (fun n => μ[{ω | ℓ n * A n < ‖X n ω‖}.indicator (1 : Ω → ℝ) |
        MeasurableSpace.comap (Y n) mβ]) atTop 0) :
    ∀ ℓ : ℕ → ℝ, Tendsto ℓ atTop atTop →
      Tendsto (fun n => μ {ω | ℓ n * A n < ‖X n ω‖}) atTop (𝓝 0) :=
  fun ℓ hℓ => tendsto_measure_of_condProb hX hY (fun n => ℓ n * A n) (h ℓ hℓ)

/-- (Library form.) Conditional convergence in probability implies convergence in probability:
if `E[|Xₙ| ∧ 1 | 𝓕ₙ] → 0` in probability, then `Xₙ → 0` in probability. This is the form of
Lemma 6.1(a) (p. C50) that needs no integrability hypothesis. -/
theorem tendstoInMeasure_zero_of_condExp_min_one [IsProbabilityMeasure μ]
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ mΩ) {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n))
    (h : TendstoInMeasure μ (fun n => μ[fun ω => min |X n ω| 1 | m n]) atTop 0) :
    TendstoInMeasure μ X atTop 0 := by
  have hmm : ∀ n, Measurable fun ω => min |X n ω| 1 := fun n =>
    (continuous_abs.measurable.comp (hX n)).min measurable_const
  have hb := fun n => condExp_mem_Icc (μ := μ) (hm n) (hmm n)
    (fun ω => le_min (abs_nonneg _) zero_le_one) (fun ω => min_le_right _ _)
  have key := tendsto_integral_of_tendstoInMeasure_of_le_one
    (fun n => (stronglyMeasurable_condExp.mono (hm n)).measurable) (fun n => (hb n).1)
    (fun n => (hb n).2) h
  have hint : Tendsto (fun n => ∫ ω, min |X n ω| 1 ∂μ) atTop (𝓝 0) :=
    key.congr fun n => integral_condExp (hm n)
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε zero_lt_one
  have hmi : ∀ n, Integrable (fun ω => min |X n ω| 1) μ := fun n => by
    refine Integrable.of_bound (hmm n).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
    exact min_le_right _ _
  have hbound : ∀ n, μ.real {x | ε ≤ dist (X n x) ((0 : Ω → ℝ) x)} ≤
      ε'⁻¹ * ∫ ω, min |X n ω| 1 ∂μ := by
    intro n
    have hM := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => le_min (abs_nonneg (X n ω)) zero_le_one) (hmi n) ε'
    rw [le_inv_mul_iff₀ hε'0]
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hε'0.le) hM
    intro ω hω
    have hω' : ε ≤ |X n ω| := by simpa [Real.dist_eq] using hω
    show ε' ≤ min |X n ω| 1
    exact le_min ((min_le_left _ _).trans hω') (min_le_right _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => measureReal_nonneg) hbound
  simpa using hint.const_mul ε'⁻¹

/-- (Library form.) Conditional convergence in probability implies convergence in probability,
second-moment form: if `Xₙ² ` is integrable and `E[Xₙ² | 𝓕ₙ] → 0` in probability, then `Xₙ → 0` in
probability (Lemma 6.1(a), p. C50, with `q = 2` and fixed `ε`). -/
theorem tendstoInMeasure_zero_of_condExp_sq [IsProbabilityMeasure μ]
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ mΩ) {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hint : ∀ n, Integrable (fun ω => X n ω ^ 2) μ)
    (h : TendstoInMeasure μ (fun n => μ[fun ω => X n ω ^ 2 | m n]) atTop 0) :
    TendstoInMeasure μ X atTop 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hA : ∀ n, MeasurableSet {ω | ε ≤ |X n ω|} := fun n =>
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hX n))
  have hc : TendstoInMeasure μ
      (fun n => μ[{ω | ε ≤ |X n ω|}.indicator (1 : Ω → ℝ) | m n]) atTop 0 := by
    have hscaled : TendstoInMeasure μ
        (fun n => μ[fun ω => (ε ^ 2)⁻¹ * X n ω ^ 2 | m n]) atTop 0 := by
      have h2 : TendstoInMeasure μ
          (fun n ω => (ε ^ 2)⁻¹ * μ[fun ω => X n ω ^ 2 | m n] ω) atTop 0 := by
        rw [tendstoInMeasure_iff_dist] at h ⊢
        intro δ hδ
        have hεpos : 0 < (ε ^ 2)⁻¹ := by positivity
        convert h (δ * ε ^ 2) (by positivity) using 3 with n
        ext ω
        simp only [Set.mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero, abs_mul,
          abs_of_pos hεpos]
        rw [le_inv_mul_iff₀ (by positivity), mul_comm]
      exact h2.congr_left fun n => (condExp_smul (μ := μ) ((ε ^ 2)⁻¹)
        (fun ω => X n ω ^ 2) (m n)).symm
    refine tendstoInMeasure_zero_of_le (fun n => ?_) (fun n => ?_) hscaled
    · exact condExp_nonneg (Eventually.of_forall fun ω =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    · refine condExp_mono ((integrable_const (1 : ℝ)).indicator (hA n))
        ((hint n).const_mul _) (Eventually.of_forall fun ω => ?_)
      by_cases hω : ω ∈ {ω | ε ≤ |X n ω|}
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        show 1 ≤ (ε ^ 2)⁻¹ * X n ω ^ 2
        rw [inv_mul_eq_div,
          one_le_div (by positivity), ← sq_abs (X n ω)]
        exact pow_le_pow_left₀ hε.le (by simpa using hω) 2
      · rw [Set.indicator_of_notMem hω]; show 0 ≤ (ε ^ 2)⁻¹ * X n ω ^ 2; positivity
  have := tendsto_measure_of_condExp_indicator hm hA hc
  simpa [Real.dist_eq] using this

end Conditional

section CrossFitting

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Chebyshev's inequality for the empirical process** under the product law `Pⁿ`:
`Pⁿ(|𝔾ₙ g| ≥ ε) ≤ P g² / ε²` for `g ∈ L²(P)`. This is the unconditional form of the bounds
`E[I²_{3,k} | (Wᵢ)_{i∈I_k^c}] ≤ (r'_N)²` and `E[I²_{1,k} | ⋯] ≤ c₁²/n` on pp. C55–C56, with
`Var(𝔾ₙ g) = Var_P(g) ≤ P g²`. -/
theorem measure_abs_empProc_ge_le (P : Measure 𝒳) [IsProbabilityMeasure P] {g : 𝒳 → ℝ}
    (hg : MemLp g 2 P) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (Measure.pi fun _ : Fin n => P) {y | ε ≤ |empProc P g y|} ≤
      ENNReal.ofReal ((∫ x, g x ^ 2 ∂P) / ε ^ 2) := by
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  set c := ∫ x, g x ∂P with hc
  have hY : ∀ _ : Fin n, MemLp (fun x => g x - c) 2 P := fun _ => hg.sub (memLp_const c)
  set S : (Fin n → 𝒳) → ℝ := ∑ i : Fin n, fun y => g (y i) - c with hS
  have hYi : ∀ i : Fin n, MemLp (fun y : Fin n → 𝒳 => g (y i) - c) 2 Pn := fun i =>
    (hY i).comp_measurePreserving (measurePreserving_eval (fun _ => P) i)
  have hSmem : MemLp S 2 Pn := memLp_finsetSum' _ fun i _ => hYi i
  have hT : (fun y => empProc P g y) = fun y => (Real.sqrt n)⁻¹ * S y := by
    funext y; simp [empProc, hS, Finset.sum_apply, hc]
  have hTmem : MemLp (fun y => empProc P g y) 2 Pn := by
    rw [hT]; exact hSmem.const_mul _
  have hgi : ∀ i : Fin n, ∫ y, g (y i) ∂Pn = c := fun i => by
    have hmp := measurePreserving_eval (fun _ : Fin n => P) i
    rw [← integral_map (measurable_pi_apply i).aemeasurable
      (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable), hmp.map_eq]
  have hmean : ∫ y, empProc P g y ∂Pn = 0 := by
    rw [hT, integral_const_mul]
    have : ∫ y, S y ∂Pn = 0 := by
      simp only [hS, Finset.sum_apply]
      rw [integral_finsetSum _ fun i _ => (hYi i).integrable one_le_two]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_sub ((hYi i).integrable one_le_two |>.add (integrable_const c) |>.congr
        (Eventually.of_forall fun y => by simp)) (integrable_const c), hgi i]
      simp
    rw [this, mul_zero]
  have hvarS : Var[S; Pn] = n * Var[g; P] := by
    have h1 := variance_sum_pi (μ := fun _ : Fin n => P) (X := fun _ x => g x - c) hY
    rw [hS, h1]
    simp [variance_sub_const hg.aestronglyMeasurable c]
  have hvarT : Var[fun y => empProc P g y; Pn] ≤ ∫ x, g x ^ 2 ∂P := by
    rw [hT, variance_const_mul, hvarS]
    have hv0 : 0 ≤ Var[g; P] := variance_nonneg _ _
    have hv : Var[g; P] ≤ ∫ x, g x ^ 2 ∂P := by
      simpa using variance_le_expectation_sq (μ := P) hg.aestronglyMeasurable
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp only [Nat.cast_zero, zero_mul, mul_zero]
      exact integral_nonneg fun x => sq_nonneg _
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      rw [inv_pow, Real.sq_sqrt hn'.le, ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
      exact hv
  have hcheb := meas_ge_le_variance_div_sq hTmem hε
  rw [hmean] at hcheb
  simp only [sub_zero] at hcheb
  exact hcheb.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hvarT (by positivity)))

variable {Ω : Type*} [MeasurableSpace Ω] {𝒵 : Type*} [MeasurableSpace 𝒵]

omit [MeasurableSpace Ω] in
/-- Joint measurability of `(z, y) ↦ 𝔾ₙ h_z (y)` for a jointly measurable `h`. -/
theorem measurable_empProc_uncurry (P : Measure 𝒳) [SFinite P] {n : ℕ} {h : 𝒵 → 𝒳 → ℝ}
    (hh : Measurable (Function.uncurry h)) :
    Measurable fun p : 𝒵 × (Fin n → 𝒳) => empProc P (h p.1) p.2 := by
  have hI : Measurable fun z => ∫ x, h z x ∂P :=
    (hh.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  unfold empProc
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _
  exact (hh.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).sub
    (hI.comp measurable_fst)

/-- **The conditional Chebyshev bound of cross-fitting** (Step 3 of the proof of Theorem 3.1,
DML2 case, p. C56, bound on `I_{3,k}`; also Step 2, p. C55, bound on `I_{1,k}`). Let the main
sample `S = (X₀, …, X_{n−1})` have law `Pⁿ` and let the nuisance estimate `Z = η̂` be
independent of `S`. For a jointly measurable `h : 𝒵 → 𝒳 → ℝ` with `h z ∈ L²(P)` for all `z`,
`Pr(|𝔾ₙ h_Z| ≥ ε) ≤ E[min(1, P h_Z² / ε²)]`.

The integrand `min(1, P h_z²/ε²)` bounds the conditional probability `Pr(|𝔾ₙ h_Z| ≥ ε | Z = z)`,
which by independence is the `Pⁿ`-probability with `z` frozen (the paper: "conditional on
`(Wᵢ)_{i∈I_k^c}`, the estimator `η̂_{0,k}` is non-stochastic"). -/
theorem measure_abs_empProc_crossFit_ge_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ} {S : Ω → Fin n → 𝒳} (hS : Measurable S)
    (hlaw : μ.map S = Measure.pi fun _ => P) {Z : Ω → 𝒵} (hZ : Measurable Z)
    (hind : IndepFun Z S μ) {h : 𝒵 → 𝒳 → ℝ} (hh : Measurable (Function.uncurry h))
    (hL2 : ∀ z, MemLp (h z) 2 P) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε ≤ |empProc P (h (Z ω)) (S ω)|} ≤
      ∫⁻ ω, ENNReal.ofReal (min 1 ((∫ x, h (Z ω) x ^ 2 ∂P) / ε ^ 2)) ∂μ := by
  set B : Set (𝒵 × (Fin n → 𝒳)) := {p | ε ≤ |empProc P (h p.1) p.2|} with hB
  have hBm : MeasurableSet B :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_empProc_uncurry P hh))
  have hV : Measurable fun z => ∫ x, h z x ^ 2 ∂P :=
    ((hh.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hF : Measurable fun z => ENNReal.ofReal (min 1 ((∫ x, h z x ^ 2 ∂P) / ε ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.min (hV.div_const _))
  have hjoint : μ.map (fun ω => (Z ω, S ω)) = (μ.map Z).prod (Measure.pi fun _ => P) := by
    rw [hind.map_prod_eq_prod_map_map hZ.aemeasurable hS.aemeasurable, hlaw]
  calc μ {ω | ε ≤ |empProc P (h (Z ω)) (S ω)|}
      = μ.map (fun ω => (Z ω, S ω)) B := by
        rw [Measure.map_apply (hZ.prodMk hS) hBm]; rfl
    _ = ∫⁻ z, (Measure.pi fun _ : Fin n => P) (Prod.mk z ⁻¹' B) ∂(μ.map Z) := by
        rw [hjoint, Measure.prod_apply hBm]
    _ ≤ ∫⁻ z, ENNReal.ofReal (min 1 ((∫ x, h z x ^ 2 ∂P) / ε ^ 2)) ∂(μ.map Z) := by
        refine lintegral_mono fun z => ?_
        change (Measure.pi fun _ : Fin n => P) {y | ε ≤ |empProc P (h z) y|} ≤ _
        rcases le_total 1 ((∫ x, h z x ^ 2 ∂P) / ε ^ 2) with h1 | h1
        · rw [min_eq_left h1, ENNReal.ofReal_one]; exact prob_le_one
        · rw [min_eq_right h1]; exact measure_abs_empProc_ge_le P (hL2 z) hε n
    _ = ∫⁻ ω, ENNReal.ofReal (min 1 ((∫ x, h (Z ω) x ^ 2 ∂P) / ε ^ 2)) ∂μ :=
        lintegral_map hF hZ

/-- **Cross-fitting replaces the Donsker condition** (Step 3 of the proof of Theorem 3.1, DML2
case, p. C56, in `o_P` form), along a sequence of laws as in the paper (which fixes an
arbitrary sequence `P_N ∈ 𝒫_N`, p. C53). For each `n`, let the main sample `Sₙ` have law
`(Pₙ)ⁿ`, let `η̂ₙ = Zₙ` be independent of `Sₙ`, and let `hₙ : 𝒵 → 𝒳 → ℝ` be jointly measurable
with `hₙ(z, ·) ∈ L²(Pₙ)` for every `z` (in the paper `hₙ(η, ·) = ψ(·; θ₀, η) − ψ(·; θ₀, η₀)`).
If `∫ hₙ(η̂ₙ, x)² dPₙ(x) → 0` in probability, then `𝔾ₙ hₙ(η̂ₙ, ·) → 0` in probability. No
complexity (Donsker or entropy) condition on `{hₙ(z, ·)}` is needed.

All `(Zₙ, Sₙ)` live on one probability space `(Ω, μ)`; since each event involves only one
`n`, this is no restriction (only the joint law of `(Zₙ, Sₙ)` for each `n` matters). -/
theorem tendstoInMeasure_empProc_crossFit_of_law {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ℕ → Measure 𝒳) [hP : ∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω → Fin n → 𝒳}
    (hS : ∀ n, Measurable (S n)) (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n)
    {Z : ℕ → Ω → 𝒵} (hZ : ∀ n, Measurable (Z n)) (hind : ∀ n, IndepFun (Z n) (S n) μ)
    {h : ℕ → 𝒵 → 𝒳 → ℝ} (hh : ∀ n, Measurable (Function.uncurry (h n)))
    (hL2 : ∀ n z, MemLp (h n z) 2 (P n))
    (hV : TendstoInMeasure μ (fun n ω => ∫ x, h n (Z n ω) x ^ 2 ∂(P n)) atTop 0) :
    TendstoInMeasure μ (fun n ω => empProc (P n) (h n (Z n ω)) (S n ω)) atTop 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := by positivity
  set V : ℕ → Ω → ℝ := fun n ω => ∫ x, h n (Z n ω) x ^ 2 ∂(P n) with hVdef
  set G : ℕ → Ω → ℝ := fun n ω => min 1 (V n ω / ε ^ 2) with hG
  have hVm : ∀ n, Measurable (V n) := fun n =>
    (((hh n).pow_const 2).stronglyMeasurable.integral_prod_right' (ν := P n)).measurable.comp
      (hZ n)
  have hGm : ∀ n, Measurable (G n) := fun n => measurable_const.min ((hVm n).div_const _)
  have hV0 : ∀ n ω, 0 ≤ V n ω := fun n ω => integral_nonneg fun x => sq_nonneg _
  have hG0 : ∀ n ω, 0 ≤ G n ω := fun n ω =>
    le_min zero_le_one (div_nonneg (hV0 n ω) hε2.le)
  have hG1 : ∀ n ω, G n ω ≤ 1 := fun n ω => min_le_left _ _
  have hGconv : TendstoInMeasure μ G atTop 0 := by
    rw [tendstoInMeasure_iff_dist] at hV ⊢
    intro δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hV (δ * ε ^ 2) (by positivity)) (fun _ => zero_le) (fun n => measure_mono ?_)
    intro ω hω
    have hω' : δ ≤ G n ω := by simpa [Real.dist_eq, abs_of_nonneg (hG0 n ω)] using hω
    have : δ ≤ V n ω / ε ^ 2 := hω'.trans (min_le_right _ _)
    rw [le_div_iff₀ hε2] at this
    simpa [Real.dist_eq, abs_of_nonneg (hV0 n ω)] using this
  have hint := tendsto_integral_of_tendstoInMeasure_of_le_one hGm
    (fun n => Eventually.of_forall (hG0 n)) (fun n => Eventually.of_forall (hG1 n)) hGconv
  have hGi : ∀ n, Integrable (G n) μ := fun n => by
    refine Integrable.of_bound (hGm n).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 n ω)]; exact hG1 n ω
  have hlint : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (G n ω) ∂μ) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_ofReal hint).congr fun n =>
      ofReal_integral_eq_lintegral_ofReal (hGi n) (Eventually.of_forall (hG0 n))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlint
    (fun _ => zero_le) (fun n => ?_)
  have hb := measure_abs_empProc_crossFit_ge_le (P n) (hS n) (hlaw n) (hZ n) (hind n)
    (hh n) (hL2 n) hε
  refine le_of_eq_of_le ?_ hb
  congr 1
  ext ω
  simp

/-- `tendstoInMeasure_empProc_crossFit_of_law` for a fixed law `P` and a main sample
`(X₀, …, X_{n−1})` taken from one i.i.d. sequence with law `P`. -/
theorem tendstoInMeasure_empProc_crossFit {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : Measure 𝒳) [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hiid : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) {Z : ℕ → Ω → 𝒵}
    (hZ : ∀ n, Measurable (Z n)) (hind : ∀ n, IndepFun (Z n) (fun ω (i : Fin n) => X i ω) μ)
    {h : ℕ → 𝒵 → 𝒳 → ℝ} (hh : ∀ n, Measurable (Function.uncurry (h n)))
    (hL2 : ∀ n z, MemLp (h n z) 2 P)
    (hV : TendstoInMeasure μ (fun n ω => ∫ x, h n (Z n ω) x ^ 2 ∂P) atTop 0) :
    TendstoInMeasure μ (fun n ω => empProc P (h n (Z n ω)) (fun i : Fin n => X i ω)) atTop 0 :=
  tendstoInMeasure_empProc_crossFit_of_law (fun _ => P) (S := fun n ω (i : Fin n) => X i ω)
    (fun _ => measurable_pi_iff.2 fun i => hX i) (fun n => map_sample_eq_pi hX hiid hlaw n)
    hZ hind hh hL2 hV

/-- **Cross-fitting, rate form** (Step 3 of the proof of Theorem 3.1, DML2 case, p. C56:
"`I_{3,k} = O_{P_N}(r'_N)` by Lemma 6.1"), along a sequence of laws `Pₙ` as in
`tendstoInMeasure_empProc_crossFit_of_law`. If `Pₙ hₙ(η̂ₙ, ·)² ≤ rₙ²` with probability tending
to one (in the paper, on the event `η̂_{0,k} ∈ T_N` and by the definition of `r'_N` in
Assumption 3.2), then `𝔾ₙ hₙ(η̂ₙ, ·) = O_P(rₙ)`: `Pr(|𝔾ₙ hₙ(η̂ₙ, ·)| ≥ ℓₙ rₙ) → 0` for every
`ℓₙ → ∞`. The rates `rₙ` are deterministic and are required to be strictly positive (the
library's convention; harmless, since a vanishing rate can be replaced by any positive upper
bound). -/
theorem tendsto_measure_empProc_crossFit_OP_of_law {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ℕ → Measure 𝒳) [hP : ∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω → Fin n → 𝒳}
    (hS : ∀ n, Measurable (S n)) (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n)
    {Z : ℕ → Ω → 𝒵} (hZ : ∀ n, Measurable (Z n)) (hind : ∀ n, IndepFun (Z n) (S n) μ)
    {h : ℕ → 𝒵 → 𝒳 → ℝ} (hh : ∀ n, Measurable (Function.uncurry (h n)))
    (hL2 : ∀ n z, MemLp (h n z) 2 (P n)) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hV : Tendsto (fun n => μ {ω | r n ^ 2 < ∫ x, h n (Z n ω) x ^ 2 ∂(P n)}) atTop (𝓝 0))
    {ℓ : ℕ → ℝ} (hℓ : Tendsto ℓ atTop atTop) :
    Tendsto (fun n => μ {ω | ℓ n * r n ≤ |empProc (P n) (h n (Z n ω)) (S n ω)|})
      atTop (𝓝 0) := by
  set V : ℕ → Ω → ℝ := fun n ω => ∫ x, h n (Z n ω) x ^ 2 ∂(P n) with hVdef
  have hVm : ∀ n, Measurable (V n) := fun n =>
    (((hh n).pow_const 2).stronglyMeasurable.integral_prod_right' (ν := P n)).measurable.comp
      (hZ n)
  have hA : ∀ n, MeasurableSet {ω | r n ^ 2 < V n ω} := fun n =>
    measurableSet_lt measurable_const (hVm n)
  have hℓ2 : Tendsto (fun n => ENNReal.ofReal ((ℓ n ^ 2)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (ℓ n ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hℓ)
    simpa using ENNReal.tendsto_ofReal h1
  have hsum : Tendsto (fun n => μ {ω | r n ^ 2 < V n ω} + ENNReal.ofReal ((ℓ n ^ 2)⁻¹))
      atTop (𝓝 0) := by simpa using hV.add hℓ2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hℓ.eventually_gt_atTop 0] with n hℓn
  have hε : 0 < ℓ n * r n := mul_pos hℓn (hr n)
  have hb := measure_abs_empProc_crossFit_ge_le (P n) (hS n) (hlaw n) (hZ n) (hind n)
    (hh n) (hL2 n) hε
  refine hb.trans ?_
  have hpt : ∀ ω, ENNReal.ofReal (min 1 (V n ω / (ℓ n * r n) ^ 2)) ≤
      {ω | r n ^ 2 < V n ω}.indicator 1 ω + ENNReal.ofReal ((ℓ n ^ 2)⁻¹) := by
    intro ω
    by_cases hω : ω ∈ {ω | r n ^ 2 < V n ω}
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      calc ENNReal.ofReal (min 1 (V n ω / (ℓ n * r n) ^ 2)) ≤ ENNReal.ofReal 1 :=
            ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ = 1 := ENNReal.ofReal_one
        _ ≤ _ := le_self_add
    · rw [Set.indicator_of_notMem hω, zero_add]
      refine ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans ?_)
      have hω' : V n ω ≤ r n ^ 2 := by simpa using hω
      have hrn := hr n
      calc V n ω / (ℓ n * r n) ^ 2 ≤ r n ^ 2 / (ℓ n * r n) ^ 2 :=
            div_le_div_of_nonneg_right hω' (by positivity)
        _ = (ℓ n ^ 2)⁻¹ := by field_simp
  calc ∫⁻ ω, ENNReal.ofReal (min 1 (V n ω / (ℓ n * r n) ^ 2)) ∂μ
      ≤ ∫⁻ ω, ({ω | r n ^ 2 < V n ω}.indicator 1 ω + ENNReal.ofReal ((ℓ n ^ 2)⁻¹)) ∂μ :=
        lintegral_mono hpt
    _ = μ {ω | r n ^ 2 < V n ω} + ENNReal.ofReal ((ℓ n ^ 2)⁻¹) := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one (hA n),
          lintegral_const, measure_univ, mul_one]

/-- `tendsto_measure_empProc_crossFit_OP_of_law` for a fixed law `P` and a main sample
`(X₀, …, X_{n−1})` taken from one i.i.d. sequence with law `P`. -/
theorem tendsto_measure_empProc_crossFit_OP {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : Measure 𝒳) [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hiid : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) {Z : ℕ → Ω → 𝒵}
    (hZ : ∀ n, Measurable (Z n)) (hind : ∀ n, IndepFun (Z n) (fun ω (i : Fin n) => X i ω) μ)
    {h : ℕ → 𝒵 → 𝒳 → ℝ} (hh : ∀ n, Measurable (Function.uncurry (h n)))
    (hL2 : ∀ n z, MemLp (h n z) 2 P) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hV : Tendsto (fun n => μ {ω | r n ^ 2 < ∫ x, h n (Z n ω) x ^ 2 ∂P}) atTop (𝓝 0))
    {ℓ : ℕ → ℝ} (hℓ : Tendsto ℓ atTop atTop) :
    Tendsto (fun n => μ {ω | ℓ n * r n ≤ |empProc P (h n (Z n ω)) (fun i : Fin n => X i ω)|})
      atTop (𝓝 0) :=
  tendsto_measure_empProc_crossFit_OP_of_law (fun _ => P)
    (S := fun n ω (i : Fin n) => X i ω) (fun _ => measurable_pi_iff.2 fun i => hX i)
    (fun n => map_sample_eq_pi hX hiid hlaw n) hZ hind hh hL2 hr hV hℓ

/-- **Aggregation over a fixed number of folds** (Steps 2 and 3 of the proof of Theorem 3.1,
DML2 case, p. C55: "because `K` is a fixed integer, which is independent of `N`, it suffices to
show that for any `k ∈ [K]` …"): the fold average `K⁻¹ ∑ₖ R_{n,k}` of remainders that are each
`o_P(1)` is `o_P(1)`. The `O_P(aₙ)` form used in (A.13) and (A.15) follows by applying this to
`R_{k,n} / (ℓₙ aₙ)` for each `ℓₙ → ∞` (not stated separately here). -/
theorem tendstoInMeasure_avg_folds {μ : Measure Ω} {K : ℕ} {R : Fin K → ℕ → Ω → ℝ}
    (hR : ∀ k, TendstoInMeasure μ (R k) atTop 0) :
    TendstoInMeasure μ (fun n ω => (K : ℝ)⁻¹ * ∑ k, R k n ω) atTop 0 := by
  simp_rw [tendstoInMeasure_iff_dist] at hR ⊢
  intro ε hε
  have hsum : Tendsto (fun n => ∑ k, μ {ω | ε ≤ dist (R k n ω) ((0 : Ω → ℝ) ω)}) atTop
      (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun k _ => hR k ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun n => ?_)
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le μ _)
  intro ω hω
  simp only [Set.mem_iUnion]
  by_contra hcon
  push Not at hcon
  have hlt : ∀ k, |R k n ω| < ε := fun k => by
    simpa [Real.dist_eq] using hcon k
  have hω' : ε ≤ |(K : ℝ)⁻¹ * ∑ k, R k n ω| := by simpa [Real.dist_eq] using hω
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; simp at hω'; linarith
  · have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    have h1 : |∑ k, R k n ω| < K * ε := by
      calc |∑ k, R k n ω| ≤ ∑ k, |R k n ω| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _k : Fin K, ε := Finset.sum_lt_sum_of_nonempty hne fun k _ => hlt k
        _ = K * ε := by simp
    rw [abs_mul, abs_of_pos (inv_pos.2 hK'), le_inv_mul_iff₀ hK'] at hω'
    linarith

end CrossFitting

end EmpiricalProcess.DoubleML
