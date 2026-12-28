/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.TwoSampleTests
import EmpiricalProcess.Statistics.TwoSampleBootstrap
import EmpiricalProcess.Weak.Metrization

/-!
# The two-sample bootstrap statistic and its critical values

van der Vaart and Wellner (2023), §3.8.2 (pp. 510–511), with the critical-value steps of §3.8
(pp. 506–507).

Given the pooled sample `z = (x₁, …, x_m, y₁, …, y_n)`, `N = m + n`, the two-sample bootstrap
draws an i.i.d. sample `Ẑ_{N,1}, …, Ẑ_{N,N}` from the pooled empirical measure `ℍ_N`; the first
`m` values give `ℙ̂_{m,N}`, the last `n` give `ℚ̂_{n,N}`, and
`D̂_{m,n} = √(mn/N) ‖ℙ̂_{m,N} − ℚ̂_{n,N}‖_𝓕
= ‖√(1 − λ_N) √m(ℙ̂_{m,N} − ℍ_N) − √λ_N √n(ℚ̂_{n,N} − ℍ_N)‖_𝓕`, `λ_N = m/N`. The critical
value `ĉ_{m,n}` is the upper `α`-quantile of the conditional law of `D̂_{m,n}` given `z`
(p. 511). The book asserts, from Theorems 3.8.6–3.8.7 for both samples, that `D̂_{m,n}`
converges conditionally to `‖√(1 − λ) 𝔾_H − √λ 𝔾'_H‖_𝓕` (independent `H`-Brownian bridges),
which is a version of `‖𝔾_H‖_𝓕`, and that `ĉ_{m,n} → c_H` in probability and almost surely.
This file derives these statements from the conclusions of Theorems 3.8.6–3.8.7 for both
samples, and proves the resulting level and consistency of the test.

## Main results

* `IsPairNormLaw L μ₁ μ₂ a b`: `L` is the law of `‖a U − b V‖` for independent `U ∼ μ₁`,
  `V ∼ μ₂`, through iterated integrals of bounded Lipschitz functions (no product
  measurability is needed in the nonseparable space `ℓ^∞(𝓕)`).
* `dBL_le_of_isPairNormLaw`: a quantitative bound of `d_BL` between two such laws by the `d_BL`
  of the factors and the change of the coefficients; `tendsto_dBL_of_isPairNormLaw`,
  `ae_tendsto_dBL_of_isPairNormLaw`, `condWeakConvOuterProb_of_isPairNormLaw`: convergence of
  pair-norm laws (deterministic, almost sure, conditional in outer probability).
* `pairDiffLaw`, `isPairNormLaw_map_norm_pairDiffLaw`: existence of the pair-norm law for a law
  concentrated on a separable measurable set; `isPairNormLaw_map_norm_of_gaussian`: for a tight
  law with centered normal marginals and `a² + b² = 1`, the pair-norm law is the law of `‖U‖`
  (the book's "version of an `H`-Brownian bridge", p. 511).
* `pairBootStatLaw`, `isPairNormLaw_pairBootStatLaw`: the joint conditional law of the two
  bootstrap samples is the independent coupling of the two one-sample laws
  `poolBootLawLInf hG z m` and `poolBootLawLInf hG z n`; `bootKsStat`, `bootKsStat_eq_norm`,
  `bootCritVal`, `unifLaw_bootKsStat`, `bootCritVal_eq_upperQuantile`: the book's `D̂_{m,n}` and
  `ĉ_{m,n}` and their reduction to that coupling.
* `condWeakConvOuterProb_bootKsStat`, `ae_tendsto_dBL_bootKsStat` (p. 511): conditional
  convergence of the law of `D̂_{m,n}`, from the conclusions of Theorems 3.8.6, resp. 3.8.7,
  for the two resample sizes `k = m` and `k = n`.
* `tendstoOuterProb_bootCritVal`, `ae_tendsto_bootCritVal` (p. 511): `ĉ_{m,n} → c` in outer
  probability and almost surely, under a strict crossing of the limit at `c`.
* `limsup_measure_bootCritVal_lt_le`, `tendsto_measure_bootCritVal_lt`: asymptotic level for
  any statistic with the same limit law; `tendsto_measure_le_bootCritVal`: consistency.
* `limsup_measure_bootCritVal_lt_ksStat_le` (pp. 507, 511): the bootstrap Kolmogorov–Smirnov
  test on the canonical space under the null hypothesis, with the limit of `D̂_{m,n}`
  identified with that of `D_{m,n}` (Problem 3.8.1); `tendsto_measure_ksStat_le_bootCritVal`:
  consistency against `‖P − Q‖_𝓕 > 0`.
* `ae_tendsto_bootCritVal_empty`: degenerate non-vacuity (empty class).

## Deviations from the book

* The convergence of the two bootstrap processes (Theorems 3.8.6–3.8.7 with `k = m` and
  `k = n`) enters as hypotheses `h₁`, `h₂`; they are the conclusions of
  `condWeakConvOuterProb_poolBootLawLInf_of_donsker` and
  `ae_tendsto_dBL_poolBootLawLInf_of_donsker` (whose hypotheses are the library's form of the
  book's, see there; the library theorems supply `h₁`, `h₂` for `r ∈ (0, 1)`). Any filter,
  any limit `ν` and `r ∈ [0, 1]` are allowed in the results of this file.
* The limit of `D̂_{m,n}` is described by `IsPairNormLaw` rather than by a product process.
* As for the permutation critical values, the condition on the limit is
  `IsStrictUpperQuantile` in place of the positive density of `‖𝔾_H‖_𝓕` (Beran and Millar
  (1986)), which is not formalized; the exact asymptotic level also assumes no atom at `c`.
* Probabilities of events in the data are outer probabilities; no measurability of `D_{m,n}`
  or `ĉ_{m,n}` is assumed.

## Not formalized

* A non-degenerate example of the convergence of `ĉ_{m,n}` in this file (the formal example
  here is the empty class). One is `tendsto_critVal_ratHalfLine` in
  `EmpiricalProcess.Statistics.TwoSampleCriticalValuesNull`, where the hypotheses `h₁`, `h₂`
  and `hc` are discharged under the null hypothesis.
* The asymptotic measurability clause of Theorems 3.8.6–3.8.7.
* The bootstrap critical values of Problem 3.8.3 (its null limit is in
  `EmpiricalProcess.Statistics.KSample`; those of Problem 3.8.2 are in
  `EmpiricalProcess.Statistics.KSampleBootstrap`). Problem 3.8.4 is false as stated
  (`not_condWeakConvOuterProb_defBootLaw` in `EmpiricalProcess.Statistics.DeficientBootstrap`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- `Fin n → Fin (m + n)` is nonempty: the law of the second bootstrap sample is a probability
measure. -/
local instance nonempty_fin_arrow_fin_add_right (m n : ℕ) : Nonempty (Fin n → Fin (m + n)) :=
  ⟨fun j => Fin.natAdd m j⟩

/-- `Fin N → Fin N` is nonempty: the law of the bootstrap statistic is a probability measure. -/
local instance nonempty_fin_arrow_self (N : ℕ) : Nonempty (Fin N → Fin N) :=
  ⟨id⟩

/-! ### Laws of `‖a U − b V‖` for independent `U`, `V` -/

section PairNorm

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- **The law of `‖a U − b V‖` for independent `U ∼ μ₁`, `V ∼ μ₂`**, characterized through
bounded Lipschitz test functions: `∫ g dL = ∫∫ g(‖a u − b v‖) dμ₁(u) dμ₂(v)` for every
`g ∈ BL₁(ℝ)`. The iterated integral is used in place of the product measure `μ₁ ⊗ μ₂`: on a
nonseparable space such as `ℓ^∞(𝓕)` the map `(u, v) ↦ ‖a u − b v‖` need not be measurable for
the product σ-field, while the iterated integral is always defined (the integrands are
continuous). -/
def IsPairNormLaw [NormedSpace ℝ E] (L : Measure ℝ) (μ₁ μ₂ : Measure E) (a b : ℝ) : Prop :=
  ∀ g ∈ BL1 ℝ, ∫ x, g x ∂L = ∫ v, ∫ u, g ‖a • u - b • v‖ ∂μ₁ ∂μ₂

/-- The truncated moment `∫ min(2, |t| ‖u‖) dν(u)`; it tends to `0` as `t → 0`
(`tendsto_truncNormMoment`) and bounds the effect of a change of the coefficients in
`IsPairNormLaw`. -/
noncomputable def truncNormMoment (ν : Measure E) (t : ℝ) : ℝ :=
  ∫ u, min 2 (|t| * ‖u‖) ∂ν

/-- The truncated moment is nonnegative. -/
theorem truncNormMoment_nonneg (ν : Measure E) (t : ℝ) : 0 ≤ truncNormMoment ν t :=
  integral_nonneg fun _ => le_min zero_le_two (by positivity)

/-- `∫ min(2, |t| ‖u‖) dν(u) → 0` as `t → 0`, for any finite measure `ν` (dominated
convergence). -/
theorem tendsto_truncNormMoment [OpensMeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] :
    Tendsto (truncNormMoment ν) (𝓝 0) (𝓝 0) := by
  have hc : ∀ u : E, Continuous fun t : ℝ => min 2 (|t| * ‖u‖) := fun u =>
    continuous_const.min (continuous_abs.mul continuous_const)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := 𝓝 (0 : ℝ))
    (F := fun t u => min 2 (|t| * ‖u‖)) (f := fun _ => (0 : ℝ)) (fun _ => 2)
    (Eventually.of_forall fun t =>
      (continuous_const.min (continuous_const.mul continuous_norm)).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_two (by positivity))]
      exact min_le_left _ _)
    (integrable_const 2) (ae_of_all _ fun u => by
      simpa using (hc u).tendsto 0)
  show Tendsto (fun t => ∫ u, min 2 (|t| * ‖u‖) ∂ν) _ _
  simpa using h

/-- **Integrals of bounded Lipschitz functions and `d_BL`**: if `|F| ≤ 1` and `F` is
`K`-Lipschitz, then `|∫ F dμ − ∫ F dν| ≤ max(K, 1) d_BL(μ, ν)`. -/
theorem abs_integral_sub_le_max_mul_dBL {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {F : E → ℝ} {K : ℝ} (hb : ∀ x, |F x| ≤ 1)
    (hL : ∀ x y, |F x - F y| ≤ K * ‖x - y‖) :
    |∫ x, F x ∂μ - ∫ x, F x ∂ν| ≤ max K 1 * dBL μ ν := by
  have hc : (0 : ℝ) < max K 1 := lt_max_of_lt_right one_pos
  set h : E → ℝ := fun x => F x / max K 1 with hh
  have hBL : h ∈ BL1 E := by
    refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [hh, abs_div, abs_of_pos hc, div_le_one hc]
      exact (hb x).trans (le_max_right _ _)
    · rw [hh, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hc, NNReal.coe_one, one_mul,
        div_le_iff₀ hc, dist_eq_norm]
      calc |F x - F y| ≤ K * ‖x - y‖ := hL x y
        _ ≤ ‖x - y‖ * max K 1 := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
  have := abs_integral_sub_le_dBL (μ := μ) (ν := ν) hBL
  rw [hh, integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc] at this
  linarith

/-- A member of `BL₁(ℝ)` is `1`-Lipschitz. -/
theorem abs_sub_le_of_mem_BL1 {g : ℝ → ℝ} (hg : g ∈ BL1 ℝ) (x y : ℝ) :
    |g x - g y| ≤ |x - y| := by
  have := hg.2.dist_le_mul x y
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at this

/-- A member of `BL₁(ℝ)` changes by at most `min(2, |x − y|)`. -/
theorem abs_sub_le_min_of_mem_BL1 {g : ℝ → ℝ} (hg : g ∈ BL1 ℝ) (x y : ℝ) :
    |g x - g y| ≤ min 2 |x - y| := by
  refine le_min ?_ (abs_sub_le_of_mem_BL1 hg x y)
  have := hg.1 x; have := hg.1 y
  linarith [abs_sub (g x) (g y)]

variable [NormedSpace ℝ E] {g : ℝ → ℝ}

omit [MeasurableSpace E] in
/-- `u ↦ g(‖a u − b v‖)` is continuous. -/
theorem continuous_pairNorm (hg : g ∈ BL1 ℝ) (a b : ℝ) (v : E) :
    Continuous fun u : E => g ‖a • u - b • v‖ :=
  hg.2.continuous.comp (continuous_norm.comp ((continuous_const_smul a).sub continuous_const))

/-- `u ↦ g(‖a u − b v‖)` is integrable for a finite measure. -/
theorem integrable_pairNorm [OpensMeasurableSpace E] (hg : g ∈ BL1 ℝ) (μ : Measure E)
    [IsFiniteMeasure μ] (a b : ℝ)
    (v : E) : Integrable (fun u : E => g ‖a • u - b • v‖) μ :=
  integrable_of_continuous_of_abs_le (continuous_pairNorm hg a b v) fun _ => hg.1 _

/-- The inner integral `∫ g(‖a u − b v‖) dμ(u)` lies in `[−1, 1]`. -/
theorem abs_integral_pairNorm_le_one (hg : g ∈ BL1 ℝ) (μ : Measure E) [IsProbabilityMeasure μ]
    (a b : ℝ) (v : E) : |∫ u, g ‖a • u - b • v‖ ∂μ| ≤ 1 :=
  by simpa [Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := fun u => g ‖a • u - b • v‖) (C := 1)
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hg.1 _)

omit [MeasurableSpace E] in
/-- `|g(‖a u − b v‖) − g(‖a' u − b' v‖)| ≤ min(2, |a − a'| ‖u‖) + min(2, |b − b'| ‖v‖)`. -/
theorem abs_pairNorm_sub_le (hg : g ∈ BL1 ℝ) (a b a' b' : ℝ) (u v : E) :
    |g ‖a • u - b • v‖ - g ‖a' • u - b' • v‖| ≤
      min 2 (|a - a'| * ‖u‖) + min 2 (|b - b'| * ‖v‖) := by
  have h1 := abs_sub_le_min_of_mem_BL1 hg ‖a • u - b • v‖ ‖a' • u - b' • v‖
  have h2 : |‖a • u - b • v‖ - ‖a' • u - b' • v‖| ≤ |a - a'| * ‖u‖ + |b - b'| * ‖v‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have : a • u - b • v - (a' • u - b' • v) = (a - a') • u - (b - b') • v := by
      simp only [sub_smul]; abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hs : 0 ≤ |a - a'| * ‖u‖ := by positivity
  have ht : 0 ≤ |b - b'| * ‖v‖ := by positivity
  refine h1.trans ((min_le_min_left 2 h2).trans ?_)
  rcases le_total 2 (|a - a'| * ‖u‖) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_two ht))
  · rw [min_eq_right h]
    rcases le_total 2 (|b - b'| * ‖v‖) with h' | h'
    · rw [min_eq_left h']
      exact (min_le_left _ _).trans (le_add_of_nonneg_left hs)
    · rw [min_eq_right h']
      exact min_le_right _ _

/-- The inner integral `v ↦ ∫ g(‖a u − b v‖) dμ(u)` is `|b|`-Lipschitz. -/
theorem abs_integral_pairNorm_sub_le [OpensMeasurableSpace E] (hg : g ∈ BL1 ℝ) (μ : Measure E)
    [IsProbabilityMeasure μ] (a b : ℝ) (v v' : E) :
    |∫ u, g ‖a • u - b • v‖ ∂μ - ∫ u, g ‖a • u - b • v'‖ ∂μ| ≤ |b| * ‖v - v'‖ := by
  rw [← integral_sub (integrable_pairNorm hg μ a b v) (integrable_pairNorm hg μ a b v')]
  have := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun u => g ‖a • u - b • v‖ - g ‖a • u - b • v'‖) (C := |b| * ‖v - v'‖)
    (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs]
      refine (abs_sub_le_of_mem_BL1 hg _ _).trans ((abs_norm_sub_norm_le _ _).trans ?_)
      have : a • u - b • v - (a • u - b • v') = b • (v' - v) := by
        rw [smul_sub]; abel
      rw [this, norm_smul, Real.norm_eq_abs, norm_sub_rev])
  simpa [Real.norm_eq_abs] using this

/-- The inner integral `v ↦ ∫ g(‖a u − b v‖) dμ(u)` is continuous. -/
theorem continuous_integral_pairNorm [OpensMeasurableSpace E] (hg : g ∈ BL1 ℝ) (μ : Measure E)
    [IsProbabilityMeasure μ] (a b : ℝ) : Continuous fun v : E => ∫ u, g ‖a • u - b • v‖ ∂μ := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖b‖₊) fun v v' => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, coe_nnNorm, Real.norm_eq_abs]
  exact abs_integral_pairNorm_sub_le hg μ a b v v'

/-- **The basic comparison of pair-norm integrals**: for `g ∈ BL₁(ℝ)` and probability measures,
`|∫∫ g(‖a u − b v‖) dμ₁ dμ₂ − ∫∫ g(‖a' u − b' v‖) dν₁ dν₂|` is at most
`max(|a|, 1) d_BL(μ₁, ν₁) + max(|b|, 1) d_BL(μ₂, ν₂) + ∫ min(2, |a − a'| ‖u‖) dν₁
+ ∫ min(2, |b − b'| ‖v‖) dν₂`. No separability is used. -/
theorem abs_integral_pairNorm_sub_integral_pairNorm_le [OpensMeasurableSpace E]
    (hg : g ∈ BL1 ℝ) {μ₁ μ₂ ν₁ ν₂ : Measure E} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (a b a' b' : ℝ) :
    |∫ v, ∫ u, g ‖a • u - b • v‖ ∂μ₁ ∂μ₂ - ∫ v, ∫ u, g ‖a' • u - b' • v‖ ∂ν₁ ∂ν₂| ≤
      max |a| 1 * dBL μ₁ ν₁ + max |b| 1 * dBL μ₂ ν₂ + truncNormMoment ν₁ (a - a') +
        truncNormMoment ν₂ (b - b') := by
  have hIi : ∀ (μ ρ : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (a b : ℝ),
      Integrable (fun v => ∫ u, g ‖a • u - b • v‖ ∂μ) ρ := fun μ ρ _ _ a b =>
    integrable_of_continuous_of_abs_le (continuous_integral_pairNorm hg μ a b)
      (abs_integral_pairNorm_le_one hg μ a b)
  have hti : ∀ (ν : Measure E) [IsProbabilityMeasure ν] (t : ℝ),
      Integrable (fun u : E => min 2 (|t| * ‖u‖)) ν := fun ν _ t =>
    integrable_of_continuous_of_abs_le
      (continuous_const.min (continuous_const.mul continuous_norm)) fun u => by
        rw [abs_of_nonneg (le_min zero_le_two (by positivity))]; exact min_le_left _ _
  -- the three steps
  have T1 : |∫ v, ∫ u, g ‖a • u - b • v‖ ∂μ₁ ∂μ₂ - ∫ v, ∫ u, g ‖a • u - b • v‖ ∂ν₁ ∂μ₂| ≤
      max |a| 1 * dBL μ₁ ν₁ := by
    rw [← integral_sub (hIi μ₁ μ₂ a b) (hIi ν₁ μ₂ a b)]
    have := norm_integral_le_of_norm_le_const (μ := μ₂)
      (f := fun v => ∫ u, g ‖a • u - b • v‖ ∂μ₁ - ∫ u, g ‖a • u - b • v‖ ∂ν₁)
      (C := max |a| 1 * dBL μ₁ ν₁)
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs]
        refine abs_integral_sub_le_max_mul_dBL (fun u => hg.1 _) fun u u' => ?_
        refine (abs_sub_le_of_mem_BL1 hg _ _).trans ((abs_norm_sub_norm_le _ _).trans ?_)
        have : a • u - b • v - (a • u' - b • v) = a • (u - u') := by
          rw [smul_sub]; abel
        rw [this, norm_smul, Real.norm_eq_abs])
    simpa [Real.norm_eq_abs] using this
  have T2 : |∫ v, ∫ u, g ‖a • u - b • v‖ ∂ν₁ ∂μ₂ - ∫ v, ∫ u, g ‖a • u - b • v‖ ∂ν₁ ∂ν₂| ≤
      max |b| 1 * dBL μ₂ ν₂ :=
    abs_integral_sub_le_max_mul_dBL (abs_integral_pairNorm_le_one hg ν₁ a b) fun v v' =>
      abs_integral_pairNorm_sub_le hg ν₁ a b v v'
  have T3 : |∫ v, ∫ u, g ‖a • u - b • v‖ ∂ν₁ ∂ν₂ - ∫ v, ∫ u, g ‖a' • u - b' • v‖ ∂ν₁ ∂ν₂| ≤
      truncNormMoment ν₁ (a - a') + truncNormMoment ν₂ (b - b') := by
    rw [← integral_sub (hIi ν₁ ν₂ a b) (hIi ν₁ ν₂ a' b')]
    refine (abs_integral_le_integral_abs).trans ?_
    have hpt : ∀ v, |∫ u, g ‖a • u - b • v‖ ∂ν₁ - ∫ u, g ‖a' • u - b' • v‖ ∂ν₁| ≤
        truncNormMoment ν₁ (a - a') + min 2 (|b - b'| * ‖v‖) := by
      intro v
      rw [← integral_sub (integrable_pairNorm hg ν₁ a b v) (integrable_pairNorm hg ν₁ a' b' v)]
      refine (abs_integral_le_integral_abs).trans ?_
      have hc : truncNormMoment ν₁ (a - a') + min 2 (|b - b'| * ‖v‖) =
          ∫ u, (min 2 (|a - a'| * ‖u‖) + min 2 (|b - b'| * ‖v‖)) ∂ν₁ := by
        rw [integral_add (hti ν₁ _) (integrable_const _), integral_const]
        simp [truncNormMoment]
      rw [hc]
      exact integral_mono ((integrable_pairNorm hg ν₁ a b v).sub
        (integrable_pairNorm hg ν₁ a' b' v)).abs ((hti ν₁ _).add (integrable_const _))
        fun u => abs_pairNorm_sub_le hg a b a' b' u v
    calc ∫ v, |∫ u, g ‖a • u - b • v‖ ∂ν₁ - ∫ u, g ‖a' • u - b' • v‖ ∂ν₁| ∂ν₂
        ≤ ∫ v, (truncNormMoment ν₁ (a - a') + min 2 (|b - b'| * ‖v‖)) ∂ν₂ :=
          integral_mono ((hIi ν₁ ν₂ a b).sub (hIi ν₁ ν₂ a' b')).abs
            ((integrable_const _).add (hti ν₂ _)) hpt
      _ = truncNormMoment ν₁ (a - a') + truncNormMoment ν₂ (b - b') := by
          rw [integral_add (integrable_const _) (hti ν₂ _), integral_const]
          simp [truncNormMoment]
  have := abs_sub_le (∫ v, ∫ u, g ‖a • u - b • v‖ ∂μ₁ ∂μ₂)
    (∫ v, ∫ u, g ‖a • u - b • v‖ ∂ν₁ ∂μ₂) (∫ v, ∫ u, g ‖a • u - b • v‖ ∂ν₁ ∂ν₂)
  have := abs_sub_le (∫ v, ∫ u, g ‖a • u - b • v‖ ∂μ₁ ∂μ₂)
    (∫ v, ∫ u, g ‖a • u - b • v‖ ∂ν₁ ∂ν₂) (∫ v, ∫ u, g ‖a' • u - b' • v‖ ∂ν₁ ∂ν₂)
  linarith

/-- **`d_BL` between pair-norm laws**: if `L₁` is the law of `‖a U − b V‖` with `U ∼ μ₁`,
`V ∼ μ₂` independent, and `L` that of `‖a' U − b' V‖` with `U ∼ ν₁`, `V ∼ ν₂`
(`IsPairNormLaw`), then `d_BL(L₁, L) ≤ max(|a|, 1) d_BL(μ₁, ν₁) + max(|b|, 1) d_BL(μ₂, ν₂)
+ ∫ min(2, |a − a'| ‖u‖) dν₁ + ∫ min(2, |b − b'| ‖v‖) dν₂`. -/
theorem dBL_le_of_isPairNormLaw [OpensMeasurableSpace E] {μ₁ μ₂ ν₁ ν₂ : Measure E}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] {L₁ L : Measure ℝ} {a b a' b' : ℝ}
    (h₁ : IsPairNormLaw L₁ μ₁ μ₂ a b) (h : IsPairNormLaw L ν₁ ν₂ a' b') :
    dBL L₁ L ≤ max |a| 1 * dBL μ₁ ν₁ + max |b| 1 * dBL μ₂ ν₂ + truncNormMoment ν₁ (a - a') +
      truncNormMoment ν₂ (b - b') := by
  refine Real.iSup_le (fun f => ?_) (by
    have := dBL_nonneg μ₁ ν₁; have := dBL_nonneg μ₂ ν₂
    have := truncNormMoment_nonneg ν₁ (a - a'); have := truncNormMoment_nonneg ν₂ (b - b')
    positivity)
  rw [h₁ f f.2, h f f.2]
  exact abs_integral_pairNorm_sub_integral_pairNorm_le f.2 a b a' b'

end PairNorm

/-! ### Convergence of pair-norm laws -/

section PairNormConv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {ι : Type*} {l : Filter ι}
  {ν₁ ν₂ : Measure E} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
  {a b : ι → ℝ} {a₀ b₀ : ℝ} {L : Measure ℝ}

omit [NormedSpace ℝ E] in
/-- The coefficient part of `dBL_le_of_isPairNormLaw` vanishes in the limit. -/
theorem tendsto_truncNormMoment_add (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun i => truncNormMoment ν₁ (a i - a₀) + truncNormMoment ν₂ (b i - b₀)) l
      (𝓝 0) := by
  have ha' : Tendsto (fun i => a i - a₀) l (𝓝 0) := by simpa using ha.sub_const a₀
  have hb' : Tendsto (fun i => b i - b₀) l (𝓝 0) := by simpa using hb.sub_const b₀
  simpa using ((tendsto_truncNormMoment ν₁).comp ha').add ((tendsto_truncNormMoment ν₂).comp hb')

/-- **Convergence of pair-norm laws** (deterministic form): if `d_BL(μ₁ᵢ, ν₁) → 0`,
`d_BL(μ₂ᵢ, ν₂) → 0`, `aᵢ → a₀` and `bᵢ → b₀`, then the law of `‖aᵢ Uᵢ − bᵢ Vᵢ‖`
(`Uᵢ ∼ μ₁ᵢ`, `Vᵢ ∼ μ₂ᵢ` independent) converges in `d_BL` to the law of `‖a₀ U − b₀ V‖`
(`U ∼ ν₁`, `V ∼ ν₂` independent), along any filter. -/
theorem tendsto_dBL_of_isPairNormLaw {μ₁ μ₂ : ι → Measure E}
    [∀ i, IsProbabilityMeasure (μ₁ i)] [∀ i, IsProbabilityMeasure (μ₂ i)]
    (h₁ : Tendsto (fun i => dBL (μ₁ i) ν₁) l (𝓝 0))
    (h₂ : Tendsto (fun i => dBL (μ₂ i) ν₂) l (𝓝 0)) (ha : Tendsto a l (𝓝 a₀))
    (hb : Tendsto b l (𝓝 b₀)) {Λ : ι → Measure ℝ}
    (hΛ : ∀ i, IsPairNormLaw (Λ i) (μ₁ i) (μ₂ i) (a i) (b i))
    (hL : IsPairNormLaw L ν₁ ν₂ a₀ b₀) : Tendsto (fun i => dBL (Λ i) L) l (𝓝 0) := by
  have hA : Tendsto (fun i => max |a i| 1) l (𝓝 (max |a₀| 1)) :=
    (continuous_abs.max continuous_const).continuousAt.tendsto.comp ha
  have hB : Tendsto (fun i => max |b i| 1) l (𝓝 (max |b₀| 1)) :=
    (continuous_abs.max continuous_const).continuousAt.tendsto.comp hb
  have hlim := ((hA.mul h₁).add (hB.mul h₂)).add (tendsto_truncNormMoment_add
    (ν₁ := ν₁) (ν₂ := ν₂) ha hb)
  simp only [mul_zero, add_zero] at hlim
  refine squeeze_zero (fun i => dBL_nonneg _ _) (fun i => ?_) hlim
  have := dBL_le_of_isPairNormLaw (hΛ i) hL
  linarith

/-- **Convergence of pair-norm laws, almost surely**: the almost sure form of
`tendsto_dBL_of_isPairNormLaw` for random laws. -/
theorem ae_tendsto_dBL_of_isPairNormLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ₁ κ₂ : ι → Ω → Measure E} [∀ i ω, IsProbabilityMeasure (κ₁ i ω)]
    [∀ i ω, IsProbabilityMeasure (κ₂ i ω)]
    (h₁ : ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (κ₁ i ω) ν₁) l (𝓝 0))
    (h₂ : ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (κ₂ i ω) ν₂) l (𝓝 0)) (ha : Tendsto a l (𝓝 a₀))
    (hb : Tendsto b l (𝓝 b₀)) {Λ : ι → Ω → Measure ℝ}
    (hΛ : ∀ i ω, IsPairNormLaw (Λ i ω) (κ₁ i ω) (κ₂ i ω) (a i) (b i))
    (hL : IsPairNormLaw L ν₁ ν₂ a₀ b₀) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (Λ i ω) L) l (𝓝 0) := by
  filter_upwards [h₁, h₂] with ω hω₁ hω₂
  exact tendsto_dBL_of_isPairNormLaw hω₁ hω₂ ha hb (fun i => hΛ i ω) hL

/-- **Conditional convergence of pair-norm laws in outer probability**: if the random laws
`κ₁ᵢ(ω)`, `κ₂ᵢ(ω)` converge conditionally in outer probability to `ν₁`, `ν₂`
(`CondWeakConvOuterProb`, §1.13, p. 76), `aᵢ → a₀` and `bᵢ → b₀`, then the random laws
`Λᵢ(ω)` of `‖aᵢ Uᵢ − bᵢ Vᵢ‖` (`Uᵢ ∼ κ₁ᵢ(ω)`, `Vᵢ ∼ κ₂ᵢ(ω)` independent) converge
conditionally in outer probability to the law of `‖a₀ U − b₀ V‖` (`U ∼ ν₁`, `V ∼ ν₂`
independent), along any filter. No measurability in `ω` is needed. -/
theorem condWeakConvOuterProb_of_isPairNormLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {κ₁ κ₂ : ι → Ω → Measure E} [∀ i ω, IsProbabilityMeasure (κ₁ i ω)]
    [∀ i ω, IsProbabilityMeasure (κ₂ i ω)] (h₁ : CondWeakConvOuterProb μ κ₁ l ν₁)
    (h₂ : CondWeakConvOuterProb μ κ₂ l ν₂) (ha : Tendsto a l (𝓝 a₀))
    (hb : Tendsto b l (𝓝 b₀)) {Λ : ι → Ω → Measure ℝ}
    (hΛ : ∀ i ω, IsPairNormLaw (Λ i ω) (κ₁ i ω) (κ₂ i ω) (a i) (b i))
    (hL : IsPairNormLaw L ν₁ ν₂ a₀ b₀) : CondWeakConvOuterProb μ Λ l L := by
  rw [condWeakConvOuterProb_iff] at h₁ h₂ ⊢
  intro ε hε
  set C : ℝ := max |a₀| 1 + max |b₀| 1 + 1 with hC
  have hC0 : 0 < C := by positivity
  have hδ : 0 < ε / (3 * C) := div_pos hε (by positivity)
  have hev : ∀ᶠ i in l, max |a i| 1 ≤ C ∧ max |b i| 1 ≤ C ∧
      truncNormMoment ν₁ (a i - a₀) + truncNormMoment ν₂ (b i - b₀) < ε / 3 := by
    have hA := ((continuous_abs.max continuous_const).continuousAt.tendsto.comp ha).eventually
      (gt_mem_nhds (show max |a₀| 1 < C by rw [hC]; linarith [le_max_right |b₀| 1]))
    have hB := ((continuous_abs.max continuous_const).continuousAt.tendsto.comp hb).eventually
      (gt_mem_nhds (show max |b₀| 1 < C by rw [hC]; linarith [le_max_right |a₀| 1]))
    have hT := (tendsto_truncNormMoment_add (ν₁ := ν₁) (ν₂ := ν₂) ha hb).eventually
      (gt_mem_nhds (div_pos hε three_pos))
    filter_upwards [hA, hB, hT] with i hAi hBi hTi
    exact ⟨hAi.le, hBi.le, hTi⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (h₁ _ hδ).add (h₂ _ hδ)) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hev] with i ⟨hAi, hBi, hTi⟩
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra hne
  push Not at hne
  have hb' := dBL_le_of_isPairNormLaw (hΛ i ω) hL
  have h1 : max |a i| 1 * dBL (κ₁ i ω) ν₁ ≤ C * (ε / (3 * C)) :=
    mul_le_mul hAi hne.1 (dBL_nonneg _ _) hC0.le
  have h2 : max |b i| 1 * dBL (κ₂ i ω) ν₂ ≤ C * (ε / (3 * C)) :=
    mul_le_mul hBi hne.2 (dBL_nonneg _ _) hC0.le
  have h3 : C * (ε / (3 * C)) = ε / 3 := by field_simp
  linarith

end PairNormConv

/-! ### Existence and identification of the limit law -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- **The law of `a U − b V`** for independent `U, V ∼ ν`, when `ν` is concentrated on a
measurable set `S`: the image of `ν|_S ⊗ ν|_S` (`ν|_S` the restriction of `ν` to the subspace
`S`, `Measure.comap`) under `(s, t) ↦ a s − b t`. For separable `S` this map is measurable for
the product σ-field, which may fail on all of `E × E` when `E` is not separable. -/
noncomputable def pairDiffLaw (ν : Measure E) (S : Set E) (a b : ℝ) : Measure E :=
  ((ν.comap ((↑) : S → E)).prod (ν.comap ((↑) : S → E))).map
    fun p => a • (p.1 : E) - b • (p.2 : E)

variable {ν : Measure E} [IsProbabilityMeasure ν] {S : Set E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [IsProbabilityMeasure ν] in
/-- The restriction to `S` maps back to `ν` when `ν` is concentrated on `S`. -/
theorem map_comap_subtype_eq_of_measure_compl (hSm : MeasurableSet S) (hν : ν Sᶜ = 0) :
    (ν.comap ((↑) : S → E)).map ((↑) : S → E) = ν := by
  rw [map_comap_subtypeVal hSm]
  exact Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hν |>.mono
    fun x hx => by simpa using hx)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
/-- The restriction of a probability law to a measurable set of full measure is a probability
law on the subspace. -/
theorem isProbabilityMeasure_comap_subtype (hSm : MeasurableSet S) (hν : ν Sᶜ = 0) :
    IsProbabilityMeasure (ν.comap ((↑) : S → E)) := by
  constructor
  rw [(MeasurableEmbedding.subtypeVal hSm).comap_apply, image_univ, Subtype.range_coe]
  exact (prob_compl_eq_zero_iff hSm).1 hν

/-- On a separable subspace, `(s, t) ↦ a s − b t` is measurable for the product σ-field. -/
theorem measurable_pairDiff (hS : TopologicalSpace.IsSeparable S) (a b : ℝ) :
    Measurable fun p : S × S => a • (p.1 : E) - b • (p.2 : E) := by
  have := hS.separableSpace
  exact ((continuous_const_smul a).comp (continuous_subtypeVal.comp continuous_fst)).sub
    ((continuous_const_smul b).comp (continuous_subtypeVal.comp continuous_snd)) |>.measurable

omit [BorelSpace E] in
/-- `pairDiffLaw` is a probability measure. -/
theorem isProbabilityMeasure_pairDiffLaw (hSm : MeasurableSet S) (hν : ν Sᶜ = 0) (a b : ℝ) :
    IsProbabilityMeasure (pairDiffLaw ν S a b) := by
  have := isProbabilityMeasure_comap_subtype hSm hν
  rw [pairDiffLaw]
  infer_instance

/-- **Integrals against `pairDiffLaw` are iterated integrals**: for bounded continuous `h`,
`∫ h d(pairDiffLaw ν S a b) = ∫∫ h(a u − b v) dν(u) dν(v)`. -/
theorem integral_pairDiffLaw (hS : TopologicalSpace.IsSeparable S) (hSm : MeasurableSet S)
    (hν : ν Sᶜ = 0) (a b : ℝ) {h : E → ℝ} (hc : Continuous h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    ∫ x, h x ∂pairDiffLaw ν S a b = ∫ v, ∫ u, h (a • u - b • v) ∂ν ∂ν := by
  have := hS.separableSpace
  have := isProbabilityMeasure_comap_subtype hSm hν
  set νS := ν.comap ((↑) : S → E)
  have hmeas := measurable_pairDiff hS a b
  have hcS : Continuous fun p : S × S => h (a • (p.1 : E) - b • (p.2 : E)) :=
    hc.comp (((continuous_const_smul a).comp (continuous_subtypeVal.comp continuous_fst)).sub
      ((continuous_const_smul b).comp (continuous_subtypeVal.comp continuous_snd)))
  have hint : Integrable (fun p : S × S => h (a • (p.1 : E) - b • (p.2 : E))) (νS.prod νS) :=
    (integrable_const C).mono' hcS.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hC _)
  rw [pairDiffLaw, integral_map hmeas.aemeasurable hc.aestronglyMeasurable,
    integral_prod_symm _ hint]
  have hmap := map_comap_subtype_eq_of_measure_compl hSm hν
  have hinner : ∀ v : E, ∫ s : S, h (a • (s : E) - b • v) ∂νS = ∫ u, h (a • u - b • v) ∂ν :=
    fun v => by
      conv_rhs => rw [← hmap]
      rw [integral_map (φ := ((↑) : S → E)) measurable_subtypeVal.aemeasurable
        (f := fun u => h (a • u - b • v))
        (hc.comp ((continuous_const_smul a).sub continuous_const)).aestronglyMeasurable]
  simp only [hinner]
  have hF : Continuous fun v : E => ∫ u, h (a • u - b • v) ∂ν := by
    refine continuous_iff_continuousAt.2 fun v₀ => ?_
    refine continuousAt_of_dominated (bound := fun _ => C)
      (Eventually.of_forall fun v =>
        (hc.comp ((continuous_const_smul a).sub continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun v => ae_of_all _ fun u => by
        rw [Real.norm_eq_abs]; exact hC _) (integrable_const C)
      (ae_of_all _ fun u => ?_)
    exact (hc.comp (continuous_const.sub (continuous_const_smul b))).continuousAt
  rw [← integral_map (φ := ((↑) : S → E)) measurable_subtypeVal.aemeasurable
    (f := fun v => ∫ u, h (a • u - b • v) ∂ν) (by rw [hmap]; exact hF.aestronglyMeasurable),
    hmap]

/-- **Existence of the pair-norm law for a separably supported law**: if `ν` is concentrated
on a separable measurable set `S`, the image of `pairDiffLaw ν S a b` under the norm is the law
of `‖a U − b V‖` for independent `U, V ∼ ν` in the sense of `IsPairNormLaw`. -/
theorem isPairNormLaw_map_norm_pairDiffLaw (hS : TopologicalSpace.IsSeparable S)
    (hSm : MeasurableSet S) (hν : ν Sᶜ = 0) (a b : ℝ) :
    IsPairNormLaw ((pairDiffLaw ν S a b).map (‖·‖)) ν ν a b := by
  intro g hg
  rw [integral_map continuous_norm.measurable.aemeasurable
    hg.2.continuous.aestronglyMeasurable]
  exact integral_pairDiffLaw hS hSm hν a b (hg.2.continuous.comp continuous_norm)
    fun x => hg.1 _

end Existence

/-! ### Tight Gaussian limits: `‖a U − b V‖` has the law of `‖U‖` when `a² + b² = 1` -/

section Gaussian

variable {T : Type*}

/-- A tight Borel law on `ℓ^∞(T)` is concentrated on a closed separable set `S` which contains
compact sets of measure arbitrarily close to `1`. -/
theorem exists_isClosed_isSeparable_of_tight {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) :
    ∃ S : Set (LInf T), IsClosed S ∧ TopologicalSpace.IsSeparable S ∧ ν Sᶜ = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ K ⊆ S, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K := by
  choose K hK hνK using fun n : ℕ => htν (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨closure (⋃ n, K n), isClosed_closure,
    (TopologicalSpace.IsSeparable.iUnion fun n => (hK n).isSeparable).closure, ?_, ?_⟩
  · have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) bot_le
    exact (measure_mono (compl_subset_compl.2 ((subset_iUnion K n).trans subset_closure))).trans
        (measure_compl_le_of_ofReal_one_sub_le (hK n).isClosed.measurableSet (hνK n))
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨K n, (subset_iUnion K n).trans subset_closure, hK n,
      (ENNReal.ofReal_le_ofReal (by linarith)).trans (hνK n)⟩

/-- **The norm of a tight centered Gaussian law under `a U − b V`** (the step "the process
`√(1 − λ) 𝔾_H − √λ 𝔾'_H` is a version of an `H`-Brownian bridge itself", p. 511): if `ν` is a
tight Borel probability law on `ℓ^∞(T)` whose marginals are centered normal laws
(`multivariateGaussian 0 S`), and `a² + b² = 1`, then the law of `‖a U − b V‖` for independent
`U, V ∼ ν` (`IsPairNormLaw`) is the law of `‖U‖`. The proof builds the law of `a U − b V`
(`pairDiffLaw`) on the separable support of `ν`, computes its marginals by
`multivariateGaussian_map_smul_conv`, and identifies it with `ν` by Lemma 1.5.3
(`measure_eq_of_map_coordVec_eq_of_isTight`). -/
theorem isPairNormLaw_map_norm_of_gaussian {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ k (c : Fin k → T), ∃ S : Matrix (Fin k) (Fin k) ℝ, S.PosSemidef ∧
      ν.map (coordVec c) = multivariateGaussian 0 S)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : IsPairNormLaw (ν.map (‖·‖)) ν ν a b := by
  obtain ⟨S, hSc, hS, hν, hKS⟩ := exists_isClosed_isSeparable_of_tight htν
  have hSm : MeasurableSet S := hSc.measurableSet
  have := hS.separableSpace
  have := isProbabilityMeasure_comap_subtype hSm hν
  have := isProbabilityMeasure_pairDiffLaw hSm hν a b
  set νS := ν.comap ((↑) : S → LInf T) with hνS
  have hmap := map_comap_subtype_eq_of_measure_compl hSm hν
  have hΦ := measurable_pairDiff hS a b
  -- the law of `a U − b V` is tight
  have hρt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ pairDiffLaw ν S a b K := by
    intro ε hε
    obtain ⟨K, hKsub, hK, hνK⟩ := hKS (ε / 2) (half_pos hε)
    set K' : Set S := (↑) ⁻¹' K
    have hK' : IsCompact K' := hSc.isClosedEmbedding_subtypeVal.isCompact_preimage hK
    have hcont : Continuous fun p : S × S => a • (p.1 : LInf T) - b • (p.2 : LInf T) :=
      ((continuous_const_smul a).comp (continuous_subtypeVal.comp continuous_fst)).sub
        ((continuous_const_smul b).comp (continuous_subtypeVal.comp continuous_snd))
    refine ⟨_, (hK'.prod hK').image hcont, ?_⟩
    have hνSK : νS K' = ν K := by
      rw [hνS, (MeasurableEmbedding.subtypeVal hSm).comap_apply, Subtype.image_preimage_coe,
        inter_eq_right.2 hKsub]
    calc ENNReal.ofReal (1 - ε) ≤ ν K * ν K := by
          by_cases hε2 : ε ≤ 2
          · have h0 : 0 ≤ 1 - ε / 2 := by linarith
            calc ENNReal.ofReal (1 - ε) ≤ ENNReal.ofReal ((1 - ε / 2) * (1 - ε / 2)) :=
                  ENNReal.ofReal_le_ofReal (by nlinarith)
              _ = ENNReal.ofReal (1 - ε / 2) * ENNReal.ofReal (1 - ε / 2) :=
                  ENNReal.ofReal_mul h0
              _ ≤ ν K * ν K := mul_le_mul' hνK hνK
          · rw [ENNReal.ofReal_of_nonpos (by linarith)]
            exact bot_le
      _ = (νS.prod νS) (K' ×ˢ K') := by rw [Measure.prod_prod, hνSK]
      _ ≤ (νS.prod νS) ((fun p : S × S => a • (p.1 : LInf T) - b • (p.2 : LInf T)) ⁻¹'
            ((fun p : S × S => a • (p.1 : LInf T) - b • (p.2 : LInf T)) '' (K' ×ˢ K'))) :=
          measure_mono (subset_preimage_image _ _)
      _ ≤ pairDiffLaw ν S a b _ := Measure.le_map_apply hΦ.aemeasurable _
  -- its marginals are those of `ν`
  have hmarg : ∀ k (c : Fin k → T),
      (pairDiffLaw ν S a b).map (coordVec c) = ν.map (coordVec c) := by
    intro k c
    obtain ⟨Sg, hSg, hνc⟩ := hνm k c
    have hcv := (continuous_coordVec c).measurable
    have hf : ∀ s : ℝ, Measurable fun x : S => s • coordVec c (x : LInf T) := fun s =>
      ((continuous_const_smul s).comp ((continuous_coordVec c).comp
        continuous_subtypeVal)).measurable
    have hνSf : ∀ s : ℝ, νS.map (fun x : S => s • coordVec c (x : LInf T)) =
        (multivariateGaussian 0 Sg).map (s • ·) := fun s => by
      rw [← hνc, ← hmap, Measure.map_map hcv measurable_subtypeVal,
        Measure.map_map (measurable_const_smul s) (hcv.comp measurable_subtypeVal)]
      rfl
    have hcomp : coordVec c ∘ (fun p : S × S => a • (p.1 : LInf T) - b • (p.2 : LInf T)) =
        (fun x : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) => x.1 + x.2) ∘
          Prod.map (fun x : S => a • coordVec c (x : LInf T))
            (fun x : S => (-b) • coordVec c (x : LInf T)) := by
      funext p
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, sub_eq_add_neg, ← neg_smul,
        coordVec_add, coordVec_smul]
    rw [pairDiffLaw, Measure.map_map hcv hΦ, hcomp,
      ← Measure.map_map (show Measurable fun x : EuclideanSpace ℝ (Fin k) ×
        EuclideanSpace ℝ (Fin k) => x.1 + x.2 from measurable_fst.add measurable_snd)
        ((hf a).prodMap (hf (-b))),
      ← Measure.map_prod_map _ _ (hf a) (hf (-b)), hνSf, hνSf, hνc]
    have := multivariateGaussian_map_smul_conv hSg hSg a (-b)
    rw [neg_sq, ← add_smul, hab, one_smul] at this
    exact this
  have heq := measure_eq_of_map_coordVec_eq_of_isTight hρt htν hmarg
  have h := isPairNormLaw_map_norm_pairDiffLaw hS hSm hν a b
  rwa [heq] at h

end Gaussian

/-! ### The two-sample bootstrap statistic and its conditional law -/

section Statistic

/-- A uniform law is unchanged by reindexing along an equivalence. -/
theorem unifLaw_comp_equiv {W W' B : Type*} [Fintype W] [Fintype W'] [MeasurableSpace B]
    (f : W → B) (e : W' ≃ W) : unifLaw (f ∘ e) = unifLaw f := by
  unfold unifLaw
  rw [Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e fun w => Measure.dirac (f w)

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **The joint conditional law of a statistic of two independent bootstrap samples**: for
pooled data `z : Fin N → 𝒳`, resample sizes `k₁`, `k₂` and scalars `a`, `b`, the law of
`‖a √k₁(ℙ̂_{k₁,N} − ℍ_N) − b √k₂(ℚ̂_{k₂,N} − ℍ_N)‖_𝓕` when the index maps
`J₁ : Fin k₁ → Fin N` and `J₂ : Fin k₂ → Fin N` are independent and uniform, i.e. the two
bootstrap samples are independent samples from `ℍ_N` (§3.8.2, p. 510: "the bootstrap empirical
measures corresponding to the two samples are independent"). Its two marginal processes have the
laws `poolBootLawLInf hG z k₁` and `poolBootLawLInf hG z k₂`
(`isPairNormLaw_pairBootStatLaw`). -/
noncomputable def pairBootStatLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N : ℕ} (z : Fin N → 𝒳)
    (k₁ k₂ : ℕ) (a b : ℝ) : Measure ℝ :=
  unifLaw fun J : (Fin k₁ → Fin N) × (Fin k₂ → Fin N) =>
    ‖a • resampleProcLInf hG z J.1 - b • resampleProcLInf hG z J.2‖

/-- `pairBootStatLaw` is a probability measure. -/
instance isProbabilityMeasure_pairBootStatLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N : ℕ}
    (z : Fin N → 𝒳) (k₁ k₂ : ℕ) (a b : ℝ) [Nonempty (Fin k₁ → Fin N)] [Nonempty (Fin k₂ → Fin N)] :
    IsProbabilityMeasure (pairBootStatLaw hG z k₁ k₂ a b) :=
  isProbabilityMeasure_unifLaw _

/-- The joint law of the two bootstrap samples is the independent coupling of the two
one-sample bootstrap laws: `pairBootStatLaw` is the law of `‖a U − b V‖` for independent
`U ∼ poolBootLawLInf hG z k₁` and `V ∼ poolBootLawLInf hG z k₂`. -/
theorem isPairNormLaw_pairBootStatLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N : ℕ}
    (z : Fin N → 𝒳) (k₁ k₂ : ℕ) (a b : ℝ) :
    IsPairNormLaw (pairBootStatLaw hG z k₁ k₂ a b) (poolBootLawLInf hG z k₁)
      (poolBootLawLInf hG z k₂) a b := by
  intro g _
  simp only [pairBootStatLaw, poolBootLawLInf, integral_unifLaw, smul_eq_mul,
    Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul, mul_inv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J₂ _ => Finset.sum_congr rfl fun J₁ _ => ?_
  ring

/-- **The two-sample bootstrap Kolmogorov–Smirnov statistic** (§3.8.2, p. 511): for pooled data
`z = (z₁, …, z_N)`, `N = m + n`, and a bootstrap index map `J : Fin N → Fin N` (the bootstrap
sample `Ẑ_{N,i} = z_{J i}`, an i.i.d. sample from `ℍ_N` when `J` is uniform),
`D̂_{m,n} = √(mn/N) ‖ℙ̂_{m,N} − ℚ̂_{n,N}‖_𝓕` with `ℙ̂_{m,N}` the empirical measure of the first
`m` bootstrap values and `ℚ̂_{n,N}` that of the last `n`. -/
noncomputable def bootKsStat (𝓕 : Set (𝒳 → ℝ)) (m n : ℕ) (z : Fin (m + n) → 𝒳)
    (J : Fin (m + n) → Fin (m + n)) : ℝ :=
  ⨆ f : 𝓕, |√((m : ℝ) * n / (m + n)) *
    ((m : ℝ)⁻¹ * ∑ i : Fin m, (f : 𝒳 → ℝ) (z (J (Fin.castAdd n i))) -
      (n : ℝ)⁻¹ * ∑ j : Fin n, (f : 𝒳 → ℝ) (z (J (Fin.natAdd m j))))|

/-- **`D̂_{m,n}` as a norm of the two bootstrap processes** (p. 511):
`D̂_{m,n} = ‖√(1 − λ_N) √m(ℙ̂_{m,N} − ℍ_N) − √λ_N √n(ℚ̂_{n,N} − ℍ_N)‖_𝓕`, `λ_N = m/N`. -/
theorem bootKsStat_eq_norm (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (m n : ℕ) (z : Fin (m + n) → 𝒳)
    (J : Fin (m + n) → Fin (m + n)) :
    bootKsStat 𝓕 m n z J =
      ‖√((n : ℝ) / (m + n)) • resampleProcLInf hG z (fun i : Fin m => J (Fin.castAdd n i)) -
        √((m : ℝ) / (m + n)) • resampleProcLInf hG z (fun j : Fin n => J (Fin.natAdd m j))‖ := by
  rw [bootKsStat, lp.norm_eq_ciSup]
  congr 1
  funext f
  rw [Real.norm_eq_abs, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_smul, Pi.sub_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, resampleProcLInf_apply,
    resampleProcLInf_apply, sqrt_mul_inv_sqrt_sum_sub_eq, sqrt_mul_inv_sqrt_sum_sub_eq]
  have h1 : (m : ℝ) * (n / (m + n)) = m * n / (m + n) := by ring
  have h2 : (n : ℝ) * (m / (m + n)) = m * n / (m + n) := by ring
  rw [h1, h2, ← mul_sub]
  ring_nf

/-- **The bootstrap critical value** `ĉ_{m,n} = inf {t : P_Ẑ(D̂_{m,n} > t) ≤ α}` (p. 511): the
upper `α`-quantile of the conditional law of `D̂_{m,n}` given the pooled sample `z`, with the
bootstrap index map uniform on `Fin N → Fin N`. -/
noncomputable def bootCritVal (𝓕 : Set (𝒳 → ℝ)) (m n : ℕ) (α : ℝ) (z : Fin (m + n) → 𝒳) : ℝ :=
  upperQuantile (unifLaw (bootKsStat 𝓕 m n z)) α

/-- The conditional law of `D̂_{m,n}` is `pairBootStatLaw` with resample sizes `m`, `n` and
scalars `√(1 − λ_N)`, `√λ_N`: the first `m` and the last `n` coordinates of a uniform map
`Fin N → Fin N` are independent and uniform. -/
theorem unifLaw_bootKsStat (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (m n : ℕ)
    (z : Fin (m + n) → 𝒳) :
    unifLaw (bootKsStat 𝓕 m n z) =
      pairBootStatLaw hG z m n (√((n : ℝ) / (m + n))) (√((m : ℝ) / (m + n))) := by
  have : bootKsStat 𝓕 m n z = (fun J : (Fin m → Fin (m + n)) × (Fin n → Fin (m + n)) =>
      ‖√((n : ℝ) / (m + n)) • resampleProcLInf hG z J.1 -
        √((m : ℝ) / (m + n)) • resampleProcLInf hG z J.2‖) ∘ (Fin.appendEquiv m n).symm := by
    funext J
    rw [bootKsStat_eq_norm hG]
    rfl
  rw [this, unifLaw_comp_equiv, pairBootStatLaw]

/-- `ĉ_{m,n}` is the upper `α`-quantile of `pairBootStatLaw` (see `unifLaw_bootKsStat`). -/
theorem bootCritVal_eq_upperQuantile (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (m n : ℕ) (α : ℝ)
    (z : Fin (m + n) → 𝒳) :
    bootCritVal 𝓕 m n α z = upperQuantile
      (pairBootStatLaw hG z m n (√((n : ℝ) / (m + n))) (√((m : ℝ) / (m + n)))) α := by
  rw [bootCritVal, unifLaw_bootKsStat hG]

end Statistic

/-! ### Conditional convergence of `D̂_{m,n}`, critical values, level and consistency -/

section Tests

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {X Y : ℕ → Ω → 𝒳} {ι : Type*} {l : Filter ι} {m n : ι → ℕ}

/-- `√(m/N) → √r` when `m/N → r`. -/
theorem tendsto_sqrt_div_add_left {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) :
    Tendsto (fun i => √((m i : ℝ) / (m i + n i))) l (𝓝 (√r)) :=
  (Real.continuous_sqrt.tendsto r).comp hr

/-- **The conditional law of `D̂_{m,n}` converges, in outer probability** (p. 511, "the
theorems combined with the analogous results for the bootstrap process corresponding to the
second sample imply that `D̂_{m,n}` converges in distribution to `‖√(1 − λ) 𝔾_H − √λ 𝔾'_H‖`"):
if the conditional laws of the first- and second-sample bootstrap processes
`√m(ℙ̂_{m,N} − ℍ_N)` and `√n(ℚ̂_{n,N} − ℍ_N)` converge in outer probability to `ν`
(Theorem 3.8.6 with resample sizes `k = m` and `k = n`:
`condWeakConvOuterProb_poolBootLawLInf_of_donsker`), `m → ∞` and `m/N → r`, then the
conditional law of `D̂_{m,n}` given the pooled sample converges in outer probability to the law
`L` of `‖√(1 − r) U − √r V‖` for independent `U, V ∼ ν` (`IsPairNormLaw`).

Relative to the book: any filter and any limit law `ν` (the book: `ν` the law of `𝔾_H`,
`λ ∈ (0, 1)`); the limit is identified through `IsPairNormLaw` (iterated integrals), which
needs no measurability of the product map; `isPairNormLaw_map_norm_of_gaussian` identifies it
with the law of `‖𝔾_H‖_𝓕` (the book's "version of an `H`-Brownian bridge"). -/
theorem condWeakConvOuterProb_bootKsStat (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hm : Tendsto m l atTop) {r : ℝ} (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h₁ : CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (m i)) l ν)
    (h₂ : CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (n i)) l ν)
    {L : Measure ℝ} [IsProbabilityMeasure L] (hL : IsPairNormLaw L ν ν (√(1 - r)) (√r)) :
    CondWeakConvOuterProb μ (fun i ω => unifLaw (bootKsStat 𝓕 (m i) (n i)
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)))) l L := by
  simp only [unifLaw_bootKsStat hG]
  exact condWeakConvOuterProb_of_isPairNormLaw h₁ h₂ (tendsto_sqrt_div_add hm hr)
    (tendsto_sqrt_div_add_left hr) (fun i ω => isPairNormLaw_pairBootStatLaw hG _ _ _ _ _) hL

/-- **The conditional law of `D̂_{m,n}` converges, almost surely** (p. 511): the almost sure
form of `condWeakConvOuterProb_bootKsStat`, from Theorem 3.8.7 with `k = m` and `k = n`
(`ae_tendsto_dBL_poolBootLawLInf_of_donsker`). -/
theorem ae_tendsto_dBL_bootKsStat (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hm : Tendsto m l atTop) {r : ℝ} (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h₁ : ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (m i)) ν) l (𝓝 0))
    (h₂ : ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (n i)) ν) l (𝓝 0))
    {L : Measure ℝ} [IsProbabilityMeasure L] (hL : IsPairNormLaw L ν ν (√(1 - r)) (√r)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (unifLaw (bootKsStat 𝓕 (m i) (n i)
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)))) L) l (𝓝 0) := by
  simp only [unifLaw_bootKsStat hG]
  exact ae_tendsto_dBL_of_isPairNormLaw h₁ h₂ (tendsto_sqrt_div_add hm hr)
    (tendsto_sqrt_div_add_left hr) (fun i ω => isPairNormLaw_pairBootStatLaw hG _ _ _ _ _) hL

/-- **Convergence of the bootstrap critical values in outer probability** (p. 511,
"`ĉ_{m,n} → c_H` … in probability"): under the hypotheses of
`condWeakConvOuterProb_bootKsStat`, if the limit law `L` of `D̂_{m,n}` crosses `α` strictly at
`c` (`IsStrictUpperQuantile`; the book uses that `‖𝔾_H‖_𝓕` has a positive density), then
`ĉ_{m,n} → c` in outer probability. -/
theorem tendstoOuterProb_bootCritVal (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hm : Tendsto m l atTop) {r : ℝ} (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h₁ : CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (m i)) l ν)
    (h₂ : CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (n i)) l ν)
    {L : Measure ℝ} [IsProbabilityMeasure L] (hL : IsPairNormLaw L ν ν (√(1 - r)) (√r))
    {α c : ℝ} (hc : IsStrictUpperQuantile L α c) :
    TendstoOuterProb μ (fun i ω => bootCritVal 𝓕 (m i) (n i) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))) l fun _ => c := by
  have : ∀ i ω, IsProbabilityMeasure (unifLaw (bootKsStat 𝓕 (m i) (n i)
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)))) :=
    fun _ _ => isProbabilityMeasure_unifLaw _
  exact (condWeakConvOuterProb_bootKsStat hG hm hr h₁ h₂ hL).tendstoOuterProb_upperQuantile hc

/-- **Convergence of the bootstrap critical values almost surely** (p. 511, "`ĉ_{m,n} → c_H`
… almost surely"): the almost sure form of `tendstoOuterProb_bootCritVal`. -/
theorem ae_tendsto_bootCritVal (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hm : Tendsto m l atTop) {r : ℝ} (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h₁ : ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (m i)) ν) l (𝓝 0))
    (h₂ : ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (n i)) ν) l (𝓝 0))
    {L : Measure ℝ} [IsProbabilityMeasure L] (hL : IsPairNormLaw L ν ν (√(1 - r)) (√r))
    {α c : ℝ} (hc : IsStrictUpperQuantile L α c) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => bootCritVal 𝓕 (m i) (n i) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))) l (𝓝 c) := by
  have : ∀ i ω, IsProbabilityMeasure (unifLaw (bootKsStat 𝓕 (m i) (n i)
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)))) :=
    fun _ _ => isProbabilityMeasure_unifLaw _
  exact ae_tendsto_upperQuantile hc (ae_tendsto_dBL_bootKsStat hG hm hr h₁ h₂ hL)

/-- **Asymptotic level of the bootstrap test** (pp. 506–507 and 511): under the hypotheses of
`tendstoOuterProb_bootCritVal`, if the test statistics `Tᵢ` (e.g. `D_{m,n}` under the null
hypothesis) converge weakly to the same law `L` as `D̂_{m,n}`, then
`limsup P*(Tᵢ > ĉ_{m,n}) ≤ L[c, ∞)` (the exact level under no atom at `c` is
`tendsto_measure_bootCritVal_lt`). The book's "asymptotically of level `α`" is the first bound with
`L[c, ∞) = α`. -/
theorem limsup_measure_bootCritVal_lt_le [IsProbabilityMeasure μ]
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hm : Tendsto m l atTop) {r : ℝ} (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h₁ : CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (m i)) l ν)
    (h₂ : CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (n i)) l ν)
    {L : Measure ℝ} [IsProbabilityMeasure L] (hL : IsPairNormLaw L ν ν (√(1 - r)) (√r))
    {α c : ℝ} (hc : IsStrictUpperQuantile L α c) {T : ι → Ω → ℝ}
    (hT : WeakConv (fun _ : ι => μ) T l L) :
    limsup (fun i => μ {ω | bootCritVal 𝓕 (m i) (n i) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) < T i ω}) l ≤
        L (Ici c) :=
  limsup_measure_lt_le_of_weakConv hT (tendstoOuterProb_bootCritVal hG hm hr h₁ h₂ hL hc)

/-- **Exact asymptotic level of the bootstrap test**: the second assertion of
`limsup_measure_bootCritVal_lt_le`, `P*(Tᵢ > ĉ_{m,n}) → α` when `L` has no atom at `c`. -/
theorem tendsto_measure_bootCritVal_lt [IsProbabilityMeasure μ]
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hm : Tendsto m l atTop) {r : ℝ} (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h₁ : CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (m i)) l ν)
    (h₂ : CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (n i)) l ν)
    {L : Measure ℝ} [IsProbabilityMeasure L] (hL : IsPairNormLaw L ν ν (√(1 - r)) (√r))
    {α c : ℝ} (hc : IsStrictUpperQuantile L α c) (hatom : L {c} = 0) {T : ι → Ω → ℝ}
    (hT : WeakConv (fun _ : ι => μ) T l L) :
    Tendsto (fun i => μ {ω | bootCritVal 𝓕 (m i) (n i) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) < T i ω}) l
        (𝓝 (ENNReal.ofReal α)) := by
  rw [← hc.measure_Ioi_eq hatom]
  exact tendsto_measure_lt_of_weakConv hT (tendstoOuterProb_bootCritVal hG hm hr h₁ h₂ hL hc)
    hatom

/-- **Consistency of the bootstrap test against a fixed statistic tending to infinity**
(pp. 507, 511): under the hypotheses of `tendstoOuterProb_bootCritVal`, if
`P*(Tᵢ ≤ M) → 0` for every `M` (e.g. `D_{m,n}` under an alternative with `‖P − Q‖_𝓕 > 0`,
`tendsto_measure_norm_twoSampleProc_add_smul_le`), then `P*(Tᵢ ≤ ĉ_{m,n}) → 0`. -/
theorem tendsto_measure_le_bootCritVal (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hm : Tendsto m l atTop) {r : ℝ} (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h₁ : CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (m i)) l ν)
    (h₂ : CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (n i)) l ν)
    {L : Measure ℝ} [IsProbabilityMeasure L] (hL : IsPairNormLaw L ν ν (√(1 - r)) (√r))
    {α c : ℝ} (hc : IsStrictUpperQuantile L α c) {T : ι → Ω → ℝ}
    (hT : ∀ M : ℝ, Tendsto (fun i => μ {ω | T i ω ≤ M}) l (𝓝 0)) :
    Tendsto (fun i => μ {ω | T i ω ≤ bootCritVal 𝓕 (m i) (n i) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))}) l (𝓝 0) :=
  tendsto_measure_le_of_tendsto_atTop hT
    (tendstoOuterProb_bootCritVal hG hm hr h₁ h₂ hL hc).boundedInOuterProb

end Tests

/-! ### The bootstrap Kolmogorov–Smirnov test on the canonical two-sample space -/

section Canonical

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P Q : Measure 𝒳} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **Asymptotic level of the bootstrap Kolmogorov–Smirnov test** (pp. 507 and 511): on the
canonical two-sample space with both samples drawn from `P` (the null hypothesis), let `𝓕` be
`P`-Donsker (`L₂` form, measurable members, an integrable envelope `G`), `m, n → ∞` with
`m/N → r`, and let the conditional laws of the two bootstrap processes `√m(ℙ̂_{m,N} − ℍ_N)`
and `√n(ℚ̂_{n,N} − ℍ_N)` converge in outer probability (Theorem 3.8.6 with `k = m` and
`k = n`, `condWeakConvOuterProb_poolBootLawLInf_of_donsker`) to a tight law `ν` with the
centered normal marginals of the `P`-Brownian bridge (`hνm`). If `‖·‖_𝓕` under `ν` (the law of
`‖𝔾_P‖_𝓕`) crosses `α` strictly at `c`, then
`limsup P*(D_{m,n} > ĉ_{m,n}) ≤ P(‖𝔾_P‖_𝓕 ≥ c)`, and `P*(D_{m,n} > ĉ_{m,n}) → α` if
`‖𝔾_P‖_𝓕` has no atom at `c`. The limit of `D̂_{m,n}` is identified with that of
`D_{m,n}` by `isPairNormLaw_map_norm_of_gaussian`.

Relative to the book: any filter, `r ∈ [0, 1]`; the strict crossing `hc` replaces the positive
density of `‖𝔾_H‖_𝓕` (Beran and Millar (1986), not formalized); the Donsker property is the
library's `L₂` form with an integrable envelope. -/
theorem limsup_measure_bootCritVal_lt_ksStat_le [Nonempty 𝓕] (hP : IsDonskerL2 P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hB : IsPointwiseCenteredBounded P 𝓕) {ι : Type*} {l : Filter ι} [l.NeBot] {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ k (c : Fin k → 𝓕), ν.map (coordVec c) = multivariateGaussian 0
      (empiricalCovMatrix (canonLaw P) canonSample (fun j => (c j : 𝒳 → ℝ))))
    (h₁ : CondWeakConvOuterProb ((canonLaw P).prod (canonLaw P)) (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j)) (m i)) l ν)
    (h₂ : CondWeakConvOuterProb ((canonLaw P).prod (canonLaw P)) (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j)) (n i)) l ν)
    {α c : ℝ} (hc : IsStrictUpperQuantile (ν.map (‖·‖)) α c) :
    limsup (fun i => (canonLaw P).prod (canonLaw P)
      {ω | bootCritVal 𝓕 (m i) (n i) α (Fin.append (fun j : Fin (m i) => ω.1 j)
        (fun j : Fin (n i) => ω.2 j)) < ksStat hG (m i) (n i)
          (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j))}) l ≤
        ν.map (‖·‖) (Ici c) ∧
    (ν.map (‖·‖) {c} = 0 → Tendsto (fun i => (canonLaw P).prod (canonLaw P)
      {ω | bootCritVal 𝓕 (m i) (n i) α (Fin.append (fun j : Fin (m i) => ω.1 j)
        (fun j : Fin (n i) => ω.2 j)) < ksStat hG (m i) (n i)
          (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j))}) l
        (𝓝 (ENNReal.ofReal α))) := by
  obtain ⟨νP, hνP, htP, -, hmP, -, hwN⟩ := hP.weakConv_twoSampleProc_null hFm hGi hG hB hm hn
  have heq : ν = νP :=
    measure_eq_of_map_coordVec_eq_of_isTight htν htP fun k c => by rw [hνm, hmP]
  subst heq
  obtain ⟨hr0, hr1⟩ := mem_Icc_of_tendsto_div_add hr
  have hL : IsPairNormLaw (ν.map (‖·‖)) ν ν (√(1 - r)) (√r) :=
    isPairNormLaw_map_norm_of_gaussian htν
      (fun k c => ⟨_, posSemidef_empiricalCovMatrix_canon hP.1 c, hνm k c⟩)
      (by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hr0]; ring)
  have hT : WeakConv (fun _ : ι => (canonLaw P).prod (canonLaw P))
      (fun i ω => ksStat hG (m i) (n i)
        (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j))) l
      (ν.map (‖·‖)) := by
    intro f
    refine (hwN f).congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0, hn.eventually_gt_atTop 0] with i hmi hni
    congr 1
    funext ω
    rw [ksStat_append_eq_norm hG hB hB (d := 0) (fun f => by simp) hmi hni, smul_zero, add_zero]
  exact ⟨limsup_measure_bootCritVal_lt_le (μ := (canonLaw P).prod (canonLaw P))
      (X := fun j (ω : (ℕ → 𝒳) × (ℕ → 𝒳)) => ω.1 j)
      (Y := fun j (ω : (ℕ → 𝒳) × (ℕ → 𝒳)) => ω.2 j) (l := l) (m := m) (n := n) (ν := ν)
      hG hm hr h₁ h₂ hL hc hT,
    fun hatom => tendsto_measure_bootCritVal_lt (μ := (canonLaw P).prod (canonLaw P))
      (X := fun j (ω : (ℕ → 𝒳) × (ℕ → 𝒳)) => ω.1 j)
      (Y := fun j (ω : (ℕ → 𝒳) × (ℕ → 𝒳)) => ω.2 j) (l := l) (m := m) (n := n) (ν := ν)
      hG hm hr h₁ h₂ hL hc hatom hT⟩

/-- **Consistency of the bootstrap Kolmogorov–Smirnov test** (pp. 507 and 511): on the
canonical two-sample space, if the two-sample process converges weakly to a tight law,
`m, n → ∞`, `m/N → r`, `‖P − Q‖_𝓕 > 0`, the conditional laws of the two bootstrap processes
converge in outer probability to `ν` (Theorem 3.8.6 with `k = m` and `k = n`; under the
alternative `ν` is the law of the `H`-Brownian bridge, `H = rP + (1 − r)Q`), and the law `L`
of `‖√(1 − r) U − √r V‖` for independent `U, V ∼ ν` crosses `α` strictly at some `c`, then
`P*(D_{m,n} ≤ ĉ_{m,n}) → 0`. -/
theorem tendsto_measure_ksStat_le_bootCritVal (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hBP : IsPointwiseCenteredBounded P 𝓕) (hBQ : IsPointwiseCenteredBounded Q 𝓕) {ι : Type*}
    {l : Filter ι} {m n : ι → ℕ} (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    {L' : Measure (LInf 𝓕)} [IsProbabilityMeasure L']
    (htL : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L' K)
    (hw : WeakConv (fun _ : ι => (canonLaw P).prod (canonLaw Q))
      (fun i ω => twoSampleProc hBP hBQ (m i) (n i) ω) l L')
    {d : LInf 𝓕} (hd : ∀ f : 𝓕, d f = (∫ z, (f : 𝒳 → ℝ) z ∂P) - ∫ z, (f : 𝒳 → ℝ) z ∂Q)
    (hd0 : 0 < ‖d‖) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h₁ : CondWeakConvOuterProb ((canonLaw P).prod (canonLaw Q)) (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j)) (m i)) l ν)
    (h₂ : CondWeakConvOuterProb ((canonLaw P).prod (canonLaw Q)) (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j)) (n i)) l ν)
    {L : Measure ℝ} [IsProbabilityMeasure L] (hL : IsPairNormLaw L ν ν (√(1 - r)) (√r))
    {α c : ℝ} (hc : IsStrictUpperQuantile L α c) :
    Tendsto (fun i => (canonLaw P).prod (canonLaw Q)
      {ω | ksStat hG (m i) (n i) (Fin.append (fun j : Fin (m i) => ω.1 j)
        (fun j : Fin (n i) => ω.2 j)) ≤ bootCritVal 𝓕 (m i) (n i) α
          (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j))}) l (𝓝 0) := by
  have hcrit : TendstoOuterProb ((canonLaw P).prod (canonLaw Q))
      (fun i ω => bootCritVal 𝓕 (m i) (n i) α
        (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j))) l fun _ => c :=
    tendstoOuterProb_bootCritVal (μ := (canonLaw P).prod (canonLaw Q))
      (X := fun j (ω : (ℕ → 𝒳) × (ℕ → 𝒳)) => ω.1 j)
      (Y := fun j (ω : (ℕ → 𝒳) × (ℕ → 𝒳)) => ω.2 j) (l := l) (m := m) (n := n) (ν := ν)
      hG hm hr h₁ h₂ hL hc
  refine (tendsto_measure_ks_le_critVal hBP hBQ hm hn htL hw hd0
    hcrit.boundedInOuterProb).congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0, hn.eventually_gt_atTop 0] with i hmi hni
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [ksStat_append_eq_norm hG hBP hBQ hd hmi hni]

end Canonical

/-! ### Non-vacuity -/

section Examples

variable {𝒳 : Type*} {G : 𝒳 → ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : ℕ → Ω → 𝒳} {ι : Type*} {l : Filter ι} {m n : ι → ℕ}

/-- On a one-point law every pair-norm law is the point mass: `δ₀` is the law of `‖a U − b V‖`
for `U, V ∼ δ₀`. -/
theorem isPairNormLaw_dirac_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (a b : ℝ) :
    IsPairNormLaw (Measure.dirac 0) (Measure.dirac (0 : E)) (Measure.dirac 0) a b := by
  intro g _
  simp

/-- **Degenerate non-vacuity of the bootstrap critical values**: for the empty class,
`0 < α < 1`, `m → ∞` and `m/N → r`, all hypotheses of `ae_tendsto_bootCritVal` hold with
`ν = δ₀` and `L = δ₀` (which crosses `α` strictly at `0`), and `ĉ_{m,n} → 0` almost surely.
A non-degenerate example is `tendsto_critVal_ratHalfLine`
(`EmpiricalProcess.Statistics.TwoSampleCriticalValuesNull`). -/
theorem ae_tendsto_bootCritVal_empty (hG : ∀ f ∈ (∅ : Set (𝒳 → ℝ)), ∀ z, |f z| ≤ G z)
    (hm : Tendsto m l atTop) {r : ℝ} (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => bootCritVal (∅ : Set (𝒳 → ℝ)) (m i) (n i) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))) l (𝓝 0) := by
  have hc : IsStrictUpperQuantile (Measure.dirac (0 : ℝ)) α 0 :=
    isStrictUpperQuantile_dirac_zero hα0 hα1
  exact ae_tendsto_bootCritVal (ν := Measure.dirac 0) hG hm hr
    (Eventually.of_forall fun ω => by simp only [dBL_eq_zero_of_empty]; exact tendsto_const_nhds)
    (Eventually.of_forall fun ω => by simp only [dBL_eq_zero_of_empty]; exact tendsto_const_nhds)
    (isPairNormLaw_dirac_zero _ _) hc

end Examples

end EmpiricalProcess
