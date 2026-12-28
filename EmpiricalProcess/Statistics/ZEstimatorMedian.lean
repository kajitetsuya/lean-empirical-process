/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimatorExamples
import EmpiricalProcess.VC.HullsEntropy

/-!
# Z-estimators: the median and the median deviation (Example 3.3.9)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.3.1,
Example 3.3.9 (pp. 421–422): the median and the median deviation are Z-estimators of `(μ, σ)`
for `ψ_{μ,σ}(x) = (sign((x − μ)/σ), sign(|(x − μ)/σ| − β))` (`medianPsi`, built from
`medianScore₁`, `medianScore₂` of `EmpiricalProcess.Statistics.ZEstimatorExamples`). The book
shows that the coordinate classes are Donsker and leaves the remaining conditions of
Theorem 3.3.1 to the reader; here they are verified, giving the asymptotic linear
representation and the weak limit of `√n(θ̂ₙ − θ₀)` given `𝔾ₙψ_{θ₀} ⇝ Z`.
Observations `X₀, X₁, …` are i.i.d. real with law `P = μ ∘ X₀⁻¹`, the parameter is
`θ = (μ, σ) ∈ ℝ × ℝ` (sup norm) in a set `Θ ⊆ ℝ × (0, ∞)`, and `sign` is Mathlib's
(`sign 0 = 0`).

## Main results

* `tendsto_measure_empProc_translate_sub`: Lemma 3.3.5 for translates `x ↦ φ(x − t)` of a
  one-jump step function (VC-subgraph by Lemmas 2.6.16 and 2.6.20 (viii), pointwise separable by
  rational approximation from the continuous side, Donsker by Theorems 2.5.2 and 2.6.8).
* `tendsto_measure_empProc_sign_sub`: the same for `x ↦ sign(x − t)`, through
  `sign = 𝟙[0, ∞) + 𝟙(0, ∞) − 1` (`real_sign_eq_indicator_add`).
* `tendsto_measure_empProc_medianPsi_sub`: **the Donsker step and (3.3.4)**,
  `‖𝔾ₙ(ψ_{θ̂ₙ} − ψ_{θ₀})‖ → 0` in outer probability for consistent `θ̂ₙ ∈ Θ`.
* `measure_singleton_eq_zero_of_hasDerivAt`, `hasDerivAt_measureReal_Iio`,
  `integral_sign_sub_eq`, `hasDerivAt_integral_sign_sub`: `Psign(· − t) = 1 − F(t) − F(t−)` has
  derivative `−2f(t)` where `F` has derivative `f(t)`.
* `hasFDerivWithinAt_integral_medianPsi`, `medianDeriv`, `medianDeriv_injective`: `θ ↦ Pψ_θ` is
  differentiable at `θ₀` with derivative
  `Ψ̇v = (−2f(μ₀)v₁, −2f(b₀)(v₁ + βv₂) + 2f(a₀)(v₁ − βv₂))`, `a₀, b₀ = μ₀ ∓ βσ₀`, nonsingular
  when `f(μ₀) ≠ 0` and `f(a₀) + f(b₀) ≠ 0`.
* `tendsto_measure_linearization_median`, `tendsto_measure_sub_median`, `weakConv_median`:
  **asymptotic linearity**, `√n(θ̂ₙ − θ₀) = −Ψ̇⁻¹𝔾ₙψ_{θ₀} + o_{P*}(1)`, and
  `√n(θ̂ₙ − θ₀) ⇝ −Ψ̇⁻¹Z` when `𝔾ₙψ_{θ₀} ⇝ Z`.
* Tools: `toLInfCLM` and `hasFDerivWithinAt_lInf_of_forall` (maps into `ℓ^∞(𝓗)` for finite
  `𝓗`), `tendsto_measure_lt_abs_sub_of_lipschitz` (consistency of Lipschitz functions of
  `θ̂ₙ`).
* Non-vacuity: the `example` in `MedianExamples` (the uniform law on `[0, 1]`, `β = 1`,
  `θ₀ = (1/2, 1/4)`: differentiable distribution function, nonsingular `Ψ̇`, `Pψ_{θ₀} = 0`).

## Deviations from the book

* Donsker step: with `sign 0 = 0` the class `{x ↦ sign((x − μ)/σ)}` is not pointwise separable
  (`not_isPointwiseSeparable_medianClass₁`), so the book's appeal to "uniformly bounded and
  pointwise separable, hence universally Donsker" does not apply to it. The proof instead writes
  each coordinate, for `σ > 0` and `β > 0`, as a linear combination of `sign(x − t)` at
  `t = μ, μ ± βσ` (`medianScore₁_eq_of_pos`, `medianScore₂_eq_of_pos`) and splits `sign` into
  one-sided indicators, which are pointwise separable. The book's class itself is Donsker by a
  bracketing argument (`isDonsker_medianClass` in
  `EmpiricalProcess.Statistics.ZEstimatorMedianNormality`); the proof of (3.3.4) here does not
  use it.
* The `L₂(P)` condition of Lemma 3.3.5 needs `P` to have no atoms at `μ₀, μ₀ ± βσ₀`; it is
  derived from the differentiability of the distribution function there.
* Hypotheses the book leaves implicit: `β > 0`; differentiability of the distribution function
  at `μ₀, a₀, b₀` with `f(μ₀) ≠ 0` and `f(a₀) + f(b₀) ≠ 0`; `Pψ_{θ₀} = 0`; consistency of `θ̂ₙ`
  and `√nℙₙψ_{θ̂ₙ} → 0` in outer probability (Theorem 3.3.1). The weak limit of `𝔾ₙψ_{θ₀}` is a
  hypothesis of `weakConv_median` only; it is discharged by the multivariate central limit
  theorem in `weakConv_median_gaussian` (`EmpiricalProcess.Statistics.ZEstimatorMedianNormality`).
  The representation theorems need only `𝔾ₙψ_{θ₀} = O_P(1)` (Chebyshev).

## Related files

The Donsker property of the book's class and the normal limit without the central limit
theorem as a hypothesis are in `EmpiricalProcess.Statistics.ZEstimatorMedianNormality`. That
every sample median and sample median absolute deviation is a consistent near-zero of
`θ ↦ ℙₙψ_θ` when the law has no atoms, and the resulting normality with no estimator
hypothesis, are in `EmpiricalProcess.Statistics.ZEstimatorMedianConsistency`.
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### Translates of a monotone step function -/

section Step

/-- The translates `{x ↦ φ(x − t) : t ∈ ℝ}` of a nondecreasing `φ` form a VC-subgraph class
(Lemma 2.6.16 and Lemma 2.6.20 (viii)). -/
theorem isVCSubgraph_range_translate {φ : ℝ → ℝ} (hφ : Monotone φ) :
    IsVCSubgraph (range fun t : ℝ => fun z => φ (z - t)) := by
  refine ((isVCSubgraph_of_subset_finiteDimensional affineFunctions subset_rfl).comp_monotone
    hφ).mono ?_
  rintro _ ⟨t, rfl⟩
  refine ⟨fun x => 1 * x + -t, affine_mem_affineFunctions _ _, ?_⟩
  funext z
  simp [Function.comp_apply, sub_eq_add_neg]

/-- A step function with a single jump at `0`: translates by `t` and `t₀` differ only within
distance `|t − t₀|` of `t₀`. -/
theorem abs_sub_translate_le {φ : ℝ → ℝ} (hφb : ∀ u, |φ u| ≤ 1)
    (hφc : ∀ u v, (u < 0 ∧ v < 0) ∨ (0 < u ∧ 0 < v) → φ u = φ v) {t t0 r z : ℝ}
    (hr : |t - t0| ≤ r) :
    |φ (z - t) - φ (z - t0)| ≤ (Icc (t0 - r) (t0 + r)).indicator (fun _ => (2 : ℝ)) z := by
  by_cases hz : z ∈ Icc (t0 - r) (t0 + r)
  · rw [indicator_of_mem hz]
    calc |φ (z - t) - φ (z - t0)| ≤ |φ (z - t)| + |φ (z - t0)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hφb _) (hφb _)
      _ = 2 := by norm_num
  · rw [indicator_of_notMem hz]
    have hr' := abs_le.1 hr
    rw [mem_Icc, not_and_or, not_le, not_le] at hz
    rcases hz with hz | hz
    · rw [hφc (z - t) (z - t0) (Or.inl ⟨by linarith, by linarith⟩), sub_self, abs_zero]
    · rw [hφc (z - t) (z - t0) (Or.inr ⟨by linarith, by linarith⟩), sub_self, abs_zero]

/-- The `L₂(P)` condition of Lemma 3.3.5 for translates of a one-jump step function, when `P`
has no atom at `t₀`. -/
theorem eLpNorm_translate_sub_lt {P : Measure ℝ} [IsProbabilityMeasure P] {φ : ℝ → ℝ}
    (hφm : Measurable φ) (hφb : ∀ u, |φ u| ≤ 1)
    (hφc : ∀ u v, (u < 0 ∧ v < 0) ∨ (0 < u ∧ 0 < v) → φ u = φ v) {t0 : ℝ} (ht0 : P {t0} = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ t : ℝ, |t - t0| < ρ →
      eLpNorm ((fun z => φ (z - t)) - fun z => φ (z - t0)) 2 P < ENNReal.ofReal ε := by
  intro ε hε
  set S : ℕ → Set ℝ := fun k => Icc (t0 - 1 / ((k : ℝ) + 1)) (t0 + 1 / ((k : ℝ) + 1)) with hS
  set a : ℕ → ℝ → ℝ := fun k => (S k \ {t0}).indicator fun _ => (2 : ℝ) with ha
  have hlim : Tendsto (fun k => eLpNorm (a k - 0) 2 P) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_two_sub_of_abs_le (H := fun _ => (2 : ℝ)) (memLp_const 2)
      (fun k => measurable_const.indicator (measurableSet_Icc.diff (measurableSet_singleton _)))
      measurable_const (fun k z => ?_) (fun z => ?_)
    · simp only [ha, Pi.zero_apply, sub_zero]
      by_cases hz : z ∈ S k \ {t0}
      · rw [indicator_of_mem hz]; norm_num
      · rw [indicator_of_notMem hz]; norm_num
    · by_cases hz : z = t0
      · simp [ha, hz]
      · have hpos : 0 < |z - t0| := abs_pos.2 (sub_ne_zero.2 hz)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop k] with m hm
        have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (by have : (k : ℝ) ≤ m := by exact_mod_cast hm
                linarith)
        have hnot : z ∉ S m \ {t0} := by
          rintro ⟨hzS, -⟩
          simp only [hS, mem_Icc] at hzS
          have : |z - t0| ≤ 1 / ((m : ℝ) + 1) := abs_le.2 ⟨by linarith, by linarith⟩
          linarith
        simp [ha, indicator_of_notMem hnot]
  simp only [sub_zero] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨1 / ((k : ℝ) + 1), by positivity, fun t ht => ?_⟩
  refine lt_of_le_of_lt ?_ hk
  have hae : a k =ᵐ[P] (S k).indicator fun _ => (2 : ℝ) :=
    indicator_ae_eq_of_ae_eq_set (sdiff_null_ae_eq_self ht0)
  rw [eLpNorm_congr_ae hae]
  refine eLpNorm_mono_real (((hφm.comp (measurable_id.sub_const t)).sub
    (hφm.comp (measurable_id.sub_const t0))).aestronglyMeasurable) fun z => ?_
  rw [Real.norm_eq_abs]
  exact (abs_sub_translate_le hφb hφc ht.le).trans le_rfl

/-- Rational approximation of a translate of a right-continuous step function `𝟙[0, ∞)`:
`q_m ↑ t` gives `φ(z − q_m) → φ(z − t)` for every `z`. -/
theorem exists_rat_tendsto_indicator_Ici (t : ℝ) :
    ∃ q : ℕ → ℚ, Tendsto (fun m => (q m : ℝ)) atTop (𝓝 t) ∧ ∀ z,
      Tendsto (fun m => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (z - q m)) atTop
        (𝓝 ((Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (z - t))) := by
  have hex : ∀ m : ℕ, ∃ q : ℚ, t - 1 / ((m : ℝ) + 1) < q ∧ (q : ℝ) < t := fun m =>
    exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
  choose q hq using hex
  have hlim : Tendsto (fun m => (q m : ℝ)) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun m => (hq m).1.le) fun m => (hq m).2.le
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨q, hlim, fun z => ?_⟩
  by_cases hz : 0 ≤ z - t
  · refine tendsto_const_nhds.congr fun m => ?_
    have : (0 : ℝ) ≤ z - q m := by linarith [(hq m).2]
    simp [indicator_of_mem (mem_Ici.2 hz), indicator_of_mem (mem_Ici.2 this)]
  · push Not at hz
    have hev : ∀ᶠ m in atTop, z - (q m : ℝ) < 0 :=
      ((tendsto_const_nhds.sub hlim).eventually (gt_mem_nhds hz)).mono fun m hm => hm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with m hm
    simp [indicator_of_notMem (show z - t ∉ Ici (0 : ℝ) by simp; linarith),
      indicator_of_notMem (show z - (q m : ℝ) ∉ Ici (0 : ℝ) by simp; linarith)]

/-- Rational approximation of a translate of a left-continuous step function `𝟙(0, ∞)`:
`q_m ↓ t` gives `φ(z − q_m) → φ(z − t)` for every `z`. -/
theorem exists_rat_tendsto_indicator_Ioi (t : ℝ) :
    ∃ q : ℕ → ℚ, Tendsto (fun m => (q m : ℝ)) atTop (𝓝 t) ∧ ∀ z,
      Tendsto (fun m => (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (z - q m)) atTop
        (𝓝 ((Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (z - t))) := by
  have hex : ∀ m : ℕ, ∃ q : ℚ, t < q ∧ (q : ℝ) < t + 1 / ((m : ℝ) + 1) := fun m =>
    exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
  choose q hq using hex
  have hlim : Tendsto (fun m => (q m : ℝ)) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun m => (hq m).1.le) fun m => (hq m).2.le
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨q, hlim, fun z => ?_⟩
  by_cases hz : 0 < z - t
  · have hev : ∀ᶠ m in atTop, 0 < z - (q m : ℝ) :=
      ((tendsto_const_nhds.sub hlim).eventually (lt_mem_nhds hz)).mono fun m hm => hm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with m hm
    simp [indicator_of_mem (mem_Ioi.2 hz), indicator_of_mem (mem_Ioi.2 hm)]
  · push Not at hz
    refine tendsto_const_nhds.congr fun m => ?_
    have : z - (q m : ℝ) ≤ 0 := by linarith [(hq m).1]
    simp [indicator_of_notMem (show z - t ∉ Ioi (0 : ℝ) by simpa using hz),
      indicator_of_notMem (show z - (q m : ℝ) ∉ Ioi (0 : ℝ) by simpa using this)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **Lemma 3.3.5 for translates of a one-jump step function.** Let `φ : ℝ → ℝ` be
nondecreasing with `|φ| ≤ 1`, constant on `(−∞, 0)` and on `(0, ∞)`, and such that every
translate `z ↦ φ(z − t)` is the pointwise limit of translates by rationals `q_m → t` (true for
`𝟙[0, ∞)` and `𝟙(0, ∞)`). For i.i.d. real `Xᵢ` with law `P` without an atom at `t₀` and
`t̂ₙ → t₀` in outer probability, `𝔾ₙ(φ(· − t̂ₙ) − φ(· − t₀)) → 0` in outer probability. The
class of translates is VC-subgraph and pointwise separable, hence Donsker (Theorems 2.5.2 and
2.6.8), and Lemma 3.3.5 applies. -/
theorem tendsto_measure_empProc_translate_sub [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {φ : ℝ → ℝ} (hφmono : Monotone φ)
    (hφb : ∀ u, |φ u| ≤ 1) (hφc : ∀ u v, (u < 0 ∧ v < 0) ∨ (0 < u ∧ 0 < v) → φ u = φ v)
    (happrox : ∀ t : ℝ, ∃ q : ℕ → ℚ, Tendsto (fun m => (q m : ℝ)) atTop (𝓝 t) ∧
      ∀ z, Tendsto (fun m => φ (z - q m)) atTop (𝓝 (φ (z - t))))
    {t0 : ℝ} (ht0 : μ.map (X 0) {t0} = 0) {th : ℕ → Ω → ℝ}
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < |th n ω - t0|}) atTop (𝓝 0)) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | x <
      |empProc (μ.map (X 0)) ((fun z => φ (z - th n ω)) - fun z => φ (z - t0))
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set P := μ.map (X 0) with hP
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have hφm : Measurable φ := hφmono.measurable
  set ψ : ℝ → Unit → ℝ → ℝ := fun t _ z => φ (z - t) with hψ
  have hψm : ∀ t, Measurable fun z => φ (z - t) := fun t => hφm.comp (measurable_id.sub_const t)
  have hcls : ∀ f ∈ diffClass ψ univ t0 1, ∃ t, |t - t0| < 1 ∧
      f = (fun z => φ (z - t)) - fun z => φ (z - t0) := by
    rintro f ⟨t, -, ht, -, rfl⟩
    exact ⟨t, by rwa [← Real.norm_eq_abs], rfl⟩
  -- VC-subgraph
  have hVC : IsVCClass (subgraph '' diffClass ψ univ t0 1) := by
    refine ((isVCSubgraph_range_translate hφmono).add_fun (-fun z => φ (z - t0))).mono ?_
    intro f hf
    obtain ⟨t, -, rfl⟩ := hcls f hf
    exact ⟨_, ⟨t, rfl⟩, by funext z; simp [sub_eq_add_neg]⟩
  -- measurability and envelope
  have hFm : ∀ f ∈ diffClass ψ univ t0 1, Measurable f := by
    intro f hf
    obtain ⟨t, -, rfl⟩ := hcls f hf
    exact (hψm t).sub (hψm t0)
  have hF : ∀ f ∈ diffClass ψ univ t0 1, ∀ z, |f z| ≤ (fun _ => (2 : ℝ)) z := by
    intro f hf z
    obtain ⟨t, -, rfl⟩ := hcls f hf
    calc |φ (z - t) - φ (z - t0)| ≤ |φ (z - t)| + |φ (z - t0)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hφb _) (hφb _)
      _ = 2 := by norm_num
  -- pointwise separability
  set 𝓖 : Set (ℝ → ℝ) := (fun q : ℚ => (fun z => φ (z - q)) - fun z => φ (z - t0)) ''
    {q : ℚ | |(q : ℝ) - t0| < 1} with h𝓖
  have hsep : IsPointwiseSeparable P (diffClass ψ univ t0 1) 𝓖 := by
    refine isPointwiseSeparable_of_forall ?_ ((Set.to_countable _).image _) ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, mem_univ _, by rwa [Real.norm_eq_abs], (), rfl⟩
    · intro f hf
      obtain ⟨t, ht, rfl⟩ := hcls f hf
      obtain ⟨q, hqlim, hqz⟩ := happrox t
      have hev : ∀ᶠ m in atTop, |(q m : ℝ) - t0| < 1 := by
        have := (hqlim.sub_const t0).abs
        exact this.eventually (gt_mem_nhds ht)
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      refine ⟨fun m => (fun z => φ (z - q (m + N))) - fun z => φ (z - t0),
        fun m => ⟨q (m + N), hN _ (Nat.le_add_left N m), rfl⟩, ?_, fun z => ?_⟩
      · have := tendsto_eLpNorm_two_sub_of_abs_le (Q := P) (H := fun _ => (2 : ℝ))
          (memLp_const 2) (a := fun m => (fun z => φ (z - q (m + N))) - fun z => φ (z - t0))
          (f := (fun z => φ (z - t)) - fun z => φ (z - t0))
          (fun m => (hψm _).sub (hψm t0)) ((hψm t).sub (hψm t0)) (fun m z => ?_)
          (fun z => ?_)
        · exact this
        · simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
          calc |φ (z - q (m + N)) - φ (z - t)| ≤ |φ (z - q (m + N))| + |φ (z - t)| :=
                abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (hφb _) (hφb _)
            _ = 2 := by norm_num
        · simp only [Pi.sub_apply]
          exact (((tendsto_add_atTop_iff_nat N).2 (hqz z))).sub_const _
      · simp only [Pi.sub_apply]
        exact (((tendsto_add_atTop_iff_nat N).2 (hqz z))).sub_const _
  -- the L₂ condition
  have hL2 : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ θ ∈ (univ : Set ℝ), ‖θ - t0‖ < ρ → ∀ h,
      eLpNorm (ψ θ h - ψ t0 h) 2 P < ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨ρ, hρ, hρε⟩ := eLpNorm_translate_sub_lt hφm hφb hφc ht0 ε hε
    exact ⟨ρ, hρ, fun θ _ hθ _ => hρε θ (by rwa [← Real.norm_eq_abs])⟩
  have key := tendsto_measure_empProc_sub_of_vc hX hind hid (ψ := ψ) (mem_univ t0) one_pos hVC
    hFm measurable_const hF (memLp_const 2) hsep hL2 (θh := th) (fun _ _ => mem_univ _)
    (fun ε hε => by simpa only [Real.norm_eq_abs] using hcons ε hε)
  intro x hx
  simpa only [hψ, exists_const] using key x hx

/-- `sign = 𝟙[0, ∞) + 𝟙(0, ∞) − 1`, the sum of a right- and a left-continuous step function. -/
theorem real_sign_eq_indicator_add (u : ℝ) : Real.sign u =
    (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) u + (Ioi (0 : ℝ)).indicator (fun _ => 1) u - 1 := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · rw [Real.sign_of_neg h, indicator_of_notMem (show u ∉ Ici (0 : ℝ) from not_le.2 h),
      indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from not_lt.2 h.le)]
    norm_num
  · simp
  · rw [Real.sign_of_pos h, indicator_of_mem (show u ∈ Ici (0 : ℝ) from h.le),
      indicator_of_mem (show u ∈ Ioi (0 : ℝ) from h)]
    norm_num

theorem abs_indicator_real_one_le (s : Set ℝ) (u : ℝ) : |s.indicator (fun _ => (1 : ℝ)) u| ≤ 1 := by
  by_cases hu : u ∈ s
  · simp [indicator_of_mem hu]
  · simp [indicator_of_notMem hu]

theorem indicator_Ici_zero_eq_of (u v : ℝ) (h : (u < 0 ∧ v < 0) ∨ (0 < u ∧ 0 < v)) :
    (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) u = (Ici (0 : ℝ)).indicator (fun _ => 1) v := by
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [indicator_of_notMem (show u ∉ Ici (0 : ℝ) from not_le.2 hu),
      indicator_of_notMem (show v ∉ Ici (0 : ℝ) from not_le.2 hv)]
  · rw [indicator_of_mem (mem_Ici.2 hu.le), indicator_of_mem (mem_Ici.2 hv.le)]

theorem indicator_Ioi_zero_eq_of (u v : ℝ) (h : (u < 0 ∧ v < 0) ∨ (0 < u ∧ 0 < v)) :
    (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) u = (Ioi (0 : ℝ)).indicator (fun _ => 1) v := by
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from not_lt.2 hu.le),
      indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from not_lt.2 hv.le)]
  · rw [indicator_of_mem (mem_Ioi.2 hu), indicator_of_mem (mem_Ioi.2 hv)]

theorem monotone_indicator_Ici_zero : Monotone ((Ici (0 : ℝ)).indicator fun _ => (1 : ℝ)) := by
  intro u v huv
  by_cases hu : u ∈ Ici (0 : ℝ)
  · rw [indicator_of_mem hu, indicator_of_mem (show v ∈ Ici (0 : ℝ) from
      le_trans (mem_Ici.1 hu) huv)]
  · rw [indicator_of_notMem hu]
    by_cases hv : v ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem hv]; norm_num
    · rw [indicator_of_notMem hv]

theorem monotone_indicator_Ioi_zero : Monotone ((Ioi (0 : ℝ)).indicator fun _ => (1 : ℝ)) := by
  intro u v huv
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hu, indicator_of_mem (show v ∈ Ioi (0 : ℝ) from
      lt_of_lt_of_le (mem_Ioi.1 hu) huv)]
  · rw [indicator_of_notMem hu]
    by_cases hv : v ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hv]; norm_num
    · rw [indicator_of_notMem hv]

omit [MeasurableSpace Ω] in
/-- Two events of vanishing outer probability cover a third. -/
theorem tendsto_measure_of_subset_union_two {m : MeasurableSpace Ω} {ν : Measure Ω}
    {s t u : ℕ → Set Ω} (hs : ∀ n, s n ⊆ t n ∪ u n)
    (ht : Tendsto (fun n => ν (t n)) atTop (𝓝 0)) (hu : Tendsto (fun n => ν (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => ν (s n)) atTop (𝓝 0) := by
  have hsum := ht.add hu
  rw [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => (measure_mono (hs n)).trans (measure_union_le _ _)

/-- A bounded monotone translate difference is integrable. -/
theorem integrable_translate_sub {P : Measure ℝ} [IsFiniteMeasure P] {φ : ℝ → ℝ}
    (hφ : Monotone φ) (hφb : ∀ u, |φ u| ≤ 1) (t s : ℝ) :
    Integrable ((fun z => φ (z - t)) - fun z => φ (z - s)) P := by
  refine Integrable.of_bound ((hφ.measurable.comp (measurable_id.sub_const t)).sub
    (hφ.measurable.comp (measurable_id.sub_const s))).aestronglyMeasurable 2
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, Pi.sub_apply]
  calc |φ (z - t) - φ (z - s)| ≤ |φ (z - t)| + |φ (z - s)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (hφb _) (hφb _)
    _ = 2 := by norm_num

/-- **Lemma 3.3.5 for the class `{x ↦ sign(x − t)}`** (Mathlib's `sign`, with `sign 0 = 0`).
The class is not pointwise separable (`not_isPointwiseSeparable_medianClass₁`), so Lemma 3.3.5 is
applied to its two one-sided parts `𝟙[t, ∞)` and `𝟙(t, ∞)`, which are
(`real_sign_eq_indicator_add`): for i.i.d. real `Xᵢ` with law `P` without an atom at `t₀` and
`t̂ₙ → t₀` in outer probability, `𝔾ₙ(sign(· − t̂ₙ) − sign(· − t₀)) → 0` in outer probability. -/
theorem tendsto_measure_empProc_sign_sub [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {t0 : ℝ} (ht0 : μ.map (X 0) {t0} = 0)
    {th : ℕ → Ω → ℝ}
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < |th n ω - t0|}) atTop (𝓝 0)) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | x <
      |empProc (μ.map (X 0)) ((fun z => Real.sign (z - th n ω)) - fun z => Real.sign (z - t0))
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set P := μ.map (X 0) with hP
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  set φ₁ : ℝ → ℝ := (Ici (0 : ℝ)).indicator fun _ => 1 with hφ₁
  set φ₂ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun _ => 1 with hφ₂
  have h1 := tendsto_measure_empProc_translate_sub hX hind hid monotone_indicator_Ici_zero
    (abs_indicator_real_one_le _) indicator_Ici_zero_eq_of exists_rat_tendsto_indicator_Ici ht0
    hcons
  have h2 := tendsto_measure_empProc_translate_sub hX hind hid monotone_indicator_Ioi_zero
    (abs_indicator_real_one_le _) indicator_Ioi_zero_eq_of exists_rat_tendsto_indicator_Ioi ht0
    hcons
  intro x hx
  refine tendsto_measure_of_subset_union_two (fun n => ?_) (h1 (x / 2) (half_pos hx))
    (h2 (x / 2) (half_pos hx))
  intro ω hω
  simp only [mem_ofPred_eq] at hω
  have hfun : ((fun z => Real.sign (z - th n ω)) - fun z => Real.sign (z - t0)) =
      ((fun z => φ₁ (z - th n ω)) - fun z => φ₁ (z - t0)) +
        ((fun z => φ₂ (z - th n ω)) - fun z => φ₂ (z - t0)) := by
    funext z
    simp only [Pi.sub_apply, Pi.add_apply, real_sign_eq_indicator_add, hφ₁, hφ₂]
    ring
  rw [hfun, empProc_add P
    (integrable_translate_sub monotone_indicator_Ici_zero (abs_indicator_real_one_le _) _ _)
    (integrable_translate_sub monotone_indicator_Ioi_zero (abs_indicator_real_one_le _) _ _)] at hω
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hno
  have := abs_add_le (empProc P ((fun z => φ₁ (z - th n ω)) - fun z => φ₁ (z - t0))
    (fun i : Fin n => X i ω)) (empProc P ((fun z => φ₂ (z - th n ω)) - fun z => φ₂ (z - t0))
    (fun i : Fin n => X i ω))
  linarith [hno.1, hno.2]

end Step

/-! ### The median and median deviation -/

section Median

/-- `sign(a/σ) = sign a` for `σ > 0`. -/
theorem real_sign_div_of_pos (a : ℝ) {σ : ℝ} (hσ : 0 < σ) : Real.sign (a / σ) = Real.sign a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (div_neg_of_neg_of_pos h hσ)]
  · simp
  · rw [Real.sign_of_pos h, Real.sign_of_pos (div_pos h hσ)]

/-- `sign(|z − μ| − r) = sign(z − (μ + r)) − sign(z − (μ − r)) + 1` for `r > 0`. -/
theorem real_sign_abs_sub_sub (z μ : ℝ) {r : ℝ} (hr : 0 < r) :
    Real.sign (|z - μ| - r) = Real.sign (z - (μ + r)) - Real.sign (z - (μ - r)) + 1 := by
  rcases lt_trichotomy z (μ + r) with h1 | h1 | h1
  · rcases lt_trichotomy z (μ - r) with h2 | h2 | h2
    · have : r < |z - μ| := by rw [abs_of_neg (by linarith)]; linarith
      rw [Real.sign_of_pos (by linarith), Real.sign_of_neg (by linarith),
        Real.sign_of_neg (by linarith)]
      norm_num
    · have : |z - μ| = r := by rw [h2, abs_of_neg (by linarith)]; ring
      rw [this, sub_self, Real.sign_zero, Real.sign_of_neg (by linarith), h2, sub_self,
        Real.sign_zero]
      norm_num
    · have : |z - μ| < r := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith),
        Real.sign_of_pos (by linarith)]
      norm_num
  · have : |z - μ| = r := by rw [h1, abs_of_pos (by linarith)]; ring
    rw [this, sub_self, Real.sign_zero, h1, sub_self, Real.sign_zero,
      Real.sign_of_pos (by linarith)]
    norm_num
  · have : r < |z - μ| := by rw [abs_of_pos (by linarith)]; linarith
    rw [Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith),
      Real.sign_of_pos (by linarith)]
    norm_num

theorem medianScore₁_eq_of_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    medianScore₁ μ σ = fun z => Real.sign (z - μ) := by
  funext z
  exact real_sign_div_of_pos _ hσ

theorem medianScore₂_eq_of_pos {β : ℝ} (hβ : 0 < β) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    medianScore₂ β μ σ = fun z =>
      Real.sign (z - (μ + β * σ)) - Real.sign (z - (μ - β * σ)) + 1 := by
  funext z
  have : |(z - μ) / σ| - β = (|z - μ| - β * σ) / σ := by
    rw [abs_div, abs_of_pos hσ]; field_simp
  simp only [medianScore₂]
  rw [this, real_sign_div_of_pos _ hσ, real_sign_abs_sub_sub _ _ (mul_pos hβ hσ)]

/-- The criterion `ψ_{μ,σ} = (sign((x − μ)/σ), sign(|(x − μ)/σ| − β))` of Example 3.3.9
(p. 421), indexed by `θ = (μ, σ)` and the coordinate `h ∈ Fin 2`. -/
noncomputable def medianPsi (β : ℝ) (θ : ℝ × ℝ) : Fin 2 → ℝ → ℝ :=
  ![medianScore₁ θ.1 θ.2, medianScore₂ β θ.1 θ.2]

theorem measurable_medianPsi (β : ℝ) (θ : ℝ × ℝ) (h : Fin 2) : Measurable (medianPsi β θ h) := by
  have hs : Measurable Real.sign := monotone_real_sign.measurable
  fin_cases h
  · exact hs.comp ((measurable_id.sub_const _).div_const _)
  · exact hs.comp ((continuous_abs.measurable.comp
      ((measurable_id.sub_const _).div_const _)).sub_const _)

theorem abs_medianPsi_le (β : ℝ) (θ : ℝ × ℝ) (h : Fin 2) (z : ℝ) : |medianPsi β θ h z| ≤ 1 := by
  have hs : ∀ u : ℝ, |Real.sign u| ≤ 1 := fun u => by
    rcases Real.sign_apply_eq u with h | h | h <;> rw [h] <;> norm_num
  fin_cases h
  · exact hs _
  · exact hs _

end Median

/-! ### Example 3.3.9: the stochastic condition (3.3.4) -/

section MedianDonsker

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

omit [MeasurableSpace Ω] in
/-- Consistency is inherited by a Lipschitz function of the estimator. -/
theorem tendsto_measure_lt_abs_sub_of_lipschitz {m : MeasurableSpace Ω} {ν : Measure Ω}
    {E : Type*} [SeminormedAddCommGroup E] {g : E → ℝ} {K : ℝ} (hK : 0 < K)
    {θh : ℕ → Ω → E} {θ0 : E} (hg : ∀ θ, |g θ - g θ0| ≤ K * ‖θ - θ0‖)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => ν {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => ν {ω | ε < |g (θh n ω) - g θ0|}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hcons (ε / K) (div_pos hε hK)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  rw [div_lt_iff₀ hK]
  have := hg (θh n ω)
  linarith

/-- `|θ.1 + κθ.2 − (θ₀.1 + κθ₀.2)| ≤ (1 + |κ|)‖θ − θ₀‖` on `ℝ × ℝ` (sup norm). -/
theorem abs_fst_add_mul_snd_sub_le (κ : ℝ) (θ θ0 : ℝ × ℝ) :
    |(θ.1 + κ * θ.2) - (θ0.1 + κ * θ0.2)| ≤ (1 + |κ|) * ‖θ - θ0‖ := by
  have h1 : |θ.1 - θ0.1| ≤ ‖θ - θ0‖ := by
    have := norm_fst_le (θ - θ0); rwa [Prod.fst_sub, Real.norm_eq_abs] at this
  have h2 : |θ.2 - θ0.2| ≤ ‖θ - θ0‖ := by
    have := norm_snd_le (θ - θ0); rwa [Prod.snd_sub, Real.norm_eq_abs] at this
  calc |(θ.1 + κ * θ.2) - (θ0.1 + κ * θ0.2)| = |(θ.1 - θ0.1) + κ * (θ.2 - θ0.2)| := by ring_nf
    _ ≤ |θ.1 - θ0.1| + |κ| * |θ.2 - θ0.2| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖θ - θ0‖ + |κ| * ‖θ - θ0‖ := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = (1 + |κ|) * ‖θ - θ0‖ := by ring

/-- **Example 3.3.9, the stochastic condition (3.3.4)** (p. 421: "the class of functions
`{ψ_{μ,σ,1}, ψ_{μ,σ,2} : μ ∈ ℝ, σ > 0}` can easily be shown to be a Donsker class"). For i.i.d.
real `Xᵢ` with law `P`, `β > 0`, a parameter set `Θ ⊆ ℝ × (0, ∞)`, `θ₀ = (μ₀, σ₀) ∈ Θ` such that
`P` has no atoms at `μ₀` and `μ₀ ± βσ₀`, and consistent `θ̂ₙ ∈ Θ`,
`‖𝔾ₙ(ψ_{θ̂ₙ} − ψ_{θ₀})‖ → 0` in outer probability (the strong form of (3.3.4)).

Deviation from the book's argument. With `sign 0 = 0` (Mathlib's convention) the coordinate
classes are not pointwise separable (`not_isPointwiseSeparable_medianClass₁`), so the book's
appeal to Theorem 2.5.2 does not apply to them. Instead each coordinate is written, for `σ > 0`,
as a linear combination of `sign(x − t)` at `t = μ`, `μ + βσ`, `μ − βσ`
(`medianScore₁_eq_of_pos`, `medianScore₂_eq_of_pos`), and `sign(x − t)` as the sum of the
pointwise separable VC classes `𝟙[t, ∞)` and `𝟙(t, ∞)` minus `1`; Lemma 3.3.5 is applied to each
(`tendsto_measure_empProc_sign_sub`). The no-atom conditions are used for the `L₂(P)` condition of
Lemma 3.3.5; they hold when the distribution function is differentiable at the three points, as
is assumed for the asymptotic normality (`measure_singleton_eq_zero_of_hasDerivAt`). -/
theorem tendsto_measure_empProc_medianPsi_sub [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {β : ℝ} (hβ : 0 < β) {Θ : Set (ℝ × ℝ)}
    (hΘ : ∀ θ ∈ Θ, 0 < θ.2) {θ0 : ℝ × ℝ} (hθ0 : θ0 ∈ Θ)
    (h0 : μ.map (X 0) {θ0.1} = 0) (ha : μ.map (X 0) {θ0.1 - β * θ0.2} = 0)
    (hb : μ.map (X 0) {θ0.1 + β * θ0.2} = 0) {θh : ℕ → Ω → ℝ × ℝ} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0)) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ h, x <
      |empProc (μ.map (X 0)) (medianPsi β (θh n ω) h - medianPsi β θ0 h)
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set P := μ.map (X 0) with hP
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have hcons' : ∀ κ : ℝ, ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
      |((θh n ω).1 + κ * (θh n ω).2) - (θ0.1 + κ * θ0.2)|}) atTop (𝓝 0) := fun κ =>
    tendsto_measure_lt_abs_sub_of_lipschitz (g := fun θ : ℝ × ℝ => θ.1 + κ * θ.2)
      (by positivity) (fun θ => abs_fst_add_mul_snd_sub_le κ θ θ0) hcons
  have hA := tendsto_measure_empProc_sign_sub hX hind hid (t0 := θ0.1 + 0 * θ0.2)
    (by simpa using h0) (th := fun n ω => (θh n ω).1 + 0 * (θh n ω).2) (hcons' 0)
  have hB := tendsto_measure_empProc_sign_sub hX hind hid (t0 := θ0.1 + β * θ0.2) hb
    (th := fun n ω => (θh n ω).1 + β * (θh n ω).2) (hcons' β)
  have hC := tendsto_measure_empProc_sign_sub hX hind hid (t0 := θ0.1 + -β * θ0.2)
    (by simpa [neg_mul, ← sub_eq_add_neg] using ha)
    (th := fun n ω => (θh n ω).1 + -β * (θh n ω).2) (hcons' (-β))
  have hint : ∀ t s : ℝ, Integrable ((fun z => Real.sign (z - t)) - fun z => Real.sign (z - s)) P :=
    integrable_translate_sub monotone_real_sign fun u => by
      rcases Real.sign_apply_eq u with h | h | h <;> rw [h] <;> norm_num
  intro x hx
  refine tendsto_measure_of_subset_union_two (fun n => ?_) (hA (x / 2) (half_pos hx))
    (tendsto_measure_of_subset_union_two (fun n => subset_rfl) (hB (x / 2) (half_pos hx))
      (hC (x / 2) (half_pos hx)))
  intro ω hω
  simp only [mem_ofPred_eq] at hω
  obtain ⟨h, hh⟩ := hω
  have hσ := hΘ _ (hθ n ω)
  have hσ0 := hΘ _ hθ0
  fin_cases h
  · left
    simp only [mem_ofPred_eq, zero_mul, add_zero]
    have hfun : medianPsi β (θh n ω) 0 - medianPsi β θ0 0 =
        (fun z => Real.sign (z - (θh n ω).1)) - fun z => Real.sign (z - θ0.1) := by
      simp only [medianPsi, Matrix.cons_val_zero, medianScore₁_eq_of_pos _ hσ,
        medianScore₁_eq_of_pos _ hσ0]
    simp only [Fin.zero_eta] at hh
    rw [hfun] at hh
    linarith
  · right
    have hfun : medianPsi β (θh n ω) 1 - medianPsi β θ0 1 =
        ((fun z => Real.sign (z - ((θh n ω).1 + β * (θh n ω).2))) -
          fun z => Real.sign (z - (θ0.1 + β * θ0.2))) -
        ((fun z => Real.sign (z - ((θh n ω).1 + -β * (θh n ω).2))) -
          fun z => Real.sign (z - (θ0.1 + -β * θ0.2))) := by
      simp only [medianPsi, Matrix.cons_val_one, Matrix.cons_val_zero,
        medianScore₂_eq_of_pos hβ _ hσ, medianScore₂_eq_of_pos hβ _ hσ0]
      funext z
      simp only [Pi.sub_apply, neg_mul, ← sub_eq_add_neg]
      ring
    simp only [Fin.mk_one] at hh
    rw [hfun, empProc_sub (hint _ _) (hint _ _)] at hh
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hno
    have := abs_sub (empProc P ((fun z => Real.sign (z - ((θh n ω).1 + β * (θh n ω).2))) -
          fun z => Real.sign (z - (θ0.1 + β * θ0.2))) (fun i : Fin n => X i ω))
      (empProc P ((fun z => Real.sign (z - ((θh n ω).1 + -β * (θh n ω).2))) -
          fun z => Real.sign (z - (θ0.1 + -β * θ0.2))) (fun i : Fin n => X i ω))
    linarith [hno.1, hno.2]

end MedianDonsker

/-! ### Example 3.3.9: differentiability of `θ ↦ Pψ_θ` -/

section MedianDeriv

/-- A distribution function differentiable at `t` has no jump there: `P{t} = 0`. -/
theorem measure_singleton_eq_zero_of_hasDerivAt {P : Measure ℝ} [IsProbabilityMeasure P]
    {f t : ℝ} (h : HasDerivAt (cdf P) f t) : P {t} = 0 := by
  rw [← measure_cdf P, StieltjesFunction.measure_singleton,
    ContinuousWithinAt.leftLim_eq h.continuousAt.continuousWithinAt, sub_self,
    ENNReal.ofReal_zero]

/-- **The left-continuous distribution function** `t ↦ P(−∞, t)` has the derivative `f` at every
point where the distribution function `t ↦ P(−∞, t]` has the derivative `f`. -/
theorem hasDerivAt_measureReal_Iio {P : Measure ℝ} [IsProbabilityMeasure P] {f t0 : ℝ}
    (h : HasDerivAt (cdf P) f t0) : HasDerivAt (fun t => P.real (Iio t)) f t0 := by
  have hG0 : P.real (Iio t0) = cdf P t0 := by
    rw [cdf_eq_real]
    refine le_antisymm (measureReal_mono Iio_subset_Iic_self) ?_
    rw [← Iio_union_right]
    refine (measureReal_union_le _ _).trans ?_
    have h0 : P.real {t0} = 0 := by
      rw [measureReal_def, measure_singleton_eq_zero_of_hasDerivAt h, ENNReal.toReal_zero]
    rw [h0, add_zero]
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hF := (hasDerivAt_iff_isLittleO.1 h).def hc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hF
  filter_upwards [Metric.ball_mem_nhds t0 hδ] with t ht
  rw [mem_ball] at ht
  have hb : ∀ s, dist s t0 < δ → |cdf P s - cdf P t0 - (s - t0) * f| ≤ c * |s - t0| := by
    intro s hs
    simpa [Real.norm_eq_abs, smul_eq_mul] using hball hs
  have hup : P.real (Iio t) ≤ cdf P t := by
    rw [cdf_eq_real]; exact measureReal_mono Iio_subset_Iic_self
  have hlow : cdf P t0 + (t - t0) * f - c * |t - t0| ≤ P.real (Iio t) := by
    have hlim : Tendsto (fun s => cdf P t0 + (s - t0) * f - c * |s - t0|) (𝓝[<] t)
        (𝓝 (cdf P t0 + (t - t0) * f - c * |t - t0|)) := by
      refine (Continuous.tendsto ?_ t).mono_left nhdsWithin_le_nhds
      fun_prop
    refine le_of_tendsto hlim ?_
    have hopen : ∀ᶠ s in 𝓝[<] t, dist s t0 < δ :=
      nhdsWithin_le_nhds ((isOpen_lt (continuous_id.dist continuous_const)
        continuous_const).mem_nhds ht)
    filter_upwards [hopen, self_mem_nhdsWithin] with s hs hst
    have h1 := (abs_le.1 (hb s hs)).1
    have h2 : cdf P s ≤ P.real (Iio t) := by
      rw [cdf_eq_real]; exact measureReal_mono (Iic_subset_Iio.2 hst)
    linarith
  have h3 := (abs_le.1 (hb t ht)).2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hG0, smul_eq_mul, abs_le]
  constructor <;> linarith

/-- `Psign(· − t) = P(t, ∞) − P(−∞, t) = 1 − F(t) − F(t−)`. -/
theorem integral_sign_sub_eq {P : Measure ℝ} [IsProbabilityMeasure P] (t : ℝ) :
    ∫ z, Real.sign (z - t) ∂P = 1 - cdf P t - P.real (Iio t) := by
  have hfun : (fun z => Real.sign (z - t)) =
      fun z => (Ioi t).indicator (fun _ => (1 : ℝ)) z - (Iio t).indicator (fun _ => 1) z := by
    funext z
    rcases lt_trichotomy z t with h | rfl | h
    · rw [Real.sign_of_neg (by linarith), indicator_of_notMem
        (show z ∉ Ioi t from not_lt.2 h.le), indicator_of_mem (show z ∈ Iio t from h)]
      norm_num
    · simp
    · rw [Real.sign_of_pos (by linarith), indicator_of_mem (show z ∈ Ioi t from h),
        indicator_of_notMem (show z ∉ Iio t from not_lt.2 h.le)]
      norm_num
  rw [hfun, integral_sub ((integrable_const 1).indicator measurableSet_Ioi)
    ((integrable_const 1).indicator measurableSet_Iio),
    integral_indicator_const _ measurableSet_Ioi, integral_indicator_const _ measurableSet_Iio,
    ← compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  simp

/-- **The derivative of `t ↦ Psign(· − t)`**: `−2f` where the distribution function has the
derivative `f`. -/
theorem hasDerivAt_integral_sign_sub {P : Measure ℝ} [IsProbabilityMeasure P] {f t0 : ℝ}
    (h : HasDerivAt (cdf P) f t0) :
    HasDerivAt (fun t => ∫ z, Real.sign (z - t) ∂P) (-2 * f) t0 := by
  have := ((hasDerivAt_const t0 (1 : ℝ)).sub h).sub (hasDerivAt_measureReal_Iio h)
  simp only [zero_sub] at this
  convert this using 1
  · funext t; exact integral_sign_sub_eq t
  · ring

/-- The continuous linear map into `ℓ^∞(𝓗)` with finitely many given coordinate functionals. -/
noncomputable def toLInfCLM {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite H] (L : H → E →L[ℝ] ℝ) : E →L[ℝ] LInf H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ⟨fun h => L h v, memℓp_infty (Set.finite_range _).bddAbove⟩
      map_add' := fun v w => by
        ext h
        show L h (v + w) = L h v + L h w
        exact map_add _ _ _
      map_smul' := fun c v => by
        ext h
        show L h (c • v) = c • L h v
        exact map_smul _ _ _ }

theorem toLInfCLM_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite H] (L : H → E →L[ℝ] ℝ) (v : E) (h : H) :
    toLInfCLM L v h = L h v := rfl

/-- **Coordinatewise differentiability into `ℓ^∞(𝓗)` for finite `𝓗`**. -/
theorem hasFDerivWithinAt_lInf_of_forall {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite H] {Ψ : E → LInf H} {Ψ' : E →L[ℝ] LInf H} {s : Set E} {θ0 : E}
    {L : H → E →L[ℝ] ℝ} (hL : ∀ v h, Ψ' v h = L h v)
    (h : ∀ i, HasFDerivWithinAt (fun θ => Ψ θ i) (L i) s θ0) :
    HasFDerivWithinAt Ψ Ψ' s θ0 := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hi := fun i => (hasFDerivWithinAt_iff_isLittleO.1 (h i)).def hc
  filter_upwards [Filter.eventually_all.2 hi] with θ hθ
  refine lp.norm_le_of_forall_le (by positivity) fun i => ?_
  simpa [hL] using hθ i

/-- The derivative `Ψ̇` of `θ ↦ Pψ_θ` in Example 3.3.9 at `θ₀ = (μ₀, σ₀)`:
`Ψ̇(v)₁ = −2f(μ₀)v₁` and `Ψ̇(v)₂ = −2f(b₀)(v₁ + βv₂) + 2f(a₀)(v₁ − βv₂)` with
`a₀ = μ₀ − βσ₀`, `b₀ = μ₀ + βσ₀` and `f(t)` the derivative of the distribution function at
`t` (here `f₀ = f(μ₀)`, `fa = f(a₀)`, `fb = f(b₀)`). -/
noncomputable def medianDeriv (β f0 fa fb : ℝ) : ℝ × ℝ →L[ℝ] LInf (Fin 2) :=
  toLInfCLM ![(-2 * f0) • ContinuousLinearMap.fst ℝ ℝ ℝ,
    (-2 * fb) • (ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ) -
      (-2 * fa) • (ContinuousLinearMap.fst ℝ ℝ ℝ - β • ContinuousLinearMap.snd ℝ ℝ ℝ)]

theorem medianDeriv_apply_zero (β f0 fa fb : ℝ) (v : ℝ × ℝ) :
    medianDeriv β f0 fa fb v 0 = -2 * f0 * v.1 := by
  simp [medianDeriv, toLInfCLM_apply, mul_assoc]

theorem medianDeriv_apply_one (β f0 fa fb : ℝ) (v : ℝ × ℝ) :
    medianDeriv β f0 fa fb v 1 = -2 * fb * (v.1 + β * v.2) + 2 * fa * (v.1 - β * v.2) := by
  simp [medianDeriv, toLInfCLM_apply]
  ring

/-- **The derivative in Example 3.3.9 is nonsingular** when `f(μ₀) ≠ 0` and
`f(a₀) + f(b₀) ≠ 0` (for instance, a positive density at `μ₀` and at one of `a₀, b₀`). -/
theorem medianDeriv_injective {β f0 fa fb : ℝ} (hβ : β ≠ 0) (hf0 : f0 ≠ 0)
    (hfab : fa + fb ≠ 0) : Function.Injective (medianDeriv β f0 fa fb) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h0 := congrArg (fun z : LInf (Fin 2) => z 0) hv
  have h1 := congrArg (fun z : LInf (Fin 2) => z 1) hv
  simp only [medianDeriv_apply_zero, medianDeriv_apply_one, FunLike.coe_zero, Pi.zero_apply] at h0 h1
  have hv1 : v.1 = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd (by linarith : f0 = 0) hf0
    · exact h
  rw [hv1] at h1
  have : β * (fa + fb) * v.2 = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h hβ
    · exact absurd h hfab
  · exact Prod.ext hv1 h

/-- **Example 3.3.9: `θ ↦ Pψ_θ` is differentiable at `θ₀`** (within `Θ ⊆ ℝ × (0, ∞)`) with
derivative `medianDeriv β f(μ₀) f(a₀) f(b₀)`, when the distribution function of `P` is
differentiable at `μ₀`, `a₀ = μ₀ − βσ₀` and `b₀ = μ₀ + βσ₀`. For `σ > 0`,
`Pψ_{μ,σ,1} = S(μ)` and `Pψ_{μ,σ,2} = S(μ + βσ) − S(μ − βσ) + 1` with
`S(t) = Psign(· − t) = 1 − F(t) − F(t−)` (`integral_sign_sub_eq`). -/
theorem hasFDerivWithinAt_integral_medianPsi {P : Measure ℝ} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : 0 < β) {Θ : Set (ℝ × ℝ)} (hΘ : ∀ θ ∈ Θ, 0 < θ.2) {θ0 : ℝ × ℝ}
    (hθ0 : θ0 ∈ Θ) {f0 fa fb : ℝ} (hd0 : HasDerivAt (cdf P) f0 θ0.1)
    (hda : HasDerivAt (cdf P) fa (θ0.1 - β * θ0.2))
    (hdb : HasDerivAt (cdf P) fb (θ0.1 + β * θ0.2)) {Ψ : ℝ × ℝ → LInf (Fin 2)}
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, medianPsi β θ h x ∂P) :
    HasFDerivWithinAt Ψ (medianDeriv β f0 fa fb) Θ θ0 := by
  set S : ℝ → ℝ := fun t => ∫ z, Real.sign (z - t) ∂P with hS
  have hint : ∀ t, Integrable (fun z => Real.sign (z - t)) P := fun t =>
    Integrable.of_bound ((monotone_real_sign.measurable).comp
      (measurable_id.sub_const t)).aestronglyMeasurable 1 (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        rcases Real.sign_apply_eq (z - t) with h | h | h <;> rw [h] <;> norm_num)
  have hΨ0 : ∀ θ ∈ Θ, Ψ θ 0 = S θ.1 := by
    intro θ hθ
    rw [hΨ]
    simp only [medianPsi, Matrix.cons_val_zero, medianScore₁_eq_of_pos _ (hΘ θ hθ), hS]
  have hΨ1 : ∀ θ ∈ Θ, Ψ θ 1 = S (θ.1 + β * θ.2) - S (θ.1 - β * θ.2) + 1 := by
    intro θ hθ
    rw [hΨ]
    simp only [medianPsi, Matrix.cons_val_one, Matrix.cons_val_zero,
      medianScore₂_eq_of_pos hβ _ (hΘ θ hθ), hS]
    have e1 := integral_add (μ := P) ((hint (θ.1 + β * θ.2)).sub (hint (θ.1 - β * θ.2)))
      (integrable_const (1 : ℝ))
    have e2 := integral_sub (hint (θ.1 + β * θ.2)) (hint (θ.1 - β * θ.2))
    simp only [Pi.sub_apply] at e1
    rw [e1, e2, integral_const, probReal_univ, one_smul]
  set ℓb : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ
  set ℓa : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ - β • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hℓb : ∀ θ : ℝ × ℝ, ℓb θ = θ.1 + β * θ.2 := fun θ => by simp [ℓb]
  have hℓa : ∀ θ : ℝ × ℝ, ℓa θ = θ.1 - β * θ.2 := fun θ => by simp [ℓa]
  have hSb : HasFDerivAt (S ∘ ℓb) ((-2 * fb) • ℓb) θ0 :=
    HasDerivAt.comp_hasFDerivAt θ0 (by rw [hℓb]; exact hasDerivAt_integral_sign_sub hdb)
      ℓb.hasFDerivAt
  have hSa : HasFDerivAt (S ∘ ℓa) ((-2 * fa) • ℓa) θ0 :=
    HasDerivAt.comp_hasFDerivAt θ0 (by rw [hℓa]; exact hasDerivAt_integral_sign_sub hda)
      ℓa.hasFDerivAt
  have hS0 : HasFDerivAt (S ∘ ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((-2 * f0) • ContinuousLinearMap.fst ℝ ℝ ℝ) θ0 :=
    HasDerivAt.comp_hasFDerivAt θ0 (hasDerivAt_integral_sign_sub hd0)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  refine hasFDerivWithinAt_lInf_of_forall (L := ![(-2 * f0) • ContinuousLinearMap.fst ℝ ℝ ℝ,
    (-2 * fb) • ℓb - (-2 * fa) • ℓa]) (fun v h => rfl) fun i => ?_
  fin_cases i
  · refine hS0.hasFDerivWithinAt.congr (fun θ hθ => ?_) ?_
    · simp [hΨ0 θ hθ]
    · simp [hΨ0 θ0 hθ0]
  · refine ((hSb.sub hSa).add_const 1).hasFDerivWithinAt.congr (fun θ hθ => ?_) ?_
    · simp only [Fin.mk_one]
      rw [hΨ1 θ hθ]
      simp only [Pi.sub_apply, Function.comp_apply, hℓb, hℓa]
    · simp only [Fin.mk_one]
      rw [hΨ1 θ0 hθ0]
      simp only [Pi.sub_apply, Function.comp_apply, hℓb, hℓa]

end MedianDeriv

/-! ### Example 3.3.9: asymptotic linearity and weak limit -/

section MedianNormality

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **Example 3.3.9: the median and the median deviation** (pp. 421–422), the representation
(3.3.6) `√nΨ̇(θ̂ₙ − θ₀) = −𝔾ₙψ_{θ₀} + o_{P*}(1)`. Let `X₀, X₁, …` be i.i.d. real with law `P`,
`β > 0`, `ψ_{μ,σ} = (sign((x − μ)/σ), sign(|(x − μ)/σ| − β))` (`medianPsi`, Mathlib's
`sign 0 = 0`), `Θ ⊆ ℝ × (0, ∞)` and `θ₀ = (μ₀, σ₀) ∈ Θ` a zero of `Ψ(θ) = Pψ_θ` (`μ₀` is a
median of `P` and `βσ₀` a median of `|X − μ₀|`). Suppose the distribution function `F` of `P`
has derivatives `f(μ₀) ≠ 0`, `f(a₀)`, `f(b₀)` at `μ₀`, `a₀ = μ₀ − βσ₀`, `b₀ = μ₀ + βσ₀` with
`f(a₀) + f(b₀) ≠ 0`, that `θ̂ₙ ∈ Θ` is consistent and `√nℙₙψ_{θ̂ₙ} → 0` in outer probability
(the near-zero condition of Theorem 3.3.1). Then, with `Ψ̇ = medianDeriv β f(μ₀) f(a₀) f(b₀)`,
`√nΨ̇(θ̂ₙ − θ₀) + 𝔾ₙψ_{θ₀} → 0` in outer probability.

The book states only the Donsker property and leaves the remaining conditions of Theorem 3.3.1
to the reader; the differentiability conditions here are the natural ones
(`hasFDerivWithinAt_integral_medianPsi`, `medianDeriv_injective`). The book form
`√n(θ̂ₙ − θ₀) = −Ψ̇⁻¹𝔾ₙψ_{θ₀} + o_{P*}(1)` is `tendsto_measure_sub_median`, and the normal limit
is `weakConv_median`. -/
theorem tendsto_measure_linearization_median [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {β : ℝ} (hβ : 0 < β) {Θ : Set (ℝ × ℝ)}
    (hΘ : ∀ θ ∈ Θ, 0 < θ.2) {θ0 : ℝ × ℝ} (hθ0 : θ0 ∈ Θ) {f0 fa fb : ℝ}
    (hd0 : HasDerivAt (cdf (μ.map (X 0))) f0 θ0.1)
    (hda : HasDerivAt (cdf (μ.map (X 0))) fa (θ0.1 - β * θ0.2))
    (hdb : HasDerivAt (cdf (μ.map (X 0))) fb (θ0.1 + β * θ0.2)) (hf0 : f0 ≠ 0)
    (hfab : fa + fb ≠ 0) {Ψn : ℕ → Ω → ℝ × ℝ → LInf (Fin 2)} {Ψ : ℝ × ℝ → LInf (Fin 2)}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, medianPsi β θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, medianPsi β θ h x ∂(μ.map (X 0))) (hzero : Ψ θ0 = 0)
    {θh : ℕ → Ω → ℝ × ℝ} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
      ‖Real.sqrt n • medianDeriv β f0 fa fb (θh n ω - θ0) +
        Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)‖}) atTop (𝓝 0) := by
  have hr : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt n :=
    (eventually_gt_atTop 0).mono fun n hn => Real.sqrt_pos.2 (by exact_mod_cast hn)
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have hint : ∀ θ h, Integrable (medianPsi β θ h) (μ.map (X 0)) := fun θ h =>
    Integrable.of_bound (measurable_medianPsi β θ h).aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_medianPsi_le β θ h z)
  have hmem : ∀ h, MemLp (medianPsi β θ0 h) 2 (μ.map (X 0)) := fun h =>
    MemLp.of_bound (measurable_medianPsi β θ0 h).aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_medianPsi_le β θ0 h z)
  have hstoch := stochastic_condition_iid hint hΨn hΨ
    (tendsto_measure_empProc_medianPsi_sub hX hind hid hβ hΘ hθ0
      (measure_singleton_eq_zero_of_hasDerivAt hd0) (measure_singleton_eq_zero_of_hasDerivAt hda)
      (measure_singleton_eq_zero_of_hasDerivAt hdb) hθ hcons)
  have hZbdd := exists_eventually_measure_lt_norm_le_of_memLp hX hind hid
    (fun h => measurable_medianPsi β θ0 h) hmem
    (Z := fun (n : ℕ) ω => Real.sqrt n • (Ψn n ω θ0 - Ψ θ0))
    (fun n ω h => sqrt_smul_sub_apply hΨn hΨ n ω θ0 h)
  obtain ⟨G, hG⟩ := exists_continuousLinearMap_leftInverse
    (medianDeriv_injective hβ.ne' hf0 hfab)
  exact tendsto_measure_linearization (Ω := fun _ => Ω) (μ := fun _ => μ) (Ψn := Ψn) hr hθ
    hstoch hZbdd (hasFDerivWithinAt_integral_medianPsi hβ hΘ hθ0 hd0 hda hdb hΨ)
    (exists_pos_mul_norm_le_of_leftInverse G hG) hzero hnear hcons

/-- **Example 3.3.9, the book's form of (3.3.6)**: `√n(θ̂ₙ − θ₀) = −Ψ̇⁻¹𝔾ₙψ_{θ₀} + o_{P*}(1)` for
every continuous linear left inverse `Ψ̇⁻¹` of `Ψ̇` (one exists,
`exists_continuousLinearMap_leftInverse` with `medianDeriv_injective`). -/
theorem tendsto_measure_sub_median [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {β : ℝ} (hβ : 0 < β) {Θ : Set (ℝ × ℝ)}
    (hΘ : ∀ θ ∈ Θ, 0 < θ.2) {θ0 : ℝ × ℝ} (hθ0 : θ0 ∈ Θ) {f0 fa fb : ℝ}
    (hd0 : HasDerivAt (cdf (μ.map (X 0))) f0 θ0.1)
    (hda : HasDerivAt (cdf (μ.map (X 0))) fa (θ0.1 - β * θ0.2))
    (hdb : HasDerivAt (cdf (μ.map (X 0))) fb (θ0.1 + β * θ0.2)) (hf0 : f0 ≠ 0)
    (hfab : fa + fb ≠ 0) {Ψn : ℕ → Ω → ℝ × ℝ → LInf (Fin 2)} {Ψ : ℝ × ℝ → LInf (Fin 2)}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, medianPsi β θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, medianPsi β θ h x ∂(μ.map (X 0))) (hzero : Ψ θ0 = 0)
    (G : LInf (Fin 2) →L[ℝ] ℝ × ℝ) (hG : ∀ v, G (medianDeriv β f0 fa fb v) = v)
    {θh : ℕ → Ω → ℝ × ℝ} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • (θh n ω - θ0) -
      G (-(Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)))‖}) atTop (𝓝 0) :=
  tendsto_measure_sub_leftInverse (Ω := fun _ => Ω) (μ := fun _ => μ)
    (Z := fun (n : ℕ) ω => Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)) G.lipschitzWith hG
    (tendsto_measure_linearization_median hX hind hid hβ hΘ hθ0 hd0 hda hdb hf0 hfab hΨn hΨ
      hzero hθ hcons hnear)

/-- **Example 3.3.9, weak limit given the central limit theorem**: if `𝔾ₙψ_{θ₀} ⇝ Z` in
`ℓ^∞(Fin 2) = ℝ²` (the
bivariate central limit theorem, here a hypothesis), then `√n(θ̂ₙ − θ₀) ⇝ −Ψ̇⁻¹Z` under the
hypotheses of `tendsto_measure_linearization_median`, for every continuous left inverse `G` of
`Ψ̇`. -/
theorem weakConv_median [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {β : ℝ} (hβ : 0 < β) {Θ : Set (ℝ × ℝ)}
    (hΘ : ∀ θ ∈ Θ, 0 < θ.2) {θ0 : ℝ × ℝ} (hθ0 : θ0 ∈ Θ) {f0 fa fb : ℝ}
    (hd0 : HasDerivAt (cdf (μ.map (X 0))) f0 θ0.1)
    (hda : HasDerivAt (cdf (μ.map (X 0))) fa (θ0.1 - β * θ0.2))
    (hdb : HasDerivAt (cdf (μ.map (X 0))) fb (θ0.1 + β * θ0.2))
    {Ψn : ℕ → Ω → ℝ × ℝ → LInf (Fin 2)} {Ψ : ℝ × ℝ → LInf (Fin 2)}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, medianPsi β θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, medianPsi β θ h x ∂(μ.map (X 0))) (hzero : Ψ θ0 = 0)
    {G : LInf (Fin 2) → ℝ × ℝ} (hG : Continuous G)
    (hGinv : ∀ v, G (medianDeriv β f0 fa fb v) = v)
    {θh : ℕ → Ω → ℝ × ℝ} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0))
    {LZ : Measure (LInf (Fin 2))}
    (hZ : WeakConv (fun _ : ℕ => μ) (fun (n : ℕ) ω => Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)) atTop
      LZ) :
    WeakConv (fun _ : ℕ => μ) (fun (n : ℕ) ω => Real.sqrt n • (θh n ω - θ0)) atTop
      (LZ.map fun z => G (-z)) := by
  have hr : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt n :=
    (eventually_gt_atTop 0).mono fun n hn => Real.sqrt_pos.2 (by exact_mod_cast hn)
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have hint : ∀ θ h, Integrable (medianPsi β θ h) (μ.map (X 0)) := fun θ h =>
    Integrable.of_bound (measurable_medianPsi β θ h).aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_medianPsi_le β θ h z)
  exact weakConv_of_hasFDerivWithinAt (Ω := fun _ => Ω) (μ := fun _ => μ) (Ψn := Ψn) hr hθ
    (stochastic_condition_iid hint hΨn hΨ
      (tendsto_measure_empProc_medianPsi_sub hX hind hid hβ hΘ hθ0
        (measure_singleton_eq_zero_of_hasDerivAt hd0)
        (measure_singleton_eq_zero_of_hasDerivAt hda)
        (measure_singleton_eq_zero_of_hasDerivAt hdb) hθ hcons))
    hZ (hasFDerivWithinAt_integral_medianPsi hβ hΘ hθ0 hd0 hda hdb hΨ) hG hGinv hzero hnear
    hcons

end MedianNormality

/-! ### Non-vacuity -/

section MedianExamples

/-- `Pψ_{μ,σ,1} = Psign(· − μ)` for `σ > 0`. -/
theorem integral_medianPsi_zero (P : Measure ℝ) (β : ℝ) {θ : ℝ × ℝ} (hσ : 0 < θ.2) :
    ∫ x, medianPsi β θ 0 x ∂P = ∫ z, Real.sign (z - θ.1) ∂P := by
  simp only [medianPsi, Matrix.cons_val_zero, medianScore₁_eq_of_pos _ hσ]

/-- `Pψ_{μ,σ,2} = Psign(· − (μ + βσ)) − Psign(· − (μ − βσ)) + 1` for `β, σ > 0`. -/
theorem integral_medianPsi_one (P : Measure ℝ) [IsProbabilityMeasure P] {β : ℝ} (hβ : 0 < β)
    {θ : ℝ × ℝ} (hσ : 0 < θ.2) :
    ∫ x, medianPsi β θ 1 x ∂P = ∫ z, Real.sign (z - (θ.1 + β * θ.2)) ∂P -
      ∫ z, Real.sign (z - (θ.1 - β * θ.2)) ∂P + 1 := by
  have hint : ∀ t, Integrable (fun z => Real.sign (z - t)) P := fun t =>
    Integrable.of_bound ((monotone_real_sign.measurable).comp
      (measurable_id.sub_const t)).aestronglyMeasurable 1 (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        rcases Real.sign_apply_eq (z - t) with h | h | h <;> rw [h] <;> norm_num)
  simp only [medianPsi, Matrix.cons_val_one, Matrix.cons_val_zero,
    medianScore₂_eq_of_pos hβ _ hσ]
  have e1 := integral_add (μ := P) ((hint (θ.1 + β * θ.2)).sub (hint (θ.1 - β * θ.2)))
    (integrable_const (1 : ℝ))
  have e2 := integral_sub (hint (θ.1 + β * θ.2)) (hint (θ.1 - β * θ.2))
  simp only [Pi.sub_apply] at e1
  rw [e1, e2, integral_const, probReal_univ, one_smul]

/-- The uniform law on `[0, 1]` is a probability measure. -/
theorem isProbabilityMeasure_restrict_unitIcc :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

attribute [local instance] isProbabilityMeasure_restrict_unitIcc

/-- The uniform law on `[0, 1]` has `F(t) = t` and `F(t−) = t` near every `t ∈ (0, 1)`. -/
theorem uniform_measureReal_Iic {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iic t) = t := by
  have hset : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans ht.2⟩⟩
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith [ht.1, ht.2]), sub_zero]

theorem uniform_measureReal_Iio {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iio t) = t := by
  have hset : Iio t ∩ Icc (0 : ℝ) 1 = Ico 0 t := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.le.trans ht.2⟩⟩
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iio, hset, Real.volume_Ico,
    ENNReal.toReal_ofReal (by linarith [ht.1, ht.2]), sub_zero]

theorem hasDerivAt_cdf_uniform {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (cdf (volume.restrict (Icc (0 : ℝ) 1))) 1 t := by
  refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [cdf_eq_real, uniform_measureReal_Iic ⟨hs.1.le, hs.2.le⟩, id]

theorem integral_sign_sub_uniform {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ z, Real.sign (z - t) ∂(volume.restrict (Icc (0 : ℝ) 1)) = 1 - 2 * t := by
  rw [integral_sign_sub_eq, cdf_eq_real, uniform_measureReal_Iic ht, uniform_measureReal_Iio ht]
  ring

/-- **Example 3.3.9 is not vacuous in its analytic hypotheses**: for the uniform law on `[0, 1]`,
`β = 1` and `θ₀ = (1/2, 1/4)` (median `1/2`, median absolute deviation `1/4`), the distribution
function has derivative `1` at `μ₀ = 1/2`, `a₀ = 1/4` and `b₀ = 3/4`, so `Ψ̇` is nonsingular, and
`Pψ_{θ₀} = 0`. (That the sample median and median absolute deviation are consistent near-zeros
of `ℙₙψ` is `tendsto_measure_sampleMedianMAD_sub` and
`tendsto_measure_sqrt_smul_medianPsi_sampleMedianMAD`.) -/
example :
    HasDerivAt (cdf (volume.restrict (Icc (0 : ℝ) 1))) 1 ((1 / 2, 1 / 4) : ℝ × ℝ).1 ∧
    HasDerivAt (cdf (volume.restrict (Icc (0 : ℝ) 1))) 1
      (((1 / 2, 1 / 4) : ℝ × ℝ).1 - 1 * ((1 / 2, 1 / 4) : ℝ × ℝ).2) ∧
    HasDerivAt (cdf (volume.restrict (Icc (0 : ℝ) 1))) 1
      (((1 / 2, 1 / 4) : ℝ × ℝ).1 + 1 * ((1 / 2, 1 / 4) : ℝ × ℝ).2) ∧
    Function.Injective (medianDeriv 1 1 1 1) ∧
    ∀ h, ∫ x, medianPsi 1 (1 / 2, 1 / 4) h x ∂(volume.restrict (Icc (0 : ℝ) 1)) = 0 := by
  refine ⟨hasDerivAt_cdf_uniform ⟨by norm_num, by norm_num⟩,
    hasDerivAt_cdf_uniform ⟨by norm_num, by norm_num⟩,
    hasDerivAt_cdf_uniform ⟨by norm_num, by norm_num⟩,
    medianDeriv_injective one_ne_zero one_ne_zero (by norm_num), fun h => ?_⟩
  fin_cases h
  · show ∫ x, medianPsi 1 (1 / 2, 1 / 4) 0 x ∂(volume.restrict (Icc (0 : ℝ) 1)) = 0
    rw [integral_medianPsi_zero _ _ (by norm_num), integral_sign_sub_uniform ⟨by norm_num,
      by norm_num⟩]
    norm_num
  · show ∫ x, medianPsi 1 (1 / 2, 1 / 4) 1 x ∂(volume.restrict (Icc (0 : ℝ) 1)) = 0
    rw [integral_medianPsi_one _ one_pos (by norm_num), integral_sign_sub_uniform
      ⟨by norm_num, by norm_num⟩, integral_sign_sub_uniform ⟨by norm_num, by norm_num⟩]
    norm_num

end MedianExamples

end ZEstimator

end EmpiricalProcess
