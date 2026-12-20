/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LANDQM

/-!
# Quadratic-mean-differentiable paths: local asymptotic normality, contiguity and the joint
limit of a statistic and the likelihood ratio

A one-dimensional model `t ↦ Pₜ` through `P` is differentiable in quadratic mean at `0` with
score `g` if

  `∫ [t⁻¹ (dPₜ^{1/2} − dP^{1/2}) − ½ g dP^{1/2}]² → 0` as `t → 0`, `t ≠ 0`

(van der Vaart (1998), *Asymptotic Statistics*, (7.1), p. 93; Fang and Santos (2019),
*Rev. Econ. Stud.* 86, display (29), p. 393). Along `t = c/√n` this is the sequence form
(3.11.10) of van der Vaart and Wellner (2023), p. 554, with `h = c g`, so that Lemma 3.11.11
(proved in the library as `lanExpansion_of_differentiableInQuadraticMean`) and the mutual
contiguity `Pₙⁿ ◁▷ Pⁿ` apply to the local laws `P_{c/√n}ⁿ`. This file states these facts for
paths, with the likelihood ratio of the product laws, and derives the joint weak convergence of
an arbitrary statistic and the likelihood ratio from the joint convergence of the statistic and
the score sum (Slutsky's lemma).

## Main results

* `DifferentiableInQuadraticMeanPath`: the path condition, with square-root densities taken with
  respect to `P + Pₜ` and the integral a lower Lebesgue integral (as in
  `DifferentiableInQuadraticMean`).
* `DifferentiableInQuadraticMeanPath.differentiableInQuadraticMean`: along `t = c/√n` the path
  satisfies (3.11.10) with `h = c g`; `differentiableInQuadraticMean_of_ne_zero` is the case
  `c ≠ 0`, without `P₀ = P`.
* `exists_differentiableInQuadraticMeanPath_not_memLp_bot`: measurability of the score cannot be
  dropped.
* `DifferentiableInQuadraticMeanPath.memLp_two`, `.integral_eq_zero`: `Pg² < ∞` and `Pg = 0`
  (van der Vaart (1998), Theorem 7.2).
* `DifferentiableInQuadraticMeanPath.tendsto_measure_logLikelihoodRatio`: **local asymptotic
  normality** (van der Vaart (1998), Theorem 7.2, p. 94):
  `log dP_{c/√n}ⁿ/dPⁿ = c 𝔾ₙ g − ½ c² Pg² + o_P(1)` under `Pⁿ`, with `log 0 = −∞` excluded.
* `DifferentiableInQuadraticMeanPath.mutuallyContiguous`: `P_{c/√n}ⁿ ◁▷ Pⁿ` (van der Vaart
  (1998), Example 6.5, p. 89).
* `weakConv_pi_empProc_gaussianReal`: the central limit theorem `𝔾ₙ g ⇝ N(0, Var_P g)` on
  `(𝒳ⁿ, Pⁿ)` (Mathlib's `tendstoInDistribution_inv_sqrt_mul_sum_sub`).
* `DifferentiableInQuadraticMeanPath.weakConv_prod_likelihoodRatio`: if
  `(Xₙ, 𝔾ₙ g) ⇝ N` in `D × ℝ` under `Pⁿ` for a statistic `Xₙ` with values in a metric space `D`,
  then `(Xₙ, dP_{c/√n}ⁿ/dPⁿ) ⇝ (X, exp(c Z − ½ c² Pg²))`, `(X, Z) ∼ N`, under `Pⁿ` (the joint
  step in van der Vaart and Wellner (2023), p. 554, after Lemma 3.11.11, without a Gaussian
  limit; Le Cam's third lemma, van der Vaart (1998), Example 6.7, then applies).
* `DifferentiableInQuadraticMeanPath.map_snd_eq`, `.variance_snd_eq`: in that situation the
  second marginal of `N` is `N(0, Pg²)`.
* `lintegral_dqmPath_withDensity`, `differentiableInQuadraticMeanPath_withDensity_iff`: for
  `Pₜ = pₜ · P` the path condition is `∫ [t⁻¹(√pₜ − 1) − g/2]² dP → 0`.

## Generality and deviations

* No domination `Pₜ ≪ P` and no moment condition on `g` is assumed; `g ∈ L₂(P)` and `Pg = 0`
  are derived. Measurability of `g` is assumed, as in
  `lanExpansion_of_differentiableInQuadraticMean`; it cannot be dropped, also for paths
  (`exists_differentiableInQuadraticMeanPath_not_memLp_bot`: the constant path `Pₜ = δ_true`
  on `Bool` with the trivial σ-algebra).
* `P₀ = P` (`hP0`) is assumed only by the results stated for an arbitrary local parameter `c`
  (the sequence form, local asymptotic normality, contiguity and the joint limit), where it is
  needed for `c = 0`. `memLp_two`, `integral_eq_zero`, `map_snd_eq` and `variance_snd_eq` do not
  assume it, and `differentiableInQuadraticMean_of_ne_zero` gives the sequence form for `c ≠ 0`
  without it.
* The joint convergence of the statistic and the score sum is a hypothesis: for a general
  statistic (for example an asymptotically linear estimator with values in a Banach space) it
  is a joint central limit theorem in `D × ℝ`, which needs conditions on the influence function
  beyond square integrability when `D` is infinite-dimensional.
* Non-vacuity examples (the normal location model `N(t, 1)`) are in
  `EmpiricalProcess.Literature.FangSantosQMD`, which uses the Gaussian location experiment
  defined in `EmpiricalProcess.Literature.FangSantosContiguity`.

## Not formalized

* Differentiability in quadratic mean of multi-parameter models and of general smooth parametric
  families (van der Vaart (1998), Lemma 7.6); only the condition along one direction is used.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

section Path

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Differentiability in quadratic mean of a path** `t ↦ Pₜ` at `0` with score `g`
(van der Vaart (1998), (7.1); Fang and Santos (2019), display (29)):
`∫ [t⁻¹ (dPₜ^{1/2} − dP^{1/2}) − ½ g dP^{1/2}]² → 0` as `t → 0`, `t ≠ 0`. The square-root
densities are taken with respect to `P + Pₜ` (the library's choice of dominating measure), and
the integral is a lower Lebesgue integral. The base point is `P`; the path's value at `0` is not
used. -/
def DifferentiableInQuadraticMeanPath (P : Measure 𝒳) (Pt : ℝ → Measure 𝒳) (g : 𝒳 → ℝ) :
    Prop :=
  Tendsto (fun t : ℝ => ∫⁻ x, ENNReal.ofReal (((Real.sqrt ((Pt t).rnDeriv (P + Pt t) x).toReal -
      Real.sqrt (P.rnDeriv (P + Pt t) x).toReal) / t -
      g x / 2 * Real.sqrt (P.rnDeriv (P + Pt t) x).toReal) ^ 2) ∂(P + Pt t)) (𝓝[≠] 0) (𝓝 0)

/-- `c/√n → 0` through nonzero values when `c ≠ 0`. -/
theorem tendsto_div_sqrt_natCast_nhdsNE {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun n : ℕ => c / Real.sqrt n) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact mem_compl_singleton_iff.2
    (div_ne_zero hc (Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)))

/-- **The path condition along `t = c/√n`, `c ≠ 0`**: if `t ↦ Pₜ` is differentiable in
quadratic mean at `0` with score `g`, then `Pₙ = P_{c/√n}` satisfies (3.11.10) of van der Vaart
and Wellner (2023), p. 554, with `h = c g`. -/
theorem DifferentiableInQuadraticMeanPath.differentiableInQuadraticMean_of_ne_zero
    {P : Measure 𝒳} {Pt : ℝ → Measure 𝒳} {g : 𝒳 → ℝ}
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) {c : ℝ} (hc : c ≠ 0) :
    DifferentiableInQuadraticMean P (fun n => Pt (c / Real.sqrt n)) fun x => c * g x := by
  unfold DifferentiableInQuadraticMean
  · have hlim := ENNReal.Tendsto.const_mul (hpath.comp (tendsto_div_sqrt_natCast_nhdsNE hc))
      (Or.inr (ENNReal.ofReal_ne_top (r := c ^ 2)))
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    simp only [Function.comp_apply]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg c)]
    congr 1
    field_simp

/-- **The path condition along `t = c/√n`**: if `t ↦ Pₜ` is differentiable in quadratic mean at
`0` with score `g` and `P₀ = P`, then `Pₙ = P_{c/√n}` satisfies (3.11.10) of van der Vaart and
Wellner (2023), p. 554, with `h = c g`, for every `c`. `P₀ = P` is used only for `c = 0`
(`differentiableInQuadraticMean_of_ne_zero`). -/
theorem DifferentiableInQuadraticMeanPath.differentiableInQuadraticMean {P : Measure 𝒳}
    {Pt : ℝ → Measure 𝒳} {g : 𝒳 → ℝ} (hpath : DifferentiableInQuadraticMeanPath P Pt g)
    (hP0 : Pt 0 = P) (c : ℝ) :
    DifferentiableInQuadraticMean P (fun n => Pt (c / Real.sqrt n)) fun x => c * g x := by
  rcases eq_or_ne c 0 with rfl | hc
  · unfold DifferentiableInQuadraticMean
    simp [hP0]
  · exact hpath.differentiableInQuadraticMean_of_ne_zero hc

/-- **Measurability of the score cannot be dropped for paths**: on `Bool` with the trivial
σ-algebra, the constant path `Pₜ = δ_true` is differentiable in quadratic mean (in the library's
lower-Lebesgue-integral form) with the non-measurable score `1_{true}`, which is not in
`L₂(δ_true)`. Derived from `exists_differentiableInQuadraticMean_not_memLp_bot`. -/
theorem exists_differentiableInQuadraticMeanPath_not_memLp_bot :
    ∃ (P : @Measure Bool ⊥) (g : Bool → ℝ), @IsProbabilityMeasure Bool ⊥ P ∧
      @DifferentiableInQuadraticMeanPath Bool ⊥ P (fun _ => P) g ∧
        ¬ @MemLp Bool ℝ ⊥ _ _ g 2 P := by
  let _ : MeasurableSpace Bool := ⊥
  obtain ⟨P, h, hP, hdqm, hnot⟩ := exists_differentiableInQuadraticMean_not_memLp_bot
  refine ⟨P, h, hP, ?_, hnot⟩
  unfold DifferentiableInQuadraticMean at hdqm
  unfold DifferentiableInQuadraticMeanPath
  simp only [sub_self, mul_zero, zero_div, zero_sub] at hdqm ⊢
  have h0 := tendsto_const_nhds_iff.1 hdqm
  rw [h0]
  exact tendsto_const_nhds

/-- **The path condition for a path with densities**: if `P` is finite and `Q = p · P`, the
integral in `DifferentiableInQuadraticMeanPath` at `t` equals `∫ [t⁻¹(√p − 1) − g/2]² dP`. -/
theorem lintegral_dqmPath_withDensity {P Q : Measure 𝒳} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {p : 𝒳 → ℝ} (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hQ : Q = P.withDensity fun x => ENNReal.ofReal (p x)) {g : 𝒳 → ℝ} (hgm : Measurable g)
    (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (((Real.sqrt (Q.rnDeriv (P + Q) x).toReal -
      Real.sqrt (P.rnDeriv (P + Q) x).toReal) / t -
      g x / 2 * Real.sqrt (P.rnDeriv (P + Q) x).toReal) ^ 2) ∂(P + Q) =
    ∫⁻ x, ENNReal.ofReal (((Real.sqrt (p x) - 1) / t - g x / 2) ^ 2) ∂P := by
  have ha : Q.rnDeriv (P + Q) =ᵐ[P + Q] fun x => ENNReal.ofReal (p x) * P.rnDeriv (P + Q) x := by
    have := Measure.rnDeriv_withDensity_left (μ := P) (ν := P + Q)
      (f := fun x => ENNReal.ofReal (p x)) (ENNReal.measurable_ofReal.comp hpm).aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
    rwa [← hQ] at this
  have hb : ∀ᵐ x ∂(P + Q), P.rnDeriv (P + Q) x < ∞ := Measure.rnDeriv_lt_top P (P + Q)
  have hac : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hFm : Measurable fun x => ENNReal.ofReal (((Real.sqrt (p x) - 1) / t - g x / 2) ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((((hpm.sqrt.sub_const 1).div_const t).sub (hgm.div_const 2)).pow_const 2)
  rw [← lintegral_rnDeriv_mul hac hFm.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ha, hb] with x hax hbx
  rw [hax, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp0 x), Real.sqrt_mul (hp0 x)]
  have hsq : Real.sqrt (P.rnDeriv (P + Q) x).toReal ^ 2 = (P.rnDeriv (P + Q) x).toReal :=
    Real.sq_sqrt ENNReal.toReal_nonneg
  calc ENNReal.ofReal (((Real.sqrt (p x) * Real.sqrt (P.rnDeriv (P + Q) x).toReal -
        Real.sqrt (P.rnDeriv (P + Q) x).toReal) / t -
        g x / 2 * Real.sqrt (P.rnDeriv (P + Q) x).toReal) ^ 2)
      = ENNReal.ofReal ((P.rnDeriv (P + Q) x).toReal *
          ((Real.sqrt (p x) - 1) / t - g x / 2) ^ 2) := by
        congr 1
        set b := Real.sqrt (P.rnDeriv (P + Q) x).toReal
        rw [← hsq]; ring
    _ = _ := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hbx.ne]

/-- **Differentiability in quadratic mean of a path with densities**: if `P` and every `Pₜ` are
finite and `Pₜ = pₜ · P` with measurable `pₜ ≥ 0`, the path is differentiable in quadratic mean
with score `g` iff `∫ [t⁻¹(√pₜ − 1) − g/2]² dP → 0` as `t → 0`, `t ≠ 0`. -/
theorem differentiableInQuadraticMeanPath_withDensity_iff {P : Measure 𝒳} [IsFiniteMeasure P]
    {Pt : ℝ → Measure 𝒳} [∀ t, IsFiniteMeasure (Pt t)] {p : ℝ → 𝒳 → ℝ}
    (hpm : ∀ t, Measurable (p t)) (hp0 : ∀ t x, 0 ≤ p t x)
    (hPt : ∀ t, Pt t = P.withDensity fun x => ENNReal.ofReal (p t x)) {g : 𝒳 → ℝ}
    (hgm : Measurable g) :
    DifferentiableInQuadraticMeanPath P Pt g ↔
      Tendsto (fun t : ℝ => ∫⁻ x, ENNReal.ofReal (((Real.sqrt (p t x) - 1) / t - g x / 2) ^ 2) ∂P)
        (𝓝[≠] 0) (𝓝 0) :=
  Iff.of_eq (congrArg (Tendsto · (𝓝[≠] 0) (𝓝 0)) (funext fun t =>
    lintegral_dqmPath_withDensity (hpm t) (hp0 t) (hPt t) hgm t))

end Path

section LAN

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pt : ℝ → Measure 𝒳} [∀ t, IsProbabilityMeasure (Pt t)] {g : 𝒳 → ℝ}

/-- Under differentiability in quadratic mean of a path, the score is square integrable
(van der Vaart (1998), Theorem 7.2). -/
theorem DifferentiableInQuadraticMeanPath.memLp_two (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) : MemLp g 2 P := by
  have h := hpath.differentiableInQuadraticMean_of_ne_zero one_ne_zero
  simp only [one_mul] at h
  exact memLp_two_of_differentiableInQuadraticMean hgm h

/-- Under differentiability in quadratic mean of a path, the score is centred
(van der Vaart (1998), Theorem 7.2). -/
theorem DifferentiableInQuadraticMeanPath.integral_eq_zero (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) : ∫ x, g x ∂P = 0 := by
  have h := hpath.differentiableInQuadraticMean_of_ne_zero one_ne_zero
  simp only [one_mul] at h
  exact integral_eq_zero_of_differentiableInQuadraticMean hgm h

/-- **Local asymptotic normality along a path differentiable in quadratic mean**
(van der Vaart (1998), Theorem 7.2, p. 94; van der Vaart and Wellner (2023), Lemma 3.11.11,
p. 554). For every local parameter `c` and `ε > 0`, under `Pⁿ` the event that the likelihood
ratio `Lₙ = dP_{c/√n}ⁿ/dPⁿ` is positive and
`|log Lₙ − (c 𝔾ₙ g − ½ c² Pg²)| ≤ ε` has probability tending to one. -/
theorem DifferentiableInQuadraticMeanPath.tendsto_measure_logLikelihoodRatio
    (hgm : Measurable g) (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P)
    (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P) {y | ¬(0 < likelihoodRatio
      (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n)) (Measure.pi fun _ : Fin n => P) y ∧
      |Real.log (likelihoodRatio (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
        (Measure.pi fun _ : Fin n => P) y) -
        (c * empProc P g y - c ^ 2 / 2 * ∫ x, g x ^ 2 ∂P)| ≤ ε)}) atTop (𝓝 0) := by
  have hg0 := hpath.integral_eq_zero hgm
  have hdqm := hpath.differentiableInQuadraticMean hP0 c
  have hrem := tendsto_pi_lanRemainderSmall_compl_of_dqm (hgm.const_mul c) hdqm hε
  have hbad : ∀ n : ℕ, (Measure.pi fun _ : Fin n => P) {y | likelihoodRatio
      (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n)) (Measure.pi fun _ : Fin n => P) y ≠
      ∏ i, likelihoodRatio (Pt (c / Real.sqrt n)) P (y i)} = 0 := fun n =>
    ae_iff.1 (likelihoodRatio_pi_ae P (Pt (c / Real.sqrt n)) (Fin n))
  have hsq : ∫ x, (c * g x) ^ 2 ∂P = c ^ 2 * ∫ x, g x ^ 2 ∂P := by
    simp_rw [mul_pow]; exact integral_const_mul _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem
    (fun _ => zero_le) fun n => ?_
  have hsub : {y : Fin n → 𝒳 | ¬(0 < likelihoodRatio
      (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n)) (Measure.pi fun _ : Fin n => P) y ∧
      |Real.log (likelihoodRatio (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
        (Measure.pi fun _ : Fin n => P) y) -
        (c * empProc P g y - c ^ 2 / 2 * ∫ x, g x ^ 2 ∂P)| ≤ ε)} ⊆
      (lanRemainderSmall P (fun n => Pt (c / Real.sqrt n)) (fun x => c * g x) n ε)ᶜ ∪
        {y | likelihoodRatio (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
          (Measure.pi fun _ : Fin n => P) y ≠
          ∏ i, likelihoodRatio (Pt (c / Real.sqrt n)) P (y i)} := by
    intro y hy
    by_contra hc
    simp only [mem_union, not_or, mem_compl_iff, not_not, mem_ofPred_eq, not_ne_iff] at hc
    simp only [mem_ofPred_eq] at hy
    obtain ⟨hrs, hLR⟩ := hc
    obtain ⟨hpos, hle⟩ := hrs
    refine hy ⟨by rw [hLR]; exact Finset.prod_pos fun i _ => hpos i, ?_⟩
    rw [hLR, Real.log_prod fun i _ => (hpos i).ne', empProc, hg0]
    convert hle using 2
    rw [hsq, ← Finset.mul_sum]
    simp only [sub_zero]
    ring
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [hbad, add_zero]

/-- **Contiguity along a path differentiable in quadratic mean** (van der Vaart (1998),
Example 6.5, p. 89; Fang and Santos (2019), Supplementary Appendix, p. 10):
`P_{c/√n}ⁿ ◁▷ Pⁿ` for every `c`. -/
theorem DifferentiableInQuadraticMeanPath.mutuallyContiguous (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P) (c : ℝ) :
    MutuallyContiguous (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
      (fun n => Measure.pi fun _ : Fin n => P) atTop :=
  mutuallyContiguous_of_differentiableInQuadraticMean (hgm.const_mul c)
    (hpath.differentiableInQuadraticMean hP0 c)

/-- The local laws `P_{c/√n}ⁿ` along a path differentiable in quadratic mean are contiguous with
respect to `Pⁿ`. -/
theorem DifferentiableInQuadraticMeanPath.contiguous (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P) (c : ℝ) :
    Contiguous (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
      (fun n => Measure.pi fun _ : Fin n => P) atTop :=
  (hpath.mutuallyContiguous hgm hP0 c).2

end LAN

section CLT

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **The central limit theorem for `𝔾ₙ g` on `(𝒳ⁿ, Pⁿ)`**: for measurable `g ∈ L₂(P)`,
`𝔾ₙ g = n^{-1/2} ∑ (g(Xᵢ) − Pg) ⇝ N(0, Var_P g)` (Mathlib's
`tendstoInDistribution_inv_sqrt_mul_sum_sub` on `(𝒳^∞, P^∞)`, transferred to `𝒳ⁿ` by
`weakConv_canonLaw_seqTake_iff`). -/
theorem weakConv_pi_empProc_gaussianReal {g : 𝒳 → ℝ} (hgm : Measurable g)
    (hg2 : MemLp g 2 P) :
    WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P) (fun _ y => empProc P g y) atTop
      (gaussianReal 0 (Var[g; P]).toNNReal) := by
  set Y : ℕ → (ℕ → 𝒳) → ℝ := fun k ω => g (ω k) with hY
  have hY2 : MemLp (Y 0) 2 (canonLaw P) := by
    have : MemLp g 2 ((canonLaw P).map (canonSample 0)) := by rw [map_canonSample]; exact hg2
    exact this.comp_of_map (measurable_canonSample 0).aemeasurable
  have hind : iIndepFun Y (canonLaw P) :=
    (iIndepFun_canonSample P).comp (fun _ => g) (fun _ => hgm)
  have hid : ∀ k, IdentDistrib (Y k) (Y 0) (canonLaw P) (canonLaw P) := fun k =>
    (identDistrib_canonSample P k).comp hgm
  have hvar : Var[Y 0; canonLaw P] = Var[g; P] := by
    have := variance_map (μ := canonLaw P) (Y := canonSample 0) hgm.aemeasurable
      (measurable_canonSample 0).aemeasurable
    rw [map_canonSample] at this
    exact this.symm
  have hint : (canonLaw P)[Y 0] = ∫ y, g y ∂P := by
    have := integral_map (μ := canonLaw P) (measurable_canonSample 0).aemeasurable
      hgm.aestronglyMeasurable
    rw [map_canonSample] at this
    exact this.symm
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (Y := id)
    (P' := gaussianReal 0 Var[Y 0; canonLaw P].toNNReal) HasLaw.id hY2 hind hid
  have hmeas : ∀ n : ℕ, Measurable fun ω : ℕ → 𝒳 =>
      (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * (canonLaw P)[Y 0]) := fun n =>
    ((Finset.measurable_sum _ fun k _ => hgm.comp (measurable_pi_apply k)).sub_const _).const_mul _
  have hw1 := (weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => canonLaw P) hmeas
    measurable_id).2 hclt
  rw [Measure.map_id, hvar, hint] at hw1
  have heq : ∀ n (ω : ℕ → 𝒳), empProc P g (seqTake n ω) =
      (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * ∫ y, g y ∂P) := by
    intro n ω
    rw [empProc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [seqTake, hY]
    rw [Fin.sum_univ_eq_sum_range (fun i => g (ω i)) n]
  refine (weakConv_canonLaw_seqTake_iff P (X := fun _ y => empProc P g y)).1 ?_
  simp only [heq]
  exact hw1

end CLT

section Joint

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pt : ℝ → Measure 𝒳} [∀ t, IsProbabilityMeasure (Pt t)] {g : 𝒳 → ℝ}
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]

/-- **Joint weak convergence of a statistic and the likelihood ratio along a path
differentiable in quadratic mean** (van der Vaart (1998), Example 6.7, p. 90, with a general
joint limit; Le Cam's third lemma then applies). If under `Pⁿ` the statistic `Xₙ` and the score
sum `𝔾ₙ g` converge jointly, `(Xₙ, 𝔾ₙ g) ⇝ N` in `D × ℝ`, then under `Pⁿ`
`(Xₙ, dP_{c/√n}ⁿ/dPⁿ) ⇝ (X, exp(c Z − ½ c² Pg²))` with `(X, Z) ∼ N`. The proof is the local
asymptotic normality expansion (`tendsto_measure_logLikelihoodRatio`) with Slutsky's lemma
(`WeakConv.of_distTendstoOuterProb`). No Gaussianity of `N` is assumed. -/
theorem DifferentiableInQuadraticMeanPath.weakConv_prod_likelihoodRatio (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P) (c : ℝ)
    {X : ∀ n, (Fin n → 𝒳) → D} {N : Measure (D × ℝ)} [IsProbabilityMeasure N]
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (X n y, empProc P g y)) atTop N) :
    WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (X n y, likelihoodRatio (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
        (Measure.pi fun _ : Fin n => P) y)) atTop
      (N.map fun p => (p.1, Real.exp (c * p.2 - c ^ 2 / 2 * ∫ x, g x ^ 2 ∂P))) := by
  have hlan := fun ε (hε : 0 < ε) => hpath.tendsto_measure_logLikelihoodRatio hgm hP0 c hε
  have hΦc : Continuous fun p : D × ℝ => (p.1, c * p.2 - c ^ 2 / 2 * ∫ x, g x ^ 2 ∂P) :=
    continuous_fst.prodMk ((continuous_const.mul continuous_snd).sub continuous_const)
  have : IsProbabilityMeasure
      (N.map fun p : D × ℝ => (p.1, c * p.2 - c ^ 2 / 2 * ∫ x, g x ^ 2 ∂P)) :=
    inferInstance
  have h2 := (hjoint.map hΦc).of_distTendstoOuterProb
    (Y := fun n y => (X n y, Real.log (likelihoodRatio
      (Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n)) (Measure.pi fun _ : Fin n => P) y)))
    fun ε hε => by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlan ε hε)
        (fun _ => zero_le) fun n => measure_mono fun y hy => ?_
      simp only [mem_ofPred_eq, Prod.dist_eq, dist_self, Real.dist_eq] at hy ⊢
      rintro ⟨-, hle⟩
      rw [max_eq_right (abs_nonneg _), abs_sub_comm] at hy
      linarith
  have hψ : Continuous fun p : D × ℝ => (p.1, Real.exp p.2) :=
    continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)
  have h3 := h2.map hψ
  rw [Measure.map_map hψ.measurable hΦc.measurable] at h3
  have : IsProbabilityMeasure (N.map ((fun p : D × ℝ => (p.1, Real.exp p.2)) ∘
      fun p : D × ℝ => (p.1, c * p.2 - c ^ 2 / 2 * ∫ x, g x ^ 2 ∂P))) :=
    inferInstance
  refine h3.of_distTendstoOuterProb fun ε hε => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlan 1 one_pos)
    (fun _ => zero_le) fun n => measure_mono fun y hy => ?_
  simp only [mem_ofPred_eq] at hy ⊢
  rintro ⟨hpos, -⟩
  simp only [Real.exp_log hpos, dist_self] at hy
  linarith

/-- In the situation of `weakConv_prod_likelihoodRatio`, the second marginal of the joint limit
`N` of `(Xₙ, 𝔾ₙ g)` is `N(0, Pg²)` (the central limit theorem and uniqueness of weak limits). -/
theorem DifferentiableInQuadraticMeanPath.map_snd_eq (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g)
    {X : ∀ n, (Fin n → 𝒳) → D} {N : Measure (D × ℝ)} [IsProbabilityMeasure N]
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (X n y, empProc P g y)) atTop N) :
    N.map Prod.snd = gaussianReal 0 (∫ x, g x ^ 2 ∂P).toNNReal := by
  have hg2 := hpath.memLp_two hgm
  have hg0 := hpath.integral_eq_zero hgm
  have hvar : Var[g; P] = ∫ x, g x ^ 2 ∂P := by
    rw [variance_eq_sub hg2, hg0]; simp
  have h1 := hjoint.map continuous_snd
  have h2 := weakConv_pi_empProc_gaussianReal hgm hg2
  rw [hvar] at h2
  exact WeakConv.unique h1 h2

/-- In the situation of `weakConv_prod_likelihoodRatio`, the second coordinate of the joint limit
has variance `Pg²`. -/
theorem DifferentiableInQuadraticMeanPath.variance_snd_eq (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g)
    {X : ∀ n, (Fin n → 𝒳) → D} {N : Measure (D × ℝ)} [IsProbabilityMeasure N]
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (X n y, empProc P g y)) atTop N) :
    Var[Prod.snd; N] = ∫ x, g x ^ 2 ∂P := by
  have h := variance_map (μ := N) (X := id) (Y := Prod.snd) aemeasurable_id
    measurable_snd.aemeasurable
  rw [hpath.map_snd_eq hgm hjoint, variance_id_gaussianReal,
    Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)] at h
  exact h.symm

end Joint

end EmpiricalProcess
