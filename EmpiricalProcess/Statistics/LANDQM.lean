/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ContiguousAlternatives
import EmpiricalProcess.Donsker.Sequential

/-!
# Lemma 3.11.11 for paths differentiable in quadratic mean

van der Vaart and Wellner (2023), §3.11: the differentiability condition (3.11.10) and
Lemma 3.11.11 (p. 554), and the first assertion of Theorem 3.11.12 (p. 555). The book states
Lemma 3.11.11 with references only (Hájek and Šidák (1967), Bickel et al. (1993),
van der Vaart (1988)). The proof here follows van der Vaart (1998), *Asymptotic Statistics*,
Theorem 7.2; the route is the library's choice.

Condition (3.11.10) is `DifferentiableInQuadraticMean` and the remainder event is
`lanRemainderSmall` (both in `EmpiricalProcess.Statistics.Contiguity`).

## Main results

* `lanExpansion_of_differentiableInQuadraticMean`: **Lemma 3.11.11.** Under (3.11.10) with a
  measurable `h`: `h ∈ L₂(P)`, `Ph = 0`, and `Rₙ → 0` in probability under `Pⁿ` and `Pₙⁿ`. This
  gives `lanExpansionStatement : LANExpansionStatement 𝒳` for every `𝒳`.
* `exists_differentiableInQuadraticMean_not_memLp_bot`: without measurability of `h`, (3.11.10)
  does not imply `h ∈ L₂(P)`; an earlier form of `LANExpansionStatement` that omitted
  `Measurable h` was therefore false.
* The pieces: `memLp_two_of_differentiableInQuadraticMean` (`Ph² < ∞`),
  `integral_eq_zero_of_differentiableInQuadraticMean` (`Ph = 0`),
  `tendsto_pi_lanRemainderSmall_compl_of_dqm` (the expansion under `Pⁿ`), and
  `mutuallyContiguous_of_differentiableInQuadraticMean` (`Pₙⁿ ◁▷ Pⁿ`).
* `weakConv_empProc_of_differentiableInQuadraticMean`: **Theorem 3.11.12, first assertion**, in
  the book's hypotheses (plus `𝓕 ⊆ L₂(P)`, as in `weakConv_empProc_of_dqm`). This is
  `weakConv_empProc_of_dqm` without its `LANExpansionStatement` hypothesis.
* Translation of (3.11.10) into statements about `P`: `lintegral_sqrt_likelihoodRatio_sub_le`
  (`√n(√(dPₙ/dP) − 1) → h/2` in `L₂(P)`) and `ofReal_sq_mul_singularPart_le`
  (`n Pₙ^⊥(𝒳) → 0` for the `P`-singular part of `Pₙ`).
* Tools under `Pⁿ`: `tendsto_pi_measure_le_abs_mean_sub` (the weak law of large numbers for an
  integrable `g`, from Mathlib's strong law `strong_law_ae_real` on `(𝒳^∞, P^∞)`),
  `pi_measure_le_abs_sum_sub_le` (Chebyshev), `pi_measure_le_sum_le` (Markov),
  `pi_measure_exists_coord_mem_le` (union bound), and `tendsto_natCast_mul_measure_le`
  (`n P(φ ≥ cn) → 0` for integrable `φ`).

## Proof outline

With `rₙ = dPₙ/dP` (Radon–Nikodym derivative of the absolutely continuous part),
`aₙ = √n(√rₙ − 1)` and `b = h/2`: (3.11.10) gives `P(aₙ − b)² → 0` and
`n(1 − P rₙ) = n Pₙ^⊥(𝒳) → 0`. From `2√n P aₙ = −(P aₙ² + n(1 − P rₙ))` it follows that
`P aₙ → 0`, hence `Pb = 0`. With `uᵢ = √rₙ(Xᵢ) − 1`, `∑ log rₙ(Xᵢ) = 2 ∑ log(1 + uᵢ)` is split
into `2∑(log(1 + uᵢ) − uᵢ + uᵢ²/2)` (at most `4 maxᵢ|uᵢ| ∑ uᵢ²`), the linear term
`(2/√n) ∑ (aₙ − b)(Xᵢ)` (Chebyshev, with mean `→ −Pb²`), and the quadratic term
`n⁻¹ ∑ aₙ²(Xᵢ)` (Markov for `|aₙ² − b²|` and the weak law for `b²`); `maxᵢ |uᵢ| → 0` by the
union bound (`lan_remainder_le_of_bounds` is the deterministic step). The alternative half then
follows by contiguity (`mutuallyContiguous_of_lan`).

## Generality and deviations

* Only (3.11.10) and measurability of `h` are assumed (the book's hypotheses). `Pₙ` need not be
  absolutely continuous with respect to `P`; `h ∈ L₂(P)` and `Ph = 0` are derived.
* (3.11.10) is the library's form: square-root densities with respect to `P + Pₙ`, and the
  integral is a lower Lebesgue integral. Without measurability of `h` this condition does not
  force `h ∈ L₂(P)` (`exists_differentiableInQuadraticMean_not_memLp_bot`).
* The constants (`12`, `144`, `δ = min(1/2, ε/(12(Ph²/4 + 1)))`, `η = min(1, ε/3)`) are the
  library's own.

## Related results

* The second assertion of Theorem 3.11.12 and Example 3.11.13 are in
  `EmpiricalProcess.Statistics.ContiguousAlternativesCentered` and
  `EmpiricalProcess.Statistics.KolmogorovSmirnovPower`; §3.11.2 is in
  `EmpiricalProcess.Statistics.LANTriangular` and the `ChangePoint` files.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

section PiTools

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- Union bound: `Pⁿ(∃ i, yᵢ ∈ A) ≤ n P(A)`. -/
theorem pi_measure_exists_coord_mem_le {n : ℕ} {A : Set 𝒳} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin n => P) {y | ∃ i, y i ∈ A} ≤ n * P A := by
  have : {y : Fin n → 𝒳 | ∃ i, y i ∈ A} = ⋃ i, (fun y : Fin n → 𝒳 => y i) ⁻¹' A := by
    ext y; simp
  rw [this]
  refine (measure_iUnion_fintype_le _ _).trans (le_of_eq ?_)
  simp only [(measurePreserving_eval (fun _ : Fin n => P) _).measure_preimage
    hA.nullMeasurableSet, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma variance_eval_le {f : 𝒳 → ℝ} (hfm : Measurable f) {n : ℕ} (i : Fin n) :
    variance (fun y : Fin n → 𝒳 => f (y i)) (Measure.pi fun _ => P) ≤ ∫ x, f x ^ 2 ∂P := by
  have hi := measurePreserving_eval (fun _ : Fin n => P) i
  have h := variance_map (X := f) (Y := fun y : Fin n → 𝒳 => y i)
    (μ := Measure.pi fun _ => P) hfm.aemeasurable hi.measurable.aemeasurable
  rw [hi.map_eq] at h
  exact h.symm.le.trans (variance_le_expectation_sq hfm.aestronglyMeasurable)

/-- Chebyshev's inequality for `∑ f(yᵢ)` under `Pⁿ`, `f ∈ L₂(P)`. -/
theorem pi_measure_le_abs_sum_sub_le {f : 𝒳 → ℝ} (hfm : Measurable f) (hf2 : MemLp f 2 P)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin n => P) {y | t ≤ |∑ i, f (y i) - n * ∫ x, f x ∂P|} ≤
      ENNReal.ofReal (n * (∫ x, f x ^ 2 ∂P) / t ^ 2) := by
  set μ := Measure.pi fun _ : Fin n => P
  set Y : Fin n → (Fin n → 𝒳) → ℝ := fun i y => f (y i) with hYdef
  have hYm : ∀ i, Measurable (Y i) := fun i => hfm.comp (measurable_pi_apply i)
  have hY2 : ∀ i, MemLp (Y i) 2 μ := fun i =>
    hf2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)
  have hind : iIndepFun Y μ :=
    iIndepFun_pi (μ := fun _ => P) (X := fun _ x => f x) fun _ => hfm.aemeasurable
  have hvar : variance (∑ i, Y i) μ ≤ n * ∫ x, f x ^ 2 ∂P := by
    rw [IndepFun.variance_sum (fun i _ => hY2 i) (fun i _ j _ hij => hind.indepFun hij)]
    calc ∑ i, variance (Y i) μ ≤ ∑ _i : Fin n, ∫ x, f x ^ 2 ∂P :=
          Finset.sum_le_sum fun i _ => variance_eval_le (P := P) hfm i
      _ = n * ∫ x, f x ^ 2 ∂P := by simp
  have hmean : μ[∑ i, Y i] = n * ∫ x, f x ∂P := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hY2 i).integrable one_le_two]
    simp only [Y]
    rw [Finset.sum_congr rfl fun i _ =>
      integral_comp_eval (μ := fun _ : Fin n => P) (i := i) hfm.aestronglyMeasurable]
    simp
  have hcheb := meas_ge_le_variance_div_sq (memLp_finsetSum' Finset.univ fun i _ => hY2 i) ht
  rw [hmean] at hcheb
  refine (measure_mono fun y hy => ?_).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  · simpa only [mem_ofPred_eq, Finset.sum_apply] using hy
  · exact div_le_div_of_nonneg_right hvar (sq_nonneg t)

/-- Markov's inequality for `∑ g(yᵢ)` under `Pⁿ`, `g ≥ 0` integrable. -/
theorem pi_measure_le_sum_le {g : 𝒳 → ℝ} (hgm : Measurable g) (hgi : Integrable g P)
    (hg0 : ∀ x, 0 ≤ g x) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin n => P) {y | t ≤ ∑ i, g (y i)} ≤
      ENNReal.ofReal (n * (∫ x, g x ∂P) / t) := by
  have hint : ∀ i : Fin n, Integrable (fun y : Fin n → 𝒳 => g (y i))
      (Measure.pi fun _ : Fin n => P) := fun i =>
    memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hgi).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => P) i))
  have h := measure_le_le_ofReal_integral_div (μ := Measure.pi fun _ : Fin n => P)
    (W := fun y => ∑ i, g (y i)) (fun y => Finset.sum_nonneg fun i _ => hg0 _)
    (integrable_finsetSum _ fun i _ => hint i) ht
  rw [integral_finsetSum _ fun i _ => hint i] at h
  rw [Finset.sum_congr rfl fun i _ =>
    integral_comp_eval (μ := fun _ : Fin n => P) (i := i) hgm.aestronglyMeasurable] at h
  simpa using h

/-- **Weak law of large numbers under `Pⁿ`** for an integrable `g` (from the strong law on
`(𝒳^∞, P^∞)`, Mathlib's `strong_law_ae_real`). -/
theorem tendsto_pi_measure_le_abs_mean_sub {g : 𝒳 → ℝ} (hgm : Measurable g)
    (hgi : Integrable g P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P)
      {y | ε ≤ |(∑ i, g (y i)) / n - ∫ x, g x ∂P|}) atTop (𝓝 0) := by
  set X : ℕ → (ℕ → 𝒳) → ℝ := fun i ω => g (canonSample i ω) with hXdef
  have hmp : MeasurePreserving (canonSample 0) (canonLaw P) P :=
    ⟨measurable_canonSample 0, map_canonSample P 0⟩
  have hX0 : Integrable (X 0) (canonLaw P) :=
    memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hgi).comp_measurePreserving hmp)
  have hind : Pairwise fun i j => IndepFun (X i) (X j) (canonLaw P) := fun i j hij =>
    ((iIndepFun_canonSample P).comp (fun _ => g) (fun _ => hgm)).indepFun hij
  have hid : ∀ i, IdentDistrib (X i) (X 0) (canonLaw P) (canonLaw P) := fun i =>
    (identDistrib_canonSample P i).comp hgm
  have hslln := strong_law_ae_real X hX0 hind hid
  have hE : (canonLaw P)[X 0] = ∫ x, g x ∂P := integral_comp_canonSample_zero hgm
  rw [hE] at hslln
  have hmeas : ∀ n, Measurable fun ω : ℕ → 𝒳 => (∑ i ∈ Finset.range n, X i ω) / n :=
    fun n => (Finset.measurable_sum _ fun i _ =>
      hgm.comp (measurable_canonSample i)).div_const _
  have hTIM := tendstoInMeasure_of_tendsto_ae (fun n => (hmeas n).aestronglyMeasurable) hslln
  have hlim := tendstoInMeasure_iff_dist.1 hTIM ε hε
  refine hlim.congr fun n => ?_
  have hpi := map_sample_eq_pi (P := P) measurable_canonSample (iIndepFun_canonSample P)
    (map_canonSample P) n
  have hSm : MeasurableSet {y : Fin n → 𝒳 | ε ≤ |(∑ i, g (y i)) / n - ∫ x, g x ∂P|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      (((Finset.measurable_sum _ fun i _ => hgm.comp (measurable_pi_apply i)).div_const
        _).sub_const _))
  rw [← hpi, Measure.map_apply (f := fun ω (i : Fin n) => canonSample (i : ℕ) ω)
    (measurable_pi_iff.2 fun i => measurable_canonSample (i : ℕ)) hSm]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, Real.dist_eq, X, canonSample]
  rw [Fin.sum_univ_eq_sum_range (fun i => g (ω i)) n]

/-- For an integrable `φ` and `c > 0`, `n P(φ ≥ cn) → 0`. -/
theorem tendsto_natCast_mul_measure_le {φ : 𝒳 → ℝ} (hφm : Measurable φ)
    (hφi : Integrable φ P) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) * P {x | c * n ≤ φ x}) atTop (𝓝 0) := by
  set S : ℕ → Set 𝒳 := fun n => {x | c * n ≤ φ x} with hSdef
  have hSm : ∀ n, MeasurableSet (S n) := fun n => measurableSet_le measurable_const hφm
  have hdom : Tendsto (fun n => ∫⁻ x, (S n).indicator (fun x => ENNReal.ofReal (φ x)) x ∂P)
      atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := P)
      (F := fun n => (S n).indicator (fun x => ENNReal.ofReal (φ x))) (f := fun _ => 0)
      (fun x => ENNReal.ofReal (φ x))
      (fun n => (ENNReal.measurable_ofReal.comp hφm).indicator (hSm n))
      (fun n => ae_of_all _ fun x => indicator_le_self _ _ x)
      (hφi.lintegral_lt_top).ne
      (ae_of_all _ fun x => by
        refine tendsto_const_nhds.congr' ?_
        have : Tendsto (fun n : ℕ => c * n) atTop atTop :=
          tendsto_natCast_atTop_atTop.const_mul_atTop hc
        filter_upwards [this.eventually_gt_atTop (φ x)] with n hn
        rw [indicator_of_notMem (by simp only [hSdef, mem_ofPred_eq, not_le]; exact hn)])
    simpa using this
  have hbound : ∀ n : ℕ, ENNReal.ofReal c * ((n : ℝ≥0∞) * P (S n)) ≤
      ∫⁻ x, (S n).indicator (fun x => ENNReal.ofReal (φ x)) x ∂P := fun n => by
    rw [← mul_assoc, ← lintegral_indicator_const (hSm n)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ S n
    · rw [indicator_of_mem hx, indicator_of_mem hx, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul hc.le]
      exact ENNReal.ofReal_le_ofReal hx
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have hc' : ENNReal.ofReal c ≠ 0 := by simpa using hc
  have h2 : Tendsto (fun n : ℕ => (ENNReal.ofReal c)⁻¹ *
      ∫⁻ x, (S n).indicator (fun x => ENNReal.ofReal (φ x)) x ∂P) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hdom (Or.inr (ENNReal.inv_ne_top.2 hc'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => ?_
  calc (n : ℝ≥0∞) * P (S n)
      = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * ((n : ℝ≥0∞) * P (S n))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc' ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := by gcongr; exact hbound n

end PiTools

section Translate

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- If `dν/dμ ⋅ f ≤ g` holds `ν`-a.e. (measurable `f, g`), it holds `μ`-a.e.: on the `ν`-null set
the density `dν/dμ` vanishes `μ`-a.e. -/
theorem ae_rnDeriv_mul_le_of_ae {ν μ : Measure 𝒳} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {f g : 𝒳 → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ᵐ x ∂ν, ν.rnDeriv μ x * f x ≤ g x) : ∀ᵐ x ∂μ, ν.rnDeriv μ x * f x ≤ g x := by
  set S := {x | g x < ν.rnDeriv μ x * f x} with hSdef
  have hS : MeasurableSet S := measurableSet_lt hg ((Measure.measurable_rnDeriv ν μ).mul hf)
  have hνS : ν S = 0 := by
    have := ae_iff.1 hfg
    simpa only [not_le] using this
  have h0 : ∫⁻ x in S, ν.rnDeriv μ x ∂μ = 0 :=
    le_antisymm ((Measure.setLIntegral_rnDeriv_le S).trans hνS.le) zero_le
  rw [lintegral_eq_zero_iff (Measure.measurable_rnDeriv ν μ)] at h0
  filter_upwards [(ae_restrict_iff' hS).1 h0] with x hx
  by_cases hxS : x ∈ S
  · rw [hx hxS, Pi.zero_apply, zero_mul]
    exact zero_le
  · exact not_lt.1 hxS

/-- **From (3.11.10) to the `L₂(P)` form.** For finite measures `P, Q` and any real `t`,
`∫ (t(√(dQ/dP) − 1) − h/2)² dP` is at most the integral of (3.11.10) (with `t = √n`, `Q = Pₙ`),
computed with respect to `P + Q`. -/
theorem lintegral_sqrt_likelihoodRatio_sub_le (P Q : Measure 𝒳) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] {h : 𝒳 → ℝ} (hhm : Measurable h) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((t * (Real.sqrt (likelihoodRatio Q P x) - 1) - h x / 2) ^ 2) ∂P ≤
      ∫⁻ x, ENNReal.ofReal ((t * (Real.sqrt (Q.rnDeriv (P + Q) x).toReal -
        Real.sqrt (P.rnDeriv (P + Q) x).toReal) -
          h x / 2 * Real.sqrt (P.rnDeriv (P + Q) x).toReal) ^ 2) ∂(P + Q) := by
  set μ := P + Q with hμdef
  have hPμ : P ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQμ : Q ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hFm : Measurable fun x =>
      ENNReal.ofReal ((t * (Real.sqrt (likelihoodRatio Q P x) - 1) - h x / 2) ^ 2) :=
    ENNReal.measurable_ofReal.comp (((measurable_const.mul
      ((measurable_likelihoodRatio Q P).sqrt.sub_const 1)).sub (hhm.div_const 2)).pow_const 2)
  have hpm : Measurable fun x => Real.sqrt (P.rnDeriv μ x).toReal :=
    (Measure.measurable_rnDeriv P μ).ennreal_toReal.sqrt
  have hqm : Measurable fun x => Real.sqrt (Q.rnDeriv μ x).toReal :=
    (Measure.measurable_rnDeriv Q μ).ennreal_toReal.sqrt
  have hGm : Measurable fun x => ENNReal.ofReal ((t * (Real.sqrt (Q.rnDeriv μ x).toReal -
      Real.sqrt (P.rnDeriv μ x).toReal) - h x / 2 * Real.sqrt (P.rnDeriv μ x).toReal) ^ 2) :=
    ENNReal.measurable_ofReal.comp (((measurable_const.mul (hqm.sub hpm)).sub
      ((hhm.div_const 2).mul hpm)).pow_const 2)
  rw [← lintegral_rnDeriv_mul hPμ hFm.aemeasurable]
  refine lintegral_mono_ae (ae_rnDeriv_mul_le_of_ae hFm hGm ?_)
  filter_upwards [Measure.rnDeriv_eq_div hQμ hPμ, Measure.rnDeriv_pos hPμ,
    hPμ.ae_le (Measure.rnDeriv_lt_top P μ), hPμ.ae_le (Measure.rnDeriv_lt_top Q μ)]
    with x hdiv hpos hpt hqt
  rw [likelihoodRatio, hdiv, ENNReal.toReal_div]
  have hp' : 0 < (P.rnDeriv μ x).toReal := ENNReal.toReal_pos hpos.ne' hpt.ne
  rw [← ENNReal.ofReal_toReal hpt.ne, ← ENNReal.ofReal_mul hp'.le]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  set p := (P.rnDeriv μ x).toReal
  set q := (Q.rnDeriv μ x).toReal
  simp only [ENNReal.toReal_ofReal hp'.le]
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 hp'
  have key : t * (Real.sqrt (q / p) - 1) - h x / 2 =
      (t * (Real.sqrt q - Real.sqrt p) - h x / 2 * Real.sqrt p) / Real.sqrt p := by
    rw [Real.sqrt_div' _ hp'.le]
    field_simp
  rw [key, div_pow, Real.sq_sqrt hp'.le]
  field_simp

/-- **The singular part under (3.11.10).** For finite measures `P, Q` and any real `t`,
`t² Q^⊥(𝒳)` (the mass of the `P`-singular part of `Q`) is at most the integral of (3.11.10). -/
theorem ofReal_sq_mul_singularPart_le (P Q : Measure 𝒳) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (h : 𝒳 → ℝ) (t : ℝ) :
    ENNReal.ofReal (t ^ 2) * Q.singularPart P univ ≤
      ∫⁻ x, ENNReal.ofReal ((t * (Real.sqrt (Q.rnDeriv (P + Q) x).toReal -
        Real.sqrt (P.rnDeriv (P + Q) x).toReal) -
          h x / 2 * Real.sqrt (P.rnDeriv (P + Q) x).toReal) ^ 2) ∂(P + Q) := by
  set μ := P + Q with hμdef
  have hQμ : Q ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hs := Measure.mutuallySingular_singularPart Q P
  set M := hs.nullSet
  have hM0 : Q.singularPart P M = 0 := hs.measure_nullSet
  have hMc : P Mᶜ = 0 := hs.measure_compl_nullSet
  have h1 : Q.singularPart P univ ≤ Q Mᶜ := by
    calc Q.singularPart P univ ≤ Q.singularPart P M + Q.singularPart P Mᶜ :=
          (measure_mono (by simp)).trans (measure_union_le M Mᶜ)
      _ = Q.singularPart P Mᶜ := by rw [hM0, zero_add]
      _ ≤ Q Mᶜ := Measure.le_iff'.1 (Measure.singularPart_le Q P) _
  have h2 : Q Mᶜ = ∫⁻ x in Mᶜ, Q.rnDeriv μ x ∂μ := (Measure.setLIntegral_rnDeriv hQμ _).symm
  have hp0 : ∀ᵐ x ∂(μ.restrict Mᶜ), P.rnDeriv μ x = 0 := by
    have : ∫⁻ x in Mᶜ, P.rnDeriv μ x ∂μ = 0 :=
      le_antisymm ((Measure.setLIntegral_rnDeriv_le _).trans hMc.le) zero_le
    exact (lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).1 this
  have hqt : ∀ᵐ x ∂(μ.restrict Mᶜ), Q.rnDeriv μ x ≠ ∞ :=
    ae_restrict_of_ae (Measure.rnDeriv_ne_top Q μ)
  calc ENNReal.ofReal (t ^ 2) * Q.singularPart P univ
      ≤ ENNReal.ofReal (t ^ 2) * ∫⁻ x in Mᶜ, Q.rnDeriv μ x ∂μ := by
        rw [← h2]; gcongr
    _ = ∫⁻ x in Mᶜ, ENNReal.ofReal (t ^ 2) * Q.rnDeriv μ x ∂μ :=
        (lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)).symm
    _ ≤ ∫⁻ x in Mᶜ, ENNReal.ofReal ((t * (Real.sqrt (Q.rnDeriv μ x).toReal -
          Real.sqrt (P.rnDeriv μ x).toReal) -
            h x / 2 * Real.sqrt (P.rnDeriv μ x).toReal) ^ 2) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hp0, hqt] with x hx hq
        rw [hx, ENNReal.toReal_zero, Real.sqrt_zero, sub_zero, mul_zero, sub_zero, mul_pow,
          Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul (sq_nonneg t),
          ENNReal.ofReal_toReal hq]
    _ ≤ _ := setLIntegral_le_lintegral _ _

end Translate

section Algebra

variable {𝒳 : Type*}

/-- **The deterministic step of Lemma 3.11.11.** Write `sᵢ = √rᵢ`, `uᵢ = sᵢ − 1`,
`aᵢ = √n uᵢ`, `bᵢ = hᵢ/2`, `dᵢ = aᵢ − bᵢ`. If all `|uᵢ| ≤ δ ≤ 1/2`, `∑ dᵢ` is within `ε√n/12` of
`n m` with `|2√n m + β| ≤ ε/6`, `∑|aᵢ² − bᵢ²| < nη/2` and `|n⁻¹∑ bᵢ² − β| < η/2` with
`η ≤ min(1, ε/3)` and `4δ(β + 1) ≤ ε/3`, then all `rᵢ > 0` and
`|∑ log rᵢ − n^{-1/2} ∑ hᵢ + 2β| ≤ ε`. (The constants are the library's own.) -/
theorem lan_remainder_le_of_bounds {n : ℕ} (hn : 0 < n) (y : Fin n → 𝒳) (r h : 𝒳 → ℝ)
    (hr0 : ∀ x, 0 ≤ r x) {ε δ η β m : ℝ} (hδ : δ ≤ 1 / 2) (hη1 : η ≤ 1)
    (hηε : η ≤ ε / 3) (hδε : 4 * δ * (β + 1) ≤ ε / 3)
    (hu : ∀ i, |Real.sqrt (r (y i)) - 1| ≤ δ)
    (hB : |∑ i, (Real.sqrt n * (Real.sqrt (r (y i)) - 1) - h (y i) / 2) - n * m| <
      ε * Real.sqrt n / 12)
    (hc : |2 * Real.sqrt n * m + β| ≤ ε / 6)
    (hC1 : ∑ i, |(Real.sqrt n * (Real.sqrt (r (y i)) - 1)) ^ 2 - (h (y i) / 2) ^ 2| <
      n * η / 2)
    (hC2 : |(∑ i, (h (y i) / 2) ^ 2) / n - β| < η / 2) :
    (∀ i, 0 < r (y i)) ∧
      |∑ i, Real.log (r (y i)) - (Real.sqrt n)⁻¹ * ∑ i, h (y i) + 2 * β| ≤ ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set q := Real.sqrt n with hqdef
  have hq0 : 0 < q := Real.sqrt_pos.2 hn0
  have hqq : q ^ 2 = n := Real.sq_sqrt hn0.le
  set u : Fin n → ℝ := fun i => Real.sqrt (r (y i)) - 1 with hudef
  have hs : ∀ i, Real.sqrt (r (y i)) = 1 + u i := fun i => by simp [u]
  have hspos : ∀ i, 0 < 1 + u i := fun i => by
    have : -δ ≤ u i := (abs_le.1 (hu i)).1
    linarith
  have hrpos : ∀ i, 0 < r (y i) := fun i => by
    have := hspos i
    rw [← hs i] at this
    exact Real.sqrt_pos.1 this
  refine ⟨hrpos, ?_⟩
  have hlog : ∀ i, Real.log (r (y i)) = 2 * Real.log (1 + u i) := fun i => by
    rw [← hs i]
    conv_lhs => rw [← Real.sq_sqrt (hr0 (y i))]
    rw [Real.log_pow]
    push_cast
    ring
  -- the three pieces
  set A := 2 * ∑ i, (Real.log (1 + u i) - u i + u i ^ 2 / 2) with hA
  set B := 2 / q * (∑ i, (q * u i - h (y i) / 2) - n * m) + (2 * q * m + β) with hBdef
  set C := β - (∑ i, (q * u i) ^ 2) / n with hCdef
  have hsplit : ∑ i, Real.log (r (y i)) - q⁻¹ * ∑ i, h (y i) + 2 * β = A + B + C := by
    have e1 : ∑ i, Real.log (r (y i)) = 2 * ∑ i, Real.log (1 + u i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hlog i
    have e2 : ∑ i, (q * u i) ^ 2 = n * ∑ i, u i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, hqq]
    have e3 : ∑ i, (q * u i - h (y i) / 2) = q * ∑ i, u i - (∑ i, h (y i)) / 2 := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
    have e4 : ∑ i, (Real.log (1 + u i) - u i + u i ^ 2 / 2) =
        ∑ i, Real.log (1 + u i) - ∑ i, u i + (∑ i, u i ^ 2) / 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_div]
    rw [hA, hBdef, hCdef, e1, e2, e3, e4, ← hqq]
    field_simp
    ring
  -- bounds
  have hsumsq : |(∑ i, (q * u i) ^ 2) / n - β| < η := by
    have h1 : |(∑ i, (q * u i) ^ 2) / n - (∑ i, (h (y i) / 2) ^ 2) / n| < η / 2 := by
      rw [← sub_div, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
      have : n * η / 2 = η / 2 * n := by ring
      rw [← this]
      simpa [u] using hC1
    calc |(∑ i, (q * u i) ^ 2) / n - β|
        ≤ |(∑ i, (q * u i) ^ 2) / n - (∑ i, (h (y i) / 2) ^ 2) / n| +
          |(∑ i, (h (y i) / 2) ^ 2) / n - β| := abs_sub_le _ _ _
      _ < η / 2 + η / 2 := add_lt_add h1 hC2
      _ = η := by ring
  have hAb : |A| ≤ ε / 3 := by
    have hu2 : ∑ i, u i ^ 2 ≤ β + 1 := by
      have : (∑ i, (q * u i) ^ 2) / n = ∑ i, u i ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, hqq]; field_simp
      rw [← this]
      have := (abs_lt.1 hsumsq).2
      linarith
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hu ⟨0, hn⟩)
    calc |A| = 2 * |∑ i, (Real.log (1 + u i) - u i + u i ^ 2 / 2)| := by
          rw [hA, abs_mul, abs_two]
      _ ≤ 2 * ∑ i, 2 * |u i| ^ 3 := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          exact abs_log_one_add_sub_le ((hu i).trans hδ)
      _ ≤ 2 * ∑ i, 2 * (δ * u i ^ 2) := by
          gcongr with i
          rw [pow_succ', ← sq_abs (u i)]
          exact mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _)
      _ = 4 * δ * ∑ i, u i ^ 2 := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 4 * δ * (β + 1) := by gcongr
      _ ≤ ε / 3 := hδε
  have hBb : |B| ≤ ε / 3 := by
    have h1 : |2 / q * (∑ i, (q * u i - h (y i) / 2) - n * m)| ≤ ε / 6 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / q)]
      have : |∑ i, (q * u i - h (y i) / 2) - n * m| < ε * q / 12 := by simpa [u] using hB
      calc 2 / q * |∑ i, (q * u i - h (y i) / 2) - n * m| ≤ 2 / q * (ε * q / 12) := by
            gcongr
        _ = ε / 6 := by field_simp; ring
    calc |B| ≤ |2 / q * (∑ i, (q * u i - h (y i) / 2) - n * m)| + |2 * q * m + β| :=
          abs_add_le _ _
      _ ≤ ε / 6 + ε / 6 := add_le_add h1 hc
      _ = ε / 3 := by ring
  have hCb : |C| ≤ ε / 3 := by
    rw [hCdef, abs_sub_comm]
    exact hsumsq.le.trans hηε
  rw [hsplit]
  calc |A + B + C| ≤ |A| + |B| + |C| := abs_add_three _ _ _
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := by ring

end Algebra

section L2

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- If `∫ fₙ² dP → 0` (eventually `fₙ ∈ L₂(P)`) and `g ∈ L₂(P)`, then `∫ |fₙ g| dP → 0`. -/
theorem tendsto_integral_abs_mul_of_tendsto_integral_sq {f : ℕ → 𝒳 → ℝ} {g : 𝒳 → ℝ}
    (hf : ∀ᶠ n in atTop, MemLp (f n) 2 P) (hg : MemLp g 2 P)
    (hf0 : Tendsto (fun n => ∫ x, f n x ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |f n x * g x| ∂P) atTop (𝓝 0) := by
  set G := ∫ x, g x ^ 2 ∂P with hGdef
  have hG0 : 0 ≤ G := integral_nonneg fun x => sq_nonneg _
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (integral_nonneg fun x => abs_nonneg _), fun a ha => ?_⟩
  set η := a / (G + 1) with hηdef
  have hη : 0 < η := div_pos ha (by linarith)
  filter_upwards [(tendsto_order.1 hf0).2 _ (mul_pos ha hη), hf] with n hn hfn
  have hbd : ∀ x, |f n x * g x| ≤ (f n x ^ 2 + η ^ 2 * g x ^ 2) / (2 * η) := fun x => by
    rw [le_div_iff₀ (by positivity), abs_mul]
    nlinarith [sq_nonneg (|f n x| - η * |g x|), sq_abs (f n x), sq_abs (g x),
      abs_nonneg (f n x), abs_nonneg (g x)]
  have hint : Integrable (fun x => (f n x ^ 2 + η ^ 2 * g x ^ 2) / (2 * η)) P :=
    (hfn.integrable_sq.add (hg.integrable_sq.const_mul _)).div_const _
  have h1 := integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg (f n x * g x)) hint
    (ae_of_all _ hbd)
  rw [integral_div, integral_add hfn.integrable_sq (hg.integrable_sq.const_mul _),
    integral_const_mul] at h1
  refine h1.trans_lt ?_
  rw [div_lt_iff₀ (by positivity)]
  have hηG : η * G < a := by
    rw [hηdef, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  nlinarith

end L2

section DQM

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pn : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (Pn n)] {h : 𝒳 → ℝ}

variable (P Pn) in
/-- `√n (√(dPₙ/dP) − 1)`, which under (3.11.10) converges to `h/2` in `L₂(P)`
(`tendsto_integral_sq_dqmDev_sub`). -/
noncomputable def dqmDev (n : ℕ) (x : 𝒳) : ℝ :=
  Real.sqrt n * (Real.sqrt (likelihoodRatio (Pn n) P x) - 1)

omit [IsProbabilityMeasure P] [∀ n, IsProbabilityMeasure (Pn n)] in
theorem measurable_dqmDev (n : ℕ) : Measurable (dqmDev P Pn n) :=
  measurable_const.mul ((measurable_likelihoodRatio _ _).sqrt.sub_const 1)

omit [IsProbabilityMeasure P] in
/-- `dQ/dP ∈ L₁(P)` for a finite `Q`. -/
theorem integrable_likelihoodRatio_of_isFiniteMeasure (Q : Measure 𝒳) [IsFiniteMeasure Q] :
    Integrable (likelihoodRatio Q P) P :=
  integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv Q P).aemeasurable
    (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top Q univ)).ne

omit [IsProbabilityMeasure P] in
/-- `√(dQ/dP) ∈ L₂(P)` for a finite `Q`. -/
theorem memLp_sqrt_likelihoodRatio (Q : Measure 𝒳) [IsFiniteMeasure Q] :
    MemLp (fun x => Real.sqrt (likelihoodRatio Q P x)) 2 P :=
  (memLp_two_iff_integrable_sq (measurable_likelihoodRatio Q P).sqrt.aestronglyMeasurable).2
    ((integrable_likelihoodRatio_of_isFiniteMeasure Q).congr
      (ae_of_all _ fun x => (Real.sq_sqrt (likelihoodRatio_nonneg Q P x)).symm))

theorem memLp_dqmDev (n : ℕ) : MemLp (dqmDev P Pn n) 2 P :=
  ((memLp_sqrt_likelihoodRatio (Pn n)).sub (memLp_const 1)).const_mul (Real.sqrt n)

/-- Under (3.11.10), `∫ (√n(√(dPₙ/dP) − 1) − h/2)² dP → 0`. -/
theorem tendsto_lintegral_dqmDev_sub (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal ((dqmDev P Pn n x - h x / 2) ^ 2) ∂P) atTop
      (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdqm (fun _ => zero_le)
    fun n => lintegral_sqrt_likelihoodRatio_sub_le P (Pn n) hhm (Real.sqrt n)

/-- Under (3.11.10), `n Pₙ^⊥(𝒳) → 0` for the `P`-singular part `Pₙ^⊥` of `Pₙ`. -/
theorem tendsto_natCast_mul_singularPart (hdqm : DifferentiableInQuadraticMean P Pn h) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) * (Pn n).singularPart P univ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdqm (fun _ => zero_le)
    fun n => ?_
  have := ofReal_sq_mul_singularPart_le P (Pn n) h (Real.sqrt n)
  rwa [Real.sq_sqrt (Nat.cast_nonneg n), ENNReal.ofReal_natCast] at this

/-- Under (3.11.10), `√n(√(dPₙ/dP) − 1) − h/2 ∈ L₂(P)` eventually. -/
theorem eventually_memLp_dqmDev_sub (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) :
    ∀ᶠ n in atTop, MemLp (fun x => dqmDev P Pn n x - h x / 2) 2 P := by
  filter_upwards [(tendsto_lintegral_dqmDev_sub hhm hdqm).eventually
    (gt_mem_nhds zero_lt_one)] with n hn
  have hm : Measurable fun x => dqmDev P Pn n x - h x / 2 :=
    (measurable_dqmDev n).sub (hhm.div_const 2)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)).2
    (hn.trans ENNReal.one_lt_top)

/-- Under (3.11.10), `∫ (√n(√(dPₙ/dP) − 1) − h/2)² dP → 0` (real form). -/
theorem tendsto_integral_sq_dqmDev_sub (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) :
    Tendsto (fun n => ∫ x, (dqmDev P Pn n x - h x / 2) ^ 2 ∂P) atTop (𝓝 0) := by
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_lintegral_dqmDev_sub hhm hdqm)
  rw [ENNReal.toReal_zero] at this
  refine this.congr fun n => ?_
  rw [Function.comp_apply]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
    ((((measurable_dqmDev n).sub (hhm.div_const 2)).pow_const 2).aestronglyMeasurable)).symm

/-- **Lemma 3.11.11, `Ph² < ∞`** (p. 554): under (3.11.10) with `h` measurable, `h ∈ L₂(P)`. -/
theorem memLp_two_of_differentiableInQuadraticMean (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) : MemLp h 2 P := by
  obtain ⟨n, hn⟩ := (eventually_memLp_dqmDev_sub hhm hdqm).exists
  have hb : MemLp (fun x => h x / 2) 2 P :=
    ((memLp_dqmDev (Pn := Pn) n).sub hn).ae_eq (ae_of_all _ fun x => sub_sub_cancel _ _)
  exact (hb.const_mul 2).ae_eq (ae_of_all _ fun x => by ring)

theorem memLp_half_of_dqm (hhm : Measurable h) (hdqm : DifferentiableInQuadraticMean P Pn h) :
    MemLp (fun x => h x / 2) 2 P := by
  simpa only [div_eq_mul_inv] using
    (memLp_two_of_differentiableInQuadraticMean hhm hdqm).mul_const (2⁻¹ : ℝ)

/-- Under (3.11.10), `n (1 − P(dPₙ/dP)) → 0`. -/
theorem tendsto_natCast_mul_one_sub_integral_likelihoodRatio
    (hdqm : DifferentiableInQuadraticMean P Pn h) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - ∫ x, likelihoodRatio (Pn n) P x ∂P)) atTop (𝓝 0) := by
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_natCast_mul_singularPart hdqm)
  rw [ENNReal.toReal_zero] at h1
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply]
  have hdec : (Pn n).singularPart P univ + ∫⁻ x, (Pn n).rnDeriv P x ∂P = 1 := by
    have := congrArg (fun μ : Measure 𝒳 => μ univ) (Measure.singularPart_add_rnDeriv (Pn n) P)
    simp only [_root_.add_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      measure_univ] at this
    exact this
  have hρ : ∫ x, likelihoodRatio (Pn n) P x ∂P = (∫⁻ x, (Pn n).rnDeriv P x ∂P).toReal :=
    integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable (Measure.rnDeriv_lt_top _ _)
  have hS : (Pn n).singularPart P univ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hdec ▸ le_self_add)
  have hL : ∫⁻ x, (Pn n).rnDeriv P x ∂P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hdec ▸ le_add_self)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, hρ]
  congr 1
  have := congrArg ENNReal.toReal hdec
  rw [ENNReal.toReal_add hS hL, ENNReal.toReal_one] at this
  linarith

/-- `2√n P[√n(√(dPₙ/dP) − 1)] = −(P[(√n(√(dPₙ/dP) − 1))²] + n(1 − P(dPₙ/dP)))`. -/
theorem two_mul_sqrt_mul_integral_dqmDev (n : ℕ) :
    2 * Real.sqrt n * ∫ x, dqmDev P Pn n x ∂P =
      -(∫ x, dqmDev P Pn n x ^ 2 ∂P + n * (1 - ∫ x, likelihoodRatio (Pn n) P x ∂P)) := by
  have hpt : ∀ x, 2 * Real.sqrt n * dqmDev P Pn n x + dqmDev P Pn n x ^ 2 =
      n * (likelihoodRatio (Pn n) P x - 1) := fun x => by
    simp only [dqmDev]
    have hs2 := Real.sq_sqrt (likelihoodRatio_nonneg (Pn n) P x)
    have hq2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    linear_combination (Real.sqrt (likelihoodRatio (Pn n) P x) ^ 2 - 1) * hq2 + (n : ℝ) * hs2
  have ha1 := (memLp_dqmDev (P := P) (Pn := Pn) n).integrable one_le_two
  have hint := integral_congr_ae (μ := P) (ae_of_all _ hpt)
  rw [integral_add (ha1.const_mul _) (memLp_dqmDev n).integrable_sq, integral_const_mul,
    integral_const_mul, integral_sub (integrable_likelihoodRatio_of_isFiniteMeasure _)
      (integrable_const 1), integral_const] at hint
  simp only [probReal_univ, smul_eq_mul, one_mul] at hint
  linarith

/-- Under (3.11.10), `P|aₙ² − (h/2)²| → 0` for `aₙ = √n(√(dPₙ/dP) − 1)`. -/
theorem tendsto_integral_abs_dqmDev_sq_sub (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) :
    Tendsto (fun n => ∫ x, |dqmDev P Pn n x ^ 2 - (h x / 2) ^ 2| ∂P) atTop (𝓝 0) := by
  have hb2 : MemLp (fun x => h x / 2) 2 P :=
    memLp_half_of_dqm hhm hdqm
  have he := tendsto_integral_sq_dqmDev_sub hhm hdqm
  have hdb := tendsto_integral_abs_mul_of_tendsto_integral_sq
    (eventually_memLp_dqmDev_sub hhm hdqm) hb2 he
  have hlim : Tendsto (fun n => ∫ x, (dqmDev P Pn n x - h x / 2) ^ 2 ∂P +
      2 * ∫ x, |(dqmDev P Pn n x - h x / 2) * (h x / 2)| ∂P) atTop (𝓝 0) := by
    simpa using he.add (hdb.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => integral_nonneg fun x => abs_nonneg _) ?_
  filter_upwards [eventually_memLp_dqmDev_sub hhm hdqm] with n hd
  have hdb1 : Integrable (fun x => 2 * |(dqmDev P Pn n x - h x / 2) * (h x / 2)|) P :=
    ((hd.integrable_mul hb2).abs).const_mul 2
  rw [← integral_const_mul, ← integral_add hd.integrable_sq hdb1]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
    (hd.integrable_sq.add hdb1) (ae_of_all _ fun x => ?_)
  show |dqmDev P Pn n x ^ 2 - (h x / 2) ^ 2| ≤
    (dqmDev P Pn n x - h x / 2) ^ 2 + 2 * |(dqmDev P Pn n x - h x / 2) * (h x / 2)|
  have : dqmDev P Pn n x ^ 2 - (h x / 2) ^ 2 =
      (dqmDev P Pn n x - h x / 2) ^ 2 + 2 * ((dqmDev P Pn n x - h x / 2) * (h x / 2)) := by
    ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_two]

/-- Under (3.11.10), `P aₙ² → P(h/2)²`. -/
theorem tendsto_integral_dqmDev_sq (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) :
    Tendsto (fun n => ∫ x, dqmDev P Pn n x ^ 2 ∂P) atTop (𝓝 (∫ x, (h x / 2) ^ 2 ∂P)) := by
  have hb2 : MemLp (fun x => h x / 2) 2 P :=
    memLp_half_of_dqm hhm hdqm
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_)
    (tendsto_integral_abs_dqmDev_sq_sub hhm hdqm))
  rw [Real.norm_eq_abs, ← integral_sub (memLp_dqmDev n).integrable_sq hb2.integrable_sq]
  exact abs_integral_le_integral_abs

/-- Under (3.11.10), `P aₙ → P(h/2)`. -/
theorem tendsto_integral_dqmDev (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) :
    Tendsto (fun n => ∫ x, dqmDev P Pn n x ∂P) atTop (𝓝 (∫ x, h x / 2 ∂P)) := by
  have hb1 : Integrable (fun x => h x / 2) P :=
    (memLp_half_of_dqm hhm hdqm).integrable one_le_two
  have hd := tendsto_integral_abs_mul_of_tendsto_integral_sq
    (eventually_memLp_dqmDev_sub hhm hdqm) (memLp_const (1 : ℝ))
    (tendsto_integral_sq_dqmDev_sub hhm hdqm)
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hd)
  rw [Real.norm_eq_abs, ← integral_sub ((memLp_dqmDev n).integrable one_le_two) hb1]
  simpa using abs_integral_le_integral_abs (μ := P) (f := fun x => dqmDev P Pn n x - h x / 2)

/-- **Lemma 3.11.11, `Ph = 0`** (p. 554): under (3.11.10) with `h` measurable, `∫ h dP = 0`. -/
theorem integral_eq_zero_of_differentiableInQuadraticMean (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) : ∫ x, h x ∂P = 0 := by
  have hsq : Tendsto (fun n : ℕ => 2 * Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
  have hX := ((tendsto_integral_dqmDev_sq hhm hdqm).add
    (tendsto_natCast_mul_one_sub_integral_likelihoodRatio hdqm)).neg.mul
    hsq.inv_tendsto_atTop
  rw [mul_zero] at hX
  have hA : Tendsto (fun n => ∫ x, dqmDev P Pn n x ∂P) atTop (𝓝 0) := by
    refine hX.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < 2 * Real.sqrt n := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    simp only [Pi.inv_apply]
    rw [← two_mul_sqrt_mul_integral_dqmDev, mul_comm, ← mul_assoc, inv_mul_cancel₀ hpos.ne',
      one_mul]
  have h2 := tendsto_nhds_unique (tendsto_integral_dqmDev hhm hdqm) hA
  rw [integral_div] at h2
  linarith

/-- **Lemma 3.11.11, null half** (p. 554): under (3.11.10) with `h` measurable, the remainder
`Rₙ = ∑ log (dPₙ/dP)(Xᵢ) − n^{-1/2} ∑ h(Xᵢ) + ½ Ph²` tends to zero in `Pⁿ`-probability, and the
likelihood ratios `dPₙ/dP(Xᵢ)` are all positive with `Pⁿ`-probability tending to one.

The proof follows van der Vaart (1998), Theorem 7.2: with `aₙ = √n(√(dPₙ/dP) − 1)`,
`aₙ → h/2` in `L₂(P)` and `n Pₙ^⊥(𝒳) → 0` (`tendsto_integral_sq_dqmDev_sub`,
`tendsto_natCast_mul_singularPart`); Chebyshev's inequality controls `∑ (aₙ − h/2)(Xᵢ)`,
Markov's inequality `∑ |aₙ² − h²/4|(Xᵢ)`, the weak law of large numbers `n⁻¹ ∑ h²(Xᵢ)`, the
union bound `max_i |aₙ(Xᵢ)|/√n`, and `lan_remainder_le_of_bounds` the second-order expansion of
the logarithm. -/
theorem tendsto_pi_lanRemainderSmall_compl_of_dqm (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (lanRemainderSmall P Pn h n ε)ᶜ)
      atTop (𝓝 0) := by
  have hb2 := memLp_half_of_dqm hhm hdqm
  set b : 𝒳 → ℝ := fun x => h x / 2 with hbdef
  have hbm : Measurable b := hhm.div_const 2
  set β := ∫ x, b x ^ 2 ∂P with hβdef
  have hβ0 : 0 ≤ β := integral_nonneg fun x => sq_nonneg _
  have hβh : (∫ x, h x ^ 2 ∂P) / 2 = 2 * β := by
    rw [hβdef]
    simp only [hbdef, div_pow]
    rw [integral_div]
    ring
  have hb0 : ∫ x, b x ∂P = 0 := by
    rw [hbdef, integral_div, integral_eq_zero_of_differentiableInQuadraticMean hhm hdqm,
      zero_div]
  -- constants
  set δ := min (1 / 2 : ℝ) (ε / (12 * (β + 1))) with hδdef
  set η := min (1 : ℝ) (ε / 3) with hηdef
  set c := δ ^ 2 / 4 with hcdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hc0 : 0 < c := by positivity
  have hδ : δ ≤ 1 / 2 := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / 3 := min_le_right _ _
  have hδε : 4 * δ * (β + 1) ≤ ε / 3 := by
    have h1 : δ ≤ ε / (12 * (β + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  -- the sequences
  set e : ℕ → ℝ := fun n => ∫ x, (dqmDev P Pn n x - b x) ^ 2 ∂P with hedef
  have he : Tendsto e atTop (𝓝 0) := tendsto_integral_sq_dqmDev_sub hhm hdqm
  set E : ℕ → ℝ := fun n => ∫ x, |dqmDev P Pn n x ^ 2 - b x ^ 2| ∂P with hEdef
  have hE : Tendsto E atTop (𝓝 0) := tendsto_integral_abs_dqmDev_sq_sub hhm hdqm
  set cn : ℕ → ℝ := fun n => 2 * Real.sqrt n * ∫ x, (dqmDev P Pn n x - b x) ∂P + β
    with hcndef
  have hcn : Tendsto cn atTop (𝓝 0) := by
    have h1 := ((tendsto_integral_dqmDev_sq hhm hdqm).add
      (tendsto_natCast_mul_one_sub_integral_likelihoodRatio hdqm)).neg.add_const β
    rw [add_zero, neg_add_cancel] at h1
    refine h1.congr fun n => ?_
    simp only [hcndef]
    rw [integral_sub ((memLp_dqmDev n).integrable one_le_two) (hb2.integrable one_le_two), hb0,
      sub_zero, two_mul_sqrt_mul_integral_dqmDev]
  -- the five bounds and their limits
  have hT1 : Tendsto (fun n : ℕ => (n : ℝ≥0∞) * ENNReal.ofReal (e n / (c * n))) atTop
      (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal (he.div_const c)
    rw [zero_div, ENNReal.ofReal_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn0.le]
    congr 1
    field_simp
  have hT2 : Tendsto (fun n : ℕ => (n : ℝ≥0∞) * P {x | c * n ≤ b x ^ 2}) atTop (𝓝 0) :=
    tendsto_natCast_mul_measure_le (hbm.pow_const 2) hb2.integrable_sq hc0
  have hT3 : Tendsto (fun n : ℕ => ENNReal.ofReal (n * e n / (ε * Real.sqrt n / 12) ^ 2))
      atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal ((he.const_mul 144).div_const (ε ^ 2))
    rw [mul_zero, zero_div, ENNReal.ofReal_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt hn0.le]
    field_simp
    ring
  have hT4 : Tendsto (fun n : ℕ => ENNReal.ofReal (n * E n / (n * η / 2))) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal ((hE.const_mul 2).div_const η)
    rw [mul_zero, zero_div, ENNReal.ofReal_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    congr 1
    field_simp
  have hT5 := tendsto_pi_measure_le_abs_mean_sub (P := P) (hbm.pow_const 2) hb2.integrable_sq
    (half_pos hη0)
  have hsum := (((hT1.add hT2).add hT3).add hT4).add hT5
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  -- the eventual bound
  filter_upwards [eventually_ge_atTop 1, eventually_memLp_dqmDev_sub hhm hdqm,
    Metric.tendsto_nhds.1 hcn (ε / 6) (by positivity)] with n hn hd hcnn
  have hn' : 0 < n := hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  set μ := Measure.pi fun _ : Fin n => P with hμdef
  set r := likelihoodRatio (Pn n) P with hrdef
  set d : 𝒳 → ℝ := fun x => dqmDev P Pn n x - b x with hddef
  have hdm : Measurable d := (measurable_dqmDev n).sub hbm
  set A1 : Set 𝒳 := {x | δ < |Real.sqrt (r x) - 1|} with hA1def
  have hA1m : MeasurableSet A1 := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_likelihoodRatio _ _).sqrt.sub_const 1))
  set E1 : Set (Fin n → 𝒳) := {y | ∃ i, y i ∈ A1}
  set E2 : Set (Fin n → 𝒳) :=
    {y | ε * Real.sqrt n / 12 ≤ |∑ i, d (y i) - n * ∫ x, d x ∂P|}
  set E3 : Set (Fin n → 𝒳) :=
    {y | n * η / 2 ≤ ∑ i, |dqmDev P Pn n (y i) ^ 2 - b (y i) ^ 2|}
  set E4 : Set (Fin n → 𝒳) := {y | η / 2 ≤ |(∑ i, b (y i) ^ 2) / n - β|}
  have hsub : (lanRemainderSmall P Pn h n ε)ᶜ ⊆ E1 ∪ E2 ∪ E3 ∪ E4 := by
    intro y hy
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    apply hy
    have hu : ∀ i, |Real.sqrt (r (y i)) - 1| ≤ δ := fun i => by
      by_contra hi
      exact h1 ⟨i, not_le.1 hi⟩
    obtain ⟨hpos, hle⟩ := lan_remainder_le_of_bounds hn' y r h (likelihoodRatio_nonneg _ _)
      (m := ∫ x, d x ∂P) hδ hη1 hηε hδε hu (not_le.1 h2) (by simpa using hcnn.le)
      (not_le.1 h3) (not_le.1 h4)
    refine ⟨hpos, ?_⟩
    rw [hβh]
    exact hle
  have hA1 : A1 ⊆ {x | c * n ≤ d x ^ 2} ∪ {x | c * n ≤ b x ^ 2} := by
    intro x hx
    by_contra H
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at H
    have hcn' : c * n = (δ * Real.sqrt n / 2) ^ 2 := by
      rw [hcdef, div_pow, mul_pow, Real.sq_sqrt hn0.le]
      ring
    have hd' : |d x| < δ * Real.sqrt n / 2 :=
      abs_lt_of_sq_lt_sq (hcn' ▸ H.1) (by positivity)
    have hb' : |b x| < δ * Real.sqrt n / 2 :=
      abs_lt_of_sq_lt_sq (hcn' ▸ H.2) (by positivity)
    have ha : |dqmDev P Pn n x| = Real.sqrt n * |Real.sqrt (r x) - 1| := by
      rw [dqmDev, abs_mul, abs_of_pos hq0]
    have hax : Real.sqrt n * δ < |dqmDev P Pn n x| := by
      rw [ha]
      exact mul_lt_mul_of_pos_left hx hq0
    have htri : |dqmDev P Pn n x| ≤ |d x| + |b x| := by
      have : dqmDev P Pn n x = d x + b x := by simp [hddef]
      rw [this]
      exact abs_add_le _ _
    linarith
  have hd2 : Integrable (fun x => d x ^ 2) P := hd.integrable_sq
  calc μ (lanRemainderSmall P Pn h n ε)ᶜ
      ≤ μ (E1 ∪ E2 ∪ E3 ∪ E4) := measure_mono hsub
    _ ≤ μ (E1 ∪ E2 ∪ E3) + μ E4 := measure_union_le _ _
    _ ≤ μ (E1 ∪ E2) + μ E3 + μ E4 := by gcongr; exact measure_union_le _ _
    _ ≤ μ E1 + μ E2 + μ E3 + μ E4 := by gcongr; exact measure_union_le _ _
    _ ≤ ((n : ℝ≥0∞) * ENNReal.ofReal (e n / (c * n)) + (n : ℝ≥0∞) * P {x | c * n ≤ b x ^ 2}) +
          ENNReal.ofReal (n * e n / (ε * Real.sqrt n / 12) ^ 2) +
          ENNReal.ofReal (n * E n / (n * η / 2)) +
          μ {y | η / 2 ≤ |(∑ i, b (y i) ^ 2) / n - ∫ x, b x ^ 2 ∂P|} := by
        gcongr ?_ + ?_ + ?_ + ?_
        · refine (pi_measure_exists_coord_mem_le hA1m).trans ?_
          rw [← mul_add]
          gcongr
          refine (measure_mono hA1).trans ((measure_union_le _ _).trans ?_)
          gcongr
          exact measure_le_le_ofReal_integral_div (fun x => sq_nonneg _) hd2
            (mul_pos hc0 hn0)
        · exact pi_measure_le_abs_sum_sub_le hdm hd n (by positivity)
        · exact pi_measure_le_sum_le
            (continuous_abs.measurable.comp (((measurable_dqmDev n).pow_const 2).sub
              (hbm.pow_const 2)))
            ((((memLp_dqmDev n).integrable_sq).sub hb2.integrable_sq).abs)
            (fun x => abs_nonneg _) n (by positivity)
        · exact le_rfl

/-- **Lemma 3.11.11** (van der Vaart and Wellner (2023), p. 554), proved: if `Pₙ` satisfies
(3.11.10) for a measurable `h` (the book's hypothesis), then `Ph² < ∞` (as `h ∈ L₂(P)`),
`Ph = 0`, and the remainder `Rₙ` of
`∑ log (dPₙ/dP)(Xᵢ) = n^{-1/2} ∑ h(Xᵢ) − ½ Ph² + Rₙ` tends to zero in probability under both
`Pⁿ` and `Pₙⁿ` (in the form of `LANExpansionStatement`: `P(Rₙ finite, |Rₙ| ≤ ε) → 1`).

Measurability of `h` cannot be dropped (`exists_differentiableInQuadraticMean_not_memLp_bot`).
The book gives no proof; the null half follows
van der Vaart (1998), Theorem 7.2 (`tendsto_pi_lanRemainderSmall_compl_of_dqm`), and the
alternative half follows from it by contiguity (`mutuallyContiguous_of_lan`). Only the
probability measures `P`, `Pₙ` and (3.11.10) are assumed: no domination of `Pₙ` by `P` and no
moment condition beyond (3.11.10). -/
theorem lanExpansion_of_differentiableInQuadraticMean (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) :
    MemLp h 2 P ∧ ∫ x, h x ∂P = 0 ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (lanRemainderSmall P Pn h n ε)ᶜ)
        atTop (𝓝 0) ∧
      Tendsto (fun n => (Measure.pi fun _ : Fin n => Pn n) (lanRemainderSmall P Pn h n ε)ᶜ)
        atTop (𝓝 0) := by
  have hh2 := memLp_two_of_differentiableInQuadraticMean hhm hdqm
  have hh0 := integral_eq_zero_of_differentiableInQuadraticMean hhm hdqm
  have hnull := fun ε (hε : 0 < ε) => tendsto_pi_lanRemainderSmall_compl_of_dqm hhm hdqm hε
  have halt := (mutuallyContiguous_of_lan hhm hh2 hh0 hnull).2
  exact ⟨hh2, hh0, fun ε hε => ⟨hnull ε hε, halt ε hε⟩⟩

/-- Under (3.11.10) with `h` measurable, `Pₙⁿ ◁▷ Pⁿ` (p. 554, the discussion before
Lemma 3.11.11). -/
theorem mutuallyContiguous_of_differentiableInQuadraticMean (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) :
    MutuallyContiguous (fun n => Measure.pi fun _ : Fin n => Pn n)
      (fun n => Measure.pi fun _ : Fin n => P) atTop :=
  (mutuallyContiguous_of_lan hhm (memLp_two_of_differentiableInQuadraticMean hhm hdqm)
    (integral_eq_zero_of_differentiableInQuadraticMean hhm hdqm)
    fun _ hε => tendsto_pi_lanRemainderSmall_compl_of_dqm hhm hdqm hε).1

omit [IsProbabilityMeasure P] [∀ n, IsProbabilityMeasure (Pn n)] in
/-- **Lemma 3.11.11 as the `Prop` `LANExpansionStatement`** (p. 554), for every measurable
space: the `Prop` of `EmpiricalProcess.Statistics.Contiguity` holds. -/
theorem lanExpansionStatement : LANExpansionStatement 𝒳 :=
  fun _ _ _ _ _ hhm hdqm => lanExpansion_of_differentiableInQuadraticMean hhm hdqm

/-- **Theorem 3.11.12, first assertion, in the book's hypotheses** (p. 555), unconditionally: if
`𝓕` is a `P`-Donsker class of measurable functions with `‖P‖_𝓕 < ∞` and `Pₙ` satisfies
(3.11.10) with a measurable `h`, then `Pₙⁿ ◁▷ Pⁿ` and `√n(ℙₙ − P) ⇝ 𝔾 + P(·h)` under `Pₙⁿ` in
`ℓ^∞(𝓕)`. This is `weakConv_empProc_of_dqm` with its hypothesis `LANExpansionStatement 𝒳`
discharged (`lanExpansionStatement`); beyond the book, `𝓕 ⊆ L₂(P)` is
assumed (as there). -/
theorem weakConv_empProc_of_differentiableInQuadraticMean (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h)
    {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ} (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) :
    ∃ hB : IsPointwiseCenteredBounded P 𝓕, ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInfOf P hB (seqTake n ω)) atTop ν ∧
      ∃ cv : LInf 𝓕, (∀ f : 𝓕, cv f = ∫ x, (f : 𝒳 → ℝ) x * h x ∂P) ∧
      MutuallyContiguous (fun n => Measure.pi fun _ : Fin n => Pn n)
        (fun n => Measure.pi fun _ : Fin n => P) atTop ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Pn n) (fun _ y => empProcLInfOf P hB y)
        atTop (ν.map (· + cv)) := by
  exact weakConv_empProc_of_dqm lanExpansionStatement hhm hdqm hD hFm hF2 hM

end DQM

section Counterexample

/-- On `Bool` with the trivial σ-algebra `⊥`, every nonempty set has outer measure one under
`δ_true`. -/
theorem dirac_bot_apply_of_nonempty {s : Set Bool} (hs : s.Nonempty) :
    @Measure.dirac Bool ⊥ true s = 1 := by
  let _ : MeasurableSpace Bool := ⊥
  rw [← measure_toMeasurable]
  have hm : MeasurableSet (toMeasurable (Measure.dirac true) s) := measurableSet_toMeasurable _ _
  rcases MeasurableSpace.measurableSet_bot_iff.1 hm with h0 | h1
  · obtain ⟨x, hx⟩ := hs
    have := subset_toMeasurable (Measure.dirac true) s hx
    rw [h0] at this
    exact absurd this (notMem_empty x)
  · rw [h1, measure_univ]

/-- **Measurability of `h` cannot be dropped from Lemma 3.11.11**: on `Bool` with the trivial
σ-algebra, `P = Pₙ = δ_true` and the non-measurable `h = 1_{true}` satisfy (3.11.10) in the
library's lower-Lebesgue-integral form (every measurable minorant of the integrand is the
constant `0`), but `h` is not a.e. strongly measurable, so `h ∉ L₂(P)`. This is a counterexample
to the earlier form of `LANExpansionStatement`, which omitted `Measurable h`; the amended form
is proved in `lanExpansionStatement`. -/
theorem exists_differentiableInQuadraticMean_not_memLp_bot :
    ∃ (P : @Measure Bool ⊥) (h : Bool → ℝ), @IsProbabilityMeasure Bool ⊥ P ∧
      @DifferentiableInQuadraticMean Bool ⊥ P (fun _ => P) h ∧ ¬ @MemLp Bool ℝ ⊥ _ _ h 2 P := by
  let _ : MeasurableSpace Bool := ⊥
  set P : Measure Bool := Measure.dirac true
  set h : Bool → ℝ := fun x => if x then 1 else 0 with hhdef
  -- a measurable map out of `(Bool, ⊥)` is constant
  have hconst : ∀ {β : Type} [MeasurableSpace β] [MeasurableSingletonClass β] (g : Bool → β),
      Measurable g → g true = g false := by
    intro β _ _ g hg
    have hm := hg (measurableSet_singleton (g false))
    rcases MeasurableSpace.measurableSet_bot_iff.1 hm with h0 | h1
    · have : false ∈ g ⁻¹' {g false} := rfl
      rw [h0] at this
      exact absurd this (notMem_empty _)
    · have : true ∈ g ⁻¹' {g false} := by rw [h1]; trivial
      exact this
  have hdqm : DifferentiableInQuadraticMean P (fun _ => P) h := by
    refine tendsto_const_nhds.congr fun n => ?_
    symm
    obtain ⟨g, hgm, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq (P + P) fun x =>
      ENNReal.ofReal ((Real.sqrt n * (Real.sqrt (P.rnDeriv (P + P) x).toReal -
        Real.sqrt (P.rnDeriv (P + P) x).toReal) -
          h x / 2 * Real.sqrt (P.rnDeriv (P + P) x).toReal) ^ 2)
    rw [hgeq]
    have hg0 : g false = 0 := by
      refine le_antisymm ((hgle false).trans ?_) zero_le
      simp [hhdef]
    have hg : g = 0 := funext fun x => by
      cases x
      · exact hg0
      · rw [hconst g hgm, hg0]; rfl
    rw [hg, Pi.zero_def, lintegral_zero]
  have : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  refine ⟨P, h, this, hdqm, fun hh2 => ?_⟩
  obtain ⟨g, hgs, hhg⟩ := hh2.aestronglyMeasurable
  have hgc := hconst g hgs.measurable
  have hne : {x | h x ≠ g x}.Nonempty := by
    by_cases h1 : g false = 1
    · exact ⟨false, by simp [hhdef, h1]⟩
    · exact ⟨true, by simp [hhdef, hgc, Ne.symm h1]⟩
  have h0 : P {x | h x ≠ g x} = 0 := ae_iff.1 hhg
  rw [dirac_bot_apply_of_nonempty hne] at h0
  exact one_ne_zero h0

end Counterexample

end EmpiricalProcess
