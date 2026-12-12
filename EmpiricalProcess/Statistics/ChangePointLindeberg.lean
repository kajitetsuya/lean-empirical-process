/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ContiguityProblems

/-!
# The Lindeberg condition for change-point alternatives: Problem 3.11.3 (i)

van der Vaart and Wellner (2023), §3.11, Problems and Complements 3 (p. 558), in the setting of
§3.11.2 (pp. 556–557): `X_{n1}, …, X_{nn}` i.i.d. `P` (the null hypothesis), a function
`h(x, t)` on `𝒳 × [0, 1]`, its discretization `hₙ(x, t) = h(x, ⌈nt⌉/n)` (`stepApprox`) and

  `Aₙ(1) = n⁻¹ ∑ᵢ h²(Xₙᵢ, i/n)`,  `A(1) = ∫₀¹ P h²(·, t) dt = (P × λ) h²`.

Problem 3.11.3 (i) asserts: if `Aₙ(1) → A(1)` in probability and `hₙ → h` in `P × λ`-measure,
then the Lindeberg condition holds. The Lindeberg condition of the proof of Lemma 3.11.16
(p. 556) is the condition in expectation,
`n⁻¹ ∑ᵢ P h²(·, i/n) 𝟙{|h(·, i/n)| > ε√n} → 0` for every `ε > 0`.

## Main results

* `tendsto_measure_pi_lindebergSum_of_tendstoInMeasure` (**Problem 3.11.3 (i), in
  probability**): under the hypotheses of (i), the random Lindeberg sums
  `n⁻¹ ∑ᵢ h²(Xₙᵢ, i/n) 𝟙{|h(Xₙᵢ, i/n)| > ε√n}` tend to `0` in `Pⁿ`-probability for every
  `ε > 0`.
* `not_lindeberg_spikeFun` and `exists_counterexample_lindeberg` (**Problem 3.11.3 (i), read
  without (3.11.14), fails for the Lindeberg condition in expectation**): a function `h` on
  `ℝ × [0, 1]`, with `P` the
  uniform law on `[0, 1]`, that is jointly measurable, `P × λ`-a.e. zero (so in `L₂(P × λ)` with
  `A(1) = 0`), with bounded, measurable and `P`-centred slices `h(·, t)` for every `t`, for which
  `Aₙ(1) → A(1)` in probability and `hₙ → h` in `P × λ`-measure, but for which the Lindeberg
  sums in expectation do not tend to `0` (they are at least `2^{k+1}` at `n = 2^{k+1}`).

## Status of Problem 3.11.3 (i): reading-dependent

The answer depends on the reading, and no book error is claimed. The counterexample takes (i)
with the hypotheses listed in the problem only. It ignores the standing assumption (3.11.14) of
§3.11.2, and `spikeFun` cannot satisfy it: for any array `Pₙᵢ` the `i`-th summand of (3.11.14)
is at least of the order of `n⁻¹ P h²(·, i/n)`, and `P sₖ²/(4n) = 2^{k+1}/4 → ∞` at
`n = 2^{k+1}`. The Lindeberg condition in expectation fails also under (3.11.14), by a
different counterexample with spikes at every rational time
(`exists_counterexample_lindeberg_of_arrayDifferentiableInQuadraticMean`). The book plausibly
means the Lindeberg
condition in probability, as in the hint's reference (the form needed for the Lindeberg–Feller
theorem with random normalization); that reading is proved without (3.11.14).

## The counterexample

`h(x, t) = sₖ(x)` at the times `t = τₖ = 1 − 2^{−(k+1)}`, and `h(x, t) = 0` otherwise, with the
centred spikes `sₖ = 4^{k+1}(𝟙_{[0, wₖ/2)} − 𝟙_{[wₖ/2, wₖ)})`, `wₖ = 4^{−(k+1)}`. The times `τₖ`
form a Lebesgue-null set, so `h = 0` and `A(1) = 0`; the grid `{i/n}` meets `τₖ` only once, so
`hₙ ≠ 0` on a set of `P × λ`-measure at most `n⁻¹ ∑ₖ wₖ`. At `n = 2^{k+1}` the grid point
`(n − 1)/n = τₖ` contributes `n⁻¹ 16^{k+1} wₖ = 2^{k+1}` to the Lindeberg sum. In probability,
`Aₙ(1) > 0` requires an observation in a spike set `[0, wₖ)` with `k ≥ K` (probability at most
`∑_{k ≥ K} wₖ ≤ 2^{−K}`), unless `Aₙ(1) ≤ n⁻¹ K 16^K`.

## Deviations

* The book's hypotheses are read in the setting of §3.11.2; `A(1)` is `(P × λ)h²`, and `h` is
  assumed jointly measurable and in `L₂(P × λ)` (the standing assumption of §3.11.2). The
  positive result needs neither the centring `∫ h(x, t) dP(x) = 0` nor any condition on the
  slices `h(·, t)`.
* The library's `i ∈ Fin n` is the book's `i + 1`; time points are `(i + 1)/n`.
* The hint's reference, Greenwood and Shiryayev (1985), Remark 1, p. 116, is not used.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Truncated squares -/

section Trunc

/-- `|min(a², M) − min(b², M)| ≤ 2√M |a − b|`. -/
theorem abs_min_sq_sub_min_sq_le {M : ℝ} (hM : 0 ≤ M) (a b : ℝ) :
    |min (a ^ 2) M - min (b ^ 2) M| ≤ 2 * Real.sqrt M * |a - b| := by
  have key : ∀ x : ℝ, min (x ^ 2) M = min |x| (Real.sqrt M) ^ 2 := by
    intro x
    rcases le_total |x| (Real.sqrt M) with h | h
    · rw [min_eq_left h, min_eq_left]
      · exact (sq_abs x).symm
      · rw [← sq_abs x, ← Real.sq_sqrt hM]
        exact pow_le_pow_left₀ (abs_nonneg x) h 2
    · rw [min_eq_right h, min_eq_right, Real.sq_sqrt hM]
      rw [← sq_abs x, ← Real.sq_sqrt hM]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg M) h 2
  rw [key, key]
  set u := min |a| (Real.sqrt M)
  set v := min |b| (Real.sqrt M)
  have hu0 : 0 ≤ u := le_min (abs_nonneg _) (Real.sqrt_nonneg _)
  have hv0 : 0 ≤ v := le_min (abs_nonneg _) (Real.sqrt_nonneg _)
  have hu : u ≤ Real.sqrt M := min_le_right _ _
  have hv : v ≤ Real.sqrt M := min_le_right _ _
  have huv : |u - v| ≤ |a - b| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    exact max_le (abs_abs_sub_abs_le_abs_sub a b) (abs_nonneg _)
  rw [show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring, abs_mul, mul_comm]
  have : |u + v| ≤ 2 * Real.sqrt M := by
    rw [abs_of_nonneg (by positivity)]; linarith
  calc |u - v| * |u + v| ≤ |a - b| * (2 * Real.sqrt M) :=
        mul_le_mul huv this (abs_nonneg _) (abs_nonneg _)
    _ = 2 * Real.sqrt M * |a - b| := by ring

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- **Bounded convergence in measure for truncated squares**: if `fₙ → g` in `μ`-measure
(`μ` finite), then `∫ min(fₙ², M) dμ → ∫ min(g², M) dμ`. -/
theorem tendsto_integral_min_sq_of_tendstoInMeasure {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hfg : TendstoInMeasure μ f atTop g) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun n => ∫ x, min (f n x ^ 2) M ∂μ) atTop (𝓝 (∫ x, min (g x ^ 2) M ∂μ)) := by
  have hcont : Continuous fun s : ℝ => min (s ^ 2) M := (continuous_pow 2).min continuous_const
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, -, hms⟩ := (hfg.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => ?_)
    (integrable_const M) (fun n => ae_of_all _ fun x => ?_) ?_⟩
  · exact hcont.comp_aestronglyMeasurable (hf _)
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hM)]
    exact min_le_right _ _
  · filter_upwards [hms] with x hx
    exact (hcont.tendsto _).comp hx

end Trunc

/-! ### Problem 3.11.3 (i): the Lindeberg condition in probability -/

section InProbability

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {h : 𝒳 → ℝ → ℝ}

/-- The pointwise Lindeberg bound: for `ε²n ≥ 2M`,
`(s/√n)² 𝟙{|s/√n| > ε} ≤ 2n⁻¹(s² − min(s², M))`. -/
theorem indicator_sq_div_sqrt_le {ε M : ℝ} {n : ℕ} (hn : 0 < n) (hnM : 2 * M ≤ ε ^ 2 * n)
    (hε : 0 < ε) (s : ℝ) :
    {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (s / Real.sqrt n) ≤
      2 * ((n : ℝ)⁻¹ * (s ^ 2 - min (s ^ 2) M)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (s / Real.sqrt n) ^ 2 = s ^ 2 / n := by rw [div_pow, Real.sq_sqrt hn0.le]
  by_cases hmem : ε < |s / Real.sqrt n|
  · rw [indicator_of_mem (by exact hmem), hsq]
    have h1 : ε ^ 2 < s ^ 2 / n := by
      rw [← hsq, ← sq_abs (s / _)]
      exact pow_lt_pow_left₀ hmem hε.le two_ne_zero
    have h2 : ε ^ 2 * n < s ^ 2 := by rwa [lt_div_iff₀ hn0] at h1
    have h3 : s ^ 2 - min (s ^ 2) M ≥ s ^ 2 - M := by linarith [min_le_right (s ^ 2) M]
    rw [div_eq_inv_mul]
    have : 0 ≤ (n : ℝ)⁻¹ := by positivity
    nlinarith
  · rw [indicator_of_notMem (by exact hmem)]
    have : 0 ≤ s ^ 2 - min (s ^ 2) M := sub_nonneg.2 (min_le_left _ _)
    positivity

/-- **Problem 3.11.3 (i), the Lindeberg condition in probability** (p. 558): let `h` be jointly
measurable with `h ∈ L₂(P × λ)` (`λ` Lebesgue measure on `[0, 1]`) and `A = (P × λ)h²`. If
`Aₙ(1) = n⁻¹ ∑ᵢ h²(Xₙᵢ, i/n) → A` in `Pⁿ`-probability and `hₙ → h` in `P × λ`-measure
(`hₙ = stepApprox h n`), then for every `ε > 0` the random Lindeberg sums
`∑ᵢ (h(Xₙᵢ, i/n)/√n)² 𝟙{|h(Xₙᵢ, i/n)/√n| > ε}` tend to `0` in `Pⁿ`-probability.

The book's conclusion, "the Lindeberg condition holds", is read here in probability, plausibly
the intended reading. For the condition in expectation used in the proof of Lemma 3.11.16, the
assertion fails when (i) is read without the standing assumption (3.11.14)
(`exists_counterexample_lindeberg`, whose `h` cannot satisfy (3.11.14)), and also with
(3.11.14) (`exists_counterexample_lindeberg_of_arrayDifferentiableInQuadraticMean`).
Proof: for `ε²n ≥ 2M` the sum is at most
`2(Aₙ(1) − Tₙ)`, `Tₙ = n⁻¹ ∑ᵢ min(h²(Xₙᵢ, i/n), M)`; `Tₙ` is within `O_P(n^{-1/2})` of its mean
(Chebyshev), the mean `(P × λ) min(hₙ², M)` tends to `(P × λ) min(h², M)` (bounded convergence
in measure), and `A − (P × λ) min(h², M)` is small for large `M`. -/
theorem tendsto_measure_pi_lindebergSum_of_tendstoInMeasure
    (hhm : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (hA : ∀ δ > 0, Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {y | δ ≤ |(n : ℝ)⁻¹ * ∑ i, h (y i) ((((i : ℕ) : ℝ) + 1) / n) ^ 2 -
        ∫ z, Function.uncurry h z ^ 2 ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1)))|})
      atTop (𝓝 0))
    (hmeas : TendstoInMeasure (P.prod (volume.restrict (Icc (0 : ℝ) 1)))
      (fun n => Function.uncurry (stepApprox h n)) atTop (Function.uncurry h)) :
    ∀ ε > 0, ∀ δ > 0, Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {y | δ ≤ ∑ i, {s : ℝ | ε < |s|}.indicator (fun s => s ^ 2) (arrayScore h n i (y i))})
      atTop (𝓝 0) := by
  intro ε hε δ hδ
  set ν := P.prod (volume.restrict (Icc (0 : ℝ) 1)) with hν
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  set A := ∫ z, Function.uncurry h z ^ 2 ∂ν with hAdef
  set t : ∀ n, Fin n → ℝ := fun n i => (((i : ℕ) : ℝ) + 1) / n with ht
  -- Step 1: a truncation level `M`
  have htr : Tendsto (fun k : ℕ => ∫ z, min (Function.uncurry h z ^ 2) (k : ℝ) ∂ν) atTop
      (𝓝 A) := by
    refine tendsto_integral_of_dominated_convergence (fun z => Function.uncurry h z ^ 2)
      (fun k => ?_) (hh2.integrable_sq) (fun k => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => ?_)
    · exact (((continuous_pow 2).min continuous_const).measurable.comp hhm).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]
      exact min_le_left _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈Function.uncurry h z ^ 2⌉₊] with k hk
      exact (min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hk))).symm
  obtain ⟨k, hk1, hkA⟩ : ∃ k : ℕ, 1 ≤ k ∧
      A - ∫ z, min (Function.uncurry h z ^ 2) (k : ℝ) ∂ν < δ / 8 := by
    obtain ⟨k, hk⟩ := ((htr.const_sub A).eventually (gt_mem_nhds (by
      rw [sub_self]; positivity : A - A < δ / 8)) |>.and (eventually_ge_atTop 1)).exists
    exact ⟨k, hk.2, hk.1⟩
  set M : ℝ := (k : ℝ) with hMdef
  have hM0 : 0 ≤ M := Nat.cast_nonneg k
  set ψ : ℝ → ℝ := fun s => min (s ^ 2) M with hψ
  have hψm : Measurable ψ := ((continuous_pow 2).min continuous_const).measurable
  have hψ0 : ∀ s, 0 ≤ ψ s := fun s => le_min (sq_nonneg _) hM0
  have hψM : ∀ s, ψ s ≤ M := fun s => min_le_right _ _
  set τ := ∫ z, ψ (Function.uncurry h z) ∂ν with hτ
  -- Step 2: the means of the truncated sums
  have hE : Tendsto (fun n : ℕ => ∫ z, ψ (Function.uncurry (stepApprox h n) z) ∂ν) atTop
      (𝓝 τ) :=
    tendsto_integral_min_sq_of_tendstoInMeasure
      (fun n => (measurable_stepApprox hhm n).aestronglyMeasurable) hmeas hM0
  have hmean : ∀ n : ℕ, 0 < n → ∑ i : Fin n, ∫ x, ψ (h x (t n i)) ∂P =
      n * ∫ z, ψ (Function.uncurry (stepApprox h n) z) ∂ν := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have := integral_prod_natCeil_eq (P := P) hn (G := fun x s => ψ (h x s))
      (hψm.comp hhm) (fun x s => hψ0 _) fun i =>
        (integrable_const M).mono' ((hψm.comp (hhm.comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 _)]; exact hψM _)
    simp only [stepApprox, Function.uncurry] at this ⊢
    rw [this, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  -- Step 3: Chebyshev for the truncated sums
  have hcheb : Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {y | (n : ℝ) * (δ / 8) ≤ |∑ i, ψ (h (y i) (t n i)) - ∑ i, ∫ x, ψ (h x (t n i)) ∂P|})
      atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => ENNReal.ofReal (M ^ 2 / ((n : ℝ) * (δ / 8) ^ 2))) atTop
        (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have : Tendsto (fun n : ℕ => (n : ℝ) * (δ / 8) ^ 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
      have h2 := this.inv_tendsto_atTop.const_mul (M ^ 2)
      rw [mul_zero] at h2
      exact h2.congr fun n => (div_eq_mul_inv _ _).symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine (measure_pi_le_abs_sum_sub_le (P := fun _ : Fin n => P)
      (f := fun i x => ψ (h x (t n i)))
      (fun i => hψm.comp (hhm.comp (measurable_id.prodMk measurable_const)))
      (fun i => MemLp.of_bound (hψm.comp (hhm.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable M
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 _)]; exact hψM _))
      (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum : ∑ i : Fin n, ∫ x, ψ (h x (t n i)) ^ 2 ∂P ≤ n * M ^ 2 := by
      have : ∀ i : Fin n, ∫ x, ψ (h x (t n i)) ^ 2 ∂P ≤ M ^ 2 := fun i => by
        refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
          (integrable_const (M ^ 2)) (ae_of_all _ fun x => ?_)).trans (by simp)
        exact pow_le_pow_left₀ (hψ0 _) (hψM _) 2
      refine (Finset.sum_le_sum fun i _ => this i).trans ?_
      simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∑ i : Fin n, ∫ x, ψ (h x (t n i)) ^ 2 ∂P) * ((n : ℝ) * (δ / 8) ^ 2)
        ≤ (n * M ^ 2) * ((n : ℝ) * (δ / 8) ^ 2) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = M ^ 2 * ((n : ℝ) * (δ / 8)) ^ 2 := by ring
  -- Step 4: combine
  have hsum0 := (hA (δ / 8) (by positivity)).add hcheb
  rw [add_zero] at hsum0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0
    (Eventually.of_forall fun _ => zero_le) ?_
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 * M ≤ ε ^ 2 * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 1, hlarge, (hE.eventually (Metric.ball_mem_nhds τ
    (by positivity : (0 : ℝ) < δ / 8)))] with n hn hnM hEn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq] at hy ⊢
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [hmean n hn] at h2
  have hEn' : |∫ z, ψ (Function.uncurry (stepApprox h n) z) ∂ν - τ| < δ / 8 := by
    simpa [Real.dist_eq] using hEn
  -- the pointwise bound
  have hpt : ∑ i, {s : ℝ | ε < |s|}.indicator (fun s => s ^ 2) (arrayScore h n i (y i)) ≤
      2 * ((n : ℝ)⁻¹ * ∑ i, h (y i) (t n i) ^ 2 - (n : ℝ)⁻¹ * ∑ i, ψ (h (y i) (t n i))) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact indicator_sq_div_sqrt_le hn hnM hε _
  have hA1 := (abs_lt.1 h1).2
  have hT := (abs_lt.1 h2).1
  have hE1 := (abs_lt.1 hEn').1
  have hT' : n * (∫ z, ψ (Function.uncurry (stepApprox h n) z) ∂ν) - n * (δ / 8) <
      ∑ i, ψ (h (y i) (t n i)) := by linarith
  have hT'' : ∫ z, ψ (Function.uncurry (stepApprox h n) z) ∂ν - δ / 8 <
      (n : ℝ)⁻¹ * ∑ i, ψ (h (y i) (t n i)) := by
    rw [lt_inv_mul_iff₀ hn0]; linarith
  have hkA' : A - τ < δ / 8 := hkA
  linarith

end InProbability

/-! ### Problem 3.11.3 (i) fails for the Lindeberg condition in expectation -/

section Counterexample

/-- The spike times `τₖ = 1 − 2^{−(k+1)}`. -/
noncomputable def spikeTime (k : ℕ) : ℝ := 1 - ((2 : ℝ) ^ (k + 1))⁻¹

/-- The spike widths `wₖ = 4^{−(k+1)}`. -/
noncomputable def spikeWidth (k : ℕ) : ℝ := ((4 : ℝ) ^ (k + 1))⁻¹

/-- The centred spike `sₖ = 4^{k+1}(𝟙_{[0, wₖ/2)} − 𝟙_{[wₖ/2, wₖ)})`. -/
noncomputable def spike (k : ℕ) (x : ℝ) : ℝ :=
  (4 : ℝ) ^ (k + 1) * ((Ico 0 (spikeWidth k / 2)).indicator 1 x -
    (Ico (spikeWidth k / 2) (spikeWidth k)).indicator 1 x)

/-- The function `h(x, t) = sₖ(x)` for `t = τₖ`, `h(x, t) = 0` for `t ∉ {τₖ}`. -/
noncomputable def spikeFun (x t : ℝ) : ℝ := ∑' k, if t = spikeTime k then spike k x else 0

/-- The uniform law on `[0, 1]`. -/
noncomputable abbrev spikeUniform : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure spikeUniform := ⟨by simp⟩

theorem spikeWidth_pos (k : ℕ) : 0 < spikeWidth k := by unfold spikeWidth; positivity

theorem spikeWidth_le_one (k : ℕ) : spikeWidth k ≤ 1 := by
  unfold spikeWidth
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem spikeTime_strictMono : StrictMono spikeTime := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  unfold spikeTime
  have : ((2 : ℝ) ^ (k + 1 + 1))⁻¹ < ((2 : ℝ) ^ (k + 1))⁻¹ :=
    inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  linarith

theorem spikeFun_eq_of_eq {x t : ℝ} {k : ℕ} (ht : t = spikeTime k) : spikeFun x t = spike k x := by
  rw [spikeFun, tsum_eq_single k fun m hm => ite_eq_right ?_, ite_eq_left ht]
  rw [ht]; exact fun h => hm (spikeTime_strictMono.injective h).symm

theorem spikeFun_eq_zero {x t : ℝ} (ht : t ∉ range spikeTime) : spikeFun x t = 0 := by
  rw [spikeFun]
  convert tsum_zero with k
  exact ite_eq_right fun h => ht ⟨k, h.symm⟩

theorem measurable_spike (k : ℕ) : Measurable (spike k) :=
  measurable_const.mul (((measurable_const.indicator measurableSet_Ico)).sub
    (measurable_const.indicator measurableSet_Ico))

theorem hasSum_spikeFun (x t : ℝ) :
    HasSum (fun k => if t = spikeTime k then spike k x else 0) (spikeFun x t) := by
  by_cases ht : t ∈ range spikeTime
  · obtain ⟨k, rfl⟩ := ht
    rw [spikeFun_eq_of_eq rfl]
    convert hasSum_single (f := fun m => if spikeTime k = spikeTime m then spike m x else 0) k
      (fun m hm => ite_eq_right fun h => hm (spikeTime_strictMono.injective h).symm) using 1
    simp
  · rw [spikeFun_eq_zero ht]
    convert hasSum_zero with k
    exact ite_eq_right fun h => ht ⟨k, h.symm⟩

theorem measurable_spikeFun : Measurable (Function.uncurry spikeFun) := by
  refine measurable_of_tendsto_metrizable (f := fun N z => ∑ k ∈ Finset.range N,
    if z.2 = spikeTime k then spike k z.1 else 0) (fun N => ?_) ?_
  · refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ ((measurable_spike k).comp
      measurable_fst) measurable_const
    exact (measurableSet_singleton _).preimage measurable_snd
  · exact tendsto_pi_nhds.2 fun z => (hasSum_spikeFun z.1 z.2).tendsto_sum_nat

theorem spike_sq (k : ℕ) (x : ℝ) :
    spike k x ^ 2 = (Ico 0 (spikeWidth k)).indicator (fun _ => (16 : ℝ) ^ (k + 1)) x := by
  have hw := spikeWidth_pos k
  have h16 : (16 : ℝ) ^ (k + 1) = ((4 : ℝ) ^ (k + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  by_cases h1 : x ∈ Ico 0 (spikeWidth k / 2)
  · have h2 : x ∉ Ico (spikeWidth k / 2) (spikeWidth k) := fun h => by
      linarith [h.1, h1.2]
    have h3 : x ∈ Ico 0 (spikeWidth k) := ⟨h1.1, by linarith [h1.2]⟩
    simp [spike, h1, h2, h3, h16]
  · by_cases h2 : x ∈ Ico (spikeWidth k / 2) (spikeWidth k)
    · have h3 : x ∈ Ico 0 (spikeWidth k) := ⟨by linarith [h2.1], h2.2⟩
      simp [spike, h1, h2, h3, h16]
    · have h3 : x ∉ Ico 0 (spikeWidth k) := fun h => by
        by_cases hx : x < spikeWidth k / 2
        · exact h1 ⟨h.1, hx⟩
        · exact h2 ⟨not_lt.1 hx, h.2⟩
      simp [spike, h1, h2, h3]

theorem spike_eq_zero_of_notMem {k : ℕ} {x : ℝ} (hx : x ∉ Ico 0 (spikeWidth k)) :
    spike k x = 0 := by
  have := spike_sq k x
  rw [indicator_of_notMem hx] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 this

theorem spikeUniform_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    spikeUniform (Ico a b) = ENNReal.ofReal (b - a) := by
  rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.2, Real.volume_Ico]
  exact fun x hx => ⟨ha.trans hx.1, hx.2.le.trans hb⟩

theorem integral_spike (k : ℕ) : ∫ x, spike k x ∂spikeUniform = 0 := by
  have hw := spikeWidth_pos k
  have hw1 := spikeWidth_le_one k
  simp only [spike]
  rw [integral_const_mul, integral_sub, integral_indicator_one measurableSet_Ico,
    integral_indicator_one measurableSet_Ico, measureReal_def, measureReal_def,
    spikeUniform_Ico le_rfl (by linarith), spikeUniform_Ico (by linarith) hw1]
  · rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  · exact (integrable_const 1).indicator measurableSet_Ico
  · exact (integrable_const 1).indicator measurableSet_Ico

theorem spikeUniform_spikeSet_le (k : ℕ) :
    spikeUniform (Ico 0 (spikeWidth k)) ≤ (2⁻¹ : ℝ≥0∞) ^ k * (2⁻¹ : ℝ≥0∞) ^ k := by
  rw [spikeUniform_Ico le_rfl (spikeWidth_le_one k), sub_zero, ← mul_pow,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [spikeWidth, ← inv_pow, pow_succ]
  have : (0 : ℝ) < (4⁻¹ : ℝ) ^ k := by positivity
  norm_num

/-! #### The hypotheses of Problem 3.11.3 (i) -/

theorem spikeFun_ae_eq_zero :
    Function.uncurry spikeFun =ᵐ[spikeUniform.prod spikeUniform] 0 := by
  have hnull : (spikeUniform.prod spikeUniform) (univ ×ˢ range spikeTime) = 0 := by
    rw [Measure.prod_prod, (countable_range spikeTime).measure_zero, mul_zero]
  refine measure_mono_null (fun z hz => ?_) hnull
  refine ⟨mem_univ _, ?_⟩
  by_contra ht
  exact hz (spikeFun_eq_zero ht)

theorem memLp_spikeFun : MemLp (Function.uncurry spikeFun) 2 (spikeUniform.prod spikeUniform) :=
  MemLp.zero.ae_eq spikeFun_ae_eq_zero.symm

theorem integral_spikeFun_sq :
    ∫ z, Function.uncurry spikeFun z ^ 2 ∂(spikeUniform.prod spikeUniform) = 0 :=
  integral_eq_zero_of_ae (spikeFun_ae_eq_zero.mono fun z hz => by simp [hz])

theorem integral_spikeFun (t : ℝ) : ∫ x, spikeFun x t ∂spikeUniform = 0 := by
  by_cases ht : t ∈ range spikeTime
  · obtain ⟨k, rfl⟩ := ht
    simp_rw [spikeFun_eq_of_eq rfl]
    exact integral_spike k
  · simp [spikeFun_eq_zero ht]

theorem exists_abs_spikeFun_le (t : ℝ) : ∃ C, ∀ x, |spikeFun x t| ≤ C := by
  by_cases ht : t ∈ range spikeTime
  · obtain ⟨k, rfl⟩ := ht
    refine ⟨(4 : ℝ) ^ (k + 1), fun x => ?_⟩
    rw [spikeFun_eq_of_eq rfl, ← Real.sqrt_sq_eq_abs, spike_sq]
    by_cases hx : x ∈ Ico 0 (spikeWidth k)
    · rw [indicator_of_mem hx, show (16 : ℝ) ^ (k + 1) = ((4 : ℝ) ^ (k + 1)) ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
    · rw [indicator_of_notMem hx, Real.sqrt_zero]; positivity
  · exact ⟨0, fun x => by simp [spikeFun_eq_zero ht]⟩

/-- The set of times where `⌈nt⌉₊/n` equals a given `c` has Lebesgue measure at most `1/n` in
`[0, 1]`. -/
theorem spikeUniform_natCeil_div_eq_le {n : ℕ} (hn : 0 < n) (c : ℝ) :
    spikeUniform {t | (⌈(n : ℝ) * t⌉₊ : ℝ) / n = c} ≤ ENNReal.ofReal (1 / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Measure.restrict_apply' measurableSet_Icc]
  by_cases hne : ({t : ℝ | (⌈(n : ℝ) * t⌉₊ : ℝ) / n = c} ∩ Icc 0 1).Nonempty
  · obtain ⟨t₀, ht₀, -⟩ := hne
    set j := ⌈(n : ℝ) * t₀⌉₊
    refine (measure_mono (μ := volume) (t := Icc (((j : ℝ) - 1) / n) ((j : ℝ) / n))
      fun t ht => ?_).trans (by rw [Real.volume_Icc]; ring_nf; rfl)
    obtain ⟨htc, ht0, -⟩ := ht
    have hj : ⌈(n : ℝ) * t⌉₊ = j := by
      have h1 : (⌈(n : ℝ) * t⌉₊ : ℝ) / n = (j : ℝ) / n := htc.trans ht₀.symm
      exact_mod_cast (div_left_inj' hn0.ne').1 h1
    have hle : (n : ℝ) * t ≤ j := hj ▸ Nat.le_ceil _
    have hlt : (j : ℝ) < n * t + 1 := hj ▸ Nat.ceil_lt_add_one (by positivity)
    constructor
    · rw [div_le_iff₀ hn0]; linarith
    · rw [le_div_iff₀ hn0]; linarith
  · rw [not_nonempty_iff_eq_empty.1 hne, measure_empty]; exact zero_le

/-- `hₙ → h` in `P × λ`-measure for the spike function (both sides are `0` off a set of measure
at most `2/n`). -/
theorem tendstoInMeasure_stepApprox_spikeFun :
    TendstoInMeasure (spikeUniform.prod spikeUniform)
      (fun n => Function.uncurry (stepApprox spikeFun n)) atTop (Function.uncurry spikeFun) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  set ν := spikeUniform.prod spikeUniform
  have hbound : ∀ n : ℕ, 0 < n → ν {z | ε ≤ dist (Function.uncurry (stepApprox spikeFun n) z)
      (Function.uncurry spikeFun z)} ≤ ENNReal.ofReal (1 / n) * 2 := by
    intro n hn
    have hsub : {z | ε ≤ dist (Function.uncurry (stepApprox spikeFun n) z)
        (Function.uncurry spikeFun z)} ⊆
        (⋃ k, Ico 0 (spikeWidth k) ×ˢ {t | (⌈(n : ℝ) * t⌉₊ : ℝ) / n = spikeTime k}) ∪
          {z | Function.uncurry spikeFun z ≠ 0} := by
      intro z hz
      by_cases h0 : Function.uncurry spikeFun z = 0
      · left
        have hs : stepApprox spikeFun n z.1 z.2 ≠ 0 := fun hs => by
          simp only [mem_ofPred_eq] at hz
          simp only [Function.uncurry, hs] at hz h0
          rw [h0, dist_self] at hz
          linarith
        by_cases hr : (⌈(n : ℝ) * z.2⌉₊ : ℝ) / n ∈ range spikeTime
        · obtain ⟨k, hk⟩ := hr
          refine mem_iUnion.2 ⟨k, ⟨?_, hk.symm⟩⟩
          by_contra hx
          exact hs (by rw [stepApprox, spikeFun_eq_of_eq hk.symm, spike_eq_zero_of_notMem hx])
        · exact absurd (by rw [stepApprox, spikeFun_eq_zero hr]) hs
      · exact Or.inr h0
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    have hN : ν {z | Function.uncurry spikeFun z ≠ 0} = 0 := by
      have := spikeFun_ae_eq_zero
      rw [Filter.EventuallyEq, ae_iff] at this
      simpa using this
    rw [hN, add_zero]
    · refine (measure_iUnion_le _).trans ?_
      simp only [ν, Measure.prod_prod]
      calc ∑' k, spikeUniform (Ico 0 (spikeWidth k)) *
            spikeUniform {t | (⌈(n : ℝ) * t⌉₊ : ℝ) / n = spikeTime k}
          ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * ENNReal.ofReal (1 / n) := by
            refine ENNReal.tsum_le_tsum fun k => mul_le_mul' ?_
              (spikeUniform_natCeil_div_eq_le hn _)
            refine (spikeUniform_spikeSet_le k).trans ?_
            exact mul_le_of_le_one_right' (pow_le_one₀ zero_le (by norm_num))
        _ = ENNReal.ofReal (1 / n) * 2 := by
            rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
              inv_inv, mul_comm]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / n) * 2) atTop (𝓝 0) := by
    rw [← zero_mul (2 : ℝ≥0∞), ← ENNReal.ofReal_zero]
    exact ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal tendsto_one_div_atTop_nhds_zero_nat)
      (Or.inr ENNReal.ofNat_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hbound n hn

theorem sixteen_pow_eq (k : ℕ) :
    (16 : ℝ) ^ (k + 1) = (4 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) := by
  rw [← mul_pow, ← mul_pow]; norm_num

/-- `Aₙ(1) → A(1) = 0` in probability for the spike function. -/
theorem tendsto_measure_pi_spikeFun_sq :
    ∀ δ > 0, Tendsto (fun n => Measure.pi (fun _ : Fin n => spikeUniform)
      {y | δ ≤ |(n : ℝ)⁻¹ * ∑ i, spikeFun (y i) ((((i : ℕ) : ℝ) + 1) / n) ^ 2 -
        ∫ z, Function.uncurry spikeFun z ^ 2 ∂(spikeUniform.prod spikeUniform)|}) atTop (𝓝 0) := by
  intro δ hδ
  rw [integral_spikeFun_sq, ENNReal.tendsto_nhds_zero]
  intro η hη
  have hKt : Tendsto (fun K : ℕ => (2⁻¹ : ℝ≥0∞) ^ K * 2) atTop (𝓝 0) := by
    rw [← zero_mul (2 : ℝ≥0∞)]
    exact ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num)) (Or.inr ENNReal.ofNat_ne_top)
  obtain ⟨K, hK⟩ := (hKt.eventually (gt_mem_nhds hη)).exists
  have hn : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * (K * (16 : ℝ) ^ K) < δ := by
    have := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      ((K : ℝ) * (16 : ℝ) ^ K)
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds hδ)
  filter_upwards [hn, eventually_ge_atTop 1] with n hnδ hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set t : Fin n → ℝ := fun i => (((i : ℕ) : ℝ) + 1) / n with ht
  have htinj : Function.Injective t := by
    intro i j hij
    simp only [ht] at hij
    rw [div_left_inj' hn0.ne', add_left_inj] at hij
    exact Fin.ext (by exact_mod_cast hij)
  set D : Fin n → Set ℝ := fun i =>
    ⋃ k, if K ≤ k ∧ t i = spikeTime k then Ico 0 (spikeWidth k) else ∅ with hD
  have hDm : ∀ i, MeasurableSet (D i) := fun i => MeasurableSet.iUnion fun k => by
    split_ifs
    exacts [measurableSet_Ico, MeasurableSet.empty]
  refine (measure_mono (t := {y | ∃ i, y i ∈ D i}) fun y hy => ?_).trans
    ((measure_pi_exists_mem_le_sum hDm).trans ?_)
  · -- off the bad event, `Aₙ(1) ≤ n⁻¹ K 16^K < δ`
    by_contra hall
    simp only [mem_ofPred_eq, not_exists] at hall hy
    have hpt : ∀ i, spikeFun (y i) (t i) ^ 2 ≤
        if ∃ k < K, t i = spikeTime k then (16 : ℝ) ^ K else 0 := by
      intro i
      by_cases hr : t i ∈ range spikeTime
      · obtain ⟨k, hk⟩ := hr
        rw [spikeFun_eq_of_eq hk.symm, spike_sq]
        by_cases hkK : K ≤ k
        · have hx : y i ∉ Ico 0 (spikeWidth k) := fun hx => hall i (mem_iUnion.2 ⟨k, by
            rw [ite_eq_left ⟨hkK, hk.symm⟩]; exact hx⟩)
          rw [indicator_of_notMem hx]
          split_ifs <;> positivity
        · rw [ite_eq_left ⟨k, by omega, hk.symm⟩]
          refine (indicator_le_self' fun _ _ => by positivity) _ |>.trans ?_
          exact pow_le_pow_right₀ (by norm_num) (by omega)
      · rw [spikeFun_eq_zero hr]
        split_ifs <;> simp
    have hcard : (Finset.univ.filter fun i : Fin n => ∃ k < K, t i = spikeTime k).card ≤ K := by
      refine (Finset.card_le_card_of_injOn t (t := (Finset.range K).image spikeTime)
        (fun i hi => ?_) htinj.injOn).trans (Finset.card_image_le.trans (Finset.card_range K).le)
      obtain ⟨k, hk, hki⟩ := (Finset.mem_filter.1 hi).2
      exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, hki.symm⟩
    have hsum : ∑ i, spikeFun (y i) (t i) ^ 2 ≤ K * (16 : ℝ) ^ K := by
      refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ i, spikeFun (y i) (t i) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rw [sub_zero, abs_of_nonneg hnn] at hy
    have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn0.le)
    linarith
  · -- the probability of the bad event
    calc ∑ i, spikeUniform (D i)
        ≤ ∑ i, ∑' k, spikeUniform (if K ≤ k ∧ t i = spikeTime k then Ico 0 (spikeWidth k)
            else ∅) := Finset.sum_le_sum fun i _ => measure_iUnion_le _
      _ = ∑' k, ∑ i, spikeUniform (if K ≤ k ∧ t i = spikeTime k then Ico 0 (spikeWidth k)
            else ∅) := (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
      _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ K * (2⁻¹ : ℝ≥0∞) ^ k := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          by_cases hKk : K ≤ k
          · have hle : ∑ i, spikeUniform (if K ≤ k ∧ t i = spikeTime k then Ico 0 (spikeWidth k)
                else ∅) ≤ spikeUniform (Ico 0 (spikeWidth k)) := by
              by_cases hex : ∃ i₀, t i₀ = spikeTime k
              · obtain ⟨i₀, hi₀⟩ := hex
                have hiff : ∀ i, (K ≤ k ∧ t i = spikeTime k) ↔ i = i₀ := fun i =>
                  ⟨fun h => htinj (h.2.trans hi₀.symm), fun h => ⟨hKk, h ▸ hi₀⟩⟩
                simp_rw [hiff, apply_ite spikeUniform, measure_empty]
                rw [Finset.sum_ite_eq']
                simp
              · simp_rw [not_exists] at hex
                simp [hex]
            refine hle.trans ((spikeUniform_spikeSet_le k).trans ?_)
            exact mul_le_mul_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hKk) _
          · simp [hKk]
      _ = (2⁻¹ : ℝ≥0∞) ^ K * 2 := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      _ ≤ η := hK.le

/-- At `n = 2^{k+1}` the Lindeberg sum (in expectation, `ε = 1`) of the spike function is at
least `2^{k+1}`: the grid point `(n − 1)/n = τₖ` alone contributes `n⁻¹ 16^{k+1} wₖ`. -/
theorem lindebergSum_spikeFun_ge (k : ℕ) :
    (2 : ℝ) ^ (k + 1) ≤ ∑ i : Fin (2 ^ (k + 1)), ∫ x, {y : ℝ | 1 < |y|}.indicator
      (fun y => y ^ 2) (arrayScore spikeFun (2 ^ (k + 1)) i x) ∂spikeUniform := by
  set n := 2 ^ (k + 1) with hndef
  have hn2 : 2 ≤ n := by
    rw [hndef]; calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnR : (n : ℝ) = (2 : ℝ) ^ (k + 1) := by rw [hndef]; push_cast; rfl
  have hn0 : (0 : ℝ) < n := by rw [hnR]; positivity
  set i₀ : Fin n := ⟨n - 2, by omega⟩
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => integral_nonneg fun x =>
    indicator_nonneg (fun y _ => sq_nonneg y) _) (Finset.mem_univ i₀))
  have hti : (((i₀ : ℕ) : ℝ) + 1) / n = spikeTime k := by
    simp only [i₀, spikeTime]
    rw [Nat.cast_sub hn2, ← hnR]
    field_simp
    ring
  have hw := spikeWidth_pos k
  have hpt : ∀ x, {y : ℝ | 1 < |y|}.indicator (fun y => y ^ 2) (arrayScore spikeFun n i₀ x) =
      (Ico 0 (spikeWidth k)).indicator (fun _ => (16 : ℝ) ^ (k + 1) / n) x := by
    intro x
    have harr : arrayScore spikeFun n i₀ x = spike k x / Real.sqrt n := by
      rw [arrayScore, spikeFun_eq_of_eq hti]
    have hsq : (spike k x / Real.sqrt n) ^ 2 =
        (Ico 0 (spikeWidth k)).indicator (fun _ => (16 : ℝ) ^ (k + 1) / n) x := by
      rw [div_pow, Real.sq_sqrt hn0.le, spike_sq]
      by_cases hx : x ∈ Ico 0 (spikeWidth k)
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_div]
    rw [harr]
    by_cases hx : x ∈ Ico 0 (spikeWidth k)
    · have hgt : 1 < |spike k x / Real.sqrt n| := by
        rw [← one_lt_sq_iff_one_lt_abs, hsq, indicator_of_mem hx, one_lt_div hn0, hnR,
          sixteen_pow_eq]
        have h1 : (1 : ℝ) ≤ 4 ^ (k + 1) := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) < 2 ^ (k + 1) := one_lt_pow₀ (by norm_num) (by omega)
        have h3 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
        have h4 : (2 : ℝ) ^ (k + 1) * 2 ^ (k + 1) ≤
            4 ^ (k + 1) * 2 ^ (k + 1) * 2 ^ (k + 1) := by
          rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) h1
        nlinarith
      rw [indicator_of_mem (by exact hgt), hsq]
    · rw [indicator_of_notMem hx, spike_eq_zero_of_notMem hx, zero_div,
        indicator_of_notMem (by simp)]
  simp_rw [hpt]
  rw [integral_indicator_const _ measurableSet_Ico, measureReal_def,
    spikeUniform_Ico le_rfl (spikeWidth_le_one k), sub_zero, ENNReal.toReal_ofReal hw.le, hnR,
    sixteen_pow_eq, smul_eq_mul, spikeWidth]
  have : (0 : ℝ) < 4 ^ (k + 1) := by positivity
  have : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  field_simp
  rfl

/-- **The Lindeberg condition in expectation fails for the spike function.** -/
theorem not_lindeberg_spikeFun :
    ¬ ∀ ε > 0, Tendsto (fun n => ∑ i, ∫ x, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2)
      (arrayScore spikeFun n i x) ∂spikeUniform) atTop (𝓝 0) := by
  intro h
  have hg : Tendsto (fun k : ℕ => 2 ^ (k + 1)) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k + 1)).le)
      (tendsto_add_atTop_nat 1)
  obtain ⟨k, hk⟩ := ((h 1 one_pos).comp hg |>.eventually (gt_mem_nhds one_pos)).exists
  have h1 := lindebergSum_spikeFun_ge k
  have h2 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
  simp only [Function.comp_apply] at hk
  linarith

/-- **Problem 3.11.3 (i), read without (3.11.14), fails for the Lindeberg condition in
expectation** (p. 558, with the condition of the proof of Lemma 3.11.16, p. 556). This is a
statement about one reading, not a book error: the standing assumption (3.11.14) of §3.11.2 is
not imposed, and this `h` cannot satisfy it (the summands of (3.11.14) are at least of the order
of `n⁻¹ P h²(·, i/n)`, which is `2^{k+1}/4` at `n = 2^{k+1}`). With `P` the uniform law on
`[0, 1]` there is a
jointly measurable `h : ℝ × [0, 1] → ℝ` in `L₂(P × λ)`, with bounded, measurable, `P`-centred
slices `h(·, t)` for every `t`, such that `Aₙ(1) → A(1)` in probability and `hₙ → h` in
`P × λ`-measure, but `n⁻¹ ∑ᵢ P h²(·, i/n) 𝟙{|h(·, i/n)| > ε√n} ↛ 0` (for `ε = 1`). The
Lindeberg condition in probability does hold
(`tendsto_measure_pi_lindebergSum_of_tendstoInMeasure`). -/
theorem exists_counterexample_lindeberg :
    ∃ h : ℝ → ℝ → ℝ, Measurable (Function.uncurry h) ∧
      MemLp (Function.uncurry h) 2 (spikeUniform.prod spikeUniform) ∧
      (∀ t, Measurable fun x => h x t) ∧ (∀ t, ∃ C, ∀ x, |h x t| ≤ C) ∧
      (∀ t, ∫ x, h x t ∂spikeUniform = 0) ∧
      (∀ δ > 0, Tendsto (fun n => Measure.pi (fun _ : Fin n => spikeUniform)
        {y | δ ≤ |(n : ℝ)⁻¹ * ∑ i, h (y i) ((((i : ℕ) : ℝ) + 1) / n) ^ 2 -
          ∫ z, Function.uncurry h z ^ 2 ∂(spikeUniform.prod spikeUniform)|}) atTop (𝓝 0)) ∧
      TendstoInMeasure (spikeUniform.prod spikeUniform)
        (fun n => Function.uncurry (stepApprox h n)) atTop (Function.uncurry h) ∧
      ¬ ∀ ε > 0, Tendsto (fun n => ∑ i, ∫ x, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2)
        (arrayScore h n i x) ∂spikeUniform) atTop (𝓝 0) :=
  ⟨spikeFun, measurable_spikeFun, memLp_spikeFun,
    fun _ => measurable_spikeFun.comp (measurable_id.prodMk measurable_const),
    exists_abs_spikeFun_le, integral_spikeFun, tendsto_measure_pi_spikeFun_sq,
    tendstoInMeasure_stepApprox_spikeFun, not_lindeberg_spikeFun⟩

/-- Non-vacuity of `tendsto_measure_pi_lindebergSum_of_tendstoInMeasure`, degenerate case: the
spike function (a.e. zero) satisfies its hypotheses and fails the Lindeberg condition in
expectation. A non-degenerate example follows. -/
example : ∀ ε > 0, ∀ δ > 0, Tendsto (fun n => Measure.pi (fun _ : Fin n => spikeUniform)
    {y | δ ≤ ∑ i, {s : ℝ | ε < |s|}.indicator (fun s => s ^ 2) (arrayScore spikeFun n i (y i))})
    atTop (𝓝 0) :=
  tendsto_measure_pi_lindebergSum_of_tendstoInMeasure measurable_spikeFun memLp_spikeFun
    tendsto_measure_pi_spikeFun_sq tendstoInMeasure_stepApprox_spikeFun

/-- Non-vacuity of `tendsto_measure_pi_lindebergSum_of_tendstoInMeasure` with `h` not a.e.
zero: `h(x, t) = 2·𝟙{x ≤ 1/2} − 1` under the uniform law (`h² = 1`, so `Aₙ(1) = A(1) = 1`, and
`hₙ = h`). -/
example : ∀ ε > 0, ∀ δ > 0, Tendsto (fun n => Measure.pi (fun _ : Fin n => spikeUniform)
    {y | δ ≤ ∑ i, {s : ℝ | ε < |s|}.indicator (fun s => s ^ 2)
      (arrayScore (fun x (_ : ℝ) => 2 * (Iic (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) x - 1)
        n i (y i))}) atTop (𝓝 0) := by
  set g : ℝ → ℝ := fun x => 2 * (Iic (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) x - 1 with hg
  have hgm : Measurable g :=
    (measurable_const.mul (measurable_const.indicator measurableSet_Iic)).sub measurable_const
  have hg2 : ∀ x, g x ^ 2 = 1 := fun x => by
    by_cases hx : x ∈ Iic (1 / 2 : ℝ)
    · simp only [g]; rw [indicator_of_mem hx]; norm_num
    · simp only [g]; rw [indicator_of_notMem hx]; norm_num
  have hm : Measurable (Function.uncurry fun x (_ : ℝ) => g x) := hgm.comp measurable_fst
  refine tendsto_measure_pi_lindebergSum_of_tendstoInMeasure hm ?_ ?_ ?_
  · refine MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    have : |g z.1| = 1 := by rw [← Real.sqrt_sq_eq_abs, hg2, Real.sqrt_one]
    show ‖g z.1‖ ≤ 1
    rw [Real.norm_eq_abs, this]
  · intro δ hδ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
    have hA : ∫ z, Function.uncurry (fun x (_ : ℝ) => g x) z ^ 2
        ∂(spikeUniform.prod spikeUniform) = 1 := by
      simp only [Function.uncurry, hg2]; simp
    have hset : {y : Fin n → ℝ | δ ≤ |(n : ℝ)⁻¹ * ∑ i, g (y i) ^ 2 -
        ∫ z, Function.uncurry (fun x (_ : ℝ) => g x) z ^ 2 ∂(spikeUniform.prod spikeUniform)|} =
        ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
      simp only [mem_ofPred_eq, hA, hg2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn0, sub_self, abs_zero] at hy
      exact absurd hy (not_le.2 hδ)
    rw [hset, measure_empty]
  · intro ε hε
    refine tendsto_const_nhds.congr fun n => ?_
    have : {z : ℝ × ℝ | ε ≤ edist (Function.uncurry (stepApprox (fun x (_ : ℝ) => g x) n) z)
        (Function.uncurry (fun x (_ : ℝ) => g x) z)} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
      simp only [mem_ofPred_eq, Function.uncurry, stepApprox, edist_self] at hz
      exact absurd hz (not_le.2 hε)
    rw [this, measure_empty]

end Counterexample

end EmpiricalProcess
