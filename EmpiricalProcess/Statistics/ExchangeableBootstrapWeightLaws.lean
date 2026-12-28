/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ExchangeableBootstrapExamples
import EmpiricalProcess.Statistics.BayesianBootstrap

/-!
# More weight laws satisfying the library's form of the conditions (3.7.8)

van der Vaart and Wellner (2023), §3.7.2 (pp. 500–504): the conditions (3.7.8) (p. 500) for the
renormalized i.i.d. weights of Example 3.7.9 (the Bayesian bootstrap) and the multinomial
subsampling weights of Example 3.7.11, Theorem 3.7.13 (first assertion, p. 501) for these weights
as a consequence of the library's exchangeable bootstrap theorem
(`IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_unconditional`), and Lemma 3.7.16 (p. 504)
in probability. Page numbers are printed pages.

## Main results

* `tendsto_lintegral_iSup_centeredWeights_of_tail_le_seq`: the maximum condition from tail bounds
  `Q n (|wᵢ − aₙ| > t) ≤ qₙ(t)` that may depend on `n`, with `∫₀^∞ qₙ^{1/2}` bounded and
  `n^{-1/2} ∫₀^∞ min(1, n qₙ) → 0`; `tendsto_measure_abs_comp_sub_of_continuousAt`: convergence
  in probability is preserved by maps continuous at the limit.
* **Example 3.7.9.** `bayesWeightLaw R n`, the law of `Wᵢ = Yᵢ/Ȳ` for i.i.d. `Yᵢ ~ R`.
  `pi_measure_mean_le_half_le` is the Chernoff bound `P(Ȳ ≤ m/2) ≤ e^{−κ n}` for `Y ≥ 0`,
  `m = E Y`, `κ = m²/(8(E Y² + 1))`; `bayesWeightLaw_tail_le` gives the tail bound
  `P(Wᵢ > t) ≤ e^{−κ t} + P(Y > m t/2)`, uniform in `n`; `bayesWeightLaw_conditions` gives the
  conditions with `c² = E Y²/m² − 1 = var Y/m²`;
  `IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_bayes` is Theorem 3.7.13 for these
  weights, `exchCondLaw_bayesWeightLaw` identifies the process with the Bayesian bootstrap
  process `bayesBootProc` when `ȳ ≠ 0`, and
  `exists_tendsto_measure_dBL_bayes_expMeasure_ratHalfLine` is a non-vacuity instance with
  standard exponential `Y` (`c = 1`).
* **Example 3.7.11.** `subsampleWeightLaw k n`, the law of `√(n/k) (M₁, …, Mₙ)` for a
  multinomial `(k; 1/n, …, 1/n)` vector. For `k ≤ n`, `subsampleWeightLaw_tail_le_of_le`:
  `P(√(n/k) Mᵢ > t) ≤ e^e (k/n) e^{−√(k/n) t}`; for `k > n`,
  `subsampleWeightLaw_tail_le_of_lt`: `P(|√(n/k) Mᵢ − √(k/n)| > t) ≤ 2e e^{−t}`. In both cases
  `∫₀^∞ q^{1/2} ≤ 2 e^{e/2} + 2 (2e)^{1/2}`, so the layer condition holds with a constant
  independent of `n` and `k`. `tendsto_subsampleWeightLaw_mean_sq` is the weak law
  `n⁻¹ ∑ (Wᵢ − W̄)² → 1`, and `subsampleWeightLaw_conditions` gives the conditions with `c = 1`
  when `kₙ → ∞`; `IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_subsample` is Theorem
  3.7.13 for these weights, with the non-vacuity instance
  `exists_tendsto_measure_dBL_subsample_ratHalfLine`.
* **Lemma 3.7.16, in probability.** `weightedMean_le_of_nonneg_sum` is the multiplier
  inequality with the Glivenko–Cantelli normalization `k⁻¹`;
  `tendsto_lintegral_weightedMean_of_tendsto_sumMean` gives `E‖∑ Wₙᵢ (δ_{Xᵢ} − P)‖_𝓕 → 0`, and
  `tendsto_measure_measure_wSup_centeredClass_gt` is the lemma in probability; the non-vacuity
  instance `tendsto_measure_measure_wSup_centeredClass_singleton_gt` treats a single bounded
  function.

## Deviations from the book

* As in `Statistics/ExchangeableBootstrapExamples.lean`, the first condition of (3.7.8),
  `supₙ ‖Wₙ₁ − W̄ₙ‖_{2,1} < ∞`, is replaced by the layer condition it implies, and the second is
  verified in expectation; both are derived from tail bounds of the shifted weights.
* Example 3.7.9 assumes `Y > 0`; here `Y ≥ 0` with `E Y > 0` and `‖Y‖_{2,1} < ∞`, and `c > 0`
  is not needed.
* Example 3.7.11: the weights are `√(n/k)` times the multinomial vector (the scaling for which
  `c = 1`); the weighted bootstrap process is then `√k (ℙ̂ₖ − ℙₙ)`. The uniform tail-domination
  route of `Statistics/ExchangeableBootstrapExamples.lean` fails when `k/n → 0` (the tail of
  `Wₙ₁` at `t ≈ √(n/k)` is of order `k/n`); the bounds here depend on `n`, and the integrality of
  the counts gives the factor `k/n` that keeps `∫₀^∞ qₙ^{1/2}` bounded. The third condition of
  (3.7.8) needs only `n → ∞` and `kₙ ≥ 1`; `kₙ → ∞` is used for the second.
* Lemma 3.7.16 is proved in probability, not almost surely, under hypotheses that the book
  derives from the Glivenko–Cantelli property, for a countable class and without
  exchangeability (see `tendsto_measure_measure_wSup_centeredClass_gt`).

## Not formalized

* The almost sure assertion of Lemma 3.7.16 (reverse martingale and Hewitt–Savage zero–one
  law). The book's proof works with the `L_r` form, `r < 1`, and never uses
  `P‖f − Pf‖_𝓕 < ∞`; both that bound and `E‖ℙₖ − P‖_𝓕 → 0`, the hypotheses used here, are
  implied by the Glivenko–Cantelli property under measurability, which is not formalized here.
* The identification of `exchProc` at the subsampling weights with an empirical bootstrap
  process of `k` draws, `√k (ℙ̂ₖ − ℙₙ)`; this identity is used informally in docstrings only.
* The measurability and almost sure clauses of Theorem 3.7.13 are proved in
  `Statistics/ExchangeableBootstrapAS.lean` (`ae_tendsto_dBL_exchCondLaw`, in the form of a
  null exceptional set of sample sequences; `condAsymptoticallyMeasurableAS_exchProc`,
  `condAsymptoticallyMeasurableOuterProb_exchProc`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Tools -/

section Tools

/-- `min(1, x) ≤ x^p` for `0 < p ≤ 1`. -/
private theorem min_one_le_rpow_of_le_one (x : ℝ≥0∞) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    min 1 x ≤ x ^ p := by
  rcases le_total x 1 with hx | hx
  · refine (min_le_right _ _).trans ?_
    calc x = x ^ (1 : ℝ) := (ENNReal.rpow_one x).symm
      _ ≤ x ^ p := ENNReal.rpow_le_rpow_of_exponent_ge hx hp1
  · exact (min_le_left _ _).trans (ENNReal.one_le_rpow hx hp0)

/-- `∫₀^∞ (C e^{−βt})^p dt = C^p / (p β)` for `C ≥ 0`, `β > 0`, `p > 0`. -/
theorem lintegral_ofReal_mul_exp_neg_rpow {C β p : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) (hp : 0 < p) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (C * Real.exp (-β * t)) ^ p =
      ENNReal.ofReal (C ^ p / (p * β)) := by
  have heq : ∀ t, ENNReal.ofReal (C * Real.exp (-β * t)) ^ p =
      ENNReal.ofReal (C ^ p * Real.exp (-(p * β) * t)) := by
    intro t
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
      Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]
    congr 3
    ring
  simp_rw [heq]
  have hint : IntegrableOn (fun t => C ^ p * Real.exp (-(p * β) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by positivity)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => by positivity),
    integral_const_mul, integral_exp_mul_Ioi (by nlinarith) 0]
  congr 1
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-- Rescaling `t ↦ a t`, `a > 0`, in an integral over `(0, ∞)`. -/
theorem setLIntegral_Ioi_comp_mul_left {H : ℝ → ℝ≥0∞} (hH : Measurable H) {a : ℝ}
    (ha : 0 < a) :
    ∫⁻ t in Ioi (0 : ℝ), H (a * t) = ENNReal.ofReal a⁻¹ * ∫⁻ t in Ioi (0 : ℝ), H t := by
  have e1 : ∫⁻ t in Ioi (0 : ℝ), H (a * t) = ∫⁻ t, (Ioi (0 : ℝ)).indicator H (a * t) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
        indicator_of_mem (show a * t ∈ Ioi (0 : ℝ) from mul_pos ha ht)]
    · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
        indicator_of_notMem (show a * t ∉ Ioi (0 : ℝ) from fun h =>
          ht (pos_of_mul_pos_right h ha.le))]
  rw [e1, ← lintegral_map (hH.indicator measurableSet_Ioi) (measurable_const_mul a),
    Real.map_volume_mul_left ha.ne', lintegral_smul_measure,
    lintegral_indicator measurableSet_Ioi, smul_eq_mul, abs_of_pos (inv_pos.2 ha)]

/-- **Convergence in probability is preserved by maps continuous at the limit**, for sequences
of random variables on varying probability spaces: if `Aₙ → a` and `Bₙ → b` in `μₙ`-probability
and `f` is continuous at `(a, b)`, then `f(Aₙ, Bₙ) → f(a, b)` in `μₙ`-probability. -/
theorem tendsto_measure_abs_comp_sub_of_continuousAt {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) {A B : ∀ n, Ω n → ℝ} {a b : ℝ}
    {f : ℝ → ℝ → ℝ} (hf : ContinuousAt (Function.uncurry f) (a, b))
    (hA : ∀ ε > 0, Tendsto (fun n => μ n {ω | ε < |A n ω - a|}) atTop (𝓝 0))
    (hB : ∀ ε > 0, Tendsto (fun n => μ n {ω | ε < |B n ω - b|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => μ n {ω | ε < |f (A n ω) (B n ω) - f a b|}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 hf ε hε
  have hsum := (hA (δ / 2) (by positivity)).add (hB (δ / 2) (by positivity))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => bot_le)
    (fun n => (measure_mono ?_).trans (measure_union_le _ _))
  intro ω hω
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  have hd : dist (A n ω, B n ω) (a, b) < δ := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor <;> linarith [hcon.1, hcon.2]
  have h := hδf hd
  rw [Real.dist_eq] at h
  simp only [Function.uncurry_apply_pair] at h
  linarith

/-- **Per-`n` tail domination gives the maximum condition** `n^{-1/2} E maxᵢ |Wₙᵢ − W̄ₙ| → 0`:
if `Q n (|wᵢ − aₙ| > t) ≤ qₙ(t)` for all `n`, `i` and `t > 0`, with
`∫₀^∞ qₙ(t)^{1/2} dt ≤ L < ∞` for all `n` and `n^{-1/2} ∫₀^∞ min(1, n qₙ(t)) dt → 0`. -/
theorem tendsto_lintegral_iSup_centeredWeights_of_tail_le_seq (Q : ∀ n : ℕ, Measure (Fin n → ℝ))
    [∀ n, IsProbabilityMeasure (Q n)] (a : ℕ → ℝ) (q : ℕ → ℝ → ℝ≥0∞)
    (hq : ∀ n (i : Fin n) t, 0 < t → Q n {w | t < |w i - a n|} ≤ q n t) {L : ℝ≥0∞}
    (hL : L ≠ ∞) (hLq : ∀ n, ∫⁻ t in Ioi 0, q n t ^ (2⁻¹ : ℝ) ≤ L)
    (hmin : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ t in Ioi 0, min 1 (n * q n t)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) atTop (𝓝 0) := by
  have hlim2 : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ * L) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const tendsto_ofReal_sqrt_inv (Or.inr hL)
  have hsum := hmin.add hlim2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n => bot_le) (fun n => ?_)
  calc (ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n
      ≤ (ENNReal.ofReal √(n : ℝ))⁻¹ * ((∫⁻ t in Ioi 0, min 1 (n * q n t)) +
          ∫⁻ t in Ioi 0, q n t ^ (2⁻¹ : ℝ)) :=
        mul_le_mul_right (lintegral_iSup_enorm_centeredWeights_le_of_tail_le (Q n) (a n)
          (hq n)) _
    _ ≤ (ENNReal.ofReal √(n : ℝ))⁻¹ * ((∫⁻ t in Ioi 0, min 1 (n * q n t)) + L) := by
        gcongr
        exact hLq n
    _ = _ := mul_add _ _ _

end Tools

/-! ### Example 3.7.9: renormalized i.i.d. weights -/

section Bayes

variable {n : ℕ}

/-- The renormalized weights `Wᵢ = yᵢ / ȳ`, `ȳ = n⁻¹ ∑ⱼ yⱼ` (Lean's `t / 0 = 0` gives `W = 0`
when `ȳ = 0`). -/
noncomputable def bayesWeights (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => y i / ((n : ℝ)⁻¹ * ∑ j, y j)

theorem measurable_bayesWeights : Measurable (bayesWeights (n := n)) := by
  unfold bayesWeights
  fun_prop

theorem bayesWeights_comp_perm (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    bayesWeights (y ∘ σ) = bayesWeights y ∘ σ := by
  funext i
  simp only [bayesWeights, Function.comp_apply]
  congr 2
  exact Equiv.sum_comp σ y

/-- **The renormalized i.i.d. weights** (Example 3.7.9, p. 501): the law on `ℝⁿ` of
`(Y₁/Ȳ, …, Yₙ/Ȳ)` for `Y₁, …, Yₙ` i.i.d. with law `R`. -/
noncomputable def bayesWeightLaw (R : Measure ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  (Measure.pi fun _ : Fin n => R).map bayesWeights

instance (R : Measure ℝ) [IsProbabilityMeasure R] (n : ℕ) :
    IsProbabilityMeasure (bayesWeightLaw R n) :=
  (Measure.isProbabilityMeasure_map_iff measurable_bayesWeights.aemeasurable).2 inferInstance

/-- The renormalized i.i.d. weights are exchangeable. -/
theorem isExchangeableLaw_bayesWeightLaw (R : Measure ℝ) [IsProbabilityMeasure R] (n : ℕ) :
    IsExchangeableLaw (bayesWeightLaw R n) := by
  intro σ
  have hσ : Measurable fun w : Fin n → ℝ => w ∘ σ :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  rw [bayesWeightLaw, Measure.map_map hσ measurable_bayesWeights]
  have : (fun w : Fin n → ℝ => w ∘ σ) ∘ bayesWeights = bayesWeights ∘ fun y => y ∘ σ := by
    funext y
    exact (bayesWeights_comp_perm y σ).symm
  rw [this, ← Measure.map_map measurable_bayesWeights hσ, isExchangeableLaw_pi R σ]

/-- `e^{−x} ≤ 1 − x + x²/2` for `x ≥ 0`. -/
private theorem exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hx
  have hq : 0 < 1 - x + x ^ 2 / 2 := by nlinarith
  have hprod : 1 ≤ (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2) := by nlinarith [sq_nonneg (x ^ 2)]
  have h1 : 1 ≤ Real.exp x * (1 - x + x ^ 2 / 2) :=
    hprod.trans (mul_le_mul_of_nonneg_right h hq.le)
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x), mul_comm]
  exact h1

/-- Coordinates of an i.i.d. vector inherit almost sure properties of the marginal law. -/
private theorem ae_pi_forall_of_ae (R : Measure ℝ) [IsProbabilityMeasure R] {p : ℝ → Prop}
    (hp : ∀ᵐ y ∂R, p y) : ∀ᵐ y ∂(Measure.pi fun _ : Fin n => R), ∀ j, p (y j) := by
  refine ae_all_iff.2 fun j => ?_
  have hmp := measurePreserving_eval (fun _ : Fin n => R) j
  exact ae_of_ae_map (measurable_pi_apply j).aemeasurable (by rw [hmp.map_eq]; exact hp)

/-- The exponential rate `κ = m² / (8 (E Y² + 1))` of the lower-tail bound for `Ȳ`. -/
noncomputable def lowerTailRate (R : Measure ℝ) : ℝ :=
  (∫ x, x ∂R) ^ 2 / (8 * (∫ x, x ^ 2 ∂R + 1))

private theorem integral_sq_nonneg (R : Measure ℝ) : 0 ≤ ∫ x, x ^ 2 ∂R :=
  integral_nonneg fun x => sq_nonneg x

theorem lowerTailRate_nonneg (R : Measure ℝ) : 0 ≤ lowerTailRate R :=
  div_nonneg (sq_nonneg _) (by linarith [integral_sq_nonneg R])

theorem lowerTailRate_pos (R : Measure ℝ) (hm : ∫ x, x ∂R ≠ 0) : 0 < lowerTailRate R :=
  div_pos (pow_pos (abs_pos.2 hm) 2 |>.trans_eq (sq_abs _))
    (by linarith [integral_sq_nonneg R])

/-- **A Chernoff lower-tail bound for the sample mean of nonnegative variables**: for
`Y₁, …, Yₙ` i.i.d. with law `R`, `Y ≥ 0`, `m = E Y ≥ 0` and `E Y² < ∞`,
`P(Ȳ ≤ m/2) ≤ exp(−κ n)` with `κ = m² / (8 (E Y² + 1))` (`lowerTailRate R`). -/
theorem pi_measure_mean_le_half_le (R : Measure ℝ) [IsProbabilityMeasure R]
    (hR0 : ∀ᵐ y ∂R, 0 ≤ y) (h2 : MemLp id 2 R) (hm : 0 ≤ ∫ x, x ∂R) (n : ℕ) :
    (Measure.pi fun _ : Fin n => R) {y | (n : ℝ)⁻¹ * ∑ j, y j ≤ (∫ x, x ∂R) / 2} ≤
      ENNReal.ofReal (Real.exp (-(lowerTailRate R * n))) := by
  set m := ∫ x, x ∂R with hmdef
  set s := ∫ x, x ^ 2 ∂R with hsdef
  have hs : 0 ≤ s := integral_nonneg fun x => sq_nonneg x
  set s' := s + 1 with hs'
  have hs'0 : 0 < s' := by positivity
  set l := m / (2 * s') with hl
  have hl0 : 0 ≤ l := by positivity
  set g : ℝ → ℝ := fun y => Real.exp (-l * y) with hg
  have hgm : Measurable g := by fun_prop
  have hg1 : ∀ᵐ y ∂R, ‖g y‖ ≤ 1 := by
    filter_upwards [hR0] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  have hgi : Integrable g R := (integrable_const (1 : ℝ)).mono' hgm.aestronglyMeasurable hg1
  set F : (Fin n → ℝ) → ℝ := fun y => Real.exp (l * n * m / 2) * ∏ j, g (y j) with hF
  have hFi : Integrable F (Measure.pi fun _ : Fin n => R) :=
    (Integrable.fintype_prod (f := fun _ : Fin n => g) fun _ => hgi).const_mul _
  have hFeq : ∀ y : Fin n → ℝ, F y = Real.exp (l * (n * m / 2 - ∑ j, y j)) := by
    intro y
    rw [hF, hg]
    simp only
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    simp only [← Finset.mul_sum]
    ring
  have hS : MeasurableSet {y : Fin n → ℝ | (n : ℝ)⁻¹ * ∑ j, y j ≤ m / 2} :=
    measurableSet_le (by fun_prop) measurable_const
  have hind : ∀ y : Fin n → ℝ, {y : Fin n → ℝ | (n : ℝ)⁻¹ * ∑ j, y j ≤ m / 2}.indicator 1 y ≤
      ENNReal.ofReal (F y) := by
    intro y
    by_cases hy : (n : ℝ)⁻¹ * ∑ j, y j ≤ m / 2
    · rw [Set.indicator_of_mem (show y ∈ {y : Fin n → ℝ | (n : ℝ)⁻¹ * ∑ j, y j ≤ m / 2}
        from hy), Pi.one_apply, ← ENNReal.ofReal_one, hFeq]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hl0 ?_))
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have := mul_le_mul_of_nonneg_left hy hn'.le
      rw [← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul] at this
      linarith
    · rw [Set.indicator_of_notMem (show y ∉ {y : Fin n → ℝ | (n : ℝ)⁻¹ * ∑ j, y j ≤ m / 2}
        from hy)]
      exact bot_le
  have hgint : ∫ y, g y ∂R ≤ Real.exp (-(l * m) + l ^ 2 * s' / 2) := by
    have h1 : Integrable (fun y : ℝ => y) R := h2.integrable one_le_two
    have h2' : Integrable (fun y : ℝ => y ^ 2) R := h2.integrable_sq
    have hle : ∫ y, g y ∂R ≤ ∫ y, (1 - l * y + l ^ 2 / 2 * y ^ 2) ∂R := by
      refine integral_mono_ae hgi (((integrable_const 1).sub (h1.const_mul l)).add
        (h2'.const_mul _)) ?_
      filter_upwards [hR0] with y hy
      have := exp_neg_le_one_sub_add_sq_div_two (mul_nonneg hl0 hy)
      rw [hg]
      simp only [neg_mul]
      nlinarith
    have hI : ∫ y, (1 - l * y + l ^ 2 / 2 * y ^ 2) ∂R = 1 - l * m + l ^ 2 / 2 * s := by
      rw [integral_add (f := fun y => 1 - l * y) (g := fun y => l ^ 2 / 2 * y ^ 2)
        ((integrable_const 1).sub (h1.const_mul l)) (h2'.const_mul _),
        integral_sub (f := fun _ => (1 : ℝ)) (g := fun y => l * y) (integrable_const 1)
          (h1.const_mul l), integral_const_mul, integral_const_mul]
      simp [hmdef, hsdef]
    rw [hI] at hle
    calc ∫ y, g y ∂R ≤ 1 - l * m + l ^ 2 / 2 * s := hle
      _ ≤ 1 + (-(l * m) + l ^ 2 * s' / 2) := by rw [hs']; nlinarith [sq_nonneg l]
      _ ≤ _ := by linarith [Real.add_one_le_exp (-(l * m) + l ^ 2 * s' / 2)]
  have hint : ∫ y, F y ∂(Measure.pi fun _ : Fin n => R) ≤
      Real.exp (-(lowerTailRate R * n)) := by
    rw [hF, integral_const_mul, integral_fintype_prod_eq_pow (fun y => g y), Fintype.card_fin]
    calc Real.exp (l * n * m / 2) * (∫ y, g y ∂R) ^ n
        ≤ Real.exp (l * n * m / 2) * Real.exp (-(l * m) + l ^ 2 * s' / 2) ^ n := by
          gcongr
      _ = Real.exp (-(lowerTailRate R * n)) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, lowerTailRate, ← hmdef, ← hsdef, ← hs', hl]
          congr 1
          field_simp
          ring
  calc (Measure.pi fun _ : Fin n => R) {y | (n : ℝ)⁻¹ * ∑ j, y j ≤ m / 2}
      = ∫⁻ y, {y : Fin n → ℝ | (n : ℝ)⁻¹ * ∑ j, y j ≤ m / 2}.indicator 1 y
          ∂(Measure.pi fun _ : Fin n => R) := (lintegral_indicator_one hS).symm
    _ ≤ ∫⁻ y, ENNReal.ofReal (F y) ∂(Measure.pi fun _ : Fin n => R) := lintegral_mono hind
    _ = ENNReal.ofReal (∫ y, F y ∂(Measure.pi fun _ : Fin n => R)) :=
        (ofReal_integral_eq_lintegral_ofReal hFi
          (ae_of_all _ fun y => by rw [hFeq]; exact (Real.exp_pos _).le)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hint

/-- The tail bound `q(t) = e^{−κ t} + P(|Y| > m t / 2)` of the renormalized weights,
`κ = lowerTailRate R`, `m = E Y`. -/
noncomputable def bayesTailBound (R : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-lowerTailRate R * t)) + R {y | (∫ x, x ∂R) / 2 * t < |y|}

private theorem antitone_measure_lt_abs (R : Measure ℝ) : Antitone fun s : ℝ => R {x | s < |x|} :=
  fun _ _ hss' => measure_mono fun _ (hx : _ < _) => lt_of_le_of_lt hss' hx

theorem measurable_bayesTailBound (R : Measure ℝ) : Measurable (bayesTailBound R) :=
  (by fun_prop : Measurable fun t : ℝ => Real.exp (-lowerTailRate R * t)).ennreal_ofReal.add
    ((antitone_measure_lt_abs R).measurable.comp (measurable_const_mul _))

/-- **Tails of the renormalized weights**: for `Y ≥ 0`, `m = E Y > 0` and `E Y² < ∞`,
`P(Yᵢ/Ȳ > t) ≤ e^{−κ t} + P(Y > m t / 2)` for all `n`, `i` and `t > 0`. On `Ȳ > m/2` the weight
is at most `2 Yᵢ / m`; on `Ȳ ≤ m/2` it is at most `n` (as `Yᵢ ≤ n Ȳ`), so only `t < n`
contributes, with probability at most `e^{−κ n} ≤ e^{−κ t}` (`pi_measure_mean_le_half_le`). -/
theorem bayesWeightLaw_tail_le (R : Measure ℝ) [IsProbabilityMeasure R] (hR0 : ∀ᵐ y ∂R, 0 ≤ y)
    (h2 : MemLp id 2 R) (hm : 0 < ∫ x, x ∂R) {n : ℕ} (i : Fin n) {t : ℝ} (ht : 0 < t) :
    bayesWeightLaw R n {w | t < |w i - 0|} ≤ bayesTailBound R t := by
  set m := ∫ x, x ∂R with hmdef
  set Rn := Measure.pi fun _ : Fin n => R with hRn
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  have hS : MeasurableSet {w : Fin n → ℝ | t < |w i - 0|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [bayesWeightLaw, Measure.map_apply measurable_bayesWeights hS]
  set N := {y : Fin n → ℝ | ∃ j, y j < 0} with hNdef
  have hN : Rn N = 0 := by
    have h := ae_pi_forall_of_ae (n := n) R hR0
    rw [ae_iff] at h
    convert h using 2
    ext y
    simp [hNdef]
  set A := {y : Fin n → ℝ | (n : ℝ)⁻¹ * ∑ j, y j ≤ m / 2 ∧ t < n} with hAdef
  set B := {y : Fin n → ℝ | m / 2 * t < |y i|} with hBdef
  have hsub : bayesWeights ⁻¹' {w | t < |w i - 0|} ⊆ N ∪ A ∪ B := by
    intro y hy
    simp only [mem_preimage, mem_ofPred_eq, sub_zero, bayesWeights] at hy
    by_cases hyN : y ∈ N
    · exact Or.inl (Or.inl hyN)
    have hnn : ∀ j, 0 ≤ y j := fun j => by
      by_contra h
      exact hyN ⟨j, lt_of_not_ge h⟩
    set S := (n : ℝ)⁻¹ * ∑ j, y j with hSdef
    have hS0 : 0 ≤ S := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hnn j)
    rcases hS0.eq_or_lt with hS0 | hSpos
    · rw [← hS0, div_zero, abs_zero] at hy
      linarith
    rw [abs_of_nonneg (div_nonneg (hnn i) hSpos.le)] at hy
    by_cases hSm : S ≤ m / 2
    · refine Or.inl (Or.inr ⟨hSm, ?_⟩)
      have hyi : y i ≤ n * S := by
        rw [hSdef, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
        exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
      calc t < y i / S := hy
        _ ≤ n := (div_le_iff₀ hSpos).2 (by linarith)
    · push Not at hSm
      refine Or.inr ?_
      show m / 2 * t < |y i|
      rw [abs_of_nonneg (hnn i)]
      have hm2 : 0 < m / 2 := by positivity
      have h1 : y i / S ≤ y i / (m / 2) := div_le_div_of_nonneg_left (hnn i) hm2 hSm.le
      have h2 := (lt_div_iff₀ hm2).1 (hy.trans_le h1)
      linarith
  have hA : Rn A ≤ ENNReal.ofReal (Real.exp (-lowerTailRate R * t)) := by
    by_cases htn : t < n
    · refine (measure_mono fun y hy => (hy : _ ∧ _).1).trans
        ((pi_measure_mean_le_half_le R hR0 h2 hm.le n).trans (ENNReal.ofReal_le_ofReal ?_))
      refine Real.exp_le_exp.2 ?_
      have := lowerTailRate_nonneg R
      nlinarith
    · have : A = ∅ := by
        ext y
        simp only [hAdef, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun _ => htn
      rw [this, measure_empty]
      exact bot_le
  have hB : Rn B = R {y | m / 2 * t < |y|} :=
    (measurePreserving_eval (fun _ : Fin n => R) i).measure_preimage
      (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet
  calc Rn (bayesWeights ⁻¹' {w | t < |w i - 0|}) ≤ Rn (N ∪ A ∪ B) := measure_mono hsub
    _ ≤ Rn N + Rn A + Rn B :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ = Rn A + Rn B := by rw [hN, zero_add]
    _ ≤ bayesTailBound R t := by
        rw [bayesTailBound, hB]
        exact add_le_add_left hA _

/-- `∫₀^∞ q(t)^{1/2} dt < ∞` for the tail bound of the renormalized weights: it is at most
`4/κ + (2/m) ‖Y‖_{2,1}`. -/
theorem lintegral_bayesTailBound_rpow_ne_top (R : Measure ℝ) (hm : 0 < ∫ x, x ∂R)
    (hR : lorentzNorm R 2 ≠ ∞) :
    ∫⁻ t in Ioi 0, bayesTailBound R t ^ (2⁻¹ : ℝ) ≠ ∞ := by
  set m := ∫ x, x ∂R with hmdef
  have hm2 : 0 < m / 2 := by positivity
  set H : ℝ → ℝ≥0∞ := fun s => R {x | s < |x|} ^ (2⁻¹ : ℝ) with hH
  have hHm : Measurable H :=
    (antitone_measure_lt_abs R).measurable.pow_const _
  have hE : Measurable fun t : ℝ =>
      ENNReal.ofReal (Real.exp (-lowerTailRate R * t)) ^ (2⁻¹ : ℝ) :=
    (by fun_prop : Measurable fun t : ℝ =>
      Real.exp (-lowerTailRate R * t)).ennreal_ofReal.pow_const _
  have hpt : ∀ t, bayesTailBound R t ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (Real.exp (-lowerTailRate R * t)) ^ (2⁻¹ : ℝ) + H (m / 2 * t) :=
    fun t => ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
  refine ne_top_of_le_ne_top ?_ ((setLIntegral_mono (hE.add (hHm.comp
    (measurable_const_mul _))) fun t _ => hpt t).trans (lintegral_add_left hE _).le)
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · have h := lintegral_ofReal_mul_exp_neg_rpow (C := 1) zero_le_one
      (lowerTailRate_pos R hm.ne') (by norm_num : (0 : ℝ) < 2⁻¹)
    simp only [one_mul] at h
    rw [h]
    exact ENNReal.ofReal_ne_top
  · change ∫⁻ t in Ioi 0, H (m / 2 * t) ≠ ∞
    rw [setLIntegral_Ioi_comp_mul_left hHm hm2]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR

/-- `n⁻¹ ∑ (Wᵢ − W̄)² = (n⁻¹ ∑ yᵢ²)/ȳ² − (ȳ/ȳ)²` for the renormalized weights `Wᵢ = yᵢ/ȳ`. -/
theorem mean_sq_centeredWeights_bayesWeights (y : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i, centeredWeights (bayesWeights y) i ^ 2 =
      ((n : ℝ)⁻¹ * ∑ i, y i ^ 2) / ((n : ℝ)⁻¹ * ∑ j, y j) ^ 2 -
        (((n : ℝ)⁻¹ * ∑ j, y j) / ((n : ℝ)⁻¹ * ∑ j, y j)) ^ 2 := by
  rw [mean_sq_centeredWeights _ 0]
  simp only [sub_zero, bayesWeights, div_pow, ← Finset.sum_div, mul_div_assoc]

/-- **The weak law for the renormalized weights**: for `E Y = m ≠ 0` and `E Y² < ∞`,
`n⁻¹ ∑ (Wₙᵢ − W̄ₙ)² → E Y²/m² − 1 = var Y / m²` in probability. -/
theorem tendsto_bayesWeightLaw_mean_sq (R : Measure ℝ) [IsProbabilityMeasure R]
    (h2 : MemLp id 2 R) (hm : ∫ x, x ∂R ≠ 0) :
    ∀ ε > 0, Tendsto (fun n : ℕ => bayesWeightLaw R n
      {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 -
        ((∫ x, x ^ 2 ∂R) / (∫ x, x ∂R) ^ 2 - 1)|}) atTop (𝓝 0) := by
  intro ε hε
  set m := ∫ x, x ∂R with hmdef
  set s := ∫ x, x ^ 2 ∂R with hsdef
  set f : ℝ → ℝ → ℝ := fun x z => x / z ^ 2 - (z / z) ^ 2 with hf
  have hfc : ContinuousAt (Function.uncurry f) (s, m) := by
    change ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2 ^ 2 - (p.2 / p.2) ^ 2) (s, m)
    exact (continuousAt_fst.div (continuousAt_snd.pow 2) (pow_ne_zero 2 hm)).sub
      ((continuousAt_snd.div continuousAt_snd hm).pow 2)
  have hA : ∀ ε > 0, Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => R)
      {y | ε < |(n : ℝ)⁻¹ * ∑ i, y i ^ 2 - s|}) atTop (𝓝 0) := fun ε hε =>
    tendsto_measure_abs_mean_comp_pi_sub R (g := fun x => x ^ 2) (by fun_prop)
      h2.integrable_sq hε
  have hB : ∀ ε > 0, Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => R)
      {y | ε < |(n : ℝ)⁻¹ * ∑ i, y i - m|}) atTop (𝓝 0) := fun ε hε =>
    tendsto_measure_abs_mean_comp_pi_sub R (g := fun x => x) measurable_id
      (h2.integrable one_le_two) hε
  have key := tendsto_measure_abs_comp_sub_of_continuousAt
    (fun n => Measure.pi fun _ : Fin n => R)
    (A := fun n y => (n : ℝ)⁻¹ * ∑ i, y i ^ 2) (B := fun n y => (n : ℝ)⁻¹ * ∑ i, y i)
    hfc hA hB ε hε
  have hfsm : f s m = s / m ^ 2 - 1 := by simp [hf, div_self hm]
  refine key.congr fun n => ?_
  have hmeas : MeasurableSet {w : Fin n → ℝ | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 -
      (s / m ^ 2 - 1)|} :=
    measurableSet_lt measurable_const (by unfold centeredWeights; fun_prop)
  rw [bayesWeightLaw, Measure.map_apply measurable_bayesWeights hmeas, hfsm]
  congr 1
  ext y
  simp only [mem_preimage, mem_ofPred_eq, mean_sq_centeredWeights_bayesWeights, hf]

/-- **The renormalized i.i.d. weights satisfy the library's form of (3.7.8)** (the layer
condition in place of the first condition; Example 3.7.9, p. 501): for i.i.d. `Y ≥ 0` with
`m = E Y > 0` and `‖Y‖_{2,1} < ∞`, the laws of `Wₙᵢ = Yᵢ/Ȳ` are exchangeable, satisfy the
layer condition and the maximum condition (through the uniform tail bound
`bayesWeightLaw_tail_le`, which rests on the Chernoff bound `pi_measure_mean_le_half_le`),
and `n⁻¹ ∑ (Wₙᵢ − W̄ₙ)² → c² = E Y²/m² − 1 = var Y/m²` in probability. The book assumes
`Y > 0`; here `Y ≥ 0` suffices, and `c > 0` is not needed. -/
theorem bayesWeightLaw_conditions (R : Measure ℝ) [IsProbabilityMeasure R]
    (hR0 : ∀ᵐ y ∂R, 0 ≤ y) (hm : 0 < ∫ x, x ∂R) (hR : lorentzNorm R 2 ≠ ∞) :
    (∀ n, IsExchangeableLaw (bayesWeightLaw R n)) ∧
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧
      (∀ n : ℕ, ∫⁻ w, layerWeight (centeredWeights w) ∂bayesWeightLaw R n ≤
        ENNReal.ofReal √(n : ℝ) * L) ∧
      Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
        ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂bayesWeightLaw R n) atTop (𝓝 0) ∧
      ∀ ε > 0, Tendsto (fun n : ℕ => bayesWeightLaw R n
        {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 -
          ((∫ x, x ^ 2 ∂R) / (∫ x, x ∂R) ^ 2 - 1)|}) atTop (𝓝 0) := by
  have h2 := memLp_id_two_of_lorentzNorm_ne_top R hR
  obtain ⟨hL2, hlay, hmax⟩ := centeredWeights_conditions_of_tail_le (bayesWeightLaw R)
    (fun _ => 0) (measurable_bayesTailBound R)
    (fun n i t ht => bayesWeightLaw_tail_le R hR0 h2 hm i ht)
    (lintegral_bayesTailBound_rpow_ne_top R hm hR)
  exact ⟨isExchangeableLaw_bayesWeightLaw R, _, hL2, hlay, hmax,
    tendsto_bayesWeightLaw_mean_sq R h2 hm.ne'⟩

end Bayes

/-! ### Example 3.7.11: multinomial subsampling weights -/

section Subsample

variable {k n : ℕ}

/-- The cell counts `Mᵢ = #{l : I l = i}` of `k` draws `I : Fin k → Fin n` from `n` cells. -/
def cellCount (I : Fin k → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun l => I l = i).card

theorem cellCount_eq_sum (I : Fin k → Fin n) (i : Fin n) :
    (cellCount I i : ℝ) = ∑ l, if I l = i then (1 : ℝ) else 0 := by
  rw [cellCount, Finset.card_filter, Nat.cast_sum]
  push_cast
  rfl

/-- The counts add up to `k`. -/
theorem sum_cellCount (I : Fin k → Fin n) : ∑ i, (cellCount I i : ℝ) = k := by
  simp_rw [cellCount_eq_sum]
  rw [Finset.sum_comm]
  simp

/-- Permuting the cells. -/
theorem cellCount_perm (I : Fin k → Fin n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    cellCount I (σ i) = cellCount (σ.symm ∘ I) i := by
  simp only [cellCount, Function.comp_apply]
  congr 2
  ext l
  rw [Equiv.symm_apply_eq]

/-- **The generating function of a multinomial count**: `∑_I b^{Mᵢ(I)} = (n − 1 + b)^k`. -/
theorem sum_pow_cellCount (i : Fin n) (b : ℝ) :
    ∑ I : Fin k → Fin n, b ^ cellCount I i = ((n : ℝ) - 1 + b) ^ k := by
  have hpow : ∀ I : Fin k → Fin n, b ^ cellCount I i = ∏ l, if I l = i then b else 1 := by
    intro I
    rw [cellCount, ← Finset.prod_const, Finset.prod_filter]
  simp_rw [hpow]
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Fin n)))
    (fun _ v => if v = i then b else 1)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  have hv : ∑ v : Fin n, (if v = i then b else 1) = (n : ℝ) - 1 + b := by
    have : ∀ v : Fin n, (if v = i then b else 1) = 1 + if v = i then b - 1 else 0 := by
      intro v
      split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
    ring
  rw [Finset.prod_congr rfl fun l _ => hv, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `(n − 1 + b)^k ≤ nᵏ exp(k (b − 1)/n)` for `n ≥ 1` and `b > 0`. -/
theorem pow_natCast_sub_one_add_le (hn : 0 < n) {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ((n : ℝ) - 1 + b) ^ k ≤ (n : ℝ) ^ k * Real.exp (k * (b - 1) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 + b = n * (1 + (b - 1) / n) := by
    field_simp
    ring
  have h0 : 0 ≤ 1 + (b - 1) / n := by
    have : 0 < (n : ℝ) - 1 + b := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [h1] at this
    exact (pos_of_mul_pos_right this hn'.le).le
  rw [h1, mul_pow]
  gcongr
  calc (1 + (b - 1) / n) ^ k ≤ Real.exp ((b - 1) / n) ^ k :=
        pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp ((b - 1) / n)]) k
    _ = Real.exp (k * (b - 1) / n) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring

/-- **The multinomial subsampling weights** `Wᵢ = √(n/k) Mᵢ` (Example 3.7.11, p. 501). -/
noncomputable def subsampleWeights (I : Fin k → Fin n) : Fin n → ℝ :=
  fun i => √((n : ℝ) / k) * cellCount I i

/-- **The multinomial subsampling weight law** (Example 3.7.11, p. 501): the law on `ℝⁿ` of
`√(n/k)` times a multinomial `(k; 1/n, …, 1/n)` vector, i.e. of `√(n/k) (M₁, …, Mₙ)` for `k`
indices drawn uniformly from `Fin n` (the Dirac mass at `0` when `n = 0`). -/
noncomputable def subsampleWeightLaw (k n : ℕ) : Measure (Fin n → ℝ) :=
  if n = 0 then Measure.dirac 0 else unifLaw (subsampleWeights (k := k) (n := n))

instance (k n : ℕ) : IsProbabilityMeasure (subsampleWeightLaw k n) := by
  unfold subsampleWeightLaw
  split_ifs with h
  · infer_instance
  · have : Nonempty (Fin k → Fin n) := ⟨fun _ => ⟨0, Nat.pos_of_ne_zero h⟩⟩
    exact isProbabilityMeasure_unifLaw _

theorem subsampleWeightLaw_apply (hn : 0 < n) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    subsampleWeightLaw k n S = ((n : ℝ≥0∞) ^ k)⁻¹ *
      ∑ I : Fin k → Fin n, S.indicator 1 (subsampleWeights I) := by
  simp only [subsampleWeightLaw, hn.ne', ↓reduceIte]
  rw [← lintegral_indicator_one hS, lintegral_unifLaw,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]

/-- The multinomial subsampling weights are exchangeable. -/
theorem isExchangeableLaw_subsampleWeightLaw (k n : ℕ) :
    IsExchangeableLaw (subsampleWeightLaw k n) := by
  intro σ
  have hm : Measurable fun w : Fin n → ℝ => w ∘ σ :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  unfold subsampleWeightLaw
  split_ifs with hn
  · subst hn
    rw [Measure.map_dirac' hm, Subsingleton.elim ((0 : Fin 0 → ℝ) ∘ σ) 0]
  · rw [map_unifLaw _ hm]
    have : ((fun w : Fin n → ℝ => w ∘ σ) ∘ subsampleWeights) =
        subsampleWeights ∘ fun I : Fin k → Fin n => σ.symm ∘ I := by
      funext I i
      simp [subsampleWeights, cellCount_perm]
    rw [this]
    unfold unifLaw
    congr 1
    exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) σ.symm) _ _ fun I => rfl

/-- With `k = 0` draws the weights vanish, so all tails vanish. -/
theorem subsampleWeightLaw_zero_tail (i : Fin n) {t : ℝ} (ht : 0 < t) :
    subsampleWeightLaw 0 n {w | t < |w i - 0|} = 0 := by
  have hn : 0 < n := Fin.pos i
  have hS : MeasurableSet {w : Fin n → ℝ | t < |w i - 0|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [subsampleWeightLaw_apply hn hS, Finset.sum_eq_zero fun I _ => ?_, mul_zero]
  refine Set.indicator_of_notMem ?_ _
  simp [subsampleWeights, ht.le]

/-- **Tails of the subsampling weights for `k ≤ n`**: for `1 ≤ k ≤ n` and `λ = k/n`,
`P(√(n/k) Mᵢ > t) ≤ e^e λ e^{−√λ t}`. Proof: on `{Mᵢ > √λ t}`, `Mᵢ ≥ 1`, so
`1 ≤ λ e^{−√λ t} (e/λ)^{Mᵢ}`, and `E (e/λ)^{Mᵢ} = (1 + (e/λ − 1)/n)^k ≤ e^{e − λ}`. The
integrality of `Mᵢ` gives the factor `λ` that keeps `∫₀^∞ q^{1/2}` bounded as `λ → 0`. -/
theorem subsampleWeightLaw_tail_le_of_le (hk : 0 < k) (hkn : k ≤ n) (i : Fin n) {t : ℝ}
    (ht : 0 < t) :
    subsampleWeightLaw k n {w | t < |w i - 0|} ≤
      ENNReal.ofReal (Real.exp (Real.exp 1) * ((k : ℝ) / n) * Real.exp (-√((k : ℝ) / n) * t)) := by
  have hn : 0 < n := Fin.pos i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set l : ℝ := (k : ℝ) / n with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hkn)
  set r : ℝ := √l with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hl0
  have hsq : √((n : ℝ) / k) = r⁻¹ := by
    rw [hr, ← Real.sqrt_inv, hl, inv_div]
  set c : ℝ := l * Real.exp (-r * t) with hc
  have hc0 : 0 < c := by positivity
  have hS : MeasurableSet {w : Fin n → ℝ | t < |w i - 0|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [subsampleWeightLaw_apply hn hS]
  have hind : ∀ I : Fin k → Fin n, {w : Fin n → ℝ | t < |w i - 0|}.indicator 1
      (subsampleWeights I) ≤ ENNReal.ofReal (c * (Real.exp 1 / l) ^ cellCount I i) := by
    intro I
    by_cases h : t < |subsampleWeights I i - 0|
    · rw [Set.indicator_of_mem (show subsampleWeights I ∈ {w : Fin n → ℝ | t < |w i - 0|}
        from h), Pi.one_apply, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      set M := cellCount I i with hM
      rw [subsampleWeights, sub_zero, hsq, abs_of_nonneg (by positivity), ← hM] at h
      have hrt : r * t < M := by
        have := (lt_inv_mul_iff₀ hr0).1 h
        linarith
      have hM1 : M ≠ 0 := by
        rintro hM0
        rw [hM0, Nat.cast_zero] at hrt
        nlinarith
      have hlM : l ^ M ≤ l := pow_le_of_le_one hl0.le hl1 hM1
      have he : Real.exp (r * t) ≤ Real.exp 1 ^ M := by
        rw [← Real.exp_natCast_mul, mul_one]
        exact Real.exp_le_exp.2 hrt.le
      rw [div_pow, hc, mul_div_assoc', one_le_div (by positivity)]
      calc l ^ M ≤ l := hlM
        _ = l * (Real.exp (-r * t) * Real.exp (r * t)) := by
            rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ l * Real.exp (-r * t) * Real.exp 1 ^ M := by
            rw [← mul_assoc]
            gcongr
    · rw [Set.indicator_of_notMem (show subsampleWeights I ∉ {w : Fin n → ℝ | t < |w i - 0|}
        from h)]
      exact bot_le
  have hsum : ∑ I : Fin k → Fin n, c * (Real.exp 1 / l) ^ cellCount I i ≤
      (n : ℝ) ^ k * (Real.exp (Real.exp 1) * c) := by
    rw [← Finset.mul_sum, sum_pow_cellCount]
    have hb := pow_natCast_sub_one_add_le hn (b := Real.exp 1 / l) (by positivity) k
    have hexp : Real.exp (k * (Real.exp 1 / l - 1) / n) ≤ Real.exp (Real.exp 1) := by
      refine Real.exp_le_exp.2 ?_
      have : (k : ℝ) * (Real.exp 1 / l - 1) / n = Real.exp 1 - l := by
        rw [hl]
        field_simp
      rw [this]
      linarith
    calc c * ((n : ℝ) - 1 + Real.exp 1 / l) ^ k
        ≤ c * ((n : ℝ) ^ k * Real.exp (k * (Real.exp 1 / l - 1) / n)) := by gcongr
      _ ≤ c * ((n : ℝ) ^ k * Real.exp (Real.exp 1)) := by gcongr
      _ = _ := by ring
  have hN : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  calc ((n : ℝ≥0∞) ^ k)⁻¹ * ∑ I : Fin k → Fin n,
        {w : Fin n → ℝ | t < |w i - 0|}.indicator 1 (subsampleWeights I)
      ≤ ((n : ℝ≥0∞) ^ k)⁻¹ * ∑ I : Fin k → Fin n,
          ENNReal.ofReal (c * (Real.exp 1 / l) ^ cellCount I i) := by
        gcongr with I
        exact hind I
    _ = ENNReal.ofReal (((n : ℝ) ^ k)⁻¹ *
          ∑ I : Fin k → Fin n, c * (Real.exp 1 / l) ^ cellCount I i) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
          ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_pow hn'.le, ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ((n : ℝ) ^ k)⁻¹ * ∑ I : Fin k → Fin n, c * (Real.exp 1 / l) ^ cellCount I i
            ≤ ((n : ℝ) ^ k)⁻¹ * ((n : ℝ) ^ k * (Real.exp (Real.exp 1) * c)) := by gcongr
          _ = Real.exp (Real.exp 1) * l * Real.exp (-r * t) := by
              rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul, hc]
              ring

/-- **Tails of the subsampling weights for `k > n`**: for `n < k` and `λ = k/n`,
`P(|√(n/k) Mᵢ − √λ| > t) ≤ 2e e^{−t}`. Proof: the exponential Markov inequality with
`θ = λ^{-1/2} ≤ 1` on both sides, `E e^{±θ Mᵢ} ≤ e^{λ (e^{±θ} − 1)}`, and
`|e^{±θ} − 1 ∓ θ| ≤ θ²`, `λ θ² = 1`. -/
theorem subsampleWeightLaw_tail_le_of_lt (hkn : n < k) (i : Fin n) {t : ℝ} :
    subsampleWeightLaw k n {w | t < |w i - √((k : ℝ) / n)|} ≤
      ENNReal.ofReal (2 * Real.exp 1 * Real.exp (-1 * t)) := by
  have hn : 0 < n := Fin.pos i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hn.trans hkn
  set l : ℝ := (k : ℝ) / n with hl
  have hl1 : 1 ≤ l := (one_le_div hn').2 (by exact_mod_cast hkn.le)
  set r : ℝ := √l with hr
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 hl1
  have hr0 : 0 < r := by linarith
  set θ : ℝ := r⁻¹ with hθ
  have hθ0 : 0 < θ := inv_pos.2 hr0
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have hsq : √((n : ℝ) / k) = θ := by rw [hθ, hr, ← Real.sqrt_inv, hl, inv_div]
  have hrr : r * r = l := Real.mul_self_sqrt (by positivity)
  have hlθ2 : l * θ ^ 2 = 1 := by
    rw [← hrr, hθ]
    field_simp
  have hlθ : l * θ = r := by
    rw [← hrr, hθ]
    field_simp
  have hA : (k : ℝ) * (Real.exp θ - 1) / n - r ≤ 1 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := θ) (by rw [abs_of_pos hθ0]; exact hθ1)
    have hkl : (k : ℝ) * (Real.exp θ - 1) / n - r = l * (Real.exp θ - 1 - θ) := by
      rw [← hlθ, hl]
      ring
    rw [hkl]
    calc l * (Real.exp θ - 1 - θ) ≤ l * θ ^ 2 :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by positivity)
      _ = 1 := hlθ2
  have hB : (k : ℝ) * (Real.exp (-θ) - 1) / n + r ≤ 1 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := -θ) (by rw [abs_neg, abs_of_pos hθ0]; exact hθ1)
    have hkl : (k : ℝ) * (Real.exp (-θ) - 1) / n + r = l * (Real.exp (-θ) - 1 - -θ) := by
      rw [← hlθ, hl]
      ring
    rw [hkl]
    calc l * (Real.exp (-θ) - 1 - -θ) ≤ l * (-θ) ^ 2 :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by positivity)
      _ = 1 := by rw [neg_sq]; exact hlθ2
  have hS : MeasurableSet {w : Fin n → ℝ | t < |w i - √((k : ℝ) / n)|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [subsampleWeightLaw_apply hn hS]
  set F : (Fin k → Fin n) → ℝ := fun I => Real.exp (-r - t) * Real.exp θ ^ cellCount I i +
    Real.exp (r - t) * Real.exp (-θ) ^ cellCount I i with hF
  have hFeq : ∀ I : Fin k → Fin n, F I = Real.exp (θ * cellCount I i - r - t) +
      Real.exp (-(θ * cellCount I i - r) - t) := by
    intro I
    rw [hF]
    simp only
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  have hind : ∀ I : Fin k → Fin n, {w : Fin n → ℝ | t < |w i - √((k : ℝ) / n)|}.indicator 1
      (subsampleWeights I) ≤ ENNReal.ofReal (F I) := by
    intro I
    by_cases h : t < |subsampleWeights I i - √((k : ℝ) / n)|
    · rw [Set.indicator_of_mem (show subsampleWeights I ∈
        {w : Fin n → ℝ | t < |w i - √((k : ℝ) / n)|} from h), Pi.one_apply,
        ← ENNReal.ofReal_one, hFeq]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [subsampleWeights, hsq, ← hl, ← hr] at h
      rcases lt_abs.1 h with h1 | h1
      · have := Real.one_le_exp (show 0 ≤ θ * cellCount I i - r - t by linarith)
        linarith [Real.exp_pos (-(θ * cellCount I i - r) - t)]
      · have := Real.one_le_exp (show 0 ≤ -(θ * cellCount I i - r) - t by linarith)
        linarith [Real.exp_pos (θ * cellCount I i - r - t)]
    · rw [Set.indicator_of_notMem (show subsampleWeights I ∉
        {w : Fin n → ℝ | t < |w i - √((k : ℝ) / n)|} from h)]
      exact bot_le
  have hsum : ∑ I : Fin k → Fin n, F I ≤ (n : ℝ) ^ k * (2 * Real.exp 1 * Real.exp (-1 * t)) := by
    rw [hF, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_pow_cellCount,
      sum_pow_cellCount]
    have h1 := pow_natCast_sub_one_add_le hn (Real.exp_pos θ) k
    have h2 := pow_natCast_sub_one_add_le hn (Real.exp_pos (-θ)) k
    calc Real.exp (-r - t) * ((n : ℝ) - 1 + Real.exp θ) ^ k +
          Real.exp (r - t) * ((n : ℝ) - 1 + Real.exp (-θ)) ^ k
        ≤ Real.exp (-r - t) * ((n : ℝ) ^ k * Real.exp (k * (Real.exp θ - 1) / n)) +
          Real.exp (r - t) * ((n : ℝ) ^ k * Real.exp (k * (Real.exp (-θ) - 1) / n)) := by
          gcongr
      _ = (n : ℝ) ^ k * (Real.exp (k * (Real.exp θ - 1) / n - r - t) +
          Real.exp (k * (Real.exp (-θ) - 1) / n + r - t)) := by
          rw [show (k : ℝ) * (Real.exp θ - 1) / n - r - t =
              (-r - t) + k * (Real.exp θ - 1) / n by ring,
            show (k : ℝ) * (Real.exp (-θ) - 1) / n + r - t =
              (r - t) + k * (Real.exp (-θ) - 1) / n by ring, Real.exp_add, Real.exp_add]
          ring
      _ ≤ (n : ℝ) ^ k * (Real.exp (1 - t) + Real.exp (1 - t)) := by
          gcongr
      _ = _ := by
          rw [show (1 : ℝ) - t = 1 + -1 * t by ring, Real.exp_add]
          ring
  have hN : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have hF0 : ∀ I, 0 ≤ F I := fun I => by rw [hFeq]; positivity
  calc ((n : ℝ≥0∞) ^ k)⁻¹ * ∑ I : Fin k → Fin n,
        {w : Fin n → ℝ | t < |w i - √((k : ℝ) / n)|}.indicator 1 (subsampleWeights I)
      ≤ ((n : ℝ≥0∞) ^ k)⁻¹ * ∑ I : Fin k → Fin n, ENNReal.ofReal (F I) := by
        gcongr with I
        exact hind I
    _ = ENNReal.ofReal (((n : ℝ) ^ k)⁻¹ * ∑ I : Fin k → Fin n, F I) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun I _ => hF0 I,
          ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_pow hn'.le, ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ((n : ℝ) ^ k)⁻¹ * ∑ I : Fin k → Fin n, F I
            ≤ ((n : ℝ) ^ k)⁻¹ * ((n : ℝ) ^ k * (2 * Real.exp 1 * Real.exp (-1 * t))) := by
              gcongr
          _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]

/-! #### The weak law for the subsampling weights -/

/-- The centered indicator `1{I j = I l} − 1/n` of a coincidence of two draws. -/
noncomputable def coincDev (I : Fin k → Fin n) (j l : Fin k) : ℝ :=
  (if I j = I l then (1 : ℝ) else 0) - (n : ℝ)⁻¹

theorem coincDev_comm (I : Fin k → Fin n) (j l : Fin k) : coincDev I j l = coincDev I l j := by
  simp only [coincDev, eq_comm]

/-- **Coincidence indicators are uncorrelated with functions not involving one of the two
draws**: for `j ≠ l` and `F` not depending on `I l`, `∑_I (1{I j = I l} − 1/n) F(I) = 0`. -/
theorem sum_coincDev_mul_eq_zero (hn : 0 < n) {j l : Fin k} (hjl : j ≠ l)
    (F : (Fin k → Fin n) → ℝ) (hF : ∀ I v, F (Function.update I l v) = F I) :
    ∑ I : Fin k → Fin n, coincDev I j l * F I = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set e := Equiv.piSplitAt l (fun _ : Fin k => Fin n)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hl : ∀ v, e.symm (v, r) l = v := fun v => by simp [e]
  have hj : ∀ v, e.symm (v, r) j = r ⟨j, hjl⟩ := fun v => by simp [e, hjl]
  have hFv : ∀ v, F (e.symm (v, r)) = F (e.symm (r ⟨j, hjl⟩, r)) := by
    intro v
    have : e.symm (v, r) = Function.update (e.symm (r ⟨j, hjl⟩, r)) l v := by
      funext m
      by_cases hm : m = l
      · subst hm
        simp [e]
      · rw [Function.update_of_ne hm]
        simp [e, hm]
    rw [this, hF]
  simp_rw [coincDev, hl, hj, hFv]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp [hn']

/-- `∑_I (1{I j = I l} − 1/n)² ≤ 2 nᵏ / n` for `j ≠ l`. -/
theorem sum_coincDev_sq_le (hn : 0 < n) {j l : Fin k} (hjl : j ≠ l) :
    ∑ I : Fin k → Fin n, coincDev I j l ^ 2 ≤ 2 * (n : ℝ) ^ k / n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have h0 := sum_coincDev_mul_eq_zero hn hjl (fun _ => 1) fun _ _ => rfl
  simp only [mul_one, coincDev, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at h0
  have hpt : ∀ I : Fin k → Fin n, coincDev I j l ^ 2 ≤
      (if I j = I l then (1 : ℝ) else 0) + (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
    intro I
    simp only [coincDev]
    split_ifs <;> nlinarith [inv_pos.2 hn0]
  calc ∑ I : Fin k → Fin n, coincDev I j l ^ 2
      ≤ ∑ I : Fin k → Fin n, ((if I j = I l then (1 : ℝ) else 0) + (n : ℝ)⁻¹ * (n : ℝ)⁻¹) :=
        Finset.sum_le_sum fun I _ => hpt I
    _ = (n : ℝ) ^ k * (n : ℝ)⁻¹ + (n : ℝ) ^ k * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
        rw [Finset.sum_add_distrib, sub_eq_zero.1 h0]
        simp
    _ ≤ (n : ℝ) ^ k * (n : ℝ)⁻¹ + (n : ℝ) ^ k * (n : ℝ)⁻¹ := by
        gcongr
        calc (n : ℝ)⁻¹ * (n : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ * 1 := by gcongr
          _ = _ := mul_one _
    _ = 2 * (n : ℝ) ^ k / n := by ring

/-- The off-diagonal coincidence deviations `1{j ≠ l} (1{I j = I l} − 1/n)`. -/
noncomputable def offCoincDev (I : Fin k → Fin n) (p : Fin k × Fin k) : ℝ :=
  if p.1 = p.2 then 0 else coincDev I p.1 p.2

/-- **The second moment of a product of two off-diagonal deviations**: it vanishes unless the
two pairs agree as unordered pairs. -/
theorem sum_offCoincDev_mul_le (hn : 0 < n) (p p' : Fin k × Fin k) :
    ∑ I : Fin k → Fin n, offCoincDev I p * offCoincDev I p' ≤
      ((if p' = p then (1 : ℝ) else 0) + (if p' = p.swap then (1 : ℝ) else 0)) *
        (2 * (n : ℝ) ^ k / n) := by
  obtain ⟨j, l⟩ := p
  obtain ⟨j', l'⟩ := p'
  have hB : 0 ≤ 2 * (n : ℝ) ^ k / n := by positivity
  have hB' : 0 ≤ ((if (j', l') = (j, l) then (1 : ℝ) else 0) +
      (if (j', l') = (j, l).swap then (1 : ℝ) else 0)) * (2 * (n : ℝ) ^ k / n) :=
    mul_nonneg (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) hB
  by_cases hjl : j = l
  · rw [Finset.sum_eq_zero fun I _ => by simp [offCoincDev, hjl]]
    exact hB'
  by_cases hjl' : j' = l'
  · rw [Finset.sum_eq_zero fun I _ => by simp [offCoincDev, hjl']]
    exact hB'
  simp only [offCoincDev, hjl, hjl', ite_false]
  by_cases h1 : l ≠ j' ∧ l ≠ l'
  · rw [sum_coincDev_mul_eq_zero hn hjl (fun I => coincDev I j' l') fun I v => by
      simp only [coincDev, Function.update_of_ne (Ne.symm h1.1),
        Function.update_of_ne (Ne.symm h1.2)]]
    exact hB'
  by_cases h2 : j ≠ j' ∧ j ≠ l'
  · simp_rw [coincDev_comm _ j l]
    rw [sum_coincDev_mul_eq_zero hn (Ne.symm hjl) (fun I => coincDev I j' l') fun I v => by
      simp only [coincDev, Function.update_of_ne (Ne.symm h2.1),
        Function.update_of_ne (Ne.symm h2.2)]]
    exact hB'
  have hsq := sum_coincDev_sq_le hn hjl
  rw [not_and_or, not_ne_iff, not_ne_iff] at h1 h2
  rcases h1 with rfl | rfl
  · -- `l = j'`, hence `j = l'`
    have hj : j = l' := h2.resolve_left hjl
    subst hj
    simp_rw [coincDev_comm _ l j, ← sq]
    calc ∑ I : Fin k → Fin n, coincDev I j l ^ 2 ≤ 2 * (n : ℝ) ^ k / n := hsq
      _ ≤ _ := by
          have : (if (l, j) = (j, l).swap then (1 : ℝ) else 0) = 1 := by simp
          rw [this]
          nlinarith [show (0 : ℝ) ≤ if (l, j) = (j, l) then 1 else 0 by split_ifs <;> norm_num]
  · -- `l = l'`, hence `j = j'`
    have hj : j = j' := h2.resolve_right (fun h => hjl (by simp_all))
    subst hj
    simp_rw [← sq]
    calc ∑ I : Fin k → Fin n, coincDev I j l ^ 2 ≤ 2 * (n : ℝ) ^ k / n := hsq
      _ ≤ _ := by
          simp only [ite_true]
          nlinarith [show (0 : ℝ) ≤ if (j, l) = (j, l).swap then 1 else 0 by
            split_ifs <;> norm_num]

/-- The sum of the off-diagonal coincidence deviations. -/
noncomputable def offCoincSum (I : Fin k → Fin n) : ℝ :=
  ∑ p : Fin k × Fin k, offCoincDev I p

/-- `∑_I (∑_{j ≠ l} (1{I j = I l} − 1/n))² ≤ 4 k² nᵏ / n`. -/
theorem sum_offCoincSum_sq_le (hn : 0 < n) :
    ∑ I : Fin k → Fin n, offCoincSum I ^ 2 ≤ 4 * (k : ℝ) ^ 2 * (n : ℝ) ^ k / n := by
  calc ∑ I : Fin k → Fin n, offCoincSum I ^ 2
      = ∑ p : Fin k × Fin k, ∑ p' : Fin k × Fin k, ∑ I : Fin k → Fin n,
          offCoincDev I p * offCoincDev I p' := by
        simp_rw [offCoincSum, sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ ≤ ∑ p : Fin k × Fin k, ∑ p' : Fin k × Fin k,
          ((if p' = p then (1 : ℝ) else 0) + (if p' = p.swap then (1 : ℝ) else 0)) *
            (2 * (n : ℝ) ^ k / n) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => sum_offCoincDev_mul_le hn p p'
    _ = ∑ _p : Fin k × Fin k, 2 * (2 * (n : ℝ) ^ k / n) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]
        ring
    _ = 4 * (k : ℝ) ^ 2 * (n : ℝ) ^ k / n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

/-- `∑ᵢ Mᵢ² = k + ∑_{j ≠ l} (1{I j = I l} − 1/n) + (k² − k)/n`. -/
theorem sum_sq_cellCount (I : Fin k → Fin n) :
    ∑ i, (cellCount I i : ℝ) ^ 2 = k + offCoincSum I + ((k : ℝ) ^ 2 - k) / n := by
  have hsq : ∑ i, (cellCount I i : ℝ) ^ 2 =
      ∑ p : Fin k × Fin k, if I p.1 = I p.2 then (1 : ℝ) else 0 := by
    simp_rw [cellCount_eq_sum, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [eq_comm]
  have hpt : ∀ p : Fin k × Fin k, (if I p.1 = I p.2 then (1 : ℝ) else 0) =
      (if p.1 = p.2 then (1 : ℝ) else 0) + offCoincDev I p + (n : ℝ)⁻¹ -
        (if p.1 = p.2 then (n : ℝ)⁻¹ else 0) := by
    intro p
    by_cases h : p.1 = p.2
    · simp [offCoincDev, h]
    · simp [offCoincDev, coincDev, h]
  have hdiag : ∀ c : ℝ, ∑ p : Fin k × Fin k, (if p.1 = p.2 then c else 0) = k * c := by
    intro c
    rw [Fintype.sum_prod_type]
    simp
  rw [hsq, Finset.sum_congr rfl fun p _ => hpt p, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hdiag, hdiag, ← offCoincSum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- `n⁻¹ ∑ (Wᵢ − W̄)² − 1 = k⁻¹ ∑_{j ≠ l} (1{I j = I l} − 1/n) − 1/n` for the subsampling
weights, `k, n ≥ 1`. -/
theorem mean_sq_centeredWeights_subsampleWeights_sub_one (hk : 0 < k) (hn : 0 < n)
    (I : Fin k → Fin n) :
    (n : ℝ)⁻¹ * ∑ i, centeredWeights (subsampleWeights I) i ^ 2 - 1 =
      offCoincSum I / k - 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : √((n : ℝ) / k) ^ 2 = (n : ℝ) / k := Real.sq_sqrt (by positivity)
  rw [mean_sq_centeredWeights _ 0]
  simp only [sub_zero, subsampleWeights, mul_pow, ← Finset.mul_sum, sum_sq_cellCount,
    sum_cellCount, hs]
  field_simp
  ring

/-- **The weak law for the subsampling weights**: `n⁻¹ ∑ (Wₙᵢ − W̄ₙ)² → 1` in probability as
`n → ∞`, provided `kₙ ≥ 1` eventually, with `P(|n⁻¹ ∑ (Wₙᵢ − W̄ₙ)² − 1| > ε) ≤ 16 / (ε² n)`
once `n ≥ 2/ε` (Chebyshev's inequality and the second moment of `offCoincSum`). -/
theorem tendsto_subsampleWeightLaw_mean_sq {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 0 < k n) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => subsampleWeightLaw (k n) n
      {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - 1|}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (16 / (ε ^ 2 * n))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  filter_upwards [eventually_ge_atTop (max N 1), hk] with n hnN hkn
  set K := k n with hK
  have hn : 0 < n := lt_of_lt_of_le one_pos (le_of_max_le_right hnN)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK' : (0 : ℝ) < K := by exact_mod_cast hkn
  have h2n : 2 / ε < n := hN.trans_le (by exact_mod_cast le_of_max_le_left hnN)
  have hinv : 1 / (n : ℝ) ≤ ε / 2 := by
    rw [one_div, inv_le_comm₀ hn' (by positivity), inv_div]
    exact h2n.le
  set c := ε ^ 2 * (K : ℝ) ^ 2 / 4 with hc
  have hc0 : 0 < c := by positivity
  have hS : MeasurableSet {w : Fin n → ℝ | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - 1|} :=
    measurableSet_lt measurable_const (by unfold centeredWeights; fun_prop)
  rw [subsampleWeightLaw_apply hn hS]
  have hind : ∀ I : Fin K → Fin n, {w : Fin n → ℝ |
      ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - 1|}.indicator 1 (subsampleWeights I) ≤
      ENNReal.ofReal (offCoincSum I ^ 2 / c) := by
    intro I
    by_cases h : ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights (subsampleWeights I) i ^ 2 - 1|
    · rw [Set.indicator_of_mem (show subsampleWeights I ∈ {w : Fin n → ℝ |
          ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - 1|} from h), Pi.one_apply,
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mean_sq_centeredWeights_subsampleWeights_sub_one hkn hn I] at h
      have h1 : ε / 2 < |offCoincSum I / K| := by
        have := abs_sub (offCoincSum I / K) (1 / n)
        rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / n)] at this
        linarith
      rw [abs_div, abs_of_pos hK', lt_div_iff₀ hK'] at h1
      rw [le_div_iff₀ hc0, one_mul, hc]
      have h3 : (ε / 2 * K) ^ 2 ≤ |offCoincSum I| ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1.le 2
      rw [sq_abs] at h3
      nlinarith
    · rw [Set.indicator_of_notMem (show subsampleWeights I ∉ {w : Fin n → ℝ |
          ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - 1|} from h)]
      exact bot_le
  have hN' : (0 : ℝ) < (n : ℝ) ^ K := by positivity
  calc ((n : ℝ≥0∞) ^ K)⁻¹ * ∑ I : Fin K → Fin n, {w : Fin n → ℝ |
        ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - 1|}.indicator 1 (subsampleWeights I)
      ≤ ((n : ℝ≥0∞) ^ K)⁻¹ * ∑ I : Fin K → Fin n, ENNReal.ofReal (offCoincSum I ^ 2 / c) := by
        gcongr with I
        exact hind I
    _ = ENNReal.ofReal (((n : ℝ) ^ K)⁻¹ * ∑ I : Fin K → Fin n, offCoincSum I ^ 2 / c) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
          ENNReal.ofReal_inv_of_pos hN', ENNReal.ofReal_pow hn'.le, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (16 / (ε ^ 2 * n)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_div]
        calc ((n : ℝ) ^ K)⁻¹ * ((∑ I : Fin K → Fin n, offCoincSum I ^ 2) / c)
            ≤ ((n : ℝ) ^ K)⁻¹ * (4 * (K : ℝ) ^ 2 * (n : ℝ) ^ K / n / c) := by
              gcongr
              exact sum_offCoincSum_sq_le hn
          _ = 16 / (ε ^ 2 * n) := by
              rw [hc]
              field_simp
              ring

/-! #### The conditions (3.7.8) for the subsampling weights -/

/-- `n^{-1/2} ∫₀^∞ min(1, n C e^{−βt}) dt ≤ 4 (nC)^{1/4} / (β √n)`, through
`min(1, x) ≤ x^{1/4}`. -/
theorem inv_sqrt_mul_lintegral_min_one_le {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) {n : ℕ}
    (hn : 0 < n) :
    (ENNReal.ofReal √(n : ℝ))⁻¹ *
        ∫⁻ t in Ioi 0, min 1 ((n : ℝ≥0∞) * ENNReal.ofReal (C * Real.exp (-β * t))) ≤
      ENNReal.ofReal (4 * (n * C) ^ (4⁻¹ : ℝ) / (β * √(n : ℝ))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h1 : ∀ t, min 1 ((n : ℝ≥0∞) * ENNReal.ofReal (C * Real.exp (-β * t))) ≤
      ENNReal.ofReal (n * C * Real.exp (-β * t)) ^ (4⁻¹ : ℝ) := by
    intro t
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn'.le, mul_assoc]
    exact min_one_le_rpow_of_le_one _ (by norm_num) (by norm_num)
  calc (ENNReal.ofReal √(n : ℝ))⁻¹ *
        ∫⁻ t in Ioi 0, min 1 ((n : ℝ≥0∞) * ENNReal.ofReal (C * Real.exp (-β * t)))
      ≤ (ENNReal.ofReal √(n : ℝ))⁻¹ *
          ∫⁻ t in Ioi 0, ENNReal.ofReal (n * C * Real.exp (-β * t)) ^ (4⁻¹ : ℝ) := by
        gcongr with t
        exact h1 t
    _ = ENNReal.ofReal ((n * C) ^ (4⁻¹ : ℝ) / (4⁻¹ * β)) / ENNReal.ofReal √(n : ℝ) := by
        rw [lintegral_ofReal_mul_exp_neg_rpow (by positivity) hβ (by norm_num),
          ENNReal.div_eq_inv_mul]
    _ = _ := by
        rw [← ENNReal.ofReal_div_of_pos hsn]
        congr 1
        field_simp

/-- `4 (A m)^{1/4} / √m → 0` as `m → ∞`. -/
theorem tendsto_four_mul_rpow_div_sqrt {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun m : ℝ => 4 * (A * m) ^ (4⁻¹ : ℝ) / √m) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4⁻¹)).const_mul
    (4 * A ^ (4⁻¹ : ℝ)))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [Real.mul_rpow hA hm.le, Real.sqrt_eq_rpow, mul_assoc, mul_div_assoc, mul_div_assoc,
    ← Real.rpow_sub hm]
  norm_num

/-- **The multinomial subsampling weights satisfy the library's form of (3.7.8)** (the layer
condition in place of the first condition; Example 3.7.11, p. 501): if `kₙ → ∞`, the laws
`subsampleWeightLaw (k n) n` of `√(n/kₙ)` times a multinomial `(kₙ; 1/n, …, 1/n)` vector are
exchangeable, satisfy the layer condition and the maximum condition, and
`n⁻¹ ∑ (Wₙᵢ − W̄ₙ)² → 1` in probability, so `c = 1`.

The first two conditions come from per-`n` exponential tail bounds of the shifted weights
(`subsampleWeightLaw_tail_le_of_le` for `kₙ ≤ n`, with shift `0`, and
`subsampleWeightLaw_tail_le_of_lt` for `kₙ > n`, with shift `√(kₙ/n)`), whose integrals
`∫₀^∞ q^{1/2}` are bounded uniformly in `n` although no single `q` dominates all `n` when
`kₙ/n → 0`. The maximum condition needs `kₙ → ∞`; the third condition needs only `n → ∞`
and `kₙ ≥ 1`. -/
theorem subsampleWeightLaw_conditions {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    (∀ n, IsExchangeableLaw (subsampleWeightLaw (k n) n)) ∧
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧
      (∀ n : ℕ, ∫⁻ w, layerWeight (centeredWeights w) ∂subsampleWeightLaw (k n) n ≤
        ENNReal.ofReal √(n : ℝ) * L) ∧
      Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
        ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂subsampleWeightLaw (k n) n) atTop (𝓝 0) ∧
      ∀ ε > 0, Tendsto (fun n : ℕ => subsampleWeightLaw (k n) n
        {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - 1|}) atTop (𝓝 0) := by
  set E : ℝ := Real.exp (Real.exp 1) with hE
  have hE0 : 0 < E := Real.exp_pos _
  let a : ℕ → ℝ := fun n => if k n ≤ n then 0 else √((k n : ℝ) / n)
  let C : ℕ → ℝ := fun n => if k n ≤ n then E * ((k n : ℝ) / n) else 2 * Real.exp 1
  let β : ℕ → ℝ := fun n => if k n ≤ n then √((k n : ℝ) / n) else 1
  let q : ℕ → ℝ → ℝ≥0∞ := fun n t => ENNReal.ofReal (C n * Real.exp (-β n * t))
  have hC0 : ∀ n, 0 ≤ C n := fun n => by
    simp only [C]
    split_ifs <;> positivity
  have htail : ∀ n (i : Fin n) t, 0 < t →
      subsampleWeightLaw (k n) n {w | t < |w i - a n|} ≤ q n t := by
    intro n i t ht
    by_cases h : k n ≤ n
    · simp only [a, q, C, β, h, ↓reduceIte]
      rcases Nat.eq_zero_or_pos (k n) with h0 | h0
      · rw [h0, subsampleWeightLaw_zero_tail i ht]
        exact bot_le
      · exact subsampleWeightLaw_tail_le_of_le h0 h i ht
    · simp only [a, q, C, β, h, ↓reduceIte]
      exact subsampleWeightLaw_tail_le_of_lt (lt_of_not_ge h) i
  set L0 : ℝ≥0∞ := ENNReal.ofReal (2 * E ^ (2⁻¹ : ℝ)) +
    ENNReal.ofReal (2 * (2 * Real.exp 1) ^ (2⁻¹ : ℝ)) with hL0
  have hL0top : L0 ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hLq : ∀ n, ∫⁻ t in Ioi 0, q n t ^ (2⁻¹ : ℝ) ≤ L0 := by
    intro n
    by_cases h : k n ≤ n
    · rcases Nat.eq_zero_or_pos (k n) with h0 | h0
      · have : ∀ t, q n t ^ (2⁻¹ : ℝ) = 0 := fun t => by
          simp [q, C, h0, ENNReal.zero_rpow_of_pos]
        simp only [this, lintegral_zero]
        exact bot_le
      have hl : (0 : ℝ) < (k n : ℝ) / n := by
        have : (0 : ℝ) < k n := by exact_mod_cast h0
        have : (0 : ℝ) < n := by exact_mod_cast h0.trans_le h
        positivity
      simp only [q, C, β, h, ↓reduceIte]
      rw [lintegral_ofReal_mul_exp_neg_rpow (by positivity) (Real.sqrt_pos.2 hl)
        (by norm_num)]
      refine le_trans (le_of_eq ?_) le_self_add
      congr 1
      rw [Real.mul_rpow hE0.le hl.le, Real.sqrt_eq_rpow]
      field_simp
    · simp only [q, C, β, h, ↓reduceIte]
      rw [lintegral_ofReal_mul_exp_neg_rpow (by positivity) one_pos (by norm_num)]
      refine le_trans (le_of_eq ?_) le_add_self
      congr 1
      field_simp
  have hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centeredWeights w) ∂subsampleWeightLaw (k n) n ≤
      ENNReal.ofReal √(n : ℝ) * (2 * L0) := fun n =>
    (lintegral_layerWeight_centeredWeights_le_of_tail_le _ (a n) (htail n)).trans
      (by gcongr; exact hLq n)
  have hupper : Tendsto (fun n : ℕ => ENNReal.ofReal
      (4 * (E * (k n : ℝ)) ^ (4⁻¹ : ℝ) / √(k n : ℝ) +
        4 * (2 * Real.exp 1 * n) ^ (4⁻¹ : ℝ) / √(n : ℝ))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero, ← add_zero (0 : ℝ)]
    exact ENNReal.tendsto_ofReal
      (((tendsto_four_mul_rpow_div_sqrt hE0.le).comp
        (tendsto_natCast_atTop_atTop.comp hk)).add
      ((tendsto_four_mul_rpow_div_sqrt (by positivity)).comp tendsto_natCast_atTop_atTop))
  have hmin : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ t in Ioi 0, min 1 (n * q n t)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_gt_atTop 0, hk.eventually_gt_atTop 0] with n hn hkn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hk' : (0 : ℝ) < k n := by exact_mod_cast hkn
    have g1 : 0 ≤ 4 * (E * (k n : ℝ)) ^ (4⁻¹ : ℝ) / √(k n : ℝ) := by positivity
    have g2 : 0 ≤ 4 * (2 * Real.exp 1 * n) ^ (4⁻¹ : ℝ) / √(n : ℝ) := by positivity
    by_cases h : k n ≤ n
    · have hl : (0 : ℝ) < (k n : ℝ) / n := by positivity
      simp only [q, C, β, h, ↓reduceIte]
      refine (inv_sqrt_mul_lintegral_min_one_le (by positivity) (Real.sqrt_pos.2 hl) hn).trans
        (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_add_of_nonneg_right g2)))
      have e1 : (n : ℝ) * (E * ((k n : ℝ) / n)) = E * k n := by field_simp
      have e2 : √((k n : ℝ) / n) * √(n : ℝ) = √(k n : ℝ) := by
        rw [Real.sqrt_div hk'.le, div_mul_cancel₀ _ (Real.sqrt_pos.2 hn').ne']
      rw [e1, e2]
    · simp only [q, C, β, h, ↓reduceIte]
      refine (inv_sqrt_mul_lintegral_min_one_le (by positivity) one_pos hn).trans
        (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_add_of_nonneg_left g1)))
      rw [one_mul, mul_comm (n : ℝ)]
  exact ⟨fun n => isExchangeableLaw_subsampleWeightLaw (k n) n, 2 * L0,
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top hL0top, hlay,
    tendsto_lintegral_iSup_centeredWeights_of_tail_le_seq _ a q htail hL0top hLq hmin,
    fun ε hε => tendsto_subsampleWeightLaw_mean_sq (hk.eventually_gt_atTop 0) hε⟩

end Subsample

/-! ### Theorem 3.7.13 for these weights -/

section Theorem

/-- On `∑ yⱼ ≠ 0` the centered renormalized weights are `yᵢ/ȳ − 1`. -/
theorem centeredWeights_bayesWeights {n : ℕ} {y : Fin n → ℝ} (hy : ∑ j, y j ≠ 0) :
    centeredWeights (bayesWeights y) = fun i => y i / ((n : ℝ)⁻¹ * ∑ j, y j) - 1 := by
  have hn : (n : ℝ) ≠ 0 := by
    rintro h
    have : n = 0 := by exact_mod_cast h
    subst this
    exact hy (by simp)
  have hS : (n : ℝ)⁻¹ * ∑ j, y j ≠ 0 := mul_ne_zero (inv_ne_zero hn) hy
  funext i
  simp only [centeredWeights, bayesWeights, ← Finset.sum_div, ← mul_div_assoc, div_self hS]

/-- **The exchangeable bootstrap with renormalized weights is the Bayesian bootstrap**: when
`∑ⱼ yⱼ ≠ 0` for `Rⁿ`-almost every `y`, the conditional law of
`n^{-1/2} ∑ᵢ (Wᵢ − W̄) δ_{xᵢ}` under `bayesWeightLaw R n` is `bayesCondLaw hG R x`, the
conditional law of `n^{-1/2} ∑ᵢ (yᵢ/ȳ − 1) δ_{xᵢ}` (Example 3.7.9, p. 501). -/
theorem exchCondLaw_bayesWeightLaw {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (R : Measure ℝ) {n : ℕ} (x : Fin n → 𝒳)
    (h : ∀ᵐ y ∂(Measure.pi fun _ : Fin n => R), ∑ j, y j ≠ 0) :
    exchCondLaw hG (bayesWeightLaw R n) x = bayesCondLaw hG R x := by
  rw [exchCondLaw, bayesWeightLaw, Measure.map_map (continuous_exchProc hG x).measurable
    measurable_bayesWeights, bayesCondLaw]
  refine Measure.map_congr ?_
  filter_upwards [h] with y hy
  simp only [Function.comp_apply, exchProc, bayesBootProc, centeredWeights_bayesWeights hy]

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Theorem 3.7.13 for the renormalized i.i.d. weights** (Example 3.7.9, p. 501), through the
conditions (3.7.8) (`bayesWeightLaw_conditions`) and the exchangeable bootstrap theorem: for
an `L₂`-Donsker class with the hypotheses of
`IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_unconditional` and raw weights `Yᵢ ≥ 0`
i.i.d. with law `R`, `m = E Y > 0` and `‖Y‖_{2,1} < ∞`, the conditional law of
`n^{-1/2} ∑ (Wᵢ − W̄) δ_{Xᵢ}`, `Wᵢ = Yᵢ/Ȳ`, converges to the law of `c 𝔾`,
`c² = E Y²/m² − 1 = var Y/m²`, in the bounded Lipschitz distance in outer probability. The
library also proves this, for signed `Y` with `E Y ≠ 0`, by a separate route
(`tendsto_measure_dBL_bayesCondLaw_of_lorentzNorm`; the two processes agree when `ȳ ≠ 0`,
`exchCondLaw_bayesWeightLaw`). -/
theorem IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_bayes {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (R : Measure ℝ)
    [IsProbabilityMeasure R] (hR0 : ∀ᵐ y ∂R, 0 ≤ y) (hm : 0 < ∫ x, x ∂R)
    (hR : lorentzNorm R 2 ≠ ∞) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInf P (hG2.integrable one_le_two)
        hG (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (exchCondLaw hG
        (bayesWeightLaw R n) (fun i : Fin n => canonSample i ω))
        (ν.map fun z => √((∫ x, x ^ 2 ∂R) / (∫ x, x ∂R) ^ 2 - 1) • z)}) atTop (𝓝 0) := by
  obtain ⟨hQ, L, hL, hlay, hmax, hW2⟩ := bayesWeightLaw_conditions R hR0 hm hR
  exact hD.exists_tendsto_measure_dBL_exchCondLaw_unconditional hpm hG2 hG
    (bayesWeightLaw R) hQ hL hlay hmax hW2

/-- **Theorem 3.7.13 for the multinomial subsampling weights** (Example 3.7.11, p. 501),
through the conditions (3.7.8) (`subsampleWeightLaw_conditions`) and the exchangeable bootstrap
theorem, with `c = 1`: for `kₙ → ∞`, the conditional law of
`n^{-1/2} ∑ᵢ √(n/kₙ) (Mᵢ − kₙ/n) δ_{Xᵢ}` converges to the limit `ν` of the empirical process.
Informally, this process is `√kₙ (ℙ̂_{kₙ} − ℙₙ)`, `ℙ̂_{kₙ}` the empirical measure of `kₙ` draws
with replacement from `X₁, …, Xₙ`, so this is the consistency of the empirical bootstrap based
on `kₙ` replicates; that identification is not formalized (see the module docstring). -/
theorem IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_subsample {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInf P (hG2.integrable one_le_two)
        hG (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (exchCondLaw hG
        (subsampleWeightLaw (k n) n) (fun i : Fin n => canonSample i ω)) ν}) atTop (𝓝 0) := by
  obtain ⟨hQ, L, hL, hlay, hmax, hW2⟩ := subsampleWeightLaw_conditions hk
  have h := hD.exists_tendsto_measure_dBL_exchCondLaw_unconditional hpm hG2 hG
    (fun n => subsampleWeightLaw (k n) n) hQ hL hlay hmax hW2
  simp only [Real.sqrt_one, one_smul, Measure.map_id'] at h
  exact h

/-- The standard exponential law is concentrated on `[0, ∞)`. -/
theorem ae_nonneg_expMeasure_one : ∀ᵐ y ∂(expMeasure 1), 0 ≤ y := by
  rw [ae_iff]
  have hs : {a : ℝ | ¬0 ≤ a} = Iio 0 := by
    ext a
    simp
  rw [hs, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  refine (setLIntegral_congr_fun measurableSet_Iio fun x hx => gammaPDF_of_neg hx).trans ?_
  simp

/-- The standard exponential law has `E Y² = 2`. -/
theorem integral_sq_expMeasure_one : ∫ y, y ^ 2 ∂(expMeasure 1) = 2 := by
  rw [integral_expMeasure_one fun y => y ^ 2, integral_exp_neg_mul_pow 2]
  norm_num [Nat.factorial]

/-- The rational half-line indicators are pointwise measurable (a countable class). -/
theorem isPointwiseMeasurable_ratHalfLineClass : IsPointwiseMeasurable ratHalfLineClass := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  exact ⟨hm, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
    ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩

/-- **Non-vacuity for the Bayesian bootstrap weights**: for every law `P` on `ℝ`, the rational
half-line indicators and standard exponential raw weights (`c = 1`), all hypotheses of
`IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_bayes` hold; the limit is the law of the
`P`-Brownian bridge. -/
theorem exists_tendsto_measure_dBL_bayes_expMeasure_ratHalfLine (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (exchCondLaw ratHalfLineClass_le_one
        (bayesWeightLaw (expMeasure 1) n) (fun i : Fin n => canonSample i ω)) ν}) atTop
        (𝓝 0) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  have h := (isDonskerL2_ratHalfLineClass P).exists_tendsto_measure_dBL_exchCondLaw_bayes
    isPointwiseMeasurable_ratHalfLineClass (memLp_const 1) ratHalfLineClass_le_one
    (expMeasure 1) ae_nonneg_expMeasure_one (by rw [integral_id_expMeasure_one]; norm_num)
    lorentzNorm_expMeasure_one_ne_top
  rw [integral_sq_expMeasure_one, integral_id_expMeasure_one] at h
  norm_num at h
  exact h

/-- **Non-vacuity for the multinomial subsampling weights**: for every law `P` on `ℝ`, the
rational half-line indicators and every `kₙ → ∞`, all hypotheses of
`IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_subsample` hold; the limit is the law of
the `P`-Brownian bridge. -/
theorem exists_tendsto_measure_dBL_subsample_ratHalfLine (P : Measure ℝ)
    [IsProbabilityMeasure P] {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (exchCondLaw ratHalfLineClass_le_one
        (subsampleWeightLaw (k n) n) (fun i : Fin n => canonSample i ω)) ν}) atTop (𝓝 0) := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  exact (isDonskerL2_ratHalfLineClass P).exists_tendsto_measure_dBL_exchCondLaw_subsample
    isPointwiseMeasurable_ratHalfLineClass (memLp_const 1) ratHalfLineClass_le_one hk

end Theorem

/-! ### Lemma 3.7.16: the multiplier Glivenko–Cantelli theorem, in probability -/

section GlivenkoCantelli

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓗 : Set (𝒳 → ℝ)}

/-- **Layer cake for the level counts**: `∫₀^∞ #{i : |wᵢ| > t} dt = ∑ᵢ |wᵢ|`. -/
theorem lintegral_levelCount {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    ∫⁻ t in Ioi 0, (levelCount w t : ℝ≥0∞) = ∑ i, ‖w i‖ₑ := by
  have h : ∀ t, (levelCount w t : ℝ≥0∞) = ∑ i, (Iio |w i|).indicator 1 t := by
    intro t
    rw [levelCount, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ht : t < |w i| <;> simp [ht, Set.indicator]
  simp_rw [h]
  rw [lintegral_finsetSum _ fun i _ => measurable_one.indicator measurableSet_Iio]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero, Real.eNorm_eq_ofReal_abs]

/-- **The multiplier inequality for fixed nonnegative weights, Glivenko–Cantelli form** (the
layer-cake argument of Lemmas 2.9.1 and 3.7.7, pp. 268, 499, with the normalization `k⁻¹` in
place of `k^{-1/2}`, as in the proof of Lemma 3.7.16, p. 504, for `r = 1`):
`E‖∑ᵢ wᵢ Zᵢ‖_𝓗 ≤ (n₀ − 1) E‖Z₁‖_𝓗 maxᵢ |wᵢ| +
  (∑ᵢ |wᵢ|) max_{n₀ ≤ k ≤ n} k⁻¹ E‖∑_{i ≤ k} Zᵢ‖_𝓗`. -/
theorem weightedMean_le_of_nonneg_sum (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {n : ℕ}
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (n₀ : ℕ) :
    weightedMean P 𝓗 w ≤ ((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗 * (⨆ i, ‖w i‖ₑ) +
      (∑ i, ‖w i‖ₑ) * ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n), (k : ℝ≥0∞)⁻¹ * sumMean P 𝓗 k := by
  set R := ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n), (k : ℝ≥0∞)⁻¹ * sumMean P 𝓗 k with hR
  set C := ((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗 with hC
  set M : ℝ≥0 := Finset.univ.sup fun i => ‖w i‖₊ with hM
  set N := levelCount w with hN
  have hNm : Measurable N := measurable_levelCount w
  have key : ∀ k, k ≤ n → sumMean P 𝓗 k ≤ (if 1 ≤ k then C else 0) + (k : ℝ≥0∞) * R := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp [sumMean, weightedMean, wSup]
    rw [ite_eq_left_iff.2 fun h => absurd (show 1 ≤ k from hk1) h]
    by_cases hkn : n₀ ≤ k
    · have hs0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk1.ne'
      refine le_add_left ?_
      calc sumMean P 𝓗 k = (k : ℝ≥0∞) * ((k : ℝ≥0∞)⁻¹ * sumMean P 𝓗 k) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hs0 (ENNReal.natCast_ne_top k), one_mul]
        _ ≤ _ := mul_le_mul_right (le_iSup₂_of_le (f := fun (k : ℕ) _ =>
            (k : ℝ≥0∞)⁻¹ * sumMean P 𝓗 k) k (Finset.mem_Icc.2 ⟨hkn, hk⟩) le_rfl) _
    · refine le_add_right ?_
      refine (sumMean_le hc hm k).trans (mul_le_mul_left ?_ _)
      exact_mod_cast (by omega : k ≤ n₀ - 1)
  set F : (Fin n → 𝒳) → ℝ → ℝ≥0∞ := fun x t =>
    wSup 𝓗 (fun i => if t < w i then 1 else 0) x with hF
  have hFm : Measurable (Function.uncurry F) :=
    measurable_wSup hc hm (fun i => Measurable.ite
      (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const)
      (fun i => (measurable_pi_apply i).comp measurable_fst)
  have hFt : ∀ t, ∫⁻ x, F x t ∂Measure.pi (fun _ : Fin n => P) = sumMean P 𝓗 (N t) := by
    intro t
    rw [show N t = (Finset.univ.filter fun i => t < |w i|).card from rfl,
      ← lintegral_wSup_indicator hc hm (Finset.univ.filter fun i => t < |w i|)]
    refine lintegral_congr fun x => ?_
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and, abs_of_nonneg (hw _)]
  have hw' : w = fun i => w i * 1 := funext fun i => (mul_one _).symm
  calc weightedMean P 𝓗 w
      ≤ ∫⁻ x, (∫⁻ t in Ioi 0, F x t) ∂Measure.pi (fun _ : Fin n => P) := by
        refine lintegral_mono fun x => ?_
        have := wSup_mul_le_lintegral 𝓗 w (fun _ => 1) hw x
        rwa [← hw'] at this
    _ = ∫⁻ t in Ioi 0, sumMean P 𝓗 (N t) := by
        rw [lintegral_lintegral_swap hFm.aemeasurable]
        exact lintegral_congr fun t => hFt t
    _ ≤ ∫⁻ t in Ioi 0, ((if 1 ≤ N t then C else 0) + (N t : ℝ≥0∞) * R) :=
        lintegral_mono fun t => key _ (levelCount_le w t |>.trans (by simp))
    _ = (∫⁻ t in Ioi 0, (if 1 ≤ N t then C else 0)) + (∑ i, ‖w i‖ₑ) * R := by
        have hs : Measurable fun t => (N t : ℝ≥0∞) := measurable_from_nat.comp hNm
        rw [lintegral_add_right _ (hs.mul_const R), lintegral_mul_const _ hs, hN,
          lintegral_levelCount]
    _ ≤ C * M + (∑ i, ‖w i‖ₑ) * R := by
        refine add_le_add ?_ le_rfl
        calc (∫⁻ t in Ioi 0, (if 1 ≤ N t then C else 0))
            ≤ ∫⁻ t in Ioi 0, (Iio (M : ℝ)).indicator (fun _ => C) t := by
              refine lintegral_mono fun t => ?_
              split_ifs with h1
              · obtain ⟨i, hi⟩ : ∃ i, t < |w i| := by
                  by_contra hcon
                  push Not at hcon
                  have : N t = 0 := by
                    simp only [hN, levelCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    exact fun i _ => not_lt.2 (hcon i)
                  omega
                have hiM : |w i| ≤ (M : ℝ) := by
                  have := Finset.le_sup (f := fun i => ‖w i‖₊) (Finset.mem_univ i)
                  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] at this
                  exact this
                rw [Set.indicator_of_mem (show t ∈ Iio (M : ℝ) from hi.trans_le hiM)]
              · exact bot_le
          _ = C * M := by
              rw [lintegral_indicator_const measurableSet_Iio,
                Measure.restrict_apply measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio,
                Real.volume_Ioo, sub_zero, ENNReal.ofReal_coe_nnreal]
    _ = _ := by rw [hM, coe_finset_sup_nnnorm]

/-- **The multiplier Glivenko–Cantelli theorem in mean**: for a countable class of measurable
functions with `E‖Z₁‖_𝓗 < ∞` and `k⁻¹ E‖∑_{i ≤ k} Zᵢ‖_𝓗 → 0`, and nonnegative random weights
with `E ∑ᵢ Wₙᵢ ≤ B < ∞` and `E maxᵢ Wₙᵢ → 0`, `E‖∑ᵢ Wₙᵢ Zᵢ‖_𝓗 → 0`, the weights independent of
the i.i.d. sample. -/
theorem tendsto_lintegral_weightedMean_of_tendsto_sumMean (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) (henv : envMean P 𝓗 ≠ ∞)
    (hGC : Tendsto (fun k : ℕ => (k : ℝ≥0∞)⁻¹ * sumMean P 𝓗 k) atTop (𝓝 0))
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) (hQ0 : ∀ n, ∀ᵐ w ∂Q n, ∀ i, 0 ≤ w i) {B : ℝ≥0∞}
    (hB : B ≠ ∞) (hsum : ∀ n, ∫⁻ w, ∑ i, ‖w i‖ₑ ∂Q n ≤ B)
    (hmax : Tendsto (fun n => ∫⁻ w, ⨆ i, ‖w i‖ₑ ∂Q n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ w, weightedMean P 𝓗 w ∂Q n) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set η := ε / 2 / (B + 1) with hη
  have hB1 : B + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  have hB1' : B + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hB, ENNReal.one_ne_top⟩
  have hη0 : 0 < η := ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' hB1'
  have hBη : B * η ≤ ε / 2 := by
    calc B * η ≤ (B + 1) * η := by gcongr; exact le_self_add
      _ = ε / 2 := ENNReal.mul_div_cancel hB1 hB1'
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hGC) η hη0)
  set C := ((N - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗 with hCdef
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) henv
  have hCmax : Tendsto (fun n => C * ∫⁻ w, ⨆ i, ‖w i‖ₑ ∂Q n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hmax (Or.inr hC)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hCmax) (ε / 2) (ENNReal.half_pos hε.ne')]
    with n hn
  have hR : (⨆ (k : ℕ) (_ : k ∈ Finset.Icc N n), (k : ℝ≥0∞)⁻¹ * sumMean P 𝓗 k) ≤ η :=
    iSup₂_le fun k hk => hN k (Finset.mem_Icc.1 hk).1
  have hmaxm : Measurable fun w : Fin n → ℝ => ⨆ i, ‖w i‖ₑ :=
    Measurable.iSup fun i => (measurable_pi_apply i).eNorm
  have hsumm : Measurable fun w : Fin n → ℝ => ∑ i, ‖w i‖ₑ :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).eNorm
  calc ∫⁻ w, weightedMean P 𝓗 w ∂Q n
      ≤ ∫⁻ w, (C * (⨆ i, ‖w i‖ₑ) + (∑ i, ‖w i‖ₑ) * η) ∂Q n := by
        refine lintegral_mono_ae ?_
        filter_upwards [hQ0 n] with w hw
        exact (weightedMean_le_of_nonneg_sum hc hm w hw N).trans
          (add_le_add le_rfl (mul_le_mul_right hR _))
    _ = C * ∫⁻ w, ⨆ i, ‖w i‖ₑ ∂Q n + (∫⁻ w, ∑ i, ‖w i‖ₑ ∂Q n) * η := by
        rw [lintegral_add_left (hmaxm.const_mul C), lintegral_const_mul _ hmaxm,
          lintegral_mul_const _ hsumm]
    _ ≤ ε / 2 + B * η := add_le_add hn (mul_le_mul_left (hsum n) _)
    _ ≤ ε / 2 + ε / 2 := add_le_add le_rfl hBη
    _ = ε := ENNReal.add_halves ε

/-- Nonnegative weights summing to one with `maxᵢ Wₙᵢ → 0` in probability have
`E maxᵢ Wₙᵢ → 0` (they are bounded by `1`). -/
theorem tendsto_lintegral_iSup_of_sum_eq_one (Q : ∀ n : ℕ, Measure (Fin n → ℝ))
    [∀ n, IsProbabilityMeasure (Q n)] (hQ : ∀ n, ∀ᵐ w ∂Q n, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1)
    (hmax : ∀ δ > 0, Tendsto (fun n => Q n {w | ∃ i, δ < w i}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ w, ⨆ i, ‖w i‖ₑ ∂Q n) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.half_pos hη.ne')
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr1
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hmax r hr)) (η / 2) (ENNReal.half_pos hη.ne')]
    with n hn
  set A := {w : Fin n → ℝ | ∃ i, r < w i} with hA
  have hAm : MeasurableSet A := by
    have : A = ⋃ i, {w : Fin n → ℝ | r < w i} := by
      ext w
      simp [hA]
    rw [this]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  calc ∫⁻ w, ⨆ i, ‖w i‖ₑ ∂Q n ≤ ∫⁻ w, (ENNReal.ofReal r + A.indicator 1 w) ∂Q n := by
        refine lintegral_mono_ae ?_
        filter_upwards [hQ n] with w hw
        obtain ⟨h0, h1⟩ := hw
        refine iSup_le fun i => ?_
        rw [Real.eNorm_eq_ofReal (h0 i)]
        by_cases hwA : w ∈ A
        · rw [Set.indicator_of_mem hwA, Pi.one_apply]
          have : w i ≤ 1 := h1 ▸ Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
          exact (ENNReal.ofReal_le_ofReal this).trans
            (by rw [ENNReal.ofReal_one]; exact le_add_self)
        · rw [Set.indicator_of_notMem hwA, add_zero]
          exact ENNReal.ofReal_le_ofReal (not_lt.1 fun h => hwA ⟨i, h⟩)
    _ = ENNReal.ofReal r + Q n A := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one hAm]
    _ ≤ η / 2 + η / 2 := add_le_add hr2.le hn
    _ = η := ENNReal.add_halves η

/-- **Lemma 3.7.16 (multiplier Glivenko–Cantelli theorem with exchangeable weights), in
probability** (p. 504): let `𝓕` be a countable class of measurable functions, with
`P‖f − Pf‖_𝓕 < ∞` and `E‖ℙₖ − P‖_𝓕 → 0` (stated through the centered class:
`envMean P (centeredClass P 𝓕) < ∞` and `k⁻¹ E‖∑_{i ≤ k} (δ_{Xᵢ} − P)‖_𝓕 → 0`); for each `n` let
the weights `Wₙ` have a law `Q n` with `Wₙᵢ ≥ 0`, `∑ᵢ Wₙᵢ = 1` and `maxᵢ Wₙᵢ → 0` in probability,
independent of the i.i.d. sample. Then for all `ε, δ > 0`,
`Pⁿ(P_W(‖∑ᵢ Wₙᵢ (δ_{Xᵢ} − P)‖_𝓕 > ε) > δ) → 0`.

Deviations from the book: the conclusion is in probability, not almost surely (the book's
almost sure version uses the reverse martingale `E(max_{k ≥ n₀} U_k | 𝒮ₙ)` and the
Hewitt–Savage zero–one law, not formalized here); the Glivenko–Cantelli hypothesis is replaced
by the convergence in mean `E‖ℙₖ − P‖_𝓕 → 0` and the integrability `P‖f − Pf‖_𝓕 < ∞` of the
envelope of the centered class (the book's proof works with the `L_r` form, `r < 1`, and never
uses `P‖f − Pf‖_𝓕 < ∞`; both that bound and `E‖ℙₖ − P‖_𝓕 → 0` are implied by the
Glivenko–Cantelli property under measurability, which is not formalized here); measurability
is replaced by countability of `𝓕`; and the
weights need not be exchangeable. The proof bounds `E_X ‖∑ Wᵢ (δ_{Xᵢ} − P)‖_𝓕` for fixed
weights by `weightedMean_le_of_nonneg_sum` (the `L₁` case `r = 1` of the inequality in the
book's proof) and applies Markov's inequality twice. -/
theorem tendsto_measure_measure_wSup_centeredClass_gt {𝓕 : Set (𝒳 → ℝ)} (hc : 𝓕.Countable)
    (hm : ∀ f ∈ 𝓕, Measurable f) (henv : envMean P (centeredClass P 𝓕) ≠ ∞)
    (hGC : Tendsto (fun k : ℕ => (k : ℝ≥0∞)⁻¹ * sumMean P (centeredClass P 𝓕) k) atTop (𝓝 0))
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, ∀ᵐ w ∂Q n, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1)
    (hmax : ∀ δ > 0, Tendsto (fun n => Q n {w | ∃ i, δ < w i}) atTop (𝓝 0))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {x | ENNReal.ofReal δ < Q n {w | ENNReal.ofReal ε < wSup (centeredClass P 𝓕) w x}})
      atTop (𝓝 0) := by
  set 𝓗 := centeredClass P 𝓕 with h𝓗
  have hcH : 𝓗.Countable := countable_centeredClass hc
  have hmH : ∀ h ∈ 𝓗, Measurable h := measurable_of_mem_centeredClass hm
  have hsum : ∀ n, ∫⁻ w, ∑ i, ‖w i‖ₑ ∂Q n ≤ 1 := by
    intro n
    calc ∫⁻ w, ∑ i, ‖w i‖ₑ ∂Q n ≤ ∫⁻ _w, 1 ∂Q n := by
          refine lintegral_mono_ae ?_
          filter_upwards [hQ n] with w hw
          obtain ⟨h0, h1⟩ := hw
          rw [Finset.sum_congr rfl fun i _ => Real.eNorm_eq_ofReal (h0 i),
            ← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i, h1, ENNReal.ofReal_one]
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  have hE := tendsto_lintegral_weightedMean_of_tendsto_sumMean hcH hmH henv hGC Q
    (fun n => (hQ n).mono fun w hw => hw.1) ENNReal.one_ne_top hsum
    (tendsto_lintegral_iSup_of_sum_eq_one Q hQ hmax)
  set e := ENNReal.ofReal ε with he
  set d := ENNReal.ofReal δ with hd
  have he0 : e ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  have hd0 : d ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  have hde : d * e ≠ 0 := mul_ne_zero hd0 he0
  have hupper : Tendsto (fun n => (∫⁻ w, weightedMean P 𝓗 w ∂Q n) / (d * e)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const hE (Or.inr hde)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n => bot_le) (fun n => ?_)
  set Pn := Measure.pi fun _ : Fin n => P
  have hjoint : Measurable fun p : (Fin n → 𝒳) × (Fin n → ℝ) => wSup 𝓗 p.2 p.1 :=
    measurable_wSup hcH hmH (c := fun p : (Fin n → 𝒳) × (Fin n → ℝ) => p.2)
      (y := fun p => p.1) (fun i => (measurable_pi_apply i).comp measurable_snd)
      (fun i => (measurable_pi_apply i).comp measurable_fst)
  set g : (Fin n → 𝒳) → ℝ≥0∞ := fun x => ∫⁻ w, wSup 𝓗 w x ∂Q n with hg
  have hgm : Measurable g := hjoint.lintegral_prod_right'
  have hgint : ∫⁻ x, g x ∂Pn = ∫⁻ w, weightedMean P 𝓗 w ∂Q n := by
    show ∫⁻ x, ∫⁻ w, wSup 𝓗 w x ∂Q n ∂Pn = _
    rw [lintegral_lintegral_swap hjoint.aemeasurable]
    rfl
  have hsub : {x | d < Q n {w | e < wSup 𝓗 w x}} ⊆ {x | d * e ≤ g x} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    have hQx : Q n {w | e < wSup 𝓗 w x} ≤ g x / e :=
      le_trans (measure_mono (by
        intro w hw
        simp only [Set.mem_ofPred_eq] at hw ⊢
        exact hw.le))
        (meas_ge_le_lintegral_div (hjoint.comp measurable_prodMk_left).aemeasurable he0
          ENNReal.ofReal_ne_top)
    exact ((ENNReal.lt_div_iff_mul_lt (Or.inl he0) (Or.inl ENNReal.ofReal_ne_top)).1
      (hx.trans_le hQx)).le
  calc Pn {x | d < Q n {w | e < wSup 𝓗 w x}} ≤ Pn {x | d * e ≤ g x} := measure_mono hsub
    _ ≤ (∫⁻ x, g x ∂Pn) / (d * e) :=
        meas_ge_le_lintegral_div hgm.aemeasurable hde
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    _ = _ := by rw [hgint]

/-- `E|∑_{i ≤ k} g(Xᵢ)| ≤ (k c²)^{1/2}` for a measurable `g` with `|g| ≤ c` and `∫ g dP = 0`. -/
theorem lintegral_enorm_sum_comp_le {g : 𝒳 → ℝ} (hg : Measurable g) {c : ℝ}
    (hgc : ∀ x, |g x| ≤ c) (h0 : ∫ x, g x ∂P = 0) (k : ℕ) :
    ∫⁻ x, ‖∑ i, g (x i)‖ₑ ∂(Measure.pi fun _ : Fin k => P) ≤ ENNReal.ofReal √(k * c ^ 2) := by
  set Pk := Measure.pi fun _ : Fin k => P with hPk
  have hgm : ∀ i : Fin k, Measurable fun x : Fin k → 𝒳 => g (x i) :=
    fun i => hg.comp (measurable_pi_apply i)
  have hprod : ∀ i j : Fin k, Integrable (fun x : Fin k → 𝒳 => g (x i) * g (x j)) Pk := by
    intro i j
    refine (integrable_const (c ^ 2)).mono' ((hgm i).mul (hgm j)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hgc _) (hgc _) (abs_nonneg _) ((abs_nonneg (g (x i))).trans (hgc (x i)))
  have hmean : ∀ i : Fin k, ∫ x, g (x i) ∂Pk = 0 := by
    intro i
    rw [← integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin k => P) i).map_eq, h0]
  have hind := iIndepFun_pi (μ := fun _ : Fin k => P) (X := fun _ => g)
    (fun _ => hg.aemeasurable)
  have hcross : ∀ i j : Fin k, ∫ x, g (x i) * g (x j) ∂Pk ≤ if i = j then c ^ 2 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      calc ∫ x, g (x i) * g (x i) ∂Pk ≤ ∫ _x, c ^ 2 ∂Pk := by
            refine integral_mono (hprod i i) (integrable_const _) fun x => ?_
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hgc _) 2
        _ = c ^ 2 := by simp
    · rw [(hind.indepFun hij).integral_fun_mul_eq_mul_integral (hgm i).aestronglyMeasurable
        (hgm j).aestronglyMeasurable]
      show (∫ x, g (x i) ∂Pk) * (∫ x, g (x j) ∂Pk) ≤ 0
      rw [hmean i, hmean j, mul_zero]
  have hS2 : ∫ x, (∑ i, g (x i)) ^ 2 ∂Pk ≤ k * c ^ 2 := by
    have : ∀ x : Fin k → 𝒳, (∑ i, g (x i)) ^ 2 = ∑ i, ∑ j, g (x i) * g (x j) := by
      intro x
      rw [sq, Finset.sum_mul_sum]
    simp_rw [this]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod i j]
    calc ∑ i, ∫ x, ∑ j, g (x i) * g (x j) ∂Pk
        = ∑ i, ∑ j, ∫ x, g (x i) * g (x j) ∂Pk := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact integral_finsetSum _ fun j _ => hprod i j
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, if i = j then c ^ 2 else 0 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcross i j
      _ = k * c ^ 2 := by simp
  have hS2i : Integrable (fun x : Fin k → 𝒳 => (∑ i, g (x i)) ^ 2) Pk := by
    have : ∀ x : Fin k → 𝒳, (∑ i, g (x i)) ^ 2 = ∑ i, ∑ j, g (x i) * g (x j) := by
      intro x
      rw [sq, Finset.sum_mul_sum]
    simp_rw [this]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod i j
  have hpt : ∀ x : Fin k → 𝒳, ‖∑ i, g (x i)‖ₑ =
      ENNReal.ofReal ((∑ i, g (x i)) ^ 2) ^ (2⁻¹ : ℝ) := by
    intro x
    have h2 : ((∑ i, g (x i)) ^ 2) ^ (2⁻¹ : ℝ) = √((∑ i, g (x i)) ^ 2) := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), h2,
      Real.sqrt_sq_eq_abs, Real.eNorm_eq_ofReal_abs]
  simp_rw [hpt]
  have hSm : Measurable fun x : Fin k → 𝒳 => (∑ i, g (x i)) ^ 2 :=
    (Finset.measurable_sum _ fun i _ => hgm i).pow_const 2
  calc ∫⁻ x, ENNReal.ofReal ((∑ i, g (x i)) ^ 2) ^ (2⁻¹ : ℝ) ∂Pk
      ≤ (∫⁻ x, ENNReal.ofReal ((∑ i, g (x i)) ^ 2) ∂Pk) ^ (2⁻¹ : ℝ) :=
        lintegral_rpow_inv_two_le Pk hSm.ennreal_ofReal.aemeasurable
    _ = ENNReal.ofReal (∫ x, (∑ i, g (x i)) ^ 2 ∂Pk) ^ (2⁻¹ : ℝ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hS2i (ae_of_all _ fun x => sq_nonneg _)]
    _ ≤ ENNReal.ofReal (k * c ^ 2) ^ (2⁻¹ : ℝ) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hS2) (by norm_num)
    _ = ENNReal.ofReal √(k * c ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]
        norm_num

/-- **Non-vacuity for Lemma 3.7.16**: for a single measurable function `f` with `|f| ≤ 1`, the
class `{f}` satisfies the hypotheses of `tendsto_measure_measure_wSup_centeredClass_gt`
(`E|∑_{i ≤ k} (f(Xᵢ) − Pf)| ≤ 2 √k`), so for nonnegative weights summing to one with
`maxᵢ Wₙᵢ → 0` in probability, `P_W(|∑ᵢ Wₙᵢ (f(Xᵢ) − Pf)| > ε) → 0` in probability: a weighted
weak law of large numbers (e.g. the equal weights `Wₙᵢ = 1/n` give the weak law itself; that
special case is not stated separately). -/
theorem tendsto_measure_measure_wSup_centeredClass_singleton_gt {f : 𝒳 → ℝ} (hf : Measurable f)
    (hf1 : ∀ x, |f x| ≤ 1) (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, ∀ᵐ w ∂Q n, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1)
    (hmax : ∀ δ > 0, Tendsto (fun n => Q n {w | ∃ i, δ < w i}) atTop (𝓝 0))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {x | ENNReal.ofReal δ < Q n {w | ENNReal.ofReal ε < wSup (centeredClass P {f}) w x}})
      atTop (𝓝 0) := by
  have hfi : Integrable f P :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hf1 x)
  set g := centeredFun P f with hgdef
  have hgm : Measurable g := hf.sub_const _
  have hPf : |∫ z, f z ∂P| ≤ 1 := by
    calc |∫ z, f z ∂P| ≤ ∫ z, |f z| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _z, (1 : ℝ) ∂P := integral_mono hfi.abs (integrable_const _) hf1
      _ = 1 := by simp
  have hg2 : ∀ x, |g x| ≤ 2 := fun x => by
    rw [hgdef, centeredFun]
    calc |f x - ∫ z, f z ∂P| ≤ |f x| + |∫ z, f z ∂P| := abs_sub _ _
      _ ≤ 2 := by linarith [hf1 x]
  have hg0 : ∫ x, g x ∂P = 0 := integral_centeredFun hfi
  have hcls : centeredClass P {f} = {g} := by
    rw [centeredClass, Set.image_singleton]
  have hwSup : ∀ {k : ℕ} (c : Fin k → ℝ) (x : Fin k → 𝒳),
      wSup (centeredClass P {f}) c x = ‖∑ i, c i * g (x i)‖ₑ := by
    intro k c x
    rw [hcls, wSup]
    simp
  have henv : envMean P (centeredClass P {f}) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2)) ?_
    rw [envMean, hcls]
    calc ∫⁻ x, ⨆ h ∈ ({g} : Set (𝒳 → ℝ)), ‖h x‖ₑ ∂P = ∫⁻ x, ‖g x‖ₑ ∂P := by simp
      _ ≤ ∫⁻ _x, ENNReal.ofReal 2 ∂P := lintegral_mono fun x => by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hg2 x)
      _ = ENNReal.ofReal 2 := by simp
  have hsm : ∀ k : ℕ, sumMean P (centeredClass P {f}) k ≤ ENNReal.ofReal (√(k : ℝ) * 2) := by
    intro k
    have h := lintegral_enorm_sum_comp_le (P := P) hgm hg2 hg0 k
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by norm_num)] at h
    refine le_trans (le_of_eq ?_) h
    rw [sumMean, weightedMean]
    exact lintegral_congr fun x => by rw [hwSup]; simp
  have hGC : Tendsto (fun k : ℕ => (k : ℝ≥0∞)⁻¹ * sumMean P (centeredClass P {f}) k) atTop
      (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (2 / √(k : ℝ))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk'
    calc (k : ℝ≥0∞)⁻¹ * sumMean P (centeredClass P {f}) k
        ≤ (k : ℝ≥0∞)⁻¹ * ENNReal.ofReal (√(k : ℝ) * 2) := by gcongr; exact hsm k
      _ = ENNReal.ofReal (√(k : ℝ) * 2 / k) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hk',
            ← ENNReal.ofReal_mul (inv_nonneg.2 hk'.le), inv_mul_eq_div]
      _ = ENNReal.ofReal (2 / √(k : ℝ)) := by
          congr 1
          rw [div_eq_div_iff hk'.ne' hsk.ne']
          nlinarith [Real.mul_self_sqrt hk'.le]
  exact tendsto_measure_measure_wSup_centeredClass_gt (countable_singleton f)
    (by simpa using hf) henv hGC Q hQ hmax hε hδ

end GlivenkoCantelli

end EmpiricalProcess
