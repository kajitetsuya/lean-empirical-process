/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLLinear

/-!
# Double/debiased machine learning: the variance estimator

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

This file proves Theorem 3.2 (p. C27) and Corollary 3.1 (p. C27) for a scalar parameter and a
linear score, in the setting of Theorem 3.1 (`CrossFitSample`, `LinearScoreAssumptions`): the
variance estimator
`σ̂² = Ĵ₀⁻² K⁻¹ ∑ₖ E_{n,k} ψ(W; θ̃, η̂_{0,k})²`, `Ĵ₀ = K⁻¹ ∑ₖ E_{n,k} ψᵃ(W; η̂_{0,k})`,
is consistent for `σ² = J₀⁻² Pₙ ψ(·; θ₀, η₀)²`, the studentized estimator is asymptotically
standard normal, and the intervals `θ̃ ± z (σ̂²/N)^{1/2}` have asymptotic coverage
`Pr(|G| ≤ z)`, `G ~ N(0, 1)`.

## Main statements

* `tendstoInMeasure_dmlVarianceEst_sub`: **Theorem 3.2**, first assertion, in `o_P(1)` form:
  `σ̂² − σ² → 0` in probability for any `θ̃` with `θ̃ − θ₀ → 0` in probability; the DML2 and
  DML1 cases are `tendstoInMeasure_dmlVarianceEst_sub_dml2` and
  `tendstoInMeasure_dmlVarianceEst_sub_dml1`.
* `tendstoInMeasure_studentized_sub_sum_dmlInfluence` (and `_dml2`, `_dml1`): **Theorem 3.2**,
  second assertion, expansion form: `√N σ̂⁻¹ (θ̃ − θ₀) − N^{-1/2} ∑ᵢ ψ̄(Wᵢ) → 0` in probability.
* `tendstoInDistribution_studentized_of_expansion` (and `_dml2`, `_dml1`): **Theorem 3.2**,
  second assertion: `√N (θ̃ − θ₀) / σ̂ ⇝ N(0, 1)`.
* `tendsto_measure_abs_sub_le_of_expansion` (and `_dml2`, `_dml1`): **Corollary 3.1** for
  `d_θ = 1`: `Pr(|θ̃ − θ₀| ≤ z (σ̂²/N)^{1/2}) → Pr(|G| ≤ z)` for every `z ≥ 0`; with
  `z = Φ⁻¹(1 − α/2)` the limit is `1 − α`.
* `tendstoInMeasure_sub_of_expansion`: consistency `θ̃ − θ₀ → 0` from the expansion (3.10).
* Probabilistic tools: `tendstoInMeasure_mean_sub_integral` (a weak law of large numbers for
  triangular arrays under uniform integrability, replacing the von Bahr–Esseen step (A.25)),
  `tendstoInMeasure_mean_sub_integral_of_rpow` (its `p`-th moment form, `p > 1`),
  `measure_le_mean_crossFit_le`, `tendstoInMeasure_mean_crossFit`,
  `isBoundedInProbability_mean_crossFit` (the conditional Markov bounds of cross-fitting for
  `R_N` on pp. C59–C60), `abs_mean_mul_le` (Cauchy–Schwarz for `I_{kjl,1}`).
* Non-vacuity: `tendstoInMeasure_dmlVarianceEst_signLaw` and
  `tendsto_measure_abs_mean_le_signLaw` (two-point law, score `w − θ`, trivial nuisance: the
  sample variance converges to `1` and the intervals have the normal coverage).

## Deviations from the paper

* Scalar parameter, `ℓ = 1` in Corollary 3.1. The vector expansion of Theorem 3.1 is in the
  companion file on vector parameters; the matrix variance estimator and Corollary 3.1 for
  `ℓ′θ₀` are in `EmpiricalProcess.Literature.DoubleMLVectorVariance`.
* The remainder is `o_P(1)`, not `O_P(ϱ_N)`; the paper's condition
  `δ_N ≥ N^{-[(1−2/q) ∧ 1/2]}` is not used. The statements are along an arbitrary sequence of
  laws `Pₙ`; the paper's uniformity over `P ∈ 𝒫_N` is its own reduction to such sequences
  (pp. C27, C53) and is not restated.
* The consistency theorem is stated for any `θ̃` with `θ̃ − θ₀ → 0` in probability, which is
  all the proof uses; the studentization and coverage theorems for any measurable `θ̃` with the
  expansion (3.10). DML1 and DML2 are special cases.
* Corollary 3.1 is stated with a general critical value `z ≥ 0` and limit `Pr(|G| ≤ z)`; the
  normal quantile function is not used.
* The step (A.25) uses a truncation argument (weak law under uniform integrability) instead of
  the von Bahr–Esseen inequality, so no rate is obtained.

## Not formalized

The uniform-in-`𝒫_N` restatements. The rate `O_P(ϱ_N)` is proved for a vector parameter
(which covers `d = 1`) in `EmpiricalProcess.Literature.DoubleMLVectorRates`, and Corollary 3.2
in `EmpiricalProcess.Literature.DoubleMLEfficiency`.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ### Markov bounds for sample means, unconditional and under cross-fitting -/

section Markov

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The expectation of the sample mean `n⁻¹ ∑ᵢ f(yᵢ)` under the product law `Pⁿ` is `P f`
(`n ≥ 1`). -/
theorem integral_mean_pi (P : Measure 𝒳) [IsProbabilityMeasure P] {f : 𝒳 → ℝ}
    (hf : Integrable f P) {n : ℕ} (hn : n ≠ 0) :
    ∫ y, (n : ℝ)⁻¹ * ∑ i : Fin n, f (y i) ∂(Measure.pi fun _ : Fin n => P) = ∫ x, f x ∂P := by
  have hi : ∀ i : Fin n, ∫ y, f (y i) ∂(Measure.pi fun _ : Fin n => P) = ∫ x, f x ∂P :=
    fun i => by
      have hmp := measurePreserving_eval (fun _ : Fin n => P) i
      rw [← integral_map (measurable_pi_apply i).aemeasurable
        (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable), hmp.map_eq]
  rw [integral_const_mul, integral_finsetSum (f := fun i (y : Fin n → 𝒳) => f (y i)) _ fun i _ =>
    (measurePreserving_eval (fun _ : Fin n => P) i).integrable_comp_of_integrable hf]
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **Markov's inequality for the sample mean** under the product law `Pⁿ`: for `f ≥ 0`
integrable and `M > 0`, `Pⁿ(n⁻¹ ∑ᵢ f(yᵢ) ≥ M) ≤ P f / M`. -/
theorem measure_le_mean_pi_le (P : Measure 𝒳) [IsProbabilityMeasure P] {f : 𝒳 → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f P) {M : ℝ} (hM : 0 < M) (n : ℕ) :
    (Measure.pi fun _ : Fin n => P) {y | M ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f (y i)} ≤
      ENNReal.ofReal ((∫ x, f x ∂P) / M) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : {y : Fin 0 → 𝒳 | M ≤ ((0 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 0, f (y i)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy => by
        simp only [Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty, mul_zero] at hy
        linarith
    rw [this, measure_empty]; exact zero_le
  set Pn := Measure.pi fun _ : Fin n => P
  have hint : Integrable (fun y : Fin n → 𝒳 => (n : ℝ)⁻¹ * ∑ i : Fin n, f (y i)) Pn :=
    (integrable_finsetSum _ fun i _ =>
      (measurePreserving_eval (fun _ : Fin n => P) i).integrable_comp_of_integrable hf).const_mul _
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun y =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ => hf0 (y i))) hint M
  rw [integral_mean_pi P hf hn.ne'] at hmk
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hM).2 hmk)

variable {Ω : Type*} [MeasurableSpace Ω] {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- **The conditional Markov bound of cross-fitting** (the bound on `R_N` on pp. C59–C60 of the
proof of Theorem 3.2): let the main sample `S` have law `Pⁿ` and the nuisance estimate `Z` be
independent of `S`. If `h ≥ 0` is jointly measurable and `P h(z, ·) ≤ v` for `z` in a
measurable set `T`, then `Pr(n⁻¹ ∑ᵢ h(Z, Sᵢ) ≥ M) ≤ Pr(Z ∉ T) + v / M` for `M > 0`. -/
theorem measure_le_mean_crossFit_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ} {S : Ω → Fin n → 𝒳} (hS : Measurable S)
    (hlaw : μ.map S = Measure.pi fun _ => P) {Z : Ω → 𝒵} (hZ : Measurable Z)
    (hind : IndepFun Z S μ) {T : Set 𝒵} (hT : MeasurableSet T) {h : 𝒵 → 𝒳 → ℝ}
    (hh : Measurable (Function.uncurry h)) (h0 : ∀ z x, 0 ≤ h z x)
    (hint : ∀ z ∈ T, Integrable (h z) P) {v : ℝ} (hv : ∀ z ∈ T, ∫ x, h z x ∂P ≤ v)
    {M : ℝ} (hM : 0 < M) :
    μ {ω | M ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, h (Z ω) (S ω i)} ≤
      μ {ω | Z ω ∉ T} + ENNReal.ofReal (v / M) := by
  set B : Set (𝒵 × (Fin n → 𝒳)) :=
    {p | p.1 ∈ T ∧ M ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, h p.1 (p.2 i)} with hB
  have hmean : Measurable fun p : 𝒵 × (Fin n → 𝒳) => (n : ℝ)⁻¹ * ∑ i : Fin n, h p.1 (p.2 i) :=
    (Finset.measurable_sum _ fun i _ =>
      hh.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).const_mul _
  have hBm : MeasurableSet B :=
    (measurable_fst hT).inter (measurableSet_le measurable_const hmean)
  have hjoint : μ.map (fun ω => (Z ω, S ω)) = (μ.map Z).prod (Measure.pi fun _ => P) := by
    rw [hind.map_prod_eq_prod_map_map hZ.aemeasurable hS.aemeasurable, hlaw]
  have hBle : μ ((fun ω => (Z ω, S ω)) ⁻¹' B) ≤ ENNReal.ofReal (v / M) := by
    calc μ ((fun ω => (Z ω, S ω)) ⁻¹' B)
        = μ.map (fun ω => (Z ω, S ω)) B := by rw [Measure.map_apply (hZ.prodMk hS) hBm]
      _ = ∫⁻ z, (Measure.pi fun _ : Fin n => P) (Prod.mk z ⁻¹' B) ∂(μ.map Z) := by
          rw [hjoint, Measure.prod_apply hBm]
      _ ≤ ∫⁻ _z, ENNReal.ofReal (v / M) ∂(μ.map Z) := by
          refine lintegral_mono fun z => ?_
          by_cases hz : z ∈ T
          · have hsub : Prod.mk z ⁻¹' B =
                {y : Fin n → 𝒳 | M ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, h z (y i)} := by
              ext y; simp [hB, hz]
            rw [hsub]
            exact (measure_le_mean_pi_le P (h0 z) (hint z hz) hM n).trans
              (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hv z hz) hM.le))
          · have hsub : Prod.mk z ⁻¹' B = ∅ := by
              ext y; simp [hB, hz]
            rw [hsub, measure_empty]; exact zero_le
      _ = ENNReal.ofReal (v / M) := by rw [lintegral_const, measure_univ, mul_one]
  calc μ {ω | M ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, h (Z ω) (S ω i)}
      ≤ μ ({ω | Z ω ∉ T} ∪ (fun ω => (Z ω, S ω)) ⁻¹' B) := by
        refine measure_mono fun ω hω => ?_
        by_cases hz : Z ω ∈ T
        · exact Or.inr ⟨hz, hω⟩
        · exact Or.inl hz
    _ ≤ μ {ω | Z ω ∉ T} + μ ((fun ω => (Z ω, S ω)) ⁻¹' B) := measure_union_le _ _
    _ ≤ μ {ω | Z ω ∉ T} + ENNReal.ofReal (v / M) := add_le_add le_rfl hBle

/-- **Cross-fitting, `o_P(1)` form of the conditional Markov bound** (pp. C59–C60): along a
sequence, if `Pr(Zₙ ∉ Tₙ) → 0` and `Pₙ hₙ(z, ·) ≤ vₙ → 0` for `z ∈ Tₙ` (`hₙ ≥ 0`), then
`n⁻¹ ∑ᵢ hₙ(Zₙ, Sₙᵢ) → 0` in probability. -/
theorem tendstoInMeasure_mean_crossFit {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ℕ → Measure 𝒳) [∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω → Fin n → 𝒳}
    (hS : ∀ n, Measurable (S n)) (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n)
    {Z : ℕ → Ω → 𝒵} (hZ : ∀ n, Measurable (Z n)) (hind : ∀ n, IndepFun (Z n) (S n) μ)
    {T : ℕ → Set 𝒵} (hT : ∀ n, MeasurableSet (T n))
    (hZT : Tendsto (fun n => μ {ω | Z n ω ∉ T n}) atTop (𝓝 0))
    {h : ℕ → 𝒵 → 𝒳 → ℝ} (hh : ∀ n, Measurable (Function.uncurry (h n)))
    (h0 : ∀ n z x, 0 ≤ h n z x) (hint : ∀ n, ∀ z ∈ T n, Integrable (h n z) (P n))
    {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0)) (hV : ∀ n, ∀ z ∈ T n, ∫ x, h n z x ∂(P n) ≤ v n) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i : Fin n, h n (Z n ω) (S n ω i))
      atTop 0 := by
  rw [tendstoInMeasure_zero_iff_abs]
  intro ε hε
  have hlim : Tendsto (fun n => μ {ω | Z n ω ∉ T n} + ENNReal.ofReal (v n / ε)) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun n => ENNReal.ofReal (v n / ε)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hv.div_const ε)
    simpa using hZT.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => ?_
  have h1 := measure_le_mean_crossFit_le (P n) (hS n) (hlaw n) (hZ n) (hind n) (hT n) (hh n)
    (h0 n) (hint n) (hV n) hε
  refine le_trans (measure_mono fun ω hω => ?_) h1
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rwa [abs_of_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ => h0 n _ _))] at hω

/-- **Cross-fitting, `O_P(1)` form of the conditional Markov bound** (p. C59): along a
sequence, if `Pr(Zₙ ∉ Tₙ) → 0` and `Pₙ hₙ(z, ·) ≤ C` for `z ∈ Tₙ` (`hₙ ≥ 0`), then
`n⁻¹ ∑ᵢ hₙ(Zₙ, Sₙᵢ) = O_P(1)`. -/
theorem isBoundedInProbability_mean_crossFit {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ℕ → Measure 𝒳) [∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω → Fin n → 𝒳}
    (hS : ∀ n, Measurable (S n)) (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n)
    {Z : ℕ → Ω → 𝒵} (hZ : ∀ n, Measurable (Z n)) (hind : ∀ n, IndepFun (Z n) (S n) μ)
    {T : ℕ → Set 𝒵} (hT : ∀ n, MeasurableSet (T n))
    (hZT : Tendsto (fun n => μ {ω | Z n ω ∉ T n}) atTop (𝓝 0))
    {h : ℕ → 𝒵 → 𝒳 → ℝ} (hh : ∀ n, Measurable (Function.uncurry (h n)))
    (h0 : ∀ n z x, 0 ≤ h n z x) (hint : ∀ n, ∀ z ∈ T n, Integrable (h n z) (P n))
    {C : ℝ} (hV : ∀ n, ∀ z ∈ T n, ∫ x, h n z x ∂(P n) ≤ C) :
    IsBoundedInProbability μ
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i : Fin n, h n (Z n ω) (S n ω i)) := by
  intro δ hδ
  have hlim : Tendsto (fun M : ℝ => ENNReal.ofReal (|C| / M)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_id)
  obtain ⟨M, hM, hMpos⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 hlim (δ / 2) (ENNReal.half_pos hδ.ne')).and
      (eventually_gt_atTop 0)).exists
  refine ⟨M, ?_⟩
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hZT) (δ / 2) (ENNReal.half_pos hδ.ne')]
    with n hn
  have h1 := measure_le_mean_crossFit_le (P n) (hS n) (hlaw n) (hZ n) (hind n) (hT n) (hh n)
    (h0 n) (hint n) (fun z hz => (hV n z hz).trans (le_abs_self C)) hMpos
  calc μ {ω | M ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, h n (Z n ω) (S n ω i)|}
      = μ {ω | M ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, h n (Z n ω) (S n ω i)} := by
        congr 1; ext ω
        simp only [Set.mem_ofPred_eq]
        rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun i _ => h0 n _ _))]
    _ ≤ μ {ω | Z n ω ∉ T n} + ENNReal.ofReal (|C| / M) := h1
    _ ≤ δ / 2 + δ / 2 := add_le_add hn hM
    _ = δ := ENNReal.add_halves δ

end Markov

/-! ### A weak law of large numbers for triangular arrays -/

section WeakLaw

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- `n⁻¹ ∑ᵢ g(yᵢ) − P g = n^{-1/2} 𝔾ₙ g` for `n ≥ 1`. -/
theorem mean_sub_integral_eq_empProc {n : ℕ} (hn : n ≠ 0) (P : Measure 𝒳) (g : 𝒳 → ℝ)
    (y : Fin n → 𝒳) :
    (n : ℝ)⁻¹ * ∑ i, g (y i) - ∫ x, g x ∂P = (Real.sqrt n)⁻¹ * empProc P g y := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
  unfold empProc
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, ← mul_inv, hs, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ hn'.ne', one_mul]

/-- **A weak law of large numbers for triangular arrays** (used for the bound (A.25) on
`I_{kjl,2}` in the proof of Theorem 3.2, p. C58): if the rows `Sₙ` have law `(Pₙ)ⁿ` and the
`fₙ` are uniformly integrable, `sup_n Pₙ(|fₙ| 1{|fₙ| > M}) → 0` as `M → ∞`, then
`n⁻¹ ∑ᵢ fₙ(Sₙᵢ) − Pₙ fₙ → 0` in probability. The paper uses the von Bahr–Esseen inequality
with `p = q/2` to get the rate `N^{2/q − 1}`; this `o_P(1)` form uses truncation and
Chebyshev's inequality instead. -/
theorem tendstoInMeasure_mean_sub_integral {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ℕ → Measure 𝒳) [∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω → Fin n → 𝒳}
    (hS : ∀ n, Measurable (S n)) (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n)
    {f : ℕ → 𝒳 → ℝ} (hf : ∀ n, Measurable (f n)) (hfi : ∀ n, Integrable (f n) (P n))
    (hUI : ∀ ε, 0 < ε → ∃ M, ∀ n,
      ∫ x, {x | M < |f n x|}.indicator (fun x => |f n x|) x ∂(P n) ≤ ε) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ i, f n (S n ω i) - ∫ x, f n x ∂(P n)) atTop 0 := by
  rw [tendstoInMeasure_zero_iff_abs]
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  by_cases htop : δ = ⊤
  · exact Eventually.of_forall fun n => htop ▸ le_top
  have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
  set d : ℝ := min δ.toReal 1 with hd
  have hd0 : 0 < d := lt_min hδr one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdδ : ENNReal.ofReal (d / 2) ≤ δ / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
    exact ENNReal.div_le_div_right
      ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ENNReal.ofReal_toReal_le) 2
  obtain ⟨M, hM⟩ := hUI (ε * d / 8) (by positivity)
  set g : ℕ → 𝒳 → ℝ := fun n x => if |f n x| ≤ M then f n x else 0 with hg
  set t : ℕ → 𝒳 → ℝ := fun n x => if |f n x| ≤ M then 0 else f n x with ht
  have hgm : ∀ n, Measurable (g n) := fun n =>
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (hf n)) measurable_const)
      (hf n) measurable_const
  have hgb : ∀ n x, |g n x| ≤ |M| := fun n x => by
    simp only [hg]
    split_ifs with h
    · exact h.trans (le_abs_self M)
    · simp
  have hgL2 : ∀ n, MemLp (g n) 2 (P n) := fun n =>
    MemLp.of_bound (hgm n).aestronglyMeasurable |M| (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hgb n x)
  have hgi : ∀ n, Integrable (g n) (P n) := fun n => (hgL2 n).integrable one_le_two
  have hfgt : ∀ n x, f n x = g n x + t n x := fun n x => by
    simp only [hg, ht]; split_ifs <;> simp
  have hti : ∀ n, Integrable (t n) (P n) := fun n =>
    ((hfi n).sub (hgi n)).congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]; rw [hfgt n x]; ring)
  have htabs : ∀ n x, |t n x| = {x | M < |f n x|}.indicator (fun x => |f n x|) x :=
    fun n x => by
      by_cases h : |f n x| ≤ M
      · simp [ht, h]
      · have : x ∈ {x | M < |f n x|} := by simpa using h
        simp [ht, h, Set.indicator_of_mem this]
  have htail : ∀ n, ∫ x, |t n x| ∂(P n) ≤ ε * d / 8 := fun n => by
    simp_rw [htabs]; exact hM n
  have hA : ∀ᶠ n : ℕ in atTop, μ {ω | ε / 2 ≤
      |(n : ℝ)⁻¹ * ∑ i, g n (S n ω i) - ∫ x, g n x ∂(P n)|} ≤ δ / 2 := by
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (4 * M ^ 2 / ε ^ 2 * (n : ℝ)⁻¹)) atTop
        (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          (4 * M ^ 2 / ε ^ 2))
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 hlim) (δ / 2) (ENNReal.half_pos hδ.ne'),
      eventually_ne_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    refine le_trans ?_ hn
    calc μ {ω | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i, g n (S n ω i) - ∫ x, g n x ∂(P n)|}
        ≤ μ (S n ⁻¹' {y | Real.sqrt n * (ε / 2) ≤ |empProc (P n) (g n) y|}) := by
          refine measure_mono fun ω hω => ?_
          simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
          rw [mean_sub_integral_eq_empProc hn0, abs_mul, abs_inv, abs_of_pos hsq,
            le_inv_mul_iff₀ hsq] at hω
          exact hω
      _ ≤ (μ.map (S n)) {y | Real.sqrt n * (ε / 2) ≤ |empProc (P n) (g n) y|} :=
          Measure.le_map_apply (hS n).aemeasurable _
      _ = (Measure.pi fun _ : Fin n => P n)
            {y | Real.sqrt n * (ε / 2) ≤ |empProc (P n) (g n) y|} := by rw [hlaw n]
      _ ≤ ENNReal.ofReal ((∫ x, g n x ^ 2 ∂(P n)) / (Real.sqrt n * (ε / 2)) ^ 2) :=
          measure_abs_empProc_ge_le (P n) (hgL2 n) (by positivity) n
      _ ≤ ENNReal.ofReal (4 * M ^ 2 / ε ^ 2 * (n : ℝ)⁻¹) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hg2 : ∫ x, g n x ^ 2 ∂(P n) ≤ M ^ 2 := by
            calc ∫ x, g n x ^ 2 ∂(P n) ≤ ∫ _x, M ^ 2 ∂(P n) :=
                  integral_mono (hgL2 n).integrable_sq (integrable_const _) fun x => by
                    rw [← sq_abs (g n x), ← sq_abs M]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hgb n x) 2
              _ = M ^ 2 := by simp
          rw [mul_pow, Real.sq_sqrt hn'.le, div_le_iff₀ (by positivity)]
          calc ∫ x, g n x ^ 2 ∂(P n) ≤ M ^ 2 := hg2
            _ = 4 * M ^ 2 / ε ^ 2 * (n : ℝ)⁻¹ * (n * (ε / 2) ^ 2) := by
                field_simp; ring
  have hB : ∀ n : ℕ, μ {ω | ε / 2 ≤
      |(n : ℝ)⁻¹ * ∑ i, t n (S n ω i) - ∫ x, t n x ∂(P n)|} ≤ δ / 2 := fun n => by
    have hPt : |∫ x, t n x ∂(P n)| ≤ ε * d / 8 :=
      abs_integral_le_integral_abs.trans (htail n)
    calc μ {ω | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i, t n (S n ω i) - ∫ x, t n x ∂(P n)|}
        ≤ μ (S n ⁻¹' {y | ε / 4 ≤ (n : ℝ)⁻¹ * ∑ i, |t n (y i)|}) := by
          refine measure_mono fun ω hω => ?_
          simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
          have h1 : |(n : ℝ)⁻¹ * ∑ i, t n (S n ω i)| ≤
              (n : ℝ)⁻¹ * ∑ i, |t n (S n ω i)| := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.2 (Nat.cast_nonneg _))
          have h2 := abs_sub ((n : ℝ)⁻¹ * ∑ i, t n (S n ω i)) (∫ x, t n x ∂(P n))
          have h3 : ε * d / 8 ≤ ε / 8 := by nlinarith
          linarith
      _ ≤ (μ.map (S n)) {y | ε / 4 ≤ (n : ℝ)⁻¹ * ∑ i, |t n (y i)|} :=
          Measure.le_map_apply (hS n).aemeasurable _
      _ = (Measure.pi fun _ : Fin n => P n) {y | ε / 4 ≤ (n : ℝ)⁻¹ * ∑ i, |t n (y i)|} := by
          rw [hlaw n]
      _ ≤ ENNReal.ofReal ((∫ x, |t n x| ∂(P n)) / (ε / 4)) :=
          measure_le_mean_pi_le (P n) (fun x => abs_nonneg _) (hti n).abs (by positivity) n
      _ ≤ ENNReal.ofReal (d / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_iff₀ (by positivity)]
          calc ∫ x, |t n x| ∂(P n) ≤ ε * d / 8 := htail n
            _ = d / 2 * (ε / 4) := by ring
      _ ≤ δ / 2 := hdδ
  filter_upwards [hA] with n hn
  calc μ {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i, f n (S n ω i) - ∫ x, f n x ∂(P n)|}
      ≤ μ ({ω | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i, g n (S n ω i) - ∫ x, g n x ∂(P n)|} ∪
          {ω | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i, t n (S n ω i) - ∫ x, t n x ∂(P n)|}) := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        have hs : ∑ i, f n (S n ω i) = ∑ i, g n (S n ω i) + ∑ i, t n (S n ω i) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hfgt n _
        have hi : ∫ x, f n x ∂(P n) = ∫ x, g n x ∂(P n) + ∫ x, t n x ∂(P n) := by
          rw [← integral_add (hgi n) (hti n)]
          exact integral_congr_ae (Eventually.of_forall fun x => hfgt n x)
        have heq : (n : ℝ)⁻¹ * ∑ i, f n (S n ω i) - ∫ x, f n x ∂(P n) =
            ((n : ℝ)⁻¹ * ∑ i, g n (S n ω i) - ∫ x, g n x ∂(P n)) +
            ((n : ℝ)⁻¹ * ∑ i, t n (S n ω i) - ∫ x, t n x ∂(P n)) := by
          rw [hs, hi]; ring
        rw [heq] at hω
        by_contra hc
        push Not at hc
        have := abs_add_le ((n : ℝ)⁻¹ * ∑ i, g n (S n ω i) - ∫ x, g n x ∂(P n))
          ((n : ℝ)⁻¹ * ∑ i, t n (S n ω i) - ∫ x, t n x ∂(P n))
        linarith [hc.1, hc.2]
    _ ≤ _ := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hn (hB n)
    _ = δ := ENNReal.add_halves δ

/-- The tail bound `P(|f| 1{|f| > M}) ≤ P|f|^p / M^{p−1}` for `p ≥ 1` and `M > 0`. -/
theorem integral_indicator_abs_le_of_rpow {P : Measure 𝒳} {f : 𝒳 → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hi : Integrable (fun x => |f x| ^ p) P) {M : ℝ} (hM : 0 < M) :
    ∫ x, {x | M < |f x|}.indicator (fun x => |f x|) x ∂P ≤
      (∫ x, |f x| ^ p ∂P) / M ^ (p - 1) := by
  have hMp : 0 < M ^ (p - 1) := Real.rpow_pos_of_pos hM _
  rw [← integral_div]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
    Set.indicator_nonneg (fun x _ => abs_nonneg _) x) (hi.div_const _)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : M < |f x|
  · rw [Set.indicator_of_mem (by exact hx), le_div_iff₀ hMp]
    have hfx : 0 < |f x| := hM.trans hx
    calc |f x| * M ^ (p - 1) ≤ |f x| * |f x| ^ (p - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM.le hx.le (by linarith)) hfx.le
      _ = |f x| ^ p := by
          rw [← Real.rpow_one_add' hfx.le (by linarith)]
          congr 1; ring
  · rw [Set.indicator_of_notMem (by exact hx)]
    exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hMp.le

/-- `|x| ≤ 1 + |x|^p` for `p ≥ 1`. -/
theorem abs_le_one_add_abs_rpow {p : ℝ} (hp : 1 ≤ p) (x : ℝ) : |x| ≤ 1 + |x| ^ p := by
  rcases le_or_gt |x| 1 with h | h
  · linarith [Real.rpow_nonneg (abs_nonneg x) p]
  · have h2 : |x| ^ (1 : ℝ) ≤ |x| ^ p := Real.rpow_le_rpow_of_exponent_le h.le hp
    rw [Real.rpow_one] at h2
    linarith

/-- **The weak law under a `p`-th moment bound**, `p > 1` (the von Bahr–Esseen step of the
proof of Theorem 3.2, p. C58, in `o_P(1)` form): if `sup_n Pₙ |fₙ|^p ≤ C`, then
`n⁻¹ ∑ᵢ fₙ(Sₙᵢ) − Pₙ fₙ → 0` in probability. -/
theorem tendstoInMeasure_mean_sub_integral_of_rpow {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ℕ → Measure 𝒳) [∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω → Fin n → 𝒳}
    (hS : ∀ n, Measurable (S n)) (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n)
    {f : ℕ → 𝒳 → ℝ} (hf : ∀ n, Measurable (f n)) {p C : ℝ} (hp : 1 < p)
    (hi : ∀ n, Integrable (fun x => |f n x| ^ p) (P n))
    (hC : ∀ n, ∫ x, |f n x| ^ p ∂(P n) ≤ C) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ i, f n (S n ω i) - ∫ x, f n x ∂(P n)) atTop 0 := by
  have hfi : ∀ n, Integrable (f n) (P n) := fun n =>
    Integrable.mono' ((integrable_const 1).add (hi n)) (hf n).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact abs_le_one_add_abs_rpow hp.le (f n x))
  refine tendstoInMeasure_mean_sub_integral P hS hlaw hf hfi fun ε hε => ?_
  have hlim : Tendsto (fun M : ℝ => |C| / M ^ (p - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))
  obtain ⟨M, hM, hMpos⟩ :=
    ((hlim.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  refine ⟨M, fun n => ?_⟩
  refine (integral_indicator_abs_le_of_rpow hp.le (hi n) hMpos).trans ?_
  refine le_trans ?_ hM.le
  exact div_le_div_of_nonneg_right ((hC n).trans (le_abs_self C))
    (Real.rpow_pos_of_pos hMpos _).le

end WeakLaw

/-! ### Elementary rules: square roots, constants, and the map `(a, b) ↦ a⁻² b` -/

section Rules

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A bounded deterministic sequence is bounded in probability. -/
theorem isBoundedInProbability_const {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n, |a n| ≤ C) :
    IsBoundedInProbability μ (fun n (_ : Ω) => a n) := by
  intro δ _
  refine ⟨C + 1, Eventually.of_forall fun n => ?_⟩
  have : {ω : Ω | C + 1 ≤ |a n|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω => by
      simp only [Set.mem_ofPred_eq] at hω; linarith [ha n]
  rw [this, measure_empty]; exact zero_le

/-- Square roots of variables bounded in probability are bounded in probability. -/
theorem IsBoundedInProbability.sqrt {X : ℕ → Ω → ℝ} (hX : IsBoundedInProbability μ X) :
    IsBoundedInProbability μ (fun n ω => Real.sqrt (X n ω)) := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hX δ hδ
  refine ⟨Real.sqrt |M| + 1, hM.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hω
  by_contra hc
  push Not at hc
  have h1 : Real.sqrt (X n ω) ≤ Real.sqrt |M| :=
    Real.sqrt_le_sqrt ((le_abs_self _).trans (hc.le.trans (le_abs_self M)))
  linarith

/-- Square roots of variables tending to `0` in probability tend to `0` in probability. -/
theorem tendstoInMeasure_zero_sqrt {X : ℕ → Ω → ℝ} (hX : TendstoInMeasure μ X atTop 0) :
    TendstoInMeasure μ (fun n ω => Real.sqrt (X n ω)) atTop 0 := by
  rw [tendstoInMeasure_zero_iff_abs] at *
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX (ε ^ 2) (by positivity))
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hω
  by_contra hc
  push Not at hc
  have : Real.sqrt (X n ω) < ε := by
    calc Real.sqrt (X n ω) ≤ Real.sqrt |X n ω| := Real.sqrt_le_sqrt (le_abs_self _)
      _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg _) hc
      _ = ε := Real.sqrt_sq hε.le
  linarith

/-- **The plug-in step for `Ĵ₀⁻¹ Σ̂ (Ĵ₀⁻¹)′`** (proof of Theorem 3.2, p. C57, scalar case): if
`Aₙ − aₙ → 0` and `Bₙ − bₙ → 0` in probability, with `c ≤ |aₙ| ≤ C₁` (`c > 0`) and
`|bₙ| ≤ C₂`, then `Aₙ⁻² Bₙ − aₙ⁻² bₙ → 0` in probability. -/
theorem tendstoInMeasure_inv_sq_mul_sub {A B : ℕ → Ω → ℝ} {a b : ℕ → ℝ} {c C₁ C₂ : ℝ}
    (hc : 0 < c) (ha : ∀ n, c ≤ |a n|) (ha' : ∀ n, |a n| ≤ C₁) (hb : ∀ n, |b n| ≤ C₂)
    (hA : TendstoInMeasure μ (fun n ω => A n ω - a n) atTop 0)
    (hB : TendstoInMeasure μ (fun n ω => B n ω - b n) atTop 0) :
    TendstoInMeasure μ (fun n ω => (A n ω)⁻¹ ^ 2 * B n ω - (a n)⁻¹ ^ 2 * b n) atTop 0 := by
  have hE : Tendsto (fun n => μ {ω | |A n ω - a n| < c / 2}ᶜ) atTop (𝓝 0) := by
    refine ((tendstoInMeasure_zero_iff_abs.1 hA) (c / 2) (half_pos hc)).congr fun n => ?_
    congr 1; ext ω; simp
  set K₂ : ℝ := C₂ * (2 * C₁ + c) * (4 / c ^ 2 * (1 / c ^ 2)) with hK₂
  have hY : TendstoInMeasure μ (fun n ω => 4 / c ^ 2 * |B n ω - b n| +
      K₂ * |A n ω - a n|) atTop 0 :=
    tendstoInMeasure_zero_add
      (tendstoInMeasure_zero_const_mul (c := fun _ => 4 / c ^ 2) (C := |4 / c ^ 2|)
        (tendstoInMeasure_zero_abs hB) fun _ => le_rfl)
      (tendstoInMeasure_zero_const_mul (c := fun _ => K₂) (C := |K₂|)
        (tendstoInMeasure_zero_abs hA) fun _ => le_rfl)
  refine tendstoInMeasure_zero_of_abs_le_on hE hY (Eventually.of_forall fun n ω hω => ?_)
  have hω' : |A n ω - a n| < c / 2 := hω
  have han := ha n
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (hb n)
  have ha0 : a n ≠ 0 := fun h => by rw [h, abs_zero] at han; linarith
  have hAc : c / 2 ≤ |A n ω| := by
    have := abs_sub_abs_le_abs_sub (a n) (A n ω)
    rw [abs_sub_comm] at this
    linarith
  have hA0 : A n ω ≠ 0 := fun h => by rw [h, abs_zero] at hAc; linarith
  have hiA : (A n ω)⁻¹ ^ 2 ≤ 4 / c ^ 2 := by
    rw [← sq_abs, abs_inv]
    calc |A n ω|⁻¹ ^ 2 ≤ (c / 2)⁻¹ ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.2 (abs_nonneg _)) (inv_anti₀ (half_pos hc) hAc) 2
      _ = 4 / c ^ 2 := by field_simp; norm_num
  have hia : (a n)⁻¹ ^ 2 ≤ 1 / c ^ 2 := by
    rw [← sq_abs, abs_inv]
    calc |a n|⁻¹ ^ 2 ≤ c⁻¹ ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.2 (abs_nonneg _)) (inv_anti₀ hc han) 2
      _ = 1 / c ^ 2 := by rw [inv_pow, one_div]
  have hsum : |a n + A n ω| ≤ 2 * C₁ + c := by
    have h1 : a n + A n ω = 2 * a n + (A n ω - a n) := by ring
    rw [h1]
    calc |2 * a n + (A n ω - a n)| ≤ |2 * a n| + |A n ω - a n| := abs_add_le _ _
      _ = 2 * |a n| + |A n ω - a n| := by rw [abs_mul, abs_two]
      _ ≤ 2 * C₁ + c := by linarith [ha' n]
  have hkey : (A n ω)⁻¹ ^ 2 * B n ω - (a n)⁻¹ ^ 2 * b n = (A n ω)⁻¹ ^ 2 * (B n ω - b n) +
      b n * ((a n - A n ω) * (a n + A n ω) * ((A n ω)⁻¹ ^ 2 * (a n)⁻¹ ^ 2)) := by
    field_simp; ring
  rw [hkey]
  refine le_trans ?_ (le_abs_self _)
  calc |(A n ω)⁻¹ ^ 2 * (B n ω - b n) +
        b n * ((a n - A n ω) * (a n + A n ω) * ((A n ω)⁻¹ ^ 2 * (a n)⁻¹ ^ 2))|
      ≤ |(A n ω)⁻¹ ^ 2 * (B n ω - b n)| +
        |b n * ((a n - A n ω) * (a n + A n ω) * ((A n ω)⁻¹ ^ 2 * (a n)⁻¹ ^ 2))| :=
        abs_add_le _ _
    _ = (A n ω)⁻¹ ^ 2 * |B n ω - b n| +
        |b n| * |A n ω - a n| * |a n + A n ω| * ((A n ω)⁻¹ ^ 2 * (a n)⁻¹ ^ 2) := by
        simp only [abs_mul]
        rw [abs_of_nonneg (sq_nonneg ((A n ω)⁻¹)), abs_of_nonneg (sq_nonneg ((a n)⁻¹)),
          abs_sub_comm (a n)]
        ring
    _ ≤ 4 / c ^ 2 * |B n ω - b n| +
        C₂ * |A n ω - a n| * (2 * C₁ + c) * (4 / c ^ 2 * (1 / c ^ 2)) := by
        have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (ha' n)
        have t1 : (A n ω)⁻¹ ^ 2 * |B n ω - b n| ≤ 4 / c ^ 2 * |B n ω - b n| :=
          mul_le_mul_of_nonneg_right hiA (abs_nonneg _)
        have hprod : (A n ω)⁻¹ ^ 2 * (a n)⁻¹ ^ 2 ≤ 4 / c ^ 2 * (1 / c ^ 2) :=
          mul_le_mul hiA hia (sq_nonneg _) (by positivity)
        have t2 : |b n| * |A n ω - a n| * |a n + A n ω| * ((A n ω)⁻¹ ^ 2 * (a n)⁻¹ ^ 2) ≤
            C₂ * |A n ω - a n| * (2 * C₁ + c) * (4 / c ^ 2 * (1 / c ^ 2)) := by
          refine mul_le_mul ?_ hprod (by positivity)
            (mul_nonneg (mul_nonneg hC₂ (abs_nonneg _)) (by linarith))
          refine mul_le_mul ?_ hsum (abs_nonneg _) (mul_nonneg hC₂ (abs_nonneg _))
          exact mul_le_mul_of_nonneg_right (hb n) (abs_nonneg _)
        linarith
    _ = 4 / c ^ 2 * |B n ω - b n| + K₂ * |A n ω - a n| := by rw [hK₂]; ring

/-- **The ratio step of studentization**: if `Vₙ − vₙ → 0` in probability and `vₙ ≥ c > 0`,
then `√vₙ / √Vₙ − 1 → 0` in probability. -/
theorem tendstoInMeasure_sqrt_div_sqrt_sub_one {V : ℕ → Ω → ℝ} {v : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hv : ∀ n, c ≤ v n)
    (hV : TendstoInMeasure μ (fun n ω => V n ω - v n) atTop 0) :
    TendstoInMeasure μ (fun n ω => Real.sqrt (v n) / Real.sqrt (V n ω) - 1) atTop 0 := by
  have hE : Tendsto (fun n => μ {ω | |V n ω - v n| < c / 2}ᶜ) atTop (𝓝 0) := by
    refine ((tendstoInMeasure_zero_iff_abs.1 hV) (c / 2) (half_pos hc)).congr fun n => ?_
    congr 1; ext ω; simp
  set K₀ : ℝ := (Real.sqrt c * Real.sqrt (c / 2))⁻¹ with hK₀
  have hY : TendstoInMeasure μ (fun n ω => K₀ * |V n ω - v n|) atTop 0 :=
    tendstoInMeasure_zero_const_mul (c := fun _ => K₀) (C := |K₀|)
      (tendstoInMeasure_zero_abs hV) fun _ => le_rfl
  refine tendstoInMeasure_zero_of_abs_le_on hE hY (Eventually.of_forall fun n ω hω => ?_)
  have hω' : |V n ω - v n| < c / 2 := hω
  have hvn := hv n
  have hVc : c / 2 ≤ V n ω := by
    have := neg_abs_le (V n ω - v n); linarith
  have hs : Real.sqrt c ≤ Real.sqrt (v n) := Real.sqrt_le_sqrt hvn
  have hS : Real.sqrt (c / 2) ≤ Real.sqrt (V n ω) := Real.sqrt_le_sqrt hVc
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hSc : 0 < Real.sqrt (c / 2) := Real.sqrt_pos.2 (half_pos hc)
  have hs0 : 0 < Real.sqrt (v n) := hsc.trans_le hs
  have hS0 : 0 < Real.sqrt (V n ω) := hSc.trans_le hS
  have hid : (Real.sqrt (v n) / Real.sqrt (V n ω) - 1) *
      ((Real.sqrt (v n) + Real.sqrt (V n ω)) * Real.sqrt (V n ω)) = v n - V n ω := by
    have h1 := Real.sq_sqrt (show 0 ≤ v n by linarith)
    have h2 := Real.sq_sqrt (show 0 ≤ V n ω by linarith)
    field_simp
    nlinarith [h1, h2]
  have hpos : 0 < (Real.sqrt (v n) + Real.sqrt (V n ω)) * Real.sqrt (V n ω) := by positivity
  have hlow : Real.sqrt c * Real.sqrt (c / 2) ≤
      (Real.sqrt (v n) + Real.sqrt (V n ω)) * Real.sqrt (V n ω) := by
    calc Real.sqrt c * Real.sqrt (c / 2) ≤ Real.sqrt (v n) * Real.sqrt (V n ω) :=
          mul_le_mul hs hS hSc.le hs0.le
      _ ≤ (Real.sqrt (v n) + Real.sqrt (V n ω)) * Real.sqrt (V n ω) :=
          mul_le_mul_of_nonneg_right (by linarith) hS0.le
  have heq : Real.sqrt (v n) / Real.sqrt (V n ω) - 1 =
      (v n - V n ω) / ((Real.sqrt (v n) + Real.sqrt (V n ω)) * Real.sqrt (V n ω)) := by
    rw [eq_div_iff hpos.ne', hid]
  rw [heq, abs_div, abs_of_pos hpos, abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  rw [hK₀, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hlow

/-- **Cauchy–Schwarz for sample means**: `|n⁻¹ ∑ᵢ aᵢ bᵢ| ≤ (n⁻¹ ∑ᵢ aᵢ²)^{1/2} (n⁻¹ ∑ᵢ bᵢ²)^{1/2}`
(the step bounding `I_{kjl,1}` on p. C59). -/
theorem abs_mean_mul_le {n : ℕ} (a b : Fin n → ℝ) :
    |(n : ℝ)⁻¹ * ∑ i, a i * b i| ≤
      Real.sqrt ((n : ℝ)⁻¹ * ∑ i, a i ^ 2) * Real.sqrt ((n : ℝ)⁻¹ * ∑ i, b i ^ 2) := by
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |a i|) (fun i => |b i|)
  simp only [sq_abs] at hcs
  have h1 : |∑ i, a i * b i| ≤ ∑ i, |a i| * |b i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => abs_mul _ _
  rw [abs_mul, abs_of_nonneg hn, Real.sqrt_mul hn, Real.sqrt_mul hn]
  calc (n : ℝ)⁻¹ * |∑ i, a i * b i|
      ≤ (n : ℝ)⁻¹ * (Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans hcs) hn
    _ = Real.sqrt (n : ℝ)⁻¹ * Real.sqrt (∑ i, a i ^ 2) *
        (Real.sqrt (n : ℝ)⁻¹ * Real.sqrt (∑ i, b i ^ 2)) := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hn]

end Rules

/-! ### The variance estimator -/

section Estimator

variable {𝒲 𝒵 : Type*}

/-- **The variance estimator of Theorem 3.2** (p. C27) in the scalar case,
`σ̂² = Ĵ₀⁻² K⁻¹ ∑ₖ E_{n,k} ψ(W; θ, η̂_{0,k})²`, with `Ĵ₀ = K⁻¹ ∑ₖ E_{n,k} ψᵃ(W; η̂_{0,k})`
(`dmlJacobian`). Evaluated at `θ = θ̃` (DML1 or DML2). -/
noncomputable def dmlVarianceEst {K n : ℕ} (ψa ψb : 𝒵 → 𝒲 → ℝ) (y : Fin K × Fin n → 𝒲)
    (z : Fin K → 𝒵) (θ : ℝ) : ℝ :=
  (dmlJacobian ψa y z)⁻¹ ^ 2 *
    ((K : ℝ)⁻¹ * ∑ k, foldMean y k (fun w => linearScore ψa ψb θ (z k) w ^ 2))

variable [MeasurableSpace 𝒲]

omit [MeasurableSpace 𝒲] in
theorem foldMean_le_foldMean {K n : ℕ} (y : Fin K × Fin n → 𝒲) (k : Fin K) {f g : 𝒲 → ℝ}
    (h : ∀ w, f w ≤ g w) : foldMean y k f ≤ foldMean y k g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => h _)
    (inv_nonneg.2 (Nat.cast_nonneg _))

omit [MeasurableSpace 𝒲] in
theorem foldMean_nonneg {K n : ℕ} (y : Fin K × Fin n → 𝒲) (k : Fin K) {f : 𝒲 → ℝ}
    (h : ∀ w, 0 ≤ f w) : 0 ≤ foldMean y k f :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => h _)

omit [MeasurableSpace 𝒲] in
theorem foldMean_const_mul_add_const_mul {K n : ℕ} (y : Fin K × Fin n → 𝒲) (k : Fin K)
    (a b : ℝ) (f g : 𝒲 → ℝ) :
    foldMean y k (fun w => a * f w + b * g w) = a * foldMean y k f + b * foldMean y k g := by
  unfold foldMean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- `σ² = J₀⁻² Pₙ ψ(·; θ₀, η₀)²` (Theorem 3.1, scalar case). -/
theorem dmlSigma_sq_eq (P : ℕ → Measure 𝒲) (ψa ψb : 𝒵 → 𝒲 → ℝ) (θ₀ : ℕ → ℝ) (η₀ : ℕ → 𝒵)
    (n : ℕ) :
    dmlSigma P ψa ψb θ₀ η₀ n ^ 2 = (trueJacobian P ψa η₀ n)⁻¹ ^ 2 *
      ∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2 ∂(P n) := by
  unfold dmlSigma
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun w => sq_nonneg _)]
  simp only [inv_pow, sq_abs]

variable [MeasurableSpace 𝒵] {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_dmlVarianceEst {K n : ℕ} {ψa ψb : 𝒵 → 𝒲 → ℝ}
    (ha : Measurable (Function.uncurry ψa)) (hb : Measurable (Function.uncurry ψb))
    {X : Fin K × Fin n → Ω → 𝒲} (hX : ∀ j, Measurable (X j)) {Z : Fin K → Ω → 𝒵}
    (hZ : ∀ k, Measurable (Z k)) {θh : Ω → ℝ} (hθ : Measurable θh) :
    Measurable fun ω => dmlVarianceEst ψa ψb (fun j => X j ω) (fun k => Z k ω) (θh ω) := by
  unfold dmlVarianceEst dmlJacobian foldMean linearScore
  have h1 : ∀ k i, Measurable fun ω => ψa (Z k ω) (X (k, i) ω) := fun k i =>
    ha.comp ((hZ k).prodMk (hX (k, i)))
  have h2 : ∀ k i, Measurable fun ω => ψb (Z k ω) (X (k, i) ω) := fun k i =>
    hb.comp ((hZ k).prodMk (hX (k, i)))
  exact ((((Finset.measurable_sum _ fun k _ =>
    (Finset.measurable_sum _ fun i _ => h1 k i).const_mul _).const_mul _).inv).pow_const 2).mul
    ((Finset.measurable_sum _ fun k _ => (Finset.measurable_sum _ fun i _ =>
      (((h1 k i).mul hθ).add (h2 k i)).pow_const 2).const_mul _).const_mul _)

end Estimator

/-- `|x²|^{q/2} = |x|^q`. -/
theorem abs_sq_rpow_half (x q : ℝ) : |x ^ 2| ^ (q / 2) = |x| ^ q := by
  rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
  congr 1; push_cast; ring

section Theorem32

variable {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa ψb : 𝒵 → 𝒲 → ℝ} {θ₀ : ℕ → ℝ} {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ}
  {δ : ℕ → ℝ}

/-- **The bound (A.25)** on `I_{kjl,2}` with `j = l = 1` (proof of Theorem 3.2, p. C58), in
`o_P(1)` form: `E_{n,k} ψ(W; θ₀, η₀)² − Pₙ ψ(·; θ₀, η₀)² → 0` in probability, from the weak
law with `p = q/2 > 1`. -/
theorem tendstoInMeasure_foldMean_score_sq_sub (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) (k : Fin K) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      foldMean (fun j => X n j ω) k (fun w => linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2) -
        ∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2 ∂(P n)) atTop 0 :=
  tendstoInMeasure_mean_sub_integral_of_rpow P
    (S := fun n ω => foldSample (fun j => X n j ω) k)
    (fun n => measurable_foldSample (hS.measurable_sample n) k)
    (fun n => map_foldSample_eq_pi (hS.measurable_sample n) (hS.iIndepFun_sample n)
      (hS.map_sample n) k)
    (f := fun n w => linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2)
    (fun n => (hA.measurable_score n _).pow_const 2) (p := q / 2) (C := c₁ ^ q)
    (by linarith [hA.two_lt_q])
    (fun n => by simp_rw [abs_sq_rpow_half]; exact hA.integrable_score n _ (hA.mem_T n))
    (fun n => by simp_rw [abs_sq_rpow_half]; exact hA.moment_score n _ (hA.mem_T n))

/-- `E_{n,k} ψᵃ(W; η̂_{0,k})² = O_P(1)` (the first term of (A.26), p. C59), by the conditional
Markov bound. -/
theorem isBoundedInProbability_foldMean_ψa_sq (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) (k : Fin K) :
    IsBoundedInProbability μ (fun (n : ℕ) ω =>
      foldMean (fun j => X n j ω) k (fun w => ψa (Z n k ω) w ^ 2)) :=
  isBoundedInProbability_mean_crossFit P (S := fun n ω => foldSample (fun j => X n j ω) k)
    (fun n => measurable_foldSample (hS.measurable_sample n) k)
    (fun n => map_foldSample_eq_pi (hS.measurable_sample n) (hS.iIndepFun_sample n)
      (hS.map_sample n) k)
    (Z := fun n => Z n k) (fun n => hS.measurable_nuisance n k)
    (fun n => hS.indepFun_nuisance n k) hA.measurableSet_T (hZT k)
    (h := fun _ z w => ψa z w ^ 2) (fun _ => hA.measurable_ψa.pow_const 2)
    (fun _ _ _ => sq_nonneg _) (fun n z hz => (hA.memLp_ψa n z hz).integrable_sq)
    (C := 1 + c₁ ^ q) (fun n z hz => hA.integral_ψa_sq_le n z hz)

/-- `E_{n,k}(ψ(W; θ₀, η̂_{0,k}) − ψ(W; θ₀, η₀))² → 0` in probability (the second term of
(A.26), p. C59: its conditional expectation on `{η̂_{0,k} ∈ T_N}` is at most `(r′_N)²`). -/
theorem tendstoInMeasure_foldMean_score_diff_sq (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) (k : Fin K) :
    TendstoInMeasure μ (fun (n : ℕ) ω => foldMean (fun j => X n j ω) k (fun w =>
      (linearScore ψa ψb (θ₀ n) (Z n k ω) w - linearScore ψa ψb (θ₀ n) (η₀ n) w) ^ 2))
      atTop 0 :=
  tendstoInMeasure_mean_crossFit P (S := fun n ω => foldSample (fun j => X n j ω) k)
    (fun n => measurable_foldSample (hS.measurable_sample n) k)
    (fun n => map_foldSample_eq_pi (hS.measurable_sample n) (hS.iIndepFun_sample n)
      (hS.map_sample n) k)
    (Z := fun n => Z n k) (fun n => hS.measurable_nuisance n k)
    (fun n => hS.indepFun_nuisance n k) hA.measurableSet_T (hZT k)
    (h := fun n z w => (linearScore ψa ψb (θ₀ n) z w - linearScore ψa ψb (θ₀ n) (η₀ n) w) ^ 2)
    (fun n => ((measurable_linearScore hA.measurable_ψa hA.measurable_ψb (θ₀ n)).sub
      ((hA.measurable_score n (η₀ n)).comp measurable_snd)).pow_const 2)
    (fun _ _ _ => sq_nonneg _)
    (fun n z hz => ((hA.memLp_score n z hz).sub (hA.memLp_score n _ (hA.mem_T n))).integrable_sq)
    (v := fun n => δ n ^ 2) (by simpa using hA.tendsto_δ.pow 2) hA.rate_score

/-- **The bound (A.23)** (proof of Theorem 3.2, pp. C58–C60), scalar case, `o_P(1)` form, for
one fold `k`: for any `θ̃` with `θ̃ − θ₀ → 0` in probability,
`E_{n,k} ψ(W; θ̃, η̂_{0,k})² − Pₙ ψ(·; θ₀, η₀)² → 0` in probability. The proof is in the spirit
of the paper's bound (`j = l = 1`): `I_{kjl,2}` by the weak law,
`I_{kjl,1} ≤ R_N + 2 R_N^{1/2} (E_{n,k} ψ₀²)^{1/2}` by Cauchy–Schwarz,
and `R_N → 0` from (A.26). -/
theorem tendstoInMeasure_foldMean_estScore_sq_sub (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) {θh : ℕ → Ω → ℝ}
    (hθ : TendstoInMeasure μ (fun n ω => θh n ω - θ₀ n) atTop 0) (k : Fin K) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      foldMean (fun j => X n j ω) k (fun w => linearScore ψa ψb (θh n ω) (Z n k ω) w ^ 2) -
        ∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2 ∂(P n)) atTop 0 := by
  set ψ₀ : ℕ → 𝒲 → ℝ := fun n => linearScore ψa ψb (θ₀ n) (η₀ n) with hψ₀
  set R : ℕ → Ω → ℝ := fun n ω => foldMean (fun j => X n j ω) k
    (fun w => (linearScore ψa ψb (θh n ω) (Z n k ω) w - ψ₀ n w) ^ 2) with hRdef
  set S0 : ℕ → Ω → ℝ := fun n ω => foldMean (fun j => X n j ω) k (fun w => ψ₀ n w ^ 2)
    with hS0def
  set F2 : ℕ → Ω → ℝ := fun n ω => foldMean (fun j => X n j ω) k (fun w => ψa (Z n k ω) w ^ 2)
    with hF2def
  set F3 : ℕ → Ω → ℝ := fun n ω => foldMean (fun j => X n j ω) k (fun w =>
    (linearScore ψa ψb (θ₀ n) (Z n k ω) w - ψ₀ n w) ^ 2) with hF3def
  have hF2 : IsBoundedInProbability μ F2 := isBoundedInProbability_foldMean_ψa_sq hS hA hZT k
  have hF3 : TendstoInMeasure μ F3 atTop 0 := tendstoInMeasure_foldMean_score_diff_sq hS hA hZT k
  have hθ2 : TendstoInMeasure μ (fun n ω => (θh n ω - θ₀ n) * (θh n ω - θ₀ n)) atTop 0 :=
    tendstoInMeasure_zero_mul_of_isBoundedInProbability
      (IsBoundedInProbability.of_tendstoInMeasure hθ) hθ
  have hR : TendstoInMeasure μ R atTop 0 := by
    have hY : TendstoInMeasure μ (fun n ω => 2 * (F2 n ω * ((θh n ω - θ₀ n) *
        (θh n ω - θ₀ n))) + 2 * F3 n ω) atTop 0 :=
      tendstoInMeasure_zero_add
        (tendstoInMeasure_zero_const_mul (c := fun _ => 2) (C := 2)
          (tendstoInMeasure_zero_mul_of_isBoundedInProbability hF2 hθ2) fun _ => by norm_num)
        (tendstoInMeasure_zero_const_mul (c := fun _ => 2) (C := 2) hF3 fun _ => by norm_num)
    refine tendstoInMeasure_zero_of_abs_le_on (A := fun _ => Set.univ) (by simp) hY
      (Eventually.of_forall fun n ω _ => ?_)
    have hR0 : 0 ≤ R n ω := foldMean_nonneg _ _ fun w => sq_nonneg _
    have hle : R n ω ≤ 2 * (F2 n ω * ((θh n ω - θ₀ n) * (θh n ω - θ₀ n))) + 2 * F3 n ω := by
      have h1 := foldMean_le_foldMean (fun j => X n j ω) k
        (f := fun w => (linearScore ψa ψb (θh n ω) (Z n k ω) w - ψ₀ n w) ^ 2)
        (g := fun w => (2 * (θh n ω - θ₀ n) ^ 2) * ψa (Z n k ω) w ^ 2 +
          2 * (linearScore ψa ψb (θ₀ n) (Z n k ω) w - ψ₀ n w) ^ 2) fun w => by
          have he : linearScore ψa ψb (θh n ω) (Z n k ω) w - ψ₀ n w =
              ψa (Z n k ω) w * (θh n ω - θ₀ n) +
                (linearScore ψa ψb (θ₀ n) (Z n k ω) w - ψ₀ n w) := by
            simp only [linearScore]; ring
          rw [he]
          nlinarith [sq_nonneg (ψa (Z n k ω) w * (θh n ω - θ₀ n) -
            (linearScore ψa ψb (θ₀ n) (Z n k ω) w - ψ₀ n w))]
      rw [foldMean_const_mul_add_const_mul] at h1
      calc R n ω ≤ _ := h1
        _ = _ := by simp only [hF2def, hF3def]; ring
    rw [abs_of_nonneg hR0]
    exact hle.trans (le_abs_self _)
  have hC1 := tendstoInMeasure_foldMean_score_sq_sub hS hA k
  have hS0 : IsBoundedInProbability μ S0 := by
    have h := (IsBoundedInProbability.of_tendstoInMeasure hC1).add
      (isBoundedInProbability_const (μ := μ)
        (a := fun n => ∫ w, ψ₀ n w ^ 2 ∂(P n)) (C := 1 + c₁ ^ q) fun n => by
          rw [abs_of_nonneg (integral_nonneg fun w => sq_nonneg _)]
          exact hA.integral_score_sq_le n)
    have heq : (fun (n : ℕ) ω => foldMean (fun j => X n j ω) k (fun w => ψ₀ n w ^ 2) -
        ∫ w, ψ₀ n w ^ 2 ∂(P n) + ∫ w, ψ₀ n w ^ 2 ∂(P n)) = S0 := by
      funext n ω; simp only [hS0def]; ring
    rw [← heq]; exact h
  have hΔ : TendstoInMeasure μ (fun (n : ℕ) ω =>
      foldMean (fun j => X n j ω) k (fun w => linearScore ψa ψb (θh n ω) (Z n k ω) w ^ 2) -
        S0 n ω) atTop 0 := by
    have hY : TendstoInMeasure μ (fun n ω => R n ω +
        2 * (Real.sqrt (S0 n ω) * Real.sqrt (R n ω))) atTop 0 :=
      tendstoInMeasure_zero_add hR (tendstoInMeasure_zero_const_mul (c := fun _ => 2) (C := 2)
        (tendstoInMeasure_zero_mul_of_isBoundedInProbability hS0.sqrt
          (tendstoInMeasure_zero_sqrt hR)) fun _ => by norm_num)
    refine tendstoInMeasure_zero_of_abs_le_on (A := fun _ => Set.univ) (by simp) hY
      (Eventually.of_forall fun n ω _ => ?_)
    set d : 𝒲 → ℝ := fun w => linearScore ψa ψb (θh n ω) (Z n k ω) w - ψ₀ n w with hd
    have hsplit : foldMean (fun j => X n j ω) k
        (fun w => linearScore ψa ψb (θh n ω) (Z n k ω) w ^ 2) - S0 n ω =
        R n ω + 2 * ((n : ℝ)⁻¹ * ∑ i, d (X n (k, i) ω) * ψ₀ n (X n (k, i) ω)) := by
      simp only [hRdef, hS0def, foldMean, hd, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hcs := abs_mean_mul_le (fun i => d (X n (k, i) ω)) (fun i => ψ₀ n (X n (k, i) ω))
    have hRe : (n : ℝ)⁻¹ * ∑ i, d (X n (k, i) ω) ^ 2 = R n ω := rfl
    have hSe : (n : ℝ)⁻¹ * ∑ i, ψ₀ n (X n (k, i) ω) ^ 2 = S0 n ω := rfl
    rw [hRe, hSe] at hcs
    rw [hsplit]
    have hR0 : 0 ≤ R n ω := foldMean_nonneg _ _ fun w => sq_nonneg _
    refine le_trans ?_ (le_abs_self _)
    calc |R n ω + 2 * ((n : ℝ)⁻¹ * ∑ i, d (X n (k, i) ω) * ψ₀ n (X n (k, i) ω))|
        ≤ |R n ω| + |2 * ((n : ℝ)⁻¹ * ∑ i, d (X n (k, i) ω) * ψ₀ n (X n (k, i) ω))| :=
          abs_add_le _ _
      _ ≤ R n ω + 2 * (Real.sqrt (S0 n ω) * Real.sqrt (R n ω)) := by
          rw [abs_of_nonneg hR0, abs_mul, abs_two]
          nlinarith [hcs]
  refine (tendstoInMeasure_zero_add hΔ hC1).congr_left fun n => Eventually.of_forall
    fun ω => ?_
  simp only [hS0def, hψ₀]
  ring

/-- `Ĵ₀ − J₀ → 0` in probability (Step 2 of the proof of Theorem 3.1, (A.13), averaged over
the folds). -/
theorem tendstoInMeasure_dmlJacobian_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun (n : ℕ) ω => dmlJacobian ψa (fun j => X n j ω) (fun k => Z n k ω) -
      trueJacobian P ψa η₀ n) atTop 0 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have h := tendstoInMeasure_zero_const_mul (c := fun _ => (K : ℝ)⁻¹) (C := |(K : ℝ)⁻¹|)
    (tendstoInMeasure_zero_sum Finset.univ fun k _ =>
      tendstoInMeasure_foldJacobian_sub hS hA hZT k) fun _ => le_rfl
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [dmlJacobian]
  exact inv_mul_sum_sub_const hK0 _ _

/-- **Theorem 3.2** (p. C27; proof pp. C57–C60), scalar case, consistency form, along an
arbitrary sequence of laws: under the hypotheses of Theorem 3.1 (`CrossFitSample`,
`LinearScoreAssumptions`, `Pr(η̂_{0,k} ∉ T_N) → 0`), for any `θ̃` with `θ̃ − θ₀ → 0` in
probability, `σ̂² − σ² → 0` in probability, where `σ̂² = Ĵ₀⁻² K⁻¹ ∑ₖ E_{n,k} ψ(W; θ̃, η̂_{0,k})²`.
The paper states the rate `σ̂² = σ² + O_P(ϱ_N)`; here the remainder is `o_P(1)`, and the
paper's extra condition `δ_N ≥ N^{-[(1−2/q) ∧ 1/2]}` is not used. -/
theorem tendstoInMeasure_dmlVarianceEst_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) {θh : ℕ → Ω → ℝ}
    (hθ : TendstoInMeasure μ (fun n ω => θh n ω - θ₀ n) atTop 0) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      dmlVarianceEst ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) -
        dmlSigma P ψa ψb θ₀ η₀ n ^ 2) atTop 0 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have havg : TendstoInMeasure μ (fun (n : ℕ) ω => (K : ℝ)⁻¹ * ∑ k,
      foldMean (fun j => X n j ω) k (fun w => linearScore ψa ψb (θh n ω) (Z n k ω) w ^ 2) -
        ∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2 ∂(P n)) atTop 0 := by
    have h := tendstoInMeasure_zero_const_mul (c := fun _ => (K : ℝ)⁻¹) (C := |(K : ℝ)⁻¹|)
      (tendstoInMeasure_zero_sum Finset.univ fun k _ =>
        tendstoInMeasure_foldMean_estScore_sq_sub hS hA hZT hθ k) fun _ => le_rfl
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    exact inv_mul_sum_sub_const hK0 _ _
  have h := tendstoInMeasure_inv_sq_mul_sub (a := trueJacobian P ψa η₀)
    (b := fun n => ∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2 ∂(P n)) hA.c₀_pos
    (fun n => (hA.jacobian_bounds n).1) (fun n => (hA.jacobian_bounds n).2)
    (C₂ := 1 + c₁ ^ q) (fun n => by
      rw [abs_of_nonneg (integral_nonneg fun w => sq_nonneg _)]
      exact hA.integral_score_sq_le n)
    (tendstoInMeasure_dmlJacobian_sub hK hS hA hZT) havg
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [dmlVarianceEst, dmlSigma_sq_eq]

/-- The influence term `N^{-1/2} ∑ᵢ ψ̄(Wᵢ)` of Theorem 3.1 is bounded in probability
(Step 4 of the proof of Theorem 3.1, p. C56). -/
theorem isBoundedInProbability_sum_dmlInfluence (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) :
    IsBoundedInProbability μ (fun (n : ℕ) ω =>
      (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω)) := by
  have hL : IsBoundedInProbability μ (fun (n : ℕ) ω => (Real.sqrt K)⁻¹ * ∑ k,
      empProc (P n) (linearScore ψa ψb (θ₀ n) (η₀ n)) (foldSample (fun j => X n j ω) k)) :=
    (IsBoundedInProbability.sum Finset.univ fun k _ =>
      isBoundedInProbability_foldScore hS hA k).const_mul
      (c := fun _ => (Real.sqrt K)⁻¹) (C := |(Real.sqrt K)⁻¹|) fun _ => le_rfl
  have h := hL.const_mul (c := fun n => -((dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ *
    (trueJacobian P ψa η₀ n)⁻¹)) (C := (Real.sqrt c₀)⁻¹) fun n => by
      rw [abs_neg, abs_mul, abs_inv, abs_inv, abs_of_pos (hA.dmlSigma_pos n), ← mul_inv,
        hA.dmlSigma_mul_abs n]
      exact inv_anti₀ (Real.sqrt_pos.2 hA.c₀_pos) (Real.sqrt_le_sqrt (hA.variance_lower n))
  have heq : (fun (n : ℕ) ω => -((dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (trueJacobian P ψa η₀ n)⁻¹) *
      ((Real.sqrt K)⁻¹ * ∑ k, empProc (P n) (linearScore ψa ψb (θ₀ n) (η₀ n))
        (foldSample (fun j => X n j ω) k))) = fun (n : ℕ) ω =>
      (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω) := by
    funext n ω
    rw [sum_empProc_foldSample_eq (P n) (hA.integral_score n) (fun j => X n j ω)]
    simp only [dmlInfluence, ← Finset.mul_sum]
    ring
  rw [← heq]; exact h

/-- Under the expansion (3.10) of Theorem 3.1, `√N σ⁻¹(θ̃ − θ₀) = O_P(1)`. -/
theorem isBoundedInProbability_of_expansion (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) {θh : ℕ → Ω → ℝ}
    (hexp : TendstoInMeasure μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (θh n ω - θ₀ n) -
        (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω)) atTop 0) :
    IsBoundedInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (θh n ω - θ₀ n)) := by
  have h := (IsBoundedInProbability.of_tendstoInMeasure hexp).add
    (isBoundedInProbability_sum_dmlInfluence hS hA)
  simpa using h

/-- `σ ≤ c₀⁻¹ (1 + c₁^q)^{1/2}` under `LinearScoreAssumptions`. -/
theorem LinearScoreAssumptions.dmlSigma_le
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) (n : ℕ) :
    dmlSigma P ψa ψb θ₀ η₀ n ≤ c₀⁻¹ * Real.sqrt (1 + c₁ ^ q) := by
  unfold dmlSigma
  exact mul_le_mul (inv_anti₀ hA.c₀_pos (hA.jacobian_bounds n).1)
    (Real.sqrt_le_sqrt (hA.integral_score_sq_le n)) (Real.sqrt_nonneg _)
    (inv_nonneg.2 hA.c₀_pos.le)

omit [∀ n, IsProbabilityMeasure (P n)] in
/-- `σ² ≥ c₀ / c₁²` under `LinearScoreAssumptions`. -/
theorem LinearScoreAssumptions.div_sq_le_dmlSigma_sq
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) (n : ℕ) :
    c₀ / c₁ ^ 2 ≤ dmlSigma P ψa ψb θ₀ η₀ n ^ 2 := by
  have hc₁ : 0 < c₁ := hA.c₀_pos.trans_le ((hA.jacobian_bounds n).1.trans
    (hA.jacobian_bounds n).2)
  rw [dmlSigma_sq_eq, ← sq_abs (trueJacobian P ψa η₀ n)⁻¹, abs_inv, div_eq_inv_mul, ← inv_pow]
  have hJ : 0 < |trueJacobian P ψa η₀ n| :=
    hA.c₀_pos.trans_le (hA.jacobian_bounds n).1
  exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 hc₁.le)
    (inv_anti₀ hJ (hA.jacobian_bounds n).2) 2) (hA.variance_lower n) hA.c₀_pos.le
    (sq_nonneg _)

/-- **Consistency of the DML estimator** (from Theorem 3.1): under the expansion (3.10),
`θ̃ − θ₀ → 0` in probability. -/
theorem tendstoInMeasure_sub_of_expansion (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) {θh : ℕ → Ω → ℝ}
    (hexp : TendstoInMeasure μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (θh n ω - θ₀ n) -
        (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω)) atTop 0) :
    TendstoInMeasure μ (fun n ω => θh n ω - θ₀ n) atTop 0 := by
  have hX := isBoundedInProbability_of_expansion hS hA hexp
  set Cσ : ℝ := c₀⁻¹ * Real.sqrt (1 + c₁ ^ q)
  have ha : Tendsto (fun n : ℕ => dmlSigma P ψa ψb θ₀ η₀ n * (Real.sqrt (K * n))⁻¹) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (K : ℝ) * n) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (Nat.cast_pos.2 hK)
    have h2 : Tendsto (fun n : ℕ => Cσ * (Real.sqrt (K * n))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)).const_mul Cσ
    refine squeeze_zero (fun n => mul_nonneg (hA.dmlSigma_pos n).le
      (inv_nonneg.2 (Real.sqrt_nonneg _))) (fun n => ?_) h2
    exact mul_le_mul_of_nonneg_right (hA.dmlSigma_le n) (inv_nonneg.2 (Real.sqrt_nonneg _))
  have h := tendstoInMeasure_zero_mul_of_isBoundedInProbability hX
    (tendstoInMeasure_const_zero (μ := μ) ha)
  refine TendstoInMeasure.congr' ?_ EventuallyEq.rfl h
  filter_upwards [eventually_ne_atTop 0] with n hn
  refine Eventually.of_forall fun ω => ?_
  have hKn : 0 < Real.sqrt (K * n) := Real.sqrt_pos.2 (by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have : (0 : ℝ) < K := Nat.cast_pos.2 hK
    positivity)
  have hσ := (hA.dmlSigma_pos n).ne'
  field_simp

end Theorem32

/-! ### Studentization and confidence intervals -/

section Studentized

variable {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa ψb : 𝒵 → 𝒲 → ℝ} {θ₀ : ℕ → ℝ} {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ}
  {δ : ℕ → ℝ}

omit [∀ n, IsProbabilityMeasure (P n)] in
theorem LinearScoreAssumptions.div_sq_pos
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) : 0 < c₀ / c₁ ^ 2 := by
  have hc₁ : 0 < c₁ := hA.c₀_pos.trans_le ((hA.jacobian_bounds 0).1.trans
    (hA.jacobian_bounds 0).2)
  have := hA.c₀_pos
  positivity

/-- **Theorem 3.2, second assertion** (p. C27), scalar case, expansion form: `σ̂²` can replace
`σ²` in (3.10), `√N σ̂⁻¹ (θ̃ − θ₀) − N^{-1/2} ∑ᵢ ψ̄(Wᵢ) → 0` in probability, along an arbitrary
sequence of laws, for any `θ̃` satisfying the expansion (3.10) of Theorem 3.1 (`hexp`). Here
`σ̂ = (σ̂²)^{1/2}`, and the statistic is `0` when `σ̂ = 0`. The remainder is `o_P(1)`, not
`O_P(ϱ_N)`. -/
theorem tendstoInMeasure_studentized_sub_sum_dmlInfluence (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) {θh : ℕ → Ω → ℝ}
    (hexp : TendstoInMeasure μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (θh n ω - θ₀ n) -
        (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω)) atTop 0) :
    TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt (K * n) * (θh n ω - θ₀ n) /
      Real.sqrt (dmlVarianceEst ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)) -
        (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω)) atTop 0 := by
  have hθ := tendstoInMeasure_sub_of_expansion hK hS hA hexp
  have hV := tendstoInMeasure_dmlVarianceEst_sub hK hS hA hZT hθ
  have hr := tendstoInMeasure_sqrt_div_sqrt_sub_one hA.div_sq_pos hA.div_sq_le_dmlSigma_sq hV
  have hX := isBoundedInProbability_of_expansion hS hA hexp
  have hdiff := tendstoInMeasure_zero_add (tendstoInMeasure_zero_mul_of_isBoundedInProbability
    hX hr) hexp
  refine hdiff.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only
  rw [Real.sqrt_sq (hA.dmlSigma_pos n).le]
  have h1 : (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * dmlSigma P ψa ψb θ₀ η₀ n = 1 :=
    inv_mul_cancel₀ (hA.dmlSigma_pos n).ne'
  simp only [div_eq_mul_inv]
  linear_combination (Real.sqrt (K * n) * (θh n ω - θ₀ n) * (Real.sqrt
    (dmlVarianceEst ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)))⁻¹) * h1

/-- **Theorem 3.2, second assertion** (p. C27), scalar case: `√N (θ̃ − θ₀) / σ̂ ⇝ N(0, 1)`
along an arbitrary sequence of laws, for any measurable `θ̃` satisfying the expansion (3.10)
of Theorem 3.1 (`hexp`; see `tendstoInDistribution_studentized_dml2` and
`tendstoInDistribution_studentized_dml1`). Here `σ̂ = (σ̂²)^{1/2}`, and the statistic is `0`
when `σ̂ = 0`. The expansion itself is `tendstoInMeasure_studentized_sub_sum_dmlInfluence`. -/
theorem tendstoInDistribution_studentized_of_expansion (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) {θh : ℕ → Ω → ℝ}
    (hθm : ∀ n, Measurable (θh n))
    (hexp : TendstoInMeasure μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (θh n ω - θ₀ n) -
        (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω)) atTop 0) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (K * n) * (θh n ω - θ₀ n) /
      Real.sqrt (dmlVarianceEst ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)))
      atTop id (fun _ => μ) (gaussianReal 0 1) :=
  tendstoInDistribution_of_tendstoInMeasure_sub _ id
    (tendstoInDistribution_sum_dmlInfluence hK hS hA)
    (tendstoInMeasure_studentized_sub_sum_dmlInfluence hK hS hA hZT hexp) fun n =>
      ((measurable_const.mul ((hθm n).sub measurable_const)).div
        (Real.continuous_sqrt.measurable.comp (measurable_dmlVarianceEst hA.measurable_ψa
          hA.measurable_ψb (hS.measurable_sample n) (hS.measurable_nuisance n)
          (hθm n)))).aemeasurable

/-- **Corollary 3.1** (p. C27), scalar case (`d_θ = 1`, `ℓ = 1`), along an arbitrary sequence
of laws: for every `z ≥ 0` the interval `θ̃ ± z (σ̂²/N)^{1/2}` covers `θ₀` with probability
tending to `Pr(|G| ≤ z)`, `G ~ N(0, 1)`. With `z = Φ⁻¹(1 − α/2)` the limit is `1 − α`, the
paper's statement. Stated for any measurable `θ̃` satisfying the expansion (3.10); see
`tendsto_measure_abs_sub_le_dml2` and `tendsto_measure_abs_sub_le_dml1`. The paper's
uniformity over `P ∈ 𝒫_N` is its own reduction to sequences and is not restated. -/
theorem tendsto_measure_abs_sub_le_of_expansion (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) {θh : ℕ → Ω → ℝ}
    (hθm : ∀ n, Measurable (θh n))
    (hexp : TendstoInMeasure μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (θh n ω - θ₀ n) -
        (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω)) atTop 0)
    {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => μ {ω | |θh n ω - θ₀ n| ≤ z * Real.sqrt
      (dmlVarianceEst ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) / (K * n))})
      atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  set V : ℕ → Ω → ℝ := fun n ω =>
    dmlVarianceEst ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) with hVdef
  set tS : ℕ → Ω → ℝ := fun n ω => Real.sqrt (K * n) * (θh n ω - θ₀ n) / Real.sqrt (V n ω)
    with htS
  have hT : TendstoInDistribution tS atTop id (fun _ => μ) (gaussianReal 0 1) :=
    tendstoInDistribution_studentized_of_expansion hK hS hA hZT hθm hexp
  have htSm : ∀ n, Measurable (tS n) := fun n =>
    (measurable_const.mul ((hθm n).sub measurable_const)).div
      (Real.continuous_sqrt.measurable.comp (measurable_dmlVarianceEst hA.measurable_ψa
        hA.measurable_ψb (hS.measurable_sample n) (hS.measurable_nuisance n) (hθm n)))
  have hport : Tendsto (fun n => μ (tS n ⁻¹' Set.Icc (-z) z)) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hT.tendsto
      (E := Set.Icc (-z) z) (by
        simp only [Measure.coe_toProbabilityMeasure, Measure.map_id]
        rw [frontier_Icc (by linarith)]
        exact (Set.toFinite _).measure_zero _)
    simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at h
    refine h.congr fun n => ?_
    rw [Measure.map_apply (htSm n) measurableSet_Icc]
  set E : ℕ → Set Ω := fun n => {ω | V n ω ≤ 0} with hEdef
  have hE : Tendsto (fun n => μ (E n)) atTop (𝓝 0) := by
    have hV := tendstoInMeasure_dmlVarianceEst_sub hK hS hA hZT
      (tendstoInMeasure_sub_of_expansion hK hS hA hexp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendstoInMeasure_zero_iff_abs.1 hV) _ hA.div_sq_pos) (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    have hω' : V n ω ≤ 0 := hω
    have h1 := hA.div_sq_le_dmlSigma_sq n
    simp only [Set.mem_ofPred_eq]
    rw [abs_sub_comm]
    exact (h1.trans (by linarith)).trans (le_abs_self _)
  have hequiv : ∀ n : ℕ, n ≠ 0 → ∀ ω, ω ∉ E n →
      (|θh n ω - θ₀ n| ≤ z * Real.sqrt (V n ω / (K * n)) ↔ ω ∈ tS n ⁻¹' Set.Icc (-z) z) := by
    intro n hn ω hω
    have hV0 : 0 < V n ω := by
      simp only [hEdef, Set.mem_ofPred_eq, not_le] at hω; exact hω
    have hs : 0 < Real.sqrt (V n ω) := Real.sqrt_pos.2 hV0
    have hr : 0 < Real.sqrt (K * n) := Real.sqrt_pos.2 (by
      have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have : (0 : ℝ) < K := Nat.cast_pos.2 hK
      positivity)
    rw [Set.mem_preimage, Set.mem_Icc, ← abs_le, Real.sqrt_div hV0.le, htS]
    simp only
    rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hs, div_le_iff₀ hs, ← mul_div_assoc,
      le_div_iff₀ hr, mul_comm |θh n ω - θ₀ n|]
  set A : ℕ → Set Ω := fun n => {ω | |θh n ω - θ₀ n| ≤ z * Real.sqrt (V n ω / (K * n))}
    with hAdef
  set B : ℕ → Set Ω := fun n => tS n ⁻¹' Set.Icc (-z) z with hBdef
  have hAB : ∀ᶠ n : ℕ in atTop, μ (A n) ≤ μ (B n) + μ (E n) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases hωE : ω ∈ E n
    · exact Or.inr hωE
    · exact Or.inl ((hequiv n hn ω hωE).1 hω)
  have hBA : ∀ᶠ n : ℕ in atTop, μ (B n) - μ (E n) ≤ μ (A n) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    refine tsub_le_iff_right.2 ((measure_mono fun ω hω => ?_).trans (measure_union_le _ _))
    by_cases hωE : ω ∈ E n
    · exact Or.inr hωE
    · exact Or.inl ((hequiv n hn ω hωE).2 hω)
  have hup : Tendsto (fun n => μ (B n) + μ (E n)) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
    simpa using hport.add hE
  have hlow : Tendsto (fun n => μ (B n) - μ (E n)) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
    simpa using ENNReal.Tendsto.sub hport hE (Or.inr ENNReal.zero_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup hBA hAB

/-- **Theorem 3.2** (p. C27), scalar case, for the DML2 estimator: `σ̂² − σ² → 0` in
probability, under the hypotheses of Theorem 3.1 (`tendstoInMeasure_sqrt_mul_dml2_sub`). -/
theorem tendstoInMeasure_dmlVarianceEst_sub_dml2 (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML2Estimate ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θh n ω)) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      dmlVarianceEst ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) -
        dmlSigma P ψa ψb θ₀ η₀ n ^ 2) atTop 0 :=
  tendstoInMeasure_dmlVarianceEst_sub hK hS hA hZT (tendstoInMeasure_sub_of_expansion hK hS hA
    (tendstoInMeasure_sqrt_mul_dml2_sub hK hS hA hZT hε hθ))

/-- **Theorem 3.2** (p. C27), scalar case, for the DML1 estimator `θ̃ = K⁻¹ ∑ₖ θ̌ₖ`:
`σ̂² − σ² → 0` in probability, under the hypotheses of Theorem 3.1
(`tendstoInMeasure_sqrt_mul_dml1_sub`). -/
theorem tendstoInMeasure_dmlVarianceEst_sub_dml1 (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θc : ℕ → Ω → Fin K → ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML1Estimate ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω)) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      dmlVarianceEst ψa ψb (fun j => X n j ω) (fun k => Z n k ω) ((K : ℝ)⁻¹ * ∑ k, θc n ω k) -
        dmlSigma P ψa ψb θ₀ η₀ n ^ 2) atTop 0 :=
  tendstoInMeasure_dmlVarianceEst_sub hK hS hA hZT
    (θh := fun n ω => (K : ℝ)⁻¹ * ∑ k, θc n ω k) (tendstoInMeasure_sub_of_expansion hK hS hA
      (θh := fun n ω => (K : ℝ)⁻¹ * ∑ k, θc n ω k)
      (tendstoInMeasure_sqrt_mul_dml1_sub hK hS hA hZT hε hθ))

/-- **Theorem 3.2, second assertion** (p. C27), scalar case, DML2, expansion form:
`√N σ̂⁻¹ (θ̃ − θ₀) − N^{-1/2} ∑ᵢ ψ̄(Wᵢ) → 0` in probability. -/
theorem tendstoInMeasure_studentized_sub_sum_dmlInfluence_dml2 (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML2Estimate ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θh n ω)) :
    TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt (K * n) * (θh n ω - θ₀ n) /
      Real.sqrt (dmlVarianceEst ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)) -
        (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω)) atTop 0 :=
  tendstoInMeasure_studentized_sub_sum_dmlInfluence hK hS hA hZT
    (tendstoInMeasure_sqrt_mul_dml2_sub hK hS hA hZT hε hθ)

/-- **Theorem 3.2, second assertion** (p. C27), scalar case, DML1 (`θ̃ = K⁻¹ ∑ₖ θ̌ₖ`),
expansion form: `√N σ̂⁻¹ (θ̃ − θ₀) − N^{-1/2} ∑ᵢ ψ̄(Wᵢ) → 0` in probability. -/
theorem tendstoInMeasure_studentized_sub_sum_dmlInfluence_dml1 (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θc : ℕ → Ω → Fin K → ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML1Estimate ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω)) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((K : ℝ)⁻¹ * ∑ k, θc n ω k - θ₀ n) /
      Real.sqrt (dmlVarianceEst ψa ψb (fun j => X n j ω) (fun k => Z n k ω)
        ((K : ℝ)⁻¹ * ∑ k, θc n ω k)) -
        (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω)) atTop 0 :=
  tendstoInMeasure_studentized_sub_sum_dmlInfluence hK hS hA hZT
    (θh := fun n ω => (K : ℝ)⁻¹ * ∑ k, θc n ω k)
    (tendstoInMeasure_sqrt_mul_dml1_sub hK hS hA hZT hε hθ)

/-- **Theorem 3.2, second assertion** (p. C27), scalar case, DML2:
`√N (θ̃ − θ₀) / σ̂ ⇝ N(0, 1)`. -/
theorem tendstoInDistribution_studentized_dml2 (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → ℝ} (hθm : ∀ n, Measurable (θh n)) {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML2Estimate ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θh n ω)) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (K * n) * (θh n ω - θ₀ n) /
      Real.sqrt (dmlVarianceEst ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)))
      atTop id (fun _ => μ) (gaussianReal 0 1) :=
  tendstoInDistribution_studentized_of_expansion hK hS hA hZT hθm
    (tendstoInMeasure_sqrt_mul_dml2_sub hK hS hA hZT hε hθ)

/-- **Theorem 3.2, second assertion** (p. C27), scalar case, DML1 (`θ̃ = K⁻¹ ∑ₖ θ̌ₖ`):
`√N (θ̃ − θ₀) / σ̂ ⇝ N(0, 1)`. -/
theorem tendstoInDistribution_studentized_dml1 (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θc : ℕ → Ω → Fin K → ℝ} (hθm : ∀ n k, Measurable fun ω => θc n ω k) {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML1Estimate ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω)) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((K : ℝ)⁻¹ * ∑ k, θc n ω k - θ₀ n) /
      Real.sqrt (dmlVarianceEst ψa ψb (fun j => X n j ω) (fun k => Z n k ω)
        ((K : ℝ)⁻¹ * ∑ k, θc n ω k))) atTop id (fun _ => μ) (gaussianReal 0 1) :=
  tendstoInDistribution_studentized_of_expansion hK hS hA hZT
    (θh := fun n ω => (K : ℝ)⁻¹ * ∑ k, θc n ω k)
    (fun n => measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ => hθm n k))
    (tendstoInMeasure_sqrt_mul_dml1_sub hK hS hA hZT hε hθ)

/-- **Corollary 3.1** (p. C27), scalar case, DML2: `Pr(|θ̃ − θ₀| ≤ z (σ̂²/N)^{1/2}) →
Pr(|G| ≤ z)`, `G ~ N(0, 1)`, for every `z ≥ 0`. -/
theorem tendsto_measure_abs_sub_le_dml2 (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → ℝ} (hθm : ∀ n, Measurable (θh n)) {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML2Estimate ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θh n ω))
    {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => μ {ω | |θh n ω - θ₀ n| ≤ z * Real.sqrt
      (dmlVarianceEst ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) / (K * n))})
      atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) :=
  tendsto_measure_abs_sub_le_of_expansion hK hS hA hZT hθm
    (tendstoInMeasure_sqrt_mul_dml2_sub hK hS hA hZT hε hθ) hz

/-- **Corollary 3.1** (p. C27), scalar case, DML1 (`θ̃ = K⁻¹ ∑ₖ θ̌ₖ`):
`Pr(|θ̃ − θ₀| ≤ z (σ̂²/N)^{1/2}) → Pr(|G| ≤ z)`, `G ~ N(0, 1)`, for every `z ≥ 0`. -/
theorem tendsto_measure_abs_sub_le_dml1 (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θc : ℕ → Ω → Fin K → ℝ} (hθm : ∀ n k, Measurable fun ω => θc n ω k) {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML1Estimate ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω))
    {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => μ {ω | |(K : ℝ)⁻¹ * ∑ k, θc n ω k - θ₀ n| ≤ z * Real.sqrt
      (dmlVarianceEst ψa ψb (fun j => X n j ω) (fun k => Z n k ω)
        ((K : ℝ)⁻¹ * ∑ k, θc n ω k) / (K * n))})
      atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) :=
  tendsto_measure_abs_sub_le_of_expansion hK hS hA hZT
    (θh := fun n ω => (K : ℝ)⁻¹ * ∑ k, θc n ω k)
    (fun n => measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ => hθm n k))
    (tendstoInMeasure_sqrt_mul_dml1_sub hK hS hA hZT hε hθ) hz

end Studentized

/-! ### Non-vacuity: the sample mean of a two-point law -/

section Example

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- The fold-averaged sample mean `K⁻¹ ∑ₖ n⁻¹ ∑ᵢ Y(n, k, i)` is the DML2 estimate for the
score `w − θ` with the trivial nuisance. -/
theorem isDML2Estimate_signLaw_mean {Y : ℕ × ℕ × ℕ → Ω → ℝ} {K : ℕ} (hK : 0 < K) (n : ℕ)
    (ω : Ω) :
    IsDML2Estimate (fun (_ : Unit) _ => -1) (fun _ w => w)
      (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ()) 0
      ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω) := by
  refine isDML2Estimate_of_dml2Score_eq_zero ?_
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  set θ := (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω with hθdef
  show (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, (-1 * θ + Y (n, k, i) ω) = 0
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hk : ∀ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, (-1 * θ + Y (n, k, i) ω) =
        -θ + (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω := fun k => by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add]
      field_simp
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, ← hθdef]
    field_simp
    ring

/-- **Non-vacuity of Theorem 3.2**: for an i.i.d. array with the two-point law `(δ₁ + δ₋₁)/2`,
the score `w − θ` and the trivial nuisance, the DML2 estimator is the sample mean `θ̃` and the
variance estimator `σ̂² = K⁻¹ ∑ₖ n⁻¹ ∑ᵢ (Wᵢ − θ̃)²` converges in probability to `σ² = 1`. The
hypotheses of `tendstoInMeasure_dmlVarianceEst_sub_dml2` hold with a nondegenerate variance;
the example does not exercise the estimation of a nuisance. -/
theorem tendstoInMeasure_dmlVarianceEst_signLaw {Y : ℕ × ℕ × ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLaw)
    {K : ℕ} (hK : 0 < K) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      dmlVarianceEst (fun (_ : Unit) _ => -1) (fun _ w => w)
        (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ())
        ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω) - 1) atTop 0 := by
  have h := tendstoInMeasure_dmlVarianceEst_sub_dml2 hK (crossFitSample_of_iid hY hind hlaw K)
    linearScoreAssumptions_signLaw (fun k => by simp)
    (θh := fun n ω => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω)
    (ε := fun _ => 0) (by simp) (fun n ω => isDML2Estimate_signLaw_mean hK n ω)
  have hσ : ∀ n, dmlSigma (fun _ => signLaw) (fun (_ : Unit) _ => -1) (fun _ w => w)
      (fun _ => 0) (fun _ => ()) n ^ 2 = 1 := fun n => by
    simp [dmlSigma, trueJacobian, linearScore, integral_signLaw]
  simpa only [hσ] using h

/-- **Non-vacuity of Corollary 3.1**: in the two-point example, the interval
`θ̃ ± z (σ̂²/N)^{1/2}` covers `θ₀ = 0` with probability tending to `Pr(|G| ≤ z)`,
`G ~ N(0, 1)`. -/
theorem tendsto_measure_abs_mean_le_signLaw {Y : ℕ × ℕ × ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLaw)
    {K : ℕ} (hK : 0 < K) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => μ {ω |
      |(K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω| ≤ z * Real.sqrt
        (dmlVarianceEst (fun (_ : Unit) _ => -1) (fun _ w => w)
          (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ())
          ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω) / (K * n))})
      atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have h := tendsto_measure_abs_sub_le_dml2 hK (crossFitSample_of_iid hY hind hlaw K)
    linearScoreAssumptions_signLaw (fun k => by simp)
    (θh := fun n ω => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω)
    (fun n => measurable_const.mul (Finset.measurable_sum Finset.univ fun k : Fin K => fun _ =>
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i : Fin n => fun _ => hY (n, k, i))))
    (ε := fun _ => 0) (by simp) (fun n ω => isDML2Estimate_signLaw_mean hK n ω) hz
  simpa only [sub_zero] using h

end Example

end EmpiricalProcess.DoubleML
