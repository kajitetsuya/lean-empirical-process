/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKEnvelopeRates
import EmpiricalProcess.Literature.CCKNonnegSums

/-!
# The variance-sensitive rate of the empirical bootstrap coupling for envelopes in `L^q`

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: assumptions (A)–(C) (p. 3635); the complexity
  `Kₙ` (p. 3636); Theorem 2.3 with the rate `δₙ⁽³⁾` (p. 3637); Theorem 3.1 (p. 3638); the proof
  of Theorem 2.3 with (22), (28), (29) and Steps 1–4 (pp. 3644–3646); Lemmas 6.4 and 6.5
  (p. 3650).

## Main results

Data `y = (y₁, …, yₙ)` i.i.d. `μ`; a countable class `{f_t}` with `|f_t| ≤ F`, VC type with
envelope `F` and constants `(A, v)`; the moment conditions of [CCK16], assumption (C), for
`k = 2, 3, 4`: `P|F|^q ≤ b^q`, `P f_t² ≤ σ²`, `P|f_t|³ ≤ σ² b`, `P f_t⁴ ≤ σ² b²`,
`0 ≤ σ ≤ b`, `q ≥ 3`. Write `L = rateComplexity p n A v` (the analogue of `Kₙ` for a net of
size `p`, as in `CCKEnvelopeRates`), `M = b (n/γ)^{1/q}` (`envLevel`) and
`g_t = f_t 1{F ≤ M}` (`envelopeTruncFamily`).

1. **The data terms of the comparison given the data** (`efronTailX_eq_zero_of_le`,
   `efronTailY_le_of_var`, `cube_mean_multiplierNetData_le_eight`): the tail term `M_X`
   vanishes once `T₀ ≥ 2M` (as in [CCK16], Step 3, p. 3645, from (29)); the Gaussian tail term
   `M_Y` is at most `2 (√6 (V √(log p) + V))⁴/T₀` when the empirical variances of the net are
   at most `V²`; centring costs a factor `8` in the third moments.
2. **The third-moment event (28)** (`measureReal_exists_cube_mean_gt_le`, through
   [CCK16], Lemmas 6.4–6.5, `CCKNonnegSums.measureReal_maxSum_ge_le_iid`):
   `Pⁿ(∃ j, n⁻¹ ∑ᵢ |g_{τ j}(yᵢ)|³ > 4K₃ + (10 log (p + 1) + 1) M³/n) ≤ K(1, q/3) n b^q/M^q`
   for `P|g_t|³ ≤ K₃` and `(n b^q)^{3/q} ≤ M³`.
3. **The coupling with the data events left open**
   (`exists_efronSup_coupled_of_envelope_events`): the free-parameter form of [CCK16],
   Theorem 2.3, in which the third-moment term is a level `Λ` off the event (28), `M_X = 0`, and
   `M_Y` is bounded through the covariance event of the net, which is also the event of the
   multiplier comparison (`CCKEnvelopeRates.measureReal_multiplierSup_fails_le_of_envelope_cov`).
4. **[CCK16], Theorem 2.3, with a variance-sensitive rate**
   (`exists_efronSup_coupled_envelope_rate`): if `etaConst · L ≤ n` and `0 < γ ≤ 1`, there is
   `W`, independent of the data, with the law of `Z̃ = sup_t (c t + G t)` and
   `P(|Z* − W| > 4ε + r₂ + efronEnvRateConst · efronEnvRate b σ L γ q n)`
   `  ≤ (5 + K(1, q/3)) γ + 9/n + ρ₂`, where
   `efronEnvRate = M L/√(nγ) + √(σ b L √(L/n)/γ) + (σ² b L²/(γ √n))^{1/3}`
   `  + √(σ² + σ b √(L/n) + M² L/n) (L⁵/(γ n))^{1/4}`.
5. **The paper's form** (`efronEnvRate_le_cckDelta3_add`, `exists_efronSup_coupled_cckDelta3`):
   the first three terms are at most `δₙ⁽³⁾ = b L/(γ^{1+1/q} n^{1/2−1/q})`
   `+ (b σ² L²)^{1/3}/(γ^{1/3} n^{1/6}) + (b σ L^{3/2})^{1/2}/(γ^{1+1/q} n^{1/4})` (`cckDelta3`),
   the last (`efronGaussRate`) is additional.
6. **A vanishing-radius example** (`exists_efronSup_coupled_envelope_rate_example`,
   `tendsto_efronEnvRate_example`): standard Gaussian data, the infinite class
   `f_k(x) = x/(k + 1)` with the unbounded envelope `|x|`, `q = 8`, `σ = 1 < 2 ≤ b`; the target
   law is that of `max(ξ, 0)`, `ξ ∼ N(0, 1)`, and the radius tends to `0` as `n → ∞`.

The constants `efronEnvRateConst` (universal) and `K(1, q/3) = nonnegDevConst 1 (q/3)`
(depending only on `q`) are explicit expressions in the library's constants; their values are
not computed.

## Method and relation to [CCK16]

As in `CCKEnvelopeBootstrap`, the class is truncated at `M` on the event `max_i F(yᵢ) ≤ M`
(the form of [CCK16], (29)), of probability at least `1 − γ`, and the bounded-class comparison
(22) given the data is applied to the truncated class. In place of the bounds `(2M)³` used
there, the third-moment term of the comparison (the library's form of [CCK16], Theorem 3.1) is
bounded on the event (28) of [CCK16]: by Lemmas 6.4 and 6.5 with `s = q/3` and `t = M³`,
off an event of probability `K(1, q/3) γ`,
`n⁻¹ ∑ᵢ |g_{τ j}(yᵢ) − ℙₙ g_{τ j}|³ ≤ 32 σ² b + 88 M³ L/n`, which is (28),
`σ² b + b³ Kₙ/(γ^{3/q} n^{1−3/q})`, with `Kₙ = L`. The Stein level
`δ ≍ (σ² b L²/(γ √n))^{1/3} + M L/√(nγ) + …` then gives the cube-root term of `δₙ⁽³⁾`
exactly (the term `M L/√(nγ)` is coarser in `γ` than the `M L/(γ^{1/3} √n)` of [CCK16],
Step 4, p. 3646, but at most the first term of `δₙ⁽³⁾`), and `δ √n ≥ 6 M L` makes
`M_X = 0`, as in [CCK16], Step 3. The multiplier part is
that of `CCKEnvelopeRates.exists_multiplierSup_coupled_envelope_rate` (Bernstein's inequality
for the covariance of the net). The bootstrap modulus (30) is the bounded-class bound of the
truncated class (`CCKEmpiricalBootstrapCoupling.measureReal_efronModulus_gt_le`), of order
`M L/√n`.

The one term not in `δₙ⁽³⁾` comes from the Gaussian tail term `M_{n,Y}` of Theorem 3.1. Here it
is bounded through the fourth moment of the Gaussian maximum
(`CCKGaussianMoments.integral_norm_rpow_le_of_hasGaussianLaw_log`) with the variance level
`V² = 25 (σ² + σ b √(L/n) + M² L/n)`, valid off the covariance event (the empirical variances
`Σ̂ⱼⱼ ≤ σ² + Δ`), which gives `V (L⁵/(γn))^{1/4}`; [CCK16] bound `M_{n,Y}` through the
exponential tail of the Gaussian maximum (Step 3, pp. 3645–3646, via the argument of Step 4
of the proof of Theorem 2.1, p. 3641, which uses Lemma 6.6). The term is variance sensitive,
its leading part `σ L^{5/4}/(γ^{1/4} n^{1/4})` is at most the second term of `δₙ⁽³⁾` when
`σ⁴ L⁷ γ ≤ b⁴ n` (not formalized), its other two parts
`(σ b)^{1/2} L^{3/2}/(γ^{1/4} n^{1/2})` and `M L^{7/4}/(γ^{1/4} n^{3/4})` are at most the third
and the first term of `δₙ⁽³⁾` when `L³ ≤ n` and `γ ≤ 1` (not formalized), and it tends to `0`
when `L⁵ ≪ γ n`.

## Deviations and what is not formalized

* The class is countable (in place of assumption (A)), the data space is standard Borel, and
  the net (of `L₂(μ)` radius `b n^{-1/2}`), the Gaussian process with the net law and the bound
  `(r₂, ρ₂)` on its modulus along the net are inputs; `L` uses the size `p` of the net in place
  of `log N` and the covering numbers in `Kₙ`, and `L ≤ C Kₙ` for a well-chosen net is not
  formalized (as in `CCKEnvelopeRates`).
* `q ≥ 3` (in [CCK16], `q ≥ 4`); `A ≥ 1`, `v ≥ 0` (in [CCK16], `A ≥ e`, `v ≥ 1`); the
  condition `Kₙ³ ≤ n` is replaced by `etaConst · L ≤ n`; the integrability of `f_t⁴` is a
  hypothesis.
* The additional term `efronGaussRate` above. The exponential-tail treatment of `M_{n,Y}`,
  which removes it under `L³ ≤ n`, is in `CCKEnvelopeEfronExact`
  (`exists_efronSup_coupled_cckDelta3_exact`).
* For fixed `γ` the example gives only `limsup_n P(|Z* − W| > ε') ≤ (5 + K) γ`; a choice
  `γ = γₙ → 0` giving convergence in probability is not formalized.

No literature result enters as a hypothesis.
-/

namespace EmpiricalProcess
namespace CCKEnvelopeEfronRates

open MeasureTheory ProbabilityTheory Real Set Metric Filter Topology GaussianComparison
  GaussianApprox GaussianComparisonMax SupremumGaussianApprox CCKCoupling CCKModuli
  CCKConcentration CCKBootstrap CCKBootstrapModulus StrassenCoupling CCKConditionalStrassen
  CCKMultiplierCoupling CCKDataEvents CCKUnboundedEnvelope CCKEnvelopeBootstrap CCKBootstrapRates
  CCKEmpiricalBootstrap CCKEmpiricalBootstrapCoupling CCKStein CCKGaussianMoments
  CCKEnvelopeRates
open scoped ENNReal NNReal Matrix unitInterval

/-! ### The data terms of the comparison given the data -/

section DataTerms

variable {S : Type*} [MeasurableSpace S] {T : Type*} {n p : ℕ}

omit [MeasurableSpace S] in
/-- **The tail term `M_X` vanishes above the level `2M`** ([CCK16], Step 3 of the proof of
Theorem 2.3, p. 3645, where `M_{n,X}(δ) = 0` follows from (29)): if `|f_t| ≤ M` and
`2M ≤ T₀`, then `M_X = n⁻¹ ∑ₘ ‖xₘ‖³ 1{‖xₘ‖ > T₀} = 0`. -/
lemma efronTailX_eq_zero_of_le {f : T → S → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hb : ∀ t x, |f t x| ≤ M) (hn : 0 < n) (y : Fin n → S) (τ : Fin p → T) {T₀ : ℝ}
    (hT₀ : 2 * M ≤ T₀) : efronTailX y f τ T₀ = 0 := by
  unfold efronTailX
  rw [Finset.sum_eq_zero, mul_zero]
  intro m _
  refine Set.indicator_of_notMem (fun h => ?_) _
  have h' : T₀ < ‖centredNetVec y f τ (y m)‖ := h
  have := norm_centredNetVec_le hM0 hb hn y τ (y m)
  linarith

omit [MeasurableSpace S] in
/-- **The Gaussian tail term with an empirical variance level**: if the empirical variances of
the centred net data are at most `V²` (`V > 0`), then for `T₀ > 0`
`M_Y = E ‖Me‖³ 1{‖Me‖ > T₀} ≤ E ‖Me‖⁴/T₀ ≤ 2 (√6 (V √(log p) + V))⁴/T₀`, where `Me ∼ N(0, Σ̂)`
(the variance-sensitive form of `CCKEmpiricalBootstrapCoupling.efronTailY_le`, which uses the
level `V = 2b` of a class bounded by `b`). -/
lemma efronTailY_le_of_var [NeZero p] {f : T → S → ℝ} (hn : 0 < n) (y : Fin n → S)
    (τ : Fin p → T) {V : ℝ} (hV : 0 < V)
    (hvar : ∀ j, (n : ℝ)⁻¹ * ∑ m, multiplierNetData y f τ m j ^ 2 ≤ V ^ 2) {T₀ : ℝ}
    (hT₀ : 0 < T₀) :
    efronTailY y f τ T₀ ≤ 2 * (√(4 + 2) * (V * √(Real.log p) + V)) ^ (4 : ℝ) / T₀ := by
  set M := multiplierMatrix (multiplierNetData y f τ) with hM
  set g : (Fin p → ℝ) → ℝ := {z : Fin p → ℝ | T₀ < ‖z‖}.indicator fun z => ‖z‖ ^ 3 with hg
  have hgm : Measurable g :=
    (measurable_norm.pow_const 3).indicator (measurableSet_lt measurable_const measurable_norm)
  have hYm : Measurable (fun e : Fin n → ℝ => M *ᵥ e) := (continuous_mulVec M).measurable
  have hY : HasGaussianLaw (fun e : Fin n → ℝ => M *ᵥ e) (gaussPi (Fin n)) := by
    have := isGaussian_gaussPi (κ := Fin n)
    have h : HasGaussianLaw (id : (Fin n → ℝ) → (Fin n → ℝ)) (gaussPi (Fin n)) :=
      IsGaussian.hasGaussianLaw_id
    exact h.map (Matrix.mulVecLin M).toContinuousLinearMap
  have h0 : ∀ j, ∫ e, (M *ᵥ e) j ∂gaussPi (Fin n) = 0 := fun j =>
    integral_mulVec_apply_eq_zero M j
  have hvar' : ∀ j, Var[fun e => (M *ᵥ e) j; gaussPi (Fin n)] ≤ V ^ 2 := by
    intro j
    rw [variance_mulVec_apply]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : ∑ i, M j i ^ 2 = (n : ℝ)⁻¹ * ∑ m, multiplierNetData y f τ m j ^ 2 := by
      simp only [hM, multiplierMatrix]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp
    rw [e]
    exact hvar j
  obtain ⟨hi, hmom⟩ := integral_norm_rpow_le_of_hasGaussianLaw_log hY hYm h0 hV hvar'
    (q := 4) (by norm_num)
  unfold efronTailY efronGaussLaw
  rw [integral_map hYm.aemeasurable hgm.aestronglyMeasurable]
  calc ∫ e, g (M *ᵥ e) ∂gaussPi (Fin n) ≤ ∫ e, ‖M *ᵥ e‖ ^ (4 : ℝ) / T₀ ∂gaussPi (Fin n) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun e => ?_) (hi.div_const T₀)
          (ae_of_all _ fun e => ?_)
        · exact Set.indicator_nonneg (fun _ _ => by positivity) _
        · refine Set.indicator_apply_le' (fun hz => ?_) (fun _ => by positivity)
          have hz' : T₀ < ‖M *ᵥ e‖ := hz
          rw [le_div_iff₀ hT₀, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          calc ‖M *ᵥ e‖ ^ 3 * T₀ ≤ ‖M *ᵥ e‖ ^ 3 * ‖M *ᵥ e‖ :=
                mul_le_mul_of_nonneg_left hz'.le (by positivity)
            _ = ‖M *ᵥ e‖ ^ 4 := by ring
    _ = (∫ e, ‖M *ᵥ e‖ ^ (4 : ℝ) ∂gaussPi (Fin n)) / T₀ := integral_div _ _
    _ ≤ _ := by gcongr

/-- `|a − b|³ ≤ 4 (|a|³ + |b|³)`. -/
private lemma abs_sub_pow_three_le (a b : ℝ) : |a - b| ^ 3 ≤ 4 * (|a| ^ 3 + |b| ^ 3) := by
  have h1 : |a - b| ≤ |a| + |b| := abs_sub _ _
  have h2 : |a - b| ^ 3 ≤ (|a| + |b|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (|a| - |b|))]

omit [MeasurableSpace S] in
/-- **Centring the third moments**: `n⁻¹ ∑ₘ |f_j(yₘ) − ℙₙ f_j|³ ≤ 8 n⁻¹ ∑ₘ |f_j(yₘ)|³`. -/
lemma cube_mean_multiplierNetData_le_eight (hn : 0 < n) (y : Fin n → S) (f : T → S → ℝ)
    (τ : Fin p → T) (j : Fin p) :
    (n : ℝ)⁻¹ * ∑ m, |multiplierNetData y f τ m j| ^ 3
      ≤ 8 * ((n : ℝ)⁻¹ * ∑ m, |f (τ j) (y m)| ^ 3) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set a : Fin n → ℝ := fun m => f (τ j) (y m) with ha
  set S3 := (n : ℝ)⁻¹ * ∑ m, |a m| ^ 3 with hS3
  -- `|ℙₙ f_j|³ ≤ n⁻¹ ∑ₘ |f_j(yₘ)|³`
  have hmean : |(n : ℝ)⁻¹ * ∑ k, a k| ^ 3 ≤ S3 := by
    have h1 : |(n : ℝ)⁻¹ * ∑ k, a k| ≤ ∑ k, (n : ℝ)⁻¹ * |a k| := by
      calc |(n : ℝ)⁻¹ * ∑ k, a k| = (n : ℝ)⁻¹ * |∑ k, a k| := by
            rw [abs_mul, abs_inv, Nat.abs_cast]
        _ ≤ (n : ℝ)⁻¹ * ∑ k, |a k| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ k, (n : ℝ)⁻¹ * |a k| := Finset.mul_sum _ _ _
    have hw : ∑ _k : Fin n, (n : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hj := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ => (n : ℝ)⁻¹)
      (fun k => |a k|) (fun _ _ => by positivity) hw (fun _ _ => abs_nonneg _) 3
    calc |(n : ℝ)⁻¹ * ∑ k, a k| ^ 3 ≤ (∑ k, (n : ℝ)⁻¹ * |a k|) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 3
      _ ≤ ∑ k, (n : ℝ)⁻¹ * |a k| ^ 3 := hj
      _ = S3 := by rw [hS3, Finset.mul_sum]
  set c := |(n : ℝ)⁻¹ * ∑ k, a k| ^ 3 with hc
  have hpt : ∀ m, |multiplierNetData y f τ m j| ^ 3 ≤ 4 * (|a m| ^ 3 + c) := fun m =>
    abs_sub_pow_three_le _ _
  have hsum : ∑ m, |multiplierNetData y f τ m j| ^ 3 ≤ ∑ m, 4 * (|a m| ^ 3 + c) :=
    Finset.sum_le_sum fun m _ => hpt m
  have e1 : ∑ m, 4 * (|a m| ^ 3 + c) = 4 * ∑ m, |a m| ^ 3 + 4 * n * c := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have e2 : (n : ℝ)⁻¹ * (4 * ∑ m, |a m| ^ 3 + 4 * n * c) = 4 * S3 + 4 * c := by
    rw [hS3]; field_simp
  have h3 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
  rw [e1, e2] at h3
  linarith

end DataTerms

/-! ### The third-moment event (28) -/

section ThirdMoment

open CCKNonnegSums

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {T : Type*}
  {n p : ℕ}

/-- **The uncentred third-moment event of [CCK16], (28)** (p. 3644, through Lemmas 6.4 and 6.5,
`CCKNonnegSums.measureReal_maxSum_ge_le_iid`). For i.i.d. data, measurable `g_t` with
`|g_t| ≤ F`, `F ≥ 0` measurable, `P|F|^q ≤ b^q` with `q ≥ 3`, `P|g_t|³ ≤ K₃` (integrable), a net
`τ : Fin p → T`, `p ≥ 1`, and a level `M > 0` with `(n b^q)^{3/q} ≤ M³`,
`Pⁿ(∃ j, n⁻¹ ∑ᵢ |g_{τ j}(yᵢ)|³ > 4K₃ + (10 log (p + 1) + 1) M³/n)`
`  ≤ K(1, q/3) n b^q/M^q`, `K = CCKNonnegSums.nonnegDevConst`.
This is the form of (28) before centring, with `K₃ = σ² b` and `M = b (n/γ)^{1/q}`, the event
of probability at most `K(1, q/3) γ`. -/
theorem measureReal_exists_cube_mean_gt_le {g : T → S → ℝ} (hgm : ∀ t, Measurable (g t))
    {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hgF : ∀ t x, |g t x| ≤ F x)
    {q b : ℝ} (hq : 3 ≤ q) (hFq : Integrable (fun x => |F x| ^ q) μ)
    (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q) {K₃ : ℝ}
    (hg3 : ∀ t, ∫ x, |g t x| ^ 3 ∂μ ≤ K₃) (τ : Fin p → T) (hp : 0 < p) {M : ℝ} (hM : 0 < M)
    (hM3 : ((n : ℝ) * b ^ q) ^ (3 / q) ≤ M ^ 3) :
    (Measure.pi fun _ : Fin n => μ).real {y | ∃ j, 4 * K₃
        + (10 * Real.log (p + 1) + 1) * M ^ 3 / n
        < (n : ℝ)⁻¹ * ∑ m, |g (τ j) (y m)| ^ 3}
      ≤ nonnegDevConst 1 (q / 3) * ((n : ℝ) * b ^ q) / M ^ q := by
  have hq0 : 0 < q := by linarith
  have hs : 1 ≤ q / 3 := by rw [le_div_iff₀ (by norm_num)]; linarith
  set G : Fin (p + 1) → S → ℝ := fun j x =>
    if h : (j : ℕ) < p then |g (τ ⟨j, h⟩) x| ^ 3 else 0 with hGdef
  set H : S → ℝ := fun x => F x ^ 3 with hHdef
  have hGm : ∀ j, Measurable (G j) := by
    intro j
    by_cases h : (j : ℕ) < p
    · simp only [hGdef, h, dite_true]; exact (continuous_abs.measurable.comp (hgm _)).pow_const 3
    · simp only [hGdef, h, dite_false]; exact measurable_const
  have hG0 : ∀ j x, 0 ≤ G j x := by
    intro j x
    by_cases h : (j : ℕ) < p
    · simp only [hGdef, h, dite_true]; positivity
    · simp only [hGdef, h, dite_false]; exact le_rfl
  have hGH : ∀ j x, G j x ≤ H x := by
    intro j x
    by_cases h : (j : ℕ) < p
    · simp only [hGdef, hHdef, h, dite_true]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgF _ x) 3
    · simp only [hGdef, hHdef, h, dite_false]; exact pow_nonneg (hF0 x) 3
  have hHq : (fun x => H x ^ (q / 3)) = fun x => |F x| ^ q := by
    funext x
    simp only [hHdef]
    rw [abs_of_nonneg (hF0 x), ← Real.rpow_natCast, ← Real.rpow_mul (hF0 x)]
    congr 1
    push_cast; field_simp
  have hHs : Integrable (fun x => H x ^ (q / 3)) μ := by rw [hHq]; exact hFq
  have hp2 : 2 ≤ p + 1 := by omega
  have hmain := measureReal_maxSum_ge_le_iid (μ := μ) (n := n) hp2 hGm hG0
    (hFm.pow_const 3) hGH hs hHs one_pos (pow_pos hM 3)
  rw [hHq] at hmain
  -- the levels
  have hK₃ : 0 ≤ K₃ :=
    (integral_nonneg fun x => by positivity).trans (hg3 (τ ⟨0, hp⟩))
  have hEG : (⨆ j, ∫ y, G j y ∂μ) ≤ K₃ := by
    refine ciSup_le fun j => ?_
    by_cases h : (j : ℕ) < p
    · simp only [hGdef, h, dite_true]; exact hg3 _
    · simp only [hGdef, h, dite_false, integral_zero]; exact hK₃
  have hEH : ((n : ℝ) * ∫ y, |F y| ^ q ∂μ) ^ (1 / (q / 3)) ≤ M ^ 3 := by
    rw [one_div_div]
    refine le_trans (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) hM3
    exact mul_le_mul_of_nonneg_left hmq (Nat.cast_nonneg n)
  have hlog : 0 ≤ Real.log ((p + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hcast : (((p + 1 : ℕ) : ℝ)) = (p : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hlog
  have hsub : {y : Fin n → S | ∃ j, 4 * K₃ + (10 * Real.log (p + 1) + 1) * M ^ 3 / n
        < (n : ℝ)⁻¹ * ∑ m, |g (τ j) (y m)| ^ 3}
      ⊆ {x | (1 + 1) * (2 * (n * ⨆ j, ∫ y, G j y ∂μ) +
        5 * (n * ∫ y, |F y| ^ q ∂μ) ^ (1 / (q / 3)) * Real.log ((p + 1 : ℕ) : ℝ))
          + M ^ 3 ≤ ⨆ j, ∑ i, G j (x i)} := by
    intro y ⟨j, hj⟩
    simp only [mem_ofPred_eq]
    rw [hcast]
    rcases Nat.eq_zero_or_pos n with hn0 | hn
    · subst hn0; simp at hj; linarith
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hj' : 4 * n * K₃ + (10 * Real.log (p + 1) + 1) * M ^ 3
        < ∑ m, |g (τ j) (y m)| ^ 3 := by
      rw [← mul_lt_mul_iff_of_pos_left hn', ← mul_assoc, mul_inv_cancel₀ hn'.ne',
        one_mul] at hj
      rw [mul_add, mul_div_cancel₀ _ hn'.ne'] at hj
      linarith
    have hle : ∑ m, |g (τ j) (y m)| ^ 3 ≤ ⨆ j', ∑ i, G j' (y i) := by
      have e : ∑ m, |g (τ j) (y m)| ^ 3 = ∑ i, G (Fin.castSucc j) (y i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hGdef, Fin.val_castSucc, j.isLt, dite_true]
      rw [e]
      exact le_ciSup (f := fun j' => ∑ i, G j' (y i)) (Set.finite_range _).bddAbove
        (Fin.castSucc j)
    have a1 : 2 * (n * ⨆ j, ∫ y, G j y ∂μ) ≤ 2 * (n * K₃) := by
      have := mul_le_mul_of_nonneg_left hEG hn'.le
      linarith
    have a2 : 5 * (n * ∫ y, |F y| ^ q ∂μ) ^ (1 / (q / 3)) * Real.log (p + 1)
        ≤ 5 * M ^ 3 * Real.log (p + 1) := by
      have := mul_le_mul_of_nonneg_right hEH hlog
      linarith
    linarith
  refine (measureReal_mono hsub).trans (hmain.trans ?_)
  have hMq : (M ^ 3) ^ (q / 3) = M ^ q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    congr 1; push_cast; field_simp
  rw [hMq]
  have hK : 0 ≤ nonnegDevConst 1 (q / 3) := by
    have := four_le_nonnegDevConst (η := 1) (s := q / 3) one_pos (by positivity)
    linarith
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmq (Nat.cast_nonneg n)) hK)
    (Real.rpow_nonneg hM.le q)

end ThirdMoment

/-! ### The empirical bootstrap coupling with the data events left open -/

section EfronEvents

universe w

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [StandardBorelSpace S] [Countable T] [IsProbabilityMeasure μ] in
/-- `P (f_t 1{F ≤ M})² ≤ σ²` from `P f_t² ≤ σ²`. -/
private lemma integral_sq_envelopeTruncFamily_le {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {sig : ℝ}
    (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2) (M : ℝ) (t : T) :
    ∫ x, envelopeTruncFamily F M f t x ^ 2 ∂μ ≤ sig ^ 2 := by
  have hf2i : Integrable (fun x => f t x ^ 2) μ :=
    hF2.integrable_sq.mono' ((hfm t).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfF t x) 2)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hf2i
    (ae_of_all _ fun x => ?_)).trans (hf2 t)
  unfold envelopeTruncFamily envelopeTrunc
  rw [Set.indicator_apply]
  split_ifs
  · exact le_rfl
  · rw [zero_pow two_ne_zero]; exact sq_nonneg _

/-- **[CCK16], Theorem 2.3, for envelopes in `L²`, with the data events (28) and the covariance
event left open** (a variant of `CCKEnvelopeBootstrap.exists_efronSup_coupled_of_envelope`).
Under the hypotheses of that theorem, and `P f_t² ≤ σ²`, for levels `Δ₁, Λ ≥ 0`, `V > 0` with
`σ² + Δ₁ ≤ V²` and `δ > 0` with `6M ℓ ≤ δ √n` (`ℓ = max(1, log p)`), there is a measurable `W`
with `(y, W) ∼ μⁿ ⊗ Law(Z̃)`, `Z̃ = sup_t (c t + G t)`, and
`P(|Z* − W| > (2ε + r_M + r₂ + δ') + (2ε + r_B + r_M + 4δ))`
`  ≤ C₈ ℓ²/(δ³√n) ((1 + 12√3) Λ + 2 (√6 (V √(log p) + V))⁴/T₀) + e^{−s'} + e^{−x²/(2η²)}`
`    + (C ℓ (Δ₁ + β_M)/δ'² + e^{−x²/(2η²)} + ρ₂)`
`    + 2 μⁿ(max_i F(yᵢ) > M) + 2 μⁿ(E_Δ) + μⁿ(E_Λ) + 2 e^{−s}`,
with `T₀ = δ√n/(3ℓ)`, `r_M`, `r_B`, `β_M` as in `exists_efronSup_coupled_of_envelope`,
`E_Δ = {∃ j k, |Σ̂ⱼₖ − Σⱼₖ| > Δ₁}` the covariance event of the net of the truncated class
`g_t = f_t 1{F ≤ M}` and
`E_Λ = {∃ j, n⁻¹ ∑ᵢ |g_{τ j}(yᵢ) − ℙₙ g_{τ j}|³ > Λ}` the third-moment event ([CCK16], (28),
p. 3644). In place of the bounds `(2M)³` of the free-parameter theorem: the third moment term
of the comparison (22) given the data is `Λ` off `E_Λ`; the tail term `M_X` vanishes because
the centred truncated data are bounded by `2M ≤ T₀` (as in [CCK16], Step 3, p. 3645); and the
Gaussian tail term `M_Y` is bounded through the empirical variances, at most `σ² + Δ₁ ≤ V²`
off `E_Δ`. No literature hypothesis is used. -/
theorem exists_efronSup_coupled_of_envelope_events [NeZero n] [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {sig : ℝ}
    (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    {A v : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {M : ℝ} (hM : 0 < M)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (M * η₀))
    {s : ℝ} (hs : 0 ≤ s) {η : ℝ} (hη : 0 < η) (hηM : η ≤ M)
    (hηs : M ^ 2 * (η₀ ^ 2 + 4 * (√(n : ℝ))⁻¹ * vcModulusDeviation (2 * A) v η₀ 1 n s)
      ≤ η ^ 2)
    {x : ℝ} (hx : 0 ≤ x) {s' : ℝ} (hs' : 0 ≤ s') {Δ₁ Λ : ℝ} (hΔ₁ : 0 ≤ Δ₁) (hΛ : 0 ≤ Λ)
    {V : ℝ} (hV0 : 0 < V)
    (hV : sig ^ 2 + Δ₁ ≤ V ^ 2) {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (hMδ : 6 * M * max 1 (Real.log p) ≤ δ * √(n : ℝ)) :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (efronSpace μ n).real {ω |
          (2 * ε + ((subGaussianConst.{0, w} : ℝ)
              * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / η)) + 2 * √v)) + x)
            + r₂ + δ')
          + (2 * ε + 2 * (M * vcModulusDeviation A v (η / M) 1 n s')
            + ((subGaussianConst.{0, w} : ℝ)
              * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / η)) + 2 * √v)) + x)
            + 4 * δ)
          < |efronSupMap c f ω.1 - W ω|}
        ≤ steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
              * ((1 + 12 * √3) * Λ
                + 2 * (√(4 + 2) * (V * √(Real.log p) + V)) ^ (4 : ℝ)
                  / (δ * √(n : ℝ) / (3 * max 1 (Real.log p))))
            + Real.exp (-s') + Real.exp (-(x ^ 2 / (2 * η ^ 2)))
            + (gaussCompConst * max 1 (Real.log p) * (Δ₁ + envelopeCovBias μ F M)
                / δ' ^ 2 + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂)
          + (2 * (Measure.pi fun _ : Fin n => μ).real {y | ∃ i, M < F (y i)}
            + 2 * (Measure.pi fun _ : Fin n => μ).real {y | ∃ j k, Δ₁ <
              |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y (envelopeTruncFamily F M f) τ i j
                  * multiplierNetData y (envelopeTruncFamily F M f) τ i k
                - (∫ x, envelopeTruncFamily F M f (τ j) x * envelopeTruncFamily F M f (τ k) x ∂μ
                  - (∫ x, envelopeTruncFamily F M f (τ j) x ∂μ)
                    * ∫ x, envelopeTruncFamily F M f (τ k) x ∂μ)|}
            + (Measure.pi fun _ : Fin n => μ).real {y | ∃ j, Λ < (n : ℝ)⁻¹
              * ∑ m, |multiplierNetData y (envelopeTruncFamily F M f) τ m j| ^ 3}
            + 2 * Real.exp (-s)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have : Nonempty T := ⟨τ 0⟩
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  set g := envelopeTruncFamily F M f with hgdef
  have hgm : ∀ t, Measurable (g t) := fun t => measurable_envelopeTrunc hFm M (hfm t)
  have hgb : ∀ t x, |g t x| ≤ M := fun t x => abs_envelopeTrunc_le_level (hfF t) hM.le x
  have hVCg : IsVCType (range g) (fun _ => M) A v :=
    isVCType_envelopeTruncFamily hfm hFm hF0 hfF hVC hA hv hM
  have hnetg : ∀ t, eLpNorm (g t - g (τ (pr t))) 2 μ ≤ ENNReal.ofReal (M * η₀) :=
    fun t => (eLpNorm_envelopeTrunc_sub_le hFm M (f t) (f (τ (pr t)))).trans (hnet t)
  set Pn := Measure.pi fun _ : Fin n => μ with hPn
  set P := efronSpace μ n with hP
  set Zf := efronSupMap (n := n) c f with hZf
  have hZfm : Measurable Zf := measurable_efronSupMap hfm c
  set ν := Q.map fun ω' => shiftedSup c (G ω') with hν
  have hνP : IsProbabilityMeasure ν := inferInstance
  set K := sectionKernel (efronIndexLaw n) Zf with hK
  have hKm : IsMarkovKernel K := isMarkovKernel_sectionKernel _ hZfm
  obtain ⟨-, hU, hUlaw, hind, hfst⟩ := randomization_hypotheses (Pn.prod (efronIndexLaw n))
  have hD₀ : Measurable (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => ω.1.1) :=
    measurable_fst.fst
  have hV' : Measurable (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => Zf ω.1) :=
    hZfm.comp measurable_fst
  have hlawD : P.map (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => ω.1.1) = Pn := by
    have : (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => ω.1.1) = Prod.fst ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map measurable_fst measurable_fst, hP, efronSpace, hfst,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hκ : P.map (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => (ω.1.1, Zf ω.1))
      = P.map (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => ω.1.1) ⊗ₘ K := by
    have : (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => (ω.1.1, Zf ω.1))
        = (fun q : (Fin n → S) × (Fin n → Fin n) => (q.1, Zf q)) ∘ Prod.fst := rfl
    rw [hlawD, this, ← Measure.map_map (measurable_fst.prodMk hZfm) measurable_fst, hP,
      efronSpace, hfst, map_prodMk_eq_compProd _ _ hZfm]
  have hindDV : IndepFun (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => (ω.1.1, Zf ω.1))
      Prod.snd P :=
    hind.comp (measurable_fst.prodMk hZfm) measurable_id
  -- the constants
  set ℓ := max 1 (Real.log p) with hℓ
  set rM := (subGaussianConst.{0, w} : ℝ)
    * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / η)) + 2 * √v)) + x with hrM
  set rB := 2 * (M * vcModulusDeviation A v (η / M) 1 n s') with hrB
  set T₀ := δ * √(n : ℝ) / (3 * ℓ) with hT₀
  set Em := gaussCompConst * ℓ * (Δ₁ + envelopeCovBias μ F M) / δ' ^ 2
    + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂ with hEm
  set Es := steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ))
    * ((1 + 12 * √3) * Λ
      + 2 * (√(4 + 2) * (V * √(Real.log p) + V)) ^ (4 : ℝ) / T₀) with hEs
  set E := Es + Real.exp (-s') + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + Em with hE
  set R := (2 * ε + rM + r₂ + δ') + (2 * ε + rB + rM + 4 * δ) with hR
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hT₀0 : 0 < T₀ := by positivity
  have hMT₀ : 2 * M ≤ T₀ := by
    rw [hT₀, le_div_iff₀ (by positivity)]
    linarith
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  have hrM0 : 0 ≤ rM := by
    have : (0 : ℝ) ≤ subGaussianConst.{0, w} := NNReal.coe_nonneg _
    positivity
  have hrB0 : 0 ≤ rB := by
    have := vcModulusDeviation_nonneg A v (div_pos hη hM).le zero_le_one n hs'
    positivity
  have hρ₂0 : 0 ≤ ρ₂ := measureReal_nonneg.trans hρ₂
  have hEm0 : 0 ≤ Em := by
    have := gaussCompConst_nonneg
    have := envelopeCovBias_nonneg (μ := μ) hF0 hM.le
    have : 0 ≤ gaussCompConst * ℓ * (Δ₁ + envelopeCovBias μ F M) / δ' ^ 2 := by
      positivity
    have := Real.exp_nonneg (-(x ^ 2 / (2 * η ^ 2)))
    linarith
  have hEs0 : 0 ≤ Es := by
    have := steinConst_nonneg
    positivity
  have hE0 : 0 ≤ E := by
    have := Real.exp_nonneg (-s')
    have := Real.exp_nonneg (-(x ^ 2 / (2 * η ^ 2)))
    linarith
  have hRm0 : 0 ≤ 2 * ε + rM + r₂ + δ' := by linarith
  have hRe0 : 0 ≤ 2 * ε + rB + rM + 4 * δ := by linarith
  have hR0 : 0 ≤ R := by linarith
  -- the exceptional data
  set Fb : Set (Fin n → S) := {y | ¬ ∀ Y : Set ℝ, MeasurableSet Y →
      (efronIndexLaw n).real {J | Zf (y, J) ∈ Y}
        ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening R Y} + E} with hFb
  have hcond : ∀ y ∉ Fb, StrassenCondition (K y) ((Kernel.const _ ν) y) R E := by
    intro y hy Y hY
    simp only [hFb, mem_ofPred_eq, not_not] at hy
    rw [Kernel.const_apply, hK, sectionKernel_apply _ hZfm,
      map_measureReal_apply (f := fun J => Zf (y, J)) (hZfm.comp measurable_prodMk_left) hY, hν,
      map_measureReal_apply_of_aemeasurable hZ isClosed_cthickening.measurableSet]
    exact hy Y hY
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_conditional_coupling_off hD₀ hV' hU hUlaw hindDV
    hκ hR0 Fb hE0 hcond
  have hPdef : P = (Pn.prod (efronIndexLaw n)).prod volume := rfl
  refine ⟨W, hW, ?_, ?_⟩
  · rw [hPdef, hlaw, ← hPdef, hlawD, Measure.compProd_const]
  -- the data events
  set Fm : Set (Fin n → S) := {y | ¬ ∀ Y : Set ℝ,
      (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ Y}
        ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε + rM + r₂ + δ') Y}
          + Em} with hFmdef
  set E0 : Set (Fin n → S) := {y | ∃ i, M < F (y i)} with hE0
  set N : Set (Fin n → S) := {y | ¬ ∀ t, eLpNorm (g t - g (τ (pr t))) 2 (empiricalMeasure y)
      ≤ ENNReal.ofReal η} with hN
  set Ec : Set (Fin n → S) := {y | ∃ j k, Δ₁ <
      |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y g τ i j * multiplierNetData y g τ i k
        - (∫ x, g (τ j) x * g (τ k) x ∂μ - (∫ x, g (τ j) x ∂μ) * ∫ x, g (τ k) x ∂μ)|}
    with hEc
  set E3 : Set (Fin n → S) := {y | ∃ j, Λ < (n : ℝ)⁻¹
      * ∑ m, |multiplierNetData y g τ m j| ^ 3} with hE3
  have hFsub : Fb ⊆ Fm ∪ E0 ∪ N ∪ Ec ∪ E3 := by
    intro y hy
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨⟨⟨hm, h0⟩, hNy⟩, hcy⟩, h3y⟩ := hcon
    have hyM : ∀ i, F (y i) ≤ M := fun i => not_lt.1 fun hi => h0 ⟨i, hi⟩
    simp only [hFmdef, hN, mem_ofPred_eq, not_not] at hm hNy
    have hL : ∀ j, (n : ℝ)⁻¹ * ∑ m, |multiplierNetData y g τ m j| ^ 3 ≤ Λ :=
      fun j => not_lt.1 fun hj => h3y ⟨j, hj⟩
    have hvar : ∀ j, (n : ℝ)⁻¹ * ∑ m, multiplierNetData y g τ m j ^ 2 ≤ V ^ 2 := by
      intro j
      have hjj : |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y g τ i j * multiplierNetData y g τ i j
          - (∫ x, g (τ j) x * g (τ j) x ∂μ - (∫ x, g (τ j) x ∂μ) * ∫ x, g (τ j) x ∂μ)| ≤ Δ₁ :=
        not_lt.1 fun h => hcy ⟨j, j, h⟩
      have hle := (le_abs_self _).trans hjj
      have hgg : ∫ x, g (τ j) x * g (τ j) x ∂μ ≤ sig ^ 2 := by
        have := integral_sq_envelopeTruncFamily_le (μ := μ) hfm hfF hF2 hf2 M (τ j)
        simpa only [sq] using this
      have hsq : 0 ≤ (∫ x, g (τ j) x ∂μ) * ∫ x, g (τ j) x ∂μ := mul_self_nonneg _
      have e : ∑ m, multiplierNetData y g τ m j ^ 2
          = ∑ m, multiplierNetData y g τ m j * multiplierNetData y g τ m j :=
        Finset.sum_congr rfl fun m _ => sq _
      rw [e]
      linarith
    apply hy
    intro Y hY
    -- the bootstrap law of the class is that of its truncation
    have hZgm := measurable_efronSup y hgm c
    have hconv : (efronIndexLaw n).real {J | Zf (y, J) ∈ Y}
        = (efronLaw y).real {z | shiftedSup c (fun t => efronBootProc y g t z) ∈ Y} := by
      have hset : {J : Fin n → Fin n | Zf (y, J) ∈ Y} = (fun J i => y (J i)) ⁻¹'
          {z | shiftedSup c (fun t => efronBootProc y g t z) ∈ Y} := by
        ext J
        simp only [mem_ofPred_eq, mem_preimage, hZf]
        rw [← efronSupMap_envelopeTruncFamily hyM c f J]
        rfl
      have hms : MeasurableSet {z : Fin n → S |
          shiftedSup c (fun t => efronBootProc y g t z) ∈ Y} := hZgm hY
      rw [hset, ← map_measureReal_apply (measurable_of_countable _) hms,
        map_efronIndexLaw_eq_efronLaw]
    have hnetY : ∀ t, eLpNorm (g t - g (τ (pr t))) 2 (empiricalMeasure y)
        ≤ ENNReal.ofReal (M * (η / M)) := by
      rw [mul_div_cancel₀ η hM.ne']
      exact hNy
    have hρB := measureReal_efronModulus_gt_le y hgm hM hgb hA0 hv hVCg (div_pos hη hM)
      ((div_le_one hM).2 hηM) hnetY hn hs'
    have hρM := measureReal_multiplierModulus_gt_le y hgm hη hNy (Real.rpow_nonneg hA0 v) hv
      hηM (packing_le_of_isVCType_const hM hA0 hVCg hn y) hx
    have h1 := measureReal_efronSup_mem_le y hgm hc (L := Λ) hL
      (D := efronModulus y g τ pr) (abs_efronBootProc_sub_le y hgm hM hgb hn)
      (D' := fun e => ⨆ t, |multiplierProc y g t e - multiplierProc y g (τ (pr t)) e|)
      (fun e t => le_ciSup (bddAbove_multiplierProc_sub y hgb τ pr e) t) hrB0 hrM0 hρB hρM hδ Y
    have hmg : {e | shiftedSup c (fun t => multiplierProc y g t e)
          ∈ cthickening (2 * ε + rB + rM + 4 * δ) Y}
        = {e | shiftedSup c (fun t => multiplierProc y f t e)
          ∈ cthickening (2 * ε + rB + rM + 4 * δ) Y} := by
      ext e
      simp only [mem_ofPred_eq, hgdef, multiplierProc_envelopeTruncFamily hyM]
    rw [hmg] at h1
    have h2 := hm (cthickening (2 * ε + rB + rM + 4 * δ) Y)
    have h3 : Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε + rM + r₂ + δ')
          (cthickening (2 * ε + rB + rM + 4 * δ) Y)}
        ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening R Y} :=
      measureReal_mono fun ω' hω' => cthickening_cthickening_subset hRm0 hRe0 Y hω'
    have hX := efronTailX_eq_zero_of_le hM.le hgb hn y τ hMT₀
    have hYt := efronTailY_le_of_var hn y τ hV0 hvar hT₀0
    have h4 : steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ))
          * ((1 + 12 * √3) * Λ + efronTailX y g τ T₀ + efronTailY y g τ T₀) ≤ Es := by
      have hcoef : 0 ≤ steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ)) := by
        have := steinConst_nonneg
        positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hcoef
    rw [hconv]
    linarith
  have hNb := measureReal_netRadius_gt_le_of_abs_le (μ := μ) hgm hM hgb hA0 hv hVCg hη₀ hη₀1
    hnetg hn hs hη.le hηs
  have hFmb := measureReal_multiplierSup_fails_le_of_envelope_cov (μ := μ) (Q := Q) hfm hFm hF0
    hfF hF2 hA hv hVC hM hc B hB hGm hGlaw hD' hr₂ hρ₂ hη₀ hη₀1 hnet hs hη hηM hηs hx hn Δ₁ hδ'
  have hFbb : Pn.real Fb ≤ Pn.real Fm + Pn.real E0 + Pn.real N + Pn.real Ec + Pn.real E3 := by
    have := measureReal_union_le (μ := Pn) Fm E0
    have := measureReal_union_le (μ := Pn) (Fm ∪ E0) N
    have := measureReal_union_le (μ := Pn) (Fm ∪ E0 ∪ N) Ec
    have := measureReal_union_le (μ := Pn) (Fm ∪ E0 ∪ N ∪ Ec) E3
    have := measureReal_mono (μ := Pn) hFsub
    linarith
  rw [← hPdef, hlawD] at hbad
  have hset : {ω : ((Fin n → S) × (Fin n → Fin n)) × I | R < |efronSupMap c f ω.1 - W ω|}
      = {ω | R < dist (Zf ω.1) (W ω)} := by
    ext ω; simp [hZf, Real.dist_eq]
  rw [hset]
  have e1 : Pn.real Fm ≤ Pn.real E0 + Pn.real Ec + Real.exp (-s) := hFmb
  have e2 : Pn.real N ≤ Real.exp (-s) := hNb
  linarith

end EfronEvents

/-! ### Auxiliary inequalities for the rate -/

section Helpers

variable {b γ q : ℝ} {n : ℕ}

/-- Basic properties of the level: `0 < M`, `b ≤ M` and `M^q = b^q n/γ`. -/
private lemma envLevel_facts' (hb : 0 < b) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hn : 0 < n)
    (hq : 0 < q) :
    0 < envLevel b γ q n ∧ b ≤ envLevel b γ q n ∧
      envLevel b γ q n ^ q = b ^ q * ((n : ℝ) / γ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ (n : ℝ) / γ := by rw [le_div_iff₀ hγ]; linarith
  have hX : 1 ≤ ((n : ℝ) / γ) ^ (1 / q) := Real.one_le_rpow h1 (by positivity)
  refine ⟨by unfold envLevel; positivity, ?_, ?_⟩
  · unfold envLevel
    calc b = b * 1 := (mul_one b).symm
      _ ≤ b * ((n : ℝ) / γ) ^ (1 / q) := mul_le_mul_of_nonneg_left hX hb.le
  · unfold envLevel
    rw [Real.mul_rpow hb.le (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hq.ne', Real.rpow_one]

/-- The covariance level `u₁ + (2σ + u₂) u₂` at the rate scale. -/
private lemma covLevel_le' {sig b M r a u₁ u₂ : ℝ} (hsig : 0 ≤ sig) (hsigb : sig ≤ b)
    (hbM : b ≤ M) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hu₁ : u₁ ≤ 2 * sig * b * r + 2 * M ^ 2 * a) (hu₂ : u₂ ≤ 2 * sig * r + 2 * M * a)
    (hu₂0 : 0 ≤ u₂) :
    u₁ + (2 * sig + u₂) * u₂ ≤ 18 * (sig * b * r + M ^ 2 * a) := by
  have hb0 : 0 ≤ b := hsig.trans hsigb
  have hsigM : sig ≤ M := hsigb.trans hbM
  have hM0 : 0 ≤ M := hb0.trans hbM
  have hsb : sig * sig ≤ sig * b := mul_le_mul_of_nonneg_left hsigb hsig
  have hsM : sig * M ≤ M * M := mul_le_mul_of_nonneg_right hsigM hM0
  have hrr : r * r ≤ r := mul_le_of_le_one_left hr0 hr1
  have haa : a * a ≤ a := mul_le_of_le_one_left ha0 ha1
  have hsbr : 0 ≤ sig * b * r := by positivity
  have hsr : sig * r ≤ M := by
    calc sig * r ≤ sig * 1 := mul_le_mul_of_nonneg_left hr1 hsig
      _ = sig := mul_one _
      _ ≤ M := hsigM
  have t1 : 2 * sig * u₂ ≤ 4 * (sig * b * r) + 4 * (M * M * a) := by
    have h := mul_le_mul_of_nonneg_left hu₂ (by positivity : (0 : ℝ) ≤ 2 * sig)
    have h1 : sig * sig * r ≤ sig * b * r := mul_le_mul_of_nonneg_right hsb hr0
    have h2 : sig * M * a ≤ M * M * a := mul_le_mul_of_nonneg_right hsM ha0
    have e : 2 * sig * (2 * sig * r + 2 * M * a)
        = 4 * (sig * sig * r) + 4 * (sig * M * a) := by ring
    linarith
  have t2 : u₂ * u₂ ≤ 4 * (sig * b * r) + 12 * (M * M * a) := by
    have hc0 : 0 ≤ 2 * sig * r + 2 * M * a := by positivity
    have hsq := mul_le_mul hu₂ hu₂ hu₂0 hc0
    have h1 : sig * sig * (r * r) ≤ sig * b * r :=
      mul_le_mul hsb hrr (by positivity) (by positivity)
    have h2 : sig * r * (M * a) ≤ M * (M * a) :=
      mul_le_mul_of_nonneg_right hsr (by positivity)
    have h3 : M * M * (a * a) ≤ M * M * a := mul_le_mul_of_nonneg_left haa (by positivity)
    have e : (2 * sig * r + 2 * M * a) * (2 * sig * r + 2 * M * a)
        = 4 * (sig * sig * (r * r)) + 8 * (sig * r * (M * a)) + 4 * (M * M * (a * a)) := by
      ring
    have e2 : M * (M * a) = M * M * a := by ring
    linarith
  have e : u₁ + (2 * sig + u₂) * u₂ = u₁ + 2 * sig * u₂ + u₂ * u₂ := by ring
  have e3 : 18 * (sig * b * r + M ^ 2 * a) = 18 * (sig * b * r) + 18 * (M * M * a) := by ring
  have e4 : 2 * sig * b * r + 2 * M ^ 2 * a = 2 * (sig * b * r) + 2 * (M * M * a) := by ring
  rw [e, e3]
  linarith

/-- `L X ≤ γ R²` for `X = σ b r + M² L/N` and `R = M L/√(Nγ) + √(σ b L r/γ)`. -/
private lemma level_mul_le_rate_sq' {M L N γ sig b r : ℝ} (hN : 0 < N) (hγ : 0 < γ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hsb : 0 ≤ sig * b * L * r) :
    L * (sig * b * r + M ^ 2 * (L / N))
      ≤ γ * (M * L / √(N * γ) + √(sig * b * L * r / γ)) ^ 2 := by
  have ha : (M * L / √(N * γ)) ^ 2 = M ^ 2 * L ^ 2 / (N * γ) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  have hc : (√(sig * b * L * r / γ)) ^ 2 = sig * b * L * r / γ := Real.sq_sqrt (by positivity)
  have hac : 0 ≤ 2 * (M * L / √(N * γ)) * √(sig * b * L * r / γ) := by positivity
  have e : γ * (M ^ 2 * L ^ 2 / (N * γ) + sig * b * L * r / γ)
      = L * (sig * b * r + M ^ 2 * (L / N)) := by
    field_simp; ring
  rw [add_sq, ha, hc, ← e]
  apply mul_le_mul_of_nonneg_left _ hγ.le
  linarith

/-- The comparison term at the rate scale: `C ℓ Δ/δ² ≤ γ`. -/
private lemma comparison_le_of_level' {C ℓ L Δ X γ R δ : ℝ} (hC : 0 ≤ C) (hℓ : ℓ ≤ L)
    (hL : 0 ≤ L) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 23 * X) (hLX : L * X ≤ γ * R ^ 2)
    (hδ : 0 < δ) (hδ2 : δ ^ 2 = 23 * (C + 1) * R ^ 2) :
    C * ℓ * Δ / δ ^ 2 ≤ γ := by
  rw [div_le_iff₀ (by positivity), hδ2]
  have hX0 : 0 ≤ X := by linarith
  calc C * ℓ * Δ ≤ C * L * (23 * X) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hℓ hC) hΔ hΔ0 (by positivity)
    _ = 23 * C * (L * X) := by ring
    _ ≤ 23 * (C + 1) * (L * X) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hL hX0)
    _ ≤ 23 * (C + 1) * (γ * R ^ 2) := mul_le_mul_of_nonneg_left hLX (by positivity)
    _ = γ * (23 * (C + 1) * R ^ 2) := by ring

/-- `|a|³ ≤ 1 + a⁴`. -/
private lemma abs_pow_three_le_one_add (a : ℝ) : |a| ^ 3 ≤ 1 + a ^ 4 := by
  have h4 : a ^ 4 = |a| ^ 4 := (Even.pow_abs (by decide) a).symm
  rw [h4]
  have ht := abs_nonneg a
  rcases le_or_gt |a| 1 with h | h
  · have : |a| ^ 3 ≤ 1 := pow_le_one₀ ht h
    have : 0 ≤ |a| ^ 4 := by positivity
    linarith
  · have : |a| ^ 3 ≤ |a| ^ 4 := pow_le_pow_right₀ h.le (by norm_num)
    linarith

end Helpers

section TruncMoments

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {T : Type*}

/-- The second moments of the truncated class and of its products: `P g_t² ≤ σ²` and
`P (g_s g_t)² ≤ (σ b)²` for `g_t = f_t 1{F ≤ M}`, from `P f_t² ≤ σ²`, `P f_t⁴ ≤ σ² b²`. -/
private lemma truncFamily_moments' {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ}
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {sig b : ℝ}
    (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2) (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2) (M : ℝ) :
    (∀ t, ∫ x, envelopeTruncFamily F M f t x ^ 2 ∂μ ≤ sig ^ 2) ∧
      ∀ t t', ∫ x, (envelopeTruncFamily F M f t x * envelopeTruncFamily F M f t' x) ^ 2 ∂μ
        ≤ (sig * b) ^ 2 := by
  have hsq : ∀ t x, envelopeTruncFamily F M f t x ^ 2 ≤ f t x ^ 2 := by
    intro t x
    unfold envelopeTruncFamily envelopeTrunc
    rw [Set.indicator_apply]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  have hf2i : ∀ t, Integrable (fun x => f t x ^ 2) μ := fun t =>
    hF2.integrable_sq.mono' ((hfm t).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfF t x) 2)
  refine ⟨fun t => (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hf2i t)
      (ae_of_all _ fun x => hsq t x)).trans (hf2 t), ?_⟩
  intro t t'
  have hpt : ∀ x, (envelopeTruncFamily F M f t x * envelopeTruncFamily F M f t' x) ^ 2
      ≤ (f t x ^ 4 + f t' x ^ 4) / 2 := by
    intro x
    have h1 := hsq t x
    have h2 := hsq t' x
    rw [mul_pow]
    have h3 : envelopeTruncFamily F M f t x ^ 2 * envelopeTruncFamily F M f t' x ^ 2
        ≤ f t x ^ 2 * f t' x ^ 2 :=
      mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    have h4 := sq_nonneg (f t x ^ 2 - f t' x ^ 2)
    have e : (f t x ^ 2 - f t' x ^ 2) ^ 2
        = f t x ^ 4 - 2 * (f t x ^ 2 * f t' x ^ 2) + f t' x ^ 4 := by ring
    linarith
  calc ∫ x, (envelopeTruncFamily F M f t x * envelopeTruncFamily F M f t' x) ^ 2 ∂μ
      ≤ ∫ x, (f t x ^ 4 + f t' x ^ 4) / 2 ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
          (((hf4i t).add (hf4i t')).div_const 2) (ae_of_all _ hpt)
    _ = ((∫ x, f t x ^ 4 ∂μ) + ∫ x, f t' x ^ 4 ∂μ) / 2 := by
        rw [integral_div, integral_add (hf4i t) (hf4i t')]
    _ ≤ (sig * b) ^ 2 := by
        have := hf4 t; have := hf4 t'
        rw [mul_pow]; linarith

/-- `P |f_t 1{F ≤ M}|³ ≤ σ² b` from `P |f_t|³ ≤ σ² b` (with `f_t⁴` integrable). -/
private lemma integral_abs_cube_envelopeTruncFamily_le {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} [IsFiniteMeasure μ]
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ) {K : ℝ}
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ K) (M : ℝ) (t : T) :
    ∫ x, |envelopeTruncFamily F M f t x| ^ 3 ∂μ ≤ K := by
  have hi : Integrable (fun x => |f t x| ^ 3) μ :=
    ((integrable_const 1).add (hf4i t)).mono'
      ((continuous_abs.measurable.comp (hfm t)).pow_const 3).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact abs_pow_three_le_one_add _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hi
    (ae_of_all _ fun x => ?_)).trans (hf3 t)
  unfold envelopeTruncFamily envelopeTrunc
  rw [Set.indicator_apply]
  split_ifs
  · exact le_rfl
  · simp

end TruncMoments

/-! ### Arithmetic for the rate of Theorem 2.3 -/

section RateArith

/-- `M³ L³/(γ n √n) ≤ (M L/√(nγ))³` for `0 < γ ≤ 1`. -/
private lemma cube_le_rate {M L γ : ℝ} {n : ℕ} (hn : 0 < n) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hM : 0 ≤ M) (hL : 0 ≤ L) :
    M ^ 3 * L ^ 3 / (γ * n * √(n : ℝ)) ≤ (M * L / √((n : ℝ) * γ)) ^ 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hnγ : 0 < √((n : ℝ) * γ) := Real.sqrt_pos.2 (by positivity)
  set a1 := M * L / √((n : ℝ) * γ) with ha1
  have hu : √((n : ℝ) * γ) ≤ √(n : ℝ) :=
    Real.sqrt_le_sqrt (mul_le_of_le_one_right hn'.le hγ1)
  have hu2 : √((n : ℝ) * γ) ^ 2 = n * γ := Real.sq_sqrt (by positivity)
  have ha1u : a1 * √((n : ℝ) * γ) = M * L := by rw [ha1]; field_simp
  have ha10 : 0 ≤ a1 := by rw [ha1]; positivity
  rw [div_le_iff₀ (by positivity)]
  calc M ^ 3 * L ^ 3 = (a1 * √((n : ℝ) * γ)) ^ 3 := by rw [ha1u]; ring
    _ = a1 ^ 3 * (√((n : ℝ) * γ) ^ 2 * √((n : ℝ) * γ)) := by ring
    _ = a1 ^ 3 * (n * γ * √((n : ℝ) * γ)) := by rw [hu2]
    _ ≤ a1 ^ 3 * (n * γ * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity))
          (by positivity)
    _ = a1 ^ 3 * (γ * n * √(n : ℝ)) := by ring

/-- **The Stein term at the rate scale for envelopes in `L^q`**: with the third-moment level
`Λ = 32 σ² b + 88 M³ L/n`, the variance level `V = 5 Vr` and a comparison level
`δ ≥ 5 σ₁ (a₁ + c₃)`, `δ ≥ 3 σ₂ Vr w` (`σ₁ = steinCubeConst`, `σ₂ = steinQuartConst`), where
`c₃³ = σ² b L²/(γ √n)`, `a₁³ ≥ M³ L³/(γ n √n)` and `w⁴ = L⁵/(γ n)`, the error term
`C₈ ℓ²/(δ³√n) ((1 + 12√3) Λ + 2 (√6 (V √a + V))⁴/(δ√n/(3ℓ)))` of the comparison given the
data is at most `2γ` (`0 ≤ a ≤ ℓ`, `1 ≤ ℓ ≤ L`). -/
private lemma stein_term_le_env {n : ℕ} (hn : 0 < n)
    {γ ℓ L a Λ a1 c3 Vr w4 δ M sig b : ℝ} (hγ : 0 < γ) (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ L)
    (ha : 0 ≤ a) (haℓ : a ≤ ℓ) (hΛ0 : 0 < Λ) (hΛ : Λ = 32 * (sig ^ 2 * b) + 88 * (M ^ 3 * L / n))
    (ha10 : 0 ≤ a1) (hc30 : 0 ≤ c3) (hVr0 : 0 < Vr) (hw40 : 0 ≤ w4)
    (hc3 : c3 ^ 3 = sig ^ 2 * b * L ^ 2 / (γ * √(n : ℝ)))
    (ha3 : M ^ 3 * L ^ 3 / (γ * n * √(n : ℝ)) ≤ a1 ^ 3)
    (hw4 : w4 ^ 4 = L ^ 5 / (γ * n)) (hδ : 0 < δ)
    (hδ3 : 5 * steinCubeConst * (a1 + c3) ≤ δ) (hδ4 : 3 * steinQuartConst * Vr * w4 ≤ δ) :
    steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ))
      * ((1 + 12 * √3) * Λ + 2 * (√(4 + 2) * (5 * Vr * √a + 5 * Vr)) ^ (4 : ℝ)
        / (δ * √(n : ℝ) / (3 * ℓ))) ≤ 2 * γ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le one_pos hℓ1
  have hs1 := one_le_steinCubeConst
  have hs2 := one_le_steinQuartConst
  set sC := steinCubeConst with hsC
  set sQ := steinQuartConst with hsQ
  have hX4 : (√(4 + 2) * (5 * Vr * √a + 5 * Vr)) ^ (4 : ℝ)
      = (√(4 + 2) * (5 * Vr * √a + 5 * Vr)) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  obtain ⟨bΛ, hbΛ⟩ : ∃ x, x = Λ ^ (3⁻¹ : ℝ) := ⟨_, rfl⟩
  have hbΛ3 : bΛ ^ 3 = Λ := by rw [hbΛ]; exact rpow_inv_three_pow hΛ0.le
  have hbΛ0 : 0 < bΛ := by rw [hbΛ]; exact Real.rpow_pos_of_pos hΛ0 _
  rw [hX4, ← hbΛ3, stein_term_split hn hδ hℓ0]
  have hXb := gaussMaxBound_pow_four_le (b := 5 * Vr / 2) ha haℓ hℓ1
  rw [show 2 * (5 * Vr / 2) = 5 * Vr by ring] at hXb
  -- the cube-root part
  have hcubeac : a1 ^ 3 + c3 ^ 3 ≤ (a1 + c3) ^ 3 := by
    have e : (a1 + c3) ^ 3 = a1 ^ 3 + c3 ^ 3 + 3 * (a1 * c3 * (a1 + c3)) := by ring
    have : 0 ≤ a1 * c3 * (a1 + c3) := by positivity
    linarith
  have hsC3 : sC ≤ sC ^ 3 := by
    have h := one_le_pow₀ (n := 2) hs1
    calc sC = sC * 1 := by ring
      _ ≤ sC * sC ^ 2 := mul_le_mul_of_nonneg_left h (by linarith)
      _ = sC ^ 3 := by ring
  have hz3 := pow_le_pow_left₀ (by positivity) hδ3 3
  have eΛ : bΛ ^ 3 * (sC * L ^ 2 / (γ * √(n : ℝ)))
      = sC * (32 * (sig ^ 2 * b * L ^ 2 / (γ * √(n : ℝ)))
        + 88 * (M ^ 3 * L ^ 3 / (γ * n * √(n : ℝ)))) := by
    rw [hbΛ3, hΛ]; field_simp
  have hD3 : bΛ ^ 3 * (sC * L ^ 2 / (γ * √(n : ℝ))) ≤ δ ^ 3 := by
    have ha30 : 0 ≤ a1 ^ 3 := by positivity
    have hc30' : 0 ≤ c3 ^ 3 := by positivity
    have hlin : 32 * c3 ^ 3 + 88 * (M ^ 3 * L ^ 3 / (γ * n * √(n : ℝ)))
        ≤ 125 * (a1 + c3) ^ 3 := by linarith
    calc bΛ ^ 3 * (sC * L ^ 2 / (γ * √(n : ℝ)))
        = sC * (32 * c3 ^ 3 + 88 * (M ^ 3 * L ^ 3 / (γ * n * √(n : ℝ)))) := by
          rw [eΛ, hc3]
      _ ≤ sC * (125 * (a1 + c3) ^ 3) := mul_le_mul_of_nonneg_left hlin (by linarith)
      _ ≤ sC ^ 3 * (125 * (a1 + c3) ^ 3) := mul_le_mul_of_nonneg_right hsC3 (by positivity)
      _ = (5 * sC * (a1 + c3)) ^ 3 := by ring
      _ ≤ δ ^ 3 := hz3
  -- the fourth-root part
  have hsQ4 : sQ ≤ sQ ^ 4 := by
    have h := one_le_pow₀ (n := 3) hs2
    calc sQ = sQ * 1 := by ring
      _ ≤ sQ * sQ ^ 3 := mul_le_mul_of_nonneg_left h (by linarith)
      _ = sQ ^ 4 := by ring
  have hz4 := pow_le_pow_left₀ (by positivity) hδ4 4
  have hD4 : (5 * Vr / 2) ^ 4 * (sQ * L ^ 5 / (γ * n)) ≤ δ ^ 4 := by
    have hq : 625 / 16 * sQ ≤ 81 * sQ ^ 4 := by linarith
    calc (5 * Vr / 2) ^ 4 * (sQ * L ^ 5 / (γ * n)) = 625 / 16 * sQ * (Vr ^ 4 * w4 ^ 4) := by
          rw [hw4]; ring
      _ ≤ 81 * sQ ^ 4 * (Vr ^ 4 * w4 ^ 4) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = (3 * sQ * Vr * w4) ^ 4 := by ring
      _ ≤ δ ^ 4 := hz4
  have hsq3 : √3 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have t1 := stein_cube_le (c := 1 + 12 * √3) hn hbΛ0 hγ hδ hℓ0.le hℓL (by positivity)
    (by linarith) hD3
  have t2 := stein_quart_le hn (by positivity : 0 < 5 * Vr / 2) hγ hδ hℓ0.le hℓL hXb hD4
  linarith

/-- The radius at the rate scale: the four contributions (the multiplier modulus `r_M ≤ k₁ m`,
the bootstrap modulus `r_B ≤ k₂ m`, the multiplier comparison `δ' = k₃ R` and four times the
Stein level `δ = 11 σ₁ a₁ + 5 σ₁ c₃ + 3 σ₂ Vr w`) are at most
`(2k₁ + k₂ + k₃ + 44 σ₁ + 12 σ₂) (R + c₃ + Vr w)` when `0 ≤ m ≤ a₁ ≤ R`. -/
private lemma radius_le_rate {ε r₂ rM rB m a1 R c3 Vr w4 k1 k2 k3 sC sQ : ℝ}
    (hrM : rM ≤ k1 * m) (hrB : rB ≤ k2 * m) (hm0 : 0 ≤ m) (hma : m ≤ a1) (haR : a1 ≤ R)
    (hc30 : 0 ≤ c3) (hVr0 : 0 ≤ Vr) (hw40 : 0 ≤ w4) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (hk3 : 0 ≤ k3) (hsC : 0 ≤ sC) (hsQ : 0 ≤ sQ) :
    (2 * ε + rM + r₂ + k3 * R)
        + (2 * ε + rB + rM + 4 * (11 * sC * a1 + 5 * sC * c3 + 3 * sQ * Vr * w4))
      ≤ 4 * ε + r₂ + (2 * k1 + k2 + k3 + 44 * sC + 12 * sQ) * (R + c3 + Vr * w4) := by
  have hvw : 0 ≤ Vr * w4 := mul_nonneg hVr0 hw40
  set X := R + c3 + Vr * w4 with hX
  have hmX : m ≤ X := by linarith
  have hRX : R ≤ X := by linarith
  have hacX : a1 + c3 ≤ X := by linarith
  have hvX : Vr * w4 ≤ X := by linarith
  have b1 := mul_le_mul_of_nonneg_left hmX hk1
  have b2 := mul_le_mul_of_nonneg_left hmX hk2
  have b3 := mul_le_mul_of_nonneg_left hRX hk3
  have b4 := mul_le_mul_of_nonneg_left hacX (by positivity : (0 : ℝ) ≤ 44 * sC)
  have b5 := mul_le_mul_of_nonneg_left hvX (by positivity : (0 : ℝ) ≤ 12 * sQ)
  have hc : 0 ≤ sC * c3 := mul_nonneg hsC hc30
  have e : (2 * k1 + k2 + k3 + 44 * sC + 12 * sQ) * X
      = 2 * (k1 * X) + k2 * X + k3 * X + 44 * sC * X + 12 * sQ * X := by ring
  have e4 : 4 * (11 * sC * a1 + 5 * sC * c3 + 3 * sQ * Vr * w4)
      = 44 * sC * (a1 + c3) - 24 * (sC * c3) + 12 * sQ * (Vr * w4) := by ring
  rw [e, e4]
  linarith

end RateArith

/-! ### The third-moment event at the rate scale -/

section CubeEventRate

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {T : Type*}
  {n p : ℕ}

/-- **The event (28) at the rate scale**: with `M^q = b^q n/γ`, `0 < γ ≤ 1`, `q ≥ 3`,
`P|F|^q ≤ b^q`, `P|f_t|³ ≤ σ² b` and `1 ≤ L`, `log (p + 1) ≤ L`, the centred third moments of
the net of the truncated class exceed `32 σ² b + 88 M³ L/n` with probability at most
`K(1, q/3) γ`. -/
private lemma measureReal_cube_event_le_rate (hn : 0 < n) (hp : 0 < p) {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) {q b sig : ℝ} (hq : 3 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ) {M γ L : ℝ} (hM : 0 < M) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hMq : M ^ q = b ^ q * ((n : ℝ) / γ)) (hL1 : 1 ≤ L)
    (hlogp1 : Real.log (p + 1) ≤ L) (τ : Fin p → T) :
    (Measure.pi fun _ : Fin n => μ).real {y | ∃ j, 32 * (sig ^ 2 * b) + 88 * (M ^ 3 * L / n)
        < (n : ℝ)⁻¹ * ∑ m, |multiplierNetData y (envelopeTruncFamily F M f) τ m j| ^ 3}
      ≤ CCKNonnegSums.nonnegDevConst 1 (q / 3) * γ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 < q := by linarith
  have htr' : (n : ℝ) * (b ^ q / M ^ q) = γ := by
    rw [hMq]
    have : 0 < b ^ q := Real.rpow_pos_of_pos hb q
    field_simp
  have hM3 : ((n : ℝ) * b ^ q) ^ (3 / q) ≤ M ^ 3 := by
    have h1 : (n : ℝ) * b ^ q ≤ M ^ q := by
      rw [hMq]
      have h' : (n : ℝ) ≤ n / γ := by
        rw [le_div_iff₀ hγ]; exact mul_le_of_le_one_right hn'.le hγ1
      have hbq : 0 < b ^ q := Real.rpow_pos_of_pos hb q
      calc (n : ℝ) * b ^ q = b ^ q * n := mul_comm _ _
        _ ≤ b ^ q * (n / γ) := mul_le_mul_of_nonneg_left h' hbq.le
    calc ((n : ℝ) * b ^ q) ^ (3 / q) ≤ (M ^ q) ^ (3 / q) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = M ^ 3 := by
          rw [← Real.rpow_mul hM.le, mul_div_cancel₀ _ hq0.ne']
          exact_mod_cast Real.rpow_natCast M 3
  have hcube := measureReal_exists_cube_mean_gt_le (μ := μ) (n := n)
    (fun t => measurable_envelopeTrunc hFm M (hfm t)) hFm hF0
    (fun t x => abs_envelopeTrunc_le (hfF t) M x) hq hFq hmq (K₃ := sig ^ 2 * b)
    (fun t => integral_abs_cube_envelopeTruncFamily_le hfm hf4i hf3 M t) τ hp hM hM3
  have hsub3 : {y : Fin n → S | ∃ j, 32 * (sig ^ 2 * b) + 88 * (M ^ 3 * L / n) < (n : ℝ)⁻¹
        * ∑ m, |multiplierNetData y (envelopeTruncFamily F M f) τ m j| ^ 3}
      ⊆ {y | ∃ j, 4 * (sig ^ 2 * b) + (10 * Real.log (p + 1) + 1) * M ^ 3 / n
        < (n : ℝ)⁻¹ * ∑ m, |envelopeTruncFamily F M f (τ j) (y m)| ^ 3} := by
    intro y ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have h8 := cube_mean_multiplierNetData_le_eight hn y (envelopeTruncFamily F M f) τ j
    have h11 : (10 * Real.log (p + 1) + 1) * M ^ 3 / n ≤ 11 * (M ^ 3 * L / n) := by
      have h := mul_le_mul_of_nonneg_right
        (show 10 * Real.log (p + 1) + 1 ≤ 11 * L by linarith) (pow_nonneg hM.le 3)
      have e : 11 * (M ^ 3 * L / n) = 11 * L * M ^ 3 / n := by ring
      rw [e]
      exact div_le_div_of_nonneg_right h hn'.le
    linarith
  refine (measureReal_mono hsub3).trans (hcube.trans (le_of_eq ?_))
  rw [mul_div_assoc, mul_div_assoc, htr']

end CubeEventRate

/-! ### [CCK16], Theorem 2.3, with a variance-sensitive rate -/

section EfronRate

universe w

/-- The term `√(σ² + σ b √(L/n) + M² L/n) · (L⁵/(γ n))^{1/4}`, `M = envLevel b γ q n`, of
the rate of `exists_efronSup_coupled_envelope_rate` that comes from the Gaussian tail term
`M_Y` of the comparison given the data. -/
noncomputable def efronGaussRate (b sig L γ q : ℝ) (n : ℕ) : ℝ :=
  √(sig ^ 2 + sig * b * √(L / n) + envLevel b γ q n ^ 2 * L / n) * (L ^ 5 / (γ * n)) ^ (4⁻¹ : ℝ)

/-- The rate of `exists_efronSup_coupled_envelope_rate`:
`M L/√(nγ) + √(σ b L √(L/n)/γ) + (σ² b L²/(γ √n))^{1/3}`
`  + √(σ² + σ b √(L/n) + M² L/n) · (L⁵/(γ n))^{1/4}`, with `M = envLevel b γ q n`. The first
two terms are `envMultRate` (the rate of Theorem 2.2), the last is `efronGaussRate`. -/
noncomputable def efronEnvRate (b sig L γ q : ℝ) (n : ℕ) : ℝ :=
  envMultRate b sig L γ q n + (sig ^ 2 * b * L ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ)
    + efronGaussRate b sig L γ q n

/-- The universal constant of `exists_efronSup_coupled_envelope_rate`:
`2 (3K₀ + 1) √etaConst + 2 devConst (√etaConst + 1) + √(23 (C + 1)) + 44 σ₁ + 12 σ₂`
(`K₀ = subGaussianConst`, `C = gaussCompConst`, `σ₁ = steinCubeConst`,
`σ₂ = steinQuartConst`). -/
noncomputable def efronEnvRateConst : ℝ :=
  2 * ((3 * (subGaussianConst.{0, w} : ℝ) + 1) * √etaConst) + 2 * devConst * (√etaConst + 1)
    + √(23 * (gaussCompConst + 1)) + 44 * steinCubeConst + 12 * steinQuartConst

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **[CCK16], Theorem 2.3, with a variance-sensitive rate, VC-type classes with envelope in
`L^q`** (coupling for the supremum of the empirical bootstrap process, p. 3637; proof
pp. 3644–3646). On the canonical space `efronSpace μ n` (data `y ∼ μⁿ`, bootstrap indices, a
uniform `U`, independent), let `Z* = sup_t (c t + 𝔾ₙ* f_t)` (`efronSupMap`) for a countable
class with the hypotheses of `CCKEnvelopeRates.exists_multiplierSup_coupled_envelope_rate`
(envelope `F`, VC type with constants `A ≥ 1`, `v ≥ 0`, `P|F|^q ≤ b^q`, `P f_t² ≤ σ²`,
`P f_t⁴ ≤ σ² b²`, `0 ≤ σ ≤ b`, the net of `L₂(μ)` radius `b n^{-1/2}`, `G`, `B`, `D'`, `r₂`,
`ρ₂`, `etaConst · L ≤ n`, `L = rateComplexity p n A v`), now with `q ≥ 3` and also the
moment condition of [CCK16], (C), for `k = 3`: `P|f_t|³ ≤ σ² b`. Then for every `0 < γ ≤ 1`
there is a measurable `W` with `(y, W) ∼ μⁿ ⊗ Law(Z̃)`, `Z̃ = sup_t (c t + G t)` (so `W` is
independent of the data and `W =ᵈ|X₁ⁿ Z̃`), and
`P(|Z* − W| > 4ε + r₂ + efronEnvRateConst · efronEnvRate b σ L γ q n)`
`  ≤ (5 + K(1, q/3)) γ + 9/n + ρ₂`,
`efronEnvRate b σ L γ q n = M L/√(nγ) + √(σ b L √(L/n)/γ) + (σ² b L²/(γ √n))^{1/3}`
`  + √(σ² + σ b √(L/n) + M² L/n) (L⁵/(γ n))^{1/4}`, `M = b (n/γ)^{1/q}`,
`K = CCKNonnegSums.nonnegDevConst` (depending only on `q`, as [CCK16]'s `C₆`).

Proof: `exists_efronSup_coupled_of_envelope_events` at the truncation level `M` with the
parameters of `exists_multiplierSup_coupled_envelope_rate` (the multiplier part, through
Bernstein's inequality for the covariance event, and `δ' = √(23 (C + 1)) · envMultRate`),
`s' = log n`, the third-moment level `Λ = 32 σ² b + 88 M³ L/n` (the event (28) of [CCK16],
through Lemmas 6.4–6.5, `measureReal_exists_cube_mean_gt_le`, probability at most
`K(1, q/3) γ`), the variance level `V² = 25 (σ² + σ b √(L/n) + M² L/n)` (from the covariance
event) and the Stein level `δ = 11 σ₁ M L/√(nγ) + 5 σ₁ (σ² b L²/(γ√n))^{1/3} + 3 σ₂ V w/5`,
`w = (L⁵/(γ n))^{1/4}`, which also makes `δ √n ≥ 6 M L`, so that `M_X = 0`. No literature
hypothesis is used.

Relation to [CCK16]: the first three terms of the rate are at most
`δₙ⁽³⁾ = b Kₙ/(γ^{1+1/q} n^{1/2−1/q}) + (b σ² Kₙ²)^{1/3}/(γ^{1/3} n^{1/6})`
`  + (b σ Kₙ^{3/2})^{1/2}/(γ^{1+1/q} n^{1/4})` with `Kₙ = L` (`efronEnvRate_le_cckDelta3_add`);
the fourth, `√(σ² + σ b √(L/n) + M² L/n) (L⁵/(γn))^{1/4}`, is additional. It comes from the
Gaussian tail term `M_Y` of the library's Theorem 3.1 bounded through the fourth moment of the
Gaussian maximum (in [CCK16], through its exponential tail). It is variance sensitive: its
leading part is `σ L^{5/4}/(γ^{1/4} n^{1/4})`, at most the second term of `δₙ⁽³⁾` when
`σ⁴ L⁷ γ ≤ b⁴ n` (not formalized); its other two parts are at most the third and the first
term of `δₙ⁽³⁾` when `L³ ≤ n` and `γ ≤ 1` (not formalized). The probability
`(5 + K) γ + 9/n + ρ₂` corresponds to [CCK16]'s
`C₆ (γ + n⁻¹)`, with `ρ₂` in place of the `2n⁻¹` of (11).

Deviations from [CCK16]: the class is truncated at `M`; `q ≥ 3` in place of `q ≥ 4`;
`A ≥ 1`, `v ≥ 0`; the condition `Kₙ³ ≤ n` is replaced by `etaConst · L ≤ n`; the net, its
radius `b n^{-1/2}`, the Gaussian process and the bound `(r₂, ρ₂)` on its modulus are inputs;
`L` uses the size `p` of the net; `S` standard Borel, `T` countable.
Non-vacuity: `exists_efronSup_coupled_envelope_rate_example`. -/
theorem exists_efronSup_coupled_envelope_rate [NeZero n] [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 3 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 ≤ sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * (√(n : ℝ))⁻¹))
    (hnL : etaConst * rateComplexity p n A v ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (efronSpace μ n).real {ω | 4 * ε + r₂
          + efronEnvRateConst.{w} * efronEnvRate b sig (rateComplexity p n A v) γ q n
          < |efronSupMap c f ω.1 - W ω|}
        ≤ (5 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ + 9 / n + ρ₂ := by
  -- basic facts
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hq0 : 0 < q := by linarith
  have hq2 : 2 ≤ q := by linarith
  have hC0 : 0 ≤ gaussCompConst := gaussCompConst_nonneg
  have hK0 : (0 : ℝ) ≤ subGaussianConst.{0, w} := NNReal.coe_nonneg _
  have he1 : 1 ≤ etaConst := one_le_etaConst
  have hρ0 : 0 ≤ ρ₂ := measureReal_nonneg.trans hρ₂
  have hs1 := one_le_steinCubeConst
  have hs2 := one_le_steinQuartConst
  have hst0 := steinConst_nonneg
  obtain ⟨-, -, -, -, -, -, -, hlp, hy1L, hy2L⟩ :=
    rateComplexity_bounds (p := p) (n := n) hA0 hv hp hn
  have hL1 : 1 ≤ rateComplexity p n A v := one_le_rateComplexity hA0 hv
  have hLn : rateComplexity p n A v ≤ n :=
    le_trans (le_mul_of_one_le_left (by linarith) he1) hnL
  have hηs := netRadius_condition_rate (p := p) hA0 hv hp hn (b := envLevel b γ q n)
  have hmod := multiplierModulus_le_rate (p := p) hA0 hv hp hn (b := envLevel b γ q n)
  obtain ⟨hM, hbM, hMq⟩ := envLevel_facts' (n := n) hb hγ hγ1 hn hq0
  have hetaL := eta_rate_mem (p := p) hA0 hv hn hM hnL
  have hbm := bootstrapModulus_le_rate (p := p) hA0 hv hp hn hM
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  obtain ⟨L, hL⟩ : ∃ L, L = rateComplexity p n A v := ⟨_, rfl⟩
  rw [← hL] at hlp hy1L hy2L hL1 hLn hnL hηs hmod hetaL hbm ⊢
  have hL0 : 0 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  -- the level
  obtain ⟨M, hMdef⟩ : ∃ M, M = envLevel b γ q n := ⟨_, rfl⟩
  rw [← hMdef] at hM hbM hMq hηs hmod hetaL hbm
  obtain ⟨hη, hηM⟩ := hetaL
  have hsigM : sig ≤ M := hsigb.trans hbM
  have hγn : γ ≤ n := hγ1.trans hn1
  -- the rate pieces
  obtain ⟨r, hr⟩ : ∃ r, r = √(L / n) := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a, a = M * L / √((n : ℝ) * γ) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a, a = √(sig * b * L * √(L / n) / γ) := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ a, a = (sig ^ 2 * b * L ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ) := ⟨_, rfl⟩
  obtain ⟨Vr, hVr⟩ : ∃ a, a = √(sig ^ 2 + sig * b * r + M ^ 2 * L / n) := ⟨_, rfl⟩
  obtain ⟨w4, hw4⟩ : ∃ a, a = (L ^ 5 / (γ * n)) ^ (4⁻¹ : ℝ) := ⟨_, rfl⟩
  have hR3 : efronEnvRate b sig L γ q n = (a1 + a2) + c3 + Vr * w4 := by
    rw [ha1, ha2, hc3, hVr, hw4, hr, efronEnvRate, efronGaussRate, envMultRate, ← hMdef]
  rw [hR3]
  obtain ⟨R, hRdef⟩ : ∃ R, R = a1 + a2 := ⟨_, rfl⟩
  rw [← hRdef]
  have hR : envMultRate b sig L γ q n = R := by rw [hRdef, envMultRate, ← hMdef, ha1, ha2]
  have hnγ : 0 < √((n : ℝ) * γ) := Real.sqrt_pos.2 (by positivity)
  have ha10 : 0 < a1 := by rw [ha1]; positivity
  have ha20 : 0 ≤ a2 := by rw [ha2]; exact Real.sqrt_nonneg _
  have hc30 : 0 ≤ c3 := by rw [hc3]; exact Real.rpow_nonneg (by positivity) _
  have hw40 : 0 < w4 := by rw [hw4]; exact Real.rpow_pos_of_pos (by positivity) _
  have hR0 : 0 < R := by rw [hRdef]; linarith
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hLn0 : 0 ≤ L / n := by positivity
  have hLn1 : L / n ≤ 1 := (div_le_one hn').2 hLn
  have hr1 : r ≤ 1 := by rw [hr]; exact Real.sqrt_le_one.mpr hLn1
  have hVr0 : 0 < Vr := by rw [hVr]; exact Real.sqrt_pos.2 (by positivity)
  have hVr2 : Vr ^ 2 = sig ^ 2 + sig * b * r + M ^ 2 * L / n := by
    rw [hVr]; exact Real.sq_sqrt (by positivity)
  -- the modulus level
  have hη₀ : 0 < (√(n : ℝ))⁻¹ := inv_pos.2 hsqn
  have hη₀1 : (√(n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hn1)
  have hnetM : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (M * (√(n : ℝ))⁻¹) :=
    fun t => (hnet t).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbM hη₀.le))
  -- the truncated class
  have hgm : ∀ t, Measurable (envelopeTruncFamily F M f t) :=
    fun t => measurable_envelopeTrunc hFm M (hfm t)
  have hgb : ∀ t x, |envelopeTruncFamily F M f t x| ≤ M :=
    fun t x => abs_envelopeTrunc_le_level (hfF t) hM.le x
  obtain ⟨hg2, hgg⟩ := truncFamily_moments' (μ := μ) hfm hfF hF2 hf2 hf4i hf4 M
  -- the Bernstein levels
  have hpp : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hp1
  have h2p : (1 : ℝ) < 2 * (p : ℝ) ^ 2 * n := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ 2 * n := one_le_mul_of_one_le_of_one_le hpp hn1
    linarith
  have h2p' : (1 : ℝ) < 2 * (p : ℝ) * n := by
    have : (1 : ℝ) ≤ (p : ℝ) * n := one_le_mul_of_one_le_of_one_le hp1 hn1
    linarith
  have hlogp1 : Real.log ((p : ℝ) + 1) ≤ L := by
    refine le_trans (Real.log_le_log (by positivity) ?_) hy2L
    have h := mul_le_mul_of_nonneg_left hn1 (by positivity : (0 : ℝ) ≤ 2 * p)
    linarith
  obtain ⟨y₁, hy₁def⟩ : ∃ y, y = Real.log (2 * (p : ℝ) ^ 2 * n) := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂def⟩ : ∃ y, y = Real.log (2 * (p : ℝ) * n) := ⟨_, rfl⟩
  rw [← hy₁def] at hy1L
  rw [← hy₂def] at hy2L
  have hy₁ : 0 < y₁ := by rw [hy₁def]; exact Real.log_pos h2p
  have hy₂ : 0 < y₂ := by rw [hy₂def]; exact Real.log_pos h2p'
  obtain ⟨u₁, hu₁⟩ : ∃ u, u = (2 * (sig * b) * √y₁ + 2 * M ^ 2 / √(n : ℝ) * y₁) / √(n : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨u₂, hu₂⟩ : ∃ u, u = (2 * sig * √y₂ + 2 * M / √(n : ℝ) * y₂) / √(n : ℝ) := ⟨_, rfl⟩
  have hcov := measureReal_exists_covariance_error_gt_le_bernstein (μ := μ) (n := n) hgm hM.le
    hgb hsig (by positivity : 0 ≤ sig * b) hg2 hgg τ hn hy₁ hy₂ hu₁.ge hu₂.ge
  -- the bound on the covariance level
  have hsq : ∀ y, 0 ≤ y → y ≤ L → √y / √(n : ℝ) ≤ r := by
    intro y hy0 hyL
    rw [hr, ← Real.sqrt_div hy0]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hyL hn'.le)
  have hlin : ∀ y, y ≤ L → y / √(n : ℝ) / √(n : ℝ) ≤ L / n := by
    intro y hyL
    rw [div_div, hss]
    exact div_le_div_of_nonneg_right hyL hn'.le
  have hu₁le : u₁ ≤ 2 * sig * b * r + 2 * M ^ 2 * (L / n) := by
    have e : u₁ = 2 * (sig * b) * (√y₁ / √(n : ℝ))
        + 2 * M ^ 2 * (y₁ / √(n : ℝ) / √(n : ℝ)) := by
      rw [hu₁]; ring
    rw [e]
    have a1' := mul_le_mul_of_nonneg_left (hsq y₁ hy₁.le hy1L)
      (by positivity : (0 : ℝ) ≤ 2 * (sig * b))
    have a2' := mul_le_mul_of_nonneg_left (hlin y₁ hy1L) (by positivity : (0 : ℝ) ≤ 2 * M ^ 2)
    linarith
  have hu₂le : u₂ ≤ 2 * sig * r + 2 * M * (L / n) := by
    have e : u₂ = 2 * sig * (√y₂ / √(n : ℝ)) + 2 * M * (y₂ / √(n : ℝ) / √(n : ℝ)) := by
      rw [hu₂]; ring
    rw [e]
    have a1' := mul_le_mul_of_nonneg_left (hsq y₂ hy₂.le hy2L)
      (by positivity : (0 : ℝ) ≤ 2 * sig)
    have a2' := mul_le_mul_of_nonneg_left (hlin y₂ hy2L) (by positivity : (0 : ℝ) ≤ 2 * M)
    linarith
  have hu₂0 : 0 ≤ u₂ := by rw [hu₂]; positivity
  have hu₁0 : 0 ≤ u₁ := by rw [hu₁]; positivity
  have hΔ₁ := covLevel_le' hsig hsigb hbM hr0 hr1 hLn0 hLn1 hu₁le hu₂le hu₂0
  have hβ0 := envelopeCovBias_nonneg (μ := μ) hF0 hM.le
  have hβ : envelopeCovBias μ F M ≤ 5 * (sig * b * r + M ^ 2 * (L / n)) := by
    have h := envelopeCovBias_le_level hF0 hF2 hq2 hFq hb hmq hM hγ hn hγn hMq
    have h1 : 5 * M ^ 2 * γ / n ≤ 5 * M ^ 2 * L / n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hγ1.trans hL1) (by positivity))
        hn'.le
    have e : 5 * M ^ 2 * L / n = 5 * (M ^ 2 * (L / n)) := by ring
    have : 0 ≤ sig * b * r := by positivity
    linarith
  -- the multiplier comparison level
  obtain ⟨δ', hδ'def⟩ : ∃ δ, δ = √(23 * (gaussCompConst + 1)) * R := ⟨_, rfl⟩
  have hδ' : 0 < δ' := by rw [hδ'def]; exact mul_pos (Real.sqrt_pos.2 (by linarith)) hR0
  have hδ'2 : δ' ^ 2 = 23 * (gaussCompConst + 1) * R ^ 2 := by
    rw [hδ'def, mul_pow, Real.sq_sqrt (by linarith)]
  have hLX : L * (sig * b * r + M ^ 2 * (L / n)) ≤ γ * R ^ 2 := by
    have h := level_mul_le_rate_sq' (N := n) (r := r) hn' hγ hM.le hL0
      (by positivity : 0 ≤ sig * b * L * r)
    rw [hRdef, ha1, ha2, ← hr]
    exact h
  have hcmp : gaussCompConst * max 1 (Real.log p) * ((u₁ + (2 * sig + u₂) * u₂)
      + envelopeCovBias μ F M) / δ' ^ 2 ≤ γ :=
    comparison_le_of_level' hC0 hlp hL0 (by positivity) (by linarith) hLX hδ' hδ'2
  -- the third-moment level, the variance level and the Stein level
  obtain ⟨Λ, hΛdef⟩ : ∃ a, a = 32 * (sig ^ 2 * b) + 88 * (M ^ 3 * L / n) := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛdef]; positivity
  set sC := steinCubeConst with hsC
  set sQ := steinQuartConst with hsQ
  obtain ⟨δ, hδdef⟩ : ∃ d, d = 11 * sC * a1 + 5 * sC * c3 + 3 * sQ * Vr * w4 := ⟨_, rfl⟩
  have hδge3 : 5 * sC * (a1 + c3) ≤ δ := by
    rw [hδdef]
    have e : 5 * sC * (a1 + c3) + (6 * (sC * a1) + 3 * sQ * Vr * w4)
        = 11 * sC * a1 + 5 * sC * c3 + 3 * sQ * Vr * w4 := by ring
    have : 0 ≤ 6 * (sC * a1) + 3 * sQ * Vr * w4 := by positivity
    linarith
  have hδge4 : 3 * sQ * Vr * w4 ≤ δ := by
    rw [hδdef]
    have : 0 ≤ 5 * sC * c3 := by positivity
    have : 0 ≤ 11 * sC * a1 := by positivity
    linarith
  have hδge1 : 6 * a1 ≤ δ := by
    rw [hδdef]
    have : 0 ≤ 5 * sC * c3 := by positivity
    have : 0 ≤ 3 * sQ * Vr * w4 := by positivity
    have h := mul_le_mul_of_nonneg_right hs1 ha10.le
    have e : 11 * sC * a1 = 11 * (sC * a1) := by ring
    linarith
  have hδ : 0 < δ := by linarith
  have hV : sig ^ 2 + (u₁ + (2 * sig + u₂) * u₂) ≤ (5 * Vr) ^ 2 := by
    rw [mul_pow, hVr2]
    have : 0 ≤ sig * b * r := by positivity
    have : 0 ≤ sig ^ 2 := sq_nonneg _
    have : 0 ≤ M ^ 2 * (L / n) := by positivity
    have e : M ^ 2 * L / n = M ^ 2 * (L / n) := by ring
    rw [e]
    linarith
  have hMLa : M * L / √(n : ℝ) ≤ a1 := by
    rw [ha1]
    apply div_le_div_of_nonneg_left (by positivity) hnγ
    exact Real.sqrt_le_sqrt (mul_le_of_le_one_right hn'.le hγ1)
  have hMδ : 6 * M * max 1 (Real.log p) ≤ δ * √(n : ℝ) := by
    have h1 : M * L ≤ a1 * √(n : ℝ) := by
      rw [div_le_iff₀ hsqn] at hMLa; exact hMLa
    have h2 : M * max 1 (Real.log p) ≤ M * L := mul_le_mul_of_nonneg_left hlp hM.le
    have h3 := mul_le_mul_of_nonneg_right hδge1 hsqn.le
    have e1 : 6 * M * max 1 (Real.log p) = 6 * (M * max 1 (Real.log p)) := by ring
    have e2 : 6 * a1 * √(n : ℝ) = 6 * (a1 * √(n : ℝ)) := by ring
    linarith
  -- the coupling with the data events
  have hx0 : 0 ≤ M * √(etaConst * L / n) * √(2 * Real.log n) := by positivity
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_efronSup_coupled_of_envelope_events (μ := μ) (Q := Q)
    hfm hFm hF0 hfF hF2 hf2 hA hv hVC hM hc B hB hGm hGlaw hZ hD' hr₂ hρ₂ hη₀ hη₀1 hnetM
    (Real.log_natCast_nonneg n) hη hηM hηs hx0 (Real.log_natCast_nonneg n)
    (Δ₁ := u₁ + (2 * sig + u₂) * u₂) (Λ := Λ) (by positivity) hΛ0.le
    (V := 5 * Vr) (by positivity) hV hδ hδ' hMδ
  refine ⟨W, hW, hlaw, ?_⟩
  -- the third-moment event
  have hE3 := measureReal_cube_event_le_rate (μ := μ) hn hp hfm hFm hF0 hfF hq hb hFq hmq
    hf3 hf4i hM hγ hγ1 hMq hL1 hlogp1 τ
  rw [← hΛdef] at hE3
  -- the Stein term
  have hEs := stein_term_le_env hn hγ (le_max_left 1 (Real.log p)) hlp
    (Real.log_natCast_nonneg p) (le_max_right 1 (Real.log p)) hΛ0 hΛdef ha10.le hc30 hVr0
    hw40.le (by rw [hc3]; exact rpow_inv_three_pow (by positivity))
    (by rw [ha1]; exact cube_le_rate hn hγ hγ1 hM.le hL0)
    (by rw [hw4]; exact rpow_inv_four_pow (by positivity)) hδ hδge3 hδge4
  -- the probability terms
  have htr := measureReal_exists_lt_le_moment (μ := μ) (n := n) hFm hq0 hFq hmq hM
  have htr' : (n : ℝ) * (b ^ q / M ^ q) = γ := by
    rw [hMq]
    have : 0 < b ^ q := Real.rpow_pos_of_pos hb q
    field_simp
  have e4 : Real.exp (-Real.log n) = (n : ℝ)⁻¹ := exp_neg_log_eq_inv hn'
  have e2 : Real.exp (-y₁) = (2 * (p : ℝ) ^ 2 * n)⁻¹ := by
    rw [hy₁def]; exact exp_neg_log_eq_inv (by positivity)
  have e3 : Real.exp (-y₂) = (2 * (p : ℝ) * n)⁻¹ := by
    rw [hy₂def]; exact exp_neg_log_eq_inv (by positivity)
  have hsum : (p : ℝ) ^ 2 * (2 * (2 * (p : ℝ) ^ 2 * n)⁻¹) + p * (2 * (2 * (p : ℝ) * n)⁻¹)
      = 2 * (n : ℝ)⁻¹ := by
    field_simp; ring
  rw [e2, e3, hsum] at hcov
  have e1 : Real.exp (-((M * √(etaConst * L / n) * √(2 * Real.log n)) ^ 2
      / (2 * (M * √(etaConst * L / n)) ^ 2))) = (n : ℝ)⁻¹ := by
    have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hrr : √(etaConst * L / n) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [mul_pow (M * _), Real.sq_sqrt (by positivity)]
    rw [show (M * √(etaConst * L / n)) ^ 2 * (2 * Real.log n)
        / (2 * (M * √(etaConst * L / n)) ^ 2) = Real.log n by
      field_simp]
    exact e4
  rw [e1, e4] at hbad
  -- the error terms
  have hmod' := hmod hM hK0
  have haR : a1 ≤ R := by rw [hRdef]; linarith
  have hk20 : 0 ≤ 2 * devConst * (√etaConst + 1) :=
    mul_nonneg (by linarith [devConst_nonneg]) (by positivity)
  have herr : (2 * ε + ((subGaussianConst.{0, w} : ℝ)
          * (M * √(etaConst * L / n)
            * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / (M * √(etaConst * L / n))))
              + 2 * √v))
          + M * √(etaConst * L / n) * √(2 * Real.log n)) + r₂ + δ')
        + (2 * ε + 2 * (M * vcModulusDeviation A v (M * √(etaConst * L / n) / M) 1 n
            (Real.log n))
          + ((subGaussianConst.{0, w} : ℝ)
            * (M * √(etaConst * L / n)
              * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / (M * √(etaConst * L / n))))
                + 2 * √v))
            + M * √(etaConst * L / n) * √(2 * Real.log n)) + 4 * δ)
      ≤ 4 * ε + r₂ + efronEnvRateConst.{w} * (R + c3 + Vr * w4) := by
    rw [hδ'def, hδdef]
    exact radius_le_rate hmod' hbm (by positivity) hMLa haR hc30 hVr0.le hw40.le
      (by positivity) hk20
      (Real.sqrt_nonneg _) (by linarith) (by linarith)
  calc (efronSpace μ n).real {ω | 4 * ε + r₂ + efronEnvRateConst.{w} * (R + c3 + Vr * w4)
          < |efronSupMap c f ω.1 - W ω|}
      ≤ (efronSpace μ n).real {ω | (2 * ε + ((subGaussianConst.{0, w} : ℝ)
          * (M * √(etaConst * L / n)
            * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / (M * √(etaConst * L / n))))
              + 2 * √v))
          + M * √(etaConst * L / n) * √(2 * Real.log n)) + r₂ + δ')
        + (2 * ε + 2 * (M * vcModulusDeviation A v (M * √(etaConst * L / n) / M) 1 n
            (Real.log n))
          + ((subGaussianConst.{0, w} : ℝ)
            * (M * √(etaConst * L / n)
              * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / (M * √(etaConst * L / n))))
                + 2 * √v))
            + M * √(etaConst * L / n) * √(2 * Real.log n)) + 4 * δ)
          < |efronSupMap c f ω.1 - W ω|} :=
        measureReal_mono fun ω (hω : _ < _) => lt_of_le_of_lt herr hω
    _ ≤ _ := hbad
    _ ≤ (5 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ + 9 / n + ρ₂ := by
        have h9 : (9 : ℝ) / n = 9 * (n : ℝ)⁻¹ := by rw [div_eq_mul_inv]
        have hE0 := htr.trans htr'.le
        have eK : (5 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ
            = 5 * γ + CCKNonnegSums.nonnegDevConst 1 (q / 3) * γ := by ring
        rw [h9, eK]
        linarith

end EfronRate

/-! ### The rate in the form of [CCK16] -/

section PaperForm

/-- The rate `δₙ⁽³⁾ = b Kₙ/(γ^{1+1/q} n^{1/2−1/q}) + (b σ² Kₙ²)^{1/3}/(γ^{1/3} n^{1/6})`
`+ (b σ Kₙ^{3/2})^{1/2}/(γ^{1+1/q} n^{1/4})` of [CCK16], Theorem 2.3, p. 3637, with the
complexity `Kₙ` replaced by `L`. -/
noncomputable def cckDelta3 (b sig L γ q : ℝ) (n : ℕ) : ℝ :=
  b * L / (γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q))
    + (b * sig ^ 2 * L ^ 2) ^ (3⁻¹ : ℝ) / (γ ^ (3⁻¹ : ℝ) * (n : ℝ) ^ (6⁻¹ : ℝ))
    + √(b * sig * L ^ (3 / 2 : ℝ)) / (γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 4 : ℝ))

/-- **The rate of `exists_efronSup_coupled_envelope_rate` against [CCK16]'s `δₙ⁽³⁾`**
(p. 3637, with `Kₙ` replaced by `L`): for `b, σ ≥ 0`, `L > 0`, `0 < γ ≤ 1`, `q > 0`, `n ≥ 1`,
`efronEnvRate b σ L γ q n ≤ δₙ⁽³⁾ + efronGaussRate b σ L γ q n`; the first three terms of
`efronEnvRate` are at most `δₙ⁽³⁾` (the cube-root terms agree), and
`efronGaussRate = √(σ² + σ b √(L/n) + M² L/n) (L⁵/(γ n))^{1/4}` is the additional term. -/
lemma efronEnvRate_le_cckDelta3_add {b sig L γ q : ℝ} {n : ℕ} (hb : 0 ≤ b) (hsig : 0 ≤ sig)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hq : 0 < q) (hn : 0 < n) :
    efronEnvRate b sig L γ q n ≤ cckDelta3 b sig L γ q n + efronGaussRate b sig L γ q n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := envMultRate_le_cckDelta2 hb hsig hL hγ hγ1 hq hn
  have hcube : (sig ^ 2 * b * L ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ)
      = (b * sig ^ 2 * L ^ 2) ^ (3⁻¹ : ℝ) / (γ ^ (3⁻¹ : ℝ) * (n : ℝ) ^ (6⁻¹ : ℝ)) := by
    rw [show sig ^ 2 * b * L ^ 2 = b * sig ^ 2 * L ^ 2 by ring,
      Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hγ.le (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le]
    norm_num
  unfold efronEnvRate cckDelta3
  unfold cckDelta2 at h2
  rw [hcube]
  linarith

end PaperForm

section PaperFormCoupling

universe w

lemma efronEnvRateConst_nonneg : 0 ≤ efronEnvRateConst.{w} := by
  unfold efronEnvRateConst
  have h1 : 0 ≤ 2 * ((3 * (subGaussianConst.{0, w} : ℝ) + 1) * √etaConst) := by positivity
  have h2 : 0 ≤ 2 * devConst * (√etaConst + 1) :=
    mul_nonneg (by linarith [devConst_nonneg]) (by positivity)
  have h3 : 0 ≤ √(23 * (gaussCompConst + 1)) := Real.sqrt_nonneg _
  linarith [one_le_steinCubeConst, one_le_steinQuartConst]

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **[CCK16], Theorem 2.3, in the paper's rate form, VC-type classes with envelope in `L^q`**
(p. 3637). Under the hypotheses of `exists_efronSup_coupled_envelope_rate`, for every
`0 < γ ≤ 1` there is a measurable `W` with `(y, W) ∼ μⁿ ⊗ Law(Z̃)` (so `W` is independent of
the data and `W =ᵈ|X₁ⁿ Z̃`) and
`P(|Z* − W| > 4ε + r₂ + C₅ (δₙ⁽³⁾ + efronGaussRate b σ L γ q n)) ≤ (5 + K(1, q/3)) γ + 9/n + ρ₂`,
with `δₙ⁽³⁾` of [CCK16] (`cckDelta3`), `L = rateComplexity p n A v` in place of `Kₙ` and the
universal constant `C₅ = efronEnvRateConst`. This is the statement
`P(|Z* − Z̃*| > C₅ (η + δₙ⁽³⁾)) ≤ C₆ (γ + n⁻¹)` of [CCK16] with: the discretization error of
the shift entering as `4ε`; the Gaussian modulus along the net entering as the input
`(r₂, ρ₂)` (bounded in [CCK16], (11), p. 3639; not formalized here); `L ≤ C Kₙ` for a well
chosen net (not formalized); the additional term
`efronGaussRate = √(σ² + σ b √(L/n) + M² L/n) (L⁵/(γn))^{1/4}`, which comes from bounding the
Gaussian tail term `M_Y` of the comparison through the fourth moment of the Gaussian maximum
(see `exists_efronSup_coupled_envelope_rate`); `C₆ = max(5 + K(1, q/3), 9)` depending only on
`q`, as in [CCK16]; `q ≥ 3` (in [CCK16], `q ≥ 4`); `etaConst · L ≤ n` in place of `Kₙ³ ≤ n`. -/
theorem exists_efronSup_coupled_cckDelta3 [NeZero n] [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 3 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 ≤ sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * (√(n : ℝ))⁻¹))
    (hnL : etaConst * rateComplexity p n A v ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (efronSpace μ n).real {ω | 4 * ε + r₂
          + efronEnvRateConst.{w} * (cckDelta3 b sig (rateComplexity p n A v) γ q n
            + efronGaussRate b sig (rateComplexity p n A v) γ q n)
          < |efronSupMap c f ω.1 - W ω|}
        ≤ (5 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ + 9 / n + ρ₂ := by
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_efronSup_coupled_envelope_rate hfm hFm hF0 hfF hF2
    hq hb hFq hmq hsig hsigb hf2 hf3 hf4i hf4 hA hv hVC hc B hB hGm hGlaw hZ hD' hr₂ hρ₂ hnet
    hnL hγ hγ1
  refine ⟨W, hW, hlaw, le_trans (measureReal_mono ?_) hbad⟩
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  have hL : 0 < rateComplexity p n A v :=
    lt_of_lt_of_le one_pos (one_le_rateComplexity (zero_le_one.trans hA) hv)
  have hle := efronEnvRate_le_cckDelta3_add (n := n) hb.le hsig hL hγ hγ1
    (by linarith : 0 < q) (Nat.pos_of_ne_zero (NeZero.ne n))
  have := mul_le_mul_of_nonneg_left hle efronEnvRateConst_nonneg.{w}
  linarith

end PaperFormCoupling

/-! ### A vanishing-radius example with an unbounded envelope -/

section Example

open CCKBootstrapRateExample

private lemma memLp_id_two_gauss' : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) :=
  memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)

private lemma integrable_pow_four_gauss' :
    Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)).integrable_norm_rpow'
  have e : ∀ x : ℝ, ‖id x‖ ^ (4 : ℝ≥0∞).toReal = x ^ 4 := fun x => by
    rw [ENNReal.toReal_ofNat, id, Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Even.pow_abs (by decide)]
  simpa only [e] using h

private lemma integrable_abs_rpow_eight_gauss' :
    Integrable (fun x : ℝ => |(|x|)| ^ (8 : ℝ)) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 8 (by norm_num)).integrable_norm_rpow'
  simpa [Real.norm_eq_abs] using h

/-- The moment conditions for `k = 2, 3, 4` of the class `f_k(x) = θ_k x` under `N(0, 1)`,
with `σ = 1` and `b = gaussRateBound`: `P f_k² ≤ 1`, `P|f_k|³ ≤ b`, `P f_k⁴ ≤ b²`. The third
moment uses `|x|³ ≤ 1/4 + 3x⁴/4`. -/
lemma gaussRateClass_moments_three (k : ℕ) :
    ∫ x, gaussRateClass k x ^ 2 ∂gaussianReal 0 1 ≤ 1 ^ 2 ∧
      ∫ x, |gaussRateClass k x| ^ 3 ∂gaussianReal 0 1 ≤ 1 ^ 2 * gaussRateBound ∧
      Integrable (fun x => gaussRateClass k x ^ 4) (gaussianReal 0 1) ∧
      ∫ x, gaussRateClass k x ^ 4 ∂gaussianReal 0 1 ≤ 1 ^ 2 * gaussRateBound ^ 2 := by
  have hθ0 := (rateCoef_pos k).le
  have hθ1 := rateCoef_le_one k
  have e2 : (fun x => gaussRateClass k x ^ 2) = fun x => rateCoef k ^ 2 * x ^ 2 := by
    funext x; unfold gaussRateClass; ring
  have e4 : (fun x => gaussRateClass k x ^ 4) = fun x => rateCoef k ^ 4 * x ^ 4 := by
    funext x; unfold gaussRateClass; ring
  have hb : 2 ≤ gaussRateBound := two_le_gaussRateBound
  have h4 : 0 ≤ ∫ x, x ^ 4 ∂gaussianReal 0 1 := integral_nonneg fun x => by positivity
  have h4b := integral_pow_four_le_gaussRateBound
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2, integral_const_mul, CCKUnboundedEnvelope.integral_sq_gaussianReal_zero_one, mul_one,
      one_pow]
    exact pow_le_one₀ hθ0 hθ1
  · have hpt : ∀ x, |gaussRateClass k x| ^ 3 ≤ 1 / 4 + 3 / 4 * x ^ 4 := by
      intro x
      have hx := abs_gaussRateClass_le k x
      have h3 : |gaussRateClass k x| ^ 3 ≤ |x| ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx 3
      have ht := abs_nonneg x
      have hx4 : x ^ 4 = |x| ^ 4 := (Even.pow_abs (by decide) x).symm
      have e : 3 * |x| ^ 4 - 4 * |x| ^ 3 + 1 = (|x| - 1) ^ 2 * (3 * |x| ^ 2 + 2 * |x| + 1) := by
        ring
      have : 0 ≤ (|x| - 1) ^ 2 * (3 * |x| ^ 2 + 2 * |x| + 1) := by positivity
      rw [hx4]
      linarith
    have hR : Integrable (fun x : ℝ => 1 / 4 + 3 / 4 * x ^ 4) (gaussianReal 0 1) :=
      (integrable_const _).add (integrable_pow_four_gauss'.const_mul _)
    have hm : Measurable (fun x => |gaussRateClass k x| ^ 3) :=
      (continuous_abs.measurable.comp (measurable_gaussRateClass k)).pow_const 3
    have hI : Integrable (fun x => |gaussRateClass k x| ^ 3) (gaussianReal 0 1) :=
      hR.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt x)
    calc ∫ x, |gaussRateClass k x| ^ 3 ∂gaussianReal 0 1
        ≤ ∫ x, (1 / 4 + 3 / 4 * x ^ 4) ∂gaussianReal 0 1 := integral_mono hI hR hpt
      _ = 1 / 4 + 3 / 4 * ∫ x, x ^ 4 ∂gaussianReal 0 1 := by
          rw [integral_add (integrable_const _) (integrable_pow_four_gauss'.const_mul _),
            integral_const_mul]
          simp
      _ ≤ 1 ^ 2 * gaussRateBound := by rw [one_pow, one_mul]; linarith
  · rw [e4]; exact integrable_pow_four_gauss'.const_mul _
  · rw [e4, integral_const_mul, one_pow, one_mul]
    have hθ4 : rateCoef k ^ 4 ≤ 1 := pow_le_one₀ hθ0 hθ1
    calc rateCoef k ^ 4 * ∫ x, x ^ 4 ∂gaussianReal 0 1 ≤ 1 * ∫ x, x ^ 4 ∂gaussianReal 0 1 :=
          mul_le_mul_of_nonneg_right hθ4 h4
      _ ≤ gaussRateBound := by rw [one_mul]; exact h4b
      _ ≤ gaussRateBound ^ 2 := by nlinarith

/-- **Non-vacuity of `exists_efronSup_coupled_envelope_rate`, with an unbounded envelope and
`σ < b`**. Data i.i.d. standard Gaussian on `ℝ`; the infinite class `f_k(x) = θ_k x`,
`θ_k = 1/(k + 1)`, with the unbounded envelope `F = |x|`, VC type with constants `(6, 1)`;
`q = 8`, `σ = 1` and `b = gaussRateBound ≥ 2` (so `P f_k² ≤ 1`, `P|f_k|³ ≤ b`, `P f_k⁴ ≤ b²`);
the Gaussian process is `G_k = θ_k ξ`, `ξ ∼ N(0, 1)`, with `Z̃ = max(ξ, 0)`; the net
`{0, …, ⌈√n⌉ − 1}` and the Gaussian modulus bound are those of
`CCKEnvelopeRates.exists_multiplierSup_coupled_envelope_rate_example`. For every `0 < γ ≤ 1`
and every large `n` there is `W ∼ max(ξ, 0)`, independent of the data, with
`P(|Z* − W| > n^{-1/4} + efronEnvRateConst · efronEnvRate b 1 Lₙ γ 8 n)`
`≤ (5 + K(1, 8/3)) γ + 9/n + n^{-1/2}`, `Lₙ = rateComplexity ⌈√n⌉ n 6 1`. The radius tends to
`0` (`tendsto_efronEnvRate_example`). -/
theorem exists_efronSup_coupled_envelope_rate_example {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ W : ((Fin n → ℝ) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace (gaussianReal 0 1) n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
            ((gaussPi (Fin 1)).map fun ω' => max (ω' 0) 0) ∧
      (efronSpace (gaussianReal 0 1) n).real {ω | (√(√(n : ℝ)))⁻¹
          + efronEnvRateConst.{0} * efronEnvRate gaussRateBound 1
              (rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1) γ 8 n
          < |efronSupMap (fun _ : ℕ => (0 : ℝ)) gaussRateClass ω.1 - W ω|}
        ≤ (5 + CCKNonnegSums.nonnegDevConst 1 (8 / 3)) * γ + 9 / n + (√(n : ℝ))⁻¹ := by
  obtain ⟨N, hN⟩ := exists_nat_rateCondition_example
  refine ⟨N, fun n hNn => ?_⟩
  obtain ⟨hn, hnL⟩ := hN n hNn
  have : NeZero ⌈√(n : ℝ)⌉₊ := ⟨(ceil_sqrt_pos hn).ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hb : 1 ≤ gaussRateBound := one_le_two.trans two_le_gaussRateBound
  have hL2 : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 1) := memLp_id_two_gauss'.abs
  have hmq : ∫ x, |(|x|)| ^ (8 : ℝ) ∂gaussianReal 0 1 ≤ gaussRateBound ^ (8 : ℝ) :=
    integral_abs_rpow_eight_le_gaussRateBound.trans
      (Real.self_le_rpow_of_one_le hb (by norm_num))
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_efronSup_coupled_envelope_rate
    (μ := gaussianReal 0 1) (Q := gaussPi (Fin 1)) (κ := Fin 1) (p := ⌈√(n : ℝ)⌉₊)
    (f := gaussRateClass) measurable_gaussRateClass (F := fun x => |x|)
    continuous_abs.measurable (fun x => abs_nonneg x) abs_gaussRateClass_le hL2
    (q := 8) (by norm_num) (by linarith : (0 : ℝ) < gaussRateBound)
    integrable_abs_rpow_eight_gauss' hmq zero_le_one hb
    (fun k => (gaussRateClass_moments_three k).1)
    (fun k => (gaussRateClass_moments_three k).2.1)
    (fun k => (gaussRateClass_moments_three k).2.2.1)
    (fun k => (gaussRateClass_moments_three k).2.2.2)
    (by norm_num : (1 : ℝ) ≤ 6) zero_le_one isVCType_gaussRateClass (c := fun _ => 0)
    (τ := rateNet _) (pr := rateProj _) (ε := 0) (fun _ => by simp) (rateMatrix _)
    (rateMatrix_mul_transpose_gauss _) (G := rateGaussProc)
    (measurable_rateGaussProc_net _).aemeasurable (map_rateGaussProc _)
    measurable_rateGaussSup.aemeasurable (D' := fun ω' => (√(n : ℝ))⁻¹ * |ω' 0|)
    (rateGaussProc_modulus hn) (r₂ := (√(√(n : ℝ)))⁻¹) (by positivity) (rateGauss_tail hn)
    (gaussRateClass_net hn) hnL hγ hγ1
  refine ⟨W, hW, by rw [hlaw, map_rateGaussSup], ?_⟩
  simpa only [mul_zero, zero_add] using hbad

/-- `(737 + 6 log n)/n^a → 0` for every `a > 0`. -/
private lemma tendsto_log_div_rpow_nat' {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (737 + 6 * Real.log n) / (n : ℝ) ^ a) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ a) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => x ^ (-a)) atTop (𝓝 0) := tendsto_rpow_neg_atTop ha
  have h3 : Tendsto (fun x : ℝ => (737 + 6 * Real.log x) / x ^ a) atTop (𝓝 0) := by
    have h := (h2.const_mul 737).add (h1.const_mul 6)
    rw [mul_zero, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_neg hx.le]
    field_simp
  exact h3.comp tendsto_natCast_atTop_atTop

/-- `Lₙ/n^a → 0` for `Lₙ = rateComplexity ⌈√n⌉ n 6 1` and every `a > 0`. -/
private lemma tendsto_rateComplexity_div_rpow' {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 / (n : ℝ) ^ a) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_log_div_rpow_nat' ha) ?_ ?_
  · filter_upwards with n
    have := one_le_rateComplexity (p := ⌈√(n : ℝ)⌉₊) (n := n) (by norm_num : (0 : ℝ) ≤ 6)
      (zero_le_one : (0 : ℝ) ≤ 1)
    positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right (rateComplexity_example_le hn)
      (Real.rpow_pos_of_pos hn' a).le

/-- **The radius of `exists_efronSup_coupled_envelope_rate_example` tends to `0`**: for fixed
`γ > 0`, `n^{-1/4} + efronEnvRateConst · efronEnvRate b 1 Lₙ γ 8 n → 0` as `n → ∞`. The
slowest terms are of order `(log n)^{5/4} n^{-1/4}` (the additional term `efronGaussRate`)
and `(log n)^{3/4} n^{-1/4}` (the multiplier part). As for Theorem 2.2, for fixed `γ` this
gives only `limsup_n P(|Z* − W| > ε') ≤ (5 + K) γ` for every `ε' > 0`. -/
theorem tendsto_efronEnvRate_example {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => (√(√(n : ℝ)))⁻¹ + efronEnvRateConst.{0} * efronEnvRate gaussRateBound 1
      (rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1) γ 8 n) atTop (𝓝 0) := by
  set b := gaussRateBound with hbdef
  have hb : 0 < b := lt_of_lt_of_le two_pos two_le_gaussRateBound
  -- the multiplier part, from the rate form of Theorem 2.2
  have hC2 : 0 < envMultRateConst.{0} := by
    unfold envMultRateConst
    have : 0 < √(23 * (gaussCompConst + 1)) :=
      Real.sqrt_pos.2 (by have := gaussCompConst_nonneg; positivity)
    have : (0 : ℝ) ≤ subGaussianConst.{0, 0} := NNReal.coe_nonneg _
    positivity
  have hinv : Tendsto (fun n : ℕ => (√(√(n : ℝ)))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have hM2 : Tendsto (fun n : ℕ => envMultRate b 1 (rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1) γ 8 n)
      atTop (𝓝 0) := by
    have h := ((tendsto_envMultRate_example hγ).sub hinv).const_mul (envMultRateConst.{0})⁻¹
    rw [sub_zero, mul_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [hbdef]
    field_simp
    ring
  set L : ℕ → ℝ := fun n => rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 with hLdef
  have hL0 : ∀ n, 0 ≤ L n := fun n => le_trans zero_le_one
    (one_le_rateComplexity (by norm_num : (0 : ℝ) ≤ 6) zero_le_one)
  have hd : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ => L n / (n : ℝ) ^ a) atTop (𝓝 0) :=
    fun a ha => tendsto_rateComplexity_div_rpow' ha
  clear_value L
  -- the cube-root term
  have hcube : Tendsto (fun n : ℕ => (1 ^ 2 * b * L n ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ))
      atTop (𝓝 0) := by
    have h := (((hd (1 / 4) (by norm_num)).pow 2).const_mul (b / γ)).rpow_const
      (p := (3⁻¹ : ℝ)) (Or.inr (by norm_num))
    rw [zero_pow two_ne_zero, mul_zero, Real.zero_rpow (by norm_num)] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    congr 1
    have hs : √(n : ℝ) = ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, Real.sqrt_eq_rpow]; norm_num
    have h4 : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn' _
    rw [hs]
    field_simp
  -- the additional term
  have hLn : Tendsto (fun n : ℕ => L n / n) atTop (𝓝 0) := by
    refine (hd 1 one_pos).congr' (Eventually.of_forall fun n => ?_)
    rw [Real.rpow_one]
  have hsq : Tendsto (fun n : ℕ => √(L n / n)) atTop (𝓝 0) := by
    have := hLn.sqrt
    rwa [Real.sqrt_zero] at this
  have hML : Tendsto (fun n : ℕ => envLevel b γ 8 n ^ 2 * L n / n) atTop (𝓝 0) := by
    have h := (hd (3 / 4) (by norm_num)).const_mul (b ^ 2 / γ ^ (1 / 4 : ℝ))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hg : 0 < γ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hγ _
    unfold envLevel
    rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) / γ) ^ (1 / 8 : ℝ)),
      ← Real.rpow_mul (by positivity), Real.div_rpow hn'.le hγ.le]
    norm_num
    set x := (n : ℝ) ^ (1 / 4 : ℝ) with hx
    set y := (n : ℝ) ^ (3 / 4 : ℝ) with hy
    have hxy : x * y = n := by
      rw [hx, hy, ← Real.rpow_add hn']; norm_num
    have hx0 : 0 < x := Real.rpow_pos_of_pos hn' _
    have hy0 : 0 < y := Real.rpow_pos_of_pos hn' _
    rw [← hxy]
    field_simp
  have hVr : Tendsto (fun n : ℕ => √(1 ^ 2 + 1 * b * √(L n / n) + envLevel b γ 8 n ^ 2 * L n / n))
      atTop (𝓝 (√(1 ^ 2 + 1 * b * 0 + 0))) :=
    ((tendsto_const_nhds.add (hsq.const_mul (1 * b))).add hML).sqrt
  have hw : Tendsto (fun n : ℕ => (L n ^ 5 / (γ * n)) ^ (4⁻¹ : ℝ)) atTop (𝓝 0) := by
    have h := (((hd (1 / 5) (by norm_num)).pow 5).const_mul γ⁻¹).rpow_const
      (p := (4⁻¹ : ℝ)) (Or.inr (by norm_num))
    rw [zero_pow (by norm_num), mul_zero, Real.zero_rpow (by norm_num)] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    congr 1
    set z := (n : ℝ) ^ (1 / 5 : ℝ) with hz
    have hz5 : z ^ 5 = n := by
      rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    have hz0 : 0 < z := Real.rpow_pos_of_pos hn' _
    rw [← hz5]
    field_simp
  have hG := hVr.mul hw
  rw [mul_zero] at hG
  have h := hinv.add (((hM2.add hcube).add hG).const_mul efronEnvRateConst.{0})
  simp only [add_zero, mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [efronEnvRate, efronGaussRate, hLdef]

end Example
end CCKEnvelopeEfronRates
end EmpiricalProcess
