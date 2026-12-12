/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKEnvelopeEfronRates
import EmpiricalProcess.Literature.CCKLocalMaximal

/-!
# The empirical bootstrap coupling for envelopes in `L^q` at the rate `δₙ⁽³⁾`

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: Theorem 2.3 with the rate `δₙ⁽³⁾` and the
  condition `Kₙ³ ≤ n` (p. 3637); Step 4 of the proof of Theorem 2.1 (the bound on `M_{n,Y}`
  through the tail of the Gaussian maximum and Lemma 6.6, pp. 3640–3641); Step 3 of the proof
  of Theorem 2.3 (pp. 3645–3646); Lemma 6.6 (p. 3650).

## Main results

The setting and notation are those of `CCKEnvelopeEfronRates`: data i.i.d. `μ`, a countable
VC-type class `{f_t}` with envelope `F`, `P|F|^q ≤ b^q`, the moment conditions of [CCK16], (C),
for `k = 2, 3, 4`, `0 ≤ σ ≤ b`, `q ≥ 3`, `L = rateComplexity p n A v` (in place of `Kₙ`),
`M = b (n/γ)^{1/q}` (`envLevel`).

1. **The Gaussian tail term** (`efronTailY_le_exp`): for `Me ∼ N(0, Σ̂)` in `ℝᵖ` with
   `Σ̂ⱼⱼ ≤ V²`, `M_Y = E ‖Me‖³ 1{‖Me‖ > T₀} ≤ 12 p (T₀ + V²/T₀)³ exp(−T₀²/(2V²))`. The tail
   `P(‖Me‖ > x) ≤ 2p exp(−x²/(2V²))` is exponential, `≤ A exp(−x/B)` with
   `A = 2p exp(T₀²/(2V²))`, `B = V²/T₀`, and [CCK16], Lemma 6.6
   (`CCKLocalMaximal.setIntegral_pow_three_le_of_tail`) gives the bound.
2. **The coupling with the data events left open**
   (`exists_efronSup_coupled_of_envelope_events_exp`):
   `CCKEnvelopeEfronRates.exists_efronSup_coupled_of_envelope_events` with this bound on `M_Y`
   in place of the fourth-moment bound.
3. **A rate form** (`exists_efronSup_coupled_envelope_tailRate`): if `etaConst · L ≤ n` and
   `0 < γ ≤ 1`, there is `W`, independent of the data, with the law of `Z̃ = sup_t (c t + G t)`
   and `P(|Z* − W| > 4ε + r₂ + efronTailRateConst · efronTailRate b σ L γ q n)`
   `  ≤ (4 + K(1, q/3)) γ + 10/n + ρ₂`, where
   `efronTailRate = M L/√(nγ) + √(σ b L √(L/n)/γ) + (σ² b L²/(γ √n))^{1/3}`
   `  + √(σ² + σ b √(L/n) + M² L/n) L √L/√n`.
4. **[CCK16], Theorem 2.3, with the rate `δₙ⁽³⁾`** (`efronTailRate_le_two_mul_cckDelta3`,
   `exists_efronSup_coupled_cckDelta3_exact`): if moreover `L³ ≤ n` (the condition `Kₙ³ ≤ n` of
   [CCK16]), `efronTailRate ≤ 2 δₙ⁽³⁾` and
   `P(|Z* − W| > 4ε + r₂ + 2 efronTailRateConst · δₙ⁽³⁾) ≤ (4 + K(1, q/3)) γ + 10/n + ρ₂`,
   `δₙ⁽³⁾ = b L/(γ^{1+1/q} n^{1/2−1/q}) + (b σ² L²)^{1/3}/(γ^{1/3} n^{1/6})`
   `  + (b σ L^{3/2})^{1/2}/(γ^{1+1/q} n^{1/4})` (`CCKEnvelopeEfronRates.cckDelta3`). No term
   beyond `δₙ⁽³⁾` remains.
5. **A vanishing-radius example** (`exists_efronSup_coupled_cckDelta3_exact_example`,
   `tendsto_cckDelta3_exact_example`): standard Gaussian data, the infinite class
   `f_k(x) = x/(k + 1)` with the unbounded envelope `|x|`, `q = 8`, `σ = 1 < 2 ≤ b`; the target
   law is that of `max(ξ, 0)`, `ξ ∼ N(0, 1)`, and the radius tends to `0` as `n → ∞`.

The constants `efronTailRateConst` (universal) and `K(1, q/3) = nonnegDevConst 1 (q/3)`
(depending only on `q`) are explicit expressions in the library's constants; their values are
not computed.

## Method and relation to [CCK16]

The proof is that of `CCKEnvelopeEfronRates.exists_efronSup_coupled_envelope_rate` (truncation
of the class at `M` on the event (29), the comparison (22) given the data, the third-moment
event (28), `M_X = 0`, the multiplier part through Bernstein's inequality for the covariance of
the net), except for the Gaussian tail term `M_{n,Y}` of Theorem 3.1. As in [CCK16] (Step 3 of
the proof of Theorem 2.3, by the argument of Step 4 of the proof of Theorem 2.1), `M_{n,Y}` is
bounded through an exponential tail of the Gaussian maximum and Lemma 6.6, and the Stein level
`δ` is chosen so large that the resulting term of Theorem 3.1 is at most `n⁻¹`: here
`T₀ = δ√n/(3ℓ) ≥ g V √L` with `g = efronTailConst` and the variance level
`V² = 25 (σ² + σ b √(L/n) + M² L/n)` off the covariance event, which gives the summand
`√(σ² + σ b √(L/n) + M² L/n) L √L/√n` of `efronTailRate`. [CCK16] use the `ψ₁` bound
`‖max_j |Y_j|‖_{ψ₁} ≲ V √(log N)` and need `δ ≳ V n^{-1/2} log^{3/2} N · log n` ((31),
pp. 3645–3646); the sub-Gaussian union bound used here has no factor `log n` beyond `L`. Under
`L³ ≤ n` the three parts `σ L^{3/2}/√n`, `(σ b)^{1/2} L^{7/4}/n^{3/4}` and `M L²/n` of this
summand are at most the second, the third and the first term of `δₙ⁽³⁾`
(`efronTailGaussRate_le`).

## Deviations and what is not formalized

* As in `CCKEnvelopeEfronRates`: the class is countable (in place of assumption (A)), the data
  space is standard Borel, and the net (of `L₂(μ)` radius `b n^{-1/2}`), the Gaussian process
  with the net law and the bound `(r₂, ρ₂)` on its modulus along the net are inputs; `L` uses
  the size `p` of the net, and `L ≤ C Kₙ` for a well-chosen net is not formalized; `q ≥ 3`
  (in [CCK16], `q ≥ 4`); `A ≥ 1`, `v ≥ 0` (in [CCK16], `A ≥ e`, `v ≥ 1`); the integrability of
  `f_t⁴` is a hypothesis.
* Besides `L³ ≤ n`, the condition `etaConst · L ≤ n` is assumed (used for the moduli and the
  net radius).
* The constant `C₅ = 2 efronTailRateConst` is universal (in [CCK16] it may depend on `q`) and
  the probability is `(4 + K(1, q/3)) γ + 10/n + ρ₂`, of the form `C₆ (γ + n⁻¹)` of [CCK16]
  with `ρ₂` in place of the `2n⁻¹` of (11).
* For fixed `γ` the example gives only `limsup_n P(|Z* − W| > ε') ≤ (4 + K) γ`; a choice
  `γ = γₙ → 0` giving convergence in probability is not formalized.

No literature result enters as a hypothesis; [CCK16], Lemma 6.6, is the library's
`CCKLocalMaximal.setIntegral_pow_three_le_of_tail`.
-/

namespace EmpiricalProcess
namespace CCKEnvelopeEfronExact

open MeasureTheory ProbabilityTheory Real Set Metric Filter Topology GaussianComparison
  GaussianApprox GaussianComparisonMax SupremumGaussianApprox CCKCoupling CCKModuli
  CCKConcentration CCKBootstrap CCKBootstrapModulus StrassenCoupling CCKConditionalStrassen
  CCKMultiplierCoupling CCKDataEvents CCKUnboundedEnvelope CCKEnvelopeBootstrap CCKBootstrapRates
  CCKEmpiricalBootstrap CCKEmpiricalBootstrapCoupling CCKStein CCKGaussianMoments
  CCKEnvelopeRates CCKEnvelopeEfronRates
open scoped ENNReal NNReal Matrix unitInterval

/-! ### The exponential tail of the Gaussian maximum and the Gaussian tail term -/

section GaussTail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}

/-- The union bound for the maximum of a centred Gaussian vector:
`P(‖Y‖ > x) ≤ 2p exp(−x²/(2V²))` when `Var Yⱼ ≤ V²`, `x ≥ 0`. -/
private lemma measureReal_norm_gt_le_of_hasGaussianLaw [NeZero p] {Y : Ω → Fin p → ℝ}
    (hY : HasGaussianLaw Y P) (h0 : ∀ j, ∫ ω, Y ω j ∂P = 0) {V : ℝ}
    (hvar : ∀ j, Var[fun ω => Y ω j; P] ≤ V ^ 2) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x < ‖Y ω‖} ≤ 2 * p * Real.exp (-(x ^ 2 / (2 * V ^ 2))) := by
  have hcoef : ((V ^ 2).toNNReal : ℝ) = V ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hsub : ∀ j, HasSubgaussianMGF (fun ω => Y ω j) (V ^ 2).toNNReal P := by
    intro j
    have h := HighDimCLTGaussian.hasSubgaussianMGF_of_hasGaussianLaw
      (hY.map_fun (ContinuousLinearMap.proj j)) (h0 j)
    refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.2 ?_)⟩
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), hcoef]
    have := hvar j
    have : 0 ≤ t ^ 2 := sq_nonneg t
    have := mul_le_mul_of_nonneg_right (hvar j) this
    change Var[fun ω => Y ω j; P] * t ^ 2 / 2 ≤ V ^ 2 * t ^ 2 / 2
    linarith
  have hset : {ω | x < ‖Y ω‖}
      ⊆ ⋃ j, ({ω | x ≤ Y ω j} ∪ {ω | x ≤ (-fun ω => Y ω j) ω}) := by
    intro ω hω
    obtain ⟨j, hj⟩ := HighDimCLTGaussian.exists_norm_le_abs (Y ω)
    simp only [mem_iUnion, mem_union, mem_ofPred_eq, Pi.neg_apply]
    refine ⟨j, ?_⟩
    have h' : x < |Y ω j| := lt_of_lt_of_le hω hj
    rcases abs_cases (Y ω j) with ⟨h, _⟩ | ⟨h, _⟩
    · left; linarith
    · right; linarith
  refine (measureReal_mono hset).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have hj : ∀ j, P.real ({ω | x ≤ Y ω j} ∪ {ω | x ≤ (-fun ω => Y ω j) ω})
      ≤ 2 * Real.exp (-(x ^ 2 / (2 * V ^ 2))) := by
    intro j
    refine (measureReal_union_le _ _).trans ?_
    have h1 := (hsub j).measure_ge_le hx
    have h2 := (hsub j).neg.measure_ge_le hx
    rw [hcoef] at h1 h2
    have e : -x ^ 2 / (2 * V ^ 2) = -(x ^ 2 / (2 * V ^ 2)) := by ring
    rw [e] at h1 h2
    linarith
  calc ∑ j, P.real ({ω | x ≤ Y ω j} ∪ {ω | x ≤ (-fun ω => Y ω j) ω})
      ≤ ∑ _j : Fin p, 2 * Real.exp (-(x ^ 2 / (2 * V ^ 2))) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = 2 * p * Real.exp (-(x ^ 2 / (2 * V ^ 2))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **The Gaussian tail term through an exponential tail and [CCK16], Lemma 6.6**: for a centred
Gaussian vector `Y` in `ℝᵖ` with `Var Yⱼ ≤ V²` (`V > 0`) and `T₀ > 0`,
`E[‖Y‖³ 1{‖Y‖ > T₀}] ≤ 12 p (T₀ + V²/T₀)³ exp(−T₀²/(2V²))`. The tail
`P(‖Y‖ > x) ≤ 2p exp(−x²/(2V²)) ≤ A exp(−x/B)` with `A = 2p exp(T₀²/(2V²))`, `B = V²/T₀` is
exponential, and Lemma 6.6 (`CCKLocalMaximal.setIntegral_pow_three_le_of_tail`) at `t = T₀`
gives the bound. -/
private lemma setIntegral_norm_pow_three_le_of_hasGaussianLaw [NeZero p] {Y : Ω → Fin p → ℝ}
    (hY : HasGaussianLaw Y P) (hYm : Measurable Y) (h0 : ∀ j, ∫ ω, Y ω j ∂P = 0) {V : ℝ}
    (hV : 0 < V) (hvar : ∀ j, Var[fun ω => Y ω j; P] ≤ V ^ 2) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    IntegrableOn (fun ω => ‖Y ω‖ ^ 3) {ω | T₀ < ‖Y ω‖} P ∧
      ∫ ω in {ω | T₀ < ‖Y ω‖}, ‖Y ω‖ ^ 3 ∂P
        ≤ 12 * p * (T₀ + V ^ 2 / T₀) ^ 3 * Real.exp (-(T₀ ^ 2 / (2 * V ^ 2))) := by
  set A := 2 * (p : ℝ) * Real.exp (T₀ ^ 2 / (2 * V ^ 2)) with hA
  set B := V ^ 2 / T₀ with hB
  have hB0 : 0 < B := by positivity
  have htail : ∀ x, 0 < x → P.real {ω | x < ‖Y ω‖} ≤ A * Real.exp (-(x / B)) := by
    intro x hx
    refine (measureReal_norm_gt_le_of_hasGaussianLaw hY h0 hvar hx.le).trans ?_
    rw [hA, mul_assoc (2 * (p : ℝ)), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have e1 : x / B = x * T₀ / V ^ 2 := by rw [hB]; field_simp
    have e2 : T₀ ^ 2 / (2 * V ^ 2) + -(x * T₀ / V ^ 2) + x ^ 2 / (2 * V ^ 2)
        = (x - T₀) ^ 2 / (2 * V ^ 2) := by field_simp; ring
    have : 0 ≤ (x - T₀) ^ 2 / (2 * V ^ 2) := by positivity
    rw [e1]
    linarith
  obtain ⟨hi, hle⟩ := CCKLocalMaximal.setIntegral_pow_three_le_of_tail hYm.norm
    (by positivity) hB0 htail hT₀.le
  refine ⟨hi, hle.trans (le_of_eq ?_)⟩
  have e : T₀ / B = T₀ ^ 2 / V ^ 2 := by rw [hB]; field_simp
  rw [hA, e, hB]
  have e2 : Real.exp (T₀ ^ 2 / (2 * V ^ 2)) * Real.exp (-(T₀ ^ 2 / V ^ 2))
      = Real.exp (-(T₀ ^ 2 / (2 * V ^ 2))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  calc 6 * (2 * (p : ℝ) * Real.exp (T₀ ^ 2 / (2 * V ^ 2))) * (T₀ + V ^ 2 / T₀) ^ 3
        * Real.exp (-(T₀ ^ 2 / V ^ 2))
      = 12 * p * (T₀ + V ^ 2 / T₀) ^ 3
        * (Real.exp (T₀ ^ 2 / (2 * V ^ 2)) * Real.exp (-(T₀ ^ 2 / V ^ 2))) := by ring
    _ = _ := by rw [e2]

end GaussTail

section DataTerms

variable {S : Type*} {T : Type*} {n p : ℕ}

/-- **The Gaussian tail term `M_Y` through the exponential tail of the Gaussian maximum**
([CCK16], Step 3 of the proof of Theorem 2.3, pp. 3645–3646, by the argument of Step 4 of the
proof of Theorem 2.1, pp. 3640–3641, which uses Lemma 6.6): if the empirical variances of the
centred net data are at most `V²` (`V > 0`), then for `T₀ > 0`
`M_Y = E ‖Me‖³ 1{‖Me‖ > T₀} ≤ 12 p (T₀ + V²/T₀)³ exp(−T₀²/(2V²))`, `Me ∼ N(0, Σ̂)`. -/
theorem efronTailY_le_exp [NeZero p] {f : T → S → ℝ} (hn : 0 < n) (y : Fin n → S)
    (τ : Fin p → T) {V : ℝ} (hV : 0 < V)
    (hvar : ∀ j, (n : ℝ)⁻¹ * ∑ m, multiplierNetData y f τ m j ^ 2 ≤ V ^ 2) {T₀ : ℝ}
    (hT₀ : 0 < T₀) :
    efronTailY y f τ T₀
      ≤ 12 * p * (T₀ + V ^ 2 / T₀) ^ 3 * Real.exp (-(T₀ ^ 2 / (2 * V ^ 2))) := by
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
  obtain ⟨-, hmom⟩ := setIntegral_norm_pow_three_le_of_hasGaussianLaw hY hYm h0 hV hvar' hT₀
  unfold efronTailY efronGaussLaw
  rw [integral_map hYm.aemeasurable hgm.aestronglyMeasurable]
  have hfun : (fun e : Fin n → ℝ => g (M *ᵥ e))
      = {e : Fin n → ℝ | T₀ < ‖M *ᵥ e‖}.indicator fun e => ‖M *ᵥ e‖ ^ 3 := by
    funext e
    simp only [hg, Set.indicator_apply, mem_ofPred_eq]
  rw [hfun, integral_indicator (measurableSet_lt measurable_const hYm.norm)]
  exact hmom

end DataTerms

section EfronEventsExp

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
event left open, and the Gaussian tail term bounded as in [CCK16]** (the form of
`CCKEnvelopeEfronRates.exists_efronSup_coupled_of_envelope_events` in which the Gaussian tail
term `M_Y` of the comparison given the data is bounded through the exponential tail of the
Gaussian maximum and Lemma 6.6, `efronTailY_le_exp`, in place of its fourth moment). Under the
same hypotheses (`P f_t² ≤ σ²`, levels `Δ₁, Λ ≥ 0`, `V > 0` with `σ² + Δ₁ ≤ V²`, `δ > 0` with
`6M ℓ ≤ δ √n`, `ℓ = max(1, log p)`), there is a measurable `W` with
`(y, W) ∼ μⁿ ⊗ Law(Z̃)`, `Z̃ = sup_t (c t + G t)`, and
`P(|Z* − W| > (2ε + r_M + r₂ + δ') + (2ε + r_B + r_M + 4δ))`
`  ≤ C₈ ℓ²/(δ³√n) ((1 + 12√3) Λ + 12 p (T₀ + V²/T₀)³ exp(−T₀²/(2V²)))`
`    + e^{−s'} + e^{−x²/(2η²)} + (C ℓ (Δ₁ + β_M)/δ'² + e^{−x²/(2η²)} + ρ₂)`
`    + 2 μⁿ(max_i F(yᵢ) > M) + 2 μⁿ(E_Δ) + μⁿ(E_Λ) + 2 e^{−s}`,
with `T₀ = δ√n/(3ℓ)` and `r_M`, `r_B`, `β_M`, `E_Δ`, `E_Λ` as there. The third-moment term is
`Λ` off `E_Λ` ([CCK16], (28)); `M_X = 0` because the centred truncated data are bounded by
`2M ≤ T₀` ([CCK16], Step 3, p. 3645, from (29)); and `M_Y` is at most
`12 p (T₀ + V²/T₀)³ exp(−T₀²/(2V²))` off `E_Δ`, where the empirical variances are at most
`σ² + Δ₁ ≤ V²`. No literature hypothesis is used. -/
theorem exists_efronSup_coupled_of_envelope_events_exp [NeZero n] [NeZero p] {f : T → S → ℝ}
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
                + 12 * p * (δ * √(n : ℝ) / (3 * max 1 (Real.log p))
                    + V ^ 2 / (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))) ^ 3
                  * Real.exp (-((δ * √(n : ℝ) / (3 * max 1 (Real.log p))) ^ 2 / (2 * V ^ 2))))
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
      + 12 * p * (T₀ + V ^ 2 / T₀) ^ 3 * Real.exp (-(T₀ ^ 2 / (2 * V ^ 2)))) with hEs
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
    have hYt := efronTailY_le_exp hn y τ hV0 hvar hT₀0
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

end EfronEventsExp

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

/-! ### The Stein term with the exponential Gaussian tail -/

section SteinTail

/-- The constant `√(2 (2 + log (4 C₈ + 1)))` (`C₈ = steinConst`) of the level at which the
Gaussian tail term of the comparison given the data is at most `n⁻¹`. -/
noncomputable def efronTailConst : ℝ := √(2 * (2 + Real.log (4 * steinConst + 1)))

lemma two_le_efronTailConst : 2 ≤ efronTailConst := by
  unfold efronTailConst
  have h := Real.log_nonneg (by linarith [steinConst_nonneg] : (1 : ℝ) ≤ 4 * steinConst + 1)
  exact (Real.le_sqrt' (by norm_num)).2 (by nlinarith)

/-- **The Gaussian tail part of the Stein term**: if `T₀ = δ√n/(3ℓ)` satisfies
`T₀ ≥ g V √L` with `g = efronTailConst`, `1 ≤ ℓ ≤ L` and `log (2p²n) ≤ L`, then
`C₈ ℓ²/(δ³√n) · 12 p (T₀ + V²/T₀)³ exp(−T₀²/(2V²)) ≤ n⁻¹`. -/
private lemma stein_tail_le {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {δ ℓ L V : ℝ} (hδ : 0 < δ)
    (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ L) (hV : 0 < V) (hL : Real.log (2 * (p : ℝ) ^ 2 * n) ≤ L)
    (hT : efronTailConst * V * √L ≤ δ * √(n : ℝ) / (3 * ℓ)) :
    steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ))
      * (12 * p * (δ * √(n : ℝ) / (3 * ℓ) + V ^ 2 / (δ * √(n : ℝ) / (3 * ℓ))) ^ 3
        * Real.exp (-((δ * √(n : ℝ) / (3 * ℓ)) ^ 2 / (2 * V ^ 2)))) ≤ (n : ℝ)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hℓ0 : 0 < ℓ := by linarith
  have hL1 : 1 ≤ L := hℓ1.trans hℓL
  have hsC := steinConst_nonneg
  set Tz := δ * √(n : ℝ) / (3 * ℓ) with hTz
  have hTz0 : 0 < Tz := by positivity
  set κ := 4 * steinConst + 1 with hκ
  have hκ1 : 1 ≤ κ := by linarith
  have hlogκ : 0 ≤ Real.log κ := Real.log_nonneg hκ1
  set g := efronTailConst with hgdef
  have hg2 : g ^ 2 = 2 * (2 + Real.log κ) := by
    rw [hgdef, efronTailConst, Real.sq_sqrt (by positivity)]
  have hg : 2 ≤ g := two_le_efronTailConst
  have hsL : 1 ≤ √L := Real.one_le_sqrt.2 hL1
  have hVT : V ≤ Tz := by
    have h1 : V ≤ g * V * √L := by
      have : 2 * V ≤ g * V := mul_le_mul_of_nonneg_right hg hV.le
      have : g * V ≤ g * V * √L := le_mul_of_one_le_right (by positivity) hsL
      linarith
    linarith
  have hVV : V ^ 2 / Tz ≤ Tz := by
    rw [div_le_iff₀ hTz0]; nlinarith
  have h8 : (Tz + V ^ 2 / Tz) ^ 3 ≤ (2 * Tz) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hX : (2 + Real.log κ) * L ≤ Tz ^ 2 / (2 * V ^ 2) := by
    have h1 : (g * V * √L) ^ 2 ≤ Tz ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
    have e : (g * V * √L) ^ 2 = 2 * (2 + Real.log κ) * L * V ^ 2 := by
      rw [mul_pow, mul_pow, hg2, Real.sq_sqrt (by linarith)]; ring
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlog : Real.log (κ * p * (n : ℝ) ^ 2) ≤ (2 + Real.log κ) * L := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow]
    have hlp : Real.log (2 * (p : ℝ) ^ 2 * n)
        = Real.log 2 + 2 * Real.log p + Real.log n := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_pow]
      push_cast; ring
    have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hln0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hl2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have : Real.log κ ≤ Real.log κ * L := le_mul_of_one_le_right hlogκ hL1
    push_cast
    nlinarith
  have hexp : Real.exp (-(Tz ^ 2 / (2 * V ^ 2))) ≤ (κ * p * (n : ℝ) ^ 2)⁻¹ := by
    rw [← exp_neg_log_eq_inv (by positivity)]
    exact Real.exp_le_exp.2 (by linarith)
  have key : (Tz * (3 * ℓ)) ^ 3 = δ ^ 3 * √(n : ℝ) * n := by
    have e : Tz * (3 * ℓ) = δ * √(n : ℝ) := by rw [hTz]; field_simp
    rw [e, mul_pow]
    have : √(n : ℝ) ^ 3 = √(n : ℝ) * n := by
      rw [pow_succ, pow_two, Real.mul_self_sqrt hn'.le]; ring
    rw [this]; ring
  have hcoef : 0 ≤ steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ)) := by positivity
  calc steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ))
        * (12 * p * (Tz + V ^ 2 / Tz) ^ 3 * Real.exp (-(Tz ^ 2 / (2 * V ^ 2))))
      ≤ steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ))
        * (12 * p * (2 * Tz) ^ 3 * (κ * p * (n : ℝ) ^ 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ hcoef
        exact mul_le_mul (mul_le_mul_of_nonneg_left h8 (by positivity)) hexp
          (by positivity) (by positivity)
    _ = 96 * steinConst * ℓ ^ 2 * Tz ^ 3 / (δ ^ 3 * √(n : ℝ) * n * κ * n) := by
        field_simp
        ring
    _ = 96 * steinConst / (27 * ℓ * κ * n) := by
        rw [← key]
        field_simp
        ring
    _ ≤ (n : ℝ)⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hn']
        have : 96 * steinConst ≤ 27 * ℓ * κ := by
          rw [hκ]; nlinarith
        nlinarith

/-- **The Stein term at the rate scale with the exponential Gaussian tail**: with the
third-moment level `Λ = 32 σ² b + 88 M³ L/n`, the variance level `V = 5 Vr` and a comparison
level `δ ≥ 5 σ₁ (a₁ + c₃)` (`σ₁ = steinCubeConst`), `δ ≥ 15 g Vr w` (`g = efronTailConst`),
where `c₃³ = σ² b L²/(γ √n)`, `a₁³ ≥ M³ L³/(γ n √n)` and `w = L √L/√n`, the error term
`C₈ ℓ²/(δ³√n) ((1 + 12√3) Λ + 12 p (T₀ + V²/T₀)³ exp(−T₀²/(2V²)))`, `T₀ = δ√n/(3ℓ)`, of the
comparison given the data is at most `γ + n⁻¹` (`1 ≤ ℓ ≤ L`, `log (2p²n) ≤ L`). -/
private lemma stein_term_le_exp {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {γ ℓ L Λ a1 c3 Vr w δ M sig b : ℝ} (hγ : 0 < γ) (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ L)
    (hΛ0 : 0 < Λ) (hΛ : Λ = 32 * (sig ^ 2 * b) + 88 * (M ^ 3 * L / n))
    (ha10 : 0 ≤ a1) (hc30 : 0 ≤ c3) (hVr0 : 0 < Vr)
    (hc3 : c3 ^ 3 = sig ^ 2 * b * L ^ 2 / (γ * √(n : ℝ)))
    (ha3 : M ^ 3 * L ^ 3 / (γ * n * √(n : ℝ)) ≤ a1 ^ 3)
    (hw : w = L * √L / √(n : ℝ)) (hLp : Real.log (2 * (p : ℝ) ^ 2 * n) ≤ L) (hδ : 0 < δ)
    (hδ3 : 5 * steinCubeConst * (a1 + c3) ≤ δ)
    (hδ4 : 3 * (5 * efronTailConst) * Vr * w ≤ δ) :
    steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ))
      * ((1 + 12 * √3) * Λ
        + 12 * p * (δ * √(n : ℝ) / (3 * ℓ) + (5 * Vr) ^ 2 / (δ * √(n : ℝ) / (3 * ℓ))) ^ 3
          * Real.exp (-((δ * √(n : ℝ) / (3 * ℓ)) ^ 2 / (2 * (5 * Vr) ^ 2))))
      ≤ γ + (n : ℝ)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le one_pos hℓ1
  have hL1 : 1 ≤ L := hℓ1.trans hℓL
  have hs1 := one_le_steinCubeConst
  set sC := steinCubeConst with hsC
  obtain ⟨bΛ, hbΛ⟩ : ∃ x, x = Λ ^ (3⁻¹ : ℝ) := ⟨_, rfl⟩
  have hbΛ3 : bΛ ^ 3 = Λ := by rw [hbΛ]; exact rpow_inv_three_pow hΛ0.le
  have hbΛ0 : 0 < bΛ := by rw [hbΛ]; exact Real.rpow_pos_of_pos hΛ0 _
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
  have hsq3 : √3 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have t1 := stein_cube_le (c := 1 + 12 * √3) hn hbΛ0 hγ hδ hℓ0.le hℓL (by positivity)
    (by linarith) hD3
  -- the Gaussian tail part
  have hT : efronTailConst * (5 * Vr) * √L ≤ δ * √(n : ℝ) / (3 * ℓ) := by
    rw [le_div_iff₀ (by positivity)]
    have hg := two_le_efronTailConst
    have h1 : 3 * (5 * efronTailConst) * Vr * (L * √L) ≤ δ * √(n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hδ4 hsqn.le
      rw [hw] at this
      have e : 3 * (5 * efronTailConst) * Vr * (L * √L / √(n : ℝ)) * √(n : ℝ)
          = 3 * (5 * efronTailConst) * Vr * (L * √L) := by field_simp
      linarith
    have h2 : efronTailConst * (5 * Vr) * √L * (3 * ℓ)
        ≤ 3 * (5 * efronTailConst) * Vr * (L * √L) := by
      have e1 : efronTailConst * (5 * Vr) * √L * (3 * ℓ)
          = (15 * efronTailConst * Vr * √L) * ℓ := by ring
      have e2 : 3 * (5 * efronTailConst) * Vr * (L * √L)
          = (15 * efronTailConst * Vr * √L) * L := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hℓL (by positivity)
    linarith
  have t2 := stein_tail_le hn hp hδ hℓ1 hℓL (by positivity : 0 < 5 * Vr) hLp hT
  have e : steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ)) * ((1 + 12 * √3) * Λ
        + 12 * p * (δ * √(n : ℝ) / (3 * ℓ) + (5 * Vr) ^ 2 / (δ * √(n : ℝ) / (3 * ℓ))) ^ 3
          * Real.exp (-((δ * √(n : ℝ) / (3 * ℓ)) ^ 2 / (2 * (5 * Vr) ^ 2))))
      = steinConst * ℓ ^ 2 * ((1 + 12 * √3) * bΛ ^ 3) / (δ ^ 3 * √(n : ℝ))
        + steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ))
          * (12 * p * (δ * √(n : ℝ) / (3 * ℓ) + (5 * Vr) ^ 2 / (δ * √(n : ℝ) / (3 * ℓ))) ^ 3
            * Real.exp (-((δ * √(n : ℝ) / (3 * ℓ)) ^ 2 / (2 * (5 * Vr) ^ 2)))) := by
    rw [hbΛ3]; ring
  rw [e]
  linarith

end SteinTail

/-! ### [CCK16], Theorem 2.3, with the Gaussian tail term treated as in [CCK16] -/

section EfronTailRate

universe w

/-- The term `√(σ² + σ b √(L/n) + M² L/n) · L √L/√n`, `M = envLevel b γ q n`, of the rate of
`exists_efronSup_coupled_envelope_tailRate` that comes from the Gaussian tail term `M_Y` of the
comparison given the data, bounded through the exponential tail of the Gaussian maximum. -/
noncomputable def efronTailGaussRate (b sig L γ q : ℝ) (n : ℕ) : ℝ :=
  √(sig ^ 2 + sig * b * √(L / n) + envLevel b γ q n ^ 2 * L / n) * (L * √L / √(n : ℝ))

/-- The rate of `exists_efronSup_coupled_envelope_tailRate`:
`M L/√(nγ) + √(σ b L √(L/n)/γ) + (σ² b L²/(γ √n))^{1/3}`
`  + √(σ² + σ b √(L/n) + M² L/n) · L √L/√n`, with `M = envLevel b γ q n`. The first two terms
are `envMultRate` (the rate of Theorem 2.2), the last is `efronTailGaussRate`. -/
noncomputable def efronTailRate (b sig L γ q : ℝ) (n : ℕ) : ℝ :=
  envMultRate b sig L γ q n + (sig ^ 2 * b * L ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ)
    + efronTailGaussRate b sig L γ q n

/-- The universal constant of `exists_efronSup_coupled_envelope_tailRate`:
`2 (3K₀ + 1) √etaConst + 2 devConst (√etaConst + 1) + √(23 (C + 1)) + 44 σ₁ + 60 g`
(`K₀ = subGaussianConst`, `C = gaussCompConst`, `σ₁ = steinCubeConst`,
`g = efronTailConst`). -/
noncomputable def efronTailRateConst : ℝ :=
  2 * ((3 * (subGaussianConst.{0, w} : ℝ) + 1) * √etaConst) + 2 * devConst * (√etaConst + 1)
    + √(23 * (gaussCompConst + 1)) + 44 * steinCubeConst + 12 * (5 * efronTailConst)

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **[CCK16], Theorem 2.3, VC-type classes with envelope in `L^q`, with the Gaussian tail term
treated as in [CCK16]** (coupling for the supremum of the empirical bootstrap process, p. 3637;
proof pp. 3644–3646). Under the hypotheses of
`CCKEnvelopeEfronRates.exists_efronSup_coupled_envelope_rate` (a countable class with envelope
`F`, VC type with constants `A ≥ 1`, `v ≥ 0`, `P|F|^q ≤ b^q`, `q ≥ 3`, `P f_t² ≤ σ²`,
`P|f_t|³ ≤ σ² b`, `P f_t⁴ ≤ σ² b²`, `0 ≤ σ ≤ b`, the net of `L₂(μ)` radius `b n^{-1/2}`, `G`,
`B`, `D'`, `r₂`, `ρ₂`, `etaConst · L ≤ n`, `L = rateComplexity p n A v`), for every
`0 < γ ≤ 1` there is a measurable `W` with `(y, W) ∼ μⁿ ⊗ Law(Z̃)`, `Z̃ = sup_t (c t + G t)`
(so `W` is independent of the data and `W =ᵈ|X₁ⁿ Z̃`), and
`P(|Z* − W| > 4ε + r₂ + efronTailRateConst · efronTailRate b σ L γ q n)`
`  ≤ (4 + K(1, q/3)) γ + 10/n + ρ₂`,
`efronTailRate = M L/√(nγ) + √(σ b L √(L/n)/γ) + (σ² b L²/(γ √n))^{1/3}`
`  + √(σ² + σ b √(L/n) + M² L/n) L √L/√n`, `M = b (n/γ)^{1/q}`,
`K = CCKNonnegSums.nonnegDevConst`.

Proof: as for `exists_efronSup_coupled_envelope_rate`, through
`exists_efronSup_coupled_of_envelope_events_exp`: the Gaussian tail term `M_Y` is bounded by
the exponential tail of the Gaussian maximum and [CCK16], Lemma 6.6 (`efronTailY_le_exp`), and
the Stein level `δ = 11 σ₁ M L/√(nγ) + 5 σ₁ (σ² b L²/(γ√n))^{1/3} + 15 g Vr L √L/√n`
(`Vr² = σ² + σ b √(L/n) + M² L/n`, `g = efronTailConst`) makes `T₀ = δ√n/(3ℓ) ≥ 5 g Vr √L`,
so that the Gaussian tail part of the Stein term is at most `n⁻¹` (as in [CCK16], Step 3,
p. 3646, where `M_{n,Y}(δ) ≲ n⁻² (δ√n/log N)³`). The last term of the rate, which is of order
`σ L^{3/2}/√n + (σ b)^{1/2} L^{7/4}/n^{3/4} + M L²/n`, is the library's form of [CCK16]'s
condition `δ ≳ (σ² + n^{-1/2} ‖𝔾ₙ‖_{F·F})^{1/2} n^{-1/2} log^{3/2} N · log n` (p. 3646): with
the sub-Gaussian tail of the maximum in place of the `ψ₁` tail used there the factor `log n` is
absorbed into `√L`. Under `L³ ≤ n` it is at most `δₙ⁽³⁾`
(`efronTailRate_le_two_mul_cckDelta3`). No literature hypothesis is used.

Deviations from [CCK16]: as in `exists_efronSup_coupled_envelope_rate` (the class is truncated
at `M`; `q ≥ 3`; `A ≥ 1`, `v ≥ 0`; `etaConst · L ≤ n`; the net, the Gaussian process and the
bound `(r₂, ρ₂)` on its modulus are inputs; `S` standard Borel, `T` countable).
Non-vacuity: `exists_efronSup_coupled_cckDelta3_exact_example`. -/
theorem exists_efronSup_coupled_envelope_tailRate [NeZero n] [NeZero p] {f : T → S → ℝ}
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
          + efronTailRateConst.{w} * efronTailRate b sig (rateComplexity p n A v) γ q n
          < |efronSupMap c f ω.1 - W ω|}
        ≤ (4 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ + 10 / n + ρ₂ := by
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
  obtain ⟨w4, hw4⟩ : ∃ a, a = L * √L / √(n : ℝ) := ⟨_, rfl⟩
  have hR3 : efronTailRate b sig L γ q n = (a1 + a2) + c3 + Vr * w4 := by
    rw [ha1, ha2, hc3, hVr, hw4, hr, efronTailRate, efronTailGaussRate, envMultRate, ← hMdef]
  rw [hR3]
  obtain ⟨R, hRdef⟩ : ∃ R, R = a1 + a2 := ⟨_, rfl⟩
  rw [← hRdef]
  have hR : envMultRate b sig L γ q n = R := by rw [hRdef, envMultRate, ← hMdef, ha1, ha2]
  have hnγ : 0 < √((n : ℝ) * γ) := Real.sqrt_pos.2 (by positivity)
  have ha10 : 0 < a1 := by rw [ha1]; positivity
  have ha20 : 0 ≤ a2 := by rw [ha2]; exact Real.sqrt_nonneg _
  have hc30 : 0 ≤ c3 := by rw [hc3]; exact Real.rpow_nonneg (by positivity) _
  have hw40 : 0 < w4 := by rw [hw4]; positivity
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
  set sQ := 5 * efronTailConst with hsQ
  have hsQ0 : 0 ≤ sQ := by have := two_le_efronTailConst; rw [hsQ]; linarith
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
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_efronSup_coupled_of_envelope_events_exp (μ := μ) (Q := Q)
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
  have hEs := stein_term_le_exp hn hp hγ (le_max_left 1 (Real.log p)) hlp hΛ0 hΛdef ha10.le
    hc30 hVr0 (by rw [hc3]; exact rpow_inv_three_pow (by positivity))
    (by rw [ha1]; exact cube_le_rate hn hγ hγ1 hM.le hL0) hw4
    (by rw [← hy₁def]; exact hy1L) hδ hδge3 hδge4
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
      ≤ 4 * ε + r₂ + efronTailRateConst.{w} * (R + c3 + Vr * w4) := by
    rw [hδ'def, hδdef]
    exact radius_le_rate hmod' hbm (by positivity) hMLa haR hc30 hVr0.le hw40.le
      (by positivity) hk20
      (Real.sqrt_nonneg _) (by linarith) hsQ0
  calc (efronSpace μ n).real {ω | 4 * ε + r₂ + efronTailRateConst.{w} * (R + c3 + Vr * w4)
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
    _ ≤ (4 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ + 10 / n + ρ₂ := by
        have h9 : (10 : ℝ) / n = 10 * (n : ℝ)⁻¹ := by rw [div_eq_mul_inv]
        have hE0 := htr.trans htr'.le
        have eK : (4 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ
            = 4 * γ + CCKNonnegSums.nonnegDevConst 1 (q / 3) * γ := by ring
        rw [h9, eK]
        linarith

end EfronTailRate

/-! ### The rate in the form of [CCK16] -/

section PaperFormExact

/-- **The Gaussian tail term of the rate is at most the first three terms when `L³ ≤ n`**:
for `0 ≤ σ ≤ b`, `1 ≤ L`, `0 < γ ≤ 1`, `n ≥ 1` with `L³ ≤ n`,
`√(σ² + σ b √(L/n) + M² L/n) · L √L/√n`
`  ≤ M L/√(nγ) + √(σ b L √(L/n)/γ) + (σ² b L²/(γ √n))^{1/3}`, `M = envLevel b γ q n`; the
three parts `σ L √L/√n`, `(σ b √(L/n))^{1/2} L √L/√n` and `M L²/n` are at most the third, the
second and the first term on the right. -/
lemma efronTailGaussRate_le {b sig L γ q : ℝ} {n : ℕ} (hsig : 0 ≤ sig) (hsigb : sig ≤ b)
    (hL1 : 1 ≤ L) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hn : 0 < n) (hLn : L ^ 3 ≤ n) :
    efronTailGaussRate b sig L γ q n
      ≤ envMultRate b sig L γ q n + (sig ^ 2 * b * L ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 ≤ b := hsig.trans hsigb
  have hL0 : 0 < L := by linarith
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  have hsL0 : 0 ≤ √L := Real.sqrt_nonneg L
  have hsLL : √L * √L = L := Real.mul_self_sqrt hL0.le
  have hsL : √L ≤ L := sqrt_le_self_rate hL1
  have hL2 : L ^ 2 ≤ n := by
    have : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    linarith
  have hLsn : L ≤ √(n : ℝ) := by
    rw [Real.le_sqrt hL0.le hn'.le]; exact hL2
  set M := envLevel b γ q n with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; unfold envLevel; positivity
  set r := √(L / n) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = L / n := Real.sq_sqrt (by positivity)
  have hrs : r = √L / √(n : ℝ) := by rw [hr, Real.sqrt_div' L hn'.le]
  set w := L * √L / √(n : ℝ) with hw
  have hw0 : 0 ≤ w := by positivity
  set c3 := (sig ^ 2 * b * L ^ 2 / (γ * √(n : ℝ))) ^ (3⁻¹ : ℝ) with hc3
  have hc30 : 0 ≤ c3 := Real.rpow_nonneg (by positivity) _
  have hc33 : c3 ^ 3 = sig ^ 2 * b * L ^ 2 / (γ * √(n : ℝ)) :=
    rpow_inv_three_pow (by positivity)
  -- the square root
  have hsbr : 0 ≤ sig * b * r := by positivity
  have hVr : √(sig ^ 2 + sig * b * r + M ^ 2 * L / n) ≤ sig + √(sig * b * r) + M * r := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : √(sig * b * r) ^ 2 = sig * b * r := Real.sq_sqrt hsbr
    have h2 : M ^ 2 * L / n = (M * r) ^ 2 := by rw [mul_pow, hr2]; ring
    rw [h2]
    have : 0 ≤ √(sig * b * r) := Real.sqrt_nonneg _
    nlinarith [mul_nonneg hsig this, mul_nonneg hsig (mul_nonneg hM hr0),
      mul_nonneg this (mul_nonneg hM hr0)]
  -- the three parts
  have p1 : sig * w ≤ c3 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hc30 ?_
    rw [hc33]
    have h1 : sig * γ ≤ b := by
      calc sig * γ ≤ sig * 1 := mul_le_mul_of_nonneg_left hγ1 hsig
        _ = sig := mul_one _
        _ ≤ b := hsigb
    have h2 : L ^ 2 * √L ≤ n := by
      have : L ^ 2 * √L ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hsL (by positivity)
      have e3 : L ^ 2 * L = L ^ 3 := by ring
      linarith
    have h3 : sig * γ * (L ^ 2 * √L) ≤ b * n :=
      mul_le_mul h1 h2 (by positivity) hb
    have hw2' : w ^ 2 = L ^ 3 / n := by
      rw [hw, div_pow, mul_pow, Real.sq_sqrt hL0.le, Real.sq_sqrt hn'.le]; ring
    calc (sig * w) ^ 3 = sig ^ 3 * w ^ 2 * w := by ring
      _ = sig ^ 2 * L ^ 2 * (sig * γ * (L ^ 2 * √L)) / (γ * √(n : ℝ) * n) := by
          rw [hw2', hw]; field_simp
      _ ≤ sig ^ 2 * L ^ 2 * (b * n) / (γ * √(n : ℝ) * n) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity))
            (by positivity)
      _ = sig ^ 2 * b * L ^ 2 / (γ * √(n : ℝ)) := by field_simp
  have p2 : √(sig * b * r) * w ≤ √(sig * b * L * √(L / n) / γ) := by
    have e : √(sig * b * r) * w = √(sig * b * r * w ^ 2) := by
      rw [Real.sqrt_mul hsbr, Real.sqrt_sq hw0]
    rw [e, ← hr]
    refine Real.sqrt_le_sqrt ?_
    have hw2 : w ^ 2 = L * (L ^ 2 / n) := by
      rw [hw, div_pow, mul_pow, Real.sq_sqrt hL0.le, Real.sq_sqrt hn'.le]; ring
    have hLn1 : L ^ 2 / n ≤ 1 := (div_le_one hn').2 hL2
    have hX : 0 ≤ sig * b * L * r := by positivity
    rw [hw2, le_div_iff₀ hγ]
    calc sig * b * r * (L * (L ^ 2 / n)) * γ = (sig * b * L * r) * ((L ^ 2 / n) * γ) := by ring
      _ ≤ (sig * b * L * r) * (1 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hLn1 hγ1 hγ.le zero_le_one) hX
      _ = sig * b * L * r := by ring
  have p3 : M * r * w ≤ M * L / √((n : ℝ) * γ) := by
    have e : M * r * w = M * L ^ 2 / n := by
      rw [hrs, hw]
      field_simp
      rw [show √L ^ 2 = L from Real.sq_sqrt hL0.le, show √(n : ℝ) ^ 2 = n from
        Real.sq_sqrt hn'.le]
      ring
    rw [e]
    have hnγ : 0 < √((n : ℝ) * γ) := Real.sqrt_pos.2 (by positivity)
    have hnγle : √((n : ℝ) * γ) ≤ √(n : ℝ) :=
      Real.sqrt_le_sqrt (mul_le_of_le_one_right hn'.le hγ1)
    rw [div_le_div_iff₀ hn' hnγ]
    have h1 : L ^ 2 * √((n : ℝ) * γ) ≤ L * n := by
      calc L ^ 2 * √((n : ℝ) * γ) ≤ L ^ 2 * √(n : ℝ) :=
            mul_le_mul_of_nonneg_left hnγle (by positivity)
        _ = L * (L * √(n : ℝ)) := by ring
        _ ≤ L * (√(n : ℝ) * √(n : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLsn hsn.le) hL0.le
        _ = L * n := by rw [hss]
    have := mul_le_mul_of_nonneg_left h1 hM
    nlinarith
  unfold efronTailGaussRate envMultRate
  have hsum := mul_le_mul_of_nonneg_right hVr hw0
  have e : (sig + √(sig * b * r) + M * r) * w = sig * w + √(sig * b * r) * w + M * r * w := by
    ring
  rw [e] at hsum
  linarith

/-- **The rate of `exists_efronSup_coupled_envelope_tailRate` is at most `2 δₙ⁽³⁾`** (p. 3637,
with `Kₙ` replaced by `L`) when `L³ ≤ n` (the condition `Kₙ³ ≤ n` of [CCK16], Theorem 2.3):
for `0 ≤ σ ≤ b`, `1 ≤ L`, `0 < γ ≤ 1`, `q > 0`, `n ≥ 1`. -/
lemma efronTailRate_le_two_mul_cckDelta3 {b sig L γ q : ℝ} {n : ℕ} (hsig : 0 ≤ sig)
    (hsigb : sig ≤ b) (hL1 : 1 ≤ L) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hq : 0 < q) (hn : 0 < n)
    (hLn : L ^ 3 ≤ n) :
    efronTailRate b sig L γ q n ≤ 2 * cckDelta3 b sig L γ q n := by
  have h1 := efronEnvRate_le_cckDelta3_add (hsig.trans hsigb) hsig
    (lt_of_lt_of_le one_pos hL1) hγ hγ1 hq hn
  have h2 := efronTailGaussRate_le (q := q) hsig hsigb hL1 hγ hγ1 hn hLn
  unfold efronEnvRate at h1
  unfold efronTailRate
  linarith

universe w

lemma efronTailRateConst_nonneg : 0 ≤ efronTailRateConst.{w} := by
  unfold efronTailRateConst
  have h1 : 0 ≤ 2 * ((3 * (subGaussianConst.{0, w} : ℝ) + 1) * √etaConst) := by positivity
  have h2 : 0 ≤ 2 * devConst * (√etaConst + 1) :=
    mul_nonneg (by linarith [devConst_nonneg]) (by positivity)
  have h3 : 0 ≤ √(23 * (gaussCompConst + 1)) := Real.sqrt_nonneg _
  linarith [one_le_steinCubeConst, two_le_efronTailConst]

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **[CCK16], Theorem 2.3, in the paper's rate form, VC-type classes with envelope in `L^q`**
(p. 3637). Under the hypotheses of `exists_efronSup_coupled_envelope_tailRate` and the
condition `L³ ≤ n` of [CCK16] (`Kₙ³ ≤ n`, with `L = rateComplexity p n A v` in place of `Kₙ`),
for every `0 < γ ≤ 1` there is a measurable `W` with `(y, W) ∼ μⁿ ⊗ Law(Z̃)` (so `W` is
independent of the data and `W =ᵈ|X₁ⁿ Z̃`) and
`P(|Z* − W| > 4ε + r₂ + C₅ δₙ⁽³⁾) ≤ (4 + K(1, q/3)) γ + 10/n + ρ₂`,
`δₙ⁽³⁾ = b L/(γ^{1+1/q} n^{1/2−1/q}) + (b σ² L²)^{1/3}/(γ^{1/3} n^{1/6})`
`  + (b σ L^{3/2})^{1/2}/(γ^{1+1/q} n^{1/4})` (`cckDelta3`), with the universal constant
`C₅ = 2 efronTailRateConst`. This is the statement
`P(|Z* − Z̃*| > C₅ (η + δₙ⁽³⁾)) ≤ C₆ (γ + n⁻¹)` of [CCK16] with: the discretization error of
the shift entering as `4ε`; the Gaussian modulus along the net entering as the input
`(r₂, ρ₂)` (bounded in [CCK16], (11), p. 3639; not formalized here); `L ≤ C Kₙ` for a
well-chosen net (not formalized); a universal `C₅` and `C₆ = max(4 + K(1, q/3), 10)`, which
depends only on `q` (in [CCK16], `C₅` depends on `q`); `q ≥ 3` (in [CCK16], `q ≥ 4`);
`A ≥ 1`, `v ≥ 0`; and the additional condition `etaConst · L ≤ n`. The Gaussian tail term
`M_Y` of Theorem 3.1 is bounded as in [CCK16] (exponential tail of the Gaussian maximum and
Lemma 6.6), and no term beyond `δₙ⁽³⁾` remains. No literature hypothesis is used. -/
theorem exists_efronSup_coupled_cckDelta3_exact [NeZero n] [NeZero p] {f : T → S → ℝ}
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
    (hnL : etaConst * rateComplexity p n A v ≤ n) (hL3 : rateComplexity p n A v ^ 3 ≤ n)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (efronSpace μ n).real {ω | 4 * ε + r₂
          + 2 * efronTailRateConst.{w} * cckDelta3 b sig (rateComplexity p n A v) γ q n
          < |efronSupMap c f ω.1 - W ω|}
        ≤ (4 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ + 10 / n + ρ₂ := by
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_efronSup_coupled_envelope_tailRate hfm hFm hF0 hfF hF2
    hq hb hFq hmq hsig hsigb hf2 hf3 hf4i hf4 hA hv hVC hc B hB hGm hGlaw hZ hD' hr₂ hρ₂ hnet
    hnL hγ hγ1
  refine ⟨W, hW, hlaw, le_trans (measureReal_mono ?_) hbad⟩
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  have hle := efronTailRate_le_two_mul_cckDelta3 (n := n) hsig hsigb
    (one_le_rateComplexity (zero_le_one.trans hA) hv) hγ hγ1 (by linarith : 0 < q)
    (Nat.pos_of_ne_zero (NeZero.ne n)) hL3
  have := mul_le_mul_of_nonneg_left hle efronTailRateConst_nonneg.{w}
  linarith

end PaperFormExact

/-! ### A vanishing-radius example with an unbounded envelope -/

section ExampleExact

open CCKBootstrapRateExample

private lemma memLp_id_two_gauss : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) :=
  memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)

private lemma integrable_abs_rpow_eight_gauss :
    Integrable (fun x : ℝ => |(|x|)| ^ (8 : ℝ)) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 8 (by norm_num)).integrable_norm_rpow'
  simpa [Real.norm_eq_abs] using h

/-- `(737 + 6 log n)/n^a → 0` for every `a > 0`. -/
private lemma tendsto_log_div_rpow_nat {a : ℝ} (ha : 0 < a) :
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
private lemma tendsto_rateComplexity_div_rpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 / (n : ℝ) ^ a) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_log_div_rpow_nat ha) ?_ ?_
  · filter_upwards with n
    have := one_le_rateComplexity (p := ⌈√(n : ℝ)⌉₊) (n := n) (by norm_num : (0 : ℝ) ≤ 6)
      (zero_le_one : (0 : ℝ) ≤ 1)
    positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right (rateComplexity_example_le hn)
      (Real.rpow_pos_of_pos hn' a).le

/-- For every large `n`, `etaConst · Lₙ ≤ n` and `Lₙ³ ≤ n`, `Lₙ = rateComplexity ⌈√n⌉ n 6 1`. -/
private lemma exists_nat_rateCondition_cube :
    ∃ N : ℕ, ∀ n, N ≤ n → 0 < n ∧ etaConst * rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 ≤ n ∧
      rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 ^ 3 ≤ n := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_rateCondition_example
  have h := (tendsto_order.1 (tendsto_rateComplexity_div_rpow (a := 1 / 3) (by norm_num))).2 1
    one_pos
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 h
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  obtain ⟨hn0, hnL⟩ := hN₁ n (le_of_max_le_left hn)
  refine ⟨hn0, hnL, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h3 := hN₂ n (le_of_max_le_right hn)
  have hpos : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn' _
  rw [div_lt_one hpos] at h3
  have hL0 : 0 ≤ rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 := le_trans zero_le_one
    (one_le_rateComplexity (by norm_num : (0 : ℝ) ≤ 6) zero_le_one)
  calc rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 ^ 3 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hL0 h3.le 3
    _ = n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num

/-- **Non-vacuity of `exists_efronSup_coupled_cckDelta3_exact`, with an unbounded envelope and
`σ < b`**. Data i.i.d. standard Gaussian on `ℝ`; the infinite class `f_k(x) = θ_k x`,
`θ_k = 1/(k + 1)`, with the unbounded envelope `F = |x|`, VC type with constants `(6, 1)`;
`q = 8`, `σ = 1` and `b = gaussRateBound ≥ 2` (so `P f_k² ≤ 1`, `P|f_k|³ ≤ b`, `P f_k⁴ ≤ b²`);
the Gaussian process is `G_k = θ_k ξ`, `ξ ∼ N(0, 1)`, with `Z̃ = max(ξ, 0)`; the net
`{0, …, ⌈√n⌉ − 1}` and the Gaussian modulus bound `(n^{-1/4}, n^{-1/2})` are those of
`CCKEnvelopeEfronRates.exists_efronSup_coupled_envelope_rate_example`. For every `0 < γ ≤ 1`
and every large `n` (so that `etaConst · Lₙ ≤ n` and `Lₙ³ ≤ n`) there is `W ∼ max(ξ, 0)`,
independent of the data, with
`P(|Z* − W| > n^{-1/4} + 2 efronTailRateConst · δₙ⁽³⁾) ≤ (4 + K(1, 8/3)) γ + 10/n + n^{-1/2}`,
`δₙ⁽³⁾ = cckDelta3 b 1 Lₙ γ 8 n`, `Lₙ = rateComplexity ⌈√n⌉ n 6 1`. The radius tends to `0`
(`tendsto_cckDelta3_exact_example`). -/
theorem exists_efronSup_coupled_cckDelta3_exact_example {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ W : ((Fin n → ℝ) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace (gaussianReal 0 1) n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
            ((gaussPi (Fin 1)).map fun ω' => max (ω' 0) 0) ∧
      (efronSpace (gaussianReal 0 1) n).real {ω | (√(√(n : ℝ)))⁻¹
          + 2 * efronTailRateConst.{0} * cckDelta3 gaussRateBound 1
              (rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1) γ 8 n
          < |efronSupMap (fun _ : ℕ => (0 : ℝ)) gaussRateClass ω.1 - W ω|}
        ≤ (4 + CCKNonnegSums.nonnegDevConst 1 (8 / 3)) * γ + 10 / n + (√(n : ℝ))⁻¹ := by
  obtain ⟨N, hN⟩ := exists_nat_rateCondition_cube
  refine ⟨N, fun n hNn => ?_⟩
  obtain ⟨hn, hnL, hL3⟩ := hN n hNn
  have : NeZero ⌈√(n : ℝ)⌉₊ := ⟨(ceil_sqrt_pos hn).ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hb : 1 ≤ gaussRateBound := one_le_two.trans two_le_gaussRateBound
  have hL2 : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 1) := memLp_id_two_gauss.abs
  have hmq : ∫ x, |(|x|)| ^ (8 : ℝ) ∂gaussianReal 0 1 ≤ gaussRateBound ^ (8 : ℝ) :=
    integral_abs_rpow_eight_le_gaussRateBound.trans
      (Real.self_le_rpow_of_one_le hb (by norm_num))
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_efronSup_coupled_cckDelta3_exact
    (μ := gaussianReal 0 1) (Q := gaussPi (Fin 1)) (κ := Fin 1) (p := ⌈√(n : ℝ)⌉₊)
    (f := gaussRateClass) measurable_gaussRateClass (F := fun x => |x|)
    continuous_abs.measurable (fun x => abs_nonneg x) abs_gaussRateClass_le hL2
    (q := 8) (by norm_num) (by linarith : (0 : ℝ) < gaussRateBound)
    integrable_abs_rpow_eight_gauss hmq zero_le_one hb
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
    (gaussRateClass_net hn) hnL hL3 hγ hγ1
  refine ⟨W, hW, by rw [hlaw, map_rateGaussSup], ?_⟩
  simpa only [mul_zero, zero_add] using hbad

/-- **The radius of `exists_efronSup_coupled_cckDelta3_exact_example` tends to `0`**: for fixed
`γ > 0`, `n^{-1/4} + 2 efronTailRateConst · cckDelta3 b 1 Lₙ γ 8 n → 0` as `n → ∞`, since each
term of `δₙ⁽³⁾` is at most a constant times `Lₙ/n^a` with `a ∈ {3/8, 1/6, 1/4}`. For fixed `γ`
this gives only `limsup_n P(|Z* − W| > ε') ≤ (4 + K) γ` for every `ε' > 0`. -/
theorem tendsto_cckDelta3_exact_example {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => (√(√(n : ℝ)))⁻¹ + 2 * efronTailRateConst.{0} * cckDelta3 gaussRateBound
      1 (rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1) γ 8 n) atTop (𝓝 0) := by
  set b := gaussRateBound with hbdef
  have hb : 0 < b := lt_of_lt_of_le two_pos two_le_gaussRateBound
  have hinv : Tendsto (fun n : ℕ => (√(√(n : ℝ)))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  set L : ℕ → ℝ := fun n => rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 with hLdef
  have hL1 : ∀ n, 1 ≤ L n := fun n =>
    one_le_rateComplexity (by norm_num : (0 : ℝ) ≤ 6) zero_le_one
  have hd : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ => L n / (n : ℝ) ^ a) atTop (𝓝 0) :=
    fun a ha => tendsto_rateComplexity_div_rpow ha
  clear_value L
  set g := γ ^ (1 + 1 / 8 : ℝ) with hg
  have hg0 : 0 < g := Real.rpow_pos_of_pos hγ _
  have hg3 : 0 < γ ^ (3⁻¹ : ℝ) := Real.rpow_pos_of_pos hγ _
  -- the bound by three terms `Lₙ/n^a`
  have hbound : ∀ n : ℕ, 0 < n → cckDelta3 b 1 (L n) γ 8 n
      ≤ b / g * (L n / (n : ℝ) ^ (3 / 8 : ℝ))
        + b ^ (3⁻¹ : ℝ) / γ ^ (3⁻¹ : ℝ) * (L n / (n : ℝ) ^ (6⁻¹ : ℝ))
        + √b / g * (L n / (n : ℝ) ^ (1 / 4 : ℝ)) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hL := hL1 n
    have hL0 : 0 ≤ L n := by linarith
    unfold cckDelta3
    rw [← hg]
    have hn1 : (0 : ℝ) < (n : ℝ) ^ (6⁻¹ : ℝ) := Real.rpow_pos_of_pos hn' _
    have hn4 : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn' _
    refine add_le_add (add_le_add (le_of_eq ?_) ?_) ?_
    · rw [show (1 / 2 - 1 / 8 : ℝ) = 3 / 8 by norm_num]
      field_simp
    · -- `(b L²)^{1/3} ≤ (b L³)^{1/3} = b^{1/3} L`
      have h1 : (b * 1 ^ 2 * L n ^ 2) ^ (3⁻¹ : ℝ) ≤ b ^ (3⁻¹ : ℝ) * L n := by
        have hle : b * 1 ^ 2 * L n ^ 2 ≤ b * L n ^ 3 := by
          have : L n ^ 2 ≤ L n ^ 3 := pow_le_pow_right₀ hL (by norm_num)
          nlinarith
        refine (Real.rpow_le_rpow (by positivity) hle (by norm_num)).trans (le_of_eq ?_)
        rw [Real.mul_rpow hb.le (by positivity)]
        congr 1
        have := Real.pow_rpow_inv_natCast hL0 (n := 3) (by norm_num)
        simpa using this
      calc (b * 1 ^ 2 * L n ^ 2) ^ (3⁻¹ : ℝ) / (γ ^ (3⁻¹ : ℝ) * (n : ℝ) ^ (6⁻¹ : ℝ))
          ≤ b ^ (3⁻¹ : ℝ) * L n / (γ ^ (3⁻¹ : ℝ) * (n : ℝ) ^ (6⁻¹ : ℝ)) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = _ := by field_simp
    · -- `√(b L^{3/2}) ≤ √(b L²) = √b L`
      have h1 : √(b * 1 * L n ^ (3 / 2 : ℝ)) ≤ √b * L n := by
        have hle : L n ^ (3 / 2 : ℝ) ≤ L n ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
        rw [Real.rpow_two] at hle
        calc √(b * 1 * L n ^ (3 / 2 : ℝ)) ≤ √(b * L n ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = √b * L n := by rw [Real.sqrt_mul hb.le, Real.sqrt_sq hL0]
      calc √(b * 1 * L n ^ (3 / 2 : ℝ)) / (g * (n : ℝ) ^ (1 / 4 : ℝ))
          ≤ √b * L n / (g * (n : ℝ) ^ (1 / 4 : ℝ)) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = _ := by field_simp
  have hlim : Tendsto (fun n : ℕ => b / g * (L n / (n : ℝ) ^ (3 / 8 : ℝ))
      + b ^ (3⁻¹ : ℝ) / γ ^ (3⁻¹ : ℝ) * (L n / (n : ℝ) ^ (6⁻¹ : ℝ))
      + √b / g * (L n / (n : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
    have h := (((hd (3 / 8) (by norm_num)).const_mul (b / g)).add
      ((hd (6⁻¹) (by norm_num)).const_mul (b ^ (3⁻¹ : ℝ) / γ ^ (3⁻¹ : ℝ)))).add
      ((hd (1 / 4) (by norm_num)).const_mul (√b / g))
    simpa only [mul_zero, add_zero] using h
  have hD : Tendsto (fun n : ℕ => cckDelta3 b 1 (L n) γ 8 n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hL0 : 0 ≤ L n := le_trans zero_le_one (hL1 n)
      unfold cckDelta3
      positivity
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact hbound n hn
  have h := hinv.add (hD.const_mul (2 * efronTailRateConst.{0}))
  rw [hLdef] at h
  simpa only [mul_zero, add_zero] using h

end ExampleExact

end CCKEnvelopeEfronExact
end EmpiricalProcess
