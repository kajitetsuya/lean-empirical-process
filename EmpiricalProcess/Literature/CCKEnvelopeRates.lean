/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKBootstrapRateExample
import EmpiricalProcess.Literature.CCKEnvelopeBootstrap
import EmpiricalProcess.Maximal.MixedEntropy

/-!
# The variance-sensitive rate of the multiplier bootstrap coupling for envelopes in `L^q`

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: assumptions (A)–(C) (p. 3635); the complexity
  `Kₙ` (p. 3636); Theorems 2.2 and 2.3 with the rates `δₙ⁽²⁾`, `δₙ⁽³⁾` (p. 3637); Theorem 3.2
  (p. 3638); Steps 1–2 of the proof of Theorem 2.1 with (11) (pp. 3639–3640); Lemma 4.2 and
  the proof of Theorem 2.2 with (15)–(21) and Steps 1–4 (pp. 3641–3643); (29) (p. 3645).

## Main results

Data `y = (y₁, …, yₙ)` i.i.d. `μ`; a countable class `{f_t}` with `|f_t| ≤ F`, VC type with
envelope `F` and constants `(A, v)`; the moment conditions of [CCK16], assumption (C), for
`k = 2, 4`: `P|F|^q ≤ b^q`, `P f_t² ≤ σ²`, `P f_t⁴ ≤ σ² b²`, `0 ≤ σ ≤ b`, `q ≥ 2`. Write
`L = rateComplexity p n A v` (the analogue of `Kₙ` for a net of size `p`) and
`M = b (n/γ)^{1/q}` (`envLevel`). This supplied-net module takes the net and
its size as inputs. Population and sigma-scale nets are constructed in
`CCKPopulationNet` and `CCKSigmaCoupling`, with their stated radius/cardinality
bounds. Native minimal-shift-count consumers and original or broader numerical
admissibility are provided by `CCKMinimalShiftCoupling` and
`CCKMultiplierAdmissibility`.

1. **Bernstein's inequality for the covariance of the net**
   (`measureReal_exists_covariance_error_gt_le_bernstein`): for a class bounded by `M` with
   `P g_t² ≤ σ²` and `P (g_s g_t)² ≤ ν²`, the covariance error of the net exceeds
   `u₁ + (2σ + u₂) u₂` with probability at most `2p² e^{−y₁} + 2p e^{−y₂}`, where
   `u₁ ≍ ν √(y₁/n) + M² y₁/n` and `u₂ ≍ σ √(y₂/n) + M y₂/n`.
2. **The data event with a general covariance level**
   (`measureReal_multiplierSup_fails_le_of_envelope_cov`).
3. **The covariance error of truncation** (`envelopeCovBias_le_level`): `β_M ≤ 5 M² γ/n`.
4. **[CCK16], Theorem 2.2, with a variance-sensitive rate**
   (`exists_multiplierSup_coupled_envelope_rate`): if `etaConst · L ≤ n` and `0 < γ ≤ 1`, there
   is `W`, independent of the data, with the law of `Z̃ = sup_t (c t + G t)` and
   `P(|Zᵉ − W| > 2ε + r₂ + envMultRateConst · envMultRate b σ L γ q n) ≤ 2γ + 4/n + ρ₂`,
   `envMultRate b σ L γ q n = M L/√(nγ) + √(σ b L √(L/n)/γ)`
   `  = b L/(γ^{1/2+1/q} n^{1/2−1/q}) + (b σ L^{3/2})^{1/2}/(γ^{1/2} n^{1/4})`.
5. **The paper's form** (`envMultRate_le_cckDelta2`, `exists_multiplierSup_coupled_cckDelta2`):
   `envMultRate ≤ δₙ⁽²⁾ = b L/(γ^{1+1/q} n^{1/2−1/q}) + (b σ L^{3/2})^{1/2}/(γ^{1+1/q} n^{1/4})`
   (`cckDelta2`) for `0 < γ ≤ 1`, so `P(|Zᵉ − W| > 2ε + r₂ + C₃ δₙ⁽²⁾) ≤ 2γ + 4/n + ρ₂`.
6. **A vanishing-radius example** (`exists_multiplierSup_coupled_envelope_rate_example`,
   `tendsto_envMultRate_example`): standard Gaussian data, the infinite class
   `f_k(x) = x/(k + 1)` with the unbounded envelope `|x|`, `q = 8`, `σ = 1 < 2 ≤ b`; the target
   law is that of `max(ξ, 0)`, `ξ ∼ N(0, 1)`, and the radius
   `n^{-1/4} + envMultRateConst · envMultRate b 1 Lₙ γ 8 n` tends to `0` as `n → ∞`.

The constant `envMultRateConst` is universal: an explicit expression in the library's constants
`subGaussianConst` (Dudley's bound) and `gaussCompConst` (the Gaussian comparison, [CCK16],
Theorem 3.2), and in `etaConst` of `CCKBootstrapRates`, whose values are not computed.

## Method and relation to [CCK16]

The free-parameter theorems of `CCKEnvelopeBootstrap` truncate the class at the level `M` on
the event `max_i F(yᵢ) ≤ M` (the form of [CCK16], (29)), which has probability at least
`1 − n b^q/M^q = 1 − γ`, and apply the bounded-class tools to the truncated class. There the
covariance error of the net is bounded by Hoeffding's inequality, at the level `M² √(L/n)`,
which is not variance sensitive and carries the factor `M² = b² (n/γ)^{2/q}`. Here the
covariance event is left open (item 2) and bounded by Bernstein's inequality (item 1), with
`ν = σ b` from `P f_s² f_t² ≤ (P f_s⁴ + P f_t⁴)/2 ≤ σ² b²` (the role of `σ̃² ≤ b² σ²` in
[CCK16], (17)) and the mean error weighted by `σ ≥ |P f_t|` instead of `M`. The resulting
covariance error is `≲ σ b √(L/n) + M² L/n`, the two terms of [CCK16]'s bound on `Δ` in Step 3
of the proof of Theorem 2.2 with `Kₙ = L` (there with `γ^{-2/q}` in both terms; here the first
term has no power of `1/γ`). The comparison of the library (`CCKBootstrap`, `C ℓ Δ/δ²`, which
implies the printed `C δ^{-1} √(Δ log p)` of [CCK16], Theorem 3.2) then gives the level
`δ ≍ √(L Δ/γ)`, and the multiplier modulus of the truncated class gives `M L/√n`. Compared
with `δₙ⁽²⁾`, the error has the same powers of `b`, `σ`, `L`, `n` and the smaller powers
`γ^{-1/2−1/q}`, `γ^{-1/2}` of `1/γ`.

## Deviations and what is not formalized

* The class is countable (in place of assumption (A)), the data space is standard Borel, and
  the net (of `L₂(μ)` radius `b n^{-1/2}`; [CCK16] use radius `σ n^{-1/2}`, Step 1 of the proof
  of Theorem 2.1), the Gaussian process with the net law and the bound `(r₂, ρ₂)` on its
  modulus along the net ([CCK16], (11): `C σ √(Kₙ/n)` with probability `2n⁻¹`; with the
  coarser radius `b n^{-1/2}` the analogue of (11) is `C b √(L/n)`, still at most the first
  term of `δₙ⁽²⁾`) are inputs.
* `L` uses the size `p` of the net in place of `log N_B(η)` and the covering numbers in `Kₙ`;
  for a net as above (`log p ≤ log 2 + log N_B(η) + v log (4A√n)`, `A ≥ e`, `v ≥ 1`),
  `L ≤ C Kₙ` (not formalized).
* `q ≥ 2` (in [CCK16], `q ≥ 4`); the moment condition for `k = 3` is not used; `A ≥ 1`,
  `v ≥ 0` (in [CCK16], `A ≥ e`, `v ≥ 1`); the integrability of `f_t⁴` is a hypothesis.
* [CCK16], Theorem 2.3 (empirical bootstrap), is not given in rate form here. The
  free-parameter theorem `CCKEnvelopeBootstrap.exists_efronSup_coupled_of_envelope` bounds the
  data events (25)–(28) of the truncated class through its constant envelope (the third-moment
  terms are `(2M)³`), so choosing its parameters as in
  `CCKBootstrapRates.exists_efronSup_coupled_rate` gives terms of order
  `M (L²/(γ √n))^{1/3}` and `M (L⁵/(γ n))^{1/4}`, which are not variance sensitive and exceed
  the terms `(b σ² Kₙ²)^{1/3}/(γ^{1/3} n^{1/6})` and `(b σ Kₙ^{3/2})^{1/2}/(γ^{1+1/q} n^{1/4})`
  of `δₙ⁽³⁾` by factors of order `n^{1/q}`. A variance-sensitive `δₙ⁽³⁾` needs
  the third-moment event (28) in the form of [CCK16] (through Lemmas 6.4–6.5, proved in
  `CCKNonnegSums`) inside the empirical bootstrap coupling; this is done, with one additional
  term (`efronGaussRate`), in `EmpiricalProcess.Literature.CCKEnvelopeEfronRates`.
-/

namespace EmpiricalProcess
namespace CCKEnvelopeRates

open MeasureTheory ProbabilityTheory Real Set Metric Filter Topology GaussianComparison
  GaussianApprox SupremumGaussianApprox CCKCoupling CCKModuli CCKConcentration CCKBootstrap
  CCKBootstrapModulus StrassenCoupling CCKConditionalStrassen CCKMultiplierCoupling CCKDataEvents
  CCKUnboundedEnvelope CCKEnvelopeBootstrap CCKBootstrapRates
open scoped ENNReal NNReal Matrix unitInterval

/-! ### Bernstein's inequality for the covariance of the net -/

section Bernstein

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {n : ℕ}

/-- `|P g| ≤ σ` when `P g² ≤ σ²` (probability measure). -/
private lemma abs_integral_le_of_integral_sq_le {g : S → ℝ} (hg : MemLp g 2 μ) {sig : ℝ}
    (hsig : 0 ≤ sig) (h : ∫ x, g x ^ 2 ∂μ ≤ sig ^ 2) : |∫ x, g x ∂μ| ≤ sig := by
  have h2 := eLpNorm_two_le_ofReal_of_integral_sq_le hg hsig h
  have h1 : ENNReal.ofReal |∫ x, g x ∂μ| ≤ eLpNorm g 1 μ := by
    rw [← Real.enorm_eq_ofReal_abs, eLpNorm_one_eq_lintegral_enorm]
    all_goals first | exact enorm_integral_le_lintegral_enorm _ | exact hg.aestronglyMeasurable
  have h12 : eLpNorm g 1 μ ≤ eLpNorm g 2 μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  exact (ENNReal.ofReal_le_ofReal_iff hsig).1 (h1.trans (h12.trans h2))

/-- **Bernstein's inequality for an empirical mean** on the canonical product space: for a
measurable `h` with `|h| ≤ c` and `P h² ≤ ν²`, `n ≥ 1` and `y > 0`,
`Pⁿ(|Pₙ h − P h| > (2ν √y + 2c y/√n)/√n) ≤ 2 e^{−y}` (a restatement of the library's
`measure_mixedTail_empProc_le`). -/
private lemma measureReal_abs_empMean_sub_gt_le_bernstein {h : S → ℝ} (hh : Measurable h)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ x, |h x| ≤ c) {ν : ℝ} (hν : 0 ≤ ν) (h2 : ∫ x, h x ^ 2 ∂μ ≤ ν ^ 2)
    (hn : 0 < n) {y : ℝ} (hy : 0 < y) :
    (Measure.pi fun _ : Fin n => μ).real
        {z | (2 * ν * √y + 2 * c / √(n : ℝ) * y) / √(n : ℝ)
          < |(n : ℝ)⁻¹ * ∑ i, h (z i) - ∫ x, h x ∂μ|}
      ≤ 2 * Real.exp (-y) := by
  have hmem : MemLp h 2 μ := MemLp.of_bound hh.aestronglyMeasurable c
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hL : (eLpNorm h 2 μ).toReal ≤ ν :=
    ENNReal.toReal_le_of_le_ofReal hν (eLpNorm_two_le_ofReal_of_integral_sq_le hmem hν h2)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hsub : {z : Fin n → S | (2 * ν * √y + 2 * c / √(n : ℝ) * y) / √(n : ℝ)
          < |(n : ℝ)⁻¹ * ∑ i, h (z i) - ∫ x, h x ∂μ|}
      ⊆ {z | 2 * (eLpNorm h 2 μ).toReal * √y + 2 * c / √(n : ℝ) * y < |empProc μ h z|} := by
    intro z hz
    simp only [mem_ofPred_eq] at hz ⊢
    have he : empProc μ h z = √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, h (z i) - ∫ x, h x ∂μ) := by
      unfold empProc
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      set s := √(n : ℝ) with hs
      have hss : s * s = n := Real.mul_self_sqrt hn'.le
      rw [← hss]
      field_simp
    rw [he, abs_mul, abs_of_pos hsn]
    rw [div_lt_iff₀ hsn] at hz
    have : 2 * (eLpNorm h 2 μ).toReal * √y ≤ 2 * ν * √y := by
      have := Real.sqrt_nonneg y
      nlinarith
    nlinarith
  calc (Measure.pi fun _ : Fin n => μ).real _
      ≤ (Measure.pi fun _ : Fin n => μ).real
          {z | 2 * (eLpNorm h 2 μ).toReal * √y + 2 * c / √(n : ℝ) * y < |empProc μ h z|} :=
        measureReal_mono hsub
    _ ≤ 2 * Real.exp (-y) := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity)
          (measure_mixedTail_empProc_le μ hn hh hc hb hy)

/-- **Variance-sensitive bound on the covariance error of the net** (the role of (16)–(18) of
[CCK16], proof of Theorem 2.2, pp. 3642–3643, through Bernstein's inequality in place of
[CCK16]'s Lemmas 6.1–6.2). For a class with `|g_t| ≤ M`, `P g_t² ≤ σ²` and
`P (g_t g_{t'})² ≤ ν²`, i.i.d. data, a net `τ : Fin p → T`, `y₁, y₂ > 0` and levels
`u₁ ≥ (2ν √y₁ + 2M² y₁/√n)/√n`, `u₂ ≥ (2σ √y₂ + 2M y₂/√n)/√n`,
`Pⁿ(∃ j k, |Σ̂ⱼₖ − Σⱼₖ| > u₁ + (2σ + u₂) u₂) ≤ p² · 2e^{−y₁} + p · 2e^{−y₂}`, where
`Σⱼₖ = P(g_{τj} g_{τk}) − P g_{τj} P g_{τk}` and `Σ̂` is the empirical covariance of the net.
Compared with Hoeffding's inequality (`CCKBootstrap.measureReal_exists_covariance_error_gt_le`,
error `u₁ + 2M u₂` with `u₁ ≍ M² √(y/n)`), the leading terms are `ν √(y/n)` and `σ² √(y/n)`. -/
theorem measureReal_exists_covariance_error_gt_le_bernstein {T : Type*} {p : ℕ}
    {g : T → S → ℝ} (hgm : ∀ t, Measurable (g t)) {M : ℝ} (hM : 0 ≤ M)
    (hgb : ∀ t x, |g t x| ≤ M) {sig ν : ℝ} (hsig : 0 ≤ sig) (hν : 0 ≤ ν)
    (hg2 : ∀ t, ∫ x, g t x ^ 2 ∂μ ≤ sig ^ 2)
    (hgg : ∀ t t', ∫ x, (g t x * g t' x) ^ 2 ∂μ ≤ ν ^ 2)
    (τ : Fin p → T) (hn : 0 < n) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) {u₁ u₂ : ℝ}
    (hu₁ : (2 * ν * √y₁ + 2 * M ^ 2 / √(n : ℝ) * y₁) / √(n : ℝ) ≤ u₁)
    (hu₂ : (2 * sig * √y₂ + 2 * M / √(n : ℝ) * y₂) / √(n : ℝ) ≤ u₂) :
    (Measure.pi fun _ : Fin n => μ).real {z | ∃ j k, u₁ + (2 * sig + u₂) * u₂ <
        |(n : ℝ)⁻¹ * ∑ i, multiplierNetData z g τ i j * multiplierNetData z g τ i k
          - (∫ x, g (τ j) x * g (τ k) x ∂μ - (∫ x, g (τ j) x ∂μ) * ∫ x, g (τ k) x ∂μ)|}
      ≤ (p : ℝ) ^ 2 * (2 * Real.exp (-y₁)) + p * (2 * Real.exp (-y₂)) := by
  set Pn := Measure.pi fun _ : Fin n => μ
  have hu₂0 : 0 ≤ u₂ := le_trans (by positivity) hu₂
  set E₁ : Fin p × Fin p → Set (Fin n → S) := fun jk => {z |
    (2 * ν * √y₁ + 2 * M ^ 2 / √(n : ℝ) * y₁) / √(n : ℝ) <
    |(n : ℝ)⁻¹ * ∑ i, (fun x => g (τ jk.1) x * g (τ jk.2) x) (z i)
      - ∫ x, (fun x => g (τ jk.1) x * g (τ jk.2) x) x ∂μ|}
  set E₂ : Fin p → Set (Fin n → S) := fun j => {z |
    (2 * sig * √y₂ + 2 * M / √(n : ℝ) * y₂) / √(n : ℝ) <
    |(n : ℝ)⁻¹ * ∑ i, g (τ j) (z i) - ∫ x, g (τ j) x ∂μ|}
  have hint_le : ∀ j : Fin p, |∫ x, g (τ j) x ∂μ| ≤ sig := fun j =>
    abs_integral_le_of_integral_sq_le (MemLp.of_bound (hgm _).aestronglyMeasurable M
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hgb _ x)) hsig (hg2 _)
  have hsub : {z | ∃ j k, u₁ + (2 * sig + u₂) * u₂ <
        |(n : ℝ)⁻¹ * ∑ i, multiplierNetData z g τ i j * multiplierNetData z g τ i k
          - (∫ x, g (τ j) x * g (τ k) x ∂μ - (∫ x, g (τ j) x ∂μ) * ∫ x, g (τ k) x ∂μ)|}
      ⊆ (⋃ jk, E₁ jk) ∪ ⋃ j, E₂ j := by
    intro z ⟨j, k, hz⟩
    by_contra hnot
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨h1, h2⟩ := hnot
    have a1 : |(n : ℝ)⁻¹ * ∑ i, g (τ j) (z i) * g (τ k) (z i)
        - ∫ x, g (τ j) x * g (τ k) x ∂μ| ≤ u₁ := (not_lt.1 (h1 (j, k))).trans hu₁
    have a2 : |(n : ℝ)⁻¹ * ∑ i, g (τ j) (z i) - ∫ x, g (τ j) x ∂μ| ≤ u₂ :=
      (not_lt.1 (h2 j)).trans hu₂
    have a3 : |(n : ℝ)⁻¹ * ∑ i, g (τ k) (z i) - ∫ x, g (τ k) x ∂μ| ≤ u₂ :=
      (not_lt.1 (h2 k)).trans hu₂
    have hcov := inv_mul_sum_sub_mul_sub hn (fun i => g (τ j) (z i)) (fun i => g (τ k) (z i))
    simp only [multiplierNetData] at hz
    rw [hcov] at hz
    set aj := (n : ℝ)⁻¹ * ∑ i, g (τ j) (z i)
    set ak := (n : ℝ)⁻¹ * ∑ i, g (τ k) (z i)
    set Aj := ∫ x, g (τ j) x ∂μ
    set Ak := ∫ x, g (τ k) x ∂μ
    have e : (n : ℝ)⁻¹ * ∑ i, g (τ j) (z i) * g (τ k) (z i) - aj * ak
        - (∫ x, g (τ j) x * g (τ k) x ∂μ - Aj * Ak)
        = ((n : ℝ)⁻¹ * ∑ i, g (τ j) (z i) * g (τ k) (z i) - ∫ x, g (τ j) x * g (τ k) x ∂μ)
          - (aj * (ak - Ak) + Ak * (aj - Aj)) := by ring
    rw [e] at hz
    have haj : |aj| ≤ sig + u₂ := by
      have : |aj| ≤ |Aj| + |aj - Aj| := by
        have := abs_add_le Aj (aj - Aj)
        rwa [add_sub_cancel] at this
      linarith [hint_le j]
    have b1 : |aj * (ak - Ak)| ≤ (sig + u₂) * u₂ := by
      rw [abs_mul]; exact mul_le_mul haj a3 (abs_nonneg _) (by linarith)
    have b2 : |Ak * (aj - Aj)| ≤ sig * u₂ := by
      rw [abs_mul]; exact mul_le_mul (hint_le k) a2 (abs_nonneg _) hsig
    have := (abs_sub _ _).trans (add_le_add a1 ((abs_add_le _ _).trans (add_le_add b1 b2)))
    nlinarith
  have hE₁ : ∀ jk, Pn.real (E₁ jk) ≤ 2 * Real.exp (-y₁) := fun jk =>
    measureReal_abs_empMean_sub_gt_le_bernstein (h := fun x => g (τ jk.1) x * g (τ jk.2) x)
      ((hgm _).mul (hgm _)) (sq_nonneg M)
      (fun x => by
        show |g (τ jk.1) x * g (τ jk.2) x| ≤ M ^ 2
        rw [abs_mul, sq]
        exact mul_le_mul (hgb _ x) (hgb _ x) (abs_nonneg _) hM) hν (hgg _ _) hn hy₁
  have hE₂ : ∀ j, Pn.real (E₂ j) ≤ 2 * Real.exp (-y₂) := fun j =>
    measureReal_abs_empMean_sub_gt_le_bernstein (hgm _) hM (hgb _) hsig (hg2 _) hn hy₂
  calc Pn.real _ ≤ Pn.real ((⋃ jk, E₁ jk) ∪ ⋃ j, E₂ j) := measureReal_mono hsub
    _ ≤ Pn.real (⋃ jk, E₁ jk) + Pn.real (⋃ j, E₂ j) := measureReal_union_le _ _
    _ ≤ ∑ jk, Pn.real (E₁ jk) + ∑ j, Pn.real (E₂ j) :=
        add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _jk : Fin p × Fin p, 2 * Real.exp (-y₁) + ∑ _j : Fin p, 2 * Real.exp (-y₂) :=
        add_le_add (Finset.sum_le_sum fun jk _ => hE₁ jk) (Finset.sum_le_sum fun j _ => hE₂ j)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

end Bernstein

/-! ### The data event of Theorem 2.2 with a general covariance level -/

section MultiplierFails

universe w

variable {S : Type*} [MeasurableSpace S] {T : Type w} [Countable T] {n p : ℕ}
  {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The data event of [CCK16], Theorem 2.2, for envelopes in `L²`, with a general covariance
level** (a variant of `CCKEnvelopeBootstrap.measureReal_multiplierSup_fails_le_of_envelope`).
Under the hypotheses of that theorem, for every level `Δ₁`, the data on which
`∀ Y, P_e(Zᵉ ∈ Y) ≤ Q(Z̃ ∈ Y^r) + C ℓ (Δ₁ + β_M)/δ² + exp(−x²/(2η²)) + ρ₂`,
`r = 2ε + K₀ η (√(log (1 + A^v)) + √(v log (M/η)) + 2√v) + x + r₂ + δ`, fails have
`μⁿ`-outer probability at most
`μⁿ(max_i F(yᵢ) > M) + μⁿ(∃ j k, |Σ̂ⱼₖ − Σⱼₖ| > Δ₁) + e^{−s}`,
where `Σ̂` and `Σ` are the empirical and population covariances of the net of the truncated
class `f_t 1{F ≤ M}` (`envelopeTruncFamily`). The covariance event is left as it stands, so
that any concentration inequality can be applied to it (Hoeffding's inequality in
`CCKEnvelopeBootstrap`, Bernstein's inequality in
`measureReal_exists_covariance_error_gt_le_bernstein`). -/
theorem measureReal_multiplierSup_fails_le_of_envelope_cov [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ)
    {A v : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {M : ℝ} (hM : 0 < M)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (M * η₀))
    {s : ℝ} (hs : 0 ≤ s) {η : ℝ} (hη : 0 < η) (hηM : η ≤ M)
    (hηs : M ^ 2 * (η₀ ^ 2 + 4 * (√(n : ℝ))⁻¹ * vcModulusDeviation (2 * A) v η₀ 1 n s)
      ≤ η ^ 2)
    {x : ℝ} (hx : 0 ≤ x) (hn : 0 < n) (Δ₁ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => μ).real {y | ¬ ∀ Y : Set ℝ,
        (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ Y}
          ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε
              + ((subGaussianConst.{0, w} : ℝ)
                * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / η)) + 2 * √v)) + x)
              + r₂ + δ) Y}
            + (gaussCompConst * max 1 (Real.log p) * (Δ₁ + envelopeCovBias μ F M)
                / δ ^ 2 + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂)}
      ≤ (Measure.pi fun _ : Fin n => μ).real {y | ∃ i, M < F (y i)}
        + (Measure.pi fun _ : Fin n => μ).real {y | ∃ j k, Δ₁ <
            |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y (envelopeTruncFamily F M f) τ i j
                * multiplierNetData y (envelopeTruncFamily F M f) τ i k
              - (∫ x, envelopeTruncFamily F M f (τ j) x * envelopeTruncFamily F M f (τ k) x ∂μ
                - (∫ x, envelopeTruncFamily F M f (τ j) x ∂μ)
                  * ∫ x, envelopeTruncFamily F M f (τ k) x ∂μ)|}
        + Real.exp (-s) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have : Nonempty T := ⟨τ 0⟩
  have hgm : ∀ t, Measurable (envelopeTruncFamily F M f t) :=
    fun t => measurable_envelopeTrunc hFm M (hfm t)
  have hgb : ∀ t x, |envelopeTruncFamily F M f t x| ≤ M :=
    fun t x => abs_envelopeTrunc_le_level (hfF t) hM.le x
  have hVCg := isVCType_envelopeTruncFamily hfm hFm hF0 hfF hVC hA hv hM
  have hnetg : ∀ t, eLpNorm (envelopeTruncFamily F M f t
      - envelopeTruncFamily F M f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (M * η₀) :=
    fun t => (eLpNorm_envelopeTrunc_sub_le hFm M (f t) (f (τ (pr t)))).trans (hnet t)
  set Pn := Measure.pi fun _ : Fin n => μ with hPn
  set r₁ := (subGaussianConst.{0, w} : ℝ)
    * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / η)) + 2 * √v)) + x with hr₁def
  have hr₁ : 0 ≤ r₁ := by
    have : (0 : ℝ) ≤ subGaussianConst.{0, w} := NNReal.coe_nonneg _
    positivity
  set E0 : Set (Fin n → S) := {y | ∃ i, M < F (y i)} with hE0
  set E1 : Set (Fin n → S) := {y | ∃ j k, Δ₁ <
      |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y (envelopeTruncFamily F M f) τ i j
          * multiplierNetData y (envelopeTruncFamily F M f) τ i k
        - (∫ x, envelopeTruncFamily F M f (τ j) x * envelopeTruncFamily F M f (τ k) x ∂μ
          - (∫ x, envelopeTruncFamily F M f (τ j) x ∂μ)
            * ∫ x, envelopeTruncFamily F M f (τ k) x ∂μ)|} with hE1
  set E2 : Set (Fin n → S) := {y | ¬ ∀ t, eLpNorm (envelopeTruncFamily F M f t
      - envelopeTruncFamily F M f (τ (pr t))) 2 (empiricalMeasure y) ≤ ENNReal.ofReal η}
    with hE2
  have hsub : {y | ¬ ∀ Y : Set ℝ,
        (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ Y}
          ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε + r₁ + r₂ + δ) Y}
            + (gaussCompConst * max 1 (Real.log p) * (Δ₁ + envelopeCovBias μ F M)
                / δ ^ 2 + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂)} ⊆ E0 ∪ E1 ∪ E2 := by
    intro y hy
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨h0, h1⟩, h2⟩ := hcon
    have hyM : ∀ i, F (y i) ≤ M := fun i => not_lt.1 fun hi => h0 ⟨i, hi⟩
    simp only [hE1, mem_ofPred_eq, not_exists, not_lt] at h1
    simp only [hE2, mem_ofPred_eq, not_not] at h2
    apply hy
    intro Y
    have hΔ : ∀ j k, |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y f τ i j * multiplierNetData y f τ i k
        - (B * B.transpose) j k| ≤ Δ₁ + envelopeCovBias μ F M := by
      intro j k
      have hbias := abs_cov_sub_cov_envelopeTrunc_le hFm hF2 (hfm (τ j)) (hfm (τ k))
        (hfF (τ j)) (hfF (τ k)) M
      have h1jk := h1 j k
      rw [multiplierNetData_envelopeTruncFamily hyM] at h1jk
      rw [hB]
      set a := (n : ℝ)⁻¹ * ∑ i, multiplierNetData y f τ i j * multiplierNetData y f τ i k
      set cf := ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ
      set cg := ∫ x, envelopeTrunc F M (f (τ j)) x * envelopeTrunc F M (f (τ k)) x ∂μ
        - (∫ x, envelopeTrunc F M (f (τ j)) x ∂μ) * ∫ x, envelopeTrunc F M (f (τ k)) x ∂μ
      change |a - cg| ≤ Δ₁ at h1jk
      change |cf - cg| ≤ envelopeCovBias μ F M at hbias
      calc |a - cf| ≤ |a - cg| + |cg - cf| := abs_sub_le _ _ _
        _ ≤ Δ₁ + envelopeCovBias μ F M := by
          rw [abs_sub_comm cg cf]; linarith
    have hρ₁ := measureReal_multiplierModulus_gt_le y (f := envelopeTruncFamily F M f) hgm hη h2
      (Real.rpow_nonneg hA0 v) hv hηM
      (packing_le_of_isVCType_const hM hA0 hVCg hn y) hx
    rw [← hr₁def] at hρ₁
    have hD : ∀ e t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e|
        ≤ ⨆ t, |multiplierProc y (envelopeTruncFamily F M f) t e
          - multiplierProc y (envelopeTruncFamily F M f) (τ (pr t)) e| := by
      intro e t
      rw [← multiplierProc_envelopeTruncFamily hyM f t e,
        ← multiplierProc_envelopeTruncFamily hyM f (τ (pr t)) e]
      exact le_ciSup (bddAbove_multiplierProc_sub y hgb τ pr e) t
    have := measureReal_multiplierSup_mem_le y f hc B hΔ hGm hGlaw hD hD' hr₁ hr₂ hρ₁ hρ₂ hδ Y
    linarith
  have hb2 := measureReal_netRadius_gt_le_of_abs_le (μ := μ) hgm hM hgb hA0 hv hVCg hη₀ hη₀1
    hnetg hn hs hη.le hηs
  calc Pn.real _ ≤ Pn.real (E0 ∪ E1 ∪ E2) := measureReal_mono hsub
    _ ≤ Pn.real (E0 ∪ E1) + Pn.real E2 := measureReal_union_le _ _
    _ ≤ Pn.real E0 + Pn.real E1 + Pn.real E2 := by
        have := measureReal_union_le (μ := Pn) E0 E1; linarith
    _ ≤ _ := by
        have e2 : Pn.real E2 ≤ Real.exp (-s) := hb2
        linarith

end MultiplierFails

/-! ### The truncation level and the rate -/

section Level

/-- The truncation level `M = b (n/γ)^{1/q}` (the role of `b n^{1/q} γ^{-1/q}` in [CCK16],
(29), p. 3645). -/
noncomputable def envLevel (b γ q : ℝ) (n : ℕ) : ℝ := b * ((n : ℝ) / γ) ^ (1 / q)

/-- The rate `M L/√(nγ) + √(σ b L √(L/n)/γ)` with `M = envLevel b γ q n`
(`= b L/(γ^{1/2+1/q} n^{1/2−1/q}) + (b σ L^{3/2})^{1/2}/(γ^{1/2} n^{1/4})`). -/
noncomputable def envMultRate (b sig L γ q : ℝ) (n : ℕ) : ℝ :=
  envLevel b γ q n * L / √((n : ℝ) * γ) + √(sig * b * L * √(L / n) / γ)

/-- The rate `δₙ⁽²⁾ = b Kₙ/(γ^{1+1/q} n^{1/2−1/q}) + (b σ Kₙ^{3/2})^{1/2}/(γ^{1+1/q} n^{1/4})`
of [CCK16], Theorem 2.2, p. 3637, with the complexity `Kₙ` replaced by `L`. -/
noncomputable def cckDelta2 (b sig L γ q : ℝ) (n : ℕ) : ℝ :=
  b * L / (γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q))
    + √(b * sig * L ^ (3 / 2 : ℝ)) / (γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 4 : ℝ))

variable {b γ q : ℝ} {n : ℕ}

/-- Basic properties of the level: `0 < M`, `b ≤ M` and `M^q = b^q n/γ`. -/
private lemma envLevel_facts (hb : 0 < b) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hn : 0 < n)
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

end Level

section CovBias

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]

/-- **The covariance error of truncation at the level `M`**: if `P|F|^q ≤ b^q`, `q ≥ 2`, and
`M^q = b^q n/γ` with `0 < γ ≤ n`, then `β_M ≤ 5 M² γ/n` (`envelopeCovBias`). -/
lemma envelopeCovBias_le_level {F : S → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hF2 : MemLp F 2 μ) {q : ℝ}
    (hq : 2 ≤ q) (hFq : Integrable (fun x => |F x| ^ q) μ) {b : ℝ} (hb : 0 < b)
    (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q) {M γ : ℝ} {n : ℕ} (hM : 0 < M) (hγ : 0 < γ)
    (hn : 0 < n) (hγn : γ ≤ n) (hMq : M ^ q = b ^ q * ((n : ℝ) / γ)) :
    envelopeCovBias μ F M ≤ 5 * M ^ 2 * γ / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbq : 0 < b ^ q := Real.rpow_pos_of_pos hb q
  have h1 := envelopeCovBias_le_moment (μ := μ) hF0 hq hFq hmq hM
  have hq2 : M ^ (q - 2) = M ^ q / M ^ 2 := by
    rw [Real.rpow_sub hM, Real.rpow_two]
  have hq1 : M ^ (q - 1) = M ^ q / M := Real.rpow_sub_one hM.ne' q
  have e2 : b ^ q / M ^ (q - 2) = M ^ 2 * γ / n := by
    rw [hq2, hMq]; field_simp
  have e1 : b ^ q / M ^ (q - 1) = M * γ / n := by
    rw [hq1, hMq]; field_simp
  -- `P F ≤ M + P|F|^q / M^{q−1} ≤ 2M`
  have hpt : ∀ x, F x ≤ M + |F x| ^ q / M ^ (q - 1) := by
    intro x
    have hpos : 0 ≤ |F x| ^ q / M ^ (q - 1) := by positivity
    rcases le_or_gt (F x) M with h | h
    · linarith
    · have hFx : 0 < F x := hM.trans h
      rw [abs_of_nonneg (hF0 x)]
      have hle : M ^ (q - 1) ≤ F x ^ (q - 1) :=
        Real.rpow_le_rpow hM.le h.le (by linarith)
      have hFq1 : F x ^ (q - 1) = F x ^ q / F x := Real.rpow_sub_one hFx.ne' q
      have : F x ≤ F x ^ q / M ^ (q - 1) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hM _)]
        calc F x * M ^ (q - 1) ≤ F x * F x ^ (q - 1) :=
              mul_le_mul_of_nonneg_left hle hFx.le
          _ = F x ^ q := by rw [hFq1]; field_simp
      linarith
  have hint : ∫ x, F x ∂μ ≤ M + b ^ q / M ^ (q - 1) := by
    have hFi : Integrable F μ := hF2.integrable one_le_two
    have hRi : Integrable (fun x => M + |F x| ^ q / M ^ (q - 1)) μ :=
      (integrable_const M).add (hFq.div_const _)
    calc ∫ x, F x ∂μ ≤ ∫ x, (M + |F x| ^ q / M ^ (q - 1)) ∂μ := integral_mono hFi hRi hpt
      _ = M + (∫ x, |F x| ^ q ∂μ) / M ^ (q - 1) := by
          rw [integral_add (integrable_const M) (hFq.div_const _), integral_div]
          simp
      _ ≤ M + b ^ q / M ^ (q - 1) := by
          gcongr
  rw [e1] at hint
  rw [e2, e1] at h1
  have hMg : M * γ / n ≤ M := by
    rw [div_le_iff₀ hn']
    exact mul_le_mul_of_nonneg_left hγn hM.le
  have hPF : ∫ x, F x ∂μ ≤ 2 * M := by linarith
  have hMg0 : 0 ≤ M * γ / n := by positivity
  have h3 : 2 * (∫ x, F x ∂μ) * (M * γ / n) ≤ 2 * (2 * M) * (M * γ / n) := by
    have := mul_le_mul_of_nonneg_right hPF hMg0
    linarith
  have e3 : M ^ 2 * γ / n + 2 * (2 * M) * (M * γ / n) = 5 * M ^ 2 * γ / n := by ring
  linarith

end CovBias

/-! ### Arithmetic for the rate -/

section Arith

/-- The covariance level `u₁ + (2σ + u₂) u₂` at the rate scale. -/
private lemma covLevel_le {sig b M r a u₁ u₂ : ℝ} (hsig : 0 ≤ sig) (hsigb : sig ≤ b)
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
private lemma level_mul_le_rate_sq {M L N γ sig b r : ℝ} (hN : 0 < N) (hγ : 0 < γ)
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
private lemma comparison_le_of_level {C ℓ L Δ X γ R δ : ℝ} (hC : 0 ≤ C) (hℓ : ℓ ≤ L)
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

end Arith

/-! ### [CCK16], Theorem 2.2, with the variance-sensitive rate -/

section MultiplierRate

universe w

/-- The universal constant `(3 K₀ + 1) √etaConst + √(23 (C + 1))` of
`exists_multiplierSup_coupled_envelope_rate` (`K₀ = subGaussianConst`, `C = gaussCompConst`). -/
noncomputable def envMultRateConst : ℝ :=
  (3 * (subGaussianConst.{0, w} : ℝ) + 1) * √etaConst + √(23 * (gaussCompConst + 1))

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [MeasurableSpace S] [StandardBorelSpace S] [Countable T] in
/-- `(f_t 1{F ≤ M})² ≤ f_t²`. -/
private lemma sq_envelopeTruncFamily_le (F : S → ℝ) (M : ℝ) (f : T → S → ℝ) (t : T) (x : S) :
    envelopeTruncFamily F M f t x ^ 2 ≤ f t x ^ 2 := by
  unfold envelopeTruncFamily envelopeTrunc
  rw [Set.indicator_apply]
  split_ifs
  · exact le_rfl
  · rw [zero_pow two_ne_zero]; exact sq_nonneg _

omit [StandardBorelSpace S] [Countable T] [IsProbabilityMeasure μ] in
/-- The second moments of the truncated class and of its products: `P g_t² ≤ σ²` and
`P (g_s g_t)² ≤ (σ b)²` for `g_t = f_t 1{F ≤ M}`, from `P f_t² ≤ σ²`, `P f_t⁴ ≤ σ² b²`. -/
private lemma truncFamily_moments {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ}
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {sig b : ℝ}
    (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2) (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2) (M : ℝ) :
    (∀ t, ∫ x, envelopeTruncFamily F M f t x ^ 2 ∂μ ≤ sig ^ 2) ∧
      ∀ t t', ∫ x, (envelopeTruncFamily F M f t x * envelopeTruncFamily F M f t' x) ^ 2 ∂μ
        ≤ (sig * b) ^ 2 := by
  have hf2i : ∀ t, Integrable (fun x => f t x ^ 2) μ := fun t =>
    hF2.integrable_sq.mono' ((hfm t).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfF t x) 2)
  refine ⟨fun t => (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hf2i t)
      (ae_of_all _ fun x => sq_envelopeTruncFamily_le F M f t x)).trans (hf2 t), ?_⟩
  intro t t'
  have hpt : ∀ x, (envelopeTruncFamily F M f t x * envelopeTruncFamily F M f t' x) ^ 2
      ≤ (f t x ^ 4 + f t' x ^ 4) / 2 := by
    intro x
    have h1 := sq_envelopeTruncFamily_le F M f t x
    have h2 := sq_envelopeTruncFamily_le F M f t' x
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

/-- **[CCK16], Theorem 2.2, with a variance-sensitive rate, VC-type classes with envelope in
`L^q`** (coupling for the supremum of the multiplier bootstrap process, p. 3637; proof
pp. 3641–3643). On the canonical space `multiplierSpace μ n` (data `y ∼ μⁿ`, multipliers
`e ∼ N(0, Iₙ)`, a uniform `U`, independent), let `Zᵉ = sup_t (c t + 𝔾ₙᵉ f_t)` for a countable
class of measurable functions with `|f_t| ≤ F`, `F ≥ 0` measurable, `F ∈ L²(μ)`, VC type with
envelope `F` and constants `A ≥ 1`, `v ≥ 0`. Assume the moment conditions of [CCK16],
assumption (C), p. 3635, for `k = 2, 4`: for some `q ≥ 2` and `0 ≤ σ ≤ b`, `b > 0`,
`P|F|^q ≤ b^q`, `P f_t² ≤ σ²` and `P f_t⁴ ≤ σ² b²` (with `f_t⁴` integrable). Let the net
`τ : Fin p → T` (projection `pr`) have `L₂(μ)` radius `b n^{-1/2}`, `|c t − c (τ (pr t))| ≤ ε`,
and let `G`, `B`, `D'`, `r₂`, `ρ₂` be as in
`CCKEnvelopeBootstrap.exists_multiplierSup_coupled_of_envelope` (`BBᵀ` the covariance of the
net under `μ`, `G` with the net law `N(0, BBᵀ)`, `Q(D' > r₂) ≤ ρ₂` for a bound `D'` on the
Gaussian modulus along the net). Let `L = rateComplexity p n A v` with `etaConst · L ≤ n` (the
analogue of `Kₙ ≤ n`). Then for every `0 < γ ≤ 1` there is a measurable `W` with
`(y, W) ∼ μⁿ ⊗ Law(Z̃)`, `Z̃ = sup_t (c t + G t)` (so `W` is independent of the data and
`W =ᵈ|X₁ⁿ Z̃`), and
`P(|Zᵉ − W| > 2ε + r₂ + envMultRateConst · (M L/√(nγ) + √(σ b L √(L/n)/γ))) ≤ 2γ + 4/n + ρ₂`,
`M = b (n/γ)^{1/q}` (`envMultRate`). The error is
`b L/(γ^{1/2+1/q} n^{1/2−1/q}) + (b σ L^{3/2})^{1/2}/(γ^{1/2} n^{1/4})`, at most [CCK16]'s
`δₙ⁽²⁾` with `Kₙ = L` (`envMultRate_le_cckDelta2`, `exists_multiplierSup_coupled_cckDelta2`).
Under (A)–(C) with `A ≥ e`, `v ≥ 1`, a net of radius `b n^{-1/2}` with
`log p ≤ log 2 + log N_B(η) + v log (4A√n)` exists and gives `L ≤ C Kₙ`, so the bound implies
`δₙ⁽²⁾` up to constants (the existence of such a net is not formalized). The probability
`2γ + 4/n + ρ₂` corresponds to [CCK16]'s `C₄ (γ + n⁻¹)`, with `ρ₂` in place of the `2n⁻¹` of
(11) (p. 3639).

Proof: the free-parameter bound for a general covariance level
(`measureReal_multiplierSup_fails_le_of_envelope_cov`) and the coupling step
(`CCKEnvelopeBootstrap.exists_multiplierSup_coupled_of_fails`, through [CCK16], Lemma 4.2), at
the truncation level `M`, with `η₀ = n^{-1/2}`, `η = M √(etaConst L/n)`, `s = log n`,
`x = η √(2 log n)`, the covariance level from Bernstein's inequality for the truncated class
(`measureReal_exists_covariance_error_gt_le_bernstein`, `P (g_s g_t)² ≤ σ² b²` from the fourth
moments), and `δ = √(23 (C + 1)) · envMultRate b σ L γ q n`. The truncation event has
probability at most `n b^q/M^q = γ`, and the covariance error of truncation is at most
`5 M² γ/n` (`envelopeCovBias_le_level`). No literature hypothesis is used.

Deviations from [CCK16]: the class is truncated at the level `M` (in [CCK16], the events
(16)–(18) are controlled by Lemmas 6.1–6.2); `q ≥ 2` in place of `q ≥ 4`; the moment condition
for `k = 3` is not used; `A ≥ 1`, `v ≥ 0` in place of `A ≥ e`, `v ≥ 1`; the net, its radius,
the Gaussian process and the bound `(r₂, ρ₂)` on its modulus are inputs (Steps 1–2 of the
proof of [CCK16], Theorem 2.1, pp. 3639–3640, which construct the net and bound the Gaussian
modulus by (11), are not formalized), and `L` uses the size `p` of the net in place of
`log N_B(η)` and the covering numbers in `Kₙ`; `S` is standard Borel and `T` countable.
Non-vacuity: `exists_multiplierSup_coupled_envelope_rate_example`. -/
theorem exists_multiplierSup_coupled_envelope_rate [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 2 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 ≤ sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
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
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂) (hn : 0 < n)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * (√(n : ℝ))⁻¹))
    (hnL : etaConst * rateComplexity p n A v ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (multiplierSpace μ n).real {ω | 2 * ε + r₂
          + envMultRateConst.{w} * envMultRate b sig (rateComplexity p n A v) γ q n
          < |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
        ≤ 2 * γ + 4 / n + ρ₂ := by
  -- basic facts
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hq0 : 0 < q := by linarith
  have hC0 : 0 ≤ gaussCompConst := gaussCompConst_nonneg
  have hK0 : (0 : ℝ) ≤ subGaussianConst.{0, w} := NNReal.coe_nonneg _
  have he1 : 1 ≤ etaConst := one_le_etaConst
  have hρ0 : 0 ≤ ρ₂ := measureReal_nonneg.trans hρ₂
  obtain ⟨-, -, -, -, -, -, -, hlp, hy1L, hy2L⟩ :=
    rateComplexity_bounds (p := p) (n := n) hA0 hv hp hn
  have hL1 : 1 ≤ rateComplexity p n A v := one_le_rateComplexity hA0 hv
  have hLn : rateComplexity p n A v ≤ n :=
    le_trans (le_mul_of_one_le_left (by linarith) he1) hnL
  have hηs := netRadius_condition_rate (p := p) hA0 hv hp hn (b := envLevel b γ q n)
  have hmod := multiplierModulus_le_rate (p := p) hA0 hv hp hn (b := envLevel b γ q n)
  obtain ⟨hM, hbM, hMq⟩ := envLevel_facts (n := n) hb hγ hγ1 hn hq0
  have hetaL := eta_rate_mem (p := p) hA0 hv hn hM hnL
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  obtain ⟨L, hL⟩ : ∃ L, L = rateComplexity p n A v := ⟨_, rfl⟩
  rw [← hL] at hlp hy1L hy2L hL1 hLn hnL hηs hmod hetaL ⊢
  have hL0 : 0 ≤ L := by linarith
  -- the level
  obtain ⟨M, hMdef⟩ : ∃ M, M = envLevel b γ q n := ⟨_, rfl⟩
  rw [← hMdef] at hM hbM hMq hηs hmod hetaL
  obtain ⟨hη, hηM⟩ := hetaL
  have hsigM : sig ≤ M := hsigb.trans hbM
  have hγn : γ ≤ n := hγ1.trans hn1
  -- the rate
  have hR : envMultRate b sig L γ q n
      = M * L / √((n : ℝ) * γ) + √(sig * b * L * √(L / n) / γ) := by
    rw [envMultRate, ← hMdef]
  have hnγ : 0 < √((n : ℝ) * γ) := Real.sqrt_pos.2 (by positivity)
  have hR1 : 0 < M * L / √((n : ℝ) * γ) := by
    have : 0 < L := by linarith
    positivity
  have hR2 : 0 ≤ √(sig * b * L * √(L / n) / γ) := Real.sqrt_nonneg _
  obtain ⟨R, hRdef⟩ : ∃ R, R = envMultRate b sig L γ q n := ⟨_, rfl⟩
  rw [← hRdef] at hR ⊢
  have hR0 : 0 < R := by rw [hR]; linarith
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
  obtain ⟨hg2, hgg⟩ := truncFamily_moments (μ := μ) hfm hfF hF2 hf2 hf4i hf4 M
  -- the Bernstein levels
  have hpp : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hp1
  have h2p : (1 : ℝ) < 2 * (p : ℝ) ^ 2 * n := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ 2 * n := one_le_mul_of_one_le_of_one_le hpp hn1
    linarith
  have h2p' : (1 : ℝ) < 2 * (p : ℝ) * n := by
    have : (1 : ℝ) ≤ (p : ℝ) * n := one_le_mul_of_one_le_of_one_le hp1 hn1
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
  obtain ⟨r, hr⟩ : ∃ r, r = √(L / n) := ⟨_, rfl⟩
  have hLn0 : 0 ≤ L / n := by positivity
  have hLn1 : L / n ≤ 1 := (div_le_one hn').2 hLn
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by rw [hr]; exact Real.sqrt_le_one.mpr hLn1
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
    have a1 := mul_le_mul_of_nonneg_left (hsq y₁ hy₁.le hy1L)
      (by positivity : (0 : ℝ) ≤ 2 * (sig * b))
    have a2 := mul_le_mul_of_nonneg_left (hlin y₁ hy1L) (by positivity : (0 : ℝ) ≤ 2 * M ^ 2)
    linarith
  have hu₂le : u₂ ≤ 2 * sig * r + 2 * M * (L / n) := by
    have e : u₂ = 2 * sig * (√y₂ / √(n : ℝ)) + 2 * M * (y₂ / √(n : ℝ) / √(n : ℝ)) := by
      rw [hu₂]; ring
    rw [e]
    have a1 := mul_le_mul_of_nonneg_left (hsq y₂ hy₂.le hy2L)
      (by positivity : (0 : ℝ) ≤ 2 * sig)
    have a2 := mul_le_mul_of_nonneg_left (hlin y₂ hy2L) (by positivity : (0 : ℝ) ≤ 2 * M)
    linarith
  have hu₂0 : 0 ≤ u₂ := by rw [hu₂]; positivity
  have hu₁0 : 0 ≤ u₁ := by rw [hu₁]; positivity
  have hΔ₁ := covLevel_le hsig hsigb hbM hr0 hr1 hLn0 hLn1 hu₁le hu₂le hu₂0
  have hβ0 := envelopeCovBias_nonneg (μ := μ) hF0 hM.le
  have hβ : envelopeCovBias μ F M ≤ 5 * (sig * b * r + M ^ 2 * (L / n)) := by
    have h := envelopeCovBias_le_level hF0 hF2 hq hFq hb hmq hM hγ hn hγn hMq
    have h1 : 5 * M ^ 2 * γ / n ≤ 5 * M ^ 2 * L / n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hγ1.trans hL1) (by positivity))
        hn'.le
    have e : 5 * M ^ 2 * L / n = 5 * (M ^ 2 * (L / n)) := by ring
    have : 0 ≤ sig * b * r := by positivity
    linarith
  -- the comparison level
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = √(23 * (gaussCompConst + 1)) * R := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact mul_pos (Real.sqrt_pos.2 (by linarith)) hR0
  have hδ2 : δ ^ 2 = 23 * (gaussCompConst + 1) * R ^ 2 := by
    rw [hδdef, mul_pow, Real.sq_sqrt (by linarith)]
  have hLX : L * (sig * b * r + M ^ 2 * (L / n)) ≤ γ * R ^ 2 := by
    have h := level_mul_le_rate_sq (N := n) (r := r) hn' hγ hM.le hL0
      (by positivity : 0 ≤ sig * b * L * r)
    rw [hR, ← hr]
    exact h
  have hcmp : gaussCompConst * max 1 (Real.log p) * ((u₁ + (2 * sig + u₂) * u₂)
      + envelopeCovBias μ F M) / δ ^ 2 ≤ γ :=
    comparison_le_of_level hC0 hlp hL0 (by positivity) (by linarith) hLX hδ hδ2
  -- the data event
  have hfail := measureReal_multiplierSup_fails_le_of_envelope_cov (Q := Q) hfm hFm hF0 hfF hF2
    hA hv hVC hM hc B hB hGm hGlaw hD' hr₂ hρ₂ hη₀ hη₀1 hnetM (Real.log_natCast_nonneg n) hη hηM
    hηs (x := M * √(etaConst * L / n) * √(2 * Real.log n)) (by positivity) hn
    (u₁ + (2 * sig + u₂) * u₂) hδ
  have htr := measureReal_exists_lt_le_moment (μ := μ) (n := n) hFm hq0 hFq hmq hM
  have htr' : (n : ℝ) * (b ^ q / M ^ q) = γ := by
    rw [hMq]
    have : 0 < b ^ q := Real.rpow_pos_of_pos hb q
    field_simp
  have e2 : Real.exp (-y₁) = (2 * (p : ℝ) ^ 2 * n)⁻¹ := by
    rw [hy₁def]; exact exp_neg_log_eq_inv (by positivity)
  have e3 : Real.exp (-y₂) = (2 * (p : ℝ) * n)⁻¹ := by
    rw [hy₂def]; exact exp_neg_log_eq_inv (by positivity)
  have e4 : Real.exp (-Real.log n) = (n : ℝ)⁻¹ := exp_neg_log_eq_inv hn'
  have hsum : (p : ℝ) ^ 2 * (2 * (2 * (p : ℝ) ^ 2 * n)⁻¹) + p * (2 * (2 * (p : ℝ) * n)⁻¹)
      + (n : ℝ)⁻¹ = 3 / n := by
    field_simp; ring
  rw [e2, e3] at hcov
  rw [e4] at hfail
  have hfail' := hfail.trans (add_le_add (add_le_add (htr.trans htr'.le) hcov) le_rfl)
  have e1 : Real.exp (-((M * √(etaConst * L / n) * √(2 * Real.log n)) ^ 2
      / (2 * (M * √(etaConst * L / n)) ^ 2))) = (n : ℝ)⁻¹ := by
    have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hrr : √(etaConst * L / n) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [mul_pow (M * _), Real.sq_sqrt (by positivity)]
    rw [show (M * √(etaConst * L / n)) ^ 2 * (2 * Real.log n)
        / (2 * (M * √(etaConst * L / n)) ^ 2) = Real.log n by
      field_simp]
    exact e4
  have hE0 : 0 ≤ gaussCompConst * max 1 (Real.log p) * ((u₁ + (2 * sig + u₂) * u₂)
      + envelopeCovBias μ F M) / δ ^ 2
      + Real.exp (-((M * √(etaConst * L / n) * √(2 * Real.log n)) ^ 2
        / (2 * (M * √(etaConst * L / n)) ^ 2))) + ρ₂ := by
    have : (0 : ℝ) ≤ max 1 (Real.log p) := zero_le_one.trans (le_max_left _ _)
    positivity
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_multiplierSup_coupled_of_fails hfm c hZ
    (by positivity) hE0 hfail'
  refine ⟨W, hW, hlaw, ?_⟩
  -- the error terms
  have hMLn : M * L / √(n : ℝ) ≤ M * L / √((n : ℝ) * γ) := by
    apply div_le_div_of_nonneg_left (by positivity) hnγ
    exact Real.sqrt_le_sqrt (mul_le_of_le_one_right hn'.le hγ1)
  have hRge : M * L / √((n : ℝ) * γ) ≤ R := by rw [hR]; linarith
  have hc1 : 0 ≤ (3 * (subGaussianConst.{0, w} : ℝ) + 1) * √etaConst := by positivity
  have h1 : (3 * (subGaussianConst.{0, w} : ℝ) + 1) * √etaConst * (M * L / √(n : ℝ))
      ≤ (3 * (subGaussianConst.{0, w} : ℝ) + 1) * √etaConst * R :=
    mul_le_mul_of_nonneg_left (hMLn.trans hRge) hc1
  have hmod' := hmod hM hK0
  have herr : 2 * ε + ((subGaussianConst.{0, w} : ℝ)
        * (M * √(etaConst * L / n)
          * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / (M * √(etaConst * L / n))))
            + 2 * √v))
        + M * √(etaConst * L / n) * √(2 * Real.log n)) + r₂ + δ
      ≤ 2 * ε + r₂ + envMultRateConst.{w} * R := by
    rw [hδdef]
    unfold envMultRateConst
    linarith
  calc (multiplierSpace μ n).real {ω | 2 * ε + r₂ + envMultRateConst.{w} * R
          < |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
      ≤ (multiplierSpace μ n).real {ω | 2 * ε + ((subGaussianConst.{0, w} : ℝ)
            * (M * √(etaConst * L / n)
              * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / (M * √(etaConst * L / n))))
                + 2 * √v))
            + M * √(etaConst * L / n) * √(2 * Real.log n)) + r₂ + δ
          < |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|} :=
        measureReal_mono fun ω (hω : _ < _) => lt_of_le_of_lt herr hω
    _ ≤ _ := hbad
    _ ≤ 2 * γ + 4 / n + ρ₂ := by
        rw [e1]
        have h4 : (4 : ℝ) / n = (n : ℝ)⁻¹ + 3 / n := by field_simp; norm_num
        linarith

end MultiplierRate

/-! ### The rate in the form of [CCK16] -/

section PaperForm

/-- **The rate of `exists_multiplierSup_coupled_envelope_rate` is at most [CCK16]'s
`δₙ⁽²⁾`** (p. 3637, with `Kₙ` replaced by `L`): for `b, σ ≥ 0`, `L > 0`, `0 < γ ≤ 1`, `q > 0`
and `n ≥ 1`,
`M L/√(nγ) + √(σ b L √(L/n)/γ)`
`  ≤ b L/(γ^{1+1/q} n^{1/2−1/q}) + (b σ L^{3/2})^{1/2}/(γ^{1+1/q} n^{1/4})`,
`M = b (n/γ)^{1/q}`. The two sides have the same powers of `b`, `σ`, `L` and `n`; the left side
has the smaller powers `γ^{-1/2-1/q}` and `γ^{-1/2}` of `1/γ`. -/
lemma envMultRate_le_cckDelta2 {b sig L γ q : ℝ} {n : ℕ} (hb : 0 ≤ b) (hsig : 0 ≤ sig)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hq : 0 < q) (hn : 0 < n) :
    envMultRate b sig L γ q n ≤ cckDelta2 b sig L γ q n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold envMultRate cckDelta2 envLevel
  have ha0 : 0 < (n : ℝ) ^ (1 / q) := Real.rpow_pos_of_pos hn' _
  have hg0 : 0 < γ ^ (1 / q) := Real.rpow_pos_of_pos hγ _
  have hg1 : γ ^ (1 / q) ≤ 1 := Real.rpow_le_one hγ.le hγ1 (by positivity)
  have hsγ : 0 < √γ := Real.sqrt_pos.2 hγ
  have hsg : γ ≤ √γ := by
    rw [Real.le_sqrt hγ.le hγ.le, sq]
    exact mul_le_of_le_one_left hγ.le hγ1
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hssn : 0 < √(√(n : ℝ)) := Real.sqrt_pos.2 hsn
  have e1 : ((n : ℝ) / γ) ^ (1 / q) = (n : ℝ) ^ (1 / q) / γ ^ (1 / q) :=
    Real.div_rpow hn'.le hγ.le _
  have e2 : γ ^ (1 + 1 / q) = γ * γ ^ (1 / q) := by rw [Real.rpow_add hγ, Real.rpow_one]
  have e3 : (n : ℝ) ^ (1 / 2 - 1 / q) = √(n : ℝ) / (n : ℝ) ^ (1 / q) := by
    rw [Real.rpow_sub hn', ← Real.sqrt_eq_rpow]
  have e4 : (n : ℝ) ^ (1 / 4 : ℝ) = √(√(n : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le]; norm_num
  have e5 : L ^ (3 / 2 : ℝ) = L * √L := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hL, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have e6 : √((n : ℝ) * γ) = √(n : ℝ) * √γ := Real.sqrt_mul hn'.le γ
  rw [e1, e2, e3, e4, e5, e6]
  have hgg : γ * γ ^ (1 / q) ≤ √γ :=
    (mul_le_of_le_one_right hγ.le hg1).trans hsg
  refine add_le_add ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : b * ((n : ℝ) ^ (1 / q) / γ ^ (1 / q)) * L
        * (γ * γ ^ (1 / q) * (√(n : ℝ) / (n : ℝ) ^ (1 / q)))
        = b * L * √(n : ℝ) * γ := by
      field_simp
    rw [e]
    have : b * L * √(n : ℝ) * γ ≤ b * L * √(n : ℝ) * √γ :=
      mul_le_mul_of_nonneg_left hsg (by positivity)
    linarith
  · have hK : 0 ≤ b * sig * (L * √L) := by positivity
    have lhs : √(sig * b * L * √(L / n) / γ) = √(b * sig * (L * √L)) / (√(√(n : ℝ)) * √γ) := by
      have hin : sig * b * L * √(L / n) / γ = (b * sig * (L * √L)) / (√(n : ℝ) * γ) := by
        rw [Real.sqrt_div' L hn'.le]
        field_simp
      rw [hin, Real.sqrt_div' _ (by positivity), Real.sqrt_mul hsn.le γ]
    rw [lhs]
    apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
    calc γ * γ ^ (1 / q) * √(√(n : ℝ)) ≤ √γ * √(√(n : ℝ)) :=
          mul_le_mul_of_nonneg_right hgg hssn.le
      _ = √(√(n : ℝ)) * √γ := mul_comm _ _

universe w

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **[CCK16], Theorem 2.2, in the paper's rate form, VC-type classes with envelope in `L^q`**
(p. 3637). Under the hypotheses of `exists_multiplierSup_coupled_envelope_rate`, for every
`0 < γ ≤ 1` there is a measurable `W` with `(y, W) ∼ μⁿ ⊗ Law(Z̃)` (so `W` is independent of
the data and `W =ᵈ|X₁ⁿ Z̃`) and
`P(|Zᵉ − W| > 2ε + r₂ + C₃ δₙ⁽²⁾) ≤ 2γ + 4/n + ρ₂`, with
`δₙ⁽²⁾ = b L/(γ^{1+1/q} n^{1/2−1/q}) + (b σ L^{3/2})^{1/2}/(γ^{1+1/q} n^{1/4})` (`cckDelta2`),
`L = rateComplexity p n A v` in place of `Kₙ`, and the universal constant
`C₃ = envMultRateConst`. This is the statement
`P(|Zᵉ − Z̃ᵉ| > C₃ (η + δₙ⁽²⁾)) ≤ C₄ (γ + n⁻¹)` of [CCK16] with: the discretization error
`η` of the shift entering as `2ε`; the Gaussian modulus along the net entering as the input
`(r₂, ρ₂)` (bounded in [CCK16], (11), p. 3639, by `C σ √(Kₙ/n)` with probability `2n⁻¹`;
with the coarser radius `b n^{-1/2}` the analogue is `C b √(L/n)`, still at most the first term
of `δₙ⁽²⁾`; not formalized here); `L ≤ C Kₙ` for a net as in
`exists_multiplierSup_coupled_envelope_rate` (not formalized); a universal `C₃` and `C₄ = 4`
(in [CCK16], constants depending on `q`); `q ≥ 2` (in [CCK16], `q ≥ 4`). -/
theorem exists_multiplierSup_coupled_cckDelta2 [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 2 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 ≤ sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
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
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂) (hn : 0 < n)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * (√(n : ℝ))⁻¹))
    (hnL : etaConst * rateComplexity p n A v ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (multiplierSpace μ n).real {ω | 2 * ε + r₂
          + envMultRateConst.{w} * cckDelta2 b sig (rateComplexity p n A v) γ q n
          < |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
        ≤ 2 * γ + 4 / n + ρ₂ := by
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_multiplierSup_coupled_envelope_rate hfm hFm hF0 hfF hF2
    hq hb hFq hmq hsig hsigb hf2 hf4i hf4 hA hv hVC hc B hB hGm hGlaw hZ hD' hr₂ hρ₂ hn hnet hnL
    hγ hγ1
  refine ⟨W, hW, hlaw, le_trans (measureReal_mono ?_) hbad⟩
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  have hL : 0 < rateComplexity p n A v :=
    lt_of_lt_of_le one_pos (one_le_rateComplexity (zero_le_one.trans hA) hv)
  have hle := envMultRate_le_cckDelta2 (n := n) hb.le hsig hL hγ hγ1 (by linarith : 0 < q) hn
  have hC : 0 ≤ envMultRateConst.{w} := by unfold envMultRateConst; positivity
  have := mul_le_mul_of_nonneg_left hle hC
  linarith

end PaperForm

/-! ### A vanishing-radius example with an unbounded envelope -/

section Example

open CCKBootstrapRateExample

/-- The class `f_k(x) = θ_k x`, `θ_k = 1/(k + 1)`, `k ∈ ℕ`, on `ℝ`; envelope `|x|`. -/
noncomputable def gaussRateClass (k : ℕ) (x : ℝ) : ℝ := rateCoef k * x

/-- The constant `b = max(2, E X⁴, E|X|⁸)` (`X ∼ N(0, 1)`), so that `‖|X|‖_{P,8} ≤ b` and
`E (θ X)⁴ ≤ b²` for `|θ| ≤ 1`. -/
noncomputable def gaussRateBound : ℝ :=
  max 2 (max (∫ x, x ^ 4 ∂gaussianReal 0 1) (∫ x, |(|x|)| ^ (8 : ℝ) ∂gaussianReal 0 1))

lemma measurable_gaussRateClass (k : ℕ) : Measurable (gaussRateClass k) :=
  measurable_const.mul measurable_id

lemma abs_gaussRateClass_le (k : ℕ) (x : ℝ) : |gaussRateClass k x| ≤ |x| := by
  unfold gaussRateClass
  rw [abs_mul, abs_of_pos (rateCoef_pos k)]
  calc rateCoef k * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right (rateCoef_le_one k) (abs_nonneg x)
    _ = |x| := one_mul _

lemma isVCType_gaussRateClass :
    IsVCType (range gaussRateClass) (fun x : ℝ => |x|) 6 1 := by
  have h := isVCType_of_lipschitz_param (𝒳 := ℝ) (Θ := Metric.closedBall (0 : Fin 1 → ℝ) 1)
    (θ₀ := 0) (R := 1) (fun θ hθ => mem_closedBall_iff_norm.1 hθ)
    (f := fun θ x => θ 0 * x) (fun _ _ => measurable_const.mul measurable_id)
    (F := fun x => |x|) continuous_abs.measurable
    (fun θ _ θ' _ x => by
      have hi := norm_le_pi_norm (θ - θ') 0
      rw [Real.norm_eq_abs, Pi.sub_apply] at hi
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hi (abs_nonneg x))
    (G := fun x => |x|) continuous_abs.measurable (fun x => by rw [one_mul])
  simp only [Nat.cast_one] at h
  refine h.mono ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨fun _ => rateCoef k, ?_, rfl⟩
  rw [mem_closedBall_iff_norm, sub_zero]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => ?_
  rw [Real.norm_eq_abs, abs_of_pos (rateCoef_pos k)]
  exact rateCoef_le_one k

private lemma memLp_id_two_gauss : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) :=
  memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)

private lemma integrable_pow_four_gauss : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)).integrable_norm_rpow'
  have e : ∀ x : ℝ, ‖id x‖ ^ (4 : ℝ≥0∞).toReal = x ^ 4 := fun x => by
    rw [ENNReal.toReal_ofNat, id, Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Even.pow_abs (by decide)]
  simpa only [e] using h

private lemma integrable_abs_rpow_eight_gauss :
    Integrable (fun x : ℝ => |(|x|)| ^ (8 : ℝ)) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 8 (by norm_num)).integrable_norm_rpow'
  simpa [Real.norm_eq_abs] using h

lemma two_le_gaussRateBound : 2 ≤ gaussRateBound := le_max_left _ _

lemma integral_pow_four_le_gaussRateBound :
    ∫ x, x ^ 4 ∂gaussianReal 0 1 ≤ gaussRateBound :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma integral_abs_rpow_eight_le_gaussRateBound :
    ∫ x, |(|x|)| ^ (8 : ℝ) ∂gaussianReal 0 1 ≤ gaussRateBound :=
  (le_max_right _ _).trans (le_max_right _ _)

private lemma integral_gaussRateClass_mul (j k : ℕ) :
    ∫ x, gaussRateClass j x * gaussRateClass k x ∂gaussianReal 0 1 = rateCoef j * rateCoef k := by
  have : (fun x => gaussRateClass j x * gaussRateClass k x)
      = fun x => (rateCoef j * rateCoef k) * x ^ 2 := by
    funext x; unfold gaussRateClass; ring
  rw [this, integral_const_mul, CCKUnboundedEnvelope.integral_sq_gaussianReal_zero_one, mul_one]

private lemma integral_gaussRateClass (k : ℕ) :
    ∫ x, gaussRateClass k x ∂gaussianReal 0 1 = 0 := by
  unfold gaussRateClass
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

lemma rateMatrix_mul_transpose_gauss (m : ℕ) (j k : Fin m) :
    (rateMatrix m * (rateMatrix m).transpose) j k
      = ∫ x, gaussRateClass (rateNet m j) x * gaussRateClass (rateNet m k) x ∂gaussianReal 0 1
        - (∫ x, gaussRateClass (rateNet m j) x ∂gaussianReal 0 1)
          * ∫ x, gaussRateClass (rateNet m k) x ∂gaussianReal 0 1 := by
  rw [integral_gaussRateClass_mul, integral_gaussRateClass, integral_gaussRateClass]
  simp [Matrix.mul_apply, rateMatrix, rateNet]

private lemma integral_gaussRateClass_sub_sq (j k : ℕ) :
    ∫ x, (gaussRateClass j - gaussRateClass k) x ^ 2 ∂gaussianReal 0 1
      = (rateCoef j - rateCoef k) ^ 2 := by
  have : (fun x => (gaussRateClass j - gaussRateClass k) x ^ 2)
      = fun x => (rateCoef j - rateCoef k) ^ 2 * x ^ 2 := by
    funext x; simp only [Pi.sub_apply, gaussRateClass]; ring
  rw [this, integral_const_mul, CCKUnboundedEnvelope.integral_sq_gaussianReal_zero_one, mul_one]

lemma gaussRateClass_net {n : ℕ} (hn : 0 < n) [NeZero ⌈√(n : ℝ)⌉₊] (k : ℕ) :
    eLpNorm (gaussRateClass k - gaussRateClass (rateNet _ (rateProj ⌈√(n : ℝ)⌉₊ k))) 2
        (gaussianReal 0 1)
      ≤ ENNReal.ofReal (gaussRateBound * (√(n : ℝ))⁻¹) := by
  have hmem : MemLp (gaussRateClass k - gaussRateClass (rateNet _ (rateProj ⌈√(n : ℝ)⌉₊ k))) 2
      (gaussianReal 0 1) :=
    (memLp_id_two_gauss.const_mul _).sub (memLp_id_two_gauss.const_mul _)
  have hb : 1 ≤ gaussRateBound := one_le_two.trans two_le_gaussRateBound
  have hs : 0 ≤ (√(n : ℝ))⁻¹ := by positivity
  refine eLpNorm_two_le_ofReal_of_integral_sq_le hmem (by positivity) ?_
  rw [integral_gaussRateClass_sub_sq]
  have h1 := (abs_rateCoef_sub_proj_le _ k).trans (inv_ceil_sqrt_le hn)
  have h2 : (√(n : ℝ))⁻¹ ≤ gaussRateBound * (√(n : ℝ))⁻¹ := le_mul_of_one_le_left hs hb
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2

private lemma gaussRateClass_moments (k : ℕ) :
    ∫ x, gaussRateClass k x ^ 2 ∂gaussianReal 0 1 ≤ 1 ^ 2 ∧
      Integrable (fun x => gaussRateClass k x ^ 4) (gaussianReal 0 1) ∧
      ∫ x, gaussRateClass k x ^ 4 ∂gaussianReal 0 1 ≤ 1 ^ 2 * gaussRateBound ^ 2 := by
  have hθ0 := (rateCoef_pos k).le
  have hθ1 := rateCoef_le_one k
  have e2 : (fun x => gaussRateClass k x ^ 2) = fun x => rateCoef k ^ 2 * x ^ 2 := by
    funext x; unfold gaussRateClass; ring
  have e4 : (fun x => gaussRateClass k x ^ 4) = fun x => rateCoef k ^ 4 * x ^ 4 := by
    funext x; unfold gaussRateClass; ring
  have hb : 1 ≤ gaussRateBound := one_le_two.trans two_le_gaussRateBound
  refine ⟨?_, ?_, ?_⟩
  · rw [e2, integral_const_mul, CCKUnboundedEnvelope.integral_sq_gaussianReal_zero_one, mul_one,
      one_pow]
    exact pow_le_one₀ hθ0 hθ1
  · rw [e4]; exact integrable_pow_four_gauss.const_mul _
  · rw [e4, integral_const_mul, one_pow, one_mul]
    have h4 : 0 ≤ ∫ x, x ^ 4 ∂gaussianReal 0 1 :=
      integral_nonneg fun x => by positivity
    have hθ4 : rateCoef k ^ 4 ≤ 1 := pow_le_one₀ hθ0 hθ1
    calc rateCoef k ^ 4 * ∫ x, x ^ 4 ∂gaussianReal 0 1 ≤ 1 * ∫ x, x ^ 4 ∂gaussianReal 0 1 :=
          mul_le_mul_of_nonneg_right hθ4 h4
      _ ≤ gaussRateBound := by rw [one_mul]; exact integral_pow_four_le_gaussRateBound
      _ ≤ gaussRateBound ^ 2 := by nlinarith

/-- **Non-vacuity of `exists_multiplierSup_coupled_envelope_rate`, with an unbounded envelope
and `σ < b`**. Data i.i.d. standard Gaussian on `ℝ`; the infinite class `f_k(x) = θ_k x`,
`θ_k = 1/(k + 1)`, with the unbounded envelope `F = |x|`, VC type with constants `(6, 1)`;
`q = 8`, `σ = 1` (`P f_k² = θ_k² ≤ 1`) and `b = max(2, E X⁴, E|X|⁸) ≥ 2 > σ`
(`gaussRateBound`). The covariance of the class is `θ_j θ_k`, so the Gaussian process is
`G_k = θ_k ξ`, `ξ ∼ N(0, 1)`, and `Z̃ = sup_k G_k = max(ξ, 0)`; the net is `{0, …, m − 1}`,
`m = ⌈√n⌉`, with `L₂` radius at most `n^{-1/2} ≤ b n^{-1/2}`, and the Gaussian modulus along the
net is at most `n^{-1/2} |ξ|`, which exceeds `n^{-1/4}` with probability at most `n^{-1/2}`.
For every `0 < γ ≤ 1` and every large `n` there is `W ∼ max(ξ, 0)`, independent of the data,
with `P(|Zᵉ − W| > n^{-1/4} + envMultRateConst · envMultRate b 1 Lₙ γ 8 n)`
`≤ 2γ + 4/n + n^{-1/2}`, `Lₙ = rateComplexity ⌈√n⌉ n 6 1 ≤ 737 + 6 log n`. The radius tends
to `0` (`tendsto_envMultRate_example`). -/
theorem exists_multiplierSup_coupled_envelope_rate_example {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ W : ((Fin n → ℝ) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace (gaussianReal 0 1) n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
            ((gaussPi (Fin 1)).map fun ω' => max (ω' 0) 0) ∧
      (multiplierSpace (gaussianReal 0 1) n).real {ω | (√(√(n : ℝ)))⁻¹
          + envMultRateConst.{0} * envMultRate gaussRateBound 1
              (rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1) γ 8 n
          < |shiftedSup (fun _ : ℕ => (0 : ℝ))
              (fun k => multiplierProc ω.1.1 gaussRateClass k ω.1.2) - W ω|}
        ≤ 2 * γ + 4 / n + (√(n : ℝ))⁻¹ := by
  obtain ⟨N, hN⟩ := exists_nat_rateCondition_example
  refine ⟨N, fun n hNn => ?_⟩
  obtain ⟨hn, hnL⟩ := hN n hNn
  have : NeZero ⌈√(n : ℝ)⌉₊ := ⟨(ceil_sqrt_pos hn).ne'⟩
  have hb : 1 ≤ gaussRateBound := one_le_two.trans two_le_gaussRateBound
  have hL2 : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 1) := memLp_id_two_gauss.abs
  have hmq : ∫ x, |(|x|)| ^ (8 : ℝ) ∂gaussianReal 0 1 ≤ gaussRateBound ^ (8 : ℝ) :=
    integral_abs_rpow_eight_le_gaussRateBound.trans
      (Real.self_le_rpow_of_one_le hb (by norm_num))
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_multiplierSup_coupled_envelope_rate
    (μ := gaussianReal 0 1) (Q := gaussPi (Fin 1)) (κ := Fin 1) (p := ⌈√(n : ℝ)⌉₊)
    (f := gaussRateClass) measurable_gaussRateClass (F := fun x => |x|)
    continuous_abs.measurable (fun x => abs_nonneg x) abs_gaussRateClass_le hL2
    (q := 8) (by norm_num) (by linarith : (0 : ℝ) < gaussRateBound)
    integrable_abs_rpow_eight_gauss hmq zero_le_one hb
    (fun k => (gaussRateClass_moments k).1) (fun k => (gaussRateClass_moments k).2.1)
    (fun k => (gaussRateClass_moments k).2.2)
    (by norm_num : (1 : ℝ) ≤ 6) zero_le_one isVCType_gaussRateClass (c := fun _ => 0)
    (τ := rateNet _) (pr := rateProj _) (ε := 0) (fun _ => by simp) (rateMatrix _)
    (rateMatrix_mul_transpose_gauss _) (G := rateGaussProc)
    (measurable_rateGaussProc_net _).aemeasurable (map_rateGaussProc _)
    measurable_rateGaussSup.aemeasurable (D' := fun ω' => (√(n : ℝ))⁻¹ * |ω' 0|)
    (rateGaussProc_modulus hn) (r₂ := (√(√(n : ℝ)))⁻¹) (by positivity) (rateGauss_tail hn) hn
    (gaussRateClass_net hn) hnL hγ hγ1
  refine ⟨W, hW, by rw [hlaw, map_rateGaussSup], ?_⟩
  simpa only [mul_zero, zero_add] using hbad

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

/-- **The radius of `exists_multiplierSup_coupled_envelope_rate_example` tends to `0`**: for
fixed `γ > 0`, `n^{-1/4} + envMultRateConst · envMultRate b 1 Lₙ γ 8 n → 0` as `n → ∞`
(the rate is of order `(log n) n^{-3/8} γ^{-5/8} + (log n)^{3/4} n^{-1/4} γ^{-1/2}`). Together
with the probability bound `2γ + 4/n + n^{-1/2}`, for fixed `γ` this gives only
`limsup_n P(|Zᵉ − W| > ε') ≤ 2γ` for every `ε' > 0` (the coupling `W` depends on `γ`); a choice
`γ = γₙ → 0` slowly enough would give convergence in probability, which is not formalized. -/
theorem tendsto_envMultRate_example {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => (√(√(n : ℝ)))⁻¹ + envMultRateConst.{0} * envMultRate gaussRateBound 1
      (rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1) γ 8 n) atTop (𝓝 0) := by
  set b := gaussRateBound with hbdef
  have hb : 0 < b := lt_of_lt_of_le two_pos two_le_gaussRateBound
  set L : ℕ → ℝ := fun n => rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 with hLdef
  have hL0 : ∀ n, 0 ≤ L n := fun n => le_trans zero_le_one
    (one_le_rateComplexity (by norm_num : (0 : ℝ) ≤ 6) zero_le_one)
  have hv : Tendsto (fun n : ℕ => L n / (n : ℝ) ^ (3 / 8 : ℝ)) atTop (𝓝 0) :=
    tendsto_rateComplexity_div_rpow (by norm_num)
  have hu : Tendsto (fun n : ℕ => L n / (n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
    tendsto_rateComplexity_div_rpow (by norm_num)
  clear_value L
  -- the first term
  have hT1 : Tendsto (fun n : ℕ => envLevel b γ 8 n * L n / √((n : ℝ) * γ)) atTop
      (𝓝 (b / (γ ^ (1 / 8 : ℝ) * √γ) * 0)) := by
    refine (hv.const_mul (b / (γ ^ (1 / 8 : ℝ) * √γ))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : √(n : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn']; norm_num
    have hg : 0 < γ ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hγ _
    have h8 : 0 < (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hn' _
    have h38 : 0 < (n : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hn' _
    have hsγ : 0 < √γ := Real.sqrt_pos.2 hγ
    unfold envLevel
    rw [Real.sqrt_mul hn'.le, hs, Real.div_rpow hn'.le hγ.le]
    field_simp
  -- the second term
  have hT2 : Tendsto (fun n : ℕ => √(1 * b * L n * √(L n / n) / γ)) atTop
      (𝓝 (√(b / γ * (0 * √0)))) := by
    refine (((hu.mul hu.sqrt).const_mul (b / γ)).sqrt).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h3 : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn' _
    have hs : √(n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * √((n : ℝ) ^ (1 / 3 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le, ← Real.rpow_add hn']
      norm_num
    have hsn : 0 < √((n : ℝ) ^ (1 / 3 : ℝ)) := Real.sqrt_pos.2 h3
    congr 1
    rw [Real.sqrt_div' (L n) hn'.le, Real.sqrt_div' (L n) h3.le, hs]
    field_simp
  have hinv : Tendsto (fun n : ℕ => (√(√(n : ℝ)))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have h := hinv.add ((hT1.add hT2).const_mul envMultRateConst.{0})
  simp only [mul_zero, Real.sqrt_zero, add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [envMultRate, hLdef]

end Example

end CCKEnvelopeRates
end EmpiricalProcess
