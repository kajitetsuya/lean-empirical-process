/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ConditionalWeakConvergence
import EmpiricalProcess.Symmetrization.MultiplierCLT
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import EmpiricalProcess.Probability.LindebergFeller

/-!
# The conditional multiplier CLT and the wild bootstrap

van der Vaart and Wellner (2023): Lemma 2.9.5 (p. 270), Theorem 2.9.6 ((i) ⇒ (ii), first
clause, p. 271), and Theorem 3.7.13 (first assertion, p. 501) for i.i.d. weights
(Example 3.7.12, p. 501). Page numbers are printed pages (PDF page − 16 for all pages cited
here).

## Setting (the library's own encoding)

Data `X₀, X₁, …` are i.i.d. on `(Ω, μ)` with law `P` (`hP : μ.map (X 0) = P`). For data
`x : Fin n → 𝒳` and multipliers `ξ : Fin n → ℝ`, the multiplier process is the library's
`multProcCenteredLInf P hGi hG (fun i => (ξ i, x i)) = n^{-1/2} ∑ ξᵢ (δ_{xᵢ} − P) ∈ ℓ^∞(𝓕)`. It is
linear, hence continuous, in `ξ`, so for i.i.d. multipliers with law `Q` its conditional law
given the data is the Borel measure `multCondLaw P hGi hG Q x` on `ℓ^∞(𝓕)`, and the book's
`sup_{h ∈ BL₁} |E_ξ h(𝔾'ₙ) − E h(𝔾)|` is `dBL (multCondLaw … x) ν` (also in the product-space
form `condBLDist`, `condBLDist_multProcCenteredLInf`). As the book remarks (p. 272), no
measurability in the data is needed for this, and the probabilities of events in `ω` are outer
probabilities. The weighted bootstrap `Ĝₙ = n^{-1/2} ∑ (Wᵢ − W̄) δ_{Xᵢ}` (§3.7.2, p. 500) with
i.i.d. weights has conditional law `wildCondLaw`.

## Main results

* `tendsto_prod_charFun`, `ae_tendsto_multMeanLaw`: **Lemma 2.9.5** (conditional CLT for
  multiplier means of i.i.d. vectors, almost surely), with variance `σ² = ∫ ξ² dQ`.
* `exists_eventually_measure_lintegral_osc_multCondLaw_le`: conditional asymptotic
  equicontinuity in probability, from the multiplier inequality (Lemma 2.9.1,
  `limsup_weightedMean_le`).
* `tendsto_measure_dBL_map_coordVec_multCondLaw`: marginal convergence in probability.
* `tendsto_measure_dBL_multCondLaw`, `multiplier_condWeakConvOuterProb`: **Theorem 2.9.6,
  first clause**, `P*(d_BL(L(𝔾'ₙ | X), ν) > ε) → 0`, for a general limit `ν` = law of `σ 𝔾`.
* `exists_weakConv_and_tendsto_measure_dBL_multCondLaw`,
  `IsDonskerL2.exists_tendsto_measure_dBL_multCondLaw`: for Donsker classes, with the Brownian
  bridge `ν` produced by the library's Donsker theorem, both conditional laws converge to the law
  `ν ∘ (σ ·)⁻¹` of `σ 𝔾` (`multivariateGaussian_map_const_smul`); `σ = 1` is the book's form.
* `tendsto_measure_dBL_wildCondLaw`, `tendsto_measure_dBL_wildCondLaw_of_mean`,
  `wildCondLaw_map_sub`: **Theorem 3.7.13** (first assertion) for i.i.d. weights `W` of any mean
  with `‖W − EW‖_{2,1} < ∞` (Example 3.7.12); the limit is the law of `c 𝔾`, `c² = var W`. The
  extra hypothesis is `‖ℙₙ − P‖_𝓕 →P* 0`, supplied from asymptotic tightness of `𝔾ₙ` by
  `tendsto_measure_inv_sqrt_mul_norm_lt`.
* `exists_tendsto_measure_dBL_multCondLaw_ratHalfLine`: non-vacuity (rational half-line
  indicators, any `P` on `ℝ`, two-point multipliers `±c`, i.e. wild weights `m ± c`, limit
  `|c| 𝔾`).

## Deviations from the book

* As in the library's bootstrap theorems, the Donsker property is used in the form of finite
  `L₂(P)`-nets, the Rademacher equicontinuity `hrad` (derived from `haec` in the Donsker
  corollaries), pointwise measurability (Example 2.3.4) and an envelope `G ∈ L₂(P)`; the book
  assumes only that `𝓕` is Donsker.
* Variance one is generalized to `σ² = ∫ ξ² dQ` (finite by `‖ξ‖_{2,1} < ∞`); the limit then has
  covariance `σ² cov(f(X), g(X))` (hypothesis `hνm`).
* The book reduces to `Pf = 0`; here the oscillation of the centered process is bounded by that
  of `n^{-1/2} ∑ ξᵢ δ_{Xᵢ}` on `𝓕_δ` plus `δ |n^{-1/2} ∑ ξᵢ|`, and `E|n^{-1/2} ∑ ξᵢ| ≤ 1 + σ²`
  (`lintegral_ofReal_abs_inv_sqrt_sum_le`; the bound is the library's own).
* Lemma 2.9.5: the book cites the Lindeberg CLT; here the product of characteristic functions is
  compared directly with the Gaussian one (`norm_prod_sub_prod_le_sum_of_norm_le_one`,
  `Probability/LindebergFeller.lean`).
* Theorem 3.7.13 is proved only for i.i.d. weights, by comparison with the multiplier process
  (`dBL_wildCondLaw_le`) and `‖ℙₙ − P‖_𝓕 →P* 0`, not by the book's route. The Lean statement
  needs neither nonnegative weights nor `c² > 0` (both are assumed in §3.7.2), but it fixes one
  weight law for all `n`, whereas Example 3.7.12 and conditions (3.7.8) allow the law of
  `(Wₙ₁, …, Wₙₙ)` to depend on `n`.
* Lemma 2.9.5 is stated with `E Y = 0` and the covariance matrix, as in the book; the variant
  with the second-moment matrix for uncentred `Y` is not stated.

## Not in this file

* The **second clauses** (asymptotic measurability of `𝔾'ₙ`, Theorem 2.9.6 (ii), and of `Ĝₙ`
  jointly in data and weights; see `multiplier_condWeakConvOuterProb`) and the almost sure
  Theorem 2.9.7 are proved elsewhere. Both clauses of Theorem 2.9.6 and its converse are in
  `Bootstrap/DonskerPoissonMultiplier.lean`, `Bootstrap/DonskerFiniteEnvelopeConverse.lean` and
  `Bootstrap/DonskerFiniteEnvelopeIff.lean`; Theorem 2.9.7 (both clauses, both directions) is in
  `Bootstrap/MultiplierAlmostSure.lean` and `Bootstrap/MultiplierAlmostSureConverse.lean`.
  For Theorem 3.7.13 the measurability clause
  `E_W h(Ĝₙ)* − E_W h(Ĝₙ)_* → 0` and the almost sure and outer almost sure parts are proved
  elsewhere: `condAsymptoticallyMeasurableAS_exchProc`, `ae_tendsto_dBL_exchCondLaw`
  (`Statistics/ExchangeableBootstrapAS.lean`) and `tendstoOuterAS_dBL_exchCondLaw`,
  `prodCondWeakConvOuterAS_exchProc` (`Statistics/ExchangeableBootstrapOuterAS.lean`).
* The converse (ii) ⇒ (i) of Theorem 2.9.6 (in `Bootstrap/DonskerFiniteEnvelopeConverse.lean`).
* Theorem 3.7.13 for **exchangeable, non-i.i.d. weights** is not in this file; it is in
  `Statistics/ExchangeableBootstrap*.lean`. The first assertion is
  `tendsto_measure_dBL_exchCondLaw` (`Statistics/ExchangeableBootstrap.lean`, given `RankCLT`,
  which is proved as `rankCLT`; `_unconditional` versions in
  `Statistics/ExchangeableBootstrapRank.lean`). Lemma 3.7.15 is `tendsto_rankCharFun` and
  `tendsto_integral_exp_exchangeable`, in characteristic-function form, via Hájek's rank CLT
  (Proposition A.5.3, `rankCLT`). In place of Lemma 3.7.7 the library uses the multiplier
  inequality for fixed weights in `tendsto_measure_dBL_exchCondLaw`, and the exchangeable
  multiplier inequality given the data `exchSupMean_le`
  (`Statistics/ExchangeableBootstrapPermutation.lean`) for the almost sure clause. Lemma 3.7.7
  in the book's form is `outerLIntegral_exchMultiplier_fixed_le` and
  `outerLIntegral_exchMultiplier_le` (`Bootstrap/ExchangeableMultiplier.lean`). Proposition
  A.1.10 is `hoeffding_avg_le`, `hoeffding_card_smul_sum_le`
  (`Statistics/PermutationProcess.lean`). The conditions (3.7.8) enter in the library's form
  (the layer condition `hlay` implied by the first condition,
  `lintegral_layerWeight_centeredWeights_le`; `tendsto_measure_exists_sq_gt` for the second).
  The examples: without replacement and the delete-`hₙ` jackknife (Example 3.7.14,
  `withoutReplacementWeights_conditions`,
  `exists_tendsto_measure_dBL_withoutReplacement_ratHalfLine`);
  multinomial weights (Example 3.7.10, `efronWeightLaw_conditions`,
  `IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_efron`); renormalized i.i.d. weights
  (Example 3.7.9, `bayesWeightLaw_conditions`,
  `IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_bayes`); multinomial subsampling
  (Example 3.7.11, `subsampleWeightLaw_conditions`,
  `IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_subsample`). Lemma 3.7.6
  (Poissonization) is `unifAvg_efronSum_le_four_mul_poisson` (`Bootstrap/Poissonization.lean`),
  and Lemma 3.7.7 in the book's form is in `Bootstrap/ExchangeableMultiplier.lean`; neither is
  used in the proofs here. The multinomial case is also
  covered by the library's Efron bootstrap theorems (`Bootstrap/InProbability.lean`,
  `Bootstrap/Donsker.lean`). The renormalized i.i.d. weights of Example 3.7.9 (`Wᵢ = Yᵢ / Ȳ`,
  the Bayesian bootstrap) are also reduced to the wild bootstrap of this file by a ratio
  argument (the process is `Ȳ⁻¹` times the wild process of the `Yᵢ`, and `Ȳ → E Y` in
  probability over the weights) in `Statistics/BayesianBootstrap.lean`
  (`tendsto_measure_dBL_bayesCondLaw`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Products of characteristic functions -/

section Deterministic

/-- Second-order expansion of the characteristic function of a centered law with finite second
moment: `φ(t) = 1 − σ² t²/2 + o(t²)`, `σ² = ∫ x² dQ`. -/
theorem charFun_sub_one_add_isLittleO {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (h2 : MemLp id 2 Q) (h0 : ∫ x, x ∂Q = 0) :
    (fun t : ℝ => charFun Q t - (1 - ((∫ x, x ^ 2 ∂Q : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) =o[𝓝 0]
      fun t => t ^ 2 := by
  have hT := taylorWithinEval_charFun_two_zero (P := Q) (X := id) measurable_id.aemeasurable
    (by simpa using h2)
  have h := taylor_isLittleO_univ (f := charFun Q) (x₀ := 0) (n := 2) (contDiff_charFun h2)
  simp only [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => rfl)
  rw [Measure.map_id] at hT
  dsimp only
  rw [hT t]
  simp only [id_eq, Pi.pow_apply, h0, ofReal_zero, zero_mul]
  ring

/-- **Product limit for characteristic functions** (the Lindeberg step of Lemma 2.9.5,
p. 270): for a centered law `Q` with `σ² = ∫ x² dQ < ∞` and a triangular array `s n i` with
`∑ᵢ (s n i)² → V` and `maxᵢ |s n i| → 0`, `∏ᵢ φ_Q(s n i) → exp(−σ² V / 2)`. -/
theorem tendsto_prod_charFun {Q : Measure ℝ} [IsProbabilityMeasure Q] (h2 : MemLp id 2 Q)
    (h0 : ∫ x, x ∂Q = 0) {s : (n : ℕ) → Fin n → ℝ} {V : ℝ}
    (hsq : Tendsto (fun n => ∑ i, s n i ^ 2) atTop (𝓝 V))
    (hmax : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, |s n i| ≤ δ) :
    Tendsto (fun n => ∏ i, charFun Q (s n i)) atTop
      (𝓝 (exp (-(((∫ x, x ^ 2 ∂Q) * V : ℝ) : ℂ) / 2))) := by
  set σ2 := ∫ x, x ^ 2 ∂Q with hσ2
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun x => sq_nonneg x
  set e : ℝ → ℂ := fun u => exp (-((σ2 * u ^ 2 : ℝ) : ℂ) / 2) with he
  have hE : Tendsto (fun n => ∏ i, e (s n i)) atTop (𝓝 (exp (-((σ2 * V : ℝ) : ℂ) / 2))) := by
    have heq : ∀ n, ∏ i, e (s n i) = exp (-((σ2 * ∑ i, s n i ^ 2 : ℝ) : ℂ) / 2) := by
      intro n
      rw [he, ← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    simp_rw [heq]
    refine (Complex.continuous_exp.tendsto _).comp ?_
    exact (((continuous_ofReal.tendsto _).comp (hsq.const_mul σ2)).neg.div_const 2)
  have hnorm_e : ∀ u, ‖e u‖ ≤ 1 := fun u => by
    rw [he, Complex.norm_exp]
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ σ2 * u ^ 2 := mul_nonneg hσ0 (sq_nonneg u)
    simp only [neg_div, neg_re, div_ofNat_re, ofReal_re]
    linarith
  have hD : Tendsto (fun n => ∏ i, charFun Q (s n i) - ∏ i, e (s n i)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set C := |V| + 1 with hC
    have hC0 : 0 < C := by positivity
    have hb : ∀ᶠ n in atTop, ∑ i, s n i ^ 2 < C :=
      hsq.eventually (gt_mem_nhds (by linarith [le_abs_self V]))
    set c := ε / (2 * C) with hc
    have hc0 : 0 < c := by positivity
    have hT := (charFun_sub_one_add_isLittleO h2 h0).def hc0
    obtain ⟨η₁, hη₁, hT'⟩ := Metric.eventually_nhds_iff.1 hT
    -- `η` small enough for the Taylor bound and for the exponential bound
    obtain ⟨η, hη, hηη₁, hηe, hη1⟩ : ∃ η : ℝ, 0 < η ∧ η < η₁ ∧ σ2 ^ 2 * η ^ 2 / 4 ≤ c ∧
        σ2 * η ^ 2 / 2 ≤ 1 := by
      have h1 : Tendsto (fun η : ℝ => σ2 ^ 2 * η ^ 2 / 4) (𝓝 0) (𝓝 0) := by
        have : Continuous fun η : ℝ => σ2 ^ 2 * η ^ 2 / 4 := by fun_prop
        simpa using this.tendsto 0
      have h2' : Tendsto (fun η : ℝ => σ2 * η ^ 2 / 2) (𝓝 0) (𝓝 0) := by
        have : Continuous fun η : ℝ => σ2 * η ^ 2 / 2 := by fun_prop
        simpa using this.tendsto 0
      have hev := ((h1.eventually (ge_mem_nhds hc0)).and
        ((h2'.eventually (ge_mem_nhds one_pos)).and (gt_mem_nhds hη₁))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      obtain ⟨η, ⟨hη1, hη2, hη3⟩, hη0⟩ := (hev.and self_mem_nhdsWithin).exists
      exact ⟨η, hη0, hη3, hη1, hη2⟩
    filter_upwards [hb, hmax η hη] with n hbn hmn
    rw [dist_zero_right]
    have hterm : ∀ i, ‖charFun Q (s n i) - e (s n i)‖ ≤ 2 * c * s n i ^ 2 := by
      intro i
      have hsi : dist (s n i) 0 < η₁ := by
        rw [Real.dist_eq, sub_zero]
        exact (hmn i).trans_lt hηη₁
      have hA := hT' hsi
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hA
      have hx : ‖(-((σ2 * s n i ^ 2 : ℝ) : ℂ) / 2)‖ ≤ 1 := by
        rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hσ0 (sq_nonneg _))]
        simp only [Complex.norm_ofNat]
        have : s n i ^ 2 ≤ η ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmn i) 2
        nlinarith
      have hB := Complex.norm_exp_sub_one_sub_id_le hx
      have hB' : ‖e (s n i) - (1 - ((σ2 : ℝ) : ℂ) * ((s n i : ℝ) : ℂ) ^ 2 / 2)‖ ≤
          c * s n i ^ 2 := by
        have heq : e (s n i) - (1 - ((σ2 : ℝ) : ℂ) * ((s n i : ℝ) : ℂ) ^ 2 / 2) =
            exp (-((σ2 * s n i ^ 2 : ℝ) : ℂ) / 2) - 1 - (-((σ2 * s n i ^ 2 : ℝ) : ℂ) / 2) := by
          rw [he]; push_cast; ring
        rw [heq]
        refine hB.trans ?_
        rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hσ0 (sq_nonneg _))]
        simp only [Complex.norm_ofNat]
        have h4 : s n i ^ 2 ≤ η ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmn i) 2
        calc (σ2 * s n i ^ 2 / 2) ^ 2 = σ2 ^ 2 * s n i ^ 2 / 4 * s n i ^ 2 := by ring
          _ ≤ σ2 ^ 2 * η ^ 2 / 4 * s n i ^ 2 := by gcongr
          _ ≤ c * s n i ^ 2 := by gcongr
      calc ‖charFun Q (s n i) - e (s n i)‖
          ≤ ‖charFun Q (s n i) - (1 - ((σ2 : ℝ) : ℂ) * ((s n i : ℝ) : ℂ) ^ 2 / 2)‖ +
            ‖e (s n i) - (1 - ((σ2 : ℝ) : ℂ) * ((s n i : ℝ) : ℂ) ^ 2 / 2)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _ |>.trans
            (by rw [norm_sub_rev (1 - _) (e _)])
        _ ≤ c * s n i ^ 2 + c * s n i ^ 2 := add_le_add hA hB'
        _ = 2 * c * s n i ^ 2 := by ring
    calc ‖∏ i, charFun Q (s n i) - ∏ i, e (s n i)‖ ≤ ∑ i, ‖charFun Q (s n i) - e (s n i)‖ :=
          norm_prod_sub_prod_le_sum_of_norm_le_one _ (fun i _ => norm_charFun_le_one _)
            fun i _ => hnorm_e _
      _ ≤ ∑ i, 2 * c * s n i ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = 2 * c * ∑ i, s n i ^ 2 := (Finset.mul_sum _ _ _).symm
      _ < 2 * c * C := by gcongr
      _ = ε := by rw [hc]; field_simp
  have := hD.add hE
  simp only [sub_add_cancel, zero_add] at this
  exact this

end Deterministic

/-! ### The multiplier mean of finite-dimensional vectors (Lemma 2.9.5) -/

section MultMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- The law of the multiplier mean `n^{-1/2} ∑_{i<n} ξᵢ yᵢ` of fixed vectors `y₀, …, y_{n−1}`
when `ξ₁, …, ξₙ` are i.i.d. with law `Q` (the conditional law of the multiplier mean given the
data, §2.9, p. 270). -/
noncomputable def multMeanLaw (Q : Measure ℝ) (y : ℕ → E) (n : ℕ) : Measure E :=
  (Measure.pi fun _ : Fin n => Q).map fun ξ => (√(n : ℝ))⁻¹ • ∑ i : Fin n, ξ i • y i

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem continuous_weightedSum {n : ℕ} (y : Fin n → E) :
    Continuous fun ξ : Fin n → ℝ => ∑ i, ξ i • y i :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

instance (Q : Measure ℝ) [IsProbabilityMeasure Q] (y : ℕ → E) (n : ℕ) :
    IsProbabilityMeasure (multMeanLaw Q y n) :=
  (Measure.isProbabilityMeasure_map_iff
    ((continuous_weightedSum (fun i : Fin n => y i)).const_smul _).measurable.aemeasurable).2
    inferInstance

/-- The characteristic function of a weighted sum of fixed vectors with i.i.d. weights:
`E exp(i⟪∑ ξᵢ yᵢ, t⟫) = ∏ᵢ φ_Q(⟪yᵢ, t⟫)`. -/
theorem charFun_map_weightedSum (Q : Measure ℝ) [IsProbabilityMeasure Q] {n : ℕ}
    (y : Fin n → E) (t : E) :
    charFun ((Measure.pi fun _ : Fin n => Q).map fun ξ => ∑ i, ξ i • y i) t =
      ∏ i, charFun Q ⟪y i, t⟫ := by
  rw [charFun_apply, integral_map (continuous_weightedSum y).measurable.aemeasurable
    (by fun_prop)]
  have h : ∀ ξ : Fin n → ℝ, exp (⟪∑ i, ξ i • y i, t⟫ * I) =
      ∏ i, exp (((ξ i * ⟪y i, t⟫ : ℝ) : ℂ) * I) := by
    intro ξ
    rw [sum_inner, ofReal_sum, Finset.sum_mul, exp_sum]
    simp only [inner_smul_left, conj_trivial]
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (f := fun i (x : ℝ) => exp (((x * ⟪y i, t⟫ : ℝ) : ℂ) * I))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [charFun_apply_real]
  congr 1
  funext x
  push_cast
  ring_nf

theorem charFun_multMeanLaw (Q : Measure ℝ) [IsProbabilityMeasure Q] (y : ℕ → E) (n : ℕ)
    (t : E) :
    charFun (multMeanLaw Q y n) t = ∏ i : Fin n, charFun Q ((√(n : ℝ))⁻¹ * ⟪y i, t⟫) := by
  have h : (fun ξ : Fin n → ℝ => (√(n : ℝ))⁻¹ • ∑ i : Fin n, ξ i • y i) =
      fun ξ => ∑ i : Fin n, ξ i • ((√(n : ℝ))⁻¹ • y i) := by
    funext ξ
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [multMeanLaw, h, charFun_map_weightedSum]
  simp only [inner_smul_left, conj_trivial]

end MultMean

section Euclidean

variable {k : ℕ}

/-- **Pathwise conditional multiplier CLT** (proof of Lemma 2.9.5, p. 270): if the empirical
second moments `n⁻¹ ∑_{i<n} yᵢⱼ yᵢₗ` converge to `M j l`, then the characteristic function of
`multMeanLaw Q y n` converges to `exp(−σ² ∑_{j,l} tⱼ tₗ M j l / 2)`, `σ² = ∫ x² dQ`, for every
`t`, for a centered `Q` with a finite second moment. -/
theorem tendsto_charFun_multMeanLaw {Q : Measure ℝ} [IsProbabilityMeasure Q] (h2 : MemLp id 2 Q)
    (h0 : ∫ x, x ∂Q = 0) {y : ℕ → EuclideanSpace ℝ (Fin k)} {M : Fin k → Fin k → ℝ}
    (hM : ∀ j l, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, y i j * y i l) atTop
      (𝓝 (M j l)))
    (t : EuclideanSpace ℝ (Fin k)) :
    Tendsto (fun n => charFun (multMeanLaw Q y n) t) atTop
      (𝓝 (exp (-(((∫ x, x ^ 2 ∂Q) * ∑ j, ∑ l, t j * t l * M j l : ℝ) : ℂ) / 2))) := by
  simp_rw [charFun_multMeanLaw]
  set s : (n : ℕ) → Fin n → ℝ := fun n i => (√(n : ℝ))⁻¹ * ⟪y i, t⟫ with hs
  refine tendsto_prod_charFun (s := s) h2 h0 ?_ ?_
  · set q : ℕ → ℝ := fun n => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ⟪y i, t⟫ ^ 2 with hq_def
    have hq : Tendsto q atTop (𝓝 (∑ j, ∑ l, t j * t l * M j l)) := by
      have : q = fun n : ℕ => ∑ j, ∑ l, t j * t l *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, y i j * y i l) := by
        funext n
        simp only [q, inner_sq_eq_sum]
        calc (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ j, ∑ l, t j * t l * (y i j * y i l)
            = ∑ i ∈ Finset.range n, ∑ j, ∑ l, (n : ℝ)⁻¹ * (t j * t l * (y i j * y i l)) := by
              simp only [Finset.mul_sum]
          _ = ∑ j, ∑ i ∈ Finset.range n, ∑ l, (n : ℝ)⁻¹ * (t j * t l * (y i j * y i l)) :=
              Finset.sum_comm
          _ = ∑ j, ∑ l, ∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * (t j * t l * (y i j * y i l)) :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = _ := by
              simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun l _ => (hM j l).const_mul _
    refine hq.congr fun n => ?_
    simp only [hq_def, hs]
    rw [← Fin.sum_univ_eq_sum_range (fun i => ⟪y i, t⟫ ^ 2) n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  · intro δ hδ
    have hnorm : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖y i‖ ^ 2) atTop
        (𝓝 (∑ j, M j j)) := by
      have : (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖y i‖ ^ 2) = fun n : ℕ =>
          ∑ j, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, y i j * y i j := by
        funext n
        simp_rw [EuclideanSpace.real_norm_sq_eq]
        simp only [sq, Finset.mul_sum]
        exact Finset.sum_comm
      rw [this]
      exact tendsto_finsetSum _ fun j _ => hM j j
    set C := ‖t‖ ^ 2 + 1 with hC_def
    have hC : 0 < C := by positivity
    set η := δ ^ 2 / C with hη_def
    have hη : 0 < η := by positivity
    have hA := eventually_forall_lt_le_mul (fun n => sq_nonneg ‖y n‖) hnorm hη
    filter_upwards [hA, eventually_gt_atTop 0] with n hA hn i
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h5 : |⟪y i, t⟫| ≤ ‖y i‖ * ‖t‖ := abs_real_inner_le_norm _ _
    have h8 : s n i ^ 2 ≤ δ ^ 2 := by
      have h9 : s n i ^ 2 ≤ (n : ℝ)⁻¹ * (‖y i‖ ^ 2 * ‖t‖ ^ 2) := by
        simp only [hs]
        rw [mul_pow, inv_pow, Real.sq_sqrt hn'.le, ← mul_pow, ← sq_abs ⟪y i, t⟫]
        gcongr
      calc s n i ^ 2 ≤ (n : ℝ)⁻¹ * (‖y i‖ ^ 2 * ‖t‖ ^ 2) := h9
        _ ≤ (n : ℝ)⁻¹ * (η * n * ‖t‖ ^ 2) := by gcongr; exact hA i i.2
        _ = δ ^ 2 * (‖t‖ ^ 2 / C) := by rw [hη_def]; field_simp
        _ ≤ δ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) ((div_le_one hC).2 (by linarith))
    exact abs_le_of_sq_le_sq h8 hδ.le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Lemma 2.9.5** (p. 270), with variance `σ² = ∫ x² dQ` in place of `1`: let `Y₀, Y₁, …` be
i.i.d. random vectors in `ℝᵏ` with `E Y₀ = 0` and `E‖Y₀‖² < ∞`, and let `Q` be a centered law with
a finite second moment. For almost every `ω`, the conditional law `multMeanLaw Q (Y · ω) n` of
`n^{-1/2} ∑_{i<n} ξᵢ Yᵢ(ω)` given the data converges weakly to `N(0, σ² cov Y₀)`. The book's proof
invokes the Lindeberg CLT; here the product of characteristic functions is compared directly with
the Gaussian one (`tendsto_prod_charFun`). Mutual independence is assumed, as in the book, though
only the strong law of large numbers is used. -/
theorem ae_tendsto_multMeanLaw [IsProbabilityMeasure μ] (Y : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (h2 : MemLp (Y 0) 2 μ)
    (hmean : μ[Y 0] = 0) {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ2 : MemLp id 2 Q)
    (hQ0 : ∫ x, x ∂Q = 0) :
    ∀ᵐ ω ∂μ, Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin k)))
      (fun n => ⟨multMeanLaw Q (fun i => Y i ω) n, inferInstance⟩) atTop
      (𝓝 ⟨multivariateGaussian 0 ((∫ x, x ^ 2 ∂Q) • covMatrix μ (Y 0)), inferInstance⟩) := by
  have hσ0 : 0 ≤ ∫ x, x ^ 2 ∂Q := integral_nonneg fun x => sq_nonneg x
  have hS := (posSemidef_covMatrix h2).smul hσ0
  have hc : ∀ j, MemLp (fun ω => Y 0 ω j) 2 μ := fun j => h2.eval_piLp j
  have hB : ∀ j l, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ •
      ∑ i ∈ Finset.range n, Y i ω j * Y i ω l) atTop (𝓝 μ[fun ω => Y 0 ω j * Y 0 ω l]) := by
    intro j l
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin k) => x j * x l := by fun_prop
    exact strong_law_ae (fun i ω => Y i ω j * Y i ω l) ((hc j).integrable_mul (hc l))
      (fun i i' hii' => (hind.comp (fun _ x => x j * x l) fun _ => hm).indepFun hii')
      fun i => (hid i).comp hm
  filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 (hB j)] with ω hω2
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk]
  rw [charFun_multivariateGaussian hS, inner_zero_right, Matrix.smul_mulVec,
    dotProduct_smul, dotProduct_covMatrix_mulVec h2 t, hmean, inner_zero_left]
  convert tendsto_charFun_multMeanLaw hQ2 hQ0 (y := fun i => Y i ω)
    (fun j l => by simpa only [smul_eq_mul] using hω2 j l) t using 3
  push_cast [smul_eq_mul]
  ring

end Euclidean

/-! ### The conditional law of the multiplier process -/

section Process

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- For fixed data `x`, the multiplier process is linear in the multipliers. -/
theorem isLinearMap_multProcCenteredLInf (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳) :
    IsLinearMap ℝ fun ξ : Fin n → ℝ => multProcCenteredLInf P hGi hG (fun i => (ξ i, x i)) := by
  refine ⟨fun a b => ?_, fun c a => ?_⟩
  · ext f
    simp only [FunLike.coe_add, Pi.add_apply, multProcCenteredLInf_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, mul_add]
  · ext f
    simp only [FunLike.coe_smul, Pi.smul_apply, multProcCenteredLInf_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem continuous_multProcCenteredLInf_weights (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳) :
    Continuous fun ξ : Fin n → ℝ => multProcCenteredLInf P hGi hG (fun i => (ξ i, x i)) :=
  ((isLinearMap_multProcCenteredLInf hGi hG x).mk' _).continuous_of_finiteDimensional

/-- **The conditional law of the multiplier process given the data** `x : Fin n → 𝒳`: the law
of `𝔾'ₙ = n^{-1/2} ∑ᵢ ξᵢ (δ_{xᵢ} − P)` in `ℓ^∞(𝓕)` when `ξ₁, …, ξₙ` are i.i.d. with law `Q`
(§2.9, p. 271; the book's `E_ξ h(𝔾'ₙ)` is `∫ h d(multCondLaw P hGi hG Q x)`, see
`condBLDist_multProcCenteredLInf`). -/
noncomputable def multCondLaw (P : Measure 𝒳) (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) {n : ℕ} (x : Fin n → 𝒳) :
    Measure (LInf 𝓕) :=
  (Measure.pi fun _ : Fin n => Q).map fun ξ => multProcCenteredLInf P hGi hG (fun i => (ξ i, x i))

instance (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] {n : ℕ} (x : Fin n → 𝒳) :
    IsProbabilityMeasure (multCondLaw P hGi hG Q x) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_multProcCenteredLInf_weights hGi hG x).measurable.aemeasurable).2 inferInstance

omit [MeasurableSpace 𝒳] in
/-- The product-space form `sup_{h ∈ BL₁} |E_ξ h(𝔾'ₙ) − ∫ h dL|` of Theorem 2.9.6 equals the
bounded Lipschitz distance of `multCondLaw`. -/
theorem condBLDist_multProcCenteredLInf {Ω : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) {n : ℕ}
    (x : Ω → Fin n → 𝒳) (L : Measure (LInf 𝓕)) (ω : Ω) :
    condBLDist (Measure.pi fun _ : Fin n => Q)
      (fun ω ξ => multProcCenteredLInf P hGi hG (fun i => (ξ i, x ω i))) L ω =
      dBL (multCondLaw P hGi hG Q (x ω)) L :=
  condBLDist_eq_dBL (continuous_multProcCenteredLInf_weights hGi hG (x ω)).measurable.aemeasurable L

/-- `|P h| ≤ δ` when `‖h‖_{P,2} < δ`, for a probability measure `P`. -/
theorem abs_integral_le_of_eLpNorm_lt [IsProbabilityMeasure P] {h : 𝒳 → ℝ} (hh : MemLp h 2 P)
    {δ : ℝ} (hδ : 0 < δ) (hlt : eLpNorm h 2 P < ENNReal.ofReal δ) : |∫ x, h x ∂P| ≤ δ := by
  have h1 := integral_sq_lt_of_eLpNorm_lt hh hδ hlt
  have h2 : (∫ x, h x ∂P) ^ 2 ≤ ∫ x, h x ^ 2 ∂P := by
    have := variance_nonneg h P
    rw [variance_eq_sub hh] at this
    simpa [sub_nonneg] using this
  exact abs_le_of_sq_le_sq (h2.trans h1.le) hδ.le

/-- **The oscillation of the multiplier process** at multipliers `ξ` and data `x`: for
`‖s − t‖_{P,2} < δ`, `𝔾'ₙ s − 𝔾'ₙ t = n^{-1/2} ∑ ξᵢ (s − t)(xᵢ) − (n^{-1/2} ∑ ξᵢ) P(s − t)` and
`|P(s − t)| ≤ δ`, so `osc_δ(𝔾'ₙ) ≤ ‖n^{-1/2} ∑ ξᵢ δ_{xᵢ}‖_{𝓕_δ} + δ |n^{-1/2} ∑ ξᵢ|`. -/
theorem ofReal_oscSup_multProcCenteredLInf_le [IsProbabilityMeasure P] (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (δ : ℝ) {n : ℕ}
    (x : Fin n → 𝒳) (ξ : Fin n → ℝ) :
    ENNReal.ofReal (oscSup (l2Dist P 𝓕) δ (multProcCenteredLInf P hGi hG (fun i => (ξ i, x i))))
      ≤ supAbs (pairDiff 𝓕 P δ) (fun h => (√(n : ℝ))⁻¹ * ∑ i, ξ i * h (x i)) +
        ENNReal.ofReal (δ * |(√(n : ℝ))⁻¹ * ∑ i, ξ i|) := by
  refine ofReal_oscSup_le fun s t hst => ?_
  have hδ : 0 < δ := ENNReal.toReal_nonneg.trans_lt hst
  have hst2 : MemLp ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P := (hf2 s s.2).sub (hf2 t t.2)
  have hlt : eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal hst2.eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 hst
  have hmem : ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) ∈ pairDiff 𝓕 P δ := ⟨s, s.2, t, t.2, hlt, rfl⟩
  have hP := abs_integral_le_of_eLpNorm_lt hst2 hδ hlt
  have hsi := (hf2 s s.2).integrable one_le_two
  have hti := (hf2 t t.2).integrable one_le_two
  have heq : multProcCenteredLInf P hGi hG (fun i => (ξ i, x i)) s -
      multProcCenteredLInf P hGi hG (fun i => (ξ i, x i)) t =
      (√(n : ℝ))⁻¹ * ∑ i, ξ i * ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) (x i) -
        ((√(n : ℝ))⁻¹ * ∑ i, ξ i) * ∫ z, ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) z ∂P := by
    simp only [multProcCenteredLInf_apply, Pi.sub_apply]
    rw [integral_sub hsi hti]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [heq]
  have key : ∀ a b c : ℝ, |c| ≤ δ → |a - b * c| ≤ |a| + δ * |b| := fun a b c hc => by
    calc |a - b * c| ≤ |a| + |b * c| := abs_sub _ _
      _ = |a| + |b| * |c| := by rw [abs_mul]
      _ ≤ |a| + |b| * δ := by gcongr
      _ = |a| + δ * |b| := by ring
  have hsup : ENNReal.ofReal |(√(n : ℝ))⁻¹ * ∑ i, ξ i * ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) (x i)| ≤
      supAbs (pairDiff 𝓕 P δ) (fun h => (√(n : ℝ))⁻¹ * ∑ i, ξ i * h (x i)) := by
    unfold supAbs
    exact le_iSup₂_of_le (f := fun (h : 𝒳 → ℝ) (_ : h ∈ pairDiff 𝓕 P δ) => ENNReal.ofReal
      |(√(n : ℝ))⁻¹ * ∑ i, ξ i * h (x i)|) ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) hmem le_rfl
  have h1 := key ((√(n : ℝ))⁻¹ * ∑ i, ξ i * ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) (x i))
    ((√(n : ℝ))⁻¹ * ∑ i, ξ i) _ hP
  have h2 := ENNReal.ofReal_le_ofReal h1
  have h3 := ENNReal.ofReal_add_le (p := |(√(n : ℝ))⁻¹ * ∑ i, ξ i *
    ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) (x i)|) (q := δ * |(√(n : ℝ))⁻¹ * ∑ i, ξ i|)
  have h4 := add_le_add_left hsup (ENNReal.ofReal (δ * |(√(n : ℝ))⁻¹ * ∑ i, ξ i|))
  exact h2.trans (h3.trans h4)

/-- **The oscillation term of the conditional law**: `∫_* min(2, osc_δ) d L(𝔾'ₙ | x) ≤
E_ξ ‖n^{-1/2} ∑ ξᵢ δ_{xᵢ}‖_{𝓕_δ} + δ E_ξ |n^{-1/2} ∑ ξᵢ|`. -/
theorem lintegral_osc_multCondLaw_le [IsProbabilityMeasure P] (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (Q : Measure ℝ) (δ : ℝ)
    {n : ℕ} (x : Fin n → 𝒳) :
    ∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) δ z)) ∂(multCondLaw P hGi hG Q x) ≤
      ∫⁻ ξ, supAbs (pairDiff 𝓕 P δ) (fun h => (√(n : ℝ))⁻¹ * ∑ i, ξ i * h (x i))
        ∂(Measure.pi fun _ : Fin n => Q) +
      ∫⁻ ξ, ENNReal.ofReal (δ * |(√(n : ℝ))⁻¹ * ∑ i, ξ i|) ∂(Measure.pi fun _ : Fin n => Q) := by
  have hm : Measurable fun ξ : Fin n → ℝ => ENNReal.ofReal (δ * |(√(n : ℝ))⁻¹ * ∑ i, ξ i|) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [← lintegral_add_right _ hm]
  refine (lintegral_map_le _
    (continuous_multProcCenteredLInf_weights hGi hG x).measurable.aemeasurable).trans
    (lintegral_mono fun ξ => ?_)
  exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
    (ofReal_oscSup_multProcCenteredLInf_le hGi hG hf2 δ x ξ)

/-- `E_ξ |n^{-1/2} ∑ ξᵢ| ≤ 1 + E ξ²` for i.i.d. centered multipliers with a finite second
moment (through `|a| ≤ 1 + a²` and `Var(n^{-1/2} ∑ ξᵢ) ≤ E ξ²`). -/
theorem lintegral_ofReal_abs_inv_sqrt_sum_le (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (h2 : MemLp id 2 Q) (h0 : ∫ x, x ∂Q = 0) (n : ℕ) :
    ∫⁻ ξ, ENNReal.ofReal |(√(n : ℝ))⁻¹ * ∑ i, ξ i| ∂(Measure.pi fun _ : Fin n => Q) ≤
      1 + ENNReal.ofReal (∫ x, x ^ 2 ∂Q) := by
  set ρ := Measure.pi fun _ : Fin n => Q
  set T : (Fin n → ℝ) → ℝ := fun ξ => (√(n : ℝ))⁻¹ * ∑ i, ξ i with hT
  have hcoord : ∀ i : Fin n, MemLp (fun ξ : Fin n → ℝ => ξ i) 2 ρ := fun i =>
    h2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => Q) i)
  have hT2 : MemLp T 2 ρ := (memLp_finsetSum Finset.univ fun i _ => hcoord i).const_mul _
  have hmean : ρ[T] = 0 := by
    simp only [hT]
    rw [integral_const_mul, integral_finsetSum _ fun i _ =>
      (hcoord i).integrable one_le_two]
    simp only [ρ]
    rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
    exact (integral_comp_eval (μ := fun _ : Fin n => Q) (i := i) (f := fun x : ℝ => x)
      aestronglyMeasurable_id).trans h0
  have hvar : variance T ρ ≤ ∫ x, x ^ 2 ∂Q := by
    have hsum : variance (fun ξ : Fin n → ℝ => ∑ i, ξ i) ρ = n * ∫ x, x ^ 2 ∂Q := by
      have := variance_sum_pi (μ := fun _ : Fin n => Q) (X := fun _ x => x) (fun _ => h2)
      have hf : (∑ i : Fin n, fun ω : Fin n → ℝ => (fun _ x => x : Fin n → ℝ → ℝ) i (ω i)) =
          fun ξ : Fin n → ℝ => ∑ i, ξ i := by
        funext ξ; simp [Finset.sum_apply]
      rw [hf] at this
      rw [this, variance_of_integral_eq_zero (X := fun x : ℝ => x) measurable_id.aemeasurable h0]
      simp
    rw [hT, variance_const_mul, hsum, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, inv_zero, zero_mul]
      exact integral_nonneg fun x => sq_nonneg x
    · rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
  have hpt : ∀ ξ, ENNReal.ofReal |T ξ| ≤ 1 + ‖T ξ - ρ[T]‖ₑ ^ 2 := by
    intro ξ
    rw [hmean, sub_zero, Real.eNorm_eq_ofReal_abs]
    rcases le_total |T ξ| 1 with h | h
    · exact (ENNReal.ofReal_le_one.2 h).trans le_self_add
    · refine le_add_left ?_
      rw [← ENNReal.ofReal_pow (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  calc ∫⁻ ξ, ENNReal.ofReal |T ξ| ∂ρ ≤ ∫⁻ ξ, (1 + ‖T ξ - ρ[T]‖ₑ ^ 2) ∂ρ := lintegral_mono hpt
    _ = 1 + evariance T ρ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
        rfl
    _ ≤ 1 + ENNReal.ofReal (∫ x, x ^ 2 ∂Q) := by
        rw [← hT2.ofReal_variance_eq]
        gcongr

end Process

/-! ### Conditional asymptotic equicontinuity -/

section Equicontinuity

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **The multiplier sup-mean on `𝓕_δ` is small in probability under an integrable envelope**
(proof of Theorem 2.9.6, p. 272, last step): for every `ε, r > 0` there is `δ > 0` such that the
centring term `E_ξ δ |n^{-1/2} ∑ ξᵢ|` is at most `ε/2` for every `n`, and, for all large `n`,
`P(E_ξ ‖n^{-1/2} ∑ ξᵢ δ_{Xᵢ}‖_{𝓕_δ} ≥ ε/2) ≤ r`. The proof: the countable subclass (through finite
nets and square-integrable members, `supAbs_pairDiff_eq_of_net`), the multiplier inequality
`limsup_weightedMean_le` (Lemma 2.9.1, p. 268) with `hrad`, and Markov's inequality. Only an
integrable envelope `G ∈ L₁(P)` and members in `L₂(P)` are used. -/
theorem exists_eventually_measure_multSupMean_le_of_integrable (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ n : ℕ, ∫⁻ ξ, ENNReal.ofReal (δ * |(√(n : ℝ))⁻¹ * ∑ i : Fin n, ξ i|)
      ∂(Measure.pi fun _ : Fin n => Q) ≤ ENNReal.ofReal (ε / 2)) ∧
    ∀ᶠ n : ℕ in atTop, μ {ω | ENNReal.ofReal (ε / 2) ≤ ∫⁻ ξ, supAbs (pairDiff 𝓕 P δ)
        (fun h => (√(n : ℝ))⁻¹ * ∑ i, ξ i * h (X i ω)) ∂(Measure.pi fun _ : Fin n => Q)} ≤
      ENNReal.ofReal r := by
  have hQ2 := memLp_id_two_of_lorentzNorm_ne_top Q hL
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have h𝓖m : ∀ f ∈ 𝓖, Measurable f := fun f hf => h𝓕m f (h𝓖𝓕 hf)
  set L := lorentzNorm Q 2
  set σ2 := ∫ x, x ^ 2 ∂Q with hσ2
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun x => sq_nonneg x
  set c := ENNReal.ofReal r * ENNReal.ofReal (ε / 2) with hc
  have hc0 : 0 < c := ENNReal.mul_pos (ENNReal.ofReal_pos.2 hr).ne'
    (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  have hten : Tendsto (fun ε' : ℝ => 2 * L * ENNReal.ofReal ε') (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε' : ℝ => ENNReal.ofReal ε') (𝓝[>] 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.mul_ne_top (by norm_num) hL))
  obtain ⟨ε', hε'c, hε'⟩ := ((hten.eventually (gt_mem_nhds hc0)).and self_mem_nhdsWithin).exists
  obtain ⟨δ₁, hδ₁, K₀, hK₀⟩ := hrad ε' hε'
  set δ₂ := ε / (2 * (1 + σ2)) with hδ₂_def
  have hδ₂ : 0 < δ₂ := by positivity
  set δ := min δ₁ δ₂ with hδ_def
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set 𝓗 := pairDiff 𝓖 P δ with h𝓗
  have hc𝓗 : 𝓗.Countable := countable_pairDiff h𝓖c δ
  have hm𝓗 : ∀ h ∈ 𝓗, Measurable h := by
    rintro _ ⟨f, hf, g, hg, -, rfl⟩
    exact (h𝓖m f hf).sub (h𝓖m g hg)
  have hi𝓗 : ∀ h ∈ 𝓗, Integrable h P := by
    rintro _ ⟨f, hf, g, hg, -, rfl⟩
    exact ((hf2 f (h𝓖𝓕 hf)).integrable one_le_two).sub
      ((hf2 g (h𝓖𝓕 hg)).integrable one_le_two)
  have hE : envMean P 𝓗 ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ z, ENNReal.ofReal (2 * G z) ∂P)
      (hGi.const_mul 2).lintegral_lt_top.ne ?_
    refine lintegral_mono fun z => iSup₂_le fun h hh => ?_
    obtain ⟨f, hf, g, hg, -, rfl⟩ := hh
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hG f (h𝓖𝓕 hf) z
    have h2 := hG g (h𝓖𝓕 hg) z
    simp only [Pi.sub_apply]
    calc |f z - g z| ≤ |f z| + |g z| := abs_sub _ _
      _ ≤ 2 * G z := by linarith
  have hr' : limsup (fun k : ℕ => (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 k) atTop ≤
      ENNReal.ofReal ε' := by
    refine limsup_le_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨K₀, fun k hk => ?_⟩)
    rw [← lintegral_radSupMean_eq hc𝓗 hm𝓗 k]
    refine (lintegral_mono fun y => radSupMean_mono_class ?_ y).trans (hK₀ k hk)
    rintro _ ⟨f, hf, g, hg, hfg, rfl⟩
    exact ⟨f, h𝓖𝓕 hf, g, h𝓖𝓕 hg,
      hfg.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)), rfl⟩
  have hlt : limsup (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q)) atTop < c :=
    ((limsup_weightedMean_le hc𝓗 hm𝓗 hi𝓗 Q hQ0 hL hE).trans
      (by gcongr)).trans_lt hε'c
  -- the centring term is uniformly small
  have hcent : ∀ n : ℕ, ∫⁻ ξ, ENNReal.ofReal (δ * |(√(n : ℝ))⁻¹ * ∑ i : Fin n, ξ i|)
      ∂(Measure.pi fun _ : Fin n => Q) ≤ ENNReal.ofReal (ε / 2) := by
    intro n
    have hmeas : Measurable fun ξ : Fin n → ℝ =>
        ENNReal.ofReal |(√(n : ℝ))⁻¹ * ∑ i : Fin n, ξ i| :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    calc _ = ∫⁻ ξ, ENNReal.ofReal δ * ENNReal.ofReal |(√(n : ℝ))⁻¹ * ∑ i : Fin n, ξ i|
          ∂(Measure.pi fun _ : Fin n => Q) :=
          lintegral_congr fun ξ => ENNReal.ofReal_mul hδ.le
      _ = ENNReal.ofReal δ * ∫⁻ ξ, ENNReal.ofReal |(√(n : ℝ))⁻¹ * ∑ i : Fin n, ξ i|
          ∂(Measure.pi fun _ : Fin n => Q) := lintegral_const_mul _ hmeas
      _ ≤ ENNReal.ofReal δ * (1 + ENNReal.ofReal σ2) := by
          gcongr
          exact lintegral_ofReal_abs_inv_sqrt_sum_le Q hQ2 hQ0 n
      _ = ENNReal.ofReal (δ * (1 + σ2)) := by
          rw [ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_add zero_le_one hσ0, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (ε / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : δ ≤ δ₂ := min_le_right _ _
          calc δ * (1 + σ2) ≤ δ₂ * (1 + σ2) := by gcongr
            _ = ε / 2 := by rw [hδ₂_def]; field_simp
  refine ⟨δ, hδ, hcent, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
  set F : (Fin n → 𝒳) → (Fin n → ℝ) → ℝ≥0∞ := fun y ξ =>
    (ENNReal.ofReal √(n : ℝ))⁻¹ * wSup 𝓗 ξ y with hF
  have hFm : Measurable (Function.uncurry F) :=
    (measurable_wSup (Ω := (Fin n → 𝒳) × (Fin n → ℝ)) hc𝓗 hm𝓗
      (fun i => (measurable_pi_apply i).comp measurable_snd)
      (fun i => (measurable_pi_apply i).comp measurable_fst)).const_mul _
  set Φ : (Fin n → 𝒳) → ℝ≥0∞ := fun y => ∫⁻ ξ, F y ξ ∂(Measure.pi fun _ : Fin n => Q)
    with hΦ
  have hΦm : Measurable Φ := hFm.lintegral_prod_right'
  have hXv : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => hX i
  have hsub : {ω | ENNReal.ofReal (ε / 2) ≤ ∫⁻ ξ, supAbs (pairDiff 𝓕 P δ)
      (fun h => (√(n : ℝ))⁻¹ * ∑ i, ξ i * h (X i ω)) ∂(Measure.pi fun _ : Fin n => Q)} ⊆
      {ω | ENNReal.ofReal (ε / 2) ≤ Φ (fun i => X i ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h2 : ∫⁻ ξ, supAbs (pairDiff 𝓕 P δ)
        (fun h => (√(n : ℝ))⁻¹ * ∑ i, ξ i * h (X i ω)) ∂(Measure.pi fun _ : Fin n => Q) =
        Φ (fun i => X i ω) := by
      refine lintegral_congr fun ξ => ?_
      rw [supAbs_pairDiff_eq_of_net h𝓕m hf2 hnet h𝓖𝓕 happrox δ
        (fun i => (√(n : ℝ))⁻¹ * ξ i) (fun i : Fin n => X i ω) (fun h => by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring)]
      simp only [supAbs, hF, wSup, ENNReal.mul_iSup]
      refine iSup_congr fun h => iSup_congr fun _ => ?_
      exact ofReal_abs_inv_sqrt_mul n _ fun h0 => by subst h0; simp
    rwa [h2] at hω
  have hint : ∫⁻ ω, Φ (fun i => X i ω) ∂μ = (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) := by
    have hlaw : μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ : Fin n => P := by
      rw [← hP]
      exact map_fun_eq_pi hX hind hid (g := fun i : Fin n => (i : ℕ)) Fin.val_injective
    rw [← lintegral_map hΦm hXv, hlaw, hΦ, lintegral_lintegral_swap hFm.aemeasurable,
      ← lintegral_const_mul _ (measurable_weightedMean hc𝓗 hm𝓗)]
    refine lintegral_congr fun ξ => ?_
    rw [hF, weightedMean]
    exact lintegral_const_mul _ (measurable_wSup hc𝓗 hm𝓗 (fun _ => measurable_const)
      (fun i => measurable_pi_apply i))
  calc _ ≤ μ {ω | ENNReal.ofReal (ε / 2) ≤ Φ (fun i => X i ω)} := measure_mono hsub
    _ ≤ (∫⁻ ω, Φ (fun i => X i ω) ∂μ) / ENNReal.ofReal (ε / 2) :=
        meas_ge_le_lintegral_div (hΦm.comp hXv).aemeasurable
          (ENNReal.ofReal_pos.2 (half_pos hε)).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal r := by
        rw [hint]
        exact ENNReal.div_le_of_le_mul hn.le

/-- **Conditional asymptotic equicontinuity of the multiplier process in probability under an
integrable envelope** (proof of Theorem 2.9.6, p. 272, last step): for every `ε, r > 0` there is
`δ > 0` such that, for all large `n`, `P*(∫_* min(2, osc_δ) dL(𝔾'ₙ | X) > ε) ≤ r`. The envelope
`G` is only integrable, with square-integrable members `hf2`; the form with `G ∈ L₂(P)` is
`exists_eventually_measure_lintegral_osc_multCondLaw_le`. -/
theorem exists_eventually_measure_lintegral_osc_multCondLaw_le_of_integrable
    (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, μ {ω | ENNReal.ofReal ε <
      ∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) δ z))
        ∂(multCondLaw P hGi hG Q (fun i : Fin n => X i ω))} ≤
        ENNReal.ofReal r := by
  obtain ⟨δ, hδ, hcent, hev⟩ := exists_eventually_measure_multSupMean_le_of_integrable hX hind
    hid hP hpm hGi hG hf2 hnet hrad Q hQ0 hL hε hr
  refine ⟨δ, hδ, hev.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 := lintegral_osc_multCondLaw_le hGi hG hf2 Q δ (fun i : Fin n => X i ω)
  by_contra hcon
  push Not at hcon
  have h3 := h1.trans (add_le_add hcon.le (hcent n))
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves] at h3
  exact absurd (hω.trans_le h3) (lt_irrefl _)

/-- **Conditional asymptotic equicontinuity of the multiplier process in probability** (proof of
Theorem 2.9.6, p. 272, last step): for every `ε, r > 0` there is `δ > 0` such that, for all large
`n`, `P*(∫_* min(2, osc_δ) dL(𝔾'ₙ | X) > ε) ≤ r`. The book bounds `E_ξ ‖𝔾'ₙ‖*_{𝓕_δ}` and takes
outer expectations; here the oscillation of the centered process is split into
`‖n^{-1/2} ∑ ξᵢ δ_{Xᵢ}‖_{𝓕_δ}` and `δ |n^{-1/2} ∑ ξᵢ|` (`ofReal_oscSup_multProcCenteredLInf_le`;
the second term, the library's own device, replaces the book's reduction to `Pf = 0`), the
first is integrated over the data through the countable subclass and bounded by the multiplier
inequality `limsup_weightedMean_le` (Lemma 2.9.1) and `hrad`, and Markov's inequality concludes. -/
theorem exists_eventually_measure_lintegral_osc_multCondLaw_le (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, μ {ω | ENNReal.ofReal ε <
      ∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) δ z))
        ∂(multCondLaw P (hG2.integrable one_le_two) hG Q (fun i : Fin n => X i ω))} ≤
        ENNReal.ofReal r := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hG2.of_le (hpm.1 f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  exact exists_eventually_measure_lintegral_osc_multCondLaw_le_of_integrable hX hind hid hP hpm
    (hG2.integrable one_le_two) hG hf2 hnet hrad Q hQ0 hL hε hr

end Equicontinuity

/-! ### The finite-dimensional marginals -/

section Marginal

/-- Image laws of one probability measure under two maps are within the mean distance of the
maps in `d_BL`. -/
theorem dBL_map_le_integral_dist {W B : Type*} [MeasurableSpace W] [PseudoMetricSpace B]
    [MeasurableSpace B] [OpensMeasurableSpace B] (ρ : Measure W) [IsProbabilityMeasure ρ]
    {F F' : W → B} (hF : Measurable F) (hF' : Measurable F')
    (hint : Integrable (fun w => dist (F w) (F' w)) ρ) :
    dBL (ρ.map F) (ρ.map F') ≤ ∫ w, dist (F w) (F' w) ∂ρ := by
  refine Real.iSup_le (fun h => ?_) (integral_nonneg fun _ => dist_nonneg)
  obtain ⟨h, hh⟩ := h
  have hc : Continuous h := hh.2.continuous
  rw [integral_map hF.aemeasurable hc.aestronglyMeasurable,
    integral_map hF'.aemeasurable hc.aestronglyMeasurable]
  have hi : ∀ H : W → B, Measurable H → Integrable (fun w => h (H w)) ρ := fun H hH =>
    Integrable.of_bound (C := 1) (hc.measurable.comp hH).aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hh.1 _)
  rw [← integral_sub (hi F hF) (hi F' hF')]
  refine abs_integral_le_integral_abs.trans (integral_mono ((hi F hF).sub (hi F' hF')).abs hint
    fun w => ?_)
  have := hh.2.dist_le_mul (F w) (F' w)
  rwa [NNReal.coe_one, one_mul, Real.dist_eq] at this

variable {m : ℕ}

/-- The bounded Lipschitz distance between the law of a weighted sum `n^{-1/2} ∑ ξᵢ vᵢ` and a
fixed law is Lipschitz, hence continuous, in the vectors `v`, for integrable multipliers. -/
theorem continuous_dBL_map_weightedSum (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ1 : Integrable id Q) (n : ℕ) (N : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure N] :
    Continuous fun v : Fin n → EuclideanSpace ℝ (Fin m) =>
      dBL ((Measure.pi fun _ : Fin n => Q).map fun ξ => (√(n : ℝ))⁻¹ • ∑ i, ξ i • v i) N := by
  set ρ := Measure.pi fun _ : Fin n => Q
  set S : (Fin n → EuclideanSpace ℝ (Fin m)) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin m) :=
    fun v ξ => (√(n : ℝ))⁻¹ • ∑ i, ξ i • v i with hS
  have hSm : ∀ v, Measurable (S v) := fun v =>
    (continuous_weightedSum v).measurable.const_smul ((√(n : ℝ))⁻¹)
  have hprob : ∀ v, IsProbabilityMeasure (ρ.map (S v)) := fun v =>
    (Measure.isProbabilityMeasure_map_iff (hSm v).aemeasurable).2 inferInstance
  set g : (Fin n → ℝ) → ℝ := fun ξ => (√(n : ℝ))⁻¹ * ∑ i, |ξ i| with hg
  have hgi : Integrable g ρ := (integrable_finsetSum _ fun i _ =>
    (integrable_comp_eval (μ := fun _ : Fin n => Q) (i := i) hQ1).abs).const_mul _
  set K := ∫ ξ, g ξ ∂ρ with hK
  have hK0 : 0 ≤ K := integral_nonneg fun ξ => mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun i _ => abs_nonneg _)
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun v w => ?_).continuous
  rw [Real.coe_toNNReal K hK0, Real.dist_eq]
  have hpt : ∀ ξ, dist (S v ξ) (S w ξ) ≤ g ξ * dist v w := by
    intro ξ
    rw [dist_eq_norm, hS]
    simp only
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), hg, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact dist_le_pi_dist v w i)
      (abs_nonneg _)
  have hdm : Measurable fun ξ => dist (S v ξ) (S w ξ) := (hSm v).dist (hSm w)
  have hdi : Integrable (fun ξ => dist (S v ξ) (S w ξ)) ρ :=
    (hgi.mul_const (dist v w)).mono' hdm.aestronglyMeasurable
      (Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]; exact hpt ξ)
  calc |dBL (ρ.map (S v)) N - dBL (ρ.map (S w)) N| ≤ dBL (ρ.map (S v)) (ρ.map (S w)) :=
        abs_dBL_sub_dBL_le _ _ _
    _ ≤ ∫ ξ, dist (S v ξ) (S w ξ) ∂ρ := dBL_map_le_integral_dist ρ (hSm v) (hSm w) hdi
    _ ≤ ∫ ξ, g ξ * dist v w ∂ρ := integral_mono hdi (hgi.mul_const _) hpt
    _ = K * dist v w := integral_mul_const _ _

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- The values of the multiplier process at finitely many members are the multiplier mean of the
centered vectors `(φⱼ(xᵢ) − P φⱼ)ⱼ`. -/
theorem coordVec_multProcCenteredLInf (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (φ : Fin m → 𝓕) {n : ℕ} (x : Fin n → 𝒳) (ξ : Fin n → ℝ) :
    coordVec φ (multProcCenteredLInf P hGi hG (fun i => (ξ i, x i))) =
      (√(n : ℝ))⁻¹ • ∑ i, ξ i • WithLp.toLp 2
        (fun j => (φ j : 𝒳 → ℝ) (x i) - ∫ z, (φ j : 𝒳 → ℝ) z ∂P) := by
  ext j
  simp [coordVec, multProcCenteredLInf_apply]

theorem map_coordVec_multCondLaw (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (Q : Measure ℝ) (φ : Fin m → 𝓕) (u : ℕ → 𝒳) (n : ℕ) :
    (multCondLaw P hGi hG Q (fun i : Fin n => u i)).map (coordVec φ) =
      multMeanLaw Q (fun i => WithLp.toLp 2
        (fun j => (φ j : 𝒳 → ℝ) (u i) - ∫ z, (φ j : 𝒳 → ℝ) z ∂P)) n := by
  rw [multCondLaw, Measure.map_map (continuous_coordVec φ).measurable
    (continuous_multProcCenteredLInf_weights hGi hG _).measurable, multMeanLaw]
  congr 1
  funext ξ
  exact coordVec_multProcCenteredLInf hGi hG φ (fun i : Fin n => u i) ξ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳}

/-- **Marginal convergence of the conditional multiplier process in probability** (proof of
Theorem 2.9.6, p. 271, second display, through Lemma 2.9.5): for finitely many members
`φ₁, …, φₘ` of `𝓕`, the bounded Lipschitz distance between the conditional law of
`(𝔾'ₙ φⱼ)ⱼ` and the limit marginal `N(0, σ² cov(φ(X₀)))` tends to zero in outer probability
(indeed almost surely; measurability in the data comes from `continuous_dBL_map_weightedSum`).
The envelope is only integrable, with square-integrable members `hf2`; the form with an envelope
`G ∈ L₂(P)` is `tendsto_measure_dBL_map_coordVec_multCondLaw`. -/
theorem tendsto_measure_dBL_map_coordVec_multCondLaw_of_integrable (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) [IsProbabilityMeasure P]
    (hP : μ.map (X 0) = P) (hFm : ∀ f ∈ 𝓕, Measurable f) (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (φ : Fin m → 𝓕)
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) (hQ0 : ∫ x, x ∂Q = 0) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ν.map (coordVec φ) = multivariateGaussian 0
      ((∫ x, x ^ 2 ∂Q) • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < dBL ((multCondLaw P hGi hG Q
      (fun i : Fin n => X i ω)).map (coordVec φ)) (ν.map (coordVec φ))}) atTop (𝓝 0) := by
  set c : Fin m → ℝ := fun j => ∫ z, (φ j : 𝒳 → ℝ) z ∂P with hc
  set ψ : 𝒳 → EuclideanSpace ℝ (Fin m) := fun z => WithLp.toLp 2
    (fun j => (φ j : 𝒳 → ℝ) z - c j) with hψ
  have hψm : Measurable ψ :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
      (hFm _ (φ j).2).sub measurable_const)
  set Y : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun i ω => ψ (X i ω) with hY
  have hYm : ∀ i, Measurable (Y i) := fun i => hψm.comp (hX i)
  have hYind : iIndepFun Y μ := hind.comp (fun _ => ψ) fun _ => hψm
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i => (hid i).comp hψm
  have hφ2 : ∀ j, MemLp ((φ j : 𝒳 → ℝ) ∘ X 0) 2 μ := fun j =>
    (memLp_map_measure_iff (hFm _ (φ j).2).aestronglyMeasurable (hX 0).aemeasurable).1
      (by rw [hP]; exact hf2 _ (φ j).2)
  have hφ1 : ∀ j, Integrable (fun ω => (φ j : 𝒳 → ℝ) (X 0 ω)) μ := fun j =>
    (hφ2 j).integrable one_le_two
  have hYj : ∀ j, MemLp (fun ω => Y 0 ω j) 2 μ := fun j =>
    ((hφ2 j).sub (memLp_const (c j)) : _)
  have hY2 : MemLp (Y 0) 2 μ := MemLp.of_eval_piLp hYj
  have hcj : ∀ j, ∫ ω, (φ j : 𝒳 → ℝ) (X 0 ω) ∂μ = c j := fun j => by
    show ∫ ω, (φ j : 𝒳 → ℝ) (X 0 ω) ∂μ = ∫ z, (φ j : 𝒳 → ℝ) z ∂P
    rw [← hP, integral_map (hX 0).aemeasurable (hFm _ (φ j).2).aestronglyMeasurable]
  have hmean : μ[Y 0] = 0 := by
    ext j
    rw [eval_integral_piLp (fun j => (hYj j).integrable one_le_two) j]
    simp only [hY, hψ, PiLp.toLp_apply, PiLp.zero_apply]
    rw [integral_sub (hφ1 j) (integrable_const _), integral_const, hcj]
    simp
  have hcov : covMatrix μ (Y 0) = empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ) := by
    ext j l
    simp only [covMatrix, empiricalCovMatrix, Matrix.of_apply, hY, hψ, PiLp.toLp_apply]
    rw [covariance_sub_const_left (hφ1 j), covariance_sub_const_right (hφ1 l)]
    rfl
  obtain ⟨N, hN⟩ : ∃ N, N = multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
      ((∫ x, x ^ 2 ∂Q) • covMatrix μ (Y 0)) := ⟨_, rfl⟩
  have hNp : IsProbabilityMeasure N := by rw [hN]; infer_instance
  have hset : ∀ n, {ω | ε < dBL ((multCondLaw P hGi hG Q
      (fun i : Fin n => X i ω)).map (coordVec φ)) (ν.map (coordVec φ))} =
      {ω | ε < dBL (multMeanLaw Q (fun i => Y i ω) n) N} := by
    intro n
    ext ω
    simp only [Set.mem_ofPred_eq, hνm, ← hcov, hN]
    rw [map_coordVec_multCondLaw hGi hG Q φ (fun i => X i ω) n]
  simp_rw [hset]
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (multMeanLaw Q (fun i => Y i ω) n) N)
      atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_multMeanLaw Y hYind hYid hY2 hmean hQ2 hQ0] with ω hω
    have h := tendsto_dBL_of_tendsto hω
    rw [hN]
    exact h
  have hmeas : ∀ n, Measurable fun ω => dBL (multMeanLaw Q (fun i => Y i ω) n) N := fun n =>
    (continuous_dBL_map_weightedSum Q (hQ2.integrable one_le_two) n N).measurable.comp
      (measurable_pi_iff.2 fun i : Fin n => hYm i)
  have hTIM := tendstoInMeasure_of_tendsto_ae (fun n => (hmeas n).aestronglyMeasurable) hae
  have h := hTIM (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [edist_dist, Real.dist_eq, sub_zero]
  exact ENNReal.ofReal_le_ofReal (hω.le.trans (le_abs_self _))

/-- **Marginal convergence of the conditional multiplier process in probability** (proof of
Theorem 2.9.6, p. 271, second display, through Lemma 2.9.5): for finitely many members
`φ₁, …, φₘ` of `𝓕`, the bounded Lipschitz distance between the conditional law of
`(𝔾'ₙ φⱼ)ⱼ` and the limit marginal `N(0, σ² cov(φ(X₀)))` tends to zero in outer probability
(indeed almost surely; measurability in the data comes from `continuous_dBL_map_weightedSum`). -/
theorem tendsto_measure_dBL_map_coordVec_multCondLaw (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) [IsProbabilityMeasure P]
    (hP : μ.map (X 0) = P) (hFm : ∀ f ∈ 𝓕, Measurable f) (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (φ : Fin m → 𝓕) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) (hQ0 : ∫ x, x ∂Q = 0) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ν.map (coordVec φ) = multivariateGaussian 0
      ((∫ x, x ^ 2 ∂Q) • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < dBL ((multCondLaw P (hG2.integrable one_le_two) hG Q
      (fun i : Fin n => X i ω)).map (coordVec φ)) (ν.map (coordVec φ))}) atTop (𝓝 0) := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hG2.of_le (hFm f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  exact tendsto_measure_dBL_map_coordVec_multCondLaw_of_integrable hX hind hid hP hFm
    (hG2.integrable one_le_two) hG hf2 φ Q hQ2 hQ0 hνm hε

end Marginal

/-! ### The wild bootstrap: i.i.d. weights (Example 3.7.12) -/

section Wild

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

omit [MeasurableSpace 𝒳] in
/-- For fixed data, the weighted bootstrap process `n^{-1/2} ∑ (wᵢ − w̄) δ_{xᵢ}` is linear, hence
continuous, in the weights. -/
theorem continuous_wildProc (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳) :
    Continuous fun w : Fin n → ℝ =>
      multProcLInf hG (fun i => (w i - (n : ℝ)⁻¹ * ∑ j, w j, x i)) := by
  have hlin : IsLinearMap ℝ fun w : Fin n → ℝ =>
      multProcLInf hG (fun i => (w i - (n : ℝ)⁻¹ * ∑ j, w j, x i)) := by
    refine ⟨fun a b => ?_, fun c a => ?_⟩
    · ext f
      simp only [FunLike.coe_add, Pi.add_apply, multProcLInf_apply]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_add_distrib]
      ring
    · ext f
      have key : ∀ i, (c * a i - (n : ℝ)⁻¹ * ∑ j, c * a j) * (f : 𝒳 → ℝ) (x i) =
          c * ((a i - (n : ℝ)⁻¹ * ∑ j, a j) * (f : 𝒳 → ℝ) (x i)) := fun i => by
        rw [← Finset.mul_sum]; ring
      simp only [FunLike.coe_smul, Pi.smul_apply, multProcLInf_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum]
      ring
  exact (hlin.mk' _).continuous_of_finiteDimensional

/-- **The conditional law of the weighted (wild) bootstrap process given the data** `x`: the
law of `Ĝₙ = n^{-1/2} ∑ᵢ (Wᵢ − W̄) δ_{xᵢ}` (§3.7.2, p. 500) when the weights `W₁, …, Wₙ` are
i.i.d. with law `R` (Example 3.7.12, p. 501). It is written with the uncentred multiplier process
`multProcLInf` at the centered weights `Wᵢ − W̄`. -/
noncomputable def wildCondLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (R : Measure ℝ) {n : ℕ}
    (x : Fin n → 𝒳) : Measure (LInf 𝓕) :=
  (Measure.pi fun _ : Fin n => R).map fun w =>
    multProcLInf hG (fun i => (w i - (n : ℝ)⁻¹ * ∑ j, w j, x i))

instance (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (R : Measure ℝ) [IsProbabilityMeasure R] {n : ℕ}
    (x : Fin n → 𝒳) : IsProbabilityMeasure (wildCondLaw hG R x) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_wildProc hG x).measurable.aemeasurable).2
    inferInstance

omit [MeasurableSpace 𝒳] in
/-- The weighted bootstrap is invariant under a common shift of the weights, so its conditional
law depends on the weight law `R` only through the centered law `R ∘ (· − m)⁻¹`. -/
theorem wildCondLaw_map_sub (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (R : Measure ℝ)
    [IsProbabilityMeasure R] (m : ℝ) {n : ℕ} (x : Fin n → 𝒳) :
    wildCondLaw hG (R.map fun t => t - m) x = wildCondLaw hG R x := by
  have hm : Measurable fun t : ℝ => t - m := measurable_id.sub_const m
  have : ∀ _ : Fin n, IsProbabilityMeasure (R.map fun t => t - m) := fun _ =>
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [wildCondLaw, wildCondLaw, ← Measure.pi_map_pi (fun _ => hm.aemeasurable),
    Measure.map_map (continuous_wildProc hG x).measurable
      (by fun_prop : Measurable fun (w : Fin n → ℝ) (i : Fin n) => w i - m)]
  congr 1
  funext w
  ext f
  simp only [Function.comp_apply, multProcLInf_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  ring

variable {P : Measure 𝒳}

/-- The weighted bootstrap process at centered multipliers `ξ` is the multiplier process minus
`ξ̄ 𝔾ₙ`:
`n^{-1/2} ∑ (ξᵢ − ξ̄) δ_{xᵢ} = n^{-1/2} ∑ ξᵢ (δ_{xᵢ} − P) − ξ̄ · n^{-1/2} ∑ (δ_{xᵢ} − P)`. -/
theorem wildProc_eq (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ}
    (x : Fin n → 𝒳) (ξ : Fin n → ℝ) :
    multProcLInf hG (fun i => (ξ i - (n : ℝ)⁻¹ * ∑ j, ξ j, x i)) =
      multProcCenteredLInf P hGi hG (fun i => (ξ i, x i)) -
        ((n : ℝ)⁻¹ * ∑ i, ξ i) • empProcLInf P hGi hG x := by
  ext f
  simp only [multProcLInf_apply, multProcCenteredLInf_apply, FunLike.coe_sub, FunLike.coe_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, empProcLInf_apply, empProc]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **Comparison of the weighted bootstrap with the multiplier process**: for centered
multipliers with `σ² = ∫ ξ² dQ < ∞`,
`d_BL(L(Ĝₙ | x), ν) ≤ d_BL(L(𝔾'ₙ | x), ν) + (1 + σ²) n^{-1/2} ‖𝔾ₙ(x)‖_𝓕`, since
`‖Ĝₙ − 𝔾'ₙ‖ = |n^{-1/2} ∑ ξᵢ| · n^{-1/2} ‖𝔾ₙ(x)‖` (`wildProc_eq`). -/
theorem dBL_wildCondLaw_le [IsProbabilityMeasure P] (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) (hQ0 : ∫ x, x ∂Q = 0) {n : ℕ} (x : Fin n → 𝒳)
    (ν : Measure (LInf 𝓕)) [IsProbabilityMeasure ν] :
    dBL (wildCondLaw hG Q x) ν ≤ dBL (multCondLaw P hGi hG Q x) ν +
      (1 + ∫ t, t ^ 2 ∂Q) * ((√(n : ℝ))⁻¹ * ‖empProcLInf P hGi hG x‖) := by
  set ρ := Measure.pi fun _ : Fin n => Q
  set T : (Fin n → ℝ) → ℝ := fun ξ => (√(n : ℝ))⁻¹ * ∑ i, ξ i with hT
  set c := (√(n : ℝ))⁻¹ * ‖empProcLInf P hGi hG x‖ with hc
  have hc0 : 0 ≤ c := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (norm_nonneg _)
  have hcoord : ∀ i : Fin n, MemLp (fun ξ : Fin n → ℝ => ξ i) 2 ρ := fun i =>
    hQ2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => Q) i)
  have hTi : Integrable T ρ :=
    ((memLp_finsetSum Finset.univ fun i _ => hcoord i).const_mul _).integrable one_le_two
  have hdist : ∀ ξ, dist (multProcLInf hG (fun i => (ξ i - (n : ℝ)⁻¹ * ∑ j, ξ j, x i)))
      (multProcCenteredLInf P hGi hG (fun i => (ξ i, x i))) = |T ξ| * c := by
    intro ξ
    rw [wildProc_eq hGi hG x ξ, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, hT, hc]
    have hs : (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    rw [hs, mul_assoc, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    ring
  have hTabs : ∫ ξ, |T ξ| ∂ρ ≤ 1 + ∫ t, t ^ 2 ∂Q := by
    have h := lintegral_ofReal_abs_inv_sqrt_sum_le Q hQ2 hQ0 n
    rw [← ofReal_integral_eq_lintegral_ofReal hTi.abs (Eventually.of_forall fun _ =>
      abs_nonneg _), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (integral_nonneg fun t => sq_nonneg t)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg zero_le_one
      (integral_nonneg fun t => sq_nonneg t))).1 h
  have hwm := (continuous_wildProc hG x).measurable
  have hmm := (continuous_multProcCenteredLInf_weights hGi hG x).measurable
  have hdi : Integrable (fun ξ => dist (multProcLInf hG
      (fun i => (ξ i - (n : ℝ)⁻¹ * ∑ j, ξ j, x i)))
      (multProcCenteredLInf P hGi hG (fun i => (ξ i, x i)))) ρ := by
    simp_rw [hdist]
    exact hTi.abs.mul_const c
  have h1 := dBL_triangle (wildCondLaw hG Q x) (multCondLaw P hGi hG Q x) ν
  have h2 : dBL (wildCondLaw hG Q x) (multCondLaw P hGi hG Q x) ≤
      (1 + ∫ t, t ^ 2 ∂Q) * c := by
    refine (dBL_map_le_integral_dist ρ hwm hmm hdi).trans ?_
    simp_rw [hdist]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hTabs hc0
  linarith

/-- An asymptotically tight sequence in a normed space is `o_P(√n)`:
`P*(n^{-1/2} ‖Yₙ‖ > a) → 0` for every `a > 0`. -/
theorem tendsto_measure_inv_sqrt_mul_norm_lt {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] {Y : ℕ → Ω → E}
    (htight : AsymptoticallyTight (fun _ : ℕ => μ) Y atTop) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => μ {ω | a < (√(n : ℝ))⁻¹ * ‖Y n ω‖}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  obtain ⟨K, hK, hKt⟩ := htight (r / 2) (half_pos hr)
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hlt : limsup (fun n : ℕ => μ {ω | Y n ω ∉ Metric.thickening 1 K}) atTop <
      ENNReal.ofReal r :=
    (hKt 1 one_pos).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 (half_lt_self hr))
  have hsq : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ * (max M 0 + 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h0.mul_const (max M 0 + 1)
  filter_upwards [eventually_lt_of_limsup_lt hlt, hsq.eventually (ge_mem_nhds ha)] with n hn hn'
  refine le_trans (measure_mono fun ω hω => ?_) (hn.le.trans hrη.le)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hmem
  obtain ⟨k, hk, hdist⟩ := Metric.mem_thickening_iff.1 hmem
  have hnorm : ‖Y n ω‖ ≤ max M 0 + 1 := by
    have h1 : ‖Y n ω‖ ≤ ‖k‖ + dist (Y n ω) k := by
      rw [dist_eq_norm]
      calc ‖Y n ω‖ = ‖k + (Y n ω - k)‖ := by rw [add_sub_cancel]
        _ ≤ ‖k‖ + ‖Y n ω - k‖ := norm_add_le _ _
    linarith [hM k hk, le_max_left M 0]
  have : (√(n : ℝ))⁻¹ * ‖Y n ω‖ ≤ (√(n : ℝ))⁻¹ * (max M 0 + 1) :=
    mul_le_mul_of_nonneg_left hnorm (inv_nonneg.2 (Real.sqrt_nonneg _))
  linarith

end Wild

/-! ### The conditional multiplier CLT in probability (Theorem 2.9.6) -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **The conditional multiplier central limit theorem in probability under an integrable
envelope** (van der Vaart and Wellner (2023), Theorem 2.9.6, (i) ⇒ (ii), p. 271, first clause
of (ii), in a general form; the form with an envelope `G ∈ L₂(P)` is
`tendsto_measure_dBL_multCondLaw`).
Let `X₀, X₁, …` be i.i.d. with law `P`, let `𝓕` be pointwise measurable (Example 2.3.4, p. 174) with
an integrable envelope `G`, members in `L₂(P)` and finite `L₂(P)`-nets at every radius, satisfying
the Rademacher asymptotic equicontinuity in mean `hrad` (implied by the Donsker property). Let the
multipliers be i.i.d. with a law `Q` with `∫ ξ dQ = 0` and `‖ξ‖_{2,1} < ∞` (no normalization of the
variance), and let `ν` be a Borel probability measure on `ℓ^∞(𝓕)` whose marginals are centered
Gaussian with covariance `σ² cov(f(X₀), g(X₀))`, `σ² = ∫ ξ² dQ`, and almost all of whose paths are
uniformly `L₂(P)`-continuous (the law of `σ 𝔾` for the `P`-Brownian bridge `𝔾`). Then the
conditional law `multCondLaw` of `𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` given `X₀, …, X_{n−1}` converges
to `ν` in the bounded Lipschitz distance in outer probability: `P*(sup_{h ∈ BL₁} |E_ξ h(𝔾'ₙ) − ∫ h
dν| > ε) → 0` for every `ε > 0`. The book's statement is the case `σ² = 1`. The proof is the book's
(p. 272): the projection inequality `dBL_le_osc_add_marginal`, the conditional CLT for the marginals
(Lemma 2.9.5, `tendsto_measure_dBL_map_coordVec_multCondLaw_of_integrable`) and the multiplier
inequality for the oscillation
(`exists_eventually_measure_lintegral_osc_multCondLaw_le_of_integrable`). -/
theorem tendsto_measure_dBL_multCondLaw_of_integrable (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      ((∫ x, x ^ 2 ∂Q) • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ → |z s - z t| ≤ ε) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (multCondLaw P hGi hG Q
      (fun i : Fin n => X i ω)) ν}) atTop (𝓝 0) := by
  intro ε hε
  have hQ2 := memLp_id_two_of_lorentzNorm_ne_top Q hL
  have hε₃ : 0 < ε / 3 := by positivity
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  -- the oscillation term
  obtain ⟨δ, hδ, hev1⟩ := exists_eventually_measure_lintegral_osc_multCondLaw_le_of_integrable hX
    hind hid hP hpm hGi hG hf2 hnet hrad Q hQ0 hL hε₃ (half_pos hr)
  -- the approximation error of the limit along nets of radius below `δ`
  have hνc' : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, l2Dist P 𝓕 s t < δ →
      |z s - z t| ≤ ε := by
    filter_upwards [hνc] with z hz ε' hε'
    obtain ⟨δ', hδ', hzδ⟩ := hz ε' hε'
    refine ⟨δ', hδ', fun s t hst => hzδ s t ?_⟩
    rw [← ENNReal.ofReal_toReal ((hf2 s s.2).sub (hf2 t t.2)).eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ').2 hst
  have hr0' : ∀ N : ℕ, 0 < min δ (1 / ((N : ℝ) + 1)) := fun N => lt_min hδ (by positivity)
  choose k φ jf hjf using fun N : ℕ => exists_fin_net hnet (hr0' N)
  have hrad0 : Tendsto (fun N : ℕ => min δ (1 / ((N : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun N => (hr0' N).le) (fun N => min_le_right _ _)
  obtain ⟨N, hN⟩ := ((tendsto_integral_min_norm_sub_proj ν hνc' φ jf hrad0 hjf).eventually
    (gt_mem_nhds hε₃)).exists
  have hjfN : ∀ t, l2Dist P 𝓕 t (φ N (jf N t)) < δ := fun t =>
    (hjf N t).trans_le (min_le_left _ _)
  -- the marginal term
  have hev2 := (tendsto_measure_dBL_map_coordVec_multCondLaw_of_integrable hX hind hid hP hpm.1
    hGi hG hf2 (φ N) Q hQ2 hQ0 (hνm _ _) hε₃).eventually
      (Iic_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hr)))
  filter_upwards [hev1, hev2] with n h1 h2
  set L : Ω → Measure (LInf 𝓕) := fun ω =>
    multCondLaw P hGi hG Q (fun i : Fin n => X i ω) with hL_def
  have hsub : {ω | ε < dBL (L ω) ν} ⊆
      {ω | ENNReal.ofReal (ε / 3) <
        ∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) δ z)) ∂(L ω)} ∪
      {ω | ε / 3 < dBL ((L ω).map (coordVec (φ N))) (ν.map (coordVec (φ N)))} := by
    intro ω hω
    have hω' : ε < dBL (L ω) ν := hω
    have hd := dBL_le_osc_add_marginal (L ω) ν (φ N) (jf N) hjfN
    by_cases hA : ε / 3 < (∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) δ z))
        ∂(L ω)).toReal
    · left
      have hne : (∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) δ z)) ∂(L ω)) ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.toReal_top] at hA
        linarith
      exact (ENNReal.ofReal_lt_iff_lt_toReal hε₃.le hne).2 hA
    · right
      change ε / 3 < dBL ((L ω).map (coordVec (φ N))) (ν.map (coordVec (φ N)))
      have hA' := not_lt.1 hA
      linarith
  calc μ {ω | ε < dBL (L ω) ν} ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le, add_halves]
    _ ≤ η := hrη.le

/-- **The conditional multiplier central limit theorem in probability** (van der Vaart and
Wellner (2023), Theorem 2.9.6, (i) ⇒ (ii), p. 271, first clause of (ii), in a general form).
Let `X₀, X₁, …` be i.i.d. with law `P`, let `𝓕` be pointwise measurable (Example 2.3.4, p. 174)
with an envelope `G ∈ L₂(P)` and finite `L₂(P)`-nets at every radius, satisfying the Rademacher
asymptotic equicontinuity in mean `hrad` (implied by the Donsker property, see
`exists_weakConv_and_tendsto_measure_dBL_multCondLaw`). Let the multipliers be i.i.d. with a law
`Q` with `∫ ξ dQ = 0` and `‖ξ‖_{2,1} < ∞` (no normalization of the variance), and let `ν` be a
Borel probability measure on `ℓ^∞(𝓕)` whose marginals are centered Gaussian with covariance
`σ² cov(f(X₀), g(X₀))`, `σ² = ∫ ξ² dQ`, and almost all of whose paths are uniformly
`L₂(P)`-continuous (the law of `σ 𝔾` for the `P`-Brownian bridge `𝔾`). Then the conditional law
`multCondLaw` of `𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` given `X₀, …, X_{n−1}` converges to `ν` in the
bounded Lipschitz distance in outer probability:
`P*(sup_{h ∈ BL₁} |E_ξ h(𝔾'ₙ) − ∫ h dν| > ε) → 0` for every `ε > 0`. The book's statement is the
case `σ² = 1`. The proof is the book's (p. 272): the projection inequality
`dBL_le_osc_add_marginal`, the conditional CLT for the marginals (Lemma 2.9.5,
`tendsto_measure_dBL_map_coordVec_multCondLaw`) and the multiplier inequality for the
oscillation (`exists_eventually_measure_lintegral_osc_multCondLaw_le`). -/
theorem tendsto_measure_dBL_multCondLaw (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      ((∫ x, x ^ 2 ∂Q) • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ → |z s - z t| ≤ ε) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (multCondLaw P (hG2.integrable one_le_two) hG Q
      (fun i : Fin n => X i ω)) ν}) atTop (𝓝 0) := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hG2.of_le (hpm.1 f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  exact tendsto_measure_dBL_multCondLaw_of_integrable hX hind hid hP hpm
    (hG2.integrable one_le_two) hG hf2 hnet hrad Q hQ0 hL hνm hνc

/-- **Theorem 2.9.6, first clause, as conditional weak convergence** (§1.13, p. 76): under the
hypotheses of `tendsto_measure_dBL_multCondLaw`, `CondWeakConvOuterProb` holds for the random
laws `multCondLaw`, and in the book's product-space form
`sup_{h ∈ BL₁} |E_ξ h(𝔾'ₙ) − ∫ h dν| →P* 0` (`condBLDist`, multipliers on `(ℝⁿ, Qⁿ)`).

**Second clause (not proved).** The book's (ii) also asserts that `𝔾'ₙ` is asymptotically
measurable as a map of the data and the multipliers jointly; the book derives it from the
unconditional `𝔾'ₙ ⇝ 𝔾` (Theorem 2.9.2). The library's Theorem 2.9.2 is stated on the canonical
space of the pairs `(ξᵢ, Xᵢ)`; transferring asymptotic measurability to `Ω × ℝⁿ` needs the
comparison of outer integrals under the measurable, law-preserving map
`(ω, ξ) ↦ (ξᵢ, Xᵢ(ω))ᵢ` (perfectness, Lemma 1.2.5), which is not formalized. -/
theorem multiplier_condWeakConvOuterProb (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      ((∫ x, x ^ 2 ∂Q) • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ → |z s - z t| ≤ ε) :
    CondWeakConvOuterProb μ (fun n ω => multCondLaw P (hG2.integrable one_le_two) hG Q
      (fun i : Fin n => X i ω)) atTop ν ∧
    TendstoOuterProb μ (fun n ω => condBLDist (Measure.pi fun _ : Fin n => Q)
      (fun ω ξ => multProcCenteredLInf P (hG2.integrable one_le_two) hG
        (fun i => (ξ i, X i ω))) ν ω) atTop fun _ => 0 := by
  have h : CondWeakConvOuterProb μ (fun n ω => multCondLaw P (hG2.integrable one_le_two) hG Q
      (fun i : Fin n => X i ω)) atTop ν := condWeakConvOuterProb_iff.2 fun ε hε =>
    tendsto_measure_dBL_multCondLaw hX hind hid hP hpm hG2 hG hnet hrad Q hQ0 hL hνm hνc ε hε
  refine ⟨h, ?_⟩
  have he : (fun n ω => condBLDist (Measure.pi fun _ : Fin n => Q)
      (fun ω ξ => multProcCenteredLInf P (hG2.integrable one_le_two) hG
        (fun i => (ξ i, X i ω))) ν ω) =
      fun n ω => dBL (multCondLaw P (hG2.integrable one_le_two) hG Q
        (fun i : Fin n => X i ω)) ν :=
    funext fun n => funext fun ω => condBLDist_multProcCenteredLInf
      (hG2.integrable one_le_two) hG Q (fun ω (i : Fin n) => X i ω) ν ω
  rw [he]
  exact h

/-- **The wild bootstrap in probability** (Theorem 3.7.13, p. 501, first assertion, for i.i.d.
weights as in Example 3.7.12, p. 501): under the hypotheses of `tendsto_measure_dBL_multCondLaw`
and `hGC`, `n^{-1/2} ‖𝔾ₙ‖_𝓕 = ‖ℙₙ − P‖_𝓕 → 0` in outer probability (the Glivenko–Cantelli
property in probability; it follows from asymptotic tightness of `𝔾ₙ` by
`tendsto_measure_inv_sqrt_mul_norm_lt`), the conditional law `wildCondLaw` of
`Ĝₙ = n^{-1/2} ∑ (Wᵢ − W̄) δ_{Xᵢ}` given the data, for weights `Wᵢ` i.i.d. with the centered law
`Q`, converges to `ν` (the law of `c 𝔾`, `c² = ∫ ξ² dQ = var W`) in the bounded Lipschitz
distance in outer probability. Weight laws with a nonzero mean are covered by
`tendsto_measure_dBL_wildCondLaw_of_mean`. The proof compares `Ĝₙ` with the multiplier process
(`dBL_wildCondLaw_le`): `‖Ĝₙ − 𝔾'ₙ‖ = |n^{-1/2} ∑ ξᵢ| · n^{-1/2} ‖𝔾ₙ‖`; the book instead treats
general exchangeable weights through Lemmas 3.7.7 and 3.7.15. -/
theorem tendsto_measure_dBL_wildCondLaw (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (hGC : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ => μ {ω | a < (√(n : ℝ))⁻¹ *
      ‖empProcLInf P (hG2.integrable one_le_two) hG (fun i : Fin n => X i ω)‖}) atTop (𝓝 0))
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      ((∫ x, x ^ 2 ∂Q) • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ → |z s - z t| ≤ ε) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (wildCondLaw hG Q (fun i : Fin n => X i ω)) ν})
      atTop (𝓝 0) := by
  intro ε hε
  have hQ2 := memLp_id_two_of_lorentzNorm_ne_top Q hL
  set C := 1 + ∫ t, t ^ 2 ∂Q with hC
  have hC0 : 0 < C := by
    have := integral_nonneg (μ := Q) (f := fun t : ℝ => t ^ 2) fun t => sq_nonneg t
    linarith
  have h1 := tendsto_measure_dBL_multCondLaw hX hind hid hP hpm hG2 hG hnet hrad Q hQ0 hL hνm hνc
    (ε / 2) (half_pos hε)
  have h2 := hGC (ε / 2 / C) (by positivity)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  have hω' : ε < dBL (wildCondLaw hG Q (fun i : Fin n => X i ω)) ν := hω
  have hd := dBL_wildCondLaw_le (hG2.integrable one_le_two) hG Q hQ2 hQ0
    (fun i : Fin n => X i ω) ν
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
  obtain ⟨hA, hB⟩ := hcon
  have hB' : C * ((√(n : ℝ))⁻¹ *
      ‖empProcLInf P (hG2.integrable one_le_two) hG (fun i : Fin n => X i ω)‖) ≤ ε / 2 := by
    calc _ ≤ C * (ε / 2 / C) := mul_le_mul_of_nonneg_left hB hC0.le
      _ = ε / 2 := by field_simp
  linarith

/-- `tendsto_measure_dBL_wildCondLaw` for an **uncentred** weight law `R`: the hypotheses are put
on the centered law `R ∘ (· − m)⁻¹` (`m` is meant to be the mean of `R`, though only the centring
hypothesis `hR0` is used), through `wildCondLaw_map_sub`. -/
theorem tendsto_measure_dBL_wildCondLaw_of_mean (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (hGC : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ => μ {ω | a < (√(n : ℝ))⁻¹ *
      ‖empProcLInf P (hG2.integrable one_le_two) hG (fun i : Fin n => X i ω)‖}) atTop (𝓝 0))
    (R : Measure ℝ) [IsProbabilityMeasure R] (m : ℝ)
    (hR0 : ∫ x, x ∂(R.map fun t => t - m) = 0) (hRL : lorentzNorm (R.map fun t => t - m) 2 ≠ ∞)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      ((∫ x, x ^ 2 ∂(R.map fun t => t - m)) • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ → |z s - z t| ≤ ε) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (wildCondLaw hG R (fun i : Fin n => X i ω)) ν})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (R.map fun t => t - m) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.sub_const m).aemeasurable).2
      inferInstance
  intro ε hε
  have h := tendsto_measure_dBL_wildCondLaw hX hind hid hP hpm hG2 hG hnet hrad hGC
    (R.map fun t => t - m) hR0 hRL hνm hνc ε hε
  simpa only [wildCondLaw_map_sub] using h

/-- Scaling a centered multivariate Gaussian law: `N(0, S) ∘ (a ·)⁻¹ = N(0, a² S)`. -/
theorem multivariateGaussian_map_const_smul {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) (a : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) S).map (a • ·) =
      multivariateGaussian 0 (a ^ 2 • S) := by
  have hS' : (a ^ 2 • S).PosSemidef := hS.smul (sq_nonneg a)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_smul, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS']
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, WithLp.ofLp_smul,
    Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  push_cast
  ring

/-- **Theorem 2.9.6, (i) ⇒ (ii), first clause, and Theorem 3.7.13 for i.i.d. weights, for
Donsker classes**: under the hypotheses of the library's Donsker theorem
`exists_weakConv_empProcLInf` (finite `L₂(P)`-nets `hnet` and asymptotic `L₂(P)`-equicontinuity
`haec`, which together with the envelope are the `L₂` form of the Donsker property,
Problem 2.1.2), pointwise measurability and `G ∈ L₂(P)`, and for i.i.d. multipliers with mean
zero and `‖ξ‖_{2,1} < ∞` (any variance `σ² = ∫ ξ² dQ`), the empirical process converges weakly
to a tight Borel law `ν` (the `P`-Brownian bridge `𝔾`), and the conditional laws given the data
of the multiplier process `𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` and of the wild bootstrap process
`n^{-1/2} ∑ (ξᵢ − ξ̄) δ_{Xᵢ}` converge to the law `ν ∘ (σ ·)⁻¹` of `σ 𝔾` in the bounded
Lipschitz distance in outer probability. The book's statements are the case `σ = 1`
(Theorem 2.9.6) and `σ = c` (Theorem 3.7.13, Example 3.7.12). `hrad` is derived from `haec` by
`exists_lintegral_radSupMean_pairDiff_le_of_donsker` (Lemma 2.3.11 and Lemma 2.3.6) and the
Glivenko–Cantelli hypothesis of the wild bootstrap from asymptotic tightness. -/
theorem exists_weakConv_and_tendsto_measure_dBL_multCondLaw (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf P (hG2.integrable one_le_two) hG
        (fun i : Fin n => X i ω)) atTop ν ∧
      (∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (multCondLaw P (hG2.integrable one_le_two) hG Q
        (fun i : Fin n => X i ω)) (ν.map fun z => √(∫ x, x ^ 2 ∂Q) • z)}) atTop (𝓝 0)) ∧
      ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (wildCondLaw hG Q
        (fun i : Fin n => X i ω)) (ν.map fun z => √(∫ x, x ^ 2 ∂Q) • z)}) atTop (𝓝 0) := by
  subst hP
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)) := fun f hf =>
    (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 f hf) (hG f hf)).1
  obtain ⟨ν, hνp, htight, hw, hmarg⟩ := exists_weakConv_empProcLInf hX hind hid hpm.1
    (hG2.integrable one_le_two) hG hf2 hnet haec
  have : IsProbabilityMeasure ν := hνp
  have hradΩ := exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hind hid hpm hG2 hG haec
  have hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) y
        ∂(Measure.pi fun _ : Fin k => μ.map (X 0)) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ, K₀, hK⟩ := hradΩ ε hε
    refine ⟨δ, hδ, K₀, fun k hk => le_trans ?_ (hK k hk)⟩
    rw [← map_fun_eq_pi hX hind hid (g := fun i : Fin k => (i : ℕ)) Fin.val_injective]
    exact lintegral_map_le _ (measurable_pi_iff.2 fun i : Fin k => hX i).aemeasurable
  set σ := √(∫ x, x ^ 2 ∂Q) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = ∫ x, x ^ 2 ∂Q :=
    Real.sq_sqrt (integral_nonneg (f := fun x : ℝ => x ^ 2) fun x => sq_nonneg x)
  have hsm : Continuous fun z : LInf 𝓕 => σ • z := continuous_const_smul σ
  have : IsProbabilityMeasure (ν.map fun z => σ • z) :=
    (Measure.isProbabilityMeasure_map_iff hsm.measurable.aemeasurable).2 inferInstance
  have hνm : ∀ k (φ : Fin k → 𝓕), (ν.map fun z => σ • z).map (coordVec φ) =
      multivariateGaussian 0
        ((∫ x, x ^ 2 ∂Q) • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)) := by
    intro k φ
    have hφ2 : ∀ j, MemLp ((φ j : 𝒳 → ℝ) ∘ X 0) 2 μ := fun j =>
      (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 _ (φ j).2) (hG _ (φ j).2)).2
    have hcomp : coordVec φ ∘ (fun z : LInf 𝓕 => σ • z) =
        (fun v : EuclideanSpace ℝ (Fin k) => σ • v) ∘ coordVec φ := by
      funext z
      ext j
      simp [coordVec]
    rw [Measure.map_map (continuous_coordVec φ).measurable hsm.measurable, hcomp,
      ← Measure.map_map (continuous_const_smul σ).measurable (continuous_coordVec φ).measurable,
      map_coordVec_eq (hmarg k φ),
      multivariateGaussian_map_const_smul (posSemidef_empiricalCovMatrix hφ2) σ, hσ2]
  have hνc0 := ae_uniformContinuous_empProcLInf_limit (hG2.integrable one_le_two) hG hf2 haec hw
  have hνc : ∀ᵐ z ∂(ν.map fun z => σ • z), ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε := by
    rcases hσ0.eq_or_lt with h0 | hpos
    · have hfun : (fun z : LInf 𝓕 => σ • z) = fun _ => 0 := by
        funext z; rw [← h0, zero_smul]
      rw [hfun, Measure.map_const, measure_univ, one_smul, ae_dirac_eq]
      exact fun ε hε => ⟨1, one_pos, fun s t _ => by simpa using hε.le⟩
    · have hme : MeasurableEmbedding fun z : LInf 𝓕 => σ • z :=
        (Homeomorph.smulOfNeZero σ hpos.ne').isClosedEmbedding.measurableEmbedding
      refine hme.ae_map_iff.2 ?_
      filter_upwards [hνc0] with z hz ε hε
      obtain ⟨δ, hδ, hzδ⟩ := hz (ε / σ) (div_pos hε hpos)
      refine ⟨δ, hδ, fun s t hst => ?_⟩
      have h1 := hzδ s t hst
      have h2 : (σ • z) s - (σ • z) t = σ * (z s - z t) := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
      rw [h2, abs_mul, abs_of_pos hpos]
      calc σ * |z s - z t| ≤ σ * (ε / σ) := mul_le_mul_of_nonneg_left h1 hpos.le
        _ = ε := by field_simp
  have hat := asymptoticallyTight_empProcLInf hX hind hid hpm.1 (hG2.integrable one_le_two) hG
    hf2 hnet haec
  exact ⟨ν, hνp, htight, hw, tendsto_measure_dBL_multCondLaw hX hind hid rfl hpm hG2 hG hnet
    hrad Q hQ0 hL hνm hνc, tendsto_measure_dBL_wildCondLaw hX hind hid rfl hpm hG2 hG hnet hrad
    (fun a ha => tendsto_measure_inv_sqrt_mul_norm_lt hat ha) Q hQ0 hL hνm hνc⟩

end Main

/-! ### `L₂`-Donsker classes and non-vacuity -/

section Donsker

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Theorem 2.9.6, (i) ⇒ (ii), first clause, and Theorem 3.7.13 for i.i.d. weights, for
`L₂`-Donsker classes** on the canonical space `(𝒳^∞, P^∞)` (p. 131): for `𝓕` with
`IsDonskerL2 P 𝓕`, pointwise measurable with an envelope in `L₂(P)`, and multipliers with mean
zero and `‖ξ‖_{2,1} < ∞`, the empirical process converges weakly to a tight law `ν` and the
conditional laws of the multiplier process and of the wild bootstrap process given the data
converge to the law of `σ 𝔾`, `σ² = ∫ ξ² dQ`, in the bounded Lipschitz distance in outer
probability. -/
theorem IsDonskerL2.exists_tendsto_measure_dBL_multCondLaw {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInf P (hG2.integrable one_le_two)
        hG (fun i : Fin n => canonSample i ω)) atTop ν ∧
      (∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (multCondLaw P
        (hG2.integrable one_le_two) hG Q (fun i : Fin n => canonSample i ω))
        (ν.map fun z => √(∫ x, x ^ 2 ∂Q) • z)}) atTop (𝓝 0)) ∧
      ∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (wildCondLaw hG Q
        (fun i : Fin n => canonSample i ω)) (ν.map fun z => √(∫ x, x ^ 2 ∂Q) • z)}) atTop
        (𝓝 0) :=
  exists_weakConv_and_tendsto_measure_dBL_multCondLaw measurable_canonSample
    (iIndepFun_canonSample P) (identDistrib_canonSample P) (map_canonSample P 0) hpm hG2 hG
    hD.2.1 hD.2.2 Q hQ0 hL

/-- A law supported in `[−c, c]` has `‖ξ‖_{2,1} ≤ c`. -/
theorem lorentzNorm_le_of_ae_abs_le {Q : Measure ℝ} [IsProbabilityMeasure Q] {c : ℝ}
    (hQ : ∀ᵐ x ∂Q, |x| ≤ c) : lorentzNorm Q 2 ≤ ENNReal.ofReal c := by
  calc lorentzNorm Q 2 ≤ ∫⁻ t in Ioi 0, (Iio c).indicator 1 t := by
        refine lintegral_mono fun t => ?_
        by_cases ht : t < c
        · rw [Set.indicator_of_mem (show t ∈ Iio c from ht), Pi.one_apply]
          exact ENNReal.rpow_le_one prob_le_one (by norm_num)
        · rw [Set.indicator_of_notMem (show t ∉ Iio c from ht)]
          have : Q {x | t < |x|} = 0 := measure_mono_null (fun x hx => ?_)
            (ae_iff.1 (hQ.mono fun x hx => not_lt.2 hx))
          · rw [this, ENNReal.zero_rpow_of_pos (by norm_num)]
          · exact not_not.2 (lt_of_le_of_lt (not_lt.1 ht) hx)
    _ = ENNReal.ofReal c := by
        rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
          Set.inter_comm, Set.Ioi_inter_Iio, Real.volume_Ioo, sub_zero]

/-- **Non-vacuity**: for every law `P` on `ℝ` and every `c ≥ 0`, the rational half-line
indicators with the two-point multipliers `±c` (law `radLaw ∘ (c ·)⁻¹`, variance `c²`) satisfy all
hypotheses of `IsDonskerL2.exists_tendsto_measure_dBL_multCondLaw`; the limit is the law of
`|c| 𝔾`. By `wildCondLaw_map_sub` the wild bootstrap statement covers every two-point weight law
`W ∈ {m − c, m + c}` with equal probabilities (`c = 1`, `m = 1`: weights `0, 2`). -/
theorem exists_tendsto_measure_dBL_multCondLaw_ratHalfLine (P : Measure ℝ)
    [IsProbabilityMeasure P] (c : ℝ) :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω)) atTop ν ∧
      (∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (multCondLaw P
        ((memLp_const (1 : ℝ)).integrable one_le_two) ratHalfLineClass_le_one
        (radLaw.map fun t => c * t) (fun i : Fin n => canonSample i ω))
        (ν.map fun z => |c| • z)}) atTop (𝓝 0)) ∧
      ∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (wildCondLaw ratHalfLineClass_le_one
        (radLaw.map fun t => c * t) (fun i : Fin n => canonSample i ω))
        (ν.map fun z => |c| • z)}) atTop (𝓝 0) := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hpm : IsPointwiseMeasurable ratHalfLineClass :=
    ⟨hm, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  have hJ : l2BracketingIntegral P 1 ratHalfLineClass ≠ ⊤ :=
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  have hcm : Measurable fun t : ℝ => c * t := measurable_const.mul measurable_id
  have : IsProbabilityMeasure (radLaw.map fun t => c * t) :=
    (Measure.isProbabilityMeasure_map_iff hcm.aemeasurable).2 inferInstance
  have h0 : ∫ x, x ∂(radLaw.map fun t => c * t) = 0 := by
    rw [integral_map (f := fun x : ℝ => x) hcm.aemeasurable aestronglyMeasurable_id,
      integral_const_mul,
      integral_radLaw, mul_zero]
  have h2 : ∫ x, x ^ 2 ∂(radLaw.map fun t => c * t) = c ^ 2 := by
    rw [integral_map hcm.aemeasurable (by fun_prop)]
    simp only [mul_pow]
    rw [integral_const_mul, integral_sq_radLaw, mul_one]
  have hL : lorentzNorm (radLaw.map fun t => c * t) 2 ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lorentzNorm_le_of_ae_abs_le (c := |c|) ?_)
    rw [ae_map_iff hcm.aemeasurable (measurableSet_le continuous_abs.measurable
      measurable_const)]
    filter_upwards [radLaw_abs_eq_one] with x hx
    rw [abs_mul, hx, mul_one]
  have hσ : √(∫ x, x ^ 2 ∂(radLaw.map fun t => c * t)) = |c| := by
    rw [h2, Real.sqrt_sq_eq_abs]
  have h := (isDonskerL2_of_l2Bracketing hm hJ).exists_tendsto_measure_dBL_multCondLaw hpm
    (memLp_const 1) ratHalfLineClass_le_one (radLaw.map fun t => c * t) h0 hL
  rw [hσ] at h
  exact h

end Donsker

end EmpiricalProcess
