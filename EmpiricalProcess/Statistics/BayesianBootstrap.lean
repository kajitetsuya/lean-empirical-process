/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.Exchangeable
import EmpiricalProcess.Statistics.QuasiHadamardBootstrap
import EmpiricalProcess.Donsker.LipschitzGaussianization
import Mathlib.Probability.Distributions.Exponential

/-!
# The Bayesian bootstrap: renormalized i.i.d. weights

van der Vaart and Wellner (2023), §3.7.2 (p. 500), Example 3.7.9 and Theorem 3.7.13 (p. 501),
first assertion, for the renormalized i.i.d. weights `Wᵢ = Yᵢ / Ȳ`; and E. Beutner and
H. Zähle, *Functional delta-method for the bootstrap of quasi-Hadamard differentiable
functionals*, Electron. J. Stat. 10 (2016), 1181–1222 (BZ16), Theorem 5.2 (b) (p. 1195), in the
abstract form of their Corollary 4.2 (iii) (pp. 1190–1191). Page numbers of van der Vaart and
Wellner are printed pages.

## Setting

Data `X₀, X₁, …` are i.i.d. on `(Ω, μ)` with law `P`, and the class `𝓕` is as in the library's
multiplier and wild bootstrap theorems (`Bootstrap/Exchangeable.lean`). Raw weights
`y₁, …, yₙ` are i.i.d. with a law `R` on `ℝ` with mean `m ≠ 0`, independent of the data (the
weight space is `ℝⁿ` with `Rⁿ`). The Bayesian bootstrap process is
`B̂ₙ = n^{-1/2} ∑ᵢ (yᵢ/ȳ − 1) δ_{xᵢ}` (`bayesBootProc hG x y ∈ ℓ^∞(𝓕)`), the weighted bootstrap
process `n^{-1/2} ∑ (Wᵢ − W̄) δ_{xᵢ}` of §3.7.2 at `Wᵢ = yᵢ/ȳ`. `ℙₙ + n^{-1/2} B̂ₙ` is the Bayesian
bootstrap empirical measure `∑ᵢ (yᵢ / ∑ⱼ yⱼ) δ_{xᵢ}` for `∑ⱼ yⱼ ≠ 0`
(`inv_sqrt_mul_bayesBootProc_apply`), i.e. BZ16's (25) (p. 1194) with `W_{ni} = Yᵢ / Ȳₙ`. Its
conditional law given the data is `bayesCondLaw hG R x`.

## Main results

* `dBL_bayesCondLaw_le`: for fixed data, `d_BL(L(B̂ₙ | x), ν)` is bounded by
  `3 d_BL(L(Ĝₙ | x), ν)` for the wild bootstrap `Ĝₙ` with the i.i.d. weights `yᵢ/m`, plus the
  terms `2 ν(‖z‖ > r)`, `2η(r + 1)` and `2 Rⁿ(|ȳ/m − 1| > η)`. The identity behind it is
  `B̂ₙ = (m/ȳ) Ĝₙ` (`bayesBootProc_eq_smul`): the multipliers `yᵢ/ȳ − 1` are the nearly i.i.d.
  multipliers `yᵢ/m − ȳ/m`, rescaled by `m/ȳ → 1`.
* `tendsto_measure_abs_mean_div_sub_one_gt`: the weak law of large numbers for `ȳ/m`, by
  Markov's inequality.
* `tendsto_measure_dBL_bayesCondLaw`: **Theorem 3.7.13 (first assertion) for the weights of
  Example 3.7.9**: `P*(d_BL(L(B̂ₙ | X), ν) > ε) → 0`, `ν` the law of `c 𝔾`,
  `c² = E(Y/m − 1)² = var Y / m²`, with the hypotheses placed on the law of `Y/m − 1`;
  `tendsto_measure_dBL_bayesCondLaw_of_lorentzNorm` is the same with the hypotheses on `Y`:
  `E Y = m ≠ 0` and `‖Y‖_{2,1} < ∞` (through `lorentzNorm_map_div_sub_one_ne_top`).
* `tendsto_measure_dBL_bayesCondLaw_expMeasure`: standard exponential raw weights (the Bayesian
  bootstrap, whose normalized weights `(Y₁, …, Yₙ)/∑ⱼ Yⱼ` are Dirichlet `(1, …, 1)`, so that
  the weights `Wᵢ = Yᵢ/Ȳ` are `n` times a Dirichlet `(1, …, 1)` vector), with
  `c = 1` (`integral_id_expMeasure_one`, `integral_sub_one_sq_expMeasure_one`,
  `lorentzNorm_expMeasure_one_ne_top`).
* `QuasiHadamardDirDiff.conditionalDeltaMethod_bayes`,
  `QuasiHadamardDirDiff.conditionalDeltaMethod_bayes_expMeasure`: the bootstrap delta method for
  quasi-Hadamard directionally differentiable maps with an additive derivative
  (`QuasiHadamardDirDiff.conditionalDeltaMethod_of_additive_weights`) with Bayesian bootstrap
  weights, the consistency hypothesis discharged by the theorem above: the abstract form of
  BZ16, Theorem 5.2 (b) combined with Corollary 4.2 (iii).

## Deviations from the sources

* Proof route. The book proves Theorem 3.7.13 for general exchangeable weights through the
  multiplier inequality for exchangeable weights (Lemma 3.7.7) and the conditional CLT for
  exchangeable weights (Lemma 3.7.15, via Hájek's rank CLT). Here the Bayesian weights are
  reduced to the library's wild bootstrap with i.i.d. weights (`tendsto_measure_dBL_wildCondLaw`,
  `tendsto_measure_dBL_wildCondLaw_of_mean`) by the identity `B̂ₙ = (m/ȳ) Ĝₙ` and the law of large
  numbers for `ȳ`. General exchangeable weights are treated in
  `Statistics/ExchangeableBootstrap.lean`; that the Bayesian weights (for `Y ≥ 0`) satisfy its
  conditions (3.7.8) is `bayesWeightLaw_conditions` in
  `Statistics/ExchangeableBootstrapExamplesMore.lean`, which gives a second route.
* Weights. Example 3.7.9 assumes `Yᵢ > 0` with `‖Y₁‖_{2,1} < ∞`, and §3.7.2 nonnegative weights;
  BZ16, Theorem 5.2 (b), nonnegative `Yᵢ` with `∫₀^∞ R((x, ∞))^{1/2} dx < ∞` and standard
  deviation equal to the (positive) mean. Here no sign condition is used, only `E Y = m ≠ 0` and
  `‖Y‖_{2,1} < ∞` (or `‖Y/m − 1‖_{2,1} < ∞`); `c` is arbitrary, and `c > 0` is not needed. On
  `ȳ = 0` the process takes Lean's value of `t / 0 = 0`; this event has vanishing probability,
  which is all the consistency theorems need. In the delta-method corollaries, however, the
  junk value enters the hypotheses `hPh` (`P̂ₙ ∈ V_φ` for `Rⁿ`-a.e. weight vector) and `hφm`
  whenever `Rⁿ(ȳ = 0) > 0`, which happens when `R` has an atom at `0` or, for signed `Y`,
  cancelling atoms; verifying them then typically needs `Y ≥ 0` with `R({0}) < 1`, so that
  `ȳ > 0` almost surely.
  Square integrability of `Y` alone is not enough for this route: the library's multiplier
  theorem (Theorem 2.9.6) uses `‖·‖_{2,1} < ∞`, as the book does; a finite moment of order
  `r > 2` suffices (`LipschitzGaussianization.lorentzNorm_two_ne_top_of_integrable_rpow`).
* Class and data hypotheses are those of `tendsto_measure_dBL_wildCondLaw`: finite `L₂(P)`-nets,
  the Rademacher equicontinuity `hrad`, pointwise measurability, an envelope in `L₂(P)` and
  `‖ℙₙ − P‖_𝓕 → 0` in outer probability (`hGC`, supplied from asymptotic tightness by
  `tendsto_measure_inv_sqrt_mul_norm_lt`), in place of the book's Donsker hypothesis.
* Delta method. BZ16's Theorem 5.2 (b) supplies the almost sure bootstrap hypothesis (f) for the
  weighted empirical distribution function in `D_φ`; here the in-outer-probability hypothesis
  (f′) is supplied in `ℓ^∞(𝓕)` and the conclusion is that of Corollary 4.2 (iii), for any
  quasi-Hadamard directionally differentiable `φ` on a vector space `V` reached through a linear
  `ι : ℓ^∞(𝓕) → V`, with `P̂ₙ = Pₙ + n^{-1/2} ι(B̂ₙ)`. The limit `ν` serves both as the limit of
  `Zₙ` and of the bootstrap, so with `Zₙ = √n(ℙₙ − P)` the hypotheses force `c² = 1` (unless `𝓕`
  is `P`-degenerate), BZ16's condition that the standard deviation of `Y` equal its mean.
* Derivative conditions, compared with BZ16, Corollary 4.2 (b)–(e): the derivative `φ'` may be
  directional; it is continuous on all of `ℓ^∞(𝓕)` and additive only on the tangent set `C₀`,
  with `C₀ + C₀ ⊆ C₀`, whereas BZ16 ask for a linear derivative on a subspace with a linear
  extension continuous at the points of `C₀`; the measurability conditions (b), (e) are replaced
  by the a.e. measurability hypothesis `hφm` in the weights; `F` is any normed space with its
  Borel σ-field.
* Dirichlet weights. Example 3.7.9 (p. 501) says that for standard exponential `Yᵢ` the weight
  vector `(Wₙ₁, …, Wₙₙ)` is Dirichlet with parameter `(1/n, …, 1/n)`. With `Wᵢ = Yᵢ/Ȳ`, the
  vector `(Yᵢ/∑ⱼ Yⱼ)ᵢ` is Dirichlet `(1, …, 1)`, so `(Wₙ₁, …, Wₙₙ)` is `n` times a Dirichlet
  `(1, …, 1)` vector; the parameter `(1/n, …, 1/n)` in the book is a misstatement.

## Not formalized

* The measurability clause and the almost sure assertion of Theorem 3.7.13 for these weights
  are not stated in this file. For general exchangeable weights they are proved in
  `Statistics/ExchangeableBootstrapAS.lean` (`ae_tendsto_dBL_exchCondLaw`, in the form of a null
  exceptional set of sample sequences; `condAsymptoticallyMeasurableAS_exchProc`,
  `condAsymptoticallyMeasurableOuterProb_exchProc`), and the conditions (3.7.8) for the
  renormalized i.i.d. weights are in `Statistics/ExchangeableBootstrapExamplesMore.lean`.
* That `(Y₁, …, Yₙ)/∑ⱼ Yⱼ` is Dirichlet `(1, …, 1)` for standard exponential `Yᵢ`.
* The concrete instance of BZ16, Theorem 5.2 (b) at the empirical distribution function in the
  weighted space `B_m(ℝ)` (as `QuasiHadamardDiff.empiricalCDF_bootstrap` does for Efron's
  bootstrap in `Literature/DistortionBootstrap.lean`): it needs the identification of `ι(B̂ₙ)`
  with `√n(F̂ₙ − 𝔽ₙ)` for the weighted indicator class, and of the limits there.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### The Bayesian bootstrap process -/

section Process

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- For fixed data, the uncentred multiplier process `n^{-1/2} ∑ ξᵢ δ_{xᵢ}` is linear, hence
continuous, in the multipliers `ξ`. -/
theorem continuous_multProcLInf_weights (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ}
    (x : Fin n → 𝒳) :
    Continuous fun ξ : Fin n → ℝ => multProcLInf hG (fun i => (ξ i, x i)) := by
  have hlin : IsLinearMap ℝ fun ξ : Fin n → ℝ => multProcLInf hG (fun i => (ξ i, x i)) := by
    refine ⟨fun a b => ?_, fun c a => ?_⟩
    · ext f
      simp only [FunLike.coe_add, Pi.add_apply, multProcLInf_apply, add_mul,
        Finset.sum_add_distrib, mul_add]
    · ext f
      simp only [FunLike.coe_smul, Pi.smul_apply, multProcLInf_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  exact (hlin.mk' _).continuous_of_finiteDimensional

/-- **The Bayesian bootstrap process** `n^{-1/2} ∑ᵢ (yᵢ / ȳ − 1) δ_{xᵢ} ∈ ℓ^∞(𝓕)`,
`ȳ = n⁻¹ ∑ⱼ yⱼ`, for data `x` and raw weights `y`: the weighted bootstrap process
`n^{-1/2} ∑ (Wᵢ − W̄) δ_{xᵢ}` of van der Vaart and Wellner (2023), §3.7.2 (p. 500), at the
renormalized weights `Wᵢ = yᵢ / ȳ` of Example 3.7.9 (p. 501), for which `W̄ = 1` when `ȳ ≠ 0`.
(Lean's `t / 0 = 0` makes it `−n^{-1/2} ∑ δ_{xᵢ}` when `ȳ = 0`.) -/
noncomputable def bayesBootProc (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳)
    (y : Fin n → ℝ) : LInf 𝓕 :=
  multProcLInf hG (fun i => (y i / ((n : ℝ)⁻¹ * ∑ j, y j) - 1, x i))

theorem measurable_bayesBootProc (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳) :
    Measurable (bayesBootProc hG x) := by
  have h : Measurable fun y : Fin n → ℝ => fun i => y i / ((n : ℝ)⁻¹ * ∑ j, y j) - 1 := by
    fun_prop
  exact (continuous_multProcLInf_weights hG x).measurable.comp h

/-- `ℙₙ + n^{-1/2} B̂ₙ` is the Bayesian bootstrap empirical measure `∑ᵢ (yᵢ / ∑ⱼ yⱼ) δ_{xᵢ}`:
for `n ≥ 1` and `∑ⱼ yⱼ ≠ 0`, `n^{-1/2} B̂ₙ f = ∑ᵢ (yᵢ / ∑ⱼ yⱼ) f(xᵢ) − n⁻¹ ∑ᵢ f(xᵢ)`. -/
theorem inv_sqrt_mul_bayesBootProc_apply (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (hn : 0 < n)
    (x : Fin n → 𝒳) (y : Fin n → ℝ) (hy : ∑ j, y j ≠ 0) (f : 𝓕) :
    (√(n : ℝ))⁻¹ * bayesBootProc hG x y f =
      ∑ i, y i / (∑ j, y j) * (f : 𝒳 → ℝ) (x i) - (n : ℝ)⁻¹ * ∑ i, (f : 𝒳 → ℝ) (x i) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set S := ∑ j, y j with hS
  rw [bayesBootProc, multProcLInf_apply, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg n)]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, mul_sub]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  rw [← hS, mul_div_assoc, div_self hy, mul_one]

/-- On `ȳ ≠ 0` the Bayesian bootstrap process is a random multiple of the wild bootstrap process
at the weights `yᵢ / m`: `B̂ₙ(y) = (m / ȳ) · n^{-1/2} ∑ (yᵢ/m − n⁻¹ ∑ⱼ yⱼ/m) δ_{xᵢ}`. -/
theorem bayesBootProc_eq_smul (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳)
    (y : Fin n → ℝ) {m : ℝ} (hm : m ≠ 0) (hy : (n : ℝ)⁻¹ * ∑ j, y j ≠ 0) :
    bayesBootProc hG x y = (m / ((n : ℝ)⁻¹ * ∑ j, y j)) •
      multProcLInf hG (fun i => (y i / m - (n : ℝ)⁻¹ * ∑ j, y j / m, x i)) := by
  have hn : (n : ℝ) ≠ 0 := fun h => hy (by rw [h, inv_zero, zero_mul])
  have hS0 : ∑ j, y j ≠ 0 := fun h => hy (by rw [h, mul_zero])
  ext f
  simp only [bayesBootProc, multProcLInf_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hS : ∑ j, y j / m = (∑ j, y j) / m := (Finset.sum_div _ _ _).symm
  rw [hS]
  conv_rhs => rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

end Process

/-! ### The conditional law and the comparison with the wild bootstrap -/

section Law

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **The conditional law of the Bayesian bootstrap process given the data** `x`: the law of
`bayesBootProc hG x y` when the raw weights `y₁, …, yₙ` are i.i.d. with law `R`. -/
noncomputable def bayesCondLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (R : Measure ℝ) {n : ℕ}
    (x : Fin n → 𝒳) : Measure (LInf 𝓕) :=
  (Measure.pi fun _ : Fin n => R).map (bayesBootProc hG x)

instance isProbabilityMeasure_bayesCondLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (R : Measure ℝ) [IsProbabilityMeasure R] {n : ℕ}
    (x : Fin n → 𝒳) : IsProbabilityMeasure (bayesCondLaw hG R x) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_bayesBootProc hG x).aemeasurable).2
    inferInstance

/-- The wild bootstrap with the weight law `R ∘ (· / m)⁻¹` is the image of `Rⁿ` under
`y ↦ n^{-1/2} ∑ (yᵢ/m − n⁻¹ ∑ⱼ yⱼ/m) δ_{xᵢ}`. -/
theorem wildCondLaw_map_div [MeasurableSpace 𝒳] (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (R : Measure ℝ) [IsProbabilityMeasure R] (m : ℝ) {n : ℕ} (x : Fin n → 𝒳) :
    wildCondLaw hG (R.map fun t => t / m) x = (Measure.pi fun _ : Fin n => R).map
      fun y => multProcLInf hG (fun i => (y i / m - (n : ℝ)⁻¹ * ∑ j, y j / m, x i)) := by
  have hm : Measurable fun t : ℝ => t / m := measurable_id.div_const m
  have : ∀ _ : Fin n, IsProbabilityMeasure (R.map fun t => t / m) := fun _ =>
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [wildCondLaw, ← Measure.pi_map_pi (fun _ => hm.aemeasurable),
    Measure.map_map (continuous_wildProc hG x).measurable
      (by fun_prop : Measurable fun (w : Fin n → ℝ) (i : Fin n) => w i / m)]
  rfl

/-- The truncated norm `min((‖z‖ − r)⁺, 1)` belongs to `BL₁`. -/
theorem truncNorm_mem_BL1 {E : Type*} [SeminormedAddCommGroup E] (r : ℝ) :
    (fun z : E => min (max (‖z‖ - r) 0) 1) ∈ BL1 E := by
  refine ⟨fun z => ?_, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  · rw [abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
    exact min_le_right _ _
  · rw [Real.dist_eq, NNReal.coe_one, one_mul]
    calc |min (max (‖z‖ - r) 0) 1 - min (max (‖w‖ - r) 0) 1|
        ≤ max |max (‖z‖ - r) 0 - max (‖w‖ - r) 0| |1 - 1| := abs_min_sub_min_le_max _ _ _ _
      _ = |max (‖z‖ - r) 0 - max (‖w‖ - r) 0| := by simp
      _ ≤ |(‖z‖ - r) - (‖w‖ - r)| := abs_max_sub_max_le_abs _ _ _
      _ = |‖z‖ - ‖w‖| := by ring_nf
      _ ≤ dist z w := by rw [dist_eq_norm]; exact abs_norm_sub_norm_le z w

/-- **Comparison of the Bayesian bootstrap with the wild bootstrap**, for fixed data: for
`m ≠ 0`, `n ≥ 1`, `r ≥ 0` and `0 < η ≤ 1/2`,
`d_BL(L(B̂ₙ | x), ν) ≤ 3 d_BL(L(Ĝₙ | x), ν) + 2 ν(‖z‖ > r) + 2η(r + 1)
  + 2 Rⁿ(|n⁻¹ ∑ (yⱼ/m − 1)| > η)`,
where `Ĝₙ` is the wild bootstrap with weights `yᵢ/m` (weight law `R ∘ (· / m)⁻¹`). On
`|ȳ/m − 1| ≤ η` the two processes differ by the factor `m/ȳ`, `|m/ȳ − 1| ≤ 2η`
(`bayesBootProc_eq_smul`), and the event `‖Ĝₙ‖ > r + 1` is controlled through the bounded
Lipschitz function `min((‖z‖ − r)⁺, 1)` and `d_BL(L(Ĝₙ | x), ν)`. -/
theorem dBL_bayesCondLaw_le [MeasurableSpace 𝒳] (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (R : Measure ℝ) [IsProbabilityMeasure R] {m : ℝ} (hm : m ≠ 0) {n : ℕ} (hn : 0 < n)
    (x : Fin n → 𝒳) (ν : Measure (LInf 𝓕)) [IsProbabilityMeasure ν] {r η : ℝ} (hr : 0 ≤ r)
    (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    dBL (bayesCondLaw hG R x) ν ≤ 3 * dBL (wildCondLaw hG (R.map fun t => t / m) x) ν +
      2 * ν.real {z | r < ‖z‖} + 2 * η * (r + 1) +
      2 * (Measure.pi fun _ : Fin n => R).real {y | η < |(n : ℝ)⁻¹ * ∑ j, (y j / m - 1)|} := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set ρ := Measure.pi fun _ : Fin n => R with hρ
  set U : (Fin n → ℝ) → LInf 𝓕 := fun y =>
    multProcLInf hG (fun i => (y i / m - (n : ℝ)⁻¹ * ∑ j, y j / m, x i)) with hU
  set Bad := {y : Fin n → ℝ | η < |(n : ℝ)⁻¹ * ∑ j, (y j / m - 1)|} with hBad
  have hUm : Measurable U := (continuous_wildProc hG x).measurable.comp
    (by fun_prop : Measurable fun (y : Fin n → ℝ) (i : Fin n) => y i / m)
  have hBm : Measurable (bayesBootProc hG x) := measurable_bayesBootProc hG x
  have hBadm : MeasurableSet Bad := measurableSet_lt measurable_const (by fun_prop)
  have hLU : wildCondLaw hG (R.map fun t => t / m) x = ρ.map U := wildCondLaw_map_div hG R m x
  have : IsProbabilityMeasure (ρ.map U) :=
    (Measure.isProbabilityMeasure_map_iff hUm.aemeasurable).2 inferInstance
  set g : LInf 𝓕 → ℝ := fun z => min (max (‖z‖ - r) 0) 1 with hg
  have hgBL : g ∈ BL1 (LInf 𝓕) := truncNorm_mem_BL1 r
  have hg0 : ∀ z, 0 ≤ g z := fun z => le_min (le_max_right _ _) zero_le_one
  have hgc : Continuous g := hgBL.2.continuous
  -- the truncated norm under `ν` and under the wild bootstrap law
  have hgν : ∫ z, g z ∂ν ≤ ν.real {z | r < ‖z‖} := by
    have hmeas : MeasurableSet {z : LInf 𝓕 | r < ‖z‖} :=
      measurableSet_lt measurable_const continuous_norm.measurable
    have hle : ∀ z, g z ≤ {z : LInf 𝓕 | r < ‖z‖}.indicator (fun _ => (1 : ℝ)) z := by
      intro z
      by_cases hz : r < ‖z‖
      · rw [indicator_of_mem (show z ∈ {z : LInf 𝓕 | r < ‖z‖} from hz)]
        exact min_le_right _ _
      · rw [indicator_of_notMem (show z ∉ {z : LInf 𝓕 | r < ‖z‖} from hz)]
        have h0 : max (‖z‖ - r) 0 = 0 := max_eq_right (by linarith [not_lt.1 hz])
        simp only [hg, h0]
        norm_num
    calc ∫ z, g z ∂ν ≤ ∫ z, {z : LInf 𝓕 | r < ‖z‖}.indicator (fun _ => (1 : ℝ)) z ∂ν :=
          integral_mono (Integrable.of_bound hgc.measurable.aestronglyMeasurable 1
            (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hgBL.1 z))
            ((integrable_const (1 : ℝ)).indicator hmeas) hle
      _ = ν.real {z | r < ‖z‖} := by
          rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_one]
  have hgU : ∫ y, g (U y) ∂ρ ≤ ν.real {z | r < ‖z‖} + dBL (ρ.map U) ν := by
    have h3 := abs_integral_sub_le_dBL (μ := ρ.map U) (ν := ν) hgBL
    rw [integral_map hUm.aemeasurable hgc.aestronglyMeasurable] at h3
    linarith [le_abs_self (∫ y, g (U y) ∂ρ - ∫ z, g z ∂ν)]
  -- the pointwise comparison
  have hpt : ∀ f ∈ BL1 (LInf 𝓕), ∀ y, |f (bayesBootProc hG x y) - f (U y)| ≤
      2 * Bad.indicator (fun _ => (1 : ℝ)) y + 2 * g (U y) + 2 * η * (r + 1) := by
    intro f hf y
    have h2 : |f (bayesBootProc hG x y) - f (U y)| ≤ 2 := by
      have := hf.1 (bayesBootProc hG x y)
      have := hf.1 (U y)
      calc _ ≤ |f (bayesBootProc hG x y)| + |f (U y)| := abs_sub _ _
        _ ≤ 2 := by linarith
    have hηr : 0 ≤ 2 * η * (r + 1) := by positivity
    have hgy := hg0 (U y)
    by_cases hb : y ∈ Bad
    · rw [indicator_of_mem hb]
      linarith
    · rw [indicator_of_notMem hb, mul_zero, zero_add]
      have hb' : |(n : ℝ)⁻¹ * ∑ j, (y j / m - 1)| ≤ η := not_lt.1 hb
      set s := (n : ℝ)⁻¹ * ∑ j, y j / m with hs
      have hs1 : (n : ℝ)⁻¹ * ∑ j, (y j / m - 1) = s - 1 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hn']
      rw [hs1] at hb'
      have hs_half : 1 / 2 ≤ s := by have := (abs_le.1 hb').1; linarith
      have hs0 : 0 < s := by linarith
      have hybar : (n : ℝ)⁻¹ * ∑ j, y j = m * s := by
        rw [hs, show ∑ j, y j / m = (∑ j, y j) / m from (Finset.sum_div _ _ _).symm]
        field_simp
      have hy0 : (n : ℝ)⁻¹ * ∑ j, y j ≠ 0 := by
        rw [hybar]; exact mul_ne_zero hm hs0.ne'
      have hB : bayesBootProc hG x y = s⁻¹ • U y := by
        rw [bayesBootProc_eq_smul hG x y hm hy0, hybar]
        congr 1
        field_simp
      have hinv : |s⁻¹ - 1| ≤ 2 * η := by
        rw [show s⁻¹ - 1 = (1 - s) / s by field_simp, abs_div, abs_of_pos hs0,
          div_le_iff₀ hs0, abs_sub_comm]
        nlinarith [abs_nonneg (s - 1)]
      have hd : |f (bayesBootProc hG x y) - f (U y)| ≤ 2 * η * ‖U y‖ := by
        have h1 := hf.2.dist_le_mul (bayesBootProc hG x y) (U y)
        rw [NNReal.coe_one, one_mul, Real.dist_eq, hB, dist_eq_norm,
          show s⁻¹ • U y - U y = (s⁻¹ - 1) • U y by rw [sub_smul, one_smul], norm_smul,
          Real.norm_eq_abs] at h1
        rw [hB]
        exact h1.trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
      by_cases hUr : ‖U y‖ ≤ r + 1
      · have : 2 * η * ‖U y‖ ≤ 2 * η * (r + 1) :=
          mul_le_mul_of_nonneg_left hUr (by positivity)
        linarith
      · have hg1 : g (U y) = 1 := by
          simp only [hg]
          rw [max_eq_left (by linarith [not_le.1 hUr])]
          exact min_eq_right (by linarith [not_le.1 hUr])
        linarith
  -- integration
  have hgi : Integrable (fun y => g (U y)) ρ :=
    Integrable.of_bound (hgc.measurable.comp hUm).aestronglyMeasurable 1
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hgBL.1 _)
  have hRHS0 : 0 ≤ 2 * ρ.real Bad + 2 * ∫ y, g (U y) ∂ρ + 2 * η * (r + 1) := by
    have := integral_nonneg (μ := ρ) (f := fun y => g (U y)) fun y => hg0 (U y)
    have : 0 ≤ ρ.real Bad := measureReal_nonneg
    positivity
  have hdBL1 : dBL (bayesCondLaw hG R x) (ρ.map U) ≤
      2 * ρ.real Bad + 2 * ∫ y, g (U y) ∂ρ + 2 * η * (r + 1) := by
    refine Real.iSup_le (fun f => ?_) hRHS0
    obtain ⟨f, hf⟩ := f
    have hfc : Continuous f := hf.2.continuous
    have hi : ∀ H : (Fin n → ℝ) → LInf 𝓕, Measurable H → Integrable (fun y => f (H y)) ρ :=
      fun H hH => Integrable.of_bound (hfc.measurable.comp hH).aestronglyMeasurable 1
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hf.1 _)
    rw [bayesCondLaw, integral_map hBm.aemeasurable hfc.aestronglyMeasurable,
      integral_map hUm.aemeasurable hfc.aestronglyMeasurable,
      ← integral_sub (hi _ hBm) (hi U hUm)]
    refine abs_integral_le_integral_abs.trans ?_
    have hI1 : Integrable (fun y => 2 * Bad.indicator (fun _ => (1 : ℝ)) y) ρ :=
      ((integrable_const (1 : ℝ)).indicator hBadm).const_mul 2
    calc ∫ y, |f (bayesBootProc hG x y) - f (U y)| ∂ρ
        ≤ ∫ y, (2 * Bad.indicator (fun _ => (1 : ℝ)) y + 2 * g (U y) + 2 * η * (r + 1)) ∂ρ :=
          integral_mono ((hi _ hBm).sub (hi U hUm)).abs
            ((hI1.add (hgi.const_mul 2)).add (integrable_const _)) (hpt f hf)
      _ = (∫ y, 2 * Bad.indicator (fun _ => (1 : ℝ)) y ∂ρ + ∫ y, 2 * g (U y) ∂ρ) +
            ∫ _y, 2 * η * (r + 1) ∂ρ := by
          rw [← integral_add hI1 (hgi.const_mul 2)]
          exact integral_add (hI1.add (hgi.const_mul 2)) (integrable_const _)
      _ = 2 * ρ.real Bad + 2 * ∫ y, g (U y) ∂ρ + 2 * η * (r + 1) := by
          rw [integral_const_mul, integral_const_mul, integral_indicator_const _ hBadm,
            integral_const]
          simp
  have htri := dBL_triangle (bayesCondLaw hG R x) (ρ.map U) ν
  rw [hLU]
  linarith

/-- **The law of large numbers for the raw weights**, in the form used by the Bayesian bootstrap:
if `yᵢ/m − 1` (law `Q = R ∘ (y ↦ y/m − 1)⁻¹`) is centred and square integrable, then
`Rⁿ(|n⁻¹ ∑ (yⱼ/m − 1)| > η) → 0` for every `η > 0` (Markov's inequality and
`E|n^{-1/2} ∑ ξᵢ| ≤ 1 + E ξ²`, `lintegral_ofReal_abs_inv_sqrt_sum_le`). -/
theorem tendsto_measure_abs_mean_div_sub_one_gt (R : Measure ℝ) [IsProbabilityMeasure R]
    (m : ℝ) (hQ2 : MemLp id 2 (R.map fun t => t / m - 1))
    (hQ0 : ∫ t, t ∂(R.map fun t => t / m - 1) = 0) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => R)
      {y | η < |(n : ℝ)⁻¹ * ∑ j, (y j / m - 1)|}) atTop (𝓝 0) := by
  set Q := R.map fun t => t / m - 1 with hQ
  have hmeas : Measurable fun t : ℝ => t / m - 1 := by fun_prop
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  set C := 1 + ∫ t, t ^ 2 ∂Q with hC
  have hσ0 : 0 ≤ ∫ t, t ^ 2 ∂Q := integral_nonneg fun t => sq_nonneg t
  have hC0 : 0 < C := by linarith
  have hbound : ∀ n : ℕ, 0 < n → (Measure.pi fun _ : Fin n => R)
      {y | η < |(n : ℝ)⁻¹ * ∑ j, (y j / m - 1)|} ≤ ENNReal.ofReal (C / (η * √(n : ℝ))) := by
    intro n hn
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hpi : (Measure.pi fun _ : Fin n => R).map (fun y i => y i / m - 1) =
        Measure.pi fun _ : Fin n => Q := Measure.pi_map_pi
          (μ := fun _ : Fin n => R) (f := fun _ y => y / m - 1) (fun _ => hmeas.aemeasurable)
    set T : (Fin n → ℝ) → ℝ := fun ξ => (√(n : ℝ))⁻¹ * ∑ i, ξ i with hT
    have hTm : Measurable T := by fun_prop
    set S := {ξ : Fin n → ℝ | ENNReal.ofReal (η * √(n : ℝ)) ≤ ENNReal.ofReal |T ξ|} with hS
    have hSm : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
    have hsub : {y : Fin n → ℝ | η < |(n : ℝ)⁻¹ * ∑ j, (y j / m - 1)|} ⊆
        (fun y i => y i / m - 1) ⁻¹' S := by
      intro y hy
      simp only [mem_ofPred_eq] at hy
      simp only [hS, mem_preimage, mem_ofPred_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have he : (n : ℝ)⁻¹ * ∑ j, (y j / m - 1) =
          (√(n : ℝ))⁻¹ * T (fun i => y i / m - 1) := by
        rw [hT, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
      rw [he, abs_mul, abs_of_pos (inv_pos.2 hsq)] at hy
      have h := mul_lt_mul_of_pos_left hy hsq
      rw [← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul] at h
      linarith
    have hL := lintegral_ofReal_abs_inv_sqrt_sum_le Q hQ2 hQ0 n
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hσ0] at hL
    calc (Measure.pi fun _ : Fin n => R) {y | η < |(n : ℝ)⁻¹ * ∑ j, (y j / m - 1)|}
        ≤ (Measure.pi fun _ : Fin n => R) ((fun y i => y i / m - 1) ⁻¹' S) := measure_mono hsub
      _ = (Measure.pi fun _ : Fin n => Q) S := by
          rw [← hpi, Measure.map_apply (by fun_prop) hSm]
      _ ≤ (∫⁻ ξ, ENNReal.ofReal |T ξ| ∂(Measure.pi fun _ : Fin n => Q)) /
            ENNReal.ofReal (η * √(n : ℝ)) :=
          meas_ge_le_lintegral_div (by fun_prop)
            (ENNReal.ofReal_pos.2 (mul_pos hη hsq)).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C / ENNReal.ofReal (η * √(n : ℝ)) := by
          gcongr
      _ = ENNReal.ofReal (C / (η * √(n : ℝ))) :=
          (ENNReal.ofReal_div_of_pos (mul_pos hη hsq)).symm
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C / (η * √(n : ℝ)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    exact tendsto_const_nhds.div_atTop
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hη)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using hbound n hn

/-- **`‖Y/m − 1‖_{2,1} < ∞` from `‖Y‖_{2,1} < ∞`**: for `m ≠ 0`,
`‖Y/m − 1‖_{2,1} ≤ 2 + (2/|m|) ‖Y‖_{2,1}`, since `|y/m − 1| > t ≥ 2` forces `|y| > |m| t / 2`. -/
theorem lorentzNorm_map_div_sub_one_ne_top (R : Measure ℝ) [IsProbabilityMeasure R] {m : ℝ}
    (hm : m ≠ 0) (hR : lorentzNorm R 2 ≠ ∞) :
    lorentzNorm (R.map fun t => t / m - 1) 2 ≠ ∞ := by
  have hmeas : Measurable fun t : ℝ => t / m - 1 := by fun_prop
  set a : ℝ := |m| / 2 with ha
  have ha0 : 0 < a := by have := abs_pos.2 hm; positivity
  set H : ℝ → ℝ≥0∞ := fun s => R {x | s < |x|} ^ (2 : ℝ)⁻¹ with hH
  have hanti : Antitone H := fun s s' hss' =>
    ENNReal.rpow_le_rpow (measure_mono fun x (hx : s' < |x|) => show s < |x| from
      lt_of_le_of_lt hss' hx) (by norm_num)
  have hHm : Measurable H := hanti.measurable
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (R.map fun t => t / m - 1) {x | t < |x|} ^ (2 : ℝ)⁻¹ ≤
      (Ioc 0 2).indicator 1 t + H (a * t) := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [Measure.map_apply hmeas (measurableSet_lt measurable_const continuous_abs.measurable)]
    rcases le_or_gt t 2 with h2 | h2
    · refine (ENNReal.rpow_le_one prob_le_one (by norm_num)).trans (le_add_right ?_)
      rw [indicator_of_mem (show t ∈ Ioc 0 2 from ⟨ht0, h2⟩), Pi.one_apply]
    · refine le_trans ?_ (le_add_left le_rfl)
      refine ENNReal.rpow_le_rpow (measure_mono fun y hy => ?_) (by norm_num)
      simp only [mem_preimage, mem_ofPred_eq] at hy ⊢
      have h1 : |y / m - 1| ≤ |y| / |m| + 1 := by
        calc |y / m - 1| ≤ |y / m| + |1| := abs_sub _ _
          _ = |y| / |m| + 1 := by rw [abs_div, abs_one]
      have hm0 : 0 < |m| := abs_pos.2 hm
      have h3 : t - 1 < |y| / |m| := by linarith
      rw [lt_div_iff₀ hm0] at h3
      rw [ha]
      nlinarith
  have hsplit : ∫⁻ t in Ioi (0 : ℝ), H (a * t) = ENNReal.ofReal |a⁻¹| * lorentzNorm R 2 := by
    have e1 : ∫⁻ t in Ioi (0 : ℝ), H (a * t) = ∫⁻ t, (Ioi (0 : ℝ)).indicator H (a * t) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t => ?_
      by_cases ht : 0 < t
      · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
          indicator_of_mem (show a * t ∈ Ioi (0 : ℝ) from mul_pos ha0 ht)]
      · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
          indicator_of_notMem (show a * t ∉ Ioi (0 : ℝ) from fun h =>
            ht (pos_of_mul_pos_right h ha0.le))]
    rw [e1, ← lintegral_map (hHm.indicator measurableSet_Ioi) (measurable_const_mul a),
      Real.map_volume_mul_left ha0.ne', lintegral_smul_measure,
      lintegral_indicator measurableSet_Ioi, smul_eq_mul]
    rfl
  have hIm : Measurable ((Ioc (0 : ℝ) 2).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Ioc
  refine ne_top_of_le_ne_top ?_ ((setLIntegral_mono
    (hIm.add (hHm.comp (measurable_const_mul a))) hpt).trans
    (lintegral_add_left' hIm.aemeasurable _).le)
  have hInd : ∫⁻ t in Ioi (0 : ℝ), (Ioc 0 2).indicator 1 t ≤ ENNReal.ofReal 2 := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc, sub_zero]
  refine ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hInd, ?_⟩
  change ∫⁻ t in Ioi (0 : ℝ), H (a * t) ≠ ∞
  rw [hsplit]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR

end Law

/-! ### Consistency of the Bayesian bootstrap -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **The Bayesian bootstrap in probability** (van der Vaart and Wellner (2023), Theorem 3.7.13,
p. 501, first assertion, for the renormalized i.i.d. weights `Wᵢ = Yᵢ / Ȳ` of Example 3.7.9,
p. 501). Under the hypotheses of `tendsto_measure_dBL_wildCondLaw` on the data and the class,
let the raw weights be i.i.d. with law `R`, `m ≠ 0`, and let `Y/m − 1` (law
`R ∘ (y ↦ y/m − 1)⁻¹`) be centred (`E Y = m`) with `‖Y/m − 1‖_{2,1} < ∞`. Let `ν` be a Borel
probability measure on `ℓ^∞(𝓕)` with centred Gaussian marginals of covariance
`c² cov(f(X₀), g(X₀))`, `c² = E(Y/m − 1)²`, and almost all paths uniformly `L₂(P)`-continuous
(the law of `c 𝔾`). Then the conditional law of the Bayesian bootstrap process
`B̂ₙ = n^{-1/2} ∑ (Yᵢ/Ȳ − 1) δ_{Xᵢ}` given `X₀, …, X_{n−1}` converges to `ν` in the bounded
Lipschitz distance in outer probability. Proof: `dBL_bayesCondLaw_le` with `r` and `η` chosen
from `ε`, the wild bootstrap theorem for the weights `Yᵢ/m`, and
`tendsto_measure_abs_mean_div_sub_one_gt`. -/
theorem tendsto_measure_dBL_bayesCondLaw (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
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
    (R : Measure ℝ) [IsProbabilityMeasure R] {m : ℝ} (hm : m ≠ 0)
    (hQ0 : ∫ t, t ∂(R.map fun t => t / m - 1) = 0)
    (hL : lorentzNorm (R.map fun t => t / m - 1) 2 ≠ ∞)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      ((∫ t, t ^ 2 ∂(R.map fun t => t / m - 1)) •
        empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ → |z s - z t| ≤ ε) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bayesCondLaw hG R (fun i : Fin n => X i ω)) ν})
      atTop (𝓝 0) := by
  intro ε hε
  set Q := R.map fun t => t / m - 1 with hQ
  have hmeasQ : Measurable fun t : ℝ => t / m - 1 := by fun_prop
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hmeasQ.aemeasurable).2 inferInstance
  have hQ2 : MemLp id 2 Q := memLp_id_two_of_lorentzNorm_ne_top Q hL
  have hdiv : Measurable fun t : ℝ => t / m := by fun_prop
  have : IsProbabilityMeasure (R.map fun t => t / m) :=
    (Measure.isProbabilityMeasure_map_iff hdiv.aemeasurable).2 inferInstance
  have hcomp : (R.map fun t => t / m).map (fun t => t - 1) = Q := by
    rw [Measure.map_map (by fun_prop) hdiv]
    rfl
  -- the wild bootstrap with weights `yᵢ / m`
  have hwild := tendsto_measure_dBL_wildCondLaw_of_mean hX hind hid hP hpm hG2 hG hnet hrad hGC
    (R.map fun t => t / m) 1 (by rw [hcomp]; exact hQ0) (by rw [hcomp]; exact hL)
    (by rw [hcomp]; exact hνm) hνc
  -- a radius `r` with `ν(‖z‖ > r) < ε/8`
  have hνr : Tendsto (fun k : ℕ => ν {z : LInf 𝓕 | (k : ℝ) < ‖z‖}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ν)
      (s := fun k : ℕ => {z : LInf 𝓕 | (k : ℝ) < ‖z‖})
      (fun k => (measurableSet_lt measurable_const continuous_norm.measurable).nullMeasurableSet)
      (fun i j hij z hz => lt_of_le_of_lt (show (i : ℝ) ≤ j by exact_mod_cast hij) hz)
      ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ k : ℕ, {z : LInf 𝓕 | (k : ℝ) < ‖z‖}) = ∅ := by
      ext z
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact exists_nat_ge ‖z‖
    rw [hempty, measure_empty] at h
    exact h
  have hε8 : 0 < ε / 8 := by positivity
  obtain ⟨k, hk⟩ := (hνr.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε8))).exists
  set r : ℝ := (k : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg k
  have hkr : ν.real {z | r < ‖z‖} < ε / 8 := ENNReal.toReal_lt_of_lt_ofReal hk
  -- a tolerance `η` with `2η(r + 1) ≤ ε/4`
  set η := min (1 / 2) (ε / (8 * (r + 1))) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hηr : 2 * η * (r + 1) ≤ ε / 4 := by
    have h1 : η ≤ ε / (8 * (r + 1)) := min_le_right _ _
    have h2 : η * (r + 1) ≤ ε / 8 := by
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    linarith
  have hbad := (tendsto_measure_abs_mean_div_sub_one_gt R m hQ2 hQ0 hη0).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hε8))
  have hw := hwild (ε / 12) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hbad, eventually_gt_atTop 0] with n hn hn0
  refine measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  have hd := dBL_bayesCondLaw_le hG R hm hn0 (fun i : Fin n => X i ω) ν hr0 hη0 hη2
  have hb : (Measure.pi fun _ : Fin n => R).real
      {y | η < |(n : ℝ)⁻¹ * ∑ j, (y j / m - 1)|} < ε / 8 := ENNReal.toReal_lt_of_lt_ofReal hn
  by_contra hc
  have hc' := not_lt.1 hc
  linarith

/-- **The Bayesian bootstrap in probability, with the hypotheses on the raw weights** (van der
Vaart and Wellner (2023), Example 3.7.9 with Theorem 3.7.13, p. 501): as
`tendsto_measure_dBL_bayesCondLaw`, for raw weights `Yᵢ` i.i.d. with law `R`, mean `m ≠ 0` and
`‖Y‖_{2,1} < ∞`; the limit `ν` is the law of `c 𝔾` with `c² = E(Y/m − 1)² = var Y / m²`. -/
theorem tendsto_measure_dBL_bayesCondLaw_of_lorentzNorm (hX : ∀ i, Measurable (X i))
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
    (R : Measure ℝ) [IsProbabilityMeasure R] {m : ℝ} (hm : m ≠ 0) (hmean : ∫ y, y ∂R = m)
    (hR : lorentzNorm R 2 ≠ ∞) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      ((∫ y, (y / m - 1) ^ 2 ∂R) • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ → |z s - z t| ≤ ε) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bayesCondLaw hG R (fun i : Fin n => X i ω)) ν})
      atTop (𝓝 0) := by
  have hmeas : Measurable fun t : ℝ => t / m - 1 := by fun_prop
  have hint : Integrable (fun y : ℝ => y) R := integrable_of_lorentzNorm_ne_top R hR
  have hQ0 : ∫ t, t ∂(R.map fun t => t / m - 1) = 0 := by
    rw [integral_map hmeas.aemeasurable continuous_id'.aestronglyMeasurable,
      integral_sub (hint.div_const m) (integrable_const 1), integral_div, hmean,
      div_self hm, integral_const]
    simp
  have hsq : ∫ t, t ^ 2 ∂(R.map fun t => t / m - 1) = ∫ y, (y / m - 1) ^ 2 ∂R :=
    integral_map hmeas.aemeasurable (continuous_pow 2).aestronglyMeasurable
  exact tendsto_measure_dBL_bayesCondLaw hX hind hid hP hpm hG2 hG hnet hrad hGC R hm hQ0
    (lorentzNorm_map_div_sub_one_ne_top R hm hR) (by rw [hsq]; exact hνm) hνc

end Main

/-! ### Standard exponential raw weights: the Dirichlet `(1, …, 1)` Bayesian bootstrap -/

section Exponential

/-- The density of the standard exponential law, as a real function: `e^{−x} 1_{x ≥ 0}`. -/
theorem toReal_gammaPDF_one_one (x : ℝ) :
    (gammaPDF 1 1 x).toReal = (Ici (0 : ℝ)).indicator (fun x => Real.exp (-x)) x := by
  by_cases hx : 0 ≤ x
  · rw [indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx), gammaPDF,
      ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos one_pos x), gammaPDFReal]
    simp [hx]
  · rw [indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx), gammaPDF, gammaPDFReal]
    simp [hx]

/-- Integrals against the standard exponential law: `∫ g d Exp(1) = ∫_{(0,∞)} e^{−x} g(x) dx`. -/
theorem integral_expMeasure_one (g : ℝ → ℝ) :
    ∫ x, g x ∂(expMeasure 1) = ∫ x in Ioi 0, Real.exp (-x) * g x := by
  rw [expMeasure, gammaMeasure, integral_withDensity_eq_integral_toReal_smul (f := gammaPDF 1 1)
    (measurable_gammaPDFReal 1 1).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [toReal_gammaPDF_one_one, smul_eq_mul]
  by_cases hx : x ∈ Ici (0 : ℝ)
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

theorem integrableOn_exp_neg_mul_pow (k : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ k) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  exact h

theorem integral_exp_neg_mul_pow (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ k = k.factorial := by
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
  simp only [add_sub_cancel_right, Real.rpow_natCast]

/-- The standard exponential law has mean `1`. -/
theorem integral_id_expMeasure_one : ∫ y, y ∂(expMeasure 1) = 1 := by
  rw [integral_expMeasure_one fun y => y]
  have h := integral_exp_neg_mul_pow 1
  simpa using h

/-- The standard exponential law has variance `1`: `∫ (y − 1)² d Exp(1) = 1`, stated as
`∫ (y/1 − 1)² d Exp(1) = 1`, the form `E(Y/m − 1)²` at `m = 1` used by the Bayesian bootstrap
theorems. -/
theorem integral_sub_one_sq_expMeasure_one :
    ∫ y, (y / 1 - 1) ^ 2 ∂(expMeasure 1) = 1 := by
  rw [integral_expMeasure_one fun y => (y / 1 - 1) ^ 2]
  have h0 := integrableOn_exp_neg_mul_pow 0
  have h1 := integrableOn_exp_neg_mul_pow 1
  have h2 := integrableOn_exp_neg_mul_pow 2
  have e : ∀ x : ℝ, Real.exp (-x) * (x / 1 - 1) ^ 2 =
      Real.exp (-x) * x ^ 2 - 2 * (Real.exp (-x) * x ^ 1) + Real.exp (-x) * x ^ 0 := by
    intro x; ring
  simp_rw [e]
  have hA : ∫ x in Ioi (0 : ℝ), (Real.exp (-x) * x ^ 2 - 2 * (Real.exp (-x) * x ^ 1) +
      Real.exp (-x) * x ^ 0) = (∫ x in Ioi (0 : ℝ), (Real.exp (-x) * x ^ 2 -
      2 * (Real.exp (-x) * x ^ 1))) + ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ 0 :=
    integral_add (h2.sub (h1.const_mul 2)) h0
  have hB : ∫ x in Ioi (0 : ℝ), (Real.exp (-x) * x ^ 2 - 2 * (Real.exp (-x) * x ^ 1)) =
      (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ 2) -
        ∫ x in Ioi (0 : ℝ), 2 * (Real.exp (-x) * x ^ 1) :=
    integral_sub h2 (h1.const_mul 2)
  rw [hA, hB, integral_const_mul, integral_exp_neg_mul_pow, integral_exp_neg_mul_pow,
    integral_exp_neg_mul_pow]
  norm_num [Nat.factorial]

/-- The standard exponential law has `‖Y‖_{2,1} < ∞` (it has a finite fourth moment). -/
theorem lorentzNorm_expMeasure_one_ne_top : lorentzNorm (expMeasure 1) 2 ≠ ∞ := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine LipschitzGaussianization.lorentzNorm_two_ne_top_of_integrable_rpow (r := 4)
    (by norm_num) ?_
  rw [expMeasure, gammaMeasure, integrable_withDensity_iff_integrable_smul' (f := gammaPDF 1 1)
    (measurable_gammaPDFReal 1 1).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [toReal_gammaPDF_one_one, smul_eq_mul]
  have he : (fun x : ℝ => (Ici (0 : ℝ)).indicator (fun x => Real.exp (-x)) x * |x| ^ (4 : ℝ)) =
      (Ici (0 : ℝ)).indicator (fun x => Real.exp (-x) * x ^ 4) := by
    funext x
    by_cases hx : x ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem hx, indicator_of_mem hx, abs_of_nonneg (show (0 : ℝ) ≤ x from hx),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  rw [he, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_neg_mul_pow 4

end Exponential

/-! ### The bootstrap delta method with Bayesian bootstrap weights -/

section DeltaMethod

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {V F : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **The bootstrap delta method for quasi-Hadamard differentiable maps with Bayesian bootstrap
weights** (the abstract form of Beutner and Zähle (2016), Theorem 5.2 (b), p. 1195, with
Corollary 4.2 (iii), pp. 1190–1191, in outer probability). Data, class and raw weights as in
`tendsto_measure_dBL_bayesCondLaw_of_lorentzNorm` (`E Y = m ≠ 0`, `‖Y‖_{2,1} < ∞`, `ν` the law of
`c 𝔾`, `c² = E(Y/m − 1)²`). Let `φ : V → F` be quasi-Hadamard directionally differentiable at `P`
tangentially to `C₀ ⊆ ℓ^∞(𝓕)` along the linear `ι : ℓ^∞(𝓕) → V`, with a derivative continuous on
`ℓ^∞(𝓕)` and additive on `C₀`, `C₀ + C₀ ⊆ C₀`; let `Pₙ ∈ V_φ`, `ι(Zₙ) = √n(Pₙ − P)` and
`Zₙ ⇝ ν`, `ν` concentrated on compacts inside `C₀`; let the Bayesian bootstrap version
`P̂ₙ = Pₙ + n^{-1/2} ι(B̂ₙ)` lie in `V_φ` for almost every weight vector, with
`y ↦ φ(P̂ₙ(ω, y))` a.e. measurable, for all large `n`. Then
`P*(d_BL(L(√n(φ(P̂ₙ) − φ(Pₙ)) | X), ν ∘ φ'⁻¹) > ε) → 0`. For `Pₙ = ℙₙ` and `ι` the inclusion,
`P̂ₙ` is the Bayesian bootstrap empirical measure (`inv_sqrt_mul_bayesBootProc_apply`).
Instance of `QuasiHadamardDirDiff.conditionalDeltaMethod_of_additive_weights` with
`W_n = ℝⁿ`, `ξ_n = Rⁿ`, `r_n = √n`.

Relation to BZ16, Corollary 4.2 (b)–(e): `φ'` may be directional, is continuous on all of
`ℓ^∞(𝓕)` and additive only on `C₀` (`C₀ + C₀ ⊆ C₀`), in place of a linear derivative with a
linear extension continuous at `C₀`; `hφm` replaces the measurability conditions (b), (e); `F`
is any normed space. If `Rⁿ(ȳ = 0) > 0`, `hPh` and `hφm` involve the value of `B̂ₙ` at `ȳ = 0`
(Lean's `t / 0 = 0`); they typically need `Y ≥ 0` with `R({0}) < 1`. -/
theorem QuasiHadamardDirDiff.conditionalDeltaMethod_bayes (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P₀ : Measure 𝒳}
    [IsProbabilityMeasure P₀] (hP : μ.map (X 0) = P₀) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P₀)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P₀ < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P₀ δ) y ∂(Measure.pi fun _ : Fin k => P₀) ≤
        ENNReal.ofReal ε)
    (hGC : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ => μ {ω | a < (√(n : ℝ))⁻¹ *
      ‖empProcLInf P₀ (hG2.integrable one_le_two) hG (fun i : Fin n => X i ω)‖}) atTop (𝓝 0))
    (R : Measure ℝ) [IsProbabilityMeasure R] {m : ℝ} (hm : m ≠ 0) (hmean : ∫ y, y ∂R = m)
    (hR : lorentzNorm R 2 ≠ ∞) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      ((∫ y, (y / m - 1) ^ 2 ∂R) • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P₀ < ENNReal.ofReal δ → |z s - z t| ≤ ε)
    {φ : V → F} {Vφ : Set V} {P : V} {ι : LInf 𝓕 →ₗ[ℝ] V} {C₀ : Set (LInf 𝓕)}
    {φ' : LInf 𝓕 → F} (hφ : QuasiHadamardDirDiff φ Vφ P ι C₀ φ') (hφ' : Continuous φ')
    (hadd : ∀ x ∈ C₀, ∀ y ∈ C₀, x + y ∈ C₀)
    (hlin : ∀ x ∈ C₀, ∀ y ∈ C₀, φ' (x + y) = φ' x + φ' y) {Pn : ℕ → Ω → V}
    (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Vφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω, ∀ᵐ y ∂(Measure.pi fun _ : Fin n => R),
      Pn n ω + (√(n : ℝ))⁻¹ • ι (bayesBootProc hG (fun i : Fin n => X i ω) y) ∈ Vφ)
    {Zn : ℕ → Ω → LInf 𝓕} (hZn : ∀ᶠ n in atTop, ∀ ω, ι (Zn n ω) = √(n : ℝ) • (Pn n ω - P))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun y => φ (Pn n ω +
      (√(n : ℝ))⁻¹ • ι (bayesBootProc hG (fun i : Fin n => X i ω) y)))
      (Measure.pi fun _ : Fin n => R))
    (hconv : WeakConv (fun _ : ℕ => μ) Zn atTop ν)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ C₀ ∧ ν Kᶜ ≤ ENNReal.ofReal η) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε < dBL ((Measure.pi fun _ : Fin n => R).map
      fun y => √(n : ℝ) • (φ (Pn n ω + (√(n : ℝ))⁻¹ •
        ι (bayesBootProc hG (fun i : Fin n => X i ω) y)) - φ (Pn n ω))) (ν.map φ')})
      atTop (𝓝 0) := by
  have hboot := tendsto_measure_dBL_bayesCondLaw_of_lorentzNorm hX hind hid hP hpm hG2 hG hnet
    hrad hGC R hm hmean hR hνm hνc
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine hφ.conditionalDeltaMethod_of_additive_weights hφ' hadd hlin hr (Ω := fun _ => Ω)
    (μ := fun _ => μ) (W := fun n => Fin n → ℝ) (ξ := fun n => Measure.pi fun _ : Fin n => R)
    (Pn := Pn) (Ph := fun n ω y => Pn n ω + (√(n : ℝ))⁻¹ •
      ι (bayesBootProc hG (fun i : Fin n => X i ω) y))
    (Zn := Zn) (Zh := fun n ω y => bayesBootProc hG (fun i : Fin n => X i ω) y)
    hPn hPh hZn ?_ ?_ hφm hconv hcpt fun ε hε => hboot ε hε
  · filter_upwards [eventually_ge_atTop 1] with n hn ω
    refine Eventually.of_forall fun y => ?_
    have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    simp only [add_sub_cancel_left, smul_inv_smul₀ hs]
  · exact Eventually.of_forall fun n ω => (measurable_bayesBootProc hG _).aemeasurable

end DeltaMethod

/-! ### The Dirichlet `(1, …, 1)` Bayesian bootstrap -/

section Dirichlet

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {V F : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **The Bayesian bootstrap with Dirichlet weights, in probability**: raw weights `Yᵢ` i.i.d.
standard exponential, so that `(Y₁, …, Yₙ)/∑ⱼ Yⱼ` is Dirichlet `(1, …, 1)` and the weights
`Wᵢ = Yᵢ/Ȳ` are `n` times such a vector (van der Vaart and Wellner (2023), Example 3.7.9, p. 501,
where the parameter `(1/n, …, 1/n)` is a misstatement; the Dirichlet identity is not formalized).
Here `c = 1`: the
conditional law of `B̂ₙ` converges in outer probability to the law `ν` of the `P`-Brownian
bridge (covariance `cov(f(X₀), g(X₀))`), the limit of `𝔾ₙ`. -/
theorem tendsto_measure_dBL_bayesCondLaw_expMeasure (hX : ∀ i, Measurable (X i))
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
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ → |z s - z t| ≤ ε) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε <
      dBL (bayesCondLaw hG (expMeasure 1) (fun i : Fin n => X i ω)) ν}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine tendsto_measure_dBL_bayesCondLaw_of_lorentzNorm hX hind hid hP hpm hG2 hG hnet hrad
    hGC (expMeasure 1) one_ne_zero integral_id_expMeasure_one lorentzNorm_expMeasure_one_ne_top
    (fun k φ => ?_) hνc
  rw [integral_sub_one_sq_expMeasure_one, one_smul]
  exact hνm k φ

/-- **The bootstrap delta method for the Dirichlet Bayesian bootstrap** (the abstract form
of Beutner and Zähle (2016), Theorem 5.2 (b), p. 1195, with Corollary 4.2 (iii),
pp. 1190–1191, for standard exponential raw weights, whose standard deviation equals their mean
as BZ16 require): `QuasiHadamardDirDiff.conditionalDeltaMethod_bayes` at `R = Exp(1)`, with
the common limit `ν` of `Zₙ` and of the bootstrap process. -/
theorem QuasiHadamardDirDiff.conditionalDeltaMethod_bayes_expMeasure (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P₀ : Measure 𝒳}
    [IsProbabilityMeasure P₀] (hP : μ.map (X 0) = P₀) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P₀)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P₀ < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P₀ δ) y ∂(Measure.pi fun _ : Fin k => P₀) ≤
        ENNReal.ofReal ε)
    (hGC : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ => μ {ω | a < (√(n : ℝ))⁻¹ *
      ‖empProcLInf P₀ (hG2.integrable one_le_two) hG (fun i : Fin n => X i ω)‖}) atTop (𝓝 0))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P₀ < ENNReal.ofReal δ → |z s - z t| ≤ ε)
    {φ : V → F} {Vφ : Set V} {P : V} {ι : LInf 𝓕 →ₗ[ℝ] V} {C₀ : Set (LInf 𝓕)}
    {φ' : LInf 𝓕 → F} (hφ : QuasiHadamardDirDiff φ Vφ P ι C₀ φ') (hφ' : Continuous φ')
    (hadd : ∀ x ∈ C₀, ∀ y ∈ C₀, x + y ∈ C₀)
    (hlin : ∀ x ∈ C₀, ∀ y ∈ C₀, φ' (x + y) = φ' x + φ' y) {Pn : ℕ → Ω → V}
    (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Vφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω, ∀ᵐ y ∂(Measure.pi fun _ : Fin n => expMeasure 1),
      Pn n ω + (√(n : ℝ))⁻¹ • ι (bayesBootProc hG (fun i : Fin n => X i ω) y) ∈ Vφ)
    {Zn : ℕ → Ω → LInf 𝓕} (hZn : ∀ᶠ n in atTop, ∀ ω, ι (Zn n ω) = √(n : ℝ) • (Pn n ω - P))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun y => φ (Pn n ω +
      (√(n : ℝ))⁻¹ • ι (bayesBootProc hG (fun i : Fin n => X i ω) y)))
      (Measure.pi fun _ : Fin n => expMeasure 1))
    (hconv : WeakConv (fun _ : ℕ => μ) Zn atTop ν)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ C₀ ∧ ν Kᶜ ≤ ENNReal.ofReal η) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε <
      dBL ((Measure.pi fun _ : Fin n => expMeasure 1).map
        fun y => √(n : ℝ) • (φ (Pn n ω + (√(n : ℝ))⁻¹ •
          ι (bayesBootProc hG (fun i : Fin n => X i ω) y)) - φ (Pn n ω))) (ν.map φ')})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine hφ.conditionalDeltaMethod_bayes hX hind hid hP hpm hG2 hG hnet hrad hGC
    (expMeasure 1) one_ne_zero integral_id_expMeasure_one lorentzNorm_expMeasure_one_ne_top
    (fun k φ => ?_) hνc hφ' hadd hlin hPn hPh hZn hφm hconv hcpt
  rw [integral_sub_one_sq_expMeasure_one, one_smul]
  exact hνm k φ

end Dirichlet

end EmpiricalProcess
