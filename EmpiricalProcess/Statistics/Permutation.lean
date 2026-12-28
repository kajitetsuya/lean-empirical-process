/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.InProbability
import EmpiricalProcess.Weak.ConditionalWeakConvergence
import Mathlib.Probability.StrongLaw

/-!
# Permutation and two-sample bootstrap empirical processes

van der Vaart and Wellner (2023), §3.8.1–3.8.2, pp. 507–511 (printed = PDF − 16):
permutation and two-sample bootstrap empirical processes, Theorems 3.8.1, 3.8.2 (p. 508),
3.8.6, 3.8.7 (p. 511), the critical value (3.8.3) (p. 509) and the level (at most `α`) of
the permutation test (p. 510). The two-sample process itself is `Statistics/TwoSample.lean`.

## Setting (the library's own encoding)

Given a pooled sample `z : Fin N → 𝒳` with empirical measure `ℍ_N = N⁻¹ ∑ᵢ δ_{zᵢ}` and an index
map `J : Fin k → Fin N`, `resampleProcLInf hG z J = k^{-1/2} ∑_{j<k} (δ_{z_{J j}} − ℍ_N)` in
`ℓ^∞(𝓕)` (a pointwise envelope `G` places it in `ℓ^∞`). Its conditional law given the pooled
sample is a uniform law over index maps (`unifLaw`, as for the library's Efron bootstrap):

* `poolBootLawLInf hG z k`: `J` uniform on `Fin k → Fin N`, the two-sample bootstrap
  `√k(ℙ̂_{k,N} − ℍ_N)` (§3.8.2, p. 510; the book's `k = m`, and `k = n` is the second sample);
  in the limit theorems `k ≥ c(m + n)`, so `k = m` needs `λ > 0` and `k = n` needs `λ < 1`;
* `permLawLInf hG z hk`: `J = σ|_{Fin k}` for `σ` uniform on the permutations of `Fin N`, the
  permutation process `√k(ℙ̃_{k,N} − ℍ_N)` (§3.8.1, p. 508; the book's `k = m`).

For `k = N` the process is Efron's `bootProcLInf` (`resampleProcLInf_eq_bootProcLInf`). The two
samples `X₀, X₁, …` (law `P`) and `Y₀, Y₁, …` (law `Q`) live on one probability space; the pooled
sample is `Fin.append (X₀, …, X_{m−1}) (Y₀, …, Y_{n−1})`. Sample sizes `m, n, k` are indexed by
an arbitrary countably generated filter. The pooled law `H = λP + (1 − λ)Q` is `twoSampleMix`.
Conditional weak convergence is the library's `CondWeakConvOuterProb` (§1.13, p. 76) or almost
sure convergence of `d_BL`.

## Main results

* Identities: `mean_sub_poolMean` (`ℙ_m − ℍ_N = (1 − λ_N)(ℙ_m − ℚ_n)`, p. 507);
  `sqrt_mul_permMean_sub_eq` (`D̃_{m,n} = (1 − λ_N)^{-1/2} ‖√m(ℙ̃_{m,N} − ℍ_N)‖`, p. 509).
* `tendsto_mean_exp_pow_of_tendsto`, `tendsto_charFun_resampleMeanLaw`: the Lindeberg step for
  resampled means of an arbitrary triangular array of pooled data, resample size `k ≠ N`.
* `ae_tendsto_dBL_resampleMeanLaw_append`, `ae_tendsto_dBL_map_coordVec_poolBootLawLInf`:
  **the finite-dimensional part of Theorems 3.8.6–3.8.7** ("the finite-dimensional convergence
  follows from the Lindeberg theorem", p. 511), proved: for almost every sequence, the
  marginals of the two-sample bootstrap converge to those of the `H`-Brownian bridge.
* `ae_tendsto_dBL_poolBootLawLInf` and `condWeakConvOuterProb_poolBootLawLInf`: **reductions of
  Theorems 3.8.7 and 3.8.6 (equicontinuity assumed)**. The marginals are proved; the conditional
  asymptotic equicontinuity is the hypothesis `hosc`. Given `hνc` and `hnet`, the conclusion is
  equivalent to marginal convergence together with `hosc`. The hypothesis `hosc` is discharged
  in `EmpiricalProcess.Statistics.TwoSampleBootstrap`, which states Theorems 3.8.6–3.8.7
  without it (`condWeakConvOuterProb_poolBootLawLInf_of_donsker`,
  `ae_tendsto_dBL_poolBootLawLInf_of_donsker` and their `_of_rad`, `_of_vc` forms).
* `condWeakConvOuterProb_permLawLInf` and `ae_tendsto_dBL_permLawLInf`: **reductions of
  Theorems 3.8.1 and 3.8.2 (marginal CLT and equicontinuity assumed)**. They are instances of
  the assembly lemmas with every substantive step assumed. The hypothesis `hosc` is discharged
  in `EmpiricalProcess.Statistics.PermutationProcess` via Hoeffding's comparison
  (Proposition A.1.10), which states Theorems 3.8.1–3.8.2 with only the marginal convergence
  `hmarg` assumed (`condWeakConvOuterProb_permLawLInf_of_donsker`,
  `ae_tendsto_dBL_permLawLInf_of_donsker` and their `_of_rad` forms). The hypothesis `hmarg` is
  discharged in `EmpiricalProcess.Statistics.CombinatorialCLT` by the combinatorial central
  limit theorem, which states Theorems 3.8.1–3.8.2 with no assumed step
  (`condWeakConvOuterProb_permLawLInf_of_donsker_hajek`,
  `ae_tendsto_dBL_permLawLInf_of_donsker_hajek` and their `_of_rad_hajek` forms).
* `condWeakConvOuterProb_of_marginals_of_osc`: the general in-probability assembly for random
  laws on `ℓ^∞(T)`; `tendsto_dBL_of_marginals_of_osc_of_eventually`: the almost sure one for
  laws that are only eventually probability measures.
* `card_filter_lt_permCritVal_le`: **conditional level (at most `α`) of the permutation test**
  (p. 510): for every pooled sample `z`, `#{σ : c̃(z ∘ σ) < T(z ∘ σ)} ≤ α · N!`.
  `measure_lt_permCritVal_le`: the unconditional level, at most `α`, for any measurable
  statistic and any exchangeable law of the pooled sample (`pi_map_comp_perm`: an i.i.d. sample,
  i.e. the pooled sample under `H₀ : P = Q`); `permCritVal` is (3.8.3).

## Generalizations and deviations

* The finite-dimensional theorems need only `f ∈ L₂(P) ∩ L₂(Q)` (no Donsker property and no
  integrable envelope), allow `λ = r ∈ [0, 1]` (the book: `λ ∈ (0, 1)`), any resample size
  `k ≥ c(m + n)`, `c > 0` (the book: `k = m`, which needs `r > 0`; `k = n` needs `r < 1`), any
  countably generated filter for `m, n → ∞`, and use no independence between the `X`- and
  `Y`-sequences. One null set serves all filters and sizes. The reductions of 3.8.6–3.8.7
  assume measurability and `L₂(P) ∩ L₂(Q)` only for the members of the net set `D`.
* The limit `ν` enters through its marginals (`hνm`, centered normal with the covariance of
  `(f₁, …, f_d)` under `H`, as for the `H`-Brownian bridge `𝔾_H`) and the uniform continuity of
  its paths for a semimetric `ρ` with finite nets (`hnet`, `hνc`), as in the library's
  bootstrap theorems; the a.s. theorem also needs the nets in a countable set `D`.
* The book's equicontinuity condition `E*‖√m(ℙ̂_{m,N} − ℍ_N)‖_{𝓕_δ} → 0` is used in the weaker
  lower-integral form `∫_* min(2, osc_δ) dL` (`oscSup`), as in `Bootstrap/Assembly.lean`.
* The level of the permutation test is proved conditionally on the pooled values (as in the
  book) and, by averaging, unconditionally (`μ(T > c̃) ≤ α` for every `N`), for any statistic
  `T` and exchangeable `μ`, `α ≥ 0`; the book argues for `D_{m,n}`. `c̃` is an `sInf` on `ℝ`;
  for `α ≥ 1` it takes the junk value `0` (see `permCritVal`), which does not affect the level.

## Not formalized

* (Formalized elsewhere.) **Conditional asymptotic equicontinuity of the permutation process**
  (hypothesis `hosc` of Theorems 3.8.1, 3.8.2) is proved in
  `EmpiricalProcess.Statistics.PermutationProcess`: Hoeffding's comparison of sampling without
  and with replacement (Proposition A.1.10, `hoeffding_card_smul_sum_le`) reduces it to the
  two-sample bootstrap bound of `EmpiricalProcess.Statistics.TwoSampleBootstrap` (a
  finite-sample multiplier inequality given the data, in place of the book's Poissonization,
  Lemma 3.7.6, and multiplier theorems).
* (Formalized elsewhere.) **Marginal convergence of the permutation process** (hypothesis
  `hmarg` of Theorems 3.8.1, 3.8.2) is proved in `EmpiricalProcess.Statistics.CombinatorialCLT`
  (`ae_tendsto_dBL_map_coordVec_permLawLInf`), by the "if" direction of the central limit
  theorem for two-sample rank statistics (Proposition A.5.3) for indicator scores (sampling
  without replacement); general scores are covered in `Statistics/RankCLTDistributionFunction.lean`
  (`tendsto_rankStdLaw_of_lindeberg`); the "only if" direction is
  `tendsto_rankLindebergRatio_of_tendsto_rankStdLaw` (`Statistics/RankCLTConverse.lean`).
* The permutation critical values of Problem 3.8.3 (its null limit is in
  `EmpiricalProcess.Statistics.KSample`; those of Problem 3.8.2 are in
  `EmpiricalProcess.Statistics.KSamplePermutation` and
  `EmpiricalProcess.Statistics.KSamplePermutationNull`); Problem 3.8.4 is false as stated
  (`not_condWeakConvOuterProb_defBootLaw` in `EmpiricalProcess.Statistics.DeficientBootstrap`);
  Example 3.8.5 is in `EmpiricalProcess.Statistics.TwoSampleUniversalClass`; Example 3.8.4 only
  through the VC-subgraph forms of Theorems 3.8.6–3.8.7
  (`condWeakConvOuterProb_poolBootLawLInf_of_vc`,
  `ae_tendsto_dBL_poolBootLawLInf_of_vc`). The convergence `c̃_{m,n}, ĉ_{m,n} → c_H` of
  the critical values, the consistency of the tests and the limit of `D̂_{m,n}` (p. 511) are in
  `EmpiricalProcess.Statistics.TwoSampleTests` and
  `EmpiricalProcess.Statistics.TwoSampleBootstrapTests`, and under the null hypothesis with no
  assumed step in `EmpiricalProcess.Statistics.TwoSampleCriticalValuesNull` (null hypothesis)
  and `EmpiricalProcess.Statistics.TwoSampleAlternatives` (alternatives); the strict crossing
  of the limit of the norm at `c_H` is derived from Corollary A.2.10 in
  `EmpiricalProcess.Statistics.GaussianUpperQuantile`.
* Asymptotic measurability (second clauses) of the processes jointly in data and weights; only
  conditional laws given the data are modelled.

## Implementation notes

Overlaps with `Bootstrap/FiniteDim.lean`, kept separate there: `tendsto_mean_exp_pow_of_tendsto`
generalizes `tendsto_mean_exp_pow` (the case `k = N = n` along `atTop`), using
`tendsto_one_add_pow_exp_of_tendsto_mul`, a filter version of Mathlib's
`Complex.tendsto_one_add_pow_exp_of_tendsto`; `ae_tendsto_mean_and_moments` repeats the
strong-law block (`hA`, `hB`) of `ae_tendsto_bootMeanLaw`; `charFun_resampleMeanLaw` and
`tendsto_charFun_resampleMeanLaw` generalize `charFun_bootMeanLaw` and
`tendsto_charFun_bootMeanLaw` to resample size `k ≠ N`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal RealInnerProductSpace Matrix

/-! ### Resampling from a pooled sample -/

section Process

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

theorem abs_resampleSum_le (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ} (z : Fin N → 𝒳)
    (J : Fin k → Fin N) {f : 𝒳 → ℝ} (hf : f ∈ 𝓕) :
    |(√(k : ℝ))⁻¹ * ∑ j, (f (z (J j)) - (N : ℝ)⁻¹ * ∑ i, f (z i))| ≤
      (√(k : ℝ))⁻¹ * ∑ j, (G (z (J j)) + (N : ℝ)⁻¹ * ∑ i, G (z i)) := by
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => (abs_sub _ _).trans (add_le_add (hG f hf _) ?_)))
    (inv_nonneg.2 (Real.sqrt_nonneg _))
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hG f hf _)) (inv_nonneg.2 (Nat.cast_nonneg _))

/-- **The resampling empirical process** `k^{-1/2} ∑_{j<k} (δ_{z_{J j}} − ℍ_N)` in `ℓ^∞(𝓕)`, for
pooled data `z : Fin N → 𝒳` with empirical measure `ℍ_N = N⁻¹ ∑ᵢ δ_{zᵢ}` and an index map
`J : Fin k → Fin N` (the library's common form of the processes of §3.8.1–3.8.2, pp. 507–511).
With `J` the restriction of a permutation `σ` of `Fin N` to `Fin k` and `k = m` it is the
permutation process `√m(ℙ̃_{m,N} − ℍ_N)` (p. 508); with `J` an arbitrary map it is the two-sample
bootstrap process `√m(ℙ̂_{m,N} − ℍ_N)` (p. 510); with `k = N` it is Efron's bootstrap process
`bootProcLInf` (`resampleProcLInf_eq_bootProcLInf`). -/
noncomputable def resampleProcLInf (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ} (z : Fin N → 𝒳)
    (J : Fin k → Fin N) : LInf 𝓕 :=
  ⟨fun f => (√(k : ℝ))⁻¹ * ∑ j, ((f : 𝒳 → ℝ) (z (J j)) - (N : ℝ)⁻¹ * ∑ i, (f : 𝒳 → ℝ) (z i)),
    memℓp_infty_iff.2 ⟨(√(k : ℝ))⁻¹ * ∑ j, (G (z (J j)) + (N : ℝ)⁻¹ * ∑ i, G (z i)), by
      rintro _ ⟨f, rfl⟩
      show ‖_‖ ≤ _
      rw [Real.norm_eq_abs]
      exact abs_resampleSum_le hG z J f.2⟩⟩

theorem resampleProcLInf_apply (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ} (z : Fin N → 𝒳)
    (J : Fin k → Fin N) (f : 𝓕) :
    resampleProcLInf hG z J f =
      (√(k : ℝ))⁻¹ * ∑ j, ((f : 𝒳 → ℝ) (z (J j)) - (N : ℝ)⁻¹ * ∑ i, (f : 𝒳 → ℝ) (z i)) :=
  rfl

/-- For `k = N` the resampling process is Efron's bootstrap process. -/
theorem resampleProcLInf_eq_bootProcLInf (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ}
    (x : Fin n → 𝒳) (I : Fin n → Fin n) : resampleProcLInf hG x I = bootProcLInf hG x I :=
  rfl

/-- **The conditional law of the two-sample bootstrap process given the pooled sample**
(§3.8.2, p. 510): the law of `resampleProcLInf hG z J` for `J` uniform on `Fin k → Fin N`, that
is, of `√k(ℙ̂_{k,N} − ℍ_N)` for `k` independent draws from `ℍ_N`. The book's `√m(ℙ̂_{m,N} − ℍ_N)`
is `k = m`, `N = m + n`; `k = n` gives the second-sample process `√n(ℚ̂_{n,N} − ℍ_N)`. -/
noncomputable def poolBootLawLInf (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N : ℕ} (z : Fin N → 𝒳)
    (k : ℕ) : Measure (LInf 𝓕) :=
  unifLaw (resampleProcLInf hG z (k := k))

instance (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N : ℕ} (z : Fin N → 𝒳) (k : ℕ)
    [Nonempty (Fin k → Fin N)] : IsProbabilityMeasure (poolBootLawLInf hG z k) :=
  isProbabilityMeasure_unifLaw _

/-- **The conditional law of the permutation process given the pooled sample** (§3.8.1,
pp. 507–508): the law of `√k(ℙ̃_{k,N} − ℍ_N) = k^{-1/2} ∑_{i<k} (δ_{z_{σ i}} − ℍ_N)` for `σ`
uniform on the permutations of `Fin N`, i.e. of the normalized mean of a sample of size `k`
drawn without replacement from the pooled sample. The book's process is `k = m`, `N = m + n`
(it writes `Z_{N R_i}` with `R = σ` a uniform random permutation). -/
noncomputable def permLawLInf (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N : ℕ} (z : Fin N → 𝒳) {k : ℕ}
    (hk : k ≤ N) : Measure (LInf 𝓕) :=
  unifLaw fun σ : Equiv.Perm (Fin N) => resampleProcLInf hG z fun j : Fin k => σ (Fin.castLE hk j)

instance (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N : ℕ} (z : Fin N → 𝒳) {k : ℕ} (hk : k ≤ N) :
    IsProbabilityMeasure (permLawLInf hG z hk) :=
  isProbabilityMeasure_unifLaw _

/-- `Fin m → Fin (m + n)` is nonempty: the two-sample bootstrap law is a probability measure. -/
instance nonempty_fin_arrow_fin_add (m n : ℕ) : Nonempty (Fin m → Fin (m + n)) :=
  ⟨fun i => Fin.castAdd n i⟩

/-- The sums over the pooled sample `(x₁, …, x_m, y₁, …, y_n)` split. -/
theorem sum_comp_append {m n : ℕ} (x : Fin m → 𝒳) (y : Fin n → 𝒳) (f : 𝒳 → ℝ) :
    ∑ i, f (Fin.append x y i) = ∑ i, f (x i) + ∑ j, f (y j) := by
  simp [Fin.sum_univ_add]

/-- **The pooled empirical measure** (§3.8, p. 507): with `N = m + n` and `λ_N = m/N`,
`ℙ_m f − ℍ_N f = (1 − λ_N)(ℙ_m f − ℚ_n f)`, so the Kolmogorov–Smirnov test is equivalent to a test
based on the discrepancy between `ℙ_m` and `ℍ_N`. -/
theorem mean_sub_poolMean {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : Fin m → 𝒳)
    (y : Fin n → 𝒳) (f : 𝒳 → ℝ) :
    (m : ℝ)⁻¹ * ∑ i, f (x i) - ((m + n : ℕ) : ℝ)⁻¹ * ∑ i, f (Fin.append x y i) =
      (1 - (m : ℝ) / (m + n : ℕ)) *
        ((m : ℝ)⁻¹ * ∑ i, f (x i) - (n : ℝ)⁻¹ * ∑ j, f (y j)) := by
  rw [sum_comp_append]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  push_cast
  field_simp
  ring

/-- **The permutation statistic** (§3.8.1, p. 509): for a permutation `σ` of the pooled sample,
`√(mn/N) (ℙ̃_{m,N} f − ℚ̃_{n,N} f) = (1 − λ_N)^{-1/2} √m(ℙ̃_{m,N} − ℍ_N) f` with `λ_N = m/N`, so
`D̃_{m,n} = (1 − λ_N)^{-1/2} ‖√m(ℙ̃_{m,N} − ℍ_N)‖_𝓕`. -/
theorem sqrt_mul_permMean_sub_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (z : Fin (m + n) → 𝒳)
    (σ : Equiv.Perm (Fin (m + n))) (f : 𝒳 → ℝ) :
    √((m : ℝ) * n / (m + n)) * ((m : ℝ)⁻¹ * ∑ i : Fin m, f (z (σ (Fin.castAdd n i))) -
        (n : ℝ)⁻¹ * ∑ j : Fin n, f (z (σ (Fin.natAdd m j)))) =
      (√(1 - (m : ℝ) / (m + n)))⁻¹ * ((√(m : ℝ))⁻¹ * ∑ i : Fin m,
        (f (z (σ (Fin.castLE (Nat.le_add_right m n) i))) -
          ((m + n : ℕ) : ℝ)⁻¹ * ∑ l, f (z l))) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hS : ∑ l, f (z l) = ∑ i : Fin m, f (z (σ (Fin.castAdd n i))) +
      ∑ j : Fin n, f (z (σ (Fin.natAdd m j))) := by
    rw [← Fin.sum_univ_add (f := fun l => f (z (σ l)))]
    exact (Equiv.sum_comp σ (fun l => f (z l))).symm
  have hc : ∀ i : Fin m, Fin.castLE (Nat.le_add_right m n) i = Fin.castAdd n i := fun _ => rfl
  simp only [hc]
  rw [hS, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  set A := ∑ i : Fin m, f (z (σ (Fin.castAdd n i)))
  set B := ∑ j : Fin n, f (z (σ (Fin.natAdd m j)))
  have h1 : 1 - (m : ℝ) / (m + n) = n / (m + n) := by field_simp; ring
  rw [h1, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ m + n),
    Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ m + n), Real.sqrt_mul hm'.le]
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm'
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hsN : 0 < √((m : ℝ) + n) := Real.sqrt_pos.2 (by positivity)
  push_cast
  field_simp
  rw [Real.sq_sqrt hm'.le, Real.sq_sqrt hn'.le, Real.sq_sqrt (by positivity)]
  ring

end Process

/-! ### Finite-dimensional limits of resampled means -/

section Deterministic

/-- `(1 + gᵢ)^{kᵢ} → exp t` whenever `kᵢ → ∞` and `kᵢ gᵢ → t`, along any filter (the library's
form, for an arbitrary index, of Mathlib's `Complex.tendsto_one_add_pow_exp_of_tendsto`). -/
theorem tendsto_one_add_pow_exp_of_tendsto_mul {ι : Type*} {l : Filter ι} {k : ι → ℕ}
    {g : ι → ℂ} {t : ℂ} (hk : Tendsto k l atTop)
    (hg : Tendsto (fun i => (k i : ℂ) * g i) l (𝓝 t)) :
    Tendsto (fun i => (1 + g i) ^ k i) l (𝓝 (exp t)) := by
  have hinv : Tendsto (fun i => ((k i : ℂ))⁻¹) l (𝓝 0) := by
    have h : Tendsto (fun i => ((k i : ℝ))⁻¹) l (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk)
    have := (continuous_ofReal.tendsto 0).comp h
    simpa [Function.comp_def] using this
  have hg0 : Tendsto g l (𝓝 0) := by
    have := hinv.mul hg
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [hk.eventually_gt_atTop 0] with i hi
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hi.ne'), one_mul]
  have hg0' : Tendsto (fun i => ‖g i‖) l (𝓝 0) := by simpa using hg0.norm
  have hsmall : ∀ᶠ i in l, ‖g i‖ < 1 / 2 := hg0'.eventually (gt_mem_nhds (by norm_num))
  have hdiff : Tendsto (fun i => (k i : ℂ) * (log (1 + g i) - g i)) l (𝓝 0) := by
    have hb : Tendsto (fun i => ‖(k i : ℂ) * g i‖ * ‖g i‖) l (𝓝 0) := by
      simpa using hg.norm.mul hg0'
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hsmall] with i hi
    have h1 := norm_log_one_add_sub_self_le (hi.trans (by norm_num))
    have h3 : (1 - ‖g i‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h2 : ‖g i‖ ^ 2 * (1 - ‖g i‖)⁻¹ / 2 ≤ ‖g i‖ * ‖g i‖ := by
      have : ‖g i‖ ^ 2 * (1 - ‖g i‖)⁻¹ ≤ ‖g i‖ ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      nlinarith
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)
  have hlog : Tendsto (fun i => (k i : ℂ) * log (1 + g i)) l (𝓝 t) := by
    have := hg.add hdiff
    rw [add_zero] at this
    refine this.congr fun i => ?_
    ring
  refine ((continuous_exp.tendsto t).comp hlog).congr' ?_
  filter_upwards [hsmall] with i hi
  have hne : 1 + g i ≠ 0 := by
    intro h
    have : ‖g i‖ = 1 := by rw [show g i = -1 by linear_combination h]; simp
    linarith
  simp only [Function.comp_apply]
  rw [Complex.exp_natCast_mul, Complex.exp_log hne]

/-- **Triangular-array limit for `ψᵢ^{kᵢ}`** (the Lindeberg step for resampled means, the
library's general form of `tendsto_mean_exp_pow`). Let `a i j` (`j < Nᵢ`) be real numbers with
`∑_j a i j = 0`, `(kᵢ/Nᵢ) ∑_j (a i j)² → σ²` and `max_j |a i j| → 0`, along any filter on which
`kᵢ → ∞` and eventually `Nᵢ > 0`. Then `(Nᵢ⁻¹ ∑_j exp (i a i j))^{kᵢ} → exp (−σ²/2)`. -/
theorem tendsto_mean_exp_pow_of_tendsto {ι : Type*} {l : Filter ι} {N k : ι → ℕ}
    {a : (i : ι) → Fin (N i) → ℝ} {σ2 : ℝ} (hk : Tendsto k l atTop)
    (hN : ∀ᶠ i in l, 0 < N i) (hsum : ∀ i, ∑ j, a i j = 0)
    (hsq : Tendsto (fun i => (k i : ℝ) / N i * ∑ j, a i j ^ 2) l (𝓝 σ2))
    (hmax : ∀ δ > 0, ∀ᶠ i in l, ∀ j, |a i j| ≤ δ) :
    Tendsto (fun i => ((N i : ℂ)⁻¹ * ∑ j, exp (a i j * I)) ^ k i) l
      (𝓝 (exp (-(σ2 : ℂ) / 2))) := by
  set g : ι → ℂ := fun i => (N i : ℂ)⁻¹ * ∑ j, (exp (a i j * I) - 1) with hg
  set R : ι → ℂ := fun i => ∑ j, (exp (a i j * I) - 1 - a i j * I + (a i j : ℂ) ^ 2 / 2)
    with hR_def
  set c : ι → ℝ := fun i => (k i : ℝ) / N i with hc_def
  have hc0 : ∀ i, 0 ≤ c i := fun i => by positivity
  have hR : Tendsto (fun i => (c i : ℂ) * R i) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set C := |σ2| + 1 with hC_def
    have hC : 0 < C := by positivity
    have hb : ∀ᶠ i in l, c i * ∑ j, a i j ^ 2 < C :=
      hsq.eventually (gt_mem_nhds (by linarith [le_abs_self σ2]))
    set δ := min 1 (ε / (2 * C)) with hδ_def
    have hδ : 0 < δ := by positivity
    filter_upwards [hb, hmax δ hδ] with i hbi hmi
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 i)]
    calc c i * ‖R i‖
        ≤ c i * ∑ j, δ * a i j ^ 2 := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)) (hc0 i)
          have h1 := hmi j
          refine (norm_exp_mul_I_sub_le (h1.trans (min_le_left _ _))).trans ?_
          rw [pow_succ', ← sq_abs (a i j)]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = δ * (c i * ∑ j, a i j ^ 2) := by rw [← Finset.mul_sum]; ring
      _ ≤ δ * C := mul_le_mul_of_nonneg_left hbi.le hδ.le
      _ ≤ ε / (2 * C) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
      _ < ε := by field_simp; linarith
  have hkg : ∀ᶠ i in l, (k i : ℂ) * g i =
      (c i : ℂ) * R i - ((c i * ∑ j, a i j ^ 2 : ℝ) : ℂ) / 2 := by
    filter_upwards [hN] with i hi
    have hs : ∑ j, (a i j : ℂ) = 0 := by exact_mod_cast hsum i
    have hN' : (N i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
    simp only [hg, hR_def, hc_def]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_div, hs]
    push_cast
    field_simp
    simp only [mul_comm I]
    ring
  have hlim : Tendsto (fun i => (k i : ℂ) * g i) l (𝓝 (0 - (σ2 : ℂ) / 2)) := by
    refine (hR.sub (((continuous_ofReal.tendsto _).comp hsq).div_const 2)).congr' ?_
    filter_upwards [hkg] with i hi
    exact hi.symm
  have := tendsto_one_add_pow_exp_of_tendsto_mul hk hlim
  rw [zero_sub, ← neg_div] at this
  refine this.congr' ?_
  filter_upwards [hN] with i hi
  simp only [hg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, mul_sub]
  rw [inv_mul_cancel₀ (by exact_mod_cast hi.ne')]
  ring

end Deterministic

section ResampleMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The centered, normalized resampled mean `k^{-1/2} ∑_{j<k} (y_{J j} − ȳ_N)` of a resample of
size `k` from `y : Fin N → E`, for the index map `J : Fin k → Fin N` (`ȳ_N = N⁻¹ ∑ᵢ yᵢ`). -/
noncomputable def resampleMean {N : ℕ} (y : Fin N → E) (k : ℕ) (J : Fin k → Fin N) : E :=
  (√(k : ℝ))⁻¹ • ∑ j, (y (J j) - (N : ℝ)⁻¹ • ∑ i, y i)

variable [MeasurableSpace E]

/-- **The bootstrap law of a resampled mean**: the law of `resampleMean y k J` for `J` uniform on
`Fin k → Fin N`, i.e. for `k` independent draws from the empirical distribution of
`y₀, …, y_{N−1}` (for `k = N` this is `bootMeanLaw`). -/
noncomputable def resampleMeanLaw {N : ℕ} (y : Fin N → E) (k : ℕ) : Measure E :=
  unifLaw (resampleMean y k)

/-- The characteristic function of the resampled-mean law factorizes as `ψ(t)^k`, with
`ψ(t) = N⁻¹ ∑_{l<N} exp (i ⟪(y_l − ȳ_N)/√k, t⟫)`. -/
theorem charFun_resampleMeanLaw [MeasurableSingletonClass E] {N : ℕ} (y : Fin N → E) (k : ℕ)
    (t : E) :
    charFun (resampleMeanLaw y k) t = ((N : ℂ)⁻¹ * ∑ l : Fin N,
      exp (⟪(√(k : ℝ))⁻¹ • (y l - (N : ℝ)⁻¹ • ∑ i, y i), t⟫ * I)) ^ k := by
  rw [resampleMeanLaw, charFun_unifLaw]
  have h : ∀ J : Fin k → Fin N, exp (⟪resampleMean y k J, t⟫ * I) =
      ∏ j, exp (⟪(√(k : ℝ))⁻¹ • (y (J j) - (N : ℝ)⁻¹ • ∑ i, y i), t⟫ * I) := by
    intro J
    rw [resampleMean, Finset.smul_sum, sum_inner, ofReal_sum, Finset.sum_mul, exp_sum]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (l : Fin N) =>
    exp (⟪(√(k : ℝ))⁻¹ • (y l - (N : ℝ)⁻¹ • ∑ i, y i), t⟫ * I))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, mul_pow, Nat.cast_pow, inv_pow]

end ResampleMean

section PathwiseCLT

variable {d : ℕ}

/-- **Pathwise CLT for resampled means** (the finite-dimensional part of Theorems 3.8.6–3.8.7,
p. 511, "the finite-dimensional convergence follows from the Lindeberg theorem", for a general
triangular array of pooled data). Let `y i : Fin (Nᵢ) → ℝ^d` along any filter on which the
resample size `kᵢ → ∞` and eventually `Nᵢ > 0`. If the pooled means converge to `m0`, the
pooled second moments `Nᵢ⁻¹ ∑_j y_{ij,a} y_{ij,b}` converge to `M a b`, and
`max_j ‖y_{ij}‖² = o(kᵢ)`, then the characteristic function of the resampled-mean law converges
to `exp (−σ²(t)/2)` with `σ²(t) = ∑_{a,b} t_a t_b M_{ab} − ⟪m0, t⟫²`. No relation between `kᵢ`
and `Nᵢ` is needed beyond the `o(kᵢ)` condition. -/
theorem tendsto_charFun_resampleMeanLaw {ι : Type*} {l : Filter ι} {N k : ι → ℕ}
    {y : (i : ι) → Fin (N i) → EuclideanSpace ℝ (Fin d)} {m0 : EuclideanSpace ℝ (Fin d)}
    {M : Fin d → Fin d → ℝ} (hk : Tendsto k l atTop) (hN : ∀ᶠ i in l, 0 < N i)
    (h1 : Tendsto (fun i => (N i : ℝ)⁻¹ • ∑ j, y i j) l (𝓝 m0))
    (h2 : ∀ a b, Tendsto (fun i => (N i : ℝ)⁻¹ * ∑ j, y i j a * y i j b) l (𝓝 (M a b)))
    (hmax : ∀ η > 0, ∀ᶠ i in l, ∀ j, ‖y i j‖ ^ 2 ≤ η * k i)
    (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i => charFun (resampleMeanLaw (y i) (k i)) t) l
      (𝓝 (exp (-((∑ a, ∑ b, t a * t b * M a b - ⟪m0, t⟫ ^ 2 : ℝ) : ℂ) / 2))) := by
  simp_rw [charFun_resampleMeanLaw]
  set ybar : ι → EuclideanSpace ℝ (Fin d) := fun i => (N i : ℝ)⁻¹ • ∑ j, y i j with hybar
  set u : ι → ℝ := fun i => ⟪ybar i, t⟫ with hu_def
  set a : (i : ι) → Fin (N i) → ℝ := fun i j => ⟪(√(k i : ℝ))⁻¹ • (y i j - ybar i), t⟫
    with ha
  have ha' : ∀ i j, a i j = (√(k i : ℝ))⁻¹ * (⟪y i j, t⟫ - u i) := by
    intro i j
    simp only [ha, hu_def, inner_smul_left, inner_sub_left]
    simp
  have hv : ∀ i, 0 < N i → ∑ j, ⟪y i j, t⟫ = (N i : ℝ) * u i := by
    intro i hi
    have hN' : (N i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
    show ∑ j, ⟪y i j, t⟫ = (N i : ℝ) * ⟪(N i : ℝ)⁻¹ • ∑ j, y i j, t⟫
    rw [inner_smul_left, ← sum_inner]
    simp only [conj_trivial]
    field_simp
  refine tendsto_mean_exp_pow_of_tendsto (a := a) hk hN ?_ ?_ ?_
  · intro i
    simp only [ha']
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos (N i) with h0 | hpos
    · have : IsEmpty (Fin (N i)) := by rw [h0]; infer_instance
      simp [h0]
    · rw [hv i hpos, sub_self, mul_zero]
  · set q : ι → ℝ := fun i => (N i : ℝ)⁻¹ * ∑ j, ⟪y i j, t⟫ ^ 2 with hq_def
    have hu : Tendsto u l (𝓝 ⟪m0, t⟫) := h1.inner tendsto_const_nhds
    have hq : Tendsto q l (𝓝 (∑ a, ∑ b, t a * t b * M a b)) := by
      have : q = fun i => ∑ a, ∑ b, t a * t b * ((N i : ℝ)⁻¹ * ∑ j, y i j a * y i j b) := by
        funext i
        simp only [q, inner_sq_eq_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
        (h2 a b).const_mul _
    refine (hq.sub (hu.pow 2)).congr' ?_
    filter_upwards [hN, hk.eventually_gt_atTop 0] with i hNi hki
    have hN' : (N i : ℝ) ≠ 0 := by exact_mod_cast hNi.ne'
    have hk' : (k i : ℝ) ≠ 0 := by exact_mod_cast hki.ne'
    have e1 : ∑ j, a i j ^ 2 = (k i : ℝ)⁻¹ * ∑ j, (⟪y i j, t⟫ - u i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ha', mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have e2 : ∑ j, (⟪y i j, t⟫ - u i) ^ 2 =
        ∑ j, ⟪y i j, t⟫ ^ 2 - 2 * u i * ∑ j, ⟪y i j, t⟫ + N i * u i ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      congr 1
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2, hv i hNi]
    simp only [q]
    field_simp
    ring
  · intro δ hδ
    set C := ‖t‖ ^ 2 + 1 with hC_def
    have hC : 0 < C := by positivity
    set η := δ ^ 2 / (4 * C) with hη_def
    have hη : 0 < η := by positivity
    have hB : ∀ᶠ i in l, ‖ybar i‖ ^ 2 ≤ η * k i := by
      have h3 : ∀ᶠ i in l, ‖ybar i‖ < ‖m0‖ + 1 :=
        h1.norm.eventually (gt_mem_nhds (lt_add_one _))
      have h4 := (tendsto_natCast_atTop_atTop.comp hk).eventually_ge_atTop
        ((‖m0‖ + 1) ^ 2 / η)
      filter_upwards [h3, h4] with i h3 h4
      simp only [Function.comp_apply] at h4
      rw [div_le_iff₀ hη] at h4
      nlinarith [norm_nonneg (ybar i)]
    filter_upwards [hmax η hη, hB, hk.eventually_gt_atTop 0] with i hA hB hki j
    have hk' : (0 : ℝ) < k i := by exact_mod_cast hki
    have h5 : |a i j| ≤ ‖(√(k i : ℝ))⁻¹ • (y i j - ybar i)‖ * ‖t‖ :=
      abs_real_inner_le_norm _ _
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)] at h5
    have h6 : ‖y i j - ybar i‖ ^ 2 ≤ 2 * (‖y i j‖ ^ 2 + ‖ybar i‖ ^ 2) := by
      calc ‖y i j - ybar i‖ ^ 2 ≤ (‖y i j‖ + ‖ybar i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        _ ≤ _ := by nlinarith [sq_nonneg (‖y i j‖ - ‖ybar i‖)]
    have h7 := hA j
    have h8 : a i j ^ 2 ≤ δ ^ 2 := by
      have h9 : a i j ^ 2 ≤ ((√(k i : ℝ))⁻¹ * ‖y i j - ybar i‖ * ‖t‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h5 2
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hk'.le] at h9
      calc a i j ^ 2 ≤ _ := h9
        _ ≤ (k i : ℝ)⁻¹ * (2 * (η * k i + η * k i)) * ‖t‖ ^ 2 := by gcongr; linarith
        _ = δ ^ 2 * (‖t‖ ^ 2 / C) := by rw [hη_def]; field_simp; ring
        _ ≤ δ ^ 2 := mul_le_of_le_one_right (sq_nonneg _)
            ((div_le_one hC).2 (by linarith))
    exact abs_le_of_sq_le_sq h8 hδ.le

end PathwiseCLT

section TwoSamplePathwise

variable {d : ℕ}

/-- Normalized sums over the pooled sample `(x₀, …, x_{m−1}, y₀, …, y_{n−1})` are mixtures of the
two sample means with weights `λ_N = m/N` and `1 − λ_N` (`N = m + n`), as for
`ℍ_N = λ_N ℙ_m + (1 − λ_N) ℚ_n` (§3.8, p. 507). -/
theorem inv_smul_sum_append {V W : Type*} [AddCommGroup V] [Module ℝ V] {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (F : W → V) (x y : ℕ → W) :
    ((m + n : ℕ) : ℝ)⁻¹ • ∑ j : Fin (m + n),
        F (Fin.append (fun j : Fin m => x j) (fun j : Fin n => y j) j) =
      ((m : ℝ) / (m + n)) • ((m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, F (x j)) +
        ((n : ℝ) / (m + n)) • ((n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, F (y j)) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hN : (m : ℝ) + n ≠ 0 := by positivity
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [Fin.sum_univ_eq_sum_range (fun j => F (x j)) m,
    Fin.sum_univ_eq_sum_range (fun j => F (y j)) n, smul_add, smul_smul, smul_smul]
  congr 2
  · push_cast
    field_simp
  · push_cast
    field_simp

/-- **Pathwise CLT for the two-sample bootstrap** (the finite-dimensional part of
Theorems 3.8.6–3.8.7, p. 511, deterministic form). Let `x, y : ℕ → ℝ^d` be sequences whose
Cesàro means and second moments converge (to `mx`, `Mx` and `my`, `My`), and let `m, n → ∞`
along a filter with `m/(m + n) → r` and resample sizes `k ≥ c (m + n)` for some `c > 0`. Then the
characteristic function of the law of `k^{-1/2} ∑_{j<k} (z_{J j} − z̄_N)`, `J` uniform, for the
pooled sample `z = (x₀, …, x_{m−1}, y₀, …, y_{n−1})`, converges to that of the centered normal
law with the covariance of the mixture `r · (mx, Mx) + (1 − r) · (my, My)`. The book takes
`k = m` and `r ∈ (0, 1)`; here `r ∈ [0, 1]` and any `k ≥ c (m + n)` are allowed (`k = m`
satisfies this when `r > 0`; `k = n`, the second-sample process, when `r < 1`). -/
theorem tendsto_charFun_resampleMeanLaw_append {ι : Type*} {l : Filter ι} {m n k : ι → ℕ}
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mx my : EuclideanSpace ℝ (Fin d)}
    {Mx My : Fin d → Fin d → ℝ}
    (hx1 : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, x j) atTop (𝓝 mx))
    (hx2 : ∀ a b, Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, x j a * x j b)
      atTop (𝓝 (Mx a b)))
    (hy1 : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, y j) atTop (𝓝 my))
    (hy2 : ∀ a b, Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, y j a * y j b)
      atTop (𝓝 (My a b)))
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i => charFun (resampleMeanLaw
        (Fin.append (fun j : Fin (m i) => x j) (fun j : Fin (n i) => y j)) (k i)) t) l
      (𝓝 (exp (-((∑ a, ∑ b, t a * t b * (r * Mx a b + (1 - r) * My a b) -
        ⟪r • mx + (1 - r) • my, t⟫ ^ 2 : ℝ) : ℂ) / 2))) := by
  have hmn : ∀ᶠ i in l, 0 < m i ∧ 0 < n i :=
    (hm.eventually_gt_atTop 0).and (hn.eventually_gt_atTop 0)
  have hr' : Tendsto (fun i => (n i : ℝ) / (m i + n i)) l (𝓝 (1 - r)) := by
    refine (tendsto_const_nhds.sub hr).congr' ?_
    filter_upwards [hmn] with i hi
    have : (0 : ℝ) < m i + n i := by have := hi.1; positivity
    field_simp
    ring
  have hk : Tendsto k l atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine tendsto_atTop_mono' l ?_ ((tendsto_natCast_atTop_iff.2 hm).const_mul_atTop hc)
    filter_upwards [hkc] with i hi
    have : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
    nlinarith
  refine tendsto_charFun_resampleMeanLaw (N := fun i => m i + n i) hk
    (hmn.mono fun i hi => by have := hi.1; omega) ?_ ?_ ?_ t
  · refine ((hr.smul (hx1.comp hm)).add (hr'.smul (hy1.comp hn))).congr' ?_
    filter_upwards [hmn] with i hi
    exact (inv_smul_sum_append hi.1 hi.2 (fun v => v) x y).symm
  · intro a b
    refine ((hr.mul ((hx2 a b).comp hm)).add (hr'.mul ((hy2 a b).comp hn))).congr' ?_
    filter_upwards [hmn] with i hi
    simpa only [smul_eq_mul, Function.comp_apply] using
      (inv_smul_sum_append hi.1 hi.2 (fun v : EuclideanSpace ℝ (Fin d) => v a * v b) x y).symm
  · intro η hη
    have hnorm : ∀ {z : ℕ → EuclideanSpace ℝ (Fin d)} {Mz : Fin d → Fin d → ℝ},
        (∀ a b, Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, z j a * z j b)
          atTop (𝓝 (Mz a b))) →
        ∀ᶠ M in atTop, ∀ j < M, ‖z j‖ ^ 2 ≤ η * c * M := by
      intro z Mz hz2
      have hn2 : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, ‖z j‖ ^ 2) atTop
          (𝓝 (∑ a, Mz a a)) := by
        have : (fun M : ℕ => (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, ‖z j‖ ^ 2) = fun M : ℕ =>
            ∑ a, (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, z j a * z j a := by
          funext M
          simp_rw [EuclideanSpace.real_norm_sq_eq]
          simp only [sq, Finset.mul_sum]
          exact Finset.sum_comm
        rw [this]
        exact tendsto_finsetSum _ fun a _ => hz2 a a
      exact eventually_forall_lt_le_mul (fun j => sq_nonneg ‖z j‖) hn2 (by positivity)
    filter_upwards [hm.eventually (hnorm hx2), hn.eventually (hnorm hy2), hkc] with i hx hy hki
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · simp only [Fin.append_left]
      refine (hx j j.2).trans ?_
      have h0 : 0 ≤ η * c * n i := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hki hη.le]
    · simp only [Fin.append_right]
      refine (hy j j.2).trans ?_
      have h0 : 0 ≤ η * c * m i := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hki hη.le]

end TwoSamplePathwise

section Mixture

variable {α : Type*} [MeasurableSpace α]

/-- **The pooled law** `H = r P + (1 − r) Q` (§3.8, Theorems 3.8.1 and 3.8.6, p. 508 and p. 511,
with `r = λ`). -/
noncomputable def twoSampleMix (r : ℝ) (P Q : Measure α) : Measure α :=
  ENNReal.ofReal r • P + ENNReal.ofReal (1 - r) • Q

theorem isProbabilityMeasure_twoSampleMix {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (twoSampleMix r P Q) := by
  constructor
  simp only [twoSampleMix, _root_.add_apply, _root_.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add hr0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

theorem memLp_twoSampleMix {E : Type*} [NormedAddCommGroup E] {f : α → E} {p : ℝ≥0∞} {r : ℝ}
    {P Q : Measure α} (hP : MemLp f p P) (hQ : MemLp f p Q) : MemLp f p (twoSampleMix r P Q) :=
  (hP.smul_measure ENNReal.ofReal_ne_top).add_measure (hQ.smul_measure ENNReal.ofReal_ne_top)

theorem integral_twoSampleMix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : α → E} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {P Q : Measure α}
    (hP : Integrable f P) (hQ : Integrable f Q) :
    ∫ x, f x ∂(twoSampleMix r P Q) = r • ∫ x, f x ∂P + (1 - r) • ∫ x, f x ∂Q := by
  rw [twoSampleMix, integral_add_measure (hP.smul_measure ENNReal.ofReal_ne_top)
    (hQ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hr0, ENNReal.toReal_ofReal (by linarith)]

end Mixture

section TwoSampleAS

variable {d : ℕ}

/-- Lévy's continuity theorem in bounded Lipschitz form, along a countably generated filter, for
measures on `ℝ^d` that are eventually probability measures. -/
theorem tendsto_dBL_of_tendsto_charFun {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {L : ι → Measure (EuclideanSpace ℝ (Fin d))} {L0 : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure L0] (hL : ∀ᶠ i in l, IsProbabilityMeasure (L i))
    (h : ∀ t, Tendsto (fun i => charFun (L i) t) l (𝓝 (charFun L0 t))) :
    Tendsto (fun i => dBL (L i) L0) l (𝓝 0) := by
  refine tendsto_of_seq_tendsto fun x hx => ?_
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hx.eventually hL)
  let p : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun j =>
    ⟨L (x (j + n0)), hn0 _ (Nat.le_add_left _ _)⟩
  have hp : Tendsto p atTop (𝓝 ⟨L0, inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    show Tendsto (fun j => charFun (L (x (j + n0))) t) atTop (𝓝 (charFun L0 t))
    exact ((h t).comp hx).comp (tendsto_add_atTop_nat n0)
  have hd := tendsto_dBL_of_tendsto hp
  exact (tendsto_add_atTop_iff_nat n0).1 hd

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Almost sure convergence of the empirical means and second moments of an i.i.d. sequence in
`ℝ^d` with finite second moments (strong law of large numbers). -/
theorem ae_tendsto_mean_and_moments (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h2 : MemLp (X 0) 2 μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ i ∈ Finset.range M, X i ω) atTop
        (𝓝 μ[X 0]) ∧
      ∀ a b, Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ i ∈ Finset.range M, X i ω a * X i ω b) atTop
        (𝓝 μ[fun ω => X 0 ω a * X 0 ω b]) := by
  have hc : ∀ a, MemLp (fun ω => X 0 ω a) 2 μ := fun a => h2.eval_piLp a
  have hA := strong_law_ae X (h2.integrable one_le_two) (fun i j hij => hind.indepFun hij) hid
  have hB : ∀ a b, ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ => (M : ℝ)⁻¹ •
      ∑ i ∈ Finset.range M, X i ω a * X i ω b) atTop (𝓝 μ[fun ω => X 0 ω a * X 0 ω b]) := by
    intro a b
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) => x a * x b := by fun_prop
    exact strong_law_ae (fun i ω => X i ω a * X i ω b) ((hc a).integrable_mul (hc b))
      (fun i i' hii' => (hind.comp (fun _ x => x a * x b) fun _ => hm).indepFun hii')
      fun i => (hid i).comp hm
  filter_upwards [hA, ae_all_iff.2 fun a => ae_all_iff.2 (hB a)] with ω h1 h2
  exact ⟨h1, fun a b => by simpa only [smul_eq_mul] using h2 a b⟩

/-- **Almost sure finite-dimensional CLT for the two-sample bootstrap** (the finite-dimensional
part of Theorem 3.8.7, p. 511, for the vectors `(f₁, …, f_d)` of a finite class; and of
Theorem 3.8.6 a fortiori). Let `X₀, X₁, …` and `Y₀, Y₁, …` be i.i.d. sequences in `ℝ^d` with
finite second moments (no independence between the two sequences is needed). For almost every
`ω`, simultaneously for every countably generated nontrivial filter along which `m, n → ∞`,
`m/(m + n) → r` and the resample size satisfies `k ≥ c (m + n)` for some `c > 0`, the
bootstrap law of `k^{-1/2} ∑_{j<k} (Z_{J j} − Z̄_N)` given the pooled sample
`Z = (X₀, …, X_{m−1}, Y₀, …, Y_{n−1})` converges in the bounded Lipschitz distance to the centered
normal law with the covariance matrix of the pooled law `H = r L(X₀) + (1 − r) L(Y₀)`. The book
takes `k = m` and `λ = r ∈ (0, 1)`; `r ∈ {0, 1}` is included here, and `k = n` (the
second-sample process, admissible when `r < 1`; `k = m` needs `r > 0`). -/
theorem ae_tendsto_dBL_resampleMeanLaw_append (X Y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hX2 : MemLp (X 0) 2 μ)
    (hYind : iIndepFun Y μ) (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hY2 : MemLp (Y 0) 2 μ) :
    ∀ᵐ ω ∂μ, ∀ {ι : Type*} (l : Filter ι) [l.NeBot] [l.IsCountablyGenerated] (m n k : ι → ℕ),
      Tendsto m l atTop → Tendsto n l atTop → ∀ r : ℝ,
      Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r) → ∀ c : ℝ, 0 < c →
      (∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) →
      Tendsto (fun i => dBL (resampleMeanLaw
          (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i))
        (multivariateGaussian 0
          (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0))) id))) l (𝓝 0) := by
  filter_upwards [ae_tendsto_mean_and_moments X hXind hXid hX2,
    ae_tendsto_mean_and_moments Y hYind hYid hY2] with ω hx hy
  intro ι l _ _ m n k hm hn r hr c hc hkc
  have hr0 : 0 ≤ r := ge_of_tendsto' hr fun _ => by positivity
  have hr1 : r ≤ 1 := le_of_tendsto' hr fun _ => div_le_one_of_le₀ (by simp) (by positivity)
  set H := twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)) with hH
  have : IsProbabilityMeasure H := isProbabilityMeasure_twoSampleMix hr0 hr1 _ _
  have hXm : AEMeasurable (X 0) μ := hX2.aestronglyMeasurable.aemeasurable
  have hYm : AEMeasurable (Y 0) μ := hY2.aestronglyMeasurable.aemeasurable
  have hXmap : MemLp id 2 (μ.map (X 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hXm).2 hX2
  have hYmap : MemLp id 2 (μ.map (Y 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hYm).2 hY2
  have hH2 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 H := memLp_twoSampleMix hXmap hYmap
  have hS := posSemidef_covMatrix hH2
  have hHid : H[id] = r • μ[X 0] + (1 - r) • μ[Y 0] := by
    rw [hH, integral_twoSampleMix hr0 hr1 (hXmap.integrable one_le_two)
      (hYmap.integrable one_le_two), integral_map hXm aestronglyMeasurable_id,
      integral_map hYm aestronglyMeasurable_id]
    rfl
  have hHab : ∀ a b, H[fun x : EuclideanSpace ℝ (Fin d) => x a * x b] =
      r * μ[fun ω => X 0 ω a * X 0 ω b] + (1 - r) * μ[fun ω => Y 0 ω a * Y 0 ω b] := by
    intro a b
    have hca : ∀ {ν : Measure (EuclideanSpace ℝ (Fin d))}, MemLp id 2 ν →
        Integrable (fun x : EuclideanSpace ℝ (Fin d) => x a * x b) ν :=
      fun h => (h.eval_piLp a).integrable_mul (h.eval_piLp b)
    have hcm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => x a * x b)
        (μ.map (X 0)) := by fun_prop
    have hcm' : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => x a * x b)
        (μ.map (Y 0)) := by fun_prop
    rw [hH, integral_twoSampleMix hr0 hr1 (hca hXmap) (hca hYmap), integral_map hXm hcm,
      integral_map hYm hcm']
    rfl
  refine tendsto_dBL_of_tendsto_charFun ?_ fun t => ?_
  · filter_upwards [hm.eventually_gt_atTop 0] with i hi
    have : Nonempty (Fin (k i) → Fin (m i + n i)) := ⟨fun _ => ⟨0, by omega⟩⟩
    exact isProbabilityMeasure_unifLaw _
  · have hq : t ⬝ᵥ covMatrix H id *ᵥ t = ∑ a, ∑ b, t a * t b *
        (r * μ[fun ω => X 0 ω a * X 0 ω b] + (1 - r) * μ[fun ω => Y 0 ω a * Y 0 ω b]) -
        ⟪r • μ[X 0] + (1 - r) • μ[Y 0], t⟫ ^ 2 := by
      rw [dotProduct_covMatrix_mulVec hH2 t, hHid]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← hHab a b]
      rfl
    rw [charFun_multivariateGaussian hS, inner_zero_right, hq]
    convert tendsto_charFun_resampleMeanLaw_append hx.1 hx.2 hy.1 hy.2 hm hn hr hc hkc t
      using 2
    simp only [ofReal_zero, zero_mul, zero_sub, neg_div]

end TwoSampleAS

/-! ### The two-sample bootstrap in `ℓ^∞(𝓕)` -/

section ClassMarginals

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- The values of the resampling process at finitely many members are the resampled mean of the
corresponding vectors. -/
theorem coordVec_resampleProcLInf (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {d : ℕ} (φ : Fin d → 𝓕)
    {N k : ℕ} (z : Fin N → 𝒳) (J : Fin k → Fin N) :
    coordVec φ (resampleProcLInf hG z J) =
      resampleMean (fun l => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) (z l)) k J := by
  ext j
  simp [coordVec, resampleMean, resampleProcLInf_apply]

/-- The finite-dimensional marginals of the two-sample bootstrap law are resampled-mean laws. -/
theorem map_coordVec_poolBootLawLInf (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {d : ℕ}
    (φ : Fin d → 𝓕) {N : ℕ} (z : Fin N → 𝒳) (k : ℕ) :
    (poolBootLawLInf hG z k).map (coordVec φ) =
      resampleMeanLaw (fun l => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) (z l)) k := by
  rw [poolBootLawLInf, map_unifLaw _ (continuous_coordVec φ).measurable, resampleMeanLaw]
  congr 1
  funext J
  exact coordVec_resampleProcLInf hG φ z J

/-- The finite-dimensional marginals of the permutation law are uniform laws over permutations
of the corresponding vectors. -/
theorem map_coordVec_permLawLInf (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {d : ℕ}
    (φ : Fin d → 𝓕) {N : ℕ} (z : Fin N → 𝒳) {k : ℕ} (hk : k ≤ N) :
    (permLawLInf hG z hk).map (coordVec φ) =
      unifLaw fun σ : Equiv.Perm (Fin N) => resampleMean
        (fun l => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) (z l)) k fun j => σ (Fin.castLE hk j) := by
  rw [permLawLInf, map_unifLaw _ (continuous_coordVec φ).measurable]
  congr 1
  funext σ
  exact coordVec_resampleProcLInf hG φ z _

end ClassMarginals

section Covariance

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}

/-- The covariance matrix of the image of the pooled law. -/
theorem covMatrix_twoSampleMix_map (r : ℝ) (P Q : Measure 𝒳)
    {ψ : 𝒳 → EuclideanSpace ℝ (Fin d)} (hψ : Measurable ψ) :
    covMatrix (twoSampleMix r (P.map ψ) (Q.map ψ)) id = covMatrix (twoSampleMix r P Q) ψ := by
  have h : twoSampleMix r (P.map ψ) (Q.map ψ) = (twoSampleMix r P Q).map ψ := by
    rw [twoSampleMix, twoSampleMix, Measure.map_add _ _ hψ, Measure.map_smul _ hψ.aemeasurable,
      Measure.map_smul _ hψ.aemeasurable]
  ext a b
  simp only [covMatrix, Matrix.of_apply]
  rw [h, covariance_map (by fun_prop) (by fun_prop) hψ.aemeasurable]
  rfl

end Covariance

section Measurability

/-- The bounded Lipschitz distance from a uniform law with measurably varying atoms to a fixed
law is measurable. -/
theorem measurable_dBL_unifLaw {Ω W B : Type*} [MeasurableSpace Ω] [Fintype W]
    [PseudoMetricSpace B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace (W → B)] [OpensMeasurableSpace (W → B)] (L : Measure B)
    [IsProbabilityMeasure L] {v : Ω → W → B} (hv : Measurable v) :
    Measurable fun ω => dBL (unifLaw (v ω)) L := by
  rcases isEmpty_or_nonempty W with hW | hW
  · have : (fun ω => dBL (unifLaw (v ω)) L) = fun _ => dBL (unifLaw (fun w : W => isEmptyElim w :
        W → B)) L := by
      funext ω
      congr 2
      funext w
      exact isEmptyElim w
    rw [this]
    exact measurable_const
  · exact (lipschitzWith_dBL_unifLaw (W := W) L).continuous.measurable.comp hv

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Almost sure convergence of measurable nonnegative maps along a countably generated filter
gives convergence in probability. -/
theorem tendsto_measure_lt_of_ae_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Ω → ℝ} (hf : ∀ i, Measurable (f i))
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun i => f i ω) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => μ {ω | ε < f i ω}) l (𝓝 0) := by
  refine tendsto_of_seq_tendsto fun x hx => ?_
  have hTIM := tendstoInMeasure_of_tendsto_ae (f := fun n => f (x n)) (g := fun _ => 0)
    (fun n => (hf (x n)).aestronglyMeasurable) (hae.mono fun ω h => h.comp hx)
  have h := hTIM (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [edist_dist, Real.dist_eq, sub_zero]
  exact ENNReal.ofReal_le_ofReal (hω.le.trans (le_abs_self _))

end Measurability

section TwoSampleClass

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- The vector `(f₁(x), …, f_d(x))` of finitely many members of `𝓕`. -/
theorem measurable_toLp_coord {d : ℕ} (φ : Fin d → 𝓕)
    (hφm : ∀ j, Measurable (φ j : 𝒳 → ℝ)) :
    Measurable fun x : 𝒳 => (WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x :
      EuclideanSpace ℝ (Fin d)) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 hφm)

/-- **Almost sure marginal convergence of the two-sample bootstrap** (the finite-dimensional
part of Theorem 3.8.7, p. 511; the book obtains it from the Lindeberg theorem). Let
`X₀, X₁, …` be i.i.d. with law `P = L(X₀)` and `Y₀, Y₁, …` i.i.d. with law `Q = L(Y₀)` (no
independence between the two sequences is used), and let `φ₁, …, φ_d ∈ 𝓕` be measurable with
`φⱼ ∈ L₂(P) ∩ L₂(Q)`. For almost every `ω`, simultaneously for every countably generated
nontrivial filter along which `m, n → ∞`, `m/N → r` and `k ≥ c N` (`N = m + n`, `c > 0`), the
marginal at `(φ₁, …, φ_d)` of the conditional law of the two-sample bootstrap process
`√k(ℙ̂_{k,N} − ℍ_N)` given the pooled sample converges in the bounded Lipschitz distance to the
centered normal law with the covariance of `(φⱼ)` under `H = r P + (1 − r) Q`, the marginal of
the `H`-Brownian bridge `𝔾_H`. No integrable envelope and no Donsker property is needed for
this part (the book assumes the Donsker property under `P` and `Q`); `r = λ ∈ [0, 1]`, and `k`
is arbitrary with `k ≥ c N` (the book: `k = m`, `λ ∈ (0, 1)`; `k = m` needs `r > 0` and
`k = n` needs `r < 1`). -/
theorem ae_tendsto_dBL_map_coordVec_poolBootLawLInf (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {d : ℕ} (φ : Fin d → 𝓕) (hφm : ∀ j, Measurable (φ j : 𝒳 → ℝ))
    (hP2 : ∀ j, MemLp (φ j : 𝒳 → ℝ) 2 (μ.map (X 0)))
    (hQ2 : ∀ j, MemLp (φ j : 𝒳 → ℝ) 2 (μ.map (Y 0))) :
    ∀ᵐ ω ∂μ, ∀ {ι : Type*} (l : Filter ι) [l.NeBot] [l.IsCountablyGenerated] (m n k : ι → ℕ),
      Tendsto m l atTop → Tendsto n l atTop → ∀ r : ℝ,
      Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r) → ∀ c : ℝ, 0 < c →
      (∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) →
      Tendsto (fun i => dBL ((poolBootLawLInf hG
          (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)).map
            (coordVec φ))
        (multivariateGaussian 0 (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
          fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x))) l (𝓝 0) := by
  set ψ : 𝒳 → EuclideanSpace ℝ (Fin d) := fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x
    with hψ_def
  have hψ : Measurable ψ := measurable_toLp_coord φ hφm
  have hV2 : ∀ {Z : ℕ → Ω → 𝒳}, (∀ i, Measurable (Z i)) →
      (∀ j, MemLp (φ j : 𝒳 → ℝ) 2 (μ.map (Z 0))) → MemLp (fun ω => ψ (Z 0 ω)) 2 μ := by
    intro Z hZ h2
    refine MemLp.of_eval_piLp fun j => ?_
    exact (memLp_map_measure_iff (hφm j).aestronglyMeasurable
      (hZ 0).aemeasurable).1 (h2 j)
  filter_upwards [ae_tendsto_dBL_resampleMeanLaw_append (fun i ω => ψ (X i ω))
    (fun i ω => ψ (Y i ω)) (hXind.comp (fun _ => ψ) fun _ => hψ) (fun i => (hXid i).comp hψ)
    (hV2 hX hP2) (hYind.comp (fun _ => ψ) fun _ => hψ) (fun i => (hYid i).comp hψ)
    (hV2 hY hQ2)] with ω hω
  intro ι l _ _ m n k hm hn r hr c hc hkc
  have h := hω l m n k hm hn r hr c hc hkc
  have hmap : ∀ {Z : ℕ → Ω → 𝒳}, (∀ i, Measurable (Z i)) →
      μ.map (fun ω => ψ (Z 0 ω)) = (μ.map (Z 0)).map ψ := fun hZ =>
    (Measure.map_map hψ (hZ 0)).symm
  rw [hmap hX, hmap hY, covMatrix_twoSampleMix_map r _ _ hψ] at h
  refine h.congr fun i => ?_
  rw [map_coordVec_poolBootLawLInf]
  congr 2
  funext l
  refine Fin.addCases (fun j => ?_) (fun j => ?_) l <;> simp [ψ]

end TwoSampleClass

/-! ### Assembly: marginals and asymptotic equicontinuity -/

section Assembly

variable {T : Type*}

/-- `tendsto_dBL_of_marginals_of_osc` for laws that are only eventually probability measures
(as the resampling laws over the empty set of index maps `Fin k → Fin 0`, `k > 0`). -/
theorem tendsto_dBL_of_marginals_of_osc_of_eventually {ι : Type*} {l : Filter ι}
    {L : ι → Measure (LInf T)} (hL : ∀ᶠ i in l, IsProbabilityMeasure (L i))
    {ν : Measure (LInf T)} [IsProbabilityMeasure ν] {ρ : T → T → ℝ} {D : Set T}
    (hnet : ∀ δ > 0, ∃ m, ∃ φ : Fin m → T, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    (hcont : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hmarg : ∀ m (φ : Fin m → T), (∀ j, φ j ∈ D) →
      Tendsto (fun i => dBL ((L i).map (coordVec φ)) (ν.map (coordVec φ))) l (𝓝 0))
    (hosc : ∀ ε > 0, ∃ δ > 0,
      limsup (fun i => ∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂(L i)) l
        ≤ ENNReal.ofReal ε) :
    Tendsto (fun i => dBL (L i) ν) l (𝓝 0) := by
  classical
  let L' : ι → Measure (LInf T) := fun i => if IsProbabilityMeasure (L i) then L i else ν
  have hL' : ∀ i, IsProbabilityMeasure (L' i) := fun i => by
    by_cases h : IsProbabilityMeasure (L i)
    · simp [L', h]
    · simp only [L', h, ite_false]
      infer_instance
  have heq : ∀ᶠ i in l, L' i = L i := hL.mono fun i h => by simp [L', h]
  have h := tendsto_dBL_of_marginals_of_osc (L := L') hnet hcont
    (fun m φ hφ => (hmarg m φ hφ).congr' (heq.mono fun i h =>
      congrArg (fun L₀ : Measure (LInf T) => dBL (L₀.map (coordVec φ)) (ν.map (coordVec φ)))
        h.symm))
    (fun ε hε => by
      obtain ⟨δ, hδ, h⟩ := hosc ε hε
      refine ⟨δ, hδ, le_of_eq_of_le (limsup_congr (heq.mono fun i h =>
        congrArg (fun L₀ : Measure (LInf T) =>
          ∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂L₀) h)) h⟩)
  exact h.congr' (heq.mono fun i h => congrArg (fun L₀ : Measure (LInf T) => dBL L₀ ν) h)

/-- **Conditional weak convergence in outer probability from marginals and asymptotic
equicontinuity** (the in-probability assembly step in the proofs of Theorems 2.9.6, 3.7.1,
3.8.1 and 3.8.6 of van der Vaart and Wellner (2023), pp. 271–272, 494–498, 508–511, for an
arbitrary random law). Let `κ i ω` be random laws on `ℓ^∞(T)`, eventually probability measures,
`ν` a Borel probability measure almost all of whose paths are uniformly `ρ`-continuous, and
`D ⊆ T` a set containing finite `δ`-nets for every `δ > 0`. If the marginals of `κ i` at points
of `D` converge to those of `ν` in `d_BL` in outer probability, and the oscillation term
`∫_* min(2, osc_δ) dκ i ω` is small in outer probability for small `δ`, then
`d_BL(κ i, ν) → 0` in outer probability (`CondWeakConvOuterProb`). -/
theorem condWeakConvOuterProb_of_marginals_of_osc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} {l : Filter ι} {κ : ι → Ω → Measure (LInf T)}
    (hκ : ∀ᶠ i in l, ∀ ω, IsProbabilityMeasure (κ i ω)) {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν] {ρ : T → T → ℝ} {D : Set T}
    (hnet : ∀ δ > 0, ∃ m, ∃ φ : Fin m → T, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    (hcont : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hmarg : ∀ m (φ : Fin m → T), (∀ j, φ j ∈ D) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ {ω | ε < dBL ((κ i ω).map (coordVec φ)) (ν.map (coordVec φ))}) l
        (𝓝 0))
    (hosc : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ᶠ i in l,
      μ {ω | ENNReal.ofReal ε < ∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂(κ i ω)} ≤
        ENNReal.ofReal η) :
    CondWeakConvOuterProb μ κ l ν := by
  rw [condWeakConvOuterProb_iff]
  intro ε hε
  have hε₃ : 0 < ε / 3 := by positivity
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  obtain ⟨δ, hδ, hev1⟩ := hosc (ε / 3) hε₃ (r / 2) (half_pos hr)
  have hr0' : ∀ N : ℕ, 0 < min δ (1 / ((N : ℝ) + 1)) := fun N => lt_min hδ (by positivity)
  choose k φ hφD hφnet using fun N : ℕ => hnet _ (hr0' N)
  choose jf hjf using hφnet
  have hrad0 : Tendsto (fun N : ℕ => min δ (1 / ((N : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun N => (hr0' N).le) (fun N => min_le_right _ _)
  obtain ⟨N, hN⟩ := ((tendsto_integral_min_norm_sub_proj ν hcont φ jf hrad0 hjf).eventually
    (gt_mem_nhds hε₃)).exists
  have hjfN : ∀ t, ρ t (φ N (jf N t)) < δ := fun t => (hjf N t).trans_le (min_le_left _ _)
  have hev2 := (hmarg (k N) (φ N) (hφD N) (ε / 3) hε₃).eventually
    (Iic_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hr)))
  filter_upwards [hev1, hev2, hκ] with i h1 h2 hκi
  have hsub : {ω | ε < dBL (κ i ω) ν} ⊆
      {ω | ENNReal.ofReal (ε / 3) <
        ∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂(κ i ω)} ∪
      {ω | ε / 3 < dBL ((κ i ω).map (coordVec (φ N))) (ν.map (coordVec (φ N)))} := by
    intro ω hω
    have hω' : ε < dBL (κ i ω) ν := hω
    have := hκi ω
    have hd := dBL_le_osc_add_marginal (κ i ω) ν (φ N) (jf N) hjfN
    by_cases hA : ε / 3 < (∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂(κ i ω)).toReal
    · left
      have hne : (∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂(κ i ω)) ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.toReal_top] at hA
        linarith
      exact (ENNReal.ofReal_lt_iff_lt_toReal hε₃.le hne).2 hA
    · right
      change ε / 3 < dBL ((κ i ω).map (coordVec (φ N))) (ν.map (coordVec (φ N)))
      have hA' := not_lt.1 hA
      linarith
  calc μ {ω | ε < dBL (κ i ω) ν} ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le, add_halves]
    _ ≤ η := hrη.le

end Assembly

/-! ### Reductions of Theorems 3.8.6–3.8.7 and 3.8.1–3.8.2 -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- The pooled sample `(X₀, …, X_{m−1}, Y₀, …, Y_{n−1})` as a measurable function of `ω`. -/
theorem measurable_append_apply (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    {m n : ℕ} (l : Fin (m + n)) :
    Measurable fun ω => Fin.append (fun j : Fin m => X j ω) (fun j : Fin n => Y j ω) l := by
  refine Fin.addCases (motive := fun l => Measurable fun ω =>
    Fin.append (fun j : Fin m => X j ω) (fun j : Fin n => Y j ω) l) (fun j => ?_) (fun j => ?_) l
  · simpa only [Fin.append_left] using hX j
  · simpa only [Fin.append_right] using hY j

/-- **Reduction of Theorem 3.8.7 (equicontinuity assumed)** (p. 511): the two-sample bootstrap
given almost every sequence. This is not a formalization of the process-level statement: given
`hνc` and `hnet`, the conclusion is equivalent to marginal convergence together with `hosc`, so
all process-level content is in the hypothesis `hosc`. Let `X₀, X₁, …` be i.i.d. with law
`P = L(X₀)`, `Y₀, Y₁, …` i.i.d. with law `Q = L(Y₀)`, `𝓕` a class with a pointwise envelope `G`
(only to place the processes in `ℓ^∞(𝓕)`; the members of the net set `D` are measurable and in
`L₂(P) ∩ L₂(Q)`), and let `m, n → ∞` along a countably generated filter with
`m/N → r` and resample size `k ≥ c N`. Let `ν` be a Borel law on `ℓ^∞(𝓕)` with the marginals of
the `H`-Brownian bridge, `H = r P + (1 − r) Q` (`hνm`), almost all of whose paths are uniformly
`ρ`-continuous, and let a countable `D ⊆ 𝓕` carry finite `ρ`-nets of every radius. If the
conditional asymptotic equicontinuity `hosc` holds for almost every sequence, then
`d_BL(L(√k(ℙ̂_{k,N} − ℍ_N) | X, Y), ν) → 0` for almost every sequence.

The marginal convergence (via the Lindeberg theorem in the book) is proved here
(`ae_tendsto_dBL_map_coordVec_poolBootLawLInf`). The hypothesis `hosc` is proved in
`EmpiricalProcess.Statistics.TwoSampleBootstrap` (`ae_limsup_lintegral_osc_poolBootLawLInf_le`)
under the Donsker property of `𝓕` under `P` and `Q` (library form), pointwise measurability and
an envelope in `L₂(P) ∩ L₂(Q)`; Theorem 3.8.7 without `hosc` is
`ae_tendsto_dBL_poolBootLawLInf_of_donsker` there. -/
theorem ae_tendsto_dBL_poolBootLawLInf (hX : ∀ i, Measurable (X i)) (hXind : iIndepFun X μ)
    (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hY : ∀ i, Measurable (Y i))
    (hYind : iIndepFun Y μ) (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n k : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ} {D : Set 𝓕}
    (hD : D.Countable) (hFm : ∀ f ∈ D, Measurable (f : 𝒳 → ℝ))
    (hP2 : ∀ f ∈ D, MemLp (f : 𝒳 → ℝ) 2 (μ.map (X 0)))
    (hQ2 : ∀ f ∈ D, MemLp (f : 𝒳 → ℝ) 2 (μ.map (Y 0)))
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
        fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x))
    (hosc : ∀ᵐ ω ∂μ, ∀ ε > 0, ∃ δ > 0, limsup (fun i => ∫⁻ z,
      ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂(poolBootLawLInf hG
        (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i))) l
          ≤ ENNReal.ofReal ε) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)) ν) l
        (𝓝 0) := by
  have : Countable D := hD.to_subtype
  have hmarg : ∀ᵐ ω ∂μ, ∀ d (φ : Fin d → D), Tendsto (fun i => dBL ((poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)).map
        (coordVec fun j => (φ j : 𝓕))) (ν.map (coordVec fun j => (φ j : 𝓕)))) l (𝓝 0) := by
    refine ae_all_iff.2 fun d => ae_all_iff.2 fun φ => ?_
    filter_upwards [ae_tendsto_dBL_map_coordVec_poolBootLawLInf hX hXind hXid hY hYind hYid hG
      (fun j => (φ j : 𝓕)) (fun j => hFm _ (φ j).2) (fun j => hP2 _ (φ j).2)
      (fun j => hQ2 _ (φ j).2)]
      with ω hω
    rw [hνm]
    exact hω l m n k hm hn r hr c hc hkc
  filter_upwards [hmarg, hosc] with ω h1 h2
  refine tendsto_dBL_of_marginals_of_osc_of_eventually ?_ hnet hνc (fun d φ hφ => ?_) h2
  · filter_upwards [hm.eventually_gt_atTop 0] with i hi
    have : Nonempty (Fin (k i) → Fin (m i + n i)) := ⟨fun _ => ⟨0, by omega⟩⟩
    infer_instance
  · exact h1 d fun j => ⟨φ j, hφ j⟩

/-- **Reduction of Theorem 3.8.6 (equicontinuity assumed)** (p. 511): the two-sample bootstrap
in probability. As for `ae_tendsto_dBL_poolBootLawLInf`, given `hνc` and `hnet` the conclusion is
equivalent to marginal convergence together with `hosc`, so all process-level content is in
`hosc`; this is not a formalization of the process-level statement. Under the hypotheses of
`ae_tendsto_dBL_poolBootLawLInf` without countability of `D`, and with the conditional
asymptotic equicontinuity `hosc` in outer probability, the conditional law of the two-sample
bootstrap process `√k(ℙ̂_{k,N} − ℍ_N)` given the pooled sample converges to the `H`-Brownian
bridge law `ν` in outer probability (`CondWeakConvOuterProb`, §1.13, p. 76). The marginal
convergence is proved (`ae_tendsto_dBL_map_coordVec_poolBootLawLInf`, with measurability of the
bounded Lipschitz distance in the data). The hypothesis `hosc` is proved in
`EmpiricalProcess.Statistics.TwoSampleBootstrap`
(`exists_eventually_measure_lintegral_osc_poolBootLawLInf_le`), and Theorem 3.8.6 without it is
`condWeakConvOuterProb_poolBootLawLInf_of_donsker` there. -/
theorem condWeakConvOuterProb_poolBootLawLInf (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {m n k : ι → ℕ} (hm : Tendsto m l atTop) (hn : Tendsto n l atTop)
    {r : ℝ} (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ} {D : Set 𝓕}
    (hFm : ∀ f ∈ D, Measurable (f : 𝒳 → ℝ))
    (hP2 : ∀ f ∈ D, MemLp (f : 𝒳 → ℝ) 2 (μ.map (X 0)))
    (hQ2 : ∀ f ∈ D, MemLp (f : 𝒳 → ℝ) 2 (μ.map (Y 0)))
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
        fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x))
    (hosc : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ᶠ i in l,
      μ {ω | ENNReal.ofReal ε < ∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂(poolBootLawLInf hG
        (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i))} ≤
          ENNReal.ofReal η) :
    CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)) l ν := by
  refine condWeakConvOuterProb_of_marginals_of_osc ?_ hnet hνc (fun d φ hφD ε hε => ?_) hosc
  · filter_upwards [hm.eventually_gt_atTop 0] with i hi ω
    have : Nonempty (Fin (k i) → Fin (m i + n i)) := ⟨fun _ => ⟨0, by omega⟩⟩
    infer_instance
  have hψ := measurable_toLp_coord φ fun j => hFm _ (hφD j)
  refine tendsto_measure_lt_of_ae_tendsto (fun i => ?_) ?_ hε
  · simp only [map_coordVec_poolBootLawLInf, resampleMeanLaw]
    refine measurable_dBL_unifLaw _ (measurable_pi_iff.2 fun J => ?_)
    simp only [resampleMean]
    have hz := fun l => hψ.comp (measurable_append_apply hX hY (m := m i) (n := n i) l)
    exact (Finset.measurable_sum _ fun j _ => (hz _).sub
      ((Finset.measurable_sum _ fun l _ => hz l).const_smul
        (((m i + n i : ℕ) : ℝ)⁻¹))).const_smul ((√(k i : ℝ))⁻¹)
  · filter_upwards [ae_tendsto_dBL_map_coordVec_poolBootLawLInf hX hXind hXid hY hYind hYid hG
      φ (fun j => hFm _ (hφD j)) (fun j => hP2 _ (hφD j)) (fun j => hQ2 _ (hφD j))]
      with ω hω
    rw [hνm]
    exact hω l m n k hm hn r hr c hc hkc

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure μ] in
/-- **Reduction of Theorem 3.8.1 (marginal CLT and equicontinuity assumed)** (p. 508): the
permutation empirical process in probability. This is an instance of
`condWeakConvOuterProb_of_marginals_of_osc` with every substantive step assumed, not a
formalization of Theorem 3.8.1. For pooled samples `zᵢ ω : Fin (Nᵢ) → 𝒳` and subsample
sizes `kᵢ ≤ Nᵢ`, the conditional law of `√k(ℙ̃_{k,N} − ℍ_N)` given the pooled sample converges
in outer probability to any limit `ν` with uniformly `ρ`-continuous paths, provided (i) the
marginals converge in outer probability (`hmarg`: the book's step via the central limit theorem
for two-sample rank statistics, Proposition A.5.3, for the limit `√(1 − λ) 𝔾_H`) and (ii) the
conditional asymptotic equicontinuity holds (`hosc`: the book's step via Hoeffding's
comparison of sampling without and with replacement, Proposition A.1.10, then Poissonization
and the multiplier theorems as for Theorem 3.8.6). This theorem records how they assemble.
Step (ii) is proved in `EmpiricalProcess.Statistics.PermutationProcess` via Hoeffding's
comparison (`exists_eventually_measure_lintegral_osc_permLawLInf_le`), which states Theorem 3.8.1
with only (i) assumed (`condWeakConvOuterProb_permLawLInf_of_donsker`); step (i) is proved in
`EmpiricalProcess.Statistics.CombinatorialCLT` (the "if" direction of Proposition A.5.3 for
indicator scores), which states Theorem 3.8.1 with no assumed step
(`condWeakConvOuterProb_permLawLInf_of_donsker_hajek`). -/
theorem condWeakConvOuterProb_permLawLInf (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ι : Type*}
    {l : Filter ι} {N k : ι → ℕ} (hk : ∀ i, k i ≤ N i) (z : ∀ i, Ω → Fin (N i) → 𝒳)
    {ρ : 𝓕 → 𝓕 → ℝ} {D : Set 𝓕}
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hmarg : ∀ d (φ : Fin d → 𝓕), (∀ j, φ j ∈ D) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ {ω | ε < dBL ((permLawLInf hG (z i ω) (hk i)).map (coordVec φ))
        (ν.map (coordVec φ))}) l (𝓝 0))
    (hosc : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ᶠ i in l,
      μ {ω | ENNReal.ofReal ε <
        ∫⁻ x, ENNReal.ofReal (min 2 (oscSup ρ δ x)) ∂(permLawLInf hG (z i ω) (hk i))} ≤
          ENNReal.ofReal η) :
    CondWeakConvOuterProb μ (fun i ω => permLawLInf hG (z i ω) (hk i)) l ν :=
  condWeakConvOuterProb_of_marginals_of_osc (Eventually.of_forall fun _ _ => inferInstance)
    hnet hνc hmarg hosc

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure μ] in
/-- **Reduction of Theorem 3.8.2 (marginal CLT and equicontinuity assumed)** (p. 508): the
permutation empirical process given almost every sequence; an instance of
`tendsto_dBL_of_marginals_of_osc` with every substantive step assumed, not a formalization of
Theorem 3.8.2 (see `condWeakConvOuterProb_permLawLInf`): almost sure marginal convergence and
almost sure conditional asymptotic equicontinuity give almost sure convergence in `d_BL`. The
equicontinuity is proved in `EmpiricalProcess.Statistics.PermutationProcess`
(`ae_limsup_lintegral_osc_permLawLInf_le`, via Hoeffding's comparison), which states
Theorem 3.8.2 with only the marginal convergence assumed
(`ae_tendsto_dBL_permLawLInf_of_donsker`); the marginal convergence is proved in
`EmpiricalProcess.Statistics.CombinatorialCLT`, which states Theorem 3.8.2 with no assumed step
(`ae_tendsto_dBL_permLawLInf_of_donsker_hajek`). -/
theorem ae_tendsto_dBL_permLawLInf (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ι : Type*}
    {l : Filter ι} {N k : ι → ℕ} (hk : ∀ i, k i ≤ N i) (z : ∀ i, Ω → Fin (N i) → 𝒳)
    {ρ : 𝓕 → 𝓕 → ℝ} {D : Set 𝓕}
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hmarg : ∀ᵐ ω ∂μ, ∀ d (φ : Fin d → 𝓕), (∀ j, φ j ∈ D) →
      Tendsto (fun i => dBL ((permLawLInf hG (z i ω) (hk i)).map (coordVec φ))
        (ν.map (coordVec φ))) l (𝓝 0))
    (hosc : ∀ᵐ ω ∂μ, ∀ ε > 0, ∃ δ > 0, limsup (fun i => ∫⁻ x,
      ENNReal.ofReal (min 2 (oscSup ρ δ x)) ∂(permLawLInf hG (z i ω) (hk i))) l
        ≤ ENNReal.ofReal ε) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (permLawLInf hG (z i ω) (hk i)) ν) l (𝓝 0) := by
  filter_upwards [hmarg, hosc] with ω h1 h2
  exact tendsto_dBL_of_marginals_of_osc hnet hνc h1 h2

end Main

/-! ### The permutation test has level at most `α` -/

section PermutationTest

open Classical in
/-- A counting lemma: for finitely many values `v σ`, at most `K` indices `σ` have at most `K`
indices `τ` with `v σ ≤ v τ`. -/
theorem card_filter_card_le_le {W : Type*} [Fintype W] (v : W → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    (((Finset.univ.filter fun σ =>
      ((Finset.univ.filter fun τ => v σ ≤ v τ).card : ℝ) ≤ K).card : ℕ) : ℝ) ≤ K := by
  set S := Finset.univ.filter fun σ => ((Finset.univ.filter fun τ => v σ ≤ v τ).card : ℝ) ≤ K
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.card_empty, Nat.cast_zero]
    exact hK
  obtain ⟨σ₀, hσ₀, hmin⟩ := S.exists_min_image v hS
  have hsub : S ⊆ Finset.univ.filter fun τ => v σ₀ ≤ v τ := fun σ hσ =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hmin σ hσ⟩
  exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (Finset.mem_filter.1 hσ₀).2

variable {𝒳 : Type*} {N : ℕ}

open Classical in
/-- **The permutation critical value** (3.8.3), p. 509: for a statistic `T` of the pooled sample
`z : Fin N → 𝒳`, `c̃(z) = inf {t : P_R(T(z ∘ R) > t) ≤ α}`, with `R` uniform on the permutations
of `Fin N` (`z ∘ R = (z_{R 1}, …, z_{R N})`). For the Kolmogorov–Smirnov statistic `T = D_{m,n}`
of the split `z = (x, y)` this is the book's `c̃_{m,n}`.

Junk value: `sInf` on `ℝ` is `0` for an empty or unbounded-below set. For `α ≥ 0` the set is
nonempty (it contains `max_σ T(z ∘ σ)`), and for `α < 1` it is bounded below, so `c̃` is the
book's infimum (attained); for `α ≥ 1` the set is all of `ℝ` and `c̃ = 0` is a junk value. The
level results below need only `α ≥ 0` and hold whatever the junk value. -/
noncomputable def permCritVal (T : (Fin N → 𝒳) → ℝ) (α : ℝ) (z : Fin N → 𝒳) : ℝ :=
  sInf {t : ℝ | ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) => t < T (z ∘ σ)).card : ℝ) ≤
    α * Fintype.card (Equiv.Perm (Fin N))}

open Classical in
/-- **Rejection by the permutation test implies a small permutation p-value**: if `α ≥ 0` and
`c̃(z) < T(z)`, then at most `α · N!` permutations `τ` have `T(z) ≤ T(z ∘ τ)`. -/
theorem card_le_of_permCritVal_lt {T : (Fin N → 𝒳) → ℝ} {α : ℝ} (hα : 0 ≤ α)
    {z : Fin N → 𝒳} (hz : permCritVal T α z < T z) :
    ((Finset.univ.filter fun τ : Equiv.Perm (Fin N) => T z ≤ T (z ∘ τ)).card : ℝ) ≤
      α * Fintype.card (Equiv.Perm (Fin N)) := by
  have hK : 0 ≤ α * Fintype.card (Equiv.Perm (Fin N)) := mul_nonneg hα (Nat.cast_nonneg _)
  set S := {t : ℝ | ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) => t < T (z ∘ σ)).card : ℝ)
    ≤ α * Fintype.card (Equiv.Perm (Fin N))}
  have hne : S.Nonempty := by
    refine ⟨∑ σ : Equiv.Perm (Fin N), |T (z ∘ σ)|, ?_⟩
    show ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) => _ < T (z ∘ σ)).card : ℝ) ≤ _
    rw [Finset.filter_false_of_mem fun σ _ => not_lt.2 ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin N) => |T (z ∘ σ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ σ))), Finset.card_empty, Nat.cast_zero]
    exact hK
  obtain ⟨t, ht, htz⟩ := exists_lt_of_csInf_lt hne hz
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun τ hτ => ?_)) ht
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, htz.trans_le (Finset.mem_filter.1 hτ).2⟩

open Classical in
/-- **The permutation p-value is conditionally valid**: given the pooled values `z`, at most
`α · N!` of the rearrangements `z ∘ σ` have at most `α · N!` permutations `τ` with
`T(z ∘ σ) ≤ T((z ∘ σ) ∘ τ)` (for `α ≥ 0`). -/
theorem card_filter_permPValue_le (T : (Fin N → 𝒳) → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (z : Fin N → 𝒳) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
      ((Finset.univ.filter fun τ : Equiv.Perm (Fin N) => T (z ∘ σ) ≤ T ((z ∘ σ) ∘ τ)).card : ℝ)
        ≤ α * Fintype.card (Equiv.Perm (Fin N))).card : ℝ) ≤
      α * Fintype.card (Equiv.Perm (Fin N)) := by
  have hcount : ∀ σ : Equiv.Perm (Fin N),
      (Finset.univ.filter fun τ : Equiv.Perm (Fin N) => T (z ∘ σ) ≤ T ((z ∘ σ) ∘ τ)).card =
        (Finset.univ.filter fun τ : Equiv.Perm (Fin N) => T (z ∘ σ) ≤ T (z ∘ τ)).card := by
    intro σ
    rw [Finset.card_filter, Finset.card_filter]
    refine (Equiv.sum_comp (Equiv.mulLeft σ)
      (fun τ : Equiv.Perm (Fin N) => if T (z ∘ σ) ≤ T (z ∘ τ) then 1 else 0)).symm.trans ?_
      |>.symm
    rfl
  rw [Finset.filter_congr fun σ _ => by rw [hcount σ]]
  exact card_filter_card_le_le (fun σ : Equiv.Perm (Fin N) => T (z ∘ σ))
    (mul_nonneg hα (Nat.cast_nonneg _))

open Classical in
/-- **Conditional level of the permutation test, at most `α`** (§3.8.1, p. 510: "given the values of
the pooled sample the probability of an error of the first kind is smaller than `α`"): for
every pooled sample `z`, every statistic `T` and `α ≥ 0`, the test rejecting when
`T > c̃` (`permCritVal`) rejects for at most `α · N!` of the `N!` rearrangements `z ∘ σ`, i.e.
`P_R(c̃(z ∘ R) < T(z ∘ R)) ≤ α`. -/
theorem card_filter_lt_permCritVal_le (T : (Fin N → 𝒳) → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (z : Fin N → 𝒳) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
      permCritVal T α (z ∘ σ) < T (z ∘ σ)).card : ℝ) ≤
      α * Fintype.card (Equiv.Perm (Fin N)) :=
  le_trans (Nat.cast_le.2 (Finset.card_le_card fun _ hσ => Finset.mem_filter.2
    ⟨Finset.mem_univ _, card_le_of_permCritVal_lt hα (Finset.mem_filter.1 hσ).2⟩))
    (card_filter_permPValue_le T hα z)

open Classical in
/-- **Level of the permutation test, at most `α`**, unconditionally (§3.8.1, p. 510). Let the
law `μ` of the pooled sample be exchangeable (invariant under all permutations of the coordinates;
under the null hypothesis `P = Q` the pooled i.i.d. sample is, `pi_map_comp_perm`), let `T` be
any measurable statistic and `0 ≤ α`. Then the test that rejects when `T(z) > c̃(z)`
(`permCritVal`) has level at most `α` for every sample size: `μ(T > c̃) ≤ α`. It is derived
from the conditional statements `card_le_of_permCritVal_lt` and `card_filter_permPValue_le`
(see `card_filter_lt_permCritVal_le`) by averaging over permutations. The book states the
conditional version given the pooled values, for `D_{m,n}`, and deduces asymptotic level at
most `α`; this is the finite-sample statement for an arbitrary statistic. The set `{T > c̃}`
need not be measurable; `μ` is the outer measure. -/
theorem measure_lt_permCritVal_le [MeasurableSpace 𝒳] (μ : Measure (Fin N → 𝒳))
    [IsProbabilityMeasure μ] (hexch : ∀ σ : Equiv.Perm (Fin N), μ.map (fun z => z ∘ σ) = μ)
    {T : (Fin N → 𝒳) → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    μ {z | permCritVal T α z < T z} ≤ ENNReal.ofReal α := by
  set W := Equiv.Perm (Fin N)
  set nf : ℕ := Fintype.card W with hnf
  have hnf0 : 0 < nf := Fintype.card_pos
  have hmσ : ∀ σ : W, Measurable fun z : Fin N → 𝒳 => z ∘ σ := fun σ =>
    measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  -- the p-value region
  set A : Set (Fin N → 𝒳) :=
    {z | ((Finset.univ.filter fun τ : W => T z ≤ T (z ∘ τ)).card : ℝ) ≤ α * nf} with hA_def
  have hAm : MeasurableSet A := by
    have : (fun z : Fin N → 𝒳 => ((Finset.univ.filter fun τ : W => T z ≤ T (z ∘ τ)).card : ℝ))
        = fun z => ∑ τ : W, if T z ≤ T (z ∘ τ) then (1 : ℝ) else 0 := by
      funext z
      rw [Finset.sum_boole]
    have hmeas : Measurable fun z : Fin N → 𝒳 =>
        ((Finset.univ.filter fun τ : W => T z ≤ T (z ∘ τ)).card : ℝ) := by
      rw [this]
      exact Finset.measurable_sum _ fun τ _ =>
        Measurable.ite (measurableSet_le hT (hT.comp (hmσ τ))) measurable_const measurable_const
    exact measurableSet_le hmeas measurable_const
  -- the rejection region is inside the p-value region
  have hsub : {z | permCritVal T α z < T z} ⊆ A := fun z hz => card_le_of_permCritVal_lt hα hz
  refine (measure_mono hsub).trans ?_
  -- averaging over permutations
  have hpre : ∀ σ : W, μ ((fun z => z ∘ σ) ⁻¹' A) = μ A := fun σ => by
    rw [← Measure.map_apply (hmσ σ) hAm, hexch σ]
  have hpt : ∀ z : Fin N → 𝒳, ∑ σ : W, ((fun z => z ∘ σ) ⁻¹' A).indicator 1 z ≤
      ENNReal.ofReal (α * nf) := by
    intro z
    calc ∑ σ : W, ((fun z => z ∘ σ) ⁻¹' A).indicator 1 z
        = ∑ σ : W, if z ∘ σ ∈ A then (1 : ℝ≥0∞) else 0 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
      _ = ((Finset.univ.filter fun σ : W => z ∘ σ ∈ A).card : ℝ≥0∞) := Finset.sum_boole _ _
      _ = ENNReal.ofReal ((Finset.univ.filter fun σ : W => z ∘ σ ∈ A).card : ℝ) :=
          (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal (α * nf) := by
          refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (card_filter_permPValue_le T hα z))
          congr 2
  have hsum : (nf : ℝ≥0∞) * μ A ≤ ENNReal.ofReal (α * nf) := by
    calc (nf : ℝ≥0∞) * μ A = ∑ σ : W, μ ((fun z => z ∘ σ) ⁻¹' A) := by
          rw [Finset.sum_congr rfl fun σ _ => hpre σ, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
      _ = ∫⁻ z, ∑ σ : W, ((fun z => z ∘ σ) ⁻¹' A).indicator 1 z ∂μ := by
          rw [lintegral_finsetSum _ fun σ _ =>
            (measurable_one.indicator (hAm.preimage (hmσ σ)))]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [lintegral_indicator_one (hAm.preimage (hmσ σ))]
      _ ≤ ∫⁻ _z, ENNReal.ofReal (α * nf) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (α * nf) := by rw [lintegral_const, measure_univ, mul_one]
  rw [ENNReal.ofReal_mul hα, ENNReal.ofReal_natCast, mul_comm (ENNReal.ofReal α)] at hsum
  have hnf' : (nf : ℝ≥0∞) ≠ 0 := by exact_mod_cast hnf0.ne'
  exact (ENNReal.mul_le_mul_iff_right hnf' (ENNReal.natCast_ne_top nf)).1 hsum

/-- An i.i.d. sample is exchangeable: `P^N` is invariant under permutations of the coordinates.
In particular, under `H₀ : P = Q` the pooled two-sample law satisfies the hypothesis of
`measure_lt_permCritVal_le`. -/
theorem pi_map_comp_perm [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (σ : Equiv.Perm (Fin N)) :
    (Measure.pi fun _ : Fin N => P).map (fun z => z ∘ σ) = Measure.pi fun _ : Fin N => P := by
  have h := (measurePreserving_arrowCongr' (fun _ : Fin N => P) (fun _ : Fin N => P) σ.symm
    (MeasurableEquiv.refl 𝒳) fun _ => MeasurePreserving.id P).map_eq
  convert h using 2
  funext z
  rfl

end PermutationTest

end EmpiricalProcess
