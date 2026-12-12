/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.PermutationProcess
import EmpiricalProcess.Probability.LindebergFeller

/-!
# The combinatorial central limit theorem and the permutation empirical process

van der Vaart and Wellner (2023), Proposition A.5.3 (the rank central limit theorem, p. 627;
printed page = PDF page − 14 there) and its use in the proof of Theorems 3.8.1 and 3.8.2
(p. 508; printed page = PDF page − 16 there): "For marginal convergence it suffices by the
Cramér-Wold device to show [...]. This follows from the central limit theorem for two-sample
rank statistics, Proposition A.5.3, applied with `a_{N,i} = f(Z_{Ni})` and `b_{Ni}` equal to 1
or 0 if `i ≤ m` or `i > m`." `Statistics/PermutationProcess.lean` states Theorems 3.8.1–3.8.2
with the marginal convergence `hmarg` assumed. This file proves the combinatorial central limit
theorem for sampling without replacement and discharges `hmarg`.

## Main results

* `norm_permCharSum_sub_prod_le`: **the coupling estimate**. For `N ≥ 2`, `0 < k ≤ N` and
  centred scores `c : Fin N → ℝ`, the characteristic function at `1` of
  `k^{-1/2} ∑_{j<k} c_{σ j}` (`σ` uniform on the permutations) is within
  `√(∑ c² / ((N − 1) √k))` of `∏ᵢ (1 + p (e^{i cᵢ/√k} − 1))`, `p = k/N`, the characteristic
  function of the Bernoulli-sampling statistic `k^{-1/2} ∑ᵢ ξᵢ cᵢ`.
* `tendsto_permCharSum`: **the combinatorial central limit theorem** for a general triangular
  array: centred scores with `N⁻¹ ∑ c² → s`, `k → ∞`, `k/N → κ` and the Noether condition
  `max_j c_j² = o(k)` give the limit `N(0, (1 − κ) s)`.
* `tendsto_charFun_permMeanLaw` (vectors, by the Cramér–Wold device in characteristic-function
  form), `tendsto_charFun_permMeanLaw_append` (two pooled sequences),
  `ae_tendsto_dBL_permMeanLaw_append` (almost surely, by the strong law of large numbers) and
  `ae_tendsto_dBL_map_coordVec_permLawLInf`: **the almost sure marginal convergence of the
  permutation empirical process** to the marginals of `√(1 − κ) 𝔾_H`.
* `ae_tendsto_dBL_permLawLInf_of_rad_hajek`, `ae_tendsto_dBL_permLawLInf_of_donsker_hajek`
  (Theorem 3.8.2) and `condWeakConvOuterProb_permLawLInf_of_rad_hajek`,
  `condWeakConvOuterProb_permLawLInf_of_donsker_hajek` (Theorem 3.8.1): **the theorems with no
  assumed step**; the limit `ν` enters through its marginals (`hνm`, those of `√(1 − κ) 𝔾_H`)
  and the uniform continuity of its paths.

## Proof (the library's own)

The book refers to Hájek (1961) for Proposition A.5.3. The proof here is a coupling with
Bernoulli sampling, in the spirit of Hájek's argument, carried out on finite sums:

1. Let `ξ ∈ {0, 1}^N` have independent Bernoulli(`p`) coordinates, `p = k/N`
   (`bernWeight`), and `σ` be an independent uniform permutation. `couplePerm ξ σ` lists the
   selected coordinates first, each block in the order of `σ`. The law of `(ξ, σ)` is invariant
   under `(ξ, σ) ↦ (ξ ∘ τ⁻¹, τ σ)`, which maps `couplePerm ξ σ` to `τ · couplePerm ξ σ`; hence
   `couplePerm ξ σ` is uniform (`sum_bernWeight_smul_couplePerm`), and its first `k` entries
   form a sample without replacement.
2. That sample differs from `{i : ξᵢ = 1}` in `|K − k|` coordinates, `K = ∑ ξᵢ`
   (`sum_coupleDiff_sq`). By the same invariance and the permutation average
   `∑_τ (∑ᵢ c_{τ i} dᵢ)² ≤ N! ∑ c² ∑ d²/(N − 1)` (`sum_perm_sq_sum_mul_le`, the variance formula
   before Proposition A.5.3), the squared coupling error has mean at most
   `∑ c²/(N − 1) · E|K − k| ≤ ∑ c² √k/(N − 1)` (`sum_bernWeight_mul_sum_sq_coupleDiff_le`,
   `sum_bernWeight_mul_abs_boolCount_sub_le`).
3. The Bernoulli statistic has the explicit characteristic function `∏ᵢ (1 + p (e^{iθᵢ} − 1))`
   (`sum_bernWeight_mul_exp`), within `4 max|θᵢ| · p ∑ θᵢ²` of `exp(−p (1 − p) ∑ θᵢ²/2)` when
   `∑ θᵢ = 0` and `max|θᵢ| ≤ 1/2` (`norm_prod_bernFactor_sub_exp_le`, a third-order Taylor
   bound per factor).

## Generalizations and deviations

* Proposition A.5.3 is stated in the book for general scores `b` with standardization by
  `σ(Sₙ)`, as an equivalence. Only the case used for Theorems 3.8.1–3.8.2 is proved: `b` the
  indicator of the first `k` positions (sampling without replacement), normalization `k^{-1/2}`,
  and only the sufficiency of the Noether condition `max_j c_j² = o(k)`. General scores are
  covered by `tendsto_rankStdLaw_of_lindeberg` (`Statistics/RankCLTBook.lean`); the "only if"
  direction is `tendsto_rankLindebergRatio_of_tendsto_rankStdLaw`
  (`Statistics/RankCLTConverse.lean`).
* The normalization `k^{-1/2}` allows `s = 0` or `κ = 1` (degenerate limits) and any
  `κ ∈ [0, 1]`; when `s > 0` and `κ > 0` the condition `max_j c_j² = o(k)` is equivalent to the
  book's `max |aᵢ − ā|/A_n → 0`.
* Theorems 3.8.1–3.8.2: subsample size `k` with `c (m + n) ≤ k ≤ m + n`, `c > 0`, and
  `k/N → κ`, `m/N → r ∈ [0, 1]` (the book: `k = m`, `κ = r = λ ∈ (0, 1)`); the limit is
  `√(1 − κ) 𝔾_H`, `H = r P + (1 − r) Q`; with `k ≥ c (m + n)`, `c > 0`, this amounts to
  `κ ∈ (0, 1]`. The filter is countably generated, because the Lévy continuity step
  (`tendsto_dBL_of_tendsto_charFun`) goes through sequences (the book uses sequences). No
  countability of the net set `D` is assumed: the almost sure theorem passes to the countable
  subset of `D` formed by nets at radii `1/(q + 1)`. Other hypotheses are those of
  `Statistics/PermutationProcess.lean` (pointwise measurability, an envelope in
  `L₂(P) ∩ L₂(Q)`; the book's Theorem 3.8.1 assumes only `‖P‖_𝓕, ‖Q‖_𝓕 < ∞`). No independence
  between the two samples is used.

## Not formalized

* The existence of the limit `ν` (the law on `ℓ^∞(𝓕)` of `√(1 − κ) 𝔾_H` with uniformly
  `ρ`-continuous paths) is not constructed here; the theorems take `ν` with the stated
  marginals (`hνm`) and path continuity (`hνc`) as given. It is constructed for equal sample
  laws `P = Q` in `Statistics/PermutationProcessNull.lean`
  (`exists_permLawLInf_limit_of_donsker`) and for `P ≠ Q` in
  `Statistics/TwoSampleAlternatives.lean` (`exists_permLawLInf_limit_of_donsker_mix`).
* Proposition A.5.3 for general scores is not in this file: the "if" direction is
  `tendsto_rankStdLaw_of_lindeberg` (`Statistics/RankCLTBook.lean`), the "only if" direction
  `tendsto_rankLindebergRatio_of_tendsto_rankStdLaw` (`Statistics/RankCLTConverse.lean`).
* As in `Statistics/Permutation.lean`: the convergence of the critical values and the asymptotic
  measurability of the processes jointly in data and permutation.
-/

namespace EmpiricalProcess

open Finset MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal RealInnerProductSpace Matrix

/-! ### The Bernoulli factor estimate -/

section BernoulliFactor

/-- One factor of the Bernoulli characteristic function against its Gaussian proxy: for
`p ∈ [0, 1]` and `|θ| ≤ 1/2`,
`|1 + p (e^{iθ} − 1) − exp(i p θ − p (1 − p) θ²/2)| ≤ 4 p |θ|³`. -/
theorem norm_bernFactor_sub_exp_le {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : |θ| ≤ 1 / 2) :
    ‖(1 + (p : ℂ) * (exp (θ * I) - 1)) -
      exp ((p * θ : ℝ) * I - ((p * (1 - p) * θ ^ 2 / 2 : ℝ) : ℂ))‖ ≤ 4 * p * |θ| ^ 3 := by
  set q : ℝ := p * (1 - p) * θ ^ 2 / 2 with hq
  set w : ℂ := (p * θ : ℝ) * I - (q : ℂ) with hw
  set R1 : ℂ := exp (θ * I) - 1 - θ * I + (θ : ℂ) ^ 2 / 2 with hR1
  set R2 : ℂ := exp w - (1 + w + w ^ 2 / 2) with hR2
  have ha : 0 ≤ |θ| := abs_nonneg θ
  have hθ2 : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
  have hq0 : 0 ≤ q := by rw [hq]; have : 0 ≤ 1 - p := by linarith
                         positivity
  have hqle : q ≤ p * |θ| ^ 2 / 2 := by
    rw [hq, hθ2]
    have : p * (1 - p) ≤ p := by nlinarith
    have h2 : 0 ≤ |θ| ^ 2 := by positivity
    nlinarith
  have hR1b : ‖R1‖ ≤ |θ| ^ 3 :=
    norm_cexp_mul_I_sub_taylor_le_of_abs_le_one (hθ.trans (by norm_num))
  have hwn : ‖w‖ ≤ p * |θ| + q := by
    rw [hw]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖((p * θ : ℝ) : ℂ) * I‖ = p * |θ| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hp0]
    have h2 : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    rw [h1, h2]
  have hwle : ‖w‖ ≤ 5 / 4 * (p * |θ|) := by
    have : q ≤ p * |θ| / 4 := by
      refine hqle.trans ?_
      have : |θ| ^ 2 ≤ |θ| / 2 := by nlinarith
      nlinarith
    linarith
  have hw1 : ‖w‖ ≤ 1 := by
    refine hwle.trans ?_
    have : p * |θ| ≤ 1 / 2 := by nlinarith
    linarith
  have hR2b : ‖R2‖ ≤ ‖w‖ ^ 3 := by
    have h := Complex.exp_bound (x := w) hw1 (n := 3) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 3, w ^ m / (m.factorial : ℂ) = 1 + w + w ^ 2 / 2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      push_cast
      ring
    rw [hsum] at h
    refine h.trans ?_
    have h3 : (0 : ℝ) ≤ ‖w‖ ^ 3 := by positivity
    norm_num
    nlinarith
  have hkey : (1 + (p : ℂ) * (exp (θ * I) - 1)) - exp w =
      (p : ℂ) * R1 - R2 + ((p * θ * q : ℝ) * I - ((q ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [hR1, hR2, hw, hq]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [hkey]
  have hpR1 : ‖(p : ℂ) * R1‖ ≤ p * |θ| ^ 3 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0]
    exact mul_le_mul_of_nonneg_left hR1b hp0
  have hlast : ‖((p * θ * q : ℝ) : ℂ) * I - ((q ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      p * |θ| ^ 3 / 2 + p * |θ| ^ 3 / 8 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp0,
      abs_of_nonneg hq0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ q ^ 2 / 2)]
    have hpp : p * p ≤ p := by nlinarith
    refine add_le_add ?_ ?_
    · calc p * |θ| * q ≤ p * |θ| * (p * |θ| ^ 2 / 2) := by gcongr
        _ = (p * p) * |θ| ^ 3 / 2 := by ring
        _ ≤ p * |θ| ^ 3 / 2 := by gcongr
    · calc q ^ 2 / 2 ≤ (p * |θ| ^ 2 / 2) ^ 2 / 2 := by gcongr
        _ = (p * p) * (|θ| ^ 3 * |θ|) / 8 := by ring
        _ ≤ p * (|θ| ^ 3 * 1) / 8 := by
            gcongr
            linarith
        _ = p * |θ| ^ 3 / 8 := by ring
  have hw3 : ‖w‖ ^ 3 ≤ 2 * p * |θ| ^ 3 := by
    calc ‖w‖ ^ 3 ≤ (5 / 4 * (p * |θ|)) ^ 3 := by gcongr
      _ = 125 / 64 * (p * p * p) * |θ| ^ 3 := by ring
      _ ≤ 2 * p * |θ| ^ 3 := by
          have : p * p * p ≤ p := by nlinarith [mul_nonneg hp0 hp0]
          have h3 : 0 ≤ |θ| ^ 3 := by positivity
          nlinarith
  calc ‖(p : ℂ) * R1 - R2 + (((p * θ * q : ℝ) : ℂ) * I - ((q ^ 2 / 2 : ℝ) : ℂ))‖
      ≤ ‖(p : ℂ) * R1‖ + ‖R2‖ + ‖((p * θ * q : ℝ) : ℂ) * I - ((q ^ 2 / 2 : ℝ) : ℂ)‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ p * |θ| ^ 3 + 2 * p * |θ| ^ 3 + (p * |θ| ^ 3 / 2 + p * |θ| ^ 3 / 8) := by
        gcongr
        exact hR2b.trans hw3
    _ ≤ 4 * p * |θ| ^ 3 := by
        have : 0 ≤ p * |θ| ^ 3 := by positivity
        linarith

/-- The Bernoulli characteristic-function factors are of norm at most one. -/
theorem norm_bernFactor_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : ℝ) :
    ‖1 + (p : ℂ) * (exp (θ * I) - 1)‖ ≤ 1 := by
  have h : 1 + (p : ℂ) * (exp (θ * I) - 1) = ((1 - p : ℝ) : ℂ) + (p : ℂ) * exp (θ * I) := by
    push_cast; ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp0, abs_of_nonneg (by linarith)]
  linarith

/-- **The Bernoulli product estimate**: for `p ∈ [0, 1]` and reals `θᵢ` with `∑ θᵢ = 0` and
`|θᵢ| ≤ δ ≤ 1/2`,
`|∏ᵢ (1 + p (e^{iθᵢ} − 1)) − exp(−p (1 − p) ∑ θᵢ²/2)| ≤ 4 δ p ∑ θᵢ²`. The product is the
characteristic function at `1` of `∑ᵢ ξᵢ θᵢ` for independent Bernoulli(`p`) variables `ξᵢ`. -/
theorem norm_prod_bernFactor_sub_exp_le {N : ℕ} {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : δ ≤ 1 / 2) {θ : Fin N → ℝ} (hθs : ∑ i, θ i = 0) (hθ : ∀ i, |θ i| ≤ δ) :
    ‖∏ i, (1 + (p : ℂ) * (exp (θ i * I) - 1)) -
      exp (-((p * (1 - p) * (∑ i, θ i ^ 2) / 2 : ℝ) : ℂ))‖ ≤ 4 * δ * (p * ∑ i, θ i ^ 2) := by
  have hexp : exp (-((p * (1 - p) * (∑ i, θ i ^ 2) / 2 : ℝ) : ℂ)) =
      ∏ i, exp ((p * θ i : ℝ) * I - ((p * (1 - p) * θ i ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    have h1 : ∑ i, (((p * θ i : ℝ) : ℂ) * I - ((p * (1 - p) * θ i ^ 2 / 2 : ℝ) : ℂ)) =
        ((p * ∑ i, θ i : ℝ) : ℂ) * I - ((∑ i, p * (1 - p) * θ i ^ 2 / 2 : ℝ) : ℂ) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
        Finset.mul_sum]
    have h2 : ∑ i, p * (1 - p) * θ i ^ 2 / 2 = p * (1 - p) * (∑ i, θ i ^ 2) / 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
    rw [h1, h2, hθs, mul_zero, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [hexp]
  refine (norm_prod_sub_prod_le_sum_of_norm_le_one _ (fun i _ => norm_bernFactor_le_one hp0 hp1 _)
    (fun i _ => ?_)).trans ?_
  · rw [Complex.norm_exp]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_sub]
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ 1 - p := by linarith
    have : 0 ≤ p * (1 - p) * θ i ^ 2 / 2 := by positivity
    linarith
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hθi : |θ i| ≤ 1 / 2 := (hθ i).trans hδ
    refine (norm_bernFactor_sub_exp_le hp0 hp1 hθi).trans ?_
    have h3 : |θ i| ^ 3 = |θ i| * θ i ^ 2 := by rw [← sq_abs (θ i)]; ring
    rw [h3]
    have : |θ i| * θ i ^ 2 ≤ δ * θ i ^ 2 := mul_le_mul_of_nonneg_right (hθ i) (sq_nonneg _)
    nlinarith [mul_nonneg hp0 (sq_nonneg (θ i))]

end BernoulliFactor

/-! ### Bernoulli weights on `Fin N → Bool` -/

section BernoulliWeight

variable {N : ℕ}

/-- The library's encoding of `N` independent Bernoulli(`p`) variables: the weight
`∏ᵢ (p if ξᵢ else 1 − p)` of `ξ : Fin N → Bool`. -/
noncomputable def bernWeight (p : ℝ) (ξ : Fin N → Bool) : ℝ :=
  ∏ i, if ξ i then p else 1 - p

/-- Expectations of products over coordinates factorize. -/
theorem sum_prod_bool {R : Type*} [CommSemiring R] (u : Fin N → Bool → R) :
    ∑ ξ : Fin N → Bool, ∏ i, u i (ξ i) = ∏ i, (u i true + u i false) := by
  rw [← Fintype.prod_sum]
  simp only [Fintype.sum_bool]

theorem bernWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ξ : Fin N → Bool) :
    0 ≤ bernWeight p ξ :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

theorem sum_bernWeight (p : ℝ) : ∑ ξ : Fin N → Bool, bernWeight p ξ = 1 := by
  simp only [bernWeight]
  rw [sum_prod_bool (fun _ b => if b then p else 1 - p)]
  simp

theorem bernWeight_comp_perm (p : ℝ) (ξ : Fin N → Bool) (τ : Equiv.Perm (Fin N)) :
    bernWeight p (ξ ∘ τ) = bernWeight p ξ :=
  Equiv.prod_comp τ (fun i => if ξ i then p else 1 - p)

/-- **The Bernoulli characteristic function**:
`E exp(i ∑ᵢ ξᵢ θᵢ) = ∏ᵢ (1 + p (e^{iθᵢ} − 1))`. -/
theorem sum_bernWeight_mul_exp (p : ℝ) (θ : Fin N → ℝ) :
    ∑ ξ : Fin N → Bool, (bernWeight p ξ : ℂ) *
        exp ((∑ i, if ξ i then θ i else 0 : ℝ) * I) =
      ∏ i, (1 + (p : ℂ) * (exp (θ i * I) - 1)) := by
  have h : ∀ ξ : Fin N → Bool, (bernWeight p ξ : ℂ) *
      exp ((∑ i, if ξ i then θ i else 0 : ℝ) * I) =
      ∏ i, (((if ξ i then p else 1 - p : ℝ) : ℂ) *
        exp (((if ξ i then θ i else 0 : ℝ) : ℂ) * I)) := by
    intro ξ
    rw [Finset.prod_mul_distrib, bernWeight, Complex.ofReal_prod, Complex.ofReal_sum,
      Finset.sum_mul, Complex.exp_sum]
  simp_rw [h]
  rw [sum_prod_bool (fun i b => ((if b then p else 1 - p : ℝ) : ℂ) *
    exp (((if b then θ i else 0 : ℝ) : ℂ) * I))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one]
  push_cast
  ring

/-- **The binomial variance**: `E (∑ᵢ (ξᵢ − p))² = N p (1 − p)`. -/
theorem sum_bernWeight_mul_sq (p : ℝ) :
    ∑ ξ : Fin N → Bool, bernWeight p ξ * (∑ i, ((if ξ i then 1 else 0 : ℝ) - p)) ^ 2 =
      N * (p * (1 - p)) := by
  set a : Bool → ℝ := fun b => (if b then 1 else 0 : ℝ) - p with ha
  have hpair : ∀ i j : Fin N, ∑ ξ : Fin N → Bool, bernWeight p ξ * (a (ξ i) * a (ξ j)) =
      if i = j then p * (1 - p) else 0 := by
    intro i j
    have h : ∀ ξ : Fin N → Bool, bernWeight p ξ * (a (ξ i) * a (ξ j)) =
        ∏ l, ((if ξ l then p else 1 - p) * ((if l = i then a (ξ l) else 1) *
          (if l = j then a (ξ l) else 1))) := by
      intro ξ
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
        Finset.prod_ite_eq']
      simp [bernWeight]
    simp_rw [h]
    rw [sum_prod_bool (fun l b => (if b then p else 1 - p) * ((if l = i then a b else 1) *
      (if l = j then a b else 1)))]
    by_cases hij : i = j
    · subst hij
      rw [Finset.prod_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
      simp [ha]
      ring
    · simp only [hij, ↓reduceIte]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [ha, hij]
      ring
  have hexp : ∀ ξ : Fin N → Bool, bernWeight p ξ * (∑ i, a (ξ i)) ^ 2 =
      ∑ i, ∑ j, bernWeight p ξ * (a (ξ i) * a (ξ j)) := by
    intro ξ
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  change ∑ ξ : Fin N → Bool, bernWeight p ξ * (∑ i, a (ξ i)) ^ 2 = _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hc : ∀ i : Fin N, ∑ ξ : Fin N → Bool, ∑ j, bernWeight p ξ * (a (ξ i) * a (ξ j)) =
      ∑ j, ∑ ξ : Fin N → Bool, bernWeight p ξ * (a (ξ i) * a (ξ j)) := fun i => Finset.sum_comm
  simp_rw [hc, hpair]
  simp

end BernoulliWeight

/-! ### The coupling of sampling without replacement with Bernoulli sampling -/

section Coupling

variable {N : ℕ}

/-- The number `#{i : ηᵢ = true}` of selected coordinates. -/
def boolCount (η : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun i => η i = true).card

theorem boolCount_comp_perm (η : Fin N → Bool) (σ : Equiv.Perm (Fin N)) :
    boolCount (η ∘ σ) = boolCount η := by
  simp only [boolCount, Finset.card_filter]
  exact Equiv.sum_comp σ (fun i => if η i = true then 1 else 0)

theorem boolCount_le (η : Fin N → Bool) : boolCount η ≤ N :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem card_true_add_card_false (η : Fin N → Bool) :
    Fintype.card {i // η i = true} + Fintype.card {i // ¬η i = true} = N := by
  rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl _), Fintype.card_fin]

/-- A permutation of `Fin N` listing the selected coordinates first: `η (truesFirstPerm η j)`
holds iff `j < #{i : ηᵢ}` (the library's own device for the coupling). -/
noncomputable def truesFirstPerm (η : Fin N → Bool) : Equiv.Perm (Fin N) :=
  (finCongr (card_true_add_card_false η).symm).trans (finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm).trans
      (Equiv.sumCompl fun i => η i = true)))

theorem truesFirstPerm_apply_eq_true_iff (η : Fin N → Bool) (j : Fin N) :
    η (truesFirstPerm η j) = true ↔ (j : ℕ) < boolCount η := by
  have hc : Fintype.card {i // η i = true} = boolCount η := Fintype.card_subtype _
  have key : ∀ j' : Fin (Fintype.card {i // η i = true} + Fintype.card {i // ¬η i = true}),
      η ((Equiv.sumCompl fun i => η i = true) ((Equiv.sumCongr (Fintype.equivFin _).symm
        (Fintype.equivFin _).symm) (finSumFinEquiv.symm j'))) = true ↔
        (j' : ℕ) < Fintype.card {i // η i = true} := by
    intro j'
    refine Fin.addCases (fun x => ?_) (fun x => ?_) j'
    · rw [finSumFinEquiv_symm_apply_castAdd]
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, Fin.val_castAdd,
        x.2, iff_true]
      exact ((Fintype.equivFin _).symm x).2
    · rw [finSumFinEquiv_symm_apply_natAdd]
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, Fin.val_natAdd]
      constructor
      · intro h
        exact absurd h ((Fintype.equivFin _).symm x).2
      · intro h
        omega
  rw [← hc]
  exact key _

/-- **The coupling permutation**: given Bernoulli selections `ξ` and a uniform permutation `σ`,
list the selected coordinates first, each block in the order of `σ`. Its first `k` entries
form a uniform sample of size `k` without replacement (`sum_bernWeight_smul_couplePerm`) that
differs from the Bernoulli sample `{i : ξᵢ}` in `|#{i : ξᵢ} − k|` coordinates
(`sum_coupleDiff_sq`). -/
noncomputable def couplePerm (ξ : Fin N → Bool) (σ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) :=
  σ * truesFirstPerm (ξ ∘ σ)

theorem eq_true_iff_couplePerm_inv_lt (ξ : Fin N → Bool) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    ξ i = true ↔ (((couplePerm ξ σ)⁻¹ i : Fin N) : ℕ) < boolCount ξ := by
  have h := truesFirstPerm_apply_eq_true_iff (ξ ∘ σ) ((couplePerm ξ σ)⁻¹ i)
  rw [boolCount_comp_perm] at h
  rw [← h]
  have : σ (truesFirstPerm (ξ ∘ σ) ((couplePerm ξ σ)⁻¹ i)) = i := by
    change (couplePerm ξ σ) ((couplePerm ξ σ)⁻¹ i) = i
    simp
  simp only [Function.comp_apply, this]

theorem couplePerm_shift (ξ : Fin N → Bool) (σ τ : Equiv.Perm (Fin N)) :
    couplePerm (ξ ∘ ⇑τ⁻¹) (τ * σ) = τ * couplePerm ξ σ := by
  have h : (ξ ∘ ⇑τ⁻¹) ∘ ⇑(τ * σ) = ξ ∘ σ := by
    funext j
    simp
  rw [couplePerm, couplePerm, h, mul_assoc]

/-- The law of `(ξ, σ)` is invariant under `(ξ, σ) ↦ (ξ ∘ τ⁻¹, τ σ)`. -/
theorem sum_bernWeight_smul_shift {M : Type*} [AddCommMonoid M] [Module ℝ M] (p : ℝ)
    (τ : Equiv.Perm (Fin N)) (H : (Fin N → Bool) → Equiv.Perm (Fin N) → M) :
    ∑ ξ : Fin N → Bool, bernWeight p ξ • ∑ σ, H (ξ ∘ ⇑τ⁻¹) (τ * σ) =
      ∑ ξ : Fin N → Bool, bernWeight p ξ • ∑ σ, H ξ σ := by
  have h1 : ∀ ξ, ∑ σ, H ξ (τ * σ) = ∑ σ, H ξ σ := fun ξ =>
    Equiv.sum_comp (Equiv.mulLeft τ) (H ξ)
  simp_rw [h1]
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    ⟨fun ξ => ξ ∘ ⇑τ⁻¹, fun ξ => ξ ∘ ⇑τ, fun ξ => by funext j; simp,
      fun ξ => by funext j; simp⟩
  rw [← Equiv.sum_comp e (fun ξ => bernWeight p ξ • ∑ σ, H ξ σ)]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [bernWeight_comp_perm]

/-- **The coupled permutation is uniform**: for every `F`,
`E_{ξ,σ} F(couplePerm ξ σ) = (N!)⁻¹ ∑_g F(g)` (in unnormalized form). -/
theorem sum_bernWeight_smul_couplePerm {M : Type*} [AddCommGroup M] [Module ℝ M] (p : ℝ)
    (F : Equiv.Perm (Fin N) → M) :
    ∑ ξ : Fin N → Bool, bernWeight p ξ • ∑ σ, F (couplePerm ξ σ) = ∑ g, F g := by
  set S := ∑ ξ : Fin N → Bool, bernWeight p ξ • ∑ σ, F (couplePerm ξ σ) with hS
  have hτ : ∀ τ : Equiv.Perm (Fin N),
      S = ∑ ξ : Fin N → Bool, bernWeight p ξ • ∑ σ, F (τ * couplePerm ξ σ) := by
    intro τ
    rw [hS, ← sum_bernWeight_smul_shift p τ (fun ξ σ => F (couplePerm ξ σ))]
    simp_rw [couplePerm_shift]
  have hfac : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin N))).card = N.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have h : (N.factorial : ℝ) • S = (N.factorial : ℝ) • ∑ g, F g := by
    calc (N.factorial : ℝ) • S = ∑ _τ : Equiv.Perm (Fin N), S := by
          rw [Finset.sum_const, hcard, Nat.cast_smul_eq_nsmul]
      _ = ∑ τ : Equiv.Perm (Fin N),
            ∑ ξ : Fin N → Bool, bernWeight p ξ • ∑ σ, F (τ * couplePerm ξ σ) :=
          Finset.sum_congr rfl fun τ _ => hτ τ
      _ = ∑ ξ : Fin N → Bool, bernWeight p ξ • ∑ σ, ∑ τ : Equiv.Perm (Fin N),
            F (τ * couplePerm ξ σ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [← Finset.smul_sum, Finset.sum_comm]
      _ = ∑ ξ : Fin N → Bool, bernWeight p ξ • ∑ _σ : Equiv.Perm (Fin N), ∑ g, F g := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          congr 1
          exact Finset.sum_congr rfl fun σ _ =>
            Equiv.sum_comp (Equiv.mulRight (couplePerm ξ σ)) F
      _ = (N.factorial : ℝ) • ∑ g, F g := by
          rw [← Finset.sum_smul, sum_bernWeight, one_smul, Finset.sum_const, hcard,
            Nat.cast_smul_eq_nsmul]
  have := congrArg (fun x : M => (N.factorial : ℝ)⁻¹ • x) h
  simpa only [smul_smul, inv_mul_cancel₀ hfac, one_smul] using this

/-- The discrepancy `1{(couplePerm ξ σ)⁻¹ i < k} − 1{ξᵢ}` between the coupled sample without
replacement of size `k` and the Bernoulli sample. -/
noncomputable def coupleDiff (k : ℕ) (ξ : Fin N → Bool) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    ℝ :=
  (if (((couplePerm ξ σ)⁻¹ i : Fin N) : ℕ) < k then 1 else 0) - if ξ i then 1 else 0

theorem coupleDiff_shift (k : ℕ) (ξ : Fin N → Bool) (σ τ : Equiv.Perm (Fin N)) (i : Fin N) :
    coupleDiff k (ξ ∘ ⇑τ⁻¹) (τ * σ) i = coupleDiff k ξ σ (τ⁻¹ i) := by
  simp only [coupleDiff, couplePerm_shift, mul_inv_rev, Equiv.Perm.mul_apply, Function.comp_apply]

theorem sum_fin_ite_lt_sub_ite_lt_sq {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    ∑ j : Fin N, ((if (j : ℕ) < a then 1 else 0 : ℝ) - if (j : ℕ) < b then 1 else 0) ^ 2 =
      |(b : ℝ) - a| := by
  have hsum : ∀ c : ℕ, c ≤ N → ∑ j : Fin N, (if (j : ℕ) < c then 1 else 0 : ℝ) = c := by
    intro c hc
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < c then (1 : ℝ) else 0) N,
      ← Nat.add_sub_cancel' hc, Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range c, (if x < c then (1 : ℝ) else 0) = c := by
      rw [Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_range.1 hx)]
      simp
    have h2 : ∑ x ∈ Finset.range (N - c), (if c + x < c then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => ite_eq_right (by omega)
    rw [h1, h2, add_zero]
  have hterm : ∀ j : Fin N, ((if (j : ℕ) < a then 1 else 0 : ℝ) -
      if (j : ℕ) < b then 1 else 0) ^ 2 = (if (j : ℕ) < a then 1 else 0 : ℝ) +
        (if (j : ℕ) < b then 1 else 0) - 2 * if (j : ℕ) < min a b then 1 else 0 := by
    intro j
    by_cases h1 : (j : ℕ) < a <;> by_cases h2 : (j : ℕ) < b <;>
      norm_num [h1, h2, lt_min_iff]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum a ha, hsum b hb,
    hsum _ (min_le_of_left_le ha)]
  rcases le_total a b with hab | hab
  · rw [Nat.cast_min, min_eq_left (Nat.cast_le.2 hab),
      abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hab))]
    ring
  · rw [Nat.cast_min, min_eq_right (Nat.cast_le.2 hab),
      abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 hab))]
    ring

/-- The coupled samples differ in `|#{i : ξᵢ} − k|` coordinates. -/
theorem sum_coupleDiff_sq {k : ℕ} (hk : k ≤ N) (ξ : Fin N → Bool) (σ : Equiv.Perm (Fin N)) :
    ∑ i, coupleDiff k ξ σ i ^ 2 = |(boolCount ξ : ℝ) - k| := by
  have h : ∀ i, coupleDiff k ξ σ i = (fun j : Fin N => (if (j : ℕ) < k then 1 else 0 : ℝ) -
      if (j : ℕ) < boolCount ξ then 1 else 0) ((couplePerm ξ σ)⁻¹ i) := by
    intro i
    simp only [coupleDiff]
    congr 1
    by_cases h : ξ i = true
    · rw [ite_eq_left h, ite_eq_left ((eq_true_iff_couplePerm_inv_lt ξ σ i).1 h)]
    · rw [ite_eq_right h, ite_eq_right (mt (eq_true_iff_couplePerm_inv_lt ξ σ i).2 h)]
  simp_rw [h]
  rw [Equiv.sum_comp (couplePerm ξ σ)⁻¹ (fun j : Fin N => ((if (j : ℕ) < k then 1 else 0 : ℝ) -
      if (j : ℕ) < boolCount ξ then 1 else 0) ^ 2)]
  exact sum_fin_ite_lt_sub_ite_lt_sq hk (boolCount_le ξ)

end Coupling

/-! ### Averages over permutations and the second moment of the coupling error -/

section SecondMoment

variable {N : ℕ}

theorem sum_perm_sq_comp_eq (c : Fin N → ℝ) (i : Fin N) :
    ∑ τ : Equiv.Perm (Fin N), c (τ i) ^ 2 = (N.factorial : ℝ) / N * ∑ a, c a ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  have hinv : ∀ i' : Fin N, ∑ τ : Equiv.Perm (Fin N), c (τ i') ^ 2 =
      ∑ τ : Equiv.Perm (Fin N), c (τ i) ^ 2 := by
    intro i'
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i' i)) (fun τ => c (τ i') ^ 2)]
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have htot : ∑ i' : Fin N, ∑ τ : Equiv.Perm (Fin N), c (τ i') ^ 2 =
      N.factorial * ∑ a, c a ^ 2 := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun τ _ => Equiv.sum_comp τ (fun a => c a ^ 2), Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h : (N : ℝ) * ∑ τ : Equiv.Perm (Fin N), c (τ i) ^ 2 = N.factorial * ∑ a, c a ^ 2 := by
    rw [← htot, Finset.sum_congr rfl fun i' _ => hinv i', Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  field_simp
  linarith

theorem sum_perm_mul_comp_eq_of_ne (c : Fin N → ℝ) (hc : ∑ a, c a = 0) {i j : Fin N}
    (hij : i ≠ j) :
    ∑ τ : Equiv.Perm (Fin N), c (τ i) * c (τ j) =
      -((N.factorial : ℝ) / N * ∑ a, c a ^ 2) / (N - 1) := by
  have hN2 : 2 ≤ N := by
    have := Fin.pos i
    by_contra h
    have : N = 1 := by omega
    subst this
    exact hij (Subsingleton.elim i j)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  set M : Fin N → ℝ := fun j' => ∑ τ : Equiv.Perm (Fin N), c (τ i) * c (τ j') with hM
  have hswap : ∀ j' : Fin N, j' ≠ i → M j' = M j := by
    intro j' hj'
    simp only [hM]
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap j j')) (fun τ => c (τ i) * c (τ j'))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne hij hj'.symm]
  have hzero : ∑ j', M j' = 0 := by
    simp only [hM]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [← Finset.mul_sum, Equiv.sum_comp τ c, hc, mul_zero]
  have hdiag : M i = (N.factorial : ℝ) / N * ∑ a, c a ^ 2 := by
    rw [← sum_perm_sq_comp_eq c i]
    simp only [hM, sq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_congr rfl fun j' hj' => hswap j' (Finset.ne_of_mem_erase hj'), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, hdiag] at hzero
  change M j = _
  rw [eq_div_iff hN1]
  linarith

/-- **Averaging a linear rank statistic over permutations**: for `∑ cₐ = 0` and `N ≥ 2`,
`∑_τ (∑ᵢ c_{τ i} dᵢ)² ≤ N! (∑ c²) (∑ d²) / (N − 1)` (the variance formula
`var Sₙ = Aₙ² Bₙ²/(n − 1)` of van der Vaart and Wellner (2023), p. 627, before
Proposition A.5.3, in the form of an upper bound). -/
theorem sum_perm_sq_sum_mul_le (hN : 2 ≤ N) (c d : Fin N → ℝ) (hc : ∑ a, c a = 0) :
    ∑ τ : Equiv.Perm (Fin N), (∑ i, c (τ i) * d i) ^ 2 ≤
      N.factorial * (∑ a, c a ^ 2) * (∑ i, d i ^ 2) / (N - 1) := by
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  set A : ℝ := (N.factorial : ℝ) / N * ∑ a, c a ^ 2 with hA
  set B : ℝ := -A / (N - 1) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : B ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hN1.le
  have hMij : ∀ i j : Fin N, ∑ τ : Equiv.Perm (Fin N), c (τ i) * c (τ j) =
      if i = j then A else B := by
    intro i j
    split_ifs with h
    · subst h
      rw [hA, ← sum_perm_sq_comp_eq c i]
      simp only [sq]
    · exact sum_perm_mul_comp_eq_of_ne c hc h
  have hexp : ∀ τ : Equiv.Perm (Fin N), (∑ i, c (τ i) * d i) ^ 2 =
      ∑ i, ∑ j, d i * d j * (c (τ i) * c (τ j)) := by
    intro τ
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsum : ∑ τ : Equiv.Perm (Fin N), (∑ i, c (τ i) * d i) ^ 2 =
      B * (∑ i, d i) ^ 2 + (A - B) * ∑ i, d i ^ 2 := by
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin N, ∑ τ : Equiv.Perm (Fin N), ∑ j, d i * d j * (c (τ i) * c (τ j)) =
        ∑ j, (B * (d i * d j) + if i = j then (A - B) * d i ^ 2 else 0) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hMij]
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hsum]
  have hAB : A - B = (N.factorial : ℝ) * (∑ a, c a ^ 2) / (N - 1) := by
    rw [hB, hA]
    field_simp
    ring
  have h2 : B * (∑ i, d i) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB0 (sq_nonneg _)
  rw [hAB] at *
  have : (N.factorial : ℝ) * (∑ a, c a ^ 2) / (N - 1) * ∑ i, d i ^ 2 =
      N.factorial * (∑ a, c a ^ 2) * (∑ i, d i ^ 2) / (N - 1) := by ring
  linarith

/-- **The second moment of the coupling error** (the library's own estimate, replacing the
appeal to Hájek (1961) in Proposition A.5.3): for `∑ cᵢ = 0`, `N ≥ 2`, `k ≤ N` and
`p ∈ [0, 1]`,
`E (∑ᵢ cᵢ Dᵢ)² ≤ (∑ c²)/(N − 1) · E |#{i : ξᵢ} − k|`, where `Dᵢ = coupleDiff k ξ σ i`,
`ξ` has independent Bernoulli(`p`) coordinates and `σ` is a uniform permutation (both sides
multiplied by `N!`). -/
theorem sum_bernWeight_mul_sum_sq_coupleDiff_le (hN : 2 ≤ N) {k : ℕ} (hk : k ≤ N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : Fin N → ℝ) (hc : ∑ a, c a = 0) :
    ∑ ξ : Fin N → Bool, bernWeight p ξ *
        ∑ σ : Equiv.Perm (Fin N), (∑ i, c i * coupleDiff k ξ σ i) ^ 2 ≤
      N.factorial * (∑ a, c a ^ 2) / (N - 1) *
        ∑ ξ : Fin N → Bool, bernWeight p ξ * |(boolCount ξ : ℝ) - k| := by
  set E : ((Fin N → Bool) → Equiv.Perm (Fin N) → ℝ) → ℝ := fun H =>
    ∑ ξ : Fin N → Bool, bernWeight p ξ * ∑ σ : Equiv.Perm (Fin N), H ξ σ with hE
  have hτ : ∀ τ : Equiv.Perm (Fin N),
      E (fun ξ σ => (∑ i, c i * coupleDiff k ξ σ i) ^ 2) =
        E (fun ξ σ => (∑ i, c (τ i) * coupleDiff k ξ σ i) ^ 2) := by
    intro τ
    have h := sum_bernWeight_smul_shift p τ
      (fun ξ σ => (∑ i, c i * coupleDiff k ξ σ i) ^ 2)
    simp only [smul_eq_mul, coupleDiff_shift] at h
    simp only [hE]
    rw [← h]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    rw [← Equiv.sum_comp τ (fun i => c i * coupleDiff k ξ σ (τ⁻¹ i))]
    simp
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin N))).card = N.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hmain : (N.factorial : ℝ) * E (fun ξ σ => (∑ i, c i * coupleDiff k ξ σ i) ^ 2) ≤
      N.factorial * (N.factorial * (∑ a, c a ^ 2) / (N - 1) *
        ∑ ξ : Fin N → Bool, bernWeight p ξ * |(boolCount ξ : ℝ) - k|) := by
    calc (N.factorial : ℝ) * E (fun ξ σ => (∑ i, c i * coupleDiff k ξ σ i) ^ 2)
        = ∑ τ : Equiv.Perm (Fin N),
            E (fun ξ σ => (∑ i, c (τ i) * coupleDiff k ξ σ i) ^ 2) := by
          rw [Finset.sum_congr rfl fun τ _ => (hτ τ).symm, Finset.sum_const, hcard,
            nsmul_eq_mul]
      _ = ∑ ξ : Fin N → Bool, bernWeight p ξ * ∑ σ : Equiv.Perm (Fin N),
            ∑ τ : Equiv.Perm (Fin N), (∑ i, c (τ i) * coupleDiff k ξ σ i) ^ 2 := by
          simp only [hE]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ ∑ ξ : Fin N → Bool, bernWeight p ξ * ∑ _σ : Equiv.Perm (Fin N),
            N.factorial * (∑ a, c a ^ 2) * |(boolCount ξ : ℝ) - k| / (N - 1) := by
          refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun σ _ => ?_) (bernWeight_nonneg hp0 hp1 ξ)
          refine (sum_perm_sq_sum_mul_le hN c (coupleDiff k ξ σ) hc).trans_eq ?_
          rw [sum_coupleDiff_sq hk]
      _ = _ := by
          simp only [Finset.sum_const, hcard, nsmul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ξ _ => by ring
  exact le_of_mul_le_mul_left hmain hfac

end SecondMoment

/-! ### The characteristic function of a sample without replacement -/

section CharFun

theorem norm_cexp_mul_I_sub_cexp_mul_I_le (a b : ℝ) :
    ‖exp (a * I) - exp (b * I)‖ ≤ |a - b| := by
  have h : exp (a * I) - exp (b * I) = exp (b * I) * (exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

/-- Cauchy–Schwarz for a finite probability vector: `∑ vₓ |fₓ| ≤ √(∑ vₓ fₓ²)`. -/
theorem sum_mul_abs_le_sqrt_sum_mul_sq {W : Type*} [Fintype W] {v f : W → ℝ}
    (hv : ∀ x, 0 ≤ v x) (h1 : ∑ x, v x = 1) :
    ∑ x, v x * |f x| ≤ √(∑ x, v x * f x ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => √(v x))
    (fun x => √(v x) * |f x|)
  have e1 : ∀ x, √(v x) * (√(v x) * |f x|) = v x * |f x| := fun x => by
    rw [← mul_assoc, Real.mul_self_sqrt (hv x)]
  have e2 : ∀ x, √(v x) ^ 2 = v x := fun x => Real.sq_sqrt (hv x)
  have e3 : ∀ x, (√(v x) * |f x|) ^ 2 = v x * f x ^ 2 := fun x => by
    rw [mul_pow, Real.sq_sqrt (hv x), sq_abs]
  simp only [e1, e2, e3, h1, one_mul] at h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

variable {N : ℕ}

/-- `E |#{i : ξᵢ} − k| ≤ √k` for independent Bernoulli(`k/N`) coordinates. -/
theorem sum_bernWeight_mul_abs_boolCount_sub_le {k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    ∑ ξ : Fin N → Bool, bernWeight ((k : ℝ) / N) ξ * |(boolCount ξ : ℝ) - k| ≤ √(k : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 : (0 : ℝ) ≤ k / N := by positivity
  have hp1 : (k : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hNpos.le
  refine (sum_mul_abs_le_sqrt_sum_mul_sq (bernWeight_nonneg hp0 hp1) (sum_bernWeight _)).trans
    (Real.sqrt_le_sqrt ?_)
  have hK : ∀ ξ : Fin N → Bool, (boolCount ξ : ℝ) - k =
      ∑ i, ((if ξ i then 1 else 0 : ℝ) - k / N) := by
    intro ξ
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [boolCount]
    field_simp
  simp_rw [hK]
  rw [sum_bernWeight_mul_sq]
  have : (N : ℝ) * (k / N) = k := by field_simp
  have h1 : 0 ≤ (k : ℝ) / N * (1 - k / N) := mul_nonneg hp0 (by linarith)
  calc (N : ℝ) * (k / N * (1 - k / N)) = k * (1 - k / N) := by rw [← mul_assoc, this]
    _ ≤ k := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        nlinarith

/-- **The coupling estimate for the characteristic function** (the library's own route to the
rank central limit theorem, van der Vaart and Wellner (2023), Proposition A.5.3, p. 627, for
two-valued scores): for `N ≥ 2`, `0 < k ≤ N` and `c : Fin N → ℝ` with `∑ cᵢ = 0`, the
characteristic function at `1` of `k^{-1/2} ∑_{j<k} c_{σ j}` (`σ` uniform on the permutations)
and that of `k^{-1/2} ∑ᵢ ξᵢ cᵢ` (`ξᵢ` independent Bernoulli(`k/N`)) differ by at most
`√((∑ c²) / ((N − 1) √k))`. -/
theorem norm_permCharSum_sub_prod_le (hN : 2 ≤ N) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ N)
    (c : Fin N → ℝ) (hc : ∑ i, c i = 0) :
    ‖(N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        exp (((√(k : ℝ))⁻¹ * ∑ j : Fin k, c (σ (Fin.castLE hk j)) : ℝ) * I) -
      ∏ i, (1 + ((k / N : ℝ) : ℂ) * (exp (((√(k : ℝ))⁻¹ * c i : ℝ) * I) - 1))‖ ≤
      √((∑ i, c i ^ 2) / ((N - 1) * √(k : ℝ))) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  set p : ℝ := k / N with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hNpos.le
  set s : ℝ := (√(k : ℝ))⁻¹ with hs
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hs2 : s ^ 2 = (k : ℝ)⁻¹ := by rw [hs, inv_pow, Real.sq_sqrt hkpos.le]
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin N))).card = N.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  set F : Equiv.Perm (Fin N) → ℂ := fun g =>
    exp ((s * ∑ i, if (((g⁻¹ i : Fin N) : ℕ) < k) then c i else 0 : ℝ) * I) with hF
  set B : (Fin N → Bool) → ℂ := fun ξ =>
    exp ((∑ i, if ξ i then s * c i else 0 : ℝ) * I) with hB
  set v : (Fin N → Bool) × Equiv.Perm (Fin N) → ℝ := fun x =>
    bernWeight p x.1 / N.factorial with hv
  set u : (Fin N → Bool) × Equiv.Perm (Fin N) → ℝ := fun x =>
    s * ∑ i, c i * coupleDiff k x.1 x.2 i with hu
  have hv0 : ∀ x, 0 ≤ v x := fun x => div_nonneg (bernWeight_nonneg hp0 hp1 _) hfac.le
  have hv1 : ∑ x, v x = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hv, Finset.sum_const, hcard, nsmul_eq_mul]
    have : ∀ ξ : Fin N → Bool, (N.factorial : ℝ) * (bernWeight p ξ / N.factorial) =
        bernWeight p ξ := fun ξ => by field_simp
    simp_rw [this]
    exact sum_bernWeight p
  have h1 : ∑ σ : Equiv.Perm (Fin N),
      exp ((s * ∑ j : Fin k, c (σ (Fin.castLE hk j)) : ℝ) * I) = ∑ g, F g := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hin : ∑ j : Fin k, c (σ (Fin.castLE hk j)) =
        ∑ i, if (((σ⁻¹ i : Fin N) : ℕ) < k) then c i else 0 := by
      rw [sum_castLE_eq_sum_ite_smul c hk σ,
        ← Equiv.sum_comp σ (fun i => if (((σ⁻¹ i : Fin N) : ℕ) < k) then c i else 0)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show σ⁻¹ (σ j) = j by simp]
      split_ifs <;> simp
    rw [hin]
  have h2 : ∏ i, (1 + (p : ℂ) * (exp ((s * c i : ℝ) * I) - 1)) =
      ∑ ξ, (bernWeight p ξ : ℂ) * B ξ :=
    (sum_bernWeight_mul_exp p (fun i => s * c i)).symm
  have h3 : (N.factorial : ℂ)⁻¹ * ∑ g, F g = ∑ x, (v x : ℂ) * F (couplePerm x.1 x.2) := by
    rw [← sum_bernWeight_smul_couplePerm p F, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Complex.real_smul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [hv]
    push_cast
    ring
  have h4 : ∑ ξ, (bernWeight p ξ : ℂ) * B ξ = ∑ x, (v x : ℂ) * B x.1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    show _ = ∑ _y : Equiv.Perm (Fin N), ((bernWeight p ξ / N.factorial : ℝ) : ℂ) * B ξ
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    have : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    field_simp
  have hpt : ∀ x, ‖F (couplePerm x.1 x.2) - B x.1‖ ≤ |u x| := by
    intro x
    refine (norm_cexp_mul_I_sub_cexp_mul_I_le _ _).trans_eq ?_
    congr 1
    simp only [hu, coupleDiff]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hu2 : ∑ x, v x * u x ^ 2 ≤ (∑ i, c i ^ 2) / ((N - 1) * √(k : ℝ)) := by
    have e : ∑ x, v x * u x ^ 2 = (k : ℝ)⁻¹ / N.factorial * ∑ ξ, bernWeight p ξ *
        ∑ σ, (∑ i, c i * coupleDiff k ξ σ i) ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [hv, hu, mul_pow, hs2]
      ring
    rw [e]
    have hm := sum_bernWeight_mul_sum_sq_coupleDiff_le hN hk hp0 hp1 c hc
    have hK : ∑ ξ : Fin N → Bool, bernWeight p ξ * |(boolCount ξ : ℝ) - k| ≤ √(k : ℝ) :=
      sum_bernWeight_mul_abs_boolCount_sub_le (by omega) hk
    have hS : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsq : (k : ℝ)⁻¹ = (√(k : ℝ))⁻¹ * (√(k : ℝ))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hkpos.le]
    have hsqpos : 0 < √(k : ℝ) := Real.sqrt_pos.2 hkpos
    calc (k : ℝ)⁻¹ / N.factorial * ∑ ξ, bernWeight p ξ *
          ∑ σ, (∑ i, c i * coupleDiff k ξ σ i) ^ 2
        ≤ (k : ℝ)⁻¹ / N.factorial * (N.factorial * (∑ a, c a ^ 2) / (N - 1) *
            ∑ ξ : Fin N → Bool, bernWeight p ξ * |(boolCount ξ : ℝ) - k|) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ (k : ℝ)⁻¹ / N.factorial * (N.factorial * (∑ a, c a ^ 2) / (N - 1) * √(k : ℝ)) := by
          gcongr
      _ = (∑ i, c i ^ 2) / ((N - 1) * √(k : ℝ)) := by
          rw [hsq]
          field_simp
  rw [h1, h2, h3, h4, ← Finset.sum_sub_distrib]
  calc ‖∑ x, ((v x : ℂ) * F (couplePerm x.1 x.2) - (v x : ℂ) * B x.1)‖
      ≤ ∑ x, ‖(v x : ℂ) * F (couplePerm x.1 x.2) - (v x : ℂ) * B x.1‖ := norm_sum_le _ _
    _ = ∑ x, v x * ‖F (couplePerm x.1 x.2) - B x.1‖ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv0 x)]
    _ ≤ ∑ x, v x * |u x| :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hv0 x)
    _ ≤ √(∑ x, v x * u x ^ 2) := sum_mul_abs_le_sqrt_sum_mul_sq hv0 hv1
    _ ≤ _ := Real.sqrt_le_sqrt hu2

end CharFun

/-! ### The combinatorial central limit theorem -/

section CLT

/-- **The combinatorial (sampling without replacement) central limit theorem, characteristic
function form** (van der Vaart and Wellner (2023), Proposition A.5.3, p. 627, the "if"
direction for the two-valued scores `b_{Ni} = 1{i ≤ k}`; Hájek (1961)). Along any filter, let
`cᵢ : Fin Nᵢ → ℝ` be centred (`∑_j c_{ij} = 0`), let the sample sizes `kᵢ ≤ Nᵢ` tend to infinity
with `kᵢ/Nᵢ → κ`, let `Nᵢ⁻¹ ∑_j c_{ij}² → s`, and let the Noether condition
`max_j c_{ij}² = o(kᵢ)` hold. Then the characteristic function at `1` of
`kᵢ^{-1/2} ∑_{j<kᵢ} c_{i,σ j}`, `σ` uniform on the permutations of `Fin Nᵢ`, converges to
`exp (−(1 − κ) s/2)`, that of `N(0, (1 − κ) s)`.

Relation to the book: Proposition A.5.3 standardizes by `σ(Sₙ)` and states an equivalence
under the Noether conditions on both score vectors; here `b` is the indicator of the first `k`
positions (the case used in the proof of Theorems 3.8.1–3.8.2, p. 508), the normalization is
`k^{-1/2}` (so `s = 0` and `κ = 1` are allowed and give a degenerate limit), and only the
sufficiency of the Noether condition `max_j c_{ij}² = o(kᵢ)` is proved. The proof is the
library's own: a coupling of the sample without replacement with independent Bernoulli(`k/N`)
selections (`norm_permCharSum_sub_prod_le`) and the explicit Bernoulli characteristic function
(`norm_prod_bernFactor_sub_exp_le`). -/
theorem tendsto_permCharSum {ι : Type*} {l : Filter ι} {N k : ι → ℕ} (hk : ∀ i, k i ≤ N i)
    (c : ∀ i, Fin (N i) → ℝ) (hc : ∀ᶠ i in l, ∑ j, c i j = 0) (hkt : Tendsto k l atTop)
    {κ s : ℝ} (hκ : Tendsto (fun i => (k i : ℝ) / N i) l (𝓝 κ))
    (hs : Tendsto (fun i => (N i : ℝ)⁻¹ * ∑ j, c i j ^ 2) l (𝓝 s))
    (hmax : ∀ η > 0, ∀ᶠ i in l, ∀ j, c i j ^ 2 ≤ η * k i) :
    Tendsto (fun i => ((N i).factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (N i)),
        exp (((√(k i : ℝ))⁻¹ * ∑ j : Fin (k i), c i (σ (Fin.castLE (hk i) j)) : ℝ) * I)) l
      (𝓝 (exp (-(((1 - κ) * s : ℝ) : ℂ) / 2))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  set sN : ι → ℝ := fun i => (N i : ℝ)⁻¹ * ∑ j, c i j ^ 2 with hsN
  set Φ : ι → ℂ := fun i => ((N i).factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (N i)),
    exp (((√(k i : ℝ))⁻¹ * ∑ j : Fin (k i), c i (σ (Fin.castLE (hk i) j)) : ℝ) * I) with hΦ
  set T : ι → ℂ := fun i => exp (-(((1 - (k i : ℝ) / N i) * sN i : ℝ) : ℂ) / 2) with hT
  have hNt : Tendsto N l atTop := tendsto_atTop_mono hk hkt
  have hev : ∀ᶠ i in l, 2 ≤ N i ∧ 0 < k i ∧ ∑ j, c i j = 0 :=
    ((hNt.eventually_ge_atTop 2).and (hkt.eventually_gt_atTop 0)).and hc |>.mono
      fun i h => ⟨h.1.1, h.1.2, h.2⟩
  have hsN0 : ∀ i, 0 ≤ sN i := fun i =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hs0 : 0 ≤ s := ge_of_tendsto' hs hsN0
  -- the Gaussian proxy converges
  have hTlim : Tendsto T l (𝓝 (exp (-(((1 - κ) * s : ℝ) : ℂ) / 2))) := by
    have h : Tendsto (fun i => (1 - (k i : ℝ) / N i) * sN i) l (𝓝 ((1 - κ) * s)) :=
      (tendsto_const_nhds.sub hκ).mul hs
    have hc' := (Complex.continuous_exp.comp
      ((continuous_neg.comp Complex.continuous_ofReal).div_const (2 : ℂ))).tendsto ((1 - κ) * s)
    exact hc'.comp h
  -- the coupling error tends to zero
  have he1 : Tendsto (fun i => √((∑ j, c i j ^ 2) / ((N i - 1) * √(k i : ℝ)))) l (𝓝 0) := by
    rw [← Real.sqrt_zero]
    refine (Real.continuous_sqrt.tendsto 0).comp ?_
    have hinv : Tendsto (fun i => (√(k i : ℝ))⁻¹) l (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp hkt))
    have hup : Tendsto (fun i => 2 * sN i * (√(k i : ℝ))⁻¹) l (𝓝 0) := by
      simpa using (hs.const_mul 2).mul hinv
    refine squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ hup
    · have : (0 : ℝ) ≤ ∑ j, c i j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      rcases Nat.lt_or_ge (N i) 1 with h | h
      · have : N i = 0 := by omega
        simp [this]
      · have : (0 : ℝ) ≤ N i - 1 := by
          have : (1 : ℝ) ≤ N i := by exact_mod_cast h
          linarith
        positivity
    · filter_upwards [hev] with i hi
      have hN2 : (2 : ℝ) ≤ N i := by exact_mod_cast hi.1
      have hkp : 0 < √(k i : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hi.2.1)
      have hS : (0 : ℝ) ≤ ∑ j, c i j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      simp only [hsN]
      rw [div_le_iff₀ (by have : (0 : ℝ) < N i - 1 := by linarith
                          positivity)]
      have : (N i : ℝ) ≤ 2 * (N i - 1) := by linarith
      calc ∑ j, c i j ^ 2 = (N i : ℝ)⁻¹ * (∑ j, c i j ^ 2) * N i := by
            field_simp
        _ ≤ (N i : ℝ)⁻¹ * (∑ j, c i j ^ 2) * (2 * (N i - 1)) := by
            gcongr
        _ = 2 * ((N i : ℝ)⁻¹ * ∑ j, c i j ^ 2) * (√(k i : ℝ))⁻¹ * ((N i - 1) * √(k i : ℝ)) := by
            field_simp
  -- the main estimate
  have hdiff : Tendsto (fun i => ‖Φ i - T i‖) l (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i =>
      lt_of_lt_of_le ha (norm_nonneg _), fun ε hε => ?_⟩
    set δ : ℝ := min (1 / 2) (ε / (8 * (s + 1))) with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
    have hδε : δ * (s + 1) ≤ ε / 8 := by
      have := min_le_right (1 / 2 : ℝ) (ε / (8 * (s + 1)))
      rw [← hδ] at this
      calc δ * (s + 1) ≤ ε / (8 * (s + 1)) * (s + 1) := by gcongr
        _ = ε / 8 := by field_simp
    filter_upwards [hev, hmax (δ ^ 2) (by positivity), he1.eventually (gt_mem_nhds
      (half_pos hε)), hs.eventually (gt_mem_nhds (lt_add_one s))] with i hi hm h1 h2
    obtain ⟨hN2, hk0, hci⟩ := hi
    have hkpos : (0 : ℝ) < k i := by exact_mod_cast hk0
    set θ : Fin (N i) → ℝ := fun j => (√(k i : ℝ))⁻¹ * c i j with hθ
    have hθs : ∑ j, θ j = 0 := by rw [hθ, ← Finset.mul_sum, hci, mul_zero]
    have hθδ : ∀ j, |θ j| ≤ δ := by
      intro j
      refine abs_le_of_sq_le_sq ?_ hδ0.le
      rw [hθ, mul_pow, inv_pow, Real.sq_sqrt hkpos.le]
      rw [inv_mul_le_iff₀ hkpos]
      linarith [hm j]
    have hNpos : (0 : ℝ) < N i := by
      have : (2 : ℝ) ≤ N i := by exact_mod_cast hN2
      linarith
    have hp0 : (0 : ℝ) ≤ k i / N i := by positivity
    have hp1 : (k i : ℝ) / N i ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk i) hNpos.le
    have hB := norm_prod_bernFactor_sub_exp_le hp0 hp1 hδ2 hθs hθδ
    have hpθ : (k i : ℝ) / N i * ∑ j, θ j ^ 2 = sN i := by
      simp only [hθ, hsN, mul_pow, inv_pow, Real.sq_sqrt hkpos.le, ← Finset.mul_sum]
      field_simp
    have hTi : exp (-(((k i : ℝ) / N i * (1 - k i / N i) * (∑ j, θ j ^ 2) / 2 : ℝ) : ℂ)) =
        T i := by
      simp only [hT]
      congr 1
      rw [show (k i : ℝ) / N i * (1 - k i / N i) * (∑ j, θ j ^ 2) / 2 =
        (1 - k i / N i) * ((k i : ℝ) / N i * ∑ j, θ j ^ 2) / 2 by ring, hpθ]
      push_cast
      ring
    rw [hTi, hpθ] at hB
    have hA := norm_permCharSum_sub_prod_le hN2 hk0 (hk i) (c i) hci
    calc ‖Φ i - T i‖ ≤ ‖Φ i - ∏ j, (1 + ((k i / N i : ℝ) : ℂ) *
          (exp ((θ j : ℝ) * I) - 1))‖ + ‖∏ j, (1 + ((k i / N i : ℝ) : ℂ) *
          (exp ((θ j : ℝ) * I) - 1)) - T i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := by
          have : 4 * δ * sN i ≤ ε / 2 := by
            have : δ * sN i ≤ δ * (s + 1) := mul_le_mul_of_nonneg_left h2.le hδ0.le
            linarith
          exact add_lt_add_of_lt_of_le (hA.trans_lt h1) (hB.trans this)
      _ = ε := add_halves ε
  have := hTlim.add (tendsto_zero_iff_norm_tendsto_zero.2 hdiff)
  simpa only [add_sub_cancel, add_zero] using this

end CLT

/-! ### Sampling without replacement from a triangular array of vectors -/

section PermMean

variable {d : ℕ}

/-- **Combinatorial CLT for vector means sampled without replacement** (Proposition A.5.3
through the Cramér–Wold device, as in the proof of Theorems 3.8.1–3.8.2, p. 508, for a general
triangular array). Let `y i : Fin (Nᵢ) → ℝ^d` along any filter, `kᵢ ≤ Nᵢ` with `kᵢ → ∞` and
`kᵢ/Nᵢ → κ`. If the pooled means converge to `m0`, the pooled second moments
`Nᵢ⁻¹ ∑_j y_{ij,a} y_{ij,b}` to `M a b`, and `max_j ‖y_{ij}‖² = o(kᵢ)`, then the characteristic
function of the law of `k^{-1/2} ∑_{j<k} (y_{σ j} − ȳ_N)`, `σ` uniform on the permutations of
`Fin Nᵢ`, converges to `exp (−(1 − κ) σ²(t)/2)` with `σ²(t) = ∑_{a,b} t_a t_b M_{ab} − ⟪m0, t⟫²`.
Compare `tendsto_charFun_resampleMeanLaw` (sampling with replacement, limit without the factor
`1 − κ`). -/
theorem tendsto_charFun_permMeanLaw {ι : Type*} {l : Filter ι} {N k : ι → ℕ}
    (hk : ∀ i, k i ≤ N i) {y : (i : ι) → Fin (N i) → EuclideanSpace ℝ (Fin d)}
    {m0 : EuclideanSpace ℝ (Fin d)} {M : Fin d → Fin d → ℝ} (hkt : Tendsto k l atTop) {κ : ℝ}
    (hκ : Tendsto (fun i => (k i : ℝ) / N i) l (𝓝 κ))
    (h1 : Tendsto (fun i => (N i : ℝ)⁻¹ • ∑ j, y i j) l (𝓝 m0))
    (h2 : ∀ a b, Tendsto (fun i => (N i : ℝ)⁻¹ * ∑ j, y i j a * y i j b) l (𝓝 (M a b)))
    (hmax : ∀ η > 0, ∀ᶠ i in l, ∀ j, ‖y i j‖ ^ 2 ≤ η * k i)
    (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i => charFun (unifLaw fun σ : Equiv.Perm (Fin (N i)) =>
        resampleMean (y i) (k i) fun j => σ (Fin.castLE (hk i) j)) t) l
      (𝓝 (exp (-(((1 - κ) * (∑ a, ∑ b, t a * t b * M a b - ⟪m0, t⟫ ^ 2) : ℝ) : ℂ) / 2))) := by
  set ybar : ι → EuclideanSpace ℝ (Fin d) := fun i => (N i : ℝ)⁻¹ • ∑ j, y i j with hybar
  set u : ι → ℝ := fun i => ⟪ybar i, t⟫ with hu_def
  set c : ∀ i, Fin (N i) → ℝ := fun i j => ⟪y i j, t⟫ - u i with hc_def
  have hNt : Tendsto N l atTop := tendsto_atTop_mono hk hkt
  have hN : ∀ᶠ i in l, 0 < N i := hNt.eventually_gt_atTop 0
  have hv : ∀ i, 0 < N i → ∑ j, ⟪y i j, t⟫ = (N i : ℝ) * u i := by
    intro i hi
    have hN' : (N i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
    show ∑ j, ⟪y i j, t⟫ = (N i : ℝ) * ⟪(N i : ℝ)⁻¹ • ∑ j, y i j, t⟫
    rw [inner_smul_left, ← sum_inner]
    simp only [conj_trivial]
    field_simp
  have hin : ∀ i (J : Fin (k i) → Fin (N i)),
      ⟪resampleMean (y i) (k i) J, t⟫ = (√(k i : ℝ))⁻¹ * ∑ j, c i (J j) := by
    intro i J
    simp only [resampleMean, inner_smul_left, sum_inner, inner_sub_left, hc_def, hu_def, hybar]
    simp
  have hmain := tendsto_permCharSum hk c ?_ hkt hκ (s := ∑ a, ∑ b, t a * t b * M a b -
    ⟪m0, t⟫ ^ 2) ?_ ?_
  · refine hmain.congr fun i => ?_
    rw [charFun_unifLaw, Fintype.card_perm, Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hin]
  · filter_upwards [hN] with i hi
    simp only [hc_def]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hv i hi, sub_self]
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
    filter_upwards [hN] with i hNi
    have hN' : (N i : ℝ) ≠ 0 := by exact_mod_cast hNi.ne'
    have e2 : ∑ j, (⟪y i j, t⟫ - u i) ^ 2 =
        ∑ j, ⟪y i j, t⟫ ^ 2 - 2 * u i * ∑ j, ⟪y i j, t⟫ + N i * u i ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      congr 1
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [hc_def]
    rw [e2, hv i hNi]
    simp only [q]
    field_simp
    ring
  · intro δ hδ
    set C := ‖t‖ ^ 2 + 1 with hC_def
    have hC : 0 < C := by positivity
    set η := δ / (4 * C) with hη_def
    have hη : 0 < η := by positivity
    have hB : ∀ᶠ i in l, ‖ybar i‖ ^ 2 ≤ η * k i := by
      have h3 : ∀ᶠ i in l, ‖ybar i‖ < ‖m0‖ + 1 :=
        h1.norm.eventually (gt_mem_nhds (lt_add_one _))
      have h4 := (tendsto_natCast_atTop_atTop.comp hkt).eventually_ge_atTop
        ((‖m0‖ + 1) ^ 2 / η)
      filter_upwards [h3, h4] with i h3 h4
      simp only [Function.comp_apply] at h4
      rw [div_le_iff₀ hη] at h4
      nlinarith [norm_nonneg (ybar i)]
    filter_upwards [hmax η hη, hB] with i hA hB j
    have h5 : |c i j| ≤ ‖y i j - ybar i‖ * ‖t‖ := by
      simp only [hc_def, hu_def]
      rw [← inner_sub_left]
      exact abs_real_inner_le_norm _ _
    have h6 : ‖y i j - ybar i‖ ^ 2 ≤ 2 * (‖y i j‖ ^ 2 + ‖ybar i‖ ^ 2) := by
      calc ‖y i j - ybar i‖ ^ 2 ≤ (‖y i j‖ + ‖ybar i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        _ ≤ _ := by nlinarith [sq_nonneg (‖y i j‖ - ‖ybar i‖)]
    have hk0 : (0 : ℝ) ≤ k i := Nat.cast_nonneg _
    calc c i j ^ 2 = |c i j| ^ 2 := (sq_abs _).symm
      _ ≤ (‖y i j - ybar i‖ * ‖t‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h5 2
      _ = ‖y i j - ybar i‖ ^ 2 * ‖t‖ ^ 2 := by ring
      _ ≤ (2 * (η * k i + η * k i)) * C := by
          gcongr
          · linarith [hA j]
          · linarith
      _ = δ * k i := by rw [hη_def]; field_simp; ring

end PermMean

/-! ### Two-sample permutation means -/

section TwoSamplePerm

variable {d : ℕ}

/-- **Pathwise CLT for the two-sample permutation mean** (the finite-dimensional part of
Theorems 3.8.1–3.8.2, p. 508, deterministic form). Let `x, y : ℕ → ℝ^d` be sequences whose
Cesàro means and second moments converge (to `mx`, `Mx` and `my`, `My`), and let `m, n → ∞`
along a filter with `m/(m + n) → r`, subsample sizes `k ≤ m + n` with `k ≥ c (m + n)` for
some `c > 0`, and `k/(m + n) → κ`. Then the characteristic function of the law of
`k^{-1/2} ∑_{j<k} (z_{σ j} − z̄_N)`, `σ` uniform on the permutations of `Fin N`, for the pooled
sample `z = (x₀, …, x_{m−1}, y₀, …, y_{n−1})`, converges to that of the centred normal law with
`1 − κ` times the covariance of the mixture `r · (mx, Mx) + (1 − r) · (my, My)`. The book takes
`k = m`, so `κ = r = λ ∈ (0, 1)`. -/
theorem tendsto_charFun_permMeanLaw_append {ι : Type*} {l : Filter ι} {m n k : ι → ℕ}
    (hk : ∀ i, k i ≤ m i + n i)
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
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {κ : ℝ}
    (hκ : Tendsto (fun i => (k i : ℝ) / (m i + n i)) l (𝓝 κ)) (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i => charFun (unifLaw fun σ : Equiv.Perm (Fin (m i + n i)) => resampleMean
        (Fin.append (fun j : Fin (m i) => x j) (fun j : Fin (n i) => y j)) (k i)
          fun j => σ (Fin.castLE (hk i) j)) t) l
      (𝓝 (exp (-(((1 - κ) * (∑ a, ∑ b, t a * t b * (r * Mx a b + (1 - r) * My a b) -
        ⟪r • mx + (1 - r) • my, t⟫ ^ 2) : ℝ) : ℂ) / 2))) := by
  have hmn : ∀ᶠ i in l, 0 < m i ∧ 0 < n i :=
    (hm.eventually_gt_atTop 0).and (hn.eventually_gt_atTop 0)
  have hr' : Tendsto (fun i => (n i : ℝ) / (m i + n i)) l (𝓝 (1 - r)) := by
    refine (tendsto_const_nhds.sub hr).congr' ?_
    filter_upwards [hmn] with i hi
    have : (0 : ℝ) < m i + n i := by have := hi.1; positivity
    field_simp
    ring
  have hkt : Tendsto k l atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine tendsto_atTop_mono' l ?_ ((tendsto_natCast_atTop_iff.2 hm).const_mul_atTop hc)
    filter_upwards [hkc] with i hi
    have : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
    nlinarith
  refine tendsto_charFun_permMeanLaw (N := fun i => m i + n i) hk hkt
    (hκ.congr fun i => by push_cast; rfl) ?_ ?_ ?_ t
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Almost sure finite-dimensional CLT for the two-sample permutation mean** (the
finite-dimensional part of Theorem 3.8.2, p. 508, for vectors; the book's step "This follows
from the central limit theorem for two-sample rank statistics, Proposition A.5.3"). Let
`X₀, X₁, …` and `Y₀, Y₁, …` be i.i.d. sequences in `ℝ^d` with finite second moments (no
independence between the two sequences is needed). For almost every `ω`, simultaneously for
every countably generated nontrivial filter along which `m, n → ∞`, `m/(m + n) → r`, and the
subsample size satisfies `c (m + n) ≤ k ≤ m + n` for some `c > 0` and `k/(m + n) → κ`, the law
of `k^{-1/2} ∑_{j<k} (Z_{σ j} − Z̄_N)`, `σ` a uniform permutation, given the pooled sample
`Z = (X₀, …, X_{m−1}, Y₀, …, Y_{n−1})` converges in the bounded Lipschitz distance to the centred
normal law with covariance `(1 − κ) Cov_H`, `H = r L(X₀) + (1 − r) L(Y₀)`. The book takes
`k = m` and `κ = r = λ ∈ (0, 1)`, giving `√(1 − λ)` times the `H`-Brownian bridge marginal. -/
theorem ae_tendsto_dBL_permMeanLaw_append (X Y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hX2 : MemLp (X 0) 2 μ)
    (hYind : iIndepFun Y μ) (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hY2 : MemLp (Y 0) 2 μ) :
    ∀ᵐ ω ∂μ, ∀ {ι : Type*} (l : Filter ι) [l.NeBot] [l.IsCountablyGenerated] (m n k : ι → ℕ)
      (hk : ∀ i, k i ≤ m i + n i),
      Tendsto m l atTop → Tendsto n l atTop → ∀ r : ℝ,
      Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r) → ∀ c : ℝ, 0 < c →
      (∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) → ∀ κ : ℝ,
      Tendsto (fun i => (k i : ℝ) / (m i + n i)) l (𝓝 κ) →
      Tendsto (fun i => dBL (unifLaw fun σ : Equiv.Perm (Fin (m i + n i)) => resampleMean
          (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)
            fun j => σ (Fin.castLE (hk i) j))
        (multivariateGaussian 0
          ((1 - κ) • covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0))) id))) l (𝓝 0) := by
  filter_upwards [ae_tendsto_mean_and_moments X hXind hXid hX2,
    ae_tendsto_mean_and_moments Y hYind hYid hY2] with ω hx hy
  intro ι l _ _ m n k hk hm hn r hr c hc hkc κ hκ
  have hr0 : 0 ≤ r := ge_of_tendsto' hr fun _ => by positivity
  have hr1 : r ≤ 1 := le_of_tendsto' hr fun _ => div_le_one_of_le₀ (by simp) (by positivity)
  have hκ1 : κ ≤ 1 := le_of_tendsto' hκ fun i =>
    div_le_one_of_le₀ (by exact_mod_cast hk i) (by positivity)
  set H := twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)) with hH
  have : IsProbabilityMeasure H := isProbabilityMeasure_twoSampleMix hr0 hr1 _ _
  have hXm : AEMeasurable (X 0) μ := hX2.aestronglyMeasurable.aemeasurable
  have hYm : AEMeasurable (Y 0) μ := hY2.aestronglyMeasurable.aemeasurable
  have hXmap : MemLp id 2 (μ.map (X 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hXm).2 hX2
  have hYmap : MemLp id 2 (μ.map (Y 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hYm).2 hY2
  have hH2 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 H := memLp_twoSampleMix hXmap hYmap
  have hS := (posSemidef_covMatrix hH2).smul (a := 1 - κ) (by linarith)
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
  refine tendsto_dBL_of_tendsto_charFun (Eventually.of_forall fun i =>
    isProbabilityMeasure_unifLaw _) fun t => ?_
  have hq : t ⬝ᵥ covMatrix H id *ᵥ t = ∑ a, ∑ b, t a * t b *
      (r * μ[fun ω => X 0 ω a * X 0 ω b] + (1 - r) * μ[fun ω => Y 0 ω a * Y 0 ω b]) -
      ⟪r • μ[X 0] + (1 - r) • μ[Y 0], t⟫ ^ 2 := by
    rw [dotProduct_covMatrix_mulVec hH2 t, hHid]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← hHab a b]
    rfl
  have hq' : t ⬝ᵥ ((1 - κ) • covMatrix H id) *ᵥ t = (1 - κ) * (t ⬝ᵥ covMatrix H id *ᵥ t) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [charFun_multivariateGaussian hS, inner_zero_right, hq', hq]
  convert tendsto_charFun_permMeanLaw_append hk hx.1 hx.2 hy.1 hy.2 hm hn hr hc hkc hκ t
    using 2
  simp only [ofReal_zero, zero_mul, zero_sub, neg_div]

end TwoSamplePerm

/-! ### The marginals of the permutation empirical process -/

section PermMarginals

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **Almost sure marginal convergence of the permutation empirical process** (the
finite-dimensional part of Theorem 3.8.2, p. 508: "for marginal convergence it suffices by the
Cramér-Wold device to show [...]. This follows from the central limit theorem for two-sample
rank statistics, Proposition A.5.3"). Let `X₀, X₁, …` be i.i.d. with law `P = L(X₀)` and
`Y₀, Y₁, …` i.i.d. with law `Q = L(Y₀)` (no independence between the two sequences is used),
and let `φ₁, …, φ_d ∈ 𝓕` be measurable with `φⱼ ∈ L₂(P) ∩ L₂(Q)`. For almost every `ω`,
simultaneously for every countably generated nontrivial filter along which `m, n → ∞`,
`m/N → r`, `c N ≤ k ≤ N` and `k/N → κ` (`N = m + n`, `c > 0`), the marginal at
`(φ₁, …, φ_d)` of the conditional law of the permutation process `√k(ℙ̃_{k,N} − ℍ_N)` given the
pooled sample converges in the bounded Lipschitz distance to the centred normal law with
covariance `(1 − κ)` times that of `(φⱼ)` under `H = r P + (1 − r) Q`, the marginal of
`√(1 − κ) 𝔾_H`. The book: `k = m`, `κ = r = λ ∈ (0, 1)`, and the Donsker property of `𝓕` (not
needed here). -/
theorem ae_tendsto_dBL_map_coordVec_permLawLInf (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {d : ℕ} (φ : Fin d → 𝓕) (hφm : ∀ j, Measurable (φ j : 𝒳 → ℝ))
    (hP2 : ∀ j, MemLp (φ j : 𝒳 → ℝ) 2 (μ.map (X 0)))
    (hQ2 : ∀ j, MemLp (φ j : 𝒳 → ℝ) 2 (μ.map (Y 0))) :
    ∀ᵐ ω ∂μ, ∀ {ι : Type*} (l : Filter ι) [l.NeBot] [l.IsCountablyGenerated] (m n k : ι → ℕ)
      (hk : ∀ i, k i ≤ m i + n i),
      Tendsto m l atTop → Tendsto n l atTop → ∀ r : ℝ,
      Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r) → ∀ c : ℝ, 0 < c →
      (∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) → ∀ κ : ℝ,
      Tendsto (fun i => (k i : ℝ) / (m i + n i)) l (𝓝 κ) →
      Tendsto (fun i => dBL ((permLawLInf hG
          (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)).map
            (coordVec φ))
        (multivariateGaussian 0 ((1 - κ) • covMatrix (twoSampleMix r (μ.map (X 0))
          (μ.map (Y 0))) fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x))) l (𝓝 0) := by
  set ψ : 𝒳 → EuclideanSpace ℝ (Fin d) := fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x
    with hψ_def
  have hψ : Measurable ψ := measurable_toLp_coord φ hφm
  have hV2 : ∀ {Z : ℕ → Ω → 𝒳}, (∀ i, Measurable (Z i)) →
      (∀ j, MemLp (φ j : 𝒳 → ℝ) 2 (μ.map (Z 0))) → MemLp (fun ω => ψ (Z 0 ω)) 2 μ := by
    intro Z hZ h2
    refine MemLp.of_eval_piLp fun j => ?_
    exact (memLp_map_measure_iff (hφm j).aestronglyMeasurable
      (hZ 0).aemeasurable).1 (h2 j)
  filter_upwards [ae_tendsto_dBL_permMeanLaw_append (fun i ω => ψ (X i ω))
    (fun i ω => ψ (Y i ω)) (hXind.comp (fun _ => ψ) fun _ => hψ) (fun i => (hXid i).comp hψ)
    (hV2 hX hP2) (hYind.comp (fun _ => ψ) fun _ => hψ) (fun i => (hYid i).comp hψ)
    (hV2 hY hQ2)] with ω hω
  intro ι l _ _ m n k hk hm hn r hr c hc hkc κ hκ
  have h := hω l m n k hk hm hn r hr c hc hkc κ hκ
  have hmap : ∀ {Z : ℕ → Ω → 𝒳}, (∀ i, Measurable (Z i)) →
      μ.map (fun ω => ψ (Z 0 ω)) = (μ.map (Z 0)).map ψ := fun hZ =>
    (Measure.map_map hψ (hZ 0)).symm
  rw [hmap hX, hmap hY, covMatrix_twoSampleMix_map r _ _ hψ] at h
  refine h.congr fun i => ?_
  rw [map_coordVec_permLawLInf]
  congr 2
  funext σ
  congr 1
  funext l
  refine Fin.addCases (fun j => ?_) (fun j => ?_) l <;> simp [ψ]

end PermMarginals

/-! ### Theorems 3.8.1–3.8.2 with no assumed step -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- Members of a class with a square-integrable envelope are square integrable. -/
theorem memLp_two_of_envelope {P : Measure 𝒳} (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {f : 𝒳 → ℝ} (hf : f ∈ 𝓕) :
    MemLp f 2 P :=
  MemLp.of_le hGP (hpm.1 f hf).aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hG f hf z).trans (le_abs_self _))

/-- **Theorem 3.8.2 (the permutation empirical process given almost every sequence)**
(van der Vaart and Wellner (2023), p. 508, in the library's almost sure form), with no assumed
step: `ae_tendsto_dBL_permLawLInf_of_rad` with its marginal hypothesis `hmarg` discharged by the
combinatorial central limit theorem (`ae_tendsto_dBL_map_coordVec_permLawLInf`, the book's
appeal to Proposition A.5.3). For almost every `ω`, `d_BL` between the conditional law of
`√k(ℙ̃_{k,N} − ℍ_N)` given the pooled sample and `ν` tends to `0`.

Hypotheses beyond `ae_tendsto_dBL_permLawLInf_of_rad`: the filter is countably generated (the
Lévy continuity step `tendsto_dBL_of_tendsto_charFun` goes through sequences), `m/N → r`,
`k/N → κ`, and the marginals of `ν` at points of `D` are centred normal with covariance
`(1 − κ) Cov_H`, `H = r P + (1 − r) Q` (`hνm`: `ν` is the law of `√(1 − κ) 𝔾_H`). The book
takes `k = m`, so `κ = r = λ ∈ (0, 1)`; here `c (m + n) ≤ k ≤ m + n`, `c > 0`, and
`r ∈ [0, 1]` are arbitrary (together with `k/N → κ` this amounts to `κ ∈ (0, 1]`). The net set
`D` need not be countable: the proof passes to the countable subset formed by the nets at radii
`1/(q + 1)`, on which the almost sure marginal convergence holds simultaneously. -/
theorem ae_tendsto_dBL_permLawLInf_of_rad_hajek (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hradP : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin K => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    (hradQ : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (Y 0)) δ) (fun i : Fin K => Y i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {m n k : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) (hk : ∀ i, k i ≤ m i + n i) {c : ℝ}
    (hc : 0 < c) (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {r κ : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    (hκ : Tendsto (fun i => (k i : ℝ) / (m i + n i)) l (𝓝 κ)) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) {D : Set 𝓕}
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hνm : ∀ d (φ : Fin d → 𝓕), (∀ j, φ j ∈ D) → ν.map (coordVec φ) =
      multivariateGaussian 0 ((1 - κ) • covMatrix (twoSampleMix r (μ.map (X 0))
        (μ.map (Y 0))) fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (permLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)) ν) l
        (𝓝 0) := by
  -- a countable subset `D'` of `D` that still carries the nets
  choose dq φq hφqD hφqnet using fun q : ℕ => hnet (1 / ((q : ℝ) + 1)) (by positivity)
  set D' : Set 𝓕 := ⋃ q, Set.range (φq q) with hD'
  have hD'c : D'.Countable := Set.countable_iUnion fun q => Set.countable_range _
  have hD'D : D' ⊆ D := Set.iUnion_subset fun q => Set.range_subset_iff.2 (hφqD q)
  have hnet' : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D') ∧ ∀ t, ∃ j, ρ t (φ j) < δ := by
    intro δ hδ
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ
    exact ⟨dq q, φq q, fun j => Set.mem_iUnion.2 ⟨q, j, rfl⟩,
      fun t => (hφqnet q t).imp fun j h => h.trans hq⟩
  have : Countable D' := hD'c.to_subtype
  have hmarg : ∀ᵐ ω ∂μ, ∀ d (φ : Fin d → D'), Tendsto (fun i => dBL ((permLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)).map
        (coordVec fun j => (φ j : 𝓕))) (ν.map (coordVec fun j => (φ j : 𝓕)))) l (𝓝 0) := by
    refine ae_all_iff.2 fun d => ae_all_iff.2 fun φ => ?_
    filter_upwards [ae_tendsto_dBL_map_coordVec_permLawLInf hX hXind hXid hY hYind hYid hG
      (fun j => (φ j : 𝓕)) (fun j => hpm.1 _ (φ j : 𝓕).2)
      (fun j => memLp_two_of_envelope hpm hGP hG (φ j : 𝓕).2)
      (fun j => memLp_two_of_envelope hpm hGQ hG (φ j : 𝓕).2)] with ω hω
    rw [hνm d _ fun j => hD'D (φ j).2]
    rcases l.eq_or_neBot with rfl | hl
    · exact tendsto_bot
    · exact hω l m n k hk hm hn r hr c hc hkc κ hκ
  refine ae_tendsto_dBL_permLawLInf_of_rad hX hXind hXid hY hYind hYid hpm hGP hGQ hG hradP
    hradQ hm hn hk hc hkc hρP hρQ hnet' hνc ?_
  filter_upwards [hmarg] with ω hω d φ hφ
  exact hω d fun j => ⟨φ j, hφ j⟩

/-- **Theorem 3.8.2 for Donsker classes, with no assumed step** (van der Vaart and Wellner
(2023), p. 508): `ae_tendsto_dBL_permLawLInf_of_rad_hajek` with the Rademacher hypotheses
derived from the library's form of the Donsker property of `𝓕` under `P` and under `Q`. -/
theorem ae_tendsto_dBL_permLawLInf_of_donsker_hajek (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (haecP : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (haecQ : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (Y 0)) (f - g) (fun i : Fin n => Y i ω)|} ≤ η)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {m n k : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) (hk : ∀ i, k i ≤ m i + n i) {c : ℝ}
    (hc : 0 < c) (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {r κ : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    (hκ : Tendsto (fun i => (k i : ℝ) / (m i + n i)) l (𝓝 κ)) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) {D : Set 𝓕}
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hνm : ∀ d (φ : Fin d → 𝓕), (∀ j, φ j ∈ D) → ν.map (coordVec φ) =
      multivariateGaussian 0 ((1 - κ) • covMatrix (twoSampleMix r (μ.map (X 0))
        (μ.map (Y 0))) fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (permLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)) ν) l
        (𝓝 0) :=
  ae_tendsto_dBL_permLawLInf_of_rad_hajek hX hXind hXid hY hYind hYid hpm hGP hGQ hG
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hXind hXid hpm hGP hG haecP)
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hY hYind hYid hpm hGQ hG haecQ)
    hm hn hk hc hkc hr hκ hρP hρQ hnet hνc hνm

/-- **Theorem 3.8.1 (the permutation empirical process in probability)**, with no assumed step
(van der Vaart and Wellner (2023), p. 508): `condWeakConvOuterProb_permLawLInf_of_rad` with its
marginal hypothesis `hmarg` discharged by the combinatorial central limit theorem
(`ae_tendsto_dBL_map_coordVec_permLawLInf`, via almost sure convergence of the marginals and
their measurability in the data). Hypotheses beyond `condWeakConvOuterProb_permLawLInf_of_rad`:
the filter is countably generated, `m/N → r`, `k/N → κ`, and the marginals of `ν` at points
of `D` are those of `√(1 − κ) 𝔾_H` (`hνm`); no countability of `D` is needed. The book takes
`k = m`, so `κ = r = λ ∈ (0, 1)`. The book's `‖P‖_𝓕, ‖Q‖_𝓕 < ∞` is replaced by the envelope
`G ∈ L₂(P) ∩ L₂(Q)` and pointwise measurability is added, as in the `_of_rad` form. -/
theorem condWeakConvOuterProb_permLawLInf_of_rad_hajek (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hradP : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin K => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    (hradQ : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (Y 0)) δ) (fun i : Fin K => Y i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {m n k : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) (hk : ∀ i, k i ≤ m i + n i) {c : ℝ}
    (hc : 0 < c) (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {r κ : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    (hκ : Tendsto (fun i => (k i : ℝ) / (m i + n i)) l (𝓝 κ)) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) {D : Set 𝓕}
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hνm : ∀ d (φ : Fin d → 𝓕), (∀ j, φ j ∈ D) → ν.map (coordVec φ) =
      multivariateGaussian 0 ((1 - κ) • covMatrix (twoSampleMix r (μ.map (X 0))
        (μ.map (Y 0))) fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) :
    CondWeakConvOuterProb μ (fun i ω => permLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)) l ν := by
  refine condWeakConvOuterProb_permLawLInf_of_rad hX hXind hXid hY hYind hYid hpm hGP hGQ hG
    hradP hradQ hm hn hk hc hkc hρP hρQ hnet hνc fun d φ hφD ε hε => ?_
  have hφm : ∀ j, Measurable (φ j : 𝒳 → ℝ) := fun j => hpm.1 _ (φ j).2
  have hψ := measurable_toLp_coord φ hφm
  refine tendsto_measure_lt_of_ae_tendsto (fun i => ?_) ?_ hε
  · simp only [map_coordVec_permLawLInf]
    refine measurable_dBL_unifLaw _ (measurable_pi_iff.2 fun σ => ?_)
    simp only [resampleMean]
    have hz := fun l => hψ.comp (measurable_append_apply hX hY (m := m i) (n := n i) l)
    exact (Finset.measurable_sum _ fun j _ => (hz _).sub
      ((Finset.measurable_sum _ fun l _ => hz l).const_smul
        (((m i + n i : ℕ) : ℝ)⁻¹))).const_smul ((√(k i : ℝ))⁻¹)
  · filter_upwards [ae_tendsto_dBL_map_coordVec_permLawLInf hX hXind hXid hY hYind hYid hG
      φ hφm (fun j => memLp_two_of_envelope hpm hGP hG (φ j).2)
      (fun j => memLp_two_of_envelope hpm hGQ hG (φ j).2)] with ω hω
    rw [hνm d φ hφD]
    rcases l.eq_or_neBot with rfl | hl
    · exact tendsto_bot
    · exact hω l m n k hk hm hn r hr c hc hkc κ hκ

/-- **Theorem 3.8.1 for Donsker classes, with no assumed step** (van der Vaart and Wellner
(2023), p. 508): `condWeakConvOuterProb_permLawLInf_of_rad_hajek` with the Rademacher
hypotheses derived from the library's form of the Donsker property of `𝓕` under `P` and `Q`. -/
theorem condWeakConvOuterProb_permLawLInf_of_donsker_hajek (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (haecP : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (haecQ : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (Y 0)) (f - g) (fun i : Fin n => Y i ω)|} ≤ η)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {m n k : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) (hk : ∀ i, k i ≤ m i + n i) {c : ℝ}
    (hc : 0 < c) (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {r κ : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    (hκ : Tendsto (fun i => (k i : ℝ) / (m i + n i)) l (𝓝 κ)) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) {D : Set 𝓕}
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hνm : ∀ d (φ : Fin d → 𝓕), (∀ j, φ j ∈ D) → ν.map (coordVec φ) =
      multivariateGaussian 0 ((1 - κ) • covMatrix (twoSampleMix r (μ.map (X 0))
        (μ.map (Y 0))) fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) :
    CondWeakConvOuterProb μ (fun i ω => permLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)) l ν :=
  condWeakConvOuterProb_permLawLInf_of_rad_hajek hX hXind hXid hY hYind hYid hpm hGP hGQ hG
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hXind hXid hpm hGP hG haecP)
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hY hYind hYid hpm hGQ hG haecQ)
    hm hn hk hc hkc hr hκ hρP hρQ hnet hνc hνm

end Main

end EmpiricalProcess
