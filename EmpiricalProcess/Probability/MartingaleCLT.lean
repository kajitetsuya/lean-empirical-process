/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.LindebergFeller
import Mathlib.Probability.Martingale.Basic

/-!
# The central limit theorem for martingale difference arrays

The book (van der Vaart and Wellner, 2023) uses the martingale central limit theorem without
proof: the second assertion of Example 1.14.28 (§1.14.2.4, p. 104) refers to Jacod and
Shiryaev (1987), Section VIII.3b. This file proves the finite-dimensional ingredient in the form
of Hall and Heyde (1980), Corollary 3.1 (pp. 58–59), with a constant limit of the conditional
variances, for which their nesting condition (3.21) is not needed (the Remarks after the
corollary).

Setting: a row is a sequence `d₀, d₁, …` of real random variables with a filtration `ℱ`
indexed by `ℕ` such that `d j` is `ℱ (j + 1)`-measurable, square integrable and
`E[d j | ℱ j] = 0` (`IsSqIntegrableMartingaleDiff`); only `d₀, …, d_{K−1}` enter. Write
`S_K = ∑_{j < K} d_j`, `V_K = ∑_{j < K} E[d_j² | ℱ_j]` (`condVarSum`) and
`L_K(δ) = ∑_{j < K} E[d_j² 1{|d_j| > δ} | ℱ_j]` (`condLindebergSum`).

## Main results

* `norm_integral_martingaleDiffExp_sub_one_le`: the nonasymptotic estimate behind the theorem.
  If `V_K ≤ c` almost surely, then for every `t` and `δ ≥ 0`,
  `|E exp(i t S_K + t² V_K / 2) − 1|` is at most
  `e^{t² c / 2} ((4|t|³ δ + t⁴ δ² / 4) c + (4 t² + t⁴ c / 4) E L_K(δ))`.
* `tendsto_integral_cexp_sum_of_condLindeberg`: for rows `d n` of lengths `K n` along any filter,
  if `V_{K n} → σ²` in probability and `L_{K n}(δ) → 0` in probability for every `δ > 0`, then
  `E exp(i t S_{K n}) → exp(−t² σ² / 2)`.
* `tendstoInDistribution_sum_of_condLindeberg`: **the martingale central limit theorem**
  `S_{K n} ⇝ N(0, σ²)` under the same hypotheses (Hall and Heyde (1980), Corollary 3.1, for a
  constant `η² = σ²`); `σ² ≥ 0` is derived.
* `IsSqIntegrableMartingaleDiff.of_martingale`, `IsSqIntegrableMartingaleDiff.const_mul`: the
  increments of a square-integrable martingale, and their products with deterministic
  coefficients (for the Cramér–Wold device), are martingale differences;
  `condVarSum_const_mul_ae_eq` and `condLindebergSum_const_mul_le` compute their conditional
  variances and bound their Lindeberg sums.

## Method (the library's own)

For bounded conditional variances, `Z_k = exp(i t S_k + t² V_k / 2)` (`martingaleDiffExp`)
satisfies `Z_0 = 1` and `Z_{k+1} = Z_k e^{a_k} e^{i t d_k}` with the `ℱ_k`-measurable
`a_k = t² E[d_k² | ℱ_k] / 2`. Expanding `e^{ix} = 1 + ix − x²/2 + R(x)` and taking conditional
expectations, the linear term vanishes and the quadratic term is replaced by `a_k`, so
`E Z_{k+1} − E Z_k = E[Z_k e^{a_k} R(t d_k)] + E[Z_k (e^{a_k}(1 − a_k) − 1)]`; the bounds
`|R(ty)| ≤ 4|t|³ δ y² + 4 t² y² 1{|y| > δ}` and `|e^a (1 − a) − 1| ≤ a² e^a` give the estimate
above. In general the differences are truncated at the predictable event
`{V_{j+1} ≤ |σ²| + 1}` (`condVarTruncate`), which keeps them martingale differences, bounds the
conditional variances by `|σ²| + 1`, and changes `S_{K n}` and `V_{K n}` only on the event
`{V_{K n} > |σ²| + 1}`, whose probability tends to zero. Lévy's continuity theorem (Mathlib,
`TendstoInDistribution.of_tendsto_charFun`) concludes.

## Conventions

* Rows are indexed by `ℕ` with deterministic lengths `K n`, as in Hall and Heyde's arrays
  `X_{n,i}`, `1 ≤ i ≤ kₙ` (`d j = X_{n, j+1}`, `ℱ j = ℱ_{n,j}`); padding by zeros is not needed.
* Convergence in probability is written `μₙ{ε < |Xₙ − x|} → 0` for every `ε > 0`, and the
  conditional Lindeberg condition `μₙ{η < L_{K n}(δ)} → 0` for every `δ, η > 0`.
* Square integrability is assumed, as in Hall and Heyde.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped ENNReal NNReal

/-! ### Deterministic estimates -/

section Deterministic

/-- `|e^{ix} − 1 − ix + x²/2| ≤ 4 |x|³` for every real `x`. -/
theorem norm_cexp_mul_I_sub_taylor_le_four_mul_abs_pow_three (x : ℝ) :
    ‖cexp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ ≤ 4 * |x| ^ 3 := by
  rcases le_or_gt |x| 1 with hx | hx
  · refine (norm_cexp_mul_I_sub_taylor_le_of_abs_le_one hx).trans ?_
    have : 0 ≤ |x| ^ 3 := by positivity
    linarith
  · refine (norm_cexp_mul_I_sub_taylor_le_four_mul_sq x).trans ?_
    have h0 : 0 ≤ |x| := abs_nonneg x
    have : x ^ 2 ≤ |x| ^ 3 := by
      rw [← sq_abs]
      have : |x| ^ 3 = |x| * |x| ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg |x|]
    linarith

/-- The Taylor remainder of `e^{ity}` split at the truncation level `δ`:
`|e^{ity} − 1 − ity + (ty)²/2| ≤ 4 |t|³ δ y² + 4 t² y² 1{|y| > δ}`. -/
theorem norm_cexp_mul_I_sub_taylor_le_trunc (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ) :
    ‖cexp ((t * y : ℝ) * I) - 1 - (t * y : ℝ) * I + ((t * y : ℝ) : ℂ) ^ 2 / 2‖ ≤
      4 * |t| ^ 3 * δ * y ^ 2 + 4 * t ^ 2 * {z : ℝ | δ < |z|}.indicator (fun z => z ^ 2) y := by
  by_cases hy : δ < |y|
  · rw [indicator_of_mem (by exact hy)]
    have h := norm_cexp_mul_I_sub_taylor_le_four_mul_sq (t * y)
    have : 0 ≤ 4 * |t| ^ 3 * δ * y ^ 2 := by positivity
    nlinarith [sq_nonneg (t * y)]
  · rw [indicator_of_notMem (by exact hy)]
    push Not at hy
    refine (norm_cexp_mul_I_sub_taylor_le_four_mul_abs_pow_three (t * y)).trans ?_
    have h0 : 0 ≤ |y| := abs_nonneg y
    have : |t * y| ^ 3 = |t| ^ 3 * (|y| * y ^ 2) := by
      rw [abs_mul, ← sq_abs y]; ring
    rw [this, mul_zero, add_zero]
    have : |y| * y ^ 2 ≤ δ * y ^ 2 := by gcongr
    have : 0 ≤ |t| ^ 3 := by positivity
    nlinarith

/-- `|e^a (1 − a) − 1| ≤ a² e^a` for `a ≥ 0`. -/
theorem abs_exp_mul_one_sub_sub_one_le {a : ℝ} (ha : 0 ≤ a) :
    |Real.exp a * (1 - a) - 1| ≤ a ^ 2 * Real.exp a := by
  have hea : 0 < Real.exp a := Real.exp_pos a
  have h1 : Real.exp a * (1 - a) ≤ 1 := by
    have : 1 - a ≤ Real.exp (-a) := by
      have := Real.add_one_le_exp (-a); linarith
    calc Real.exp a * (1 - a) ≤ Real.exp a * Real.exp (-a) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [abs_of_nonpos (by linarith)]
  -- `e^{-a} ≤ 1 − a + a²`
  have h2 : Real.exp (-a) ≤ 1 - a + a ^ 2 := by
    rcases le_or_gt a 1 with ha1 | ha1
    · have hb := Real.exp_bound (x := -a) (by rw [abs_neg, abs_of_nonneg ha]; exact ha1)
        (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial, Nat.cast_one, div_one, pow_one, zero_add, abs_neg] at hb
      rw [abs_of_nonneg ha] at hb
      have := (abs_le.1 hb).2
      norm_num at this
      nlinarith
    · have : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
  have h3 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left h2 hea.le]

/-- A nonnegative sequence summed while its partial sums stay below `c ≥ 0`:
`∑_{j < K} 1{v₀ + ⋯ + v_j ≤ c} v_j ≤ c`, with equality to `∑_{j < K} v_j` when that sum is at
most `c`. -/
theorem sum_ite_sum_le_and_eq {v : ℕ → ℝ} (hv : ∀ j, 0 ≤ v j) {c : ℝ} (hc : 0 ≤ c) (K : ℕ) :
    (∑ j ∈ Finset.range K, (if ∑ i ∈ Finset.range (j + 1), v i ≤ c then v j else 0)) ≤ c ∧
      (∑ i ∈ Finset.range K, v i ≤ c →
        ∑ j ∈ Finset.range K, (if ∑ i ∈ Finset.range (j + 1), v i ≤ c then v j else 0) =
          ∑ i ∈ Finset.range K, v i) := by
  induction K with
  | zero => simp [hc]
  | succ K ih =>
    rw [Finset.sum_range_succ]
    by_cases hK : ∑ i ∈ Finset.range (K + 1), v i ≤ c
    · have hK' : ∑ i ∈ Finset.range K, v i ≤ c := by
        rw [Finset.sum_range_succ] at hK; linarith [hv K]
      simp only [hK, ↓reduceIte]
      rw [ih.2 hK', ← Finset.sum_range_succ]
      exact ⟨hK, fun _ => rfl⟩
    · refine ⟨?_, fun h => absurd h hK⟩
      simp only [hK, ↓reduceIte, add_zero]
      exact ih.1

end Deterministic

/-! ### Martingale difference arrays -/

section Differences

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- **Square-integrable martingale differences** for a filtration `ℱ`: `d j` is
`ℱ (j + 1)`-measurable, square integrable, and `E[d j | ℱ j] = 0`. A row of a martingale
difference array in the sense of Hall and Heyde (1980), §3.2, is `d₀, …, d_{K−1}` with
`d j = X_{n, j+1}` and `ℱ j = ℱ_{n, j}`. -/
structure IsSqIntegrableMartingaleDiff (d : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    Prop where
  stronglyMeasurable : ∀ j, StronglyMeasurable[ℱ (j + 1)] (d j)
  memLp : ∀ j, MemLp (d j) 2 μ
  condExp_eq_zero : ∀ j, μ[d j | ℱ j] =ᵐ[μ] 0

/-- The sum of conditional variances `∑_{j < k} E[d_j² | ℱ_j]`. -/
noncomputable def condVarSum (d : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (k : ℕ)
    (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, μ[fun ω' => d j ω' ^ 2 | ℱ j] ω

/-- The conditional Lindeberg sum `∑_{j < k} E[d_j² 1{|d_j| > δ} | ℱ_j]`. -/
noncomputable def condLindebergSum (d : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (δ : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, μ[fun ω' => {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2) (d j ω') | ℱ j] ω

variable {d : ℕ → Ω → ℝ}

theorem condVarSum_add_one (k : ℕ) (ω : Ω) :
    condVarSum d ℱ μ (k + 1) ω = condVarSum d ℱ μ k ω + μ[fun ω' => d k ω' ^ 2 | ℱ k] ω := by
  simp [condVarSum, Finset.sum_range_succ]

theorem stronglyMeasurable_condVarSum (k : ℕ) :
    StronglyMeasurable[ℱ k] (condVarSum d ℱ μ (k + 1)) := by
  unfold condVarSum
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
  exact stronglyMeasurable_condExp.mono (ℱ.mono (by simpa [Nat.lt_succ_iff] using hj))

theorem stronglyMeasurable_sum_range (hd : ∀ j, StronglyMeasurable[ℱ (j + 1)] (d j)) (k : ℕ) :
    StronglyMeasurable[ℱ k] fun ω => ∑ j ∈ Finset.range k, d j ω := by
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
  exact (hd j).mono (ℱ.mono (Finset.mem_range.1 hj))

theorem condExp_sq_nonneg (j : ℕ) : 0 ≤ᵐ[μ] μ[fun ω' => d j ω' ^ 2 | ℱ j] :=
  condExp_nonneg (ae_of_all _ fun _ => sq_nonneg _)

theorem ae_condVarSum_mono : ∀ᵐ ω ∂μ, Monotone fun k => condVarSum d ℱ μ k ω := by
  filter_upwards [ae_all_iff.2 fun j => condExp_sq_nonneg (μ := μ) (ℱ := ℱ) (d := d) j]
    with ω hω
  refine monotone_nat_of_le_succ fun k => ?_
  rw [condVarSum_add_one]
  have := hω k
  simp only [Pi.zero_apply] at this
  linarith

theorem condVarSum_nonneg : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ condVarSum d ℱ μ k ω := by
  filter_upwards [ae_condVarSum_mono (μ := μ) (ℱ := ℱ) (d := d)] with ω hω k
  have := hω (Nat.zero_le k)
  simpa [condVarSum] using this

variable [IsFiniteMeasure μ]

/-- Bounded `ℱ`-measurable real multipliers can be moved through a conditional expectation:
`E[g Y] = E[g E[Y | m]]`. -/
theorem integral_mul_eq_integral_mul_condExp (k : ℕ)
    {g : Ω → ℝ} (hg : StronglyMeasurable[ℱ k] g) {B : ℝ} (hgB : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ B)
    {Y : Ω → ℝ} (hY : Integrable Y μ) :
    ∫ ω, g ω * Y ω ∂μ = ∫ ω, g ω * μ[Y | ℱ k] ω ∂μ := by
  have hgY : Integrable (fun ω => g ω * Y ω) μ :=
    hY.bdd_mul (hg.mono (ℱ.le k)).aestronglyMeasurable hgB
  rw [← integral_condExp (ℱ.le k) (f := fun ω => g ω * Y ω)]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hg hgY hY)

/-- Bounded `ℱ`-measurable complex multipliers can be moved through a conditional expectation:
`E[W Y] = E[W E[Y | m]]` for real `Y`. -/
theorem integral_cmul_eq_integral_cmul_condExp (k : ℕ)
    {W : Ω → ℂ} (hW : StronglyMeasurable[ℱ k] W) {B : ℝ} (hWB : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ B)
    {Y : Ω → ℝ} (hY : Integrable Y μ) :
    ∫ ω, W ω * (Y ω : ℂ) ∂μ = ∫ ω, W ω * (μ[Y | ℱ k] ω : ℂ) ∂μ := by
  have hW' : AEStronglyMeasurable W μ := (hW.mono (ℱ.le k)).aestronglyMeasurable
  have h1 : Integrable (fun ω => W ω * (Y ω : ℂ)) μ := hY.ofReal.bdd_mul hW' hWB
  have h2 : Integrable (fun ω => W ω * (μ[Y | ℱ k] ω : ℂ)) μ :=
    integrable_condExp.ofReal.bdd_mul hW' hWB
  have hre : StronglyMeasurable[ℱ k] fun ω => (W ω).re :=
    Complex.continuous_re.comp_stronglyMeasurable hW
  have him : StronglyMeasurable[ℱ k] fun ω => (W ω).im :=
    Complex.continuous_im.comp_stronglyMeasurable hW
  have hreB : ∀ᵐ ω ∂μ, ‖(W ω).re‖ ≤ B := hWB.mono fun ω h =>
    (Complex.abs_re_le_norm _).trans h
  have himB : ∀ᵐ ω ∂μ, ‖(W ω).im‖ ≤ B := hWB.mono fun ω h =>
    (Complex.abs_im_le_norm _).trans h
  apply Complex.ext
  · rw [← RCLike.re_to_complex, ← integral_re h1, ← RCLike.re_to_complex, ← integral_re h2]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact integral_mul_eq_integral_mul_condExp k hre hreB hY
  · rw [← RCLike.im_to_complex, ← integral_im h1, ← RCLike.im_to_complex, ← integral_im h2]
    simp only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add]
    exact integral_mul_eq_integral_mul_condExp k him himB hY

end Differences

/-! ### The exponential process and the one-step estimate -/

section Core

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {d : ℕ → Ω → ℝ}

/-- The complex process `Z_k = exp(i t S_k + t² V_k / 2)` with `S_k = ∑_{j < k} d_j` and
`V_k = ∑_{j < k} E[d_j² | ℱ_j]`. For martingale differences it is close to a martingale with
`Z_0 = 1`; this is the device of the proof of the martingale central limit theorem below. -/
noncomputable def martingaleDiffExp (d : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (t : ℝ) (k : ℕ) (ω : Ω) : ℂ :=
  cexp (((t * ∑ j ∈ Finset.range k, d j ω : ℝ) : ℂ) * I +
    ((t ^ 2 * condVarSum d ℱ μ k ω / 2 : ℝ) : ℂ))

theorem norm_martingaleDiffExp (t : ℝ) (k : ℕ) (ω : Ω) :
    ‖martingaleDiffExp d ℱ μ t k ω‖ = Real.exp (t ^ 2 * condVarSum d ℱ μ k ω / 2) := by
  rw [martingaleDiffExp, Complex.norm_exp]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

theorem martingaleDiffExp_zero (t : ℝ) (ω : Ω) : martingaleDiffExp d ℱ μ t 0 ω = 1 := by
  simp [martingaleDiffExp, condVarSum]

theorem stronglyMeasurable_condVarSum_self (k : ℕ) :
    StronglyMeasurable[ℱ k] (condVarSum d ℱ μ k) := by
  unfold condVarSum
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
  exact stronglyMeasurable_condExp.mono (ℱ.mono (Finset.mem_range.1 hj).le)

theorem stronglyMeasurable_martingaleDiffExp (hd : ∀ j, StronglyMeasurable[ℱ (j + 1)] (d j))
    (t : ℝ) (k : ℕ) : StronglyMeasurable[ℱ k] (martingaleDiffExp d ℱ μ t k) := by
  have h1 : StronglyMeasurable[ℱ k] fun ω => ((t * ∑ j ∈ Finset.range k, d j ω : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp_stronglyMeasurable
      ((stronglyMeasurable_sum_range hd k).const_mul t)
  have h2 : StronglyMeasurable[ℱ k] fun ω => ((t ^ 2 * condVarSum d ℱ μ k ω / 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp_stronglyMeasurable
      (((stronglyMeasurable_condVarSum_self k).measurable.const_mul (t ^ 2)).div_const
        2).stronglyMeasurable
  exact Complex.continuous_exp.comp_stronglyMeasurable ((h1.mul_const I).add h2)

variable [IsProbabilityMeasure μ]

/-- **The one-step estimate**: if `V_{k+1} ≤ c` almost surely, then
`|E Z_{k+1} − E Z_k| ≤ e^{t² c / 2} (E|R(t d_k)| + E (t² v_k / 2)²)`, where
`R(x) = e^{ix} − 1 − ix + x²/2` and `v_k = E[d_k² | ℱ_k]`. -/
theorem norm_integral_martingaleDiffExp_succ_sub_le (hd : IsSqIntegrableMartingaleDiff d ℱ μ)
    (t : ℝ) {c : ℝ} (k : ℕ) (hc : ∀ᵐ ω ∂μ, condVarSum d ℱ μ (k + 1) ω ≤ c) :
    ‖∫ ω, martingaleDiffExp d ℱ μ t (k + 1) ω ∂μ - ∫ ω, martingaleDiffExp d ℱ μ t k ω ∂μ‖ ≤
      Real.exp (t ^ 2 * c / 2) * (∫ ω, ‖cexp ((t * d k ω : ℝ) * I) - 1 - (t * d k ω : ℝ) * I +
        ((t * d k ω : ℝ) : ℂ) ^ 2 / 2‖ ∂μ +
        ∫ ω, (t ^ 2 * μ[fun ω' => d k ω' ^ 2 | ℱ k] ω / 2) ^ 2 ∂μ) := by
  set v := μ[fun ω' => d k ω' ^ 2 | ℱ k] with hv
  set Z := martingaleDiffExp d ℱ μ t with hZ
  set e := Real.exp (t ^ 2 * c / 2) with he
  set W : Ω → ℂ := fun ω => Z k ω * (Real.exp (t ^ 2 * v ω / 2) : ℂ) with hW
  set R : Ω → ℂ := fun ω => cexp ((t * d k ω : ℝ) * I) - 1 - (t * d k ω : ℝ) * I +
    ((t * d k ω : ℝ) : ℂ) ^ 2 / 2 with hR
  have hv0 : ∀ᵐ ω ∂μ, 0 ≤ v ω := condExp_sq_nonneg k
  have hV0 := condVarSum_nonneg (μ := μ) (ℱ := ℱ) (d := d)
  have hWn : ∀ ω, ‖W ω‖ = Real.exp (t ^ 2 * condVarSum d ℱ μ (k + 1) ω / 2) := by
    intro ω
    rw [hW, norm_mul, hZ, norm_martingaleDiffExp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), ← Real.exp_add, condVarSum_add_one]
    congr 1
    ring
  have hWb : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ e := by
    filter_upwards [hc] with ω hω
    rw [hWn, he]
    exact Real.exp_le_exp.2 (by gcongr)
  have hZb : ∀ᵐ ω ∂μ, ‖Z k ω‖ ≤ e := by
    filter_upwards [hc, ae_condVarSum_mono (μ := μ) (ℱ := ℱ) (d := d)] with ω hω hmono
    rw [hZ, norm_martingaleDiffExp, he]
    exact Real.exp_le_exp.2 (by gcongr; exact (hmono (Nat.le_succ k)).trans hω)
  have hvc : ∀ᵐ ω ∂μ, v ω ≤ c := by
    filter_upwards [hc, hV0] with ω hω h0
    rw [condVarSum_add_one] at hω
    linarith [h0 k]
  -- measurability and integrability
  have hZm : StronglyMeasurable[ℱ k] (Z k) :=
    stronglyMeasurable_martingaleDiffExp hd.stronglyMeasurable t k
  have hvm : StronglyMeasurable[ℱ k] v := stronglyMeasurable_condExp
  have hWm : StronglyMeasurable[ℱ k] W :=
    hZm.mul (Complex.continuous_ofReal.comp_stronglyMeasurable
      (Real.continuous_exp.comp_stronglyMeasurable
        ((hvm.measurable.const_mul (t ^ 2)).div_const 2).stronglyMeasurable))
  have hWm' : AEStronglyMeasurable W μ := (hWm.mono (ℱ.le k)).aestronglyMeasurable
  have hZm' : AEStronglyMeasurable (Z k) μ := (hZm.mono (ℱ.le k)).aestronglyMeasurable
  have hd2 := hd.memLp k
  have hdi : Integrable (d k) μ := hd2.integrable one_le_two
  have hd2i : Integrable (fun ω => d k ω ^ 2) μ := hd2.integrable_sq
  have hvi : Integrable v μ := integrable_condExp
  have hdm : AEStronglyMeasurable (d k) μ := hd2.aestronglyMeasurable
  have hRm : AEStronglyMeasurable R μ := by
    have hcont : Continuous fun y : ℝ => cexp ((t * y : ℝ) * I) - 1 - (t * y : ℝ) * I +
        ((t * y : ℝ) : ℂ) ^ 2 / 2 := by fun_prop
    exact hcont.comp_aestronglyMeasurable hdm
  have hRi : Integrable R μ := by
    refine (hd2i.const_mul (4 * t ^ 2)).mono' hRm (ae_of_all _ fun ω => ?_)
    have := norm_cexp_mul_I_sub_taylor_le_four_mul_sq (t * d k ω)
    simp only [hR]
    calc _ ≤ 4 * (t * d k ω) ^ 2 := this
      _ = 4 * t ^ 2 * d k ω ^ 2 := by ring
  have hWR : Integrable (fun ω => W ω * R ω) μ := hRi.bdd_mul hWm' hWb
  have hZi : Integrable (Z k) μ := Integrable.of_bound hZm' e hZb
  have hWi : Integrable W μ := Integrable.of_bound hWm' e hWb
  have hWd : Integrable (fun ω => W ω * (d k ω : ℂ)) μ := hdi.ofReal.bdd_mul hWm' hWb
  have hWd2 : Integrable (fun ω => W ω * ((d k ω ^ 2 : ℝ) : ℂ)) μ :=
    hd2i.ofReal.bdd_mul hWm' hWb
  have hWv : Integrable (fun ω => W ω * (v ω : ℂ)) μ := hvi.ofReal.bdd_mul hWm' hWb
  -- the conditional moments
  have h1 : ∫ ω, W ω * (d k ω : ℂ) ∂μ = 0 := by
    rw [integral_cmul_eq_integral_cmul_condExp k hWm hWb hdi]
    rw [integral_congr_ae (g := fun _ => (0 : ℂ))]
    · simp
    filter_upwards [hd.condExp_eq_zero k] with ω hω
    simp [hω]
  have h2 : ∫ ω, W ω * ((d k ω ^ 2 : ℝ) : ℂ) ∂μ = ∫ ω, W ω * (v ω : ℂ) ∂μ :=
    integral_cmul_eq_integral_cmul_condExp k hWm hWb hd2i
  -- the expansion of `Z_{k+1}`
  have key : ∀ ω, Z (k + 1) ω = W ω * cexp ((t * d k ω : ℝ) * I) := by
    intro ω
    simp only [hZ, hW, martingaleDiffExp, Finset.sum_range_succ, condVarSum_add_one]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  set f2 : Ω → ℂ := fun ω => W ω - ((t ^ 2 / 2 : ℝ) : ℂ) * (W ω * (v ω : ℂ)) with hf2
  have hf2i : Integrable f2 μ := hWi.sub (hWv.const_mul _)
  have hexp : ∀ ω, Z (k + 1) ω = (W ω * R ω + f2 ω + ((t : ℂ) * I) * (W ω * (d k ω : ℂ))) -
      ((t ^ 2 / 2 : ℝ) : ℂ) * (W ω * ((d k ω ^ 2 : ℝ) : ℂ) - W ω * (v ω : ℂ)) := by
    intro ω
    rw [key]
    simp only [hR, hf2]
    push_cast
    ring
  have hint : ∫ ω, Z (k + 1) ω ∂μ = ∫ ω, W ω * R ω ∂μ + ∫ ω, f2 ω ∂μ := by
    simp_rw [hexp]
    have hA1 : Integrable (fun ω => W ω * R ω + f2 ω) μ := hWR.add hf2i
    have hA : Integrable (fun ω => W ω * R ω + f2 ω + ((t : ℂ) * I) * (W ω * (d k ω : ℂ))) μ :=
      hA1.add (hWd.const_mul _)
    have hB : Integrable (fun ω => ((t ^ 2 / 2 : ℝ) : ℂ) *
        (W ω * ((d k ω ^ 2 : ℝ) : ℂ) - W ω * (v ω : ℂ))) μ := (hWd2.sub hWv).const_mul _
    rw [integral_sub hA hB, integral_add hA1 (hWd.const_mul _), integral_add hWR hf2i,
      integral_const_mul, integral_const_mul, integral_sub hWd2 hWv, h1, h2]
    ring
  -- the second term
  have hf2Z : ∀ ω, f2 ω - Z k ω =
      Z k ω * ((Real.exp (t ^ 2 * v ω / 2) * (1 - t ^ 2 * v ω / 2) - 1 : ℝ) : ℂ) := by
    intro ω
    simp only [hf2, hW]
    push_cast
    ring
  have ha2i : Integrable (fun ω => (t ^ 2 * v ω / 2) ^ 2) μ := by
    refine Integrable.of_bound ((((hvm.mono (ℱ.le k)).measurable.const_mul _).div_const
      _).pow_const 2).aestronglyMeasurable ((t ^ 2 * c / 2) ^ 2) ?_
    filter_upwards [hv0, hvc] with ω h0 hc'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have : 0 ≤ t ^ 2 * v ω / 2 := by positivity
    have : t ^ 2 * v ω / 2 ≤ t ^ 2 * c / 2 := by gcongr
    nlinarith
  have hB1 : ‖∫ ω, W ω * R ω ∂μ‖ ≤ e * ∫ ω, ‖R ω‖ ∂μ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hRi.norm.const_mul e) ?_
    filter_upwards [hWb] with ω hω
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  have hB2 : ‖∫ ω, (f2 ω - Z k ω) ∂μ‖ ≤ e * ∫ ω, (t ^ 2 * v ω / 2) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (ha2i.const_mul e) ?_
    filter_upwards [hWb, hv0] with ω hω h0
    rw [hf2Z, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha : 0 ≤ t ^ 2 * v ω / 2 := by positivity
    have hle := abs_exp_mul_one_sub_sub_one_le ha
    have hWω : ‖Z k ω‖ * Real.exp (t ^ 2 * v ω / 2) = ‖W ω‖ := by
      rw [hW, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc ‖Z k ω‖ * |Real.exp (t ^ 2 * v ω / 2) * (1 - t ^ 2 * v ω / 2) - 1|
        ≤ ‖Z k ω‖ * ((t ^ 2 * v ω / 2) ^ 2 * Real.exp (t ^ 2 * v ω / 2)) :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = ‖W ω‖ * (t ^ 2 * v ω / 2) ^ 2 := by rw [← hWω]; ring
      _ ≤ e * (t ^ 2 * v ω / 2) ^ 2 := mul_le_mul_of_nonneg_right hω (sq_nonneg _)
  calc ‖∫ ω, Z (k + 1) ω ∂μ - ∫ ω, Z k ω ∂μ‖
      = ‖∫ ω, W ω * R ω ∂μ + ∫ ω, (f2 ω - Z k ω) ∂μ‖ := by
        rw [hint, integral_sub hf2i hZi]
        ring_nf
    _ ≤ ‖∫ ω, W ω * R ω ∂μ‖ + ‖∫ ω, (f2 ω - Z k ω) ∂μ‖ := norm_add_le _ _
    _ ≤ e * ∫ ω, ‖R ω‖ ∂μ + e * ∫ ω, (t ^ 2 * v ω / 2) ^ 2 ∂μ := add_le_add hB1 hB2
    _ = _ := by ring

end Core

/-! ### The global estimate -/

section Bound

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} {d : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem integrable_condVarSum (K : ℕ) : Integrable (condVarSum d ℱ μ K) μ :=
  integrable_finsetSum _ fun _ _ => integrable_condExp

omit [IsProbabilityMeasure μ] in
theorem integrable_condLindebergSum (δ : ℝ) (K : ℕ) :
    Integrable (condLindebergSum d ℱ μ δ K) μ :=
  integrable_finsetSum _ fun _ _ => integrable_condExp

theorem integral_condVarSum (K : ℕ) :
    ∫ ω, condVarSum d ℱ μ K ω ∂μ = ∑ j ∈ Finset.range K, ∫ ω, d j ω ^ 2 ∂μ := by
  unfold condVarSum
  rw [integral_finsetSum _ fun j _ => integrable_condExp]
  exact Finset.sum_congr rfl fun j _ => integral_condExp (ℱ.le j)

theorem integral_condLindebergSum (δ : ℝ) (K : ℕ) :
    ∫ ω, condLindebergSum d ℱ μ δ K ω ∂μ = ∑ j ∈ Finset.range K,
      ∫ ω, {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2) (d j ω) ∂μ := by
  unfold condLindebergSum
  rw [integral_finsetSum _ fun j _ => integrable_condExp]
  exact Finset.sum_congr rfl fun j _ => integral_condExp (ℱ.le j)

omit [IsProbabilityMeasure μ] in
theorem condExp_indicator_sq_nonneg (δ : ℝ) (j : ℕ) :
    0 ≤ᵐ[μ] μ[fun ω => {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2) (d j ω) | ℱ j] :=
  condExp_nonneg (ae_of_all _ fun _ => indicator_nonneg (fun y _ => sq_nonneg y) _)

omit [IsProbabilityMeasure μ] in
theorem condLindebergSum_nonneg (δ : ℝ) (K : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ condLindebergSum d ℱ μ δ K ω := by
  filter_upwards [ae_all_iff.2 fun j => condExp_indicator_sq_nonneg (μ := μ) (ℱ := ℱ) (d := d)
    δ j] with ω hω
  exact Finset.sum_nonneg fun j _ => hω j

/-- `E[d_j² | ℱ_j] ≤ δ² + E[d_j² 1{|d_j| > δ} | ℱ_j]`. -/
theorem condExp_sq_le_add_condExp_indicator (hd : IsSqIntegrableMartingaleDiff d ℱ μ)
    (δ : ℝ) (j : ℕ) :
    ∀ᵐ ω ∂μ, μ[fun ω' => d j ω' ^ 2 | ℱ j] ω ≤
      δ ^ 2 + μ[fun ω' => {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2) (d j ω') | ℱ j] ω := by
  have hind := integrable_indicator_abs_lt_sq (hd.memLp j) δ
  have hle : (fun ω => d j ω ^ 2) ≤ᵐ[μ]
      ((fun _ => δ ^ 2) + fun ω => {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2) (d j ω)) := by
    refine ae_of_all _ fun ω => ?_
    simp only [Pi.add_apply]
    by_cases h : δ < |d j ω|
    · rw [indicator_of_mem (by exact h)]
      nlinarith [sq_nonneg δ]
    · rw [indicator_of_notMem (by exact h), add_zero]
      push Not at h
      have := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
      linarith
  filter_upwards [condExp_mono (m := ℱ j) (hd.memLp j).integrable_sq
    ((integrable_const _).add hind) hle, condExp_add (integrable_const (δ ^ 2)) hind (ℱ j)]
    with ω h1 h2
  rw [h2, Pi.add_apply, condExp_const (ℱ.le j)] at h1
  exact h1

/-- **The global estimate**: if `V_K = ∑_{j < K} E[d_j² | ℱ_j] ≤ c` almost surely, then for
every `t` and `δ ≥ 0`,
`|E exp(i t S_K + t² V_K / 2) − 1|` is at most
`e^{t² c / 2} ((4|t|³ δ + t⁴ δ² / 4) c + (4 t² + t⁴ c / 4) E L_K(δ))`, with
`S_K = ∑_{j < K} d_j` and `L_K(δ) = ∑_{j < K} E[d_j² 1{|d_j| > δ} | ℱ_j]`. -/
theorem norm_integral_martingaleDiffExp_sub_one_le (hd : IsSqIntegrableMartingaleDiff d ℱ μ)
    (t : ℝ) {c δ : ℝ} (hδ : 0 ≤ δ) (K : ℕ)
    (hc : ∀ᵐ ω ∂μ, condVarSum d ℱ μ K ω ≤ c) :
    ‖∫ ω, martingaleDiffExp d ℱ μ t K ω ∂μ - 1‖ ≤ Real.exp (t ^ 2 * c / 2) *
      ((4 * |t| ^ 3 * δ + t ^ 4 * δ ^ 2 / 4) * c +
        (4 * t ^ 2 + t ^ 4 * c / 4) * ∫ ω, condLindebergSum d ℱ μ δ K ω ∂μ) := by
  set e := Real.exp (t ^ 2 * c / 2) with he
  set Z := martingaleDiffExp d ℱ μ t with hZ
  set L := condLindebergSum d ℱ μ δ K with hL
  set V := condVarSum d ℱ μ K with hV
  set Λ := ∫ ω, L ω ∂μ with hΛ
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hmono := ae_condVarSum_mono (μ := μ) (ℱ := ℱ) (d := d)
  have hV0 := condVarSum_nonneg (μ := μ) (ℱ := ℱ) (d := d)
  have hL0 := condLindebergSum_nonneg (μ := μ) (ℱ := ℱ) (d := d) δ K
  have hLi : Integrable L μ := integrable_condLindebergSum δ K
  have hVi : Integrable V μ := integrable_condVarSum K
  have hck : ∀ k ∈ Finset.range K, ∀ᵐ ω ∂μ, condVarSum d ℱ μ (k + 1) ω ≤ c := by
    intro k hk
    filter_upwards [hc, hmono] with ω h hm
    exact (hm (Finset.mem_range.1 hk)).trans h
  -- telescoping
  have htel : ∫ ω, Z K ω ∂μ - 1 =
      ∑ k ∈ Finset.range K, (∫ ω, Z (k + 1) ω ∂μ - ∫ ω, Z k ω ∂μ) := by
    rw [Finset.sum_range_sub (fun k => ∫ ω, Z k ω ∂μ)]
    simp [hZ, martingaleDiffExp_zero]
  -- the Taylor terms
  have hR : ∀ k ∈ Finset.range K, ∫ ω, ‖cexp ((t * d k ω : ℝ) * I) - 1 - (t * d k ω : ℝ) * I +
      ((t * d k ω : ℝ) : ℂ) ^ 2 / 2‖ ∂μ ≤ 4 * |t| ^ 3 * δ * ∫ ω, d k ω ^ 2 ∂μ +
        4 * t ^ 2 * ∫ ω, {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2) (d k ω) ∂μ := by
    intro k _
    have hi1 := (hd.memLp k).integrable_sq
    have hi2 := integrable_indicator_abs_lt_sq (hd.memLp k) δ
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul _)
      (hi2.const_mul _)]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((hi1.const_mul _).add (hi2.const_mul _))
      (ae_of_all _ fun ω => norm_cexp_mul_I_sub_taylor_le_trunc t hδ (d k ω))
  have hRsum : ∑ k ∈ Finset.range K, ∫ ω, ‖cexp ((t * d k ω : ℝ) * I) - 1 -
      (t * d k ω : ℝ) * I + ((t * d k ω : ℝ) : ℂ) ^ 2 / 2‖ ∂μ ≤
        4 * |t| ^ 3 * δ * c + 4 * t ^ 2 * Λ := by
    refine (Finset.sum_le_sum hR).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← integral_condVarSum,
      hΛ, hL, integral_condLindebergSum]
    have : ∫ ω, condVarSum d ℱ μ K ω ∂μ ≤ c := by
      have := integral_mono_ae hVi (integrable_const c) hc
      simpa using this
    have h3 : 0 ≤ 4 * |t| ^ 3 * δ := by positivity
    nlinarith
  -- the quadratic terms
  have hvL : ∀ k ∈ Finset.range K, ∀ᵐ ω ∂μ,
      0 ≤ μ[fun ω' => d k ω' ^ 2 | ℱ k] ω ∧ μ[fun ω' => d k ω' ^ 2 | ℱ k] ω ≤ c ∧
      μ[fun ω' => d k ω' ^ 2 | ℱ k] ω ≤ δ ^ 2 + L ω := by
    intro k hk
    filter_upwards [condExp_sq_nonneg (μ := μ) (ℱ := ℱ) (d := d) k, hck k hk, hV0,
      condExp_sq_le_add_condExp_indicator hd δ k,
      ae_all_iff.2 fun j => condExp_indicator_sq_nonneg (μ := μ) (ℱ := ℱ) (d := d) δ j]
      with ω h0 hc' hV0' hle hind0
    refine ⟨h0, ?_, ?_⟩
    · rw [condVarSum_add_one] at hc'
      linarith [hV0' k]
    · refine hle.trans ((add_le_add_iff_left _).2 ?_)
      simp only [hL, condLindebergSum]
      exact Finset.single_le_sum (f := fun j => μ[fun ω' => {y : ℝ | δ < |y|}.indicator
        (fun y => y ^ 2) (d j ω') | ℱ j] ω) (fun j _ => hind0 j) hk
  have hδL : Integrable (fun ω => δ ^ 2 + L ω) μ := (integrable_const _).add hLi
  have hA : ∀ k ∈ Finset.range K, ∫ ω, (t ^ 2 * μ[fun ω' => d k ω' ^ 2 | ℱ k] ω / 2) ^ 2 ∂μ ≤
      ∫ ω, t ^ 4 / 4 * (μ[fun ω' => d k ω' ^ 2 | ℱ k] ω * (δ ^ 2 + L ω)) ∂μ := by
    intro k hk
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ?_ ?_
    · refine Integrable.const_mul ?_ _
      refine hδL.bdd_mul integrable_condExp.aestronglyMeasurable (c := c) ?_
      filter_upwards [hvL k hk] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2.1
    · filter_upwards [hvL k hk] with ω h
      have h4 : 0 ≤ t ^ 4 / 4 := by positivity
      have : μ[fun ω' => d k ω' ^ 2 | ℱ k] ω * μ[fun ω' => d k ω' ^ 2 | ℱ k] ω ≤
          μ[fun ω' => d k ω' ^ 2 | ℱ k] ω * (δ ^ 2 + L ω) :=
        mul_le_mul_of_nonneg_left h.2.2 h.1
      calc (t ^ 2 * μ[fun ω' => d k ω' ^ 2 | ℱ k] ω / 2) ^ 2
          = t ^ 4 / 4 * (μ[fun ω' => d k ω' ^ 2 | ℱ k] ω * μ[fun ω' => d k ω' ^ 2 | ℱ k] ω) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this h4
  have hAsum : ∑ k ∈ Finset.range K, ∫ ω, (t ^ 2 * μ[fun ω' => d k ω' ^ 2 | ℱ k] ω / 2) ^ 2 ∂μ ≤
      t ^ 4 / 4 * (c * δ ^ 2 + c * Λ) := by
    refine (Finset.sum_le_sum hA).trans ?_
    have hVδL : Integrable (fun ω => V ω * (δ ^ 2 + L ω)) μ := by
      refine hδL.bdd_mul hVi.aestronglyMeasurable (c := c) ?_
      filter_upwards [hV0, hc] with ω h0 h
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 K)]
      exact h
    have hsum : ∑ k ∈ Finset.range K,
        ∫ ω, t ^ 4 / 4 * (μ[fun ω' => d k ω' ^ 2 | ℱ k] ω * (δ ^ 2 + L ω)) ∂μ =
          ∫ ω, t ^ 4 / 4 * (V ω * (δ ^ 2 + L ω)) ∂μ := by
      rw [← integral_finsetSum]
      · congr 1
        funext ω
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        rfl
      · intro k hk
        refine Integrable.const_mul ?_ _
        refine hδL.bdd_mul integrable_condExp.aestronglyMeasurable (c := c) ?_
        filter_upwards [hvL k hk] with ω h
        rw [Real.norm_eq_abs, abs_of_nonneg h.1]
        exact h.2.1
    rw [hsum, integral_const_mul]
    have : ∫ ω, V ω * (δ ^ 2 + L ω) ∂μ ≤ c * δ ^ 2 + c * Λ := by
      have := integral_mono_ae hVδL (hδL.const_mul c) (by
        filter_upwards [hc, hL0] with ω h h0
        exact mul_le_mul_of_nonneg_right h (by positivity))
      rw [integral_const_mul, integral_add (integrable_const _) hLi] at this
      simpa [mul_add] using this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  calc ‖∫ ω, Z K ω ∂μ - 1‖
      ≤ ∑ k ∈ Finset.range K, ‖∫ ω, Z (k + 1) ω ∂μ - ∫ ω, Z k ω ∂μ‖ := by
        rw [htel]; exact norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range K, e * (∫ ω, ‖cexp ((t * d k ω : ℝ) * I) - 1 - (t * d k ω : ℝ) * I +
        ((t * d k ω : ℝ) : ℂ) ^ 2 / 2‖ ∂μ +
        ∫ ω, (t ^ 2 * μ[fun ω' => d k ω' ^ 2 | ℱ k] ω / 2) ^ 2 ∂μ) :=
        Finset.sum_le_sum fun k hk => norm_integral_martingaleDiffExp_succ_sub_le hd t k (hck k hk)
    _ = e * (∑ k ∈ Finset.range K, ∫ ω, ‖cexp ((t * d k ω : ℝ) * I) - 1 - (t * d k ω : ℝ) * I +
        ((t * d k ω : ℝ) : ℂ) ^ 2 / 2‖ ∂μ + ∑ k ∈ Finset.range K,
        ∫ ω, (t ^ 2 * μ[fun ω' => d k ω' ^ 2 | ℱ k] ω / 2) ^ 2 ∂μ) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ e * ((4 * |t| ^ 3 * δ * c + 4 * t ^ 2 * Λ) + t ^ 4 / 4 * (c * δ ^ 2 + c * Λ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hRsum hAsum) he0
    _ = _ := by ring

end Bound

/-! ### Truncation at the conditional variance -/

section Truncation

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0} {d : ℕ → Ω → ℝ}

/-- Restricting martingale differences to predictable events: if `s j ∈ ℱ j`, then
`1_{s j} d_j` are again square-integrable martingale differences. -/
theorem IsSqIntegrableMartingaleDiff.indicator (hd : IsSqIntegrableMartingaleDiff d ℱ μ)
    {s : ℕ → Set Ω} (hs : ∀ j, MeasurableSet[ℱ j] (s j)) :
    IsSqIntegrableMartingaleDiff (fun j => (s j).indicator (d j)) ℱ μ where
  stronglyMeasurable j := (hd.stronglyMeasurable j).indicator (ℱ.mono (Nat.le_succ j) _ (hs j))
  memLp j := (hd.memLp j).indicator (ℱ.le j _ (hs j)).nullMeasurableSet
  condExp_eq_zero j := by
    filter_upwards [condExp_indicator ((hd.memLp j).integrable one_le_two) (hs j),
      hd.condExp_eq_zero j] with ω h1 h2
    rw [h1]
    by_cases hω : ω ∈ s j
    · rw [indicator_of_mem hω, h2]
    · rw [indicator_of_notMem hω]
      rfl

omit [IsFiniteMeasure μ] in
theorem condExp_sq_indicator_ae_eq (hd : IsSqIntegrableMartingaleDiff d ℱ μ) {s : Set Ω}
    {j : ℕ} (hs : MeasurableSet[ℱ j] s) :
    μ[fun ω => s.indicator (d j) ω ^ 2 | ℱ j] =ᵐ[μ]
      s.indicator (μ[fun ω => d j ω ^ 2 | ℱ j]) := by
  have : (fun ω => s.indicator (d j) ω ^ 2) = s.indicator fun ω => d j ω ^ 2 := by
    funext ω
    by_cases hω : ω ∈ s
    · simp [indicator_of_mem hω]
    · simp [indicator_of_notMem hω]
  rw [this]
  exact condExp_indicator (hd.memLp j).integrable_sq hs

omit [IsFiniteMeasure μ] in
theorem condExp_lindeberg_indicator_ae_eq (hd : IsSqIntegrableMartingaleDiff d ℱ μ) (δ : ℝ)
    {s : Set Ω} {j : ℕ} (hs : MeasurableSet[ℱ j] s) :
    μ[fun ω => {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2) (s.indicator (d j) ω) | ℱ j] =ᵐ[μ]
      s.indicator (μ[fun ω => {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2) (d j ω) | ℱ j]) := by
  have : (fun ω => {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2) (s.indicator (d j) ω)) =
      s.indicator fun ω => {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2) (d j ω) := by
    funext ω
    by_cases hω : ω ∈ s
    · simp [indicator_of_mem hω]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
      by_cases h0 : δ < |(0 : ℝ)|
      · rw [indicator_of_mem (by exact h0)]; simp
      · rw [indicator_of_notMem (by exact h0)]
  rw [this]
  exact condExp_indicator (integrable_indicator_abs_lt_sq (hd.memLp j) δ) hs

/-- The differences truncated at the conditional variance: `d_j 1{V_{j+1} ≤ c}` with
`V_{j+1} = ∑_{i ≤ j} E[d_i² | ℱ_i]`, which is `ℱ_j`-measurable. -/
noncomputable def condVarTruncate (d : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (c : ℝ) (j : ℕ) : Ω → ℝ :=
  {ω | condVarSum d ℱ μ (j + 1) ω ≤ c}.indicator (d j)

omit [IsFiniteMeasure μ] in
theorem measurableSet_condVarSum_le (c : ℝ) (j : ℕ) :
    MeasurableSet[ℱ j] {ω | condVarSum d ℱ μ (j + 1) ω ≤ c} :=
  (stronglyMeasurable_condVarSum j).measurable measurableSet_Iic

theorem IsSqIntegrableMartingaleDiff.condVarTruncate (hd : IsSqIntegrableMartingaleDiff d ℱ μ)
    (c : ℝ) : IsSqIntegrableMartingaleDiff (condVarTruncate d ℱ μ c) ℱ μ :=
  hd.indicator fun j => measurableSet_condVarSum_le c j

omit [IsFiniteMeasure μ] in
/-- The truncated conditional variances are at most `c`, and equal the original ones (as do
the partial sums) where `V_K ≤ c`. -/
theorem condVarSum_condVarTruncate (hd : IsSqIntegrableMartingaleDiff d ℱ μ) {c : ℝ}
    (hc : 0 ≤ c) (K : ℕ) : ∀ᵐ ω ∂μ, condVarSum (condVarTruncate d ℱ μ c) ℱ μ K ω ≤ c ∧
      (condVarSum d ℱ μ K ω ≤ c → condVarSum (condVarTruncate d ℱ μ c) ℱ μ K ω =
        condVarSum d ℱ μ K ω ∧
        ∑ j ∈ Finset.range K, condVarTruncate d ℱ μ c j ω = ∑ j ∈ Finset.range K, d j ω) := by
  filter_upwards [ae_all_iff.2 fun j => condExp_sq_indicator_ae_eq hd
      (measurableSet_condVarSum_le (μ := μ) (d := d) c j),
    ae_all_iff.2 fun j => condExp_sq_nonneg (μ := μ) (ℱ := ℱ) (d := d) j,
    ae_condVarSum_mono (μ := μ) (ℱ := ℱ) (d := d)] with ω h1 h0 hmono
  have heq : condVarSum (condVarTruncate d ℱ μ c) ℱ μ K ω = ∑ j ∈ Finset.range K,
      (if ∑ i ∈ Finset.range (j + 1), μ[fun ω' => d i ω' ^ 2 | ℱ i] ω ≤ c then
        μ[fun ω' => d j ω' ^ 2 | ℱ j] ω else 0) := by
    unfold condVarSum
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun ω' => condVarTruncate d ℱ μ c j ω' ^ 2) =
      fun ω' => {ω | condVarSum d ℱ μ (j + 1) ω ≤ c}.indicator (d j) ω' ^ 2 from rfl, h1 j,
      indicator_apply]
    rfl
  have hsum := sum_ite_sum_le_and_eq (v := fun i => μ[fun ω' => d i ω' ^ 2 | ℱ i] ω)
    (fun i => h0 i) hc K
  refine ⟨heq ▸ hsum.1, fun hK => ⟨heq.trans (hsum.2 hK), ?_⟩⟩
  refine Finset.sum_congr rfl fun j hj => ?_
  have : condVarSum d ℱ μ (j + 1) ω ≤ c := (hmono (Finset.mem_range.1 hj)).trans hK
  exact indicator_of_mem (s := {ω | condVarSum d ℱ μ (j + 1) ω ≤ c}) this (d j)

omit [IsFiniteMeasure μ] in
/-- The truncated conditional Lindeberg sum is nonnegative, at most the original one, and at
most `c`. -/
theorem condLindebergSum_condVarTruncate (hd : IsSqIntegrableMartingaleDiff d ℱ μ) {c : ℝ}
    (hc : 0 ≤ c) (δ : ℝ) (K : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ condLindebergSum (condVarTruncate d ℱ μ c) ℱ μ δ K ω ∧
      condLindebergSum (condVarTruncate d ℱ μ c) ℱ μ δ K ω ≤ condLindebergSum d ℱ μ δ K ω ∧
      condLindebergSum (condVarTruncate d ℱ μ c) ℱ μ δ K ω ≤ c := by
  have hle : ∀ j, ∀ᵐ ω ∂μ,
      μ[fun ω' => {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2) (d j ω') | ℱ j] ω ≤
        μ[fun ω' => d j ω' ^ 2 | ℱ j] ω := fun j =>
    condExp_mono (integrable_indicator_abs_lt_sq (hd.memLp j) δ) (hd.memLp j).integrable_sq
      (ae_of_all _ fun ω => indicator_le_self' (fun y _ => sq_nonneg y) _)
  filter_upwards [ae_all_iff.2 fun j => condExp_lindeberg_indicator_ae_eq hd δ
      (measurableSet_condVarSum_le (μ := μ) (d := d) c j),
    ae_all_iff.2 fun j => condExp_sq_indicator_ae_eq hd
      (measurableSet_condVarSum_le (μ := μ) (d := d) c j),
    ae_all_iff.2 fun j => condExp_indicator_sq_nonneg (μ := μ) (ℱ := ℱ) (d := d) δ j,
    ae_all_iff.2 hle, condVarSum_condVarTruncate hd hc K] with ω hL hV h0 hle' hVc
  have heq : condLindebergSum (condVarTruncate d ℱ μ c) ℱ μ δ K ω = ∑ j ∈ Finset.range K,
      {ω | condVarSum d ℱ μ (j + 1) ω ≤ c}.indicator
        (μ[fun ω' => {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2) (d j ω') | ℱ j]) ω := by
    unfold condLindebergSum
    exact Finset.sum_congr rfl fun j _ => hL j
  have heqV : condVarSum (condVarTruncate d ℱ μ c) ℱ μ K ω = ∑ j ∈ Finset.range K,
      {ω | condVarSum d ℱ μ (j + 1) ω ≤ c}.indicator (μ[fun ω' => d j ω' ^ 2 | ℱ j]) ω := by
    unfold condVarSum
    exact Finset.sum_congr rfl fun j _ => hV j
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hω : ω ∈ {ω | condVarSum d ℱ μ (j + 1) ω ≤ c}
    · rw [indicator_of_mem hω]; exact h0 j
    · rw [indicator_of_notMem hω]
  · rw [heq]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hω : ω ∈ {ω | condVarSum d ℱ μ (j + 1) ω ≤ c}
    · rw [indicator_of_mem hω]
    · rw [indicator_of_notMem hω]; exact h0 j
  · refine le_trans ?_ hVc.1
    rw [heq, heqV]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hω : ω ∈ {ω | condVarSum d ℱ μ (j + 1) ω ≤ c}
    · rw [indicator_of_mem hω, indicator_of_mem hω]; exact hle' j
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]

end Truncation

/-! ### Limits -/

section Measurability

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {d : ℕ → Ω → ℝ}

theorem measurable_condVarSum (K : ℕ) : Measurable (condVarSum d ℱ μ K) :=
  Finset.measurable_sum _ fun j _ => (stronglyMeasurable_condExp.measurable).mono (ℱ.le j) le_rfl

theorem measurable_condLindebergSum (δ : ℝ) (K : ℕ) :
    Measurable (condLindebergSum d ℱ μ δ K) :=
  Finset.measurable_sum _ fun j _ => (stronglyMeasurable_condExp.measurable).mono (ℱ.le j) le_rfl

theorem measurable_sum_range (hd : ∀ j, StronglyMeasurable[ℱ (j + 1)] (d j)) (K : ℕ) :
    Measurable fun ω => ∑ j ∈ Finset.range K, d j ω :=
  Finset.measurable_sum _ fun j _ => ((hd j).measurable).mono (ℱ.le _) le_rfl

theorem martingaleDiffExp_eq_mul (t : ℝ) (k : ℕ) (ω : Ω) :
    martingaleDiffExp d ℱ μ t k ω = cexp (((t * ∑ j ∈ Finset.range k, d j ω : ℝ) : ℂ) * I) *
      (Real.exp (t ^ 2 * condVarSum d ℱ μ k ω / 2) : ℂ) := by
  rw [martingaleDiffExp, Complex.exp_add, Complex.ofReal_exp]

end Measurability

section Limit

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [m : ∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]

/-- Uniformly bounded nonnegative random variables tending to zero in probability have means
tending to zero. -/
theorem tendsto_integral_of_tendsto_measure_lt {X : ∀ n, Ω n → ℝ} (hXm : ∀ n, Measurable (X n))
    {c : ℝ} (h0 : ∀ n, ∀ᵐ ω ∂μ n, 0 ≤ X n ω) (hc : ∀ n, ∀ᵐ ω ∂μ n, X n ω ≤ c)
    (hX : ∀ η > 0, Tendsto (fun n => μ n {ω | η < X n ω}) l (𝓝 0)) :
    Tendsto (fun n => ∫ ω, X n ω ∂μ n) l (𝓝 0) := by
  have hle : ∀ η > 0, ∀ n, ∫ ω, X n ω ∂μ n ≤ η + |c| * (μ n {ω | η < X n ω}).toReal := by
    intro η hη n
    have hs : MeasurableSet {ω | η < X n ω} := measurableSet_lt measurable_const (hXm n)
    have hXi : Integrable (X n) (μ n) := by
      refine Integrable.of_bound (hXm n).aestronglyMeasurable |c| ?_
      filter_upwards [h0 n, hc n] with ω h h'
      rw [Real.norm_eq_abs, abs_of_nonneg h]
      exact h'.trans (le_abs_self c)
    have hind : Integrable ({ω | η < X n ω}.indicator (1 : Ω n → ℝ)) (μ n) :=
      (integrable_const (1 : ℝ)).indicator hs
    have hrhs : Integrable (fun ω => η + |c| * {ω | η < X n ω}.indicator (1 : Ω n → ℝ) ω)
        (μ n) := (integrable_const _).add (hind.const_mul _)
    calc ∫ ω, X n ω ∂μ n
        ≤ ∫ ω, (η + |c| * {ω | η < X n ω}.indicator (1 : Ω n → ℝ) ω) ∂μ n := by
          refine integral_mono_ae hXi hrhs ?_
          filter_upwards [hc n] with ω h
          by_cases hω : η < X n ω
          · rw [indicator_of_mem (by exact hω)]
            simp only [Pi.one_apply, mul_one]
            linarith [le_abs_self c]
          · rw [indicator_of_notMem (by exact hω)]
            push Not at hω
            simp only [mul_zero, add_zero]
            exact hω
      _ = η + |c| * (μ n {ω | η < X n ω}).toReal := by
          rw [integral_add (integrable_const _) (hind.const_mul _), integral_const_mul,
            integral_indicator_one hs]
          simp [measureReal_def]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · exact Eventually.of_forall fun n => ha.trans_le (integral_nonneg_of_ae (h0 n))
  · have hr := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (hX (b / 2) (by linarith))).const_mul |c|
    simp only [ENNReal.toReal_zero, mul_zero] at hr
    filter_upwards [hr.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < b / 2))] with n hn
    have := hle (b / 2) (by linarith) n
    simp only [Function.comp_apply] at hn
    linarith

/-- A limit in probability of nonnegative random variables is nonnegative. -/
theorem nonneg_of_tendsto_measure_abs_sub_lt [l.NeBot] {X : ∀ n, Ω n → ℝ} {σ2 : ℝ}
    (h0 : ∀ n, ∀ᵐ ω ∂μ n, 0 ≤ X n ω)
    (hX : ∀ ε > 0, Tendsto (fun n => μ n {ω | ε < |X n ω - σ2|}) l (𝓝 0)) : 0 ≤ σ2 := by
  by_contra h
  push Not at h
  have hlim := hX (-σ2 / 2) (by linarith)
  have h1 : ∀ n, μ n {ω | -σ2 / 2 < |X n ω - σ2|} = 1 := fun n => by
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = μ n univ := measure_univ.symm
      _ ≤ _ := by
        refine measure_mono_ae ?_
        filter_upwards [h0 n] with ω hω _
        show -σ2 / 2 < |X n ω - σ2|
        rw [abs_of_pos (by linarith)]
        linarith
  simp_rw [h1] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

variable {ℱ : ∀ n, Filtration ℕ (m n)} {d : ∀ n, ℕ → Ω n → ℝ}

/-- **Characteristic functions in the martingale central limit theorem**: for rows `d n` of
square-integrable martingale differences of lengths `K n`, if the conditional variances satisfy
`∑_{j < K n} E[d_{n,j}² | ℱ_{n,j}] → σ²` in probability and the conditional Lindeberg condition
`∑_{j < K n} E[d_{n,j}² 1{|d_{n,j}| > δ} | ℱ_{n,j}] → 0` in probability holds for every `δ > 0`,
then `E exp(i t ∑_{j < K n} d_{n,j}) → exp(−t² σ² / 2)` for every `t`. Any index filter. -/
theorem tendsto_integral_cexp_sum_of_condLindeberg
    (hd : ∀ n, IsSqIntegrableMartingaleDiff (d n) (ℱ n) (μ n)) (K : ι → ℕ) {σ2 : ℝ}
    (hV : ∀ ε > 0, Tendsto (fun n =>
      μ n {ω | ε < |condVarSum (d n) (ℱ n) (μ n) (K n) ω - σ2|}) l (𝓝 0))
    (hL : ∀ δ > 0, ∀ η > 0, Tendsto (fun n =>
      μ n {ω | η < condLindebergSum (d n) (ℱ n) (μ n) δ (K n) ω}) l (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n => ∫ ω, cexp (((t * ∑ j ∈ Finset.range (K n), d n j ω : ℝ) : ℂ) * I) ∂μ n) l
      (𝓝 (cexp (-((t ^ 2 * σ2 / 2 : ℝ) : ℂ)))) := by
  set c := |σ2| + 1 with hc
  have hc0 : 0 ≤ c := by positivity
  have hσc : σ2 + 1 ≤ c := by linarith [le_abs_self σ2]
  set d' := fun n => condVarTruncate (d n) (ℱ n) (μ n) c with hd'def
  have hd' : ∀ n, IsSqIntegrableMartingaleDiff (d' n) (ℱ n) (μ n) :=
    fun n => (hd n).condVarTruncate c
  set V := fun n => condVarSum (d n) (ℱ n) (μ n) (K n) with hVdef
  set V' := fun n => condVarSum (d' n) (ℱ n) (μ n) (K n) with hV'def
  set S := fun n ω => ∑ j ∈ Finset.range (K n), d n j ω with hSdef
  set S' := fun n ω => ∑ j ∈ Finset.range (K n), d' n j ω with hS'def
  set e := Real.exp (t ^ 2 * c / 2) with he
  have hTr := fun n => condVarSum_condVarTruncate (hd n) hc0 (K n)
  have hV'0 : ∀ n, ∀ᵐ ω ∂μ n, 0 ≤ V' n ω := fun n =>
    (condVarSum_nonneg (μ := μ n) (ℱ := ℱ n) (d := d' n)).mono fun ω h => h (K n)
  -- `P(V_n > c) → 0`
  have hbig : Tendsto (fun n => μ n {ω | c < V n ω}) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hV 1 one_pos)
      (fun _ => zero_le) (fun n => measure_mono fun ω hω => ?_)
    simp only [mem_ofPred_eq] at hω ⊢
    rw [lt_abs]
    left
    linarith
  -- step 1: the truncated Lindeberg sums tend to zero in mean
  have hEL : ∀ δ > 0, Tendsto (fun n =>
      ∫ ω, condLindebergSum (d' n) (ℱ n) (μ n) δ (K n) ω ∂μ n) l (𝓝 0) := by
    intro δ hδ
    refine tendsto_integral_of_tendsto_measure_lt (c := c)
      (fun n => measurable_condLindebergSum δ (K n))
      (fun n => (condLindebergSum_condVarTruncate (hd n) hc0 δ (K n)).mono fun ω h => h.1)
      (fun n => (condLindebergSum_condVarTruncate (hd n) hc0 δ (K n)).mono fun ω h => h.2.2)
      fun η hη => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL δ hδ η hη)
      (fun _ => zero_le) (fun n => measure_mono_ae ?_)
    filter_upwards [condLindebergSum_condVarTruncate (hd n) hc0 δ (K n)] with ω h hω
    exact lt_of_lt_of_le hω h.2.1
  -- step 2: `E Z'_n → 1`
  have hZ : Tendsto (fun n => ∫ ω, martingaleDiffExp (d' n) (ℱ n) (μ n) t (K n) ω ∂μ n) l
      (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont : Tendsto (fun δ : ℝ => e * ((4 * |t| ^ 3 * δ + t ^ 4 * δ ^ 2 / 4) * c))
        (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun δ : ℝ => e * ((4 * |t| ^ 3 * δ + t ^ 4 * δ ^ 2 / 4) * c) := by
        fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδ1, hδ0⟩ :=
      ((hcont.eventually (gt_mem_nhds (half_pos hε))).and self_mem_nhdsWithin).exists
    have hδ0' : 0 < δ := hδ0
    have hT := (hEL δ hδ0').const_mul (e * (4 * t ^ 2 + t ^ 4 * c / 4))
    simp only [mul_zero] at hT
    filter_upwards [hT.eventually (gt_mem_nhds (half_pos hε))] with n hn
    rw [dist_eq_norm]
    have hb := norm_integral_martingaleDiffExp_sub_one_le (hd' n) t hδ0'.le (K n)
      ((hTr n).mono fun ω h => h.1)
    calc _ ≤ _ := hb
      _ = e * ((4 * |t| ^ 3 * δ + t ^ 4 * δ ^ 2 / 4) * c) + e * (4 * t ^ 2 + t ^ 4 * c / 4) *
          ∫ ω, condLindebergSum (d' n) (ℱ n) (μ n) δ (K n) ω ∂μ n := by ring
      _ < ε / 2 + ε / 2 := add_lt_add hδ1 hn
      _ = ε := by ring
  -- step 3: replace `exp(t² V'_n / 2)` by `exp(t² σ² / 2)`
  set g : ℝ → ℝ := fun x => Real.exp (t ^ 2 * x / 2) with hg
  have hgc : Continuous g := by fun_prop
  have hgσ : g σ2 ≤ e := Real.exp_le_exp.2 (by gcongr; linarith)
  have hXm : ∀ n, Measurable fun ω => |g σ2 - g (V' n ω)| := fun n =>
    continuous_abs.measurable.comp
      (measurable_const.sub (hgc.measurable.comp (measurable_condVarSum _)))
  have hXb : ∀ n, ∀ᵐ ω ∂μ n, |g σ2 - g (V' n ω)| ≤ e := by
    intro n
    filter_upwards [hTr n, hV'0 n] with ω h h0
    have h1 : g (V' n ω) ≤ e := Real.exp_le_exp.2 (by gcongr; exact h.1)
    have h2 : 0 < g (V' n ω) := Real.exp_pos _
    have h3 : 0 < g σ2 := Real.exp_pos _
    rw [abs_le]
    constructor <;> linarith
  have hXi : ∀ n, Integrable (fun ω => |g σ2 - g (V' n ω)|) (μ n) := fun n =>
    Integrable.of_bound (hXm n).aestronglyMeasurable e (by
      filter_upwards [hXb n] with ω h
      rwa [Real.norm_eq_abs, abs_abs])
  have hX : Tendsto (fun n => ∫ ω, |g σ2 - g (V' n ω)| ∂μ n) l (𝓝 0) := by
    refine tendsto_integral_of_tendsto_measure_lt (c := e) hXm
      (fun n => ae_of_all _ fun _ => abs_nonneg _) hXb fun η hη => ?_
    obtain ⟨ρ, hρ, hρg⟩ := Metric.continuousAt_iff.1 hgc.continuousAt η hη
    have hρ2 : (0 : ℝ) < ρ / 2 := half_pos hρ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hV (ρ / 2) hρ2).add hbig) (fun _ => zero_le) fun n => ?_
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hTr n] with ω h hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_cases hVc : V n ω ≤ c
    · left
      rw [← (h.2 hVc).1]
      by_contra hlt
      push Not at hlt
      have := hρg (x := V' n ω) (by rw [Real.dist_eq]; linarith)
      rw [Real.dist_eq, abs_sub_comm] at this
      linarith
    · right
      push Not at hVc
      exact hVc
  have hexpc : Continuous fun y : ℝ => cexp (((t * y : ℝ) : ℂ) * I) := by fun_prop
  have hbdd : ∀ n, Integrable (fun ω => cexp (((t * S' n ω : ℝ) : ℂ) * I)) (μ n) := fun n =>
    Integrable.of_bound (hexpc.measurable.comp
      (measurable_sum_range (hd' n).stronglyMeasurable (K n))).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
  have hbddS : ∀ n, Integrable (fun ω => cexp (((t * S n ω : ℝ) : ℂ) * I)) (μ n) := fun n =>
    Integrable.of_bound (hexpc.measurable.comp
      (measurable_sum_range (hd n).stronglyMeasurable (K n))).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
  have hZi : ∀ n, Integrable (martingaleDiffExp (d' n) (ℱ n) (μ n) t (K n)) (μ n) := fun n =>
    Integrable.of_bound ((stronglyMeasurable_martingaleDiffExp (hd' n).stronglyMeasurable t
      (K n)).mono ((ℱ n).le _)).aestronglyMeasurable e (by
        filter_upwards [hTr n] with ω h
        rw [norm_martingaleDiffExp]
        exact Real.exp_le_exp.2 (by gcongr; exact h.1))
  have hdiff : Tendsto (fun n => ∫ ω, cexp (((t * S' n ω : ℝ) : ℂ) * I) * (g σ2 : ℂ) ∂μ n -
      ∫ ω, martingaleDiffExp (d' n) (ℱ n) (μ n) t (K n) ω ∂μ n) l (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hX
    rw [← integral_sub ((hbdd n).mul_const _) (hZi n)]
    refine norm_integral_le_of_norm_le (hXi n) (ae_of_all _ fun ω => ?_)
    rw [martingaleDiffExp_eq_mul, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  -- step 4: the truncated sums
  have hgσ1 : g σ2 * Real.exp (-(t ^ 2 * σ2 / 2)) = 1 := by
    show Real.exp (t ^ 2 * σ2 / 2) * Real.exp (-(t ^ 2 * σ2 / 2)) = 1
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hk : ∀ n, ∫ ω, cexp (((t * S' n ω : ℝ) : ℂ) * I) ∂μ n =
      (∫ ω, cexp (((t * S' n ω : ℝ) : ℂ) * I) * (g σ2 : ℂ) ∂μ n) *
        ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ) := by
    intro n
    rw [integral_mul_const, mul_assoc, ← Complex.ofReal_mul, hgσ1, Complex.ofReal_one, mul_one]
  have hS'lim : Tendsto (fun n => ∫ ω, cexp (((t * S' n ω : ℝ) : ℂ) * I) ∂μ n) l
      (𝓝 (cexp (-((t ^ 2 * σ2 / 2 : ℝ) : ℂ)))) := by
    have h1 : Tendsto (fun n => ∫ ω, cexp (((t * S' n ω : ℝ) : ℂ) * I) * (g σ2 : ℂ) ∂μ n) l
        (𝓝 1) := by simpa using hdiff.add hZ
    have htarget : ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ) =
        cexp (-((t ^ 2 * σ2 / 2 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp, Complex.ofReal_neg]
    have h3 := (h1.mul_const ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)).congr
      fun n => (hk n).symm
    rwa [one_mul, htarget] at h3
  -- step 5: the truncation is asymptotically invisible
  have hSdiff : Tendsto (fun n => ∫ ω, cexp (((t * S n ω : ℝ) : ℂ) * I) ∂μ n -
      ∫ ω, cexp (((t * S' n ω : ℝ) : ℂ) * I) ∂μ n) l (𝓝 0) := by
    have h2 : Tendsto (fun n => 2 * (μ n {ω | c < V n ω}).toReal) l (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hbig).const_mul 2
    refine squeeze_zero_norm (fun n => ?_) h2
    have hs : MeasurableSet {ω | c < V n ω} :=
      measurableSet_lt measurable_const (measurable_condVarSum _)
    rw [← integral_sub (hbddS n) (hbdd n)]
    refine (norm_integral_le_of_norm_le (((integrable_const (1 : ℝ)).indicator hs).const_mul 2)
      ?_).trans_eq ?_
    · filter_upwards [hTr n] with ω h
      by_cases hVc : V n ω ≤ c
      · have hnot : ω ∉ {ω | c < V n ω} := by simpa using hVc
        rw [indicator_of_notMem hnot, mul_zero]
        have hS : S' n ω = S n ω := (h.2 hVc).2
        rw [hS, sub_self, norm_zero]
      · have hmem : ω ∈ {ω | c < V n ω} := by simpa using hVc
        rw [indicator_of_mem hmem]
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
        norm_num
    · rw [integral_const_mul]
      have := integral_indicator_one (μ := μ n) hs
      simp only [Pi.one_def] at this ⊢
      rw [this, measureReal_def]
  have := hSdiff.add hS'lim
  simp only [sub_add_cancel, zero_add] at this
  exact this

end Limit

/-! ### Martingales and deterministic transforms -/

section Martingales

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- The increments `M_{j+1} − M_j` of a square-integrable martingale are square-integrable
martingale differences. -/
theorem IsSqIntegrableMartingaleDiff.of_martingale {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hM2 : ∀ k, MemLp (M k) 2 μ) :
    IsSqIntegrableMartingaleDiff (fun j ω => M (j + 1) ω - M j ω) ℱ μ where
  stronglyMeasurable j :=
    (hM.stronglyAdapted (j + 1)).sub ((hM.stronglyAdapted j).mono (ℱ.mono (Nat.le_succ j)))
  memLp j := (hM2 (j + 1)).sub (hM2 j)
  condExp_eq_zero j := by
    filter_upwards [condExp_sub (hM.integrable (j + 1)) (hM.integrable j) (ℱ j),
      hM.condExp_ae_eq (Nat.le_succ j), hM.condExp_ae_eq (le_refl j)] with ω h h1 h2
    change μ[M (j + 1) - M j | ℱ j] ω = 0
    rw [h, Pi.sub_apply, h1, h2, sub_self]

variable {d : ℕ → Ω → ℝ}

/-- Multiplying martingale differences by deterministic coefficients. -/
theorem IsSqIntegrableMartingaleDiff.const_mul (hd : IsSqIntegrableMartingaleDiff d ℱ μ)
    (a : ℕ → ℝ) : IsSqIntegrableMartingaleDiff (fun j ω => a j * d j ω) ℱ μ where
  stronglyMeasurable j := (hd.stronglyMeasurable j).const_mul (a j)
  memLp j := (hd.memLp j).const_mul (a j)
  condExp_eq_zero j := by
    filter_upwards [condExp_smul (μ := μ) (a j) (d j) (ℱ j), hd.condExp_eq_zero j] with ω h1 h2
    change μ[a j • d j | ℱ j] ω = 0
    rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]

theorem condVarSum_const_mul_ae_eq (a : ℕ → ℝ) (K : ℕ) :
    ∀ᵐ ω ∂μ, condVarSum (fun j ω => a j * d j ω) ℱ μ K ω =
      ∑ j ∈ Finset.range K, a j ^ 2 * μ[fun ω' => d j ω' ^ 2 | ℱ j] ω := by
  have h : ∀ j, μ[fun ω' => (a j * d j ω') ^ 2 | ℱ j] =ᵐ[μ]
      fun ω => a j ^ 2 * μ[fun ω' => d j ω' ^ 2 | ℱ j] ω := fun j => by
    have : (fun ω' => (a j * d j ω') ^ 2) = (a j ^ 2) • fun ω' => d j ω' ^ 2 := by
      funext ω'; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this]
    exact condExp_smul _ _ _
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact Finset.sum_congr rfl fun j _ => hω j

/-- `(a y)² 1{|a y| > δ} ≤ A² y² 1{|y| > δ/A}` for `|a| ≤ A`, `A > 0`. -/
theorem indicator_mul_sq_le {a A : ℝ} (hA : 0 < A) (ha : |a| ≤ A) (δ y : ℝ) :
    {z : ℝ | δ < |z|}.indicator (fun z => z ^ 2) (a * y) ≤
      A ^ 2 * {z : ℝ | δ / A < |z|}.indicator (fun z => z ^ 2) y := by
  by_cases h : δ < |a * y|
  · rw [indicator_of_mem (by exact h)]
    have hy : δ / A < |y| := by
      rw [div_lt_iff₀ hA]
      calc δ < |a * y| := h
        _ = |a| * |y| := abs_mul a y
        _ ≤ A * |y| := mul_le_mul_of_nonneg_right ha (abs_nonneg y)
        _ = |y| * A := mul_comm _ _
    rw [indicator_of_mem (by exact hy)]
    have : (a * y) ^ 2 = |a| ^ 2 * y ^ 2 := by rw [sq_abs]; ring
    rw [this]
    gcongr
  · rw [indicator_of_notMem (by exact h)]
    exact mul_nonneg (sq_nonneg A) (indicator_nonneg (fun z _ => sq_nonneg z) _)

theorem condLindebergSum_const_mul_le (hd : IsSqIntegrableMartingaleDiff d ℱ μ) {a : ℕ → ℝ}
    {A : ℝ} (hA : 0 < A) (ha : ∀ j, |a j| ≤ A) (δ : ℝ) (K : ℕ) :
    ∀ᵐ ω ∂μ, condLindebergSum (fun j ω => a j * d j ω) ℱ μ δ K ω ≤
      A ^ 2 * condLindebergSum d ℱ μ (δ / A) K ω := by
  have h : ∀ j, ∀ᵐ ω ∂μ,
      μ[fun ω' => {z : ℝ | δ < |z|}.indicator (fun z => z ^ 2) (a j * d j ω') | ℱ j] ω ≤
        A ^ 2 * μ[fun ω' => {z : ℝ | δ / A < |z|}.indicator (fun z => z ^ 2) (d j ω') | ℱ j] ω :=
    fun j => by
      have hi := integrable_indicator_abs_lt_sq (hd.memLp j) (δ / A)
      filter_upwards [condExp_mono (m := ℱ j) (integrable_indicator_abs_lt_sq
        ((hd.memLp j).const_mul (a j)) δ) (hi.const_mul (A ^ 2))
        (ae_of_all _ fun ω => indicator_mul_sq_le hA (ha j) δ (d j ω)),
        condExp_smul (μ := μ) (A ^ 2) (fun ω' => {z : ℝ | δ / A < |z|}.indicator
          (fun z => z ^ 2) (d j ω')) (ℱ j)] with ω h1 h2
      refine h1.trans_eq ?_
      change μ[(A ^ 2) • fun ω' => {z : ℝ | δ / A < |z|}.indicator (fun z => z ^ 2) (d j ω') |
        ℱ j] ω = _
      rw [h2]
      rfl
  filter_upwards [ae_all_iff.2 h] with ω hω
  unfold condLindebergSum
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hω j

end Martingales

/-! ### Convergence in distribution -/

section Distribution

variable {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)} {d : ∀ n, ℕ → Ω n → ℝ}

/-- **The central limit theorem for martingale difference arrays** (the form of Hall and Heyde
(1980), Corollary 3.1, with a constant limit `η² = σ²` of the conditional variances, for which
the nesting condition (3.21) is not needed): let `d n` be rows of square-integrable martingale
differences for filtrations `ℱ n` on probability spaces `(Ω n, μ n)`, with row lengths `K n`.
If `∑_{j < K n} E[d_{n,j}² | ℱ_{n,j}] → σ²` in probability and the conditional Lindeberg
condition `∑_{j < K n} E[d_{n,j}² 1{|d_{n,j}| > δ} | ℱ_{n,j}] → 0` holds in probability for every
`δ > 0`, then `∑_{j < K n} d_{n,j} ⇝ N(0, σ²)`. The limit `σ²` is automatically nonnegative.

The proof is the library's own: the differences are truncated at the predictable time where the
conditional variance first exceeds `|σ²| + 1`, which changes the sums only on an event of
vanishing probability, and for the truncated rows the process `exp(i t S_k + t² V_k / 2)`
changes in mean by at most a Taylor remainder at each step
(`norm_integral_martingaleDiffExp_sub_one_le`), so that `E exp(i t S_K + t² V_K / 2) → 1`;
Lévy's continuity theorem concludes. -/
theorem tendstoInDistribution_sum_of_condLindeberg
    (hd : ∀ n, IsSqIntegrableMartingaleDiff (d n) (ℱ n) (μ n)) (K : ℕ → ℕ) {σ2 : ℝ}
    (hV : ∀ ε > 0, Tendsto (fun n =>
      μ n {ω | ε < |condVarSum (d n) (ℱ n) (μ n) (K n) ω - σ2|}) atTop (𝓝 0))
    (hL : ∀ δ > 0, ∀ η > 0, Tendsto (fun n =>
      μ n {ω | η < condLindebergSum (d n) (ℱ n) (μ n) δ (K n) ω}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ j ∈ Finset.range (K n), d n j ω) atTop id μ
      (gaussianReal 0 σ2.toNNReal) := by
  have hσ : 0 ≤ σ2 := nonneg_of_tendsto_measure_abs_sub_lt
    (fun n => (condVarSum_nonneg (μ := μ n) (ℱ := ℱ n) (d := d n)).mono fun ω h => h (K n)) hV
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => (measurable_sum_range (hd n).stronglyMeasurable (K n)).aemeasurable)
    aemeasurable_id fun t => ?_
  rw [Measure.map_id, charFun_gaussianReal]
  have h := tendsto_integral_cexp_sum_of_condLindeberg hd K hV hL t
  have heq : ∀ n, charFun ((μ n).map fun ω => ∑ j ∈ Finset.range (K n), d n j ω) t =
      ∫ ω, cexp (((t * ∑ j ∈ Finset.range (K n), d n j ω : ℝ) : ℂ) * I) ∂μ n := by
    intro n
    rw [charFun_apply, integral_map
      (measurable_sum_range (hd n).stronglyMeasurable (K n)).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [RCLike.inner_apply, conj_trivial]
  simp_rw [heq]
  convert h using 2
  rw [Real.coe_toNNReal _ hσ]
  push_cast
  congr 1
  ring

end Distribution

end EmpiricalProcess
