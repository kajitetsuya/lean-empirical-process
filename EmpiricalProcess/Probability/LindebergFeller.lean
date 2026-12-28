/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.LevyConvergence
import EmpiricalProcess.Weak.Basic
import EmpiricalProcess.Weak.MarginalLimit

/-!
# The Lindeberg–Feller central limit theorem

The book (van der Vaart and Wellner, 2023) does not state the Lindeberg–Feller theorem; it is
invoked without a locator: "For marginal convergence, we can apply the Lindeberg central limit
theorem" (§2.8, p. 264, before Lemma 2.8.7, with condition (2.8.6)); "According to the Lindeberg
central limit theorem" (proof of Lemma 2.9.5, p. 270); "The Lindeberg condition for norms
implies the Lindeberg condition for marginals" (proof of Theorem 2.11.1, p. 297); and
"the Lindeberg-Feller central limit theorem" (§3.11.2, p. 556). Appendix A.5 (pp. 626–627)
contains only Propositions A.5.1–A.5.3, none of which is this theorem. Theorems 2.11.1, 2.11.9
and 2.11.11 (pp. 297, 301, 303) conclude weak convergence "provided [the sequence] converges
marginally"; the library states them with marginal convergence as a hypothesis.

## Main results

* `tendsto_prod_integral_cexp_of_lindeberg`: the analytic core, for real triangular arrays
  (no independence, any index filter): `∏ᵢ E e^{iZ_{ni}} → e^{−v/2}`.
* `tendstoInDistribution_sum_of_lindeberg`: **the Lindeberg–Feller CLT** in a finite-dimensional
  real inner product space, with the Lindeberg condition only for the projections `⟪Y_{ni}, t⟫`
  and an arbitrary limit law with characteristic function `e^{−q(t)/2}`.
* `tendstoInDistribution_sum_of_lindeberg_norm`: the same under the Lindeberg condition on norms.
* `tendstoInDistribution_sum_multivariateGaussian_of_lindeberg`: `∑ᵢ Y_{ni} ⇝ N(0, S)` in
  `EuclideanSpace ℝ ι` when `∑ᵢ E Y_{ni} Y_{ni}ᵀ → S` (positive semidefiniteness of `S` is
  derived, not assumed).
* `tendstoInDistribution_sum_gaussianReal_of_lindeberg`: the real line, limit `N(0, v)`.
* `tendstoInDistribution_inv_sqrt_mul_sum_of_lindeberg`: non-vacuity, the classical i.i.d.
  CLT `n^{-1/2} ∑_{i<n} Xᵢ ⇝ N(0, E X₀²)` as a special case.
* `weakConv_coordVec_multivariateGaussian_of_lindeberg`: marginal convergence in the §2.11
  product-space setting, in the form of the hypothesis `hmarg` of `exists_weakConv_of_lipschitz`
  (`Donsker/IndependentProcesses.lean`);
  `weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope` under the book's Lindeberg
  condition on the uncentred processes. The combination with Example 2.11.13 is
  `exists_weakConv_of_lipschitz_of_lindeberg` in that file.

## Method and conventions (the library's own)

The univariate step compares `E e^{iZ}` with `1 − E Z²/2` through the pointwise bound
`|e^{ix} − 1 − ix + x²/2| ≤ ε x² + 4 x² 1{|x| > ε}` (`0 ≤ ε ≤ 1`; the constant `4` is the
library's own, the textbook bound is `min(|x|³/6, x²)`), and then compares products through
`‖∏ aᵢ − ∏ bᵢ‖ ≤ ∑ ‖aᵢ − bᵢ‖`. The multivariate step does not pass through Cramér–Wold: the
characteristic function of the sum at `t` is the product of `E e^{i⟪Y_{ni}, t⟫}`, to which the
univariate step applies directly, and Lévy's continuity theorem (Mathlib,
`TendstoInDistribution.of_tendsto_charFun`) concludes. Rows are indexed by finite types
`κ n`, so arrays of any shape (`Fin (m n)`, finsets as subtypes) are covered. Lindeberg
conditions are written with `Set.indicator`, e.g. `{y | ε < |y|}.indicator (· ^ 2) Z`, which is
`Z² 1{|Z| > ε}`. Centring is assumed (`E Y_{ni} = 0`), and in the matrix form the covariance
hypothesis is on `∑ᵢ E Y_{ni} Y_{ni}ᵀ`, which is the sum of covariance matrices.

## Related results

The **Feller converse** (necessity of the Lindeberg condition under uniform asymptotic
negligibility) is proved in `Probability/FellerConverse.lean`
(`tendsto_lindeberg_of_tendsto_prod_integral_cexp`).

## Not formalized

* Outer expectations: the book's §2.11 Lindeberg condition is on `E*‖Z_{ni}‖²_𝓕 1{…}`; here it is
  stated for a measurable square-integrable envelope `G_{ni} ≥ |Z_{ni}(·, t)|` (e.g. a measurable
  cover), and the centered envelope `G_{ni} + E G_{ni}` is derived
  (`tendsto_sum_lindeberg_add_integral`).
* All hypotheses are required for every `n`; versions with `∀ᶠ n` are not stated.
* Condition (2.8.6) of §2.8 and the setting of Lemma 2.9.5 are not connected to this file
  (Lemma 2.9.5 is proved separately in the library by a direct product comparison).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Deterministic estimates -/

section Deterministic

/-- `‖∏ aᵢ − ∏ bᵢ‖ ≤ ∑ ‖aᵢ − bᵢ‖` for elements of norm at most one of a normed commutative
ring. -/
theorem norm_prod_sub_prod_le_sum_of_norm_le_one {R ι : Type*} [NormedCommRing R]
    [NormOneClass R] (s : Finset ι) {a b : ι → R}
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have ha' := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hpb : ‖∏ i ∈ s, b i‖ ≤ 1 :=
      (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hb')
    have hdecomp : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [hdecomp]
    calc _ ≤ ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ + ‖(a j - b j) * ∏ i ∈ s, b i‖ :=
          norm_add_le _ _
      _ ≤ ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ + ‖a j - b j‖ * ‖∏ i ∈ s, b i‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * ∑ i ∈ s, ‖a i - b i‖ + ‖a j - b j‖ * 1 := by
          gcongr
          · exact ha j (Finset.mem_insert_self j s)
          · exact ih ha' hb'
      _ = _ := by ring

/-- Third-order Taylor bound for `x ↦ e^{ix}` on `[-1, 1]`:
`|e^{ix} − 1 − ix + x²/2| ≤ |x|³`. -/
theorem norm_cexp_mul_I_sub_taylor_le_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    ‖exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ ≤ |x| ^ 3 := by
  have hn : ‖(x : ℂ) * I‖ = |x| := by simp
  have h := Complex.exp_bound (x := (x : ℂ) * I) (by rw [hn]; exact hx) (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, ((x : ℂ) * I) ^ m / (m.factorial : ℂ) =
      1 + x * I - (x : ℂ) ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    simp only [Nat.factorial, Nat.succ_eq_add_one]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [hsum, hn] at h
  have heq : exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2 =
      exp (x * I) - (1 + x * I - (x : ℂ) ^ 2 / 2) := by ring
  rw [heq]
  refine h.trans ?_
  have h3 : (0 : ℝ) ≤ |x| ^ 3 := by positivity
  norm_num
  nlinarith

/-- Uniform second-order bound: `|e^{ix} − 1 − ix + x²/2| ≤ 4 x²` for every real `x`. -/
theorem norm_cexp_mul_I_sub_taylor_le_four_mul_sq (x : ℝ) :
    ‖exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ ≤ 4 * x ^ 2 := by
  rcases le_or_gt |x| 1 with hx | hx
  · refine (norm_cexp_mul_I_sub_taylor_le_of_abs_le_one hx).trans ?_
    have h0 : 0 ≤ |x| := abs_nonneg x
    have : |x| ^ 3 ≤ |x| ^ 2 := by nlinarith [sq_nonneg |x|]
    rw [sq_abs] at this
    nlinarith [sq_nonneg x]
  · have hx2 : 1 < x ^ 2 := by
      rw [← sq_abs]; nlinarith
    calc ‖exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖
        ≤ ‖exp (x * I)‖ + ‖(1 : ℂ)‖ + ‖(x : ℂ) * I‖ + ‖(x : ℂ) ^ 2 / 2‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ = 1 + 1 + |x| + x ^ 2 / 2 := by
          rw [Complex.norm_exp_ofReal_mul_I]
          simp [norm_pow]
      _ ≤ 4 * x ^ 2 := by
          have : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
          linarith

/-- The pointwise Lindeberg bound: for `0 ≤ ε ≤ 1`,
`|e^{ix} − 1 − ix + x²/2| ≤ ε x² + 4 x² 1{|x| > ε}`. -/
theorem norm_cexp_mul_I_sub_taylor_le_lindeberg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : ℝ) :
    ‖exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ ≤
      ε * x ^ 2 + 4 * {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) x := by
  by_cases hx : ε < |x|
  · rw [indicator_of_mem (by exact hx)]
    have := norm_cexp_mul_I_sub_taylor_le_four_mul_sq x
    nlinarith [sq_nonneg x]
  · rw [indicator_of_notMem (by exact hx)]
    push Not at hx
    refine (norm_cexp_mul_I_sub_taylor_le_of_abs_le_one (hx.trans hε1)).trans ?_
    have h0 : 0 ≤ |x| := abs_nonneg x
    have : |x| ^ 3 ≤ ε * |x| ^ 2 := by
      have : |x| ^ 3 = |x| * |x| ^ 2 := by ring
      rw [this]; gcongr
    rw [sq_abs] at this
    linarith

end Deterministic

/-! ### One-dimensional estimates -/

section OneDim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The Lindeberg function `y ↦ y² 1{|y| > ε}` is measurable. -/
theorem measurable_indicator_abs_lt_sq (ε : ℝ) :
    Measurable ({y : ℝ | ε < |y|}.indicator fun y => y ^ 2) :=
  (measurable_id.pow_const 2).indicator
    (measurableSet_lt measurable_const continuous_abs.measurable)

omit [IsProbabilityMeasure P] in
/-- `Z² 1{|Z| > ε}` is integrable when `E Z² < ∞`. -/
theorem integrable_indicator_abs_lt_sq {Z : Ω → ℝ} (h2 : MemLp Z 2 P) (ε : ℝ) :
    Integrable (fun ω => {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (Z ω)) P := by
  refine h2.integrable_sq.mono ((measurable_indicator_abs_lt_sq ε).comp_aemeasurable
    h2.aestronglyMeasurable.aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (indicator_nonneg (fun y _ => sq_nonneg y) _), abs_of_nonneg (sq_nonneg _)]
  exact indicator_le_self' (fun y _ => sq_nonneg y) _

/-- The one-sided Lindeberg function `x ↦ x² 1{x > a}` (applied to norms) is measurable. -/
theorem measurable_indicator_lt_sq (a : ℝ) :
    Measurable ({x : ℝ | a < x}.indicator fun x => x ^ 2) :=
  (measurable_id.pow_const 2).indicator (measurableSet_lt measurable_const measurable_id)

omit [IsProbabilityMeasure P] in
/-- `f² 1{f > a}` is integrable when `E f² < ∞`. -/
theorem integrable_indicator_lt_sq {f : Ω → ℝ} (h2 : MemLp f 2 P) (a : ℝ) :
    Integrable (fun ω => {x : ℝ | a < x}.indicator (fun x => x ^ 2) (f ω)) P := by
  refine h2.integrable_sq.mono ((measurable_indicator_lt_sq a).comp_aemeasurable
    h2.aestronglyMeasurable.aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (indicator_nonneg (fun y _ => sq_nonneg y) _), abs_of_nonneg (sq_nonneg _)]
  exact indicator_le_self' (fun y _ => sq_nonneg y) _

/-- `e^{iZ}` is integrable for every a.e.-strongly measurable real `Z`. -/
theorem integrable_cexp_mul_I {Z : Ω → ℝ} (hZ : AEStronglyMeasurable Z P) :
    Integrable (fun ω => exp (Z ω * I)) P := by
  refine (integrable_const (1 : ℂ)).mono ?_ (ae_of_all _ fun ω => ?_)
  · exact (by fun_prop : Continuous fun x : ℝ => exp (x * I)).comp_aestronglyMeasurable hZ
  · simp [Complex.norm_exp_ofReal_mul_I]

/-- `|E e^{iZ}| ≤ 1`. -/
theorem norm_integral_cexp_mul_I_le_one {Z : Ω → ℝ} :
    ‖∫ ω, exp (Z ω * I) ∂P‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1)
    (ae_of_all _ fun ω => by simp [Complex.norm_exp_ofReal_mul_I])).trans ?_
  simp

private lemma lindeberg_integral_remainder {Z : Ω → ℝ} (h2 : MemLp Z 2 P)
    (h0 : ∫ ω, Z ω ∂P = 0) :
    ∫ ω, exp (Z ω * I) ∂P - (1 - ((∫ ω, Z ω ^ 2 ∂P : ℝ) : ℂ) / 2) =
      ∫ ω, (exp (Z ω * I) - 1 - Z ω * I + (Z ω : ℂ) ^ 2 / 2) ∂P := by
  have hZ1 := h2.integrable one_le_two
  have hZ2 : Integrable (fun ω => Z ω ^ 2) P := h2.integrable_sq
  have hexp := integrable_cexp_mul_I h2.aestronglyMeasurable
  have hZI : Integrable (fun ω => (Z ω : ℂ) * I) P := (hZ1.ofReal (𝕜 := ℂ)).mul_const I
  have hZ2c : Integrable (fun ω => (Z ω : ℂ) ^ 2 / 2) P := by
    have : (fun ω => (Z ω : ℂ) ^ 2 / 2) = fun ω => ((Z ω ^ 2 : ℝ) : ℂ) / 2 := by
      funext ω; push_cast; ring
    rw [this]; exact (hZ2.ofReal (𝕜 := ℂ)).div_const (2 : ℂ)
  rw [integral_add (f := fun ω => exp (Z ω * I) - 1 - Z ω * I)
      (g := fun ω => (Z ω : ℂ) ^ 2 / 2) ((hexp.sub (integrable_const 1)).sub hZI) hZ2c,
    integral_sub (f := fun ω => exp (Z ω * I) - 1) (g := fun ω => (Z ω : ℂ) * I)
      (hexp.sub (integrable_const 1)) hZI,
    integral_sub (f := fun ω => exp (Z ω * I)) (g := fun _ => (1 : ℂ)) hexp
      (integrable_const 1), integral_mul_const, integral_div]
  have h1 : ∫ ω, (Z ω : ℂ) ∂P = 0 := by rw [integral_complex_ofReal, h0]; simp
  have h3 : ∫ ω, (Z ω : ℂ) ^ 2 ∂P = ((∫ ω, Z ω ^ 2 ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; push_cast; rfl
  rw [h1, h3]
  simp
  ring

/-- **The Lindeberg estimate for one summand**: for a centered `Z` with `E Z² < ∞` and
`0 ≤ ε ≤ 1`, `|E e^{iZ} − (1 − E Z²/2)| ≤ ε E Z² + 4 E Z² 1{|Z| > ε}`. -/
theorem norm_integral_cexp_sub_one_add_le_lindeberg {Z : Ω → ℝ} (h2 : MemLp Z 2 P)
    (h0 : ∫ ω, Z ω ∂P = 0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖∫ ω, exp (Z ω * I) ∂P - (1 - ((∫ ω, Z ω ^ 2 ∂P : ℝ) : ℂ) / 2)‖ ≤
      ε * ∫ ω, Z ω ^ 2 ∂P +
        4 * ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (Z ω) ∂P := by
  have hZm : AEStronglyMeasurable Z P := h2.aestronglyMeasurable
  have hZ2 : Integrable (fun ω => Z ω ^ 2) P := h2.integrable_sq
  have hexp := integrable_cexp_mul_I hZm
  have hind := integrable_indicator_abs_lt_sq h2 ε
  rw [lindeberg_integral_remainder h2 h0]
  have hbd : Integrable (fun ω => ε * Z ω ^ 2 +
      4 * {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (Z ω)) P :=
    (hZ2.const_mul ε).add (hind.const_mul 4)
  refine (norm_integral_le_of_norm_le hbd
    (ae_of_all _ fun ω => norm_cexp_mul_I_sub_taylor_le_lindeberg hε0 hε1 (Z ω))).trans_eq ?_
  rw [integral_add (hZ2.const_mul ε) (hind.const_mul 4), integral_const_mul, integral_const_mul]

/-- `E Z² ≤ ε² + E Z² 1{|Z| > ε}`. -/
theorem integral_sq_le_sq_add_lindeberg {Z : Ω → ℝ} (h2 : MemLp Z 2 P) (ε : ℝ) :
    ∫ ω, Z ω ^ 2 ∂P ≤
      ε ^ 2 + ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (Z ω) ∂P := by
  have hind := integrable_indicator_abs_lt_sq h2 ε
  calc ∫ ω, Z ω ^ 2 ∂P ≤ ∫ ω, (ε ^ 2 + {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (Z ω)) ∂P := by
        refine integral_mono h2.integrable_sq ((integrable_const _).add hind) fun ω => ?_
        by_cases hx : ε < |Z ω|
        · rw [indicator_of_mem (by exact hx)]; nlinarith [sq_nonneg ε]
        · rw [indicator_of_notMem (by exact hx)]
          push Not at hx
          have : |Z ω| ^ 2 ≤ ε ^ 2 := by
            have := abs_nonneg (Z ω)
            nlinarith
          rw [sq_abs] at this; linarith
    _ = _ := by rw [integral_add (integrable_const _) hind]; simp

end OneDim

/-! ### The Lindeberg–Feller theorem for real triangular arrays -/

section RealArray

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {κ : ι → Type*}
  [∀ n, Fintype (κ n)]

/-- **Lindeberg's product limit** (the analytic core of the Lindeberg–Feller theorem): for a
triangular array of centered real variables `Z n i` with `E Z² < ∞`, if
`∑ᵢ E Z_{ni}² → v` and the Lindeberg condition `∑ᵢ E Z_{ni}² 1{|Z_{ni}| > ε} → 0` holds for
every `ε > 0`, then `∏ᵢ E e^{i Z_{ni}} → e^{−v/2}`. No independence is needed for this
statement, and the index filter `l` is arbitrary. -/
theorem tendsto_prod_integral_cexp_of_lindeberg {Z : ∀ n, κ n → Ω n → ℝ}
    (h2 : ∀ n i, MemLp (Z n i) 2 (P n)) (h0 : ∀ n i, ∫ ω, Z n i ω ∂P n = 0) {v : ℝ}
    (hv : Tendsto (fun n => ∑ i, ∫ ω, Z n i ω ^ 2 ∂P n) l (𝓝 v))
    (hL : ∀ ε > 0, Tendsto (fun n => ∑ i,
      ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (Z n i ω) ∂P n) l (𝓝 0)) :
    Tendsto (fun n => ∏ i, ∫ ω, exp (Z n i ω * I) ∂P n) l (𝓝 (exp (-(v : ℂ) / 2))) := by
  set σ : ∀ n, κ n → ℝ := fun n i => ∫ ω, Z n i ω ^ 2 ∂P n with hσ
  set L : ℝ → ∀ n, κ n → ℝ := fun ε n i =>
    ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (Z n i ω) ∂P n with hLdef
  have hσ0 : ∀ n i, 0 ≤ σ n i := fun n i => integral_nonneg fun ω => sq_nonneg _
  have hL0 : ∀ ε n i, 0 ≤ L ε n i := fun ε n i =>
    integral_nonneg fun ω => indicator_nonneg (fun y _ => sq_nonneg y) _
  set c : ∀ n, κ n → ℂ := fun n i => ((Real.exp (-(σ n i) / 2) : ℝ) : ℂ) with hc
  have hE : Tendsto (fun n => ∏ i, c n i) l (𝓝 (exp (-(v : ℂ) / 2))) := by
    have heq : ∀ n, ∏ i, c n i = ((Real.exp (-(∑ i, σ n i) / 2) : ℝ) : ℂ) := by
      intro n
      rw [hc, ← ofReal_prod, ← Real.exp_sum]
      congr 2
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
    simp_rw [heq]
    have hlim : exp (-(v : ℂ) / 2) = ((Real.exp (-v / 2) : ℝ) : ℂ) := by
      rw [ofReal_exp]; push_cast; ring_nf
    rw [hlim]
    refine (continuous_ofReal.tendsto _).comp ?_
    exact (Real.continuous_exp.tendsto _).comp (hv.neg.div_const 2)
  have hD : Tendsto (fun n => ∏ i, ∫ ω, exp (Z n i ω * I) ∂P n - ∏ i, c n i) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    set C := |v| + 1 with hC
    have hC0 : 0 < C := by positivity
    set ε := min 1 (δ / (2 * (2 * C + 4))) with hεdef
    have hε0 : 0 < ε := lt_min one_pos (by positivity)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hεδ : ε * (2 * C + 4) ≤ δ / 2 := by
      have : ε ≤ δ / (2 * (2 * C + 4)) := min_le_right _ _
      calc ε * (2 * C + 4) ≤ δ / (2 * (2 * C + 4)) * (2 * C + 4) := by gcongr
        _ = δ / 2 := by field_simp
    have hb : ∀ᶠ n in l, ∑ i, σ n i < C :=
      hv.eventually (gt_mem_nhds (by linarith [le_abs_self v]))
    have hl : ∀ᶠ n in l, ∑ i, L ε n i < ε := (hL ε hε0).eventually (gt_mem_nhds hε0)
    filter_upwards [hb, hl] with n hbn hln
    rw [dist_zero_right]
    have hterm : ∀ i, ‖∫ ω, exp (Z n i ω * I) ∂P n - c n i‖ ≤
        2 * ε * σ n i + 4 * L ε n i := by
      intro i
      have hA := norm_integral_cexp_sub_one_add_le_lindeberg (h2 n i) (h0 n i) hε0.le hε1
      have hLi : L ε n i ≤ ∑ j, L ε n j :=
        Finset.single_le_sum (fun j _ => hL0 ε n j) (Finset.mem_univ i)
      have hσi : σ n i ≤ ε ^ 2 + L ε n i := integral_sq_le_sq_add_lindeberg (h2 n i) ε
      have hεsq : ε ^ 2 ≤ ε := by nlinarith
      have hx : σ n i / 2 ≤ ε := by linarith
      have hB : ‖(1 - ((σ n i : ℝ) : ℂ) / 2) - c n i‖ ≤ ε * σ n i := by
        have heq : (1 - ((σ n i : ℝ) : ℂ) / 2) - c n i =
            -(((Real.exp (-(σ n i) / 2) - 1 - (-(σ n i) / 2) : ℝ)) : ℂ) := by
          rw [hc]; push_cast; ring
        rw [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        have hab : |-(σ n i) / 2| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hσ0 n i]
        refine (Real.abs_exp_sub_one_sub_id_le hab).trans ?_
        have := hσ0 n i
        nlinarith
      calc ‖∫ ω, exp (Z n i ω * I) ∂P n - c n i‖
          ≤ ‖∫ ω, exp (Z n i ω * I) ∂P n - (1 - ((σ n i : ℝ) : ℂ) / 2)‖ +
            ‖(1 - ((σ n i : ℝ) : ℂ) / 2) - c n i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (ε * σ n i + 4 * L ε n i) + ε * σ n i := add_le_add hA hB
        _ = 2 * ε * σ n i + 4 * L ε n i := by ring
    have hcn : ∀ i, ‖c n i‖ ≤ 1 := fun i => by
      rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by linarith [hσ0 n i])
    calc ‖∏ i, ∫ ω, exp (Z n i ω * I) ∂P n - ∏ i, c n i‖
        ≤ ∑ i, ‖∫ ω, exp (Z n i ω * I) ∂P n - c n i‖ :=
          norm_prod_sub_prod_le_sum_of_norm_le_one _
            (fun i _ => norm_integral_cexp_mul_I_le_one) fun i _ => hcn i
      _ ≤ ∑ i, (2 * ε * σ n i + 4 * L ε n i) := Finset.sum_le_sum fun i _ => hterm i
      _ = 2 * ε * ∑ i, σ n i + 4 * ∑ i, L ε n i := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * ε * C + 4 * ε := by gcongr
      _ = ε * (2 * C + 4) := by ring
      _ < δ := by linarith
  have := hD.add hE
  simp only [sub_add_cancel, zero_add] at this
  exact this

end RealArray

/-! ### Vector-valued arrays -/

section Vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- **Characteristic functions in the Lindeberg–Feller theorem** (projection form): for rows of
independent `E`-valued vectors `Y n i` whose projections `⟪Y n i, t⟫` are centered, square
integrable, have `∑ᵢ E⟪Y_{ni}, t⟫² → q` and satisfy the one-dimensional Lindeberg condition,
the characteristic function of `∑ᵢ Y_{ni}` at `t` converges to `e^{−q/2}`. -/
theorem tendsto_charFun_sum_of_lindeberg {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {κ : ι → Type*} [∀ n, Fintype (κ n)] {Y : ∀ n, κ n → Ω n → E}
    (hind : ∀ n, iIndepFun (Y n) (P n))
    (hm : ∀ n i, AEMeasurable (Y n i) (P n)) {t : E}
    (h2 : ∀ n i, MemLp (fun ω => ⟪Y n i ω, t⟫) 2 (P n))
    (h0 : ∀ n i, ∫ ω, ⟪Y n i ω, t⟫ ∂P n = 0) {q : ℝ}
    (hq : Tendsto (fun n => ∑ i, ∫ ω, ⟪Y n i ω, t⟫ ^ 2 ∂P n) l (𝓝 q))
    (hL : ∀ ε > 0, Tendsto (fun n => ∑ i,
      ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) ⟪Y n i ω, t⟫ ∂P n) l (𝓝 0)) :
    Tendsto (fun n => charFun ((P n).map fun ω => ∑ i, Y n i ω) t) l
      (𝓝 (exp (-(q : ℂ) / 2))) := by
  have heq : ∀ n, charFun ((P n).map fun ω => ∑ i, Y n i ω) t =
      ∏ i, ∫ ω, exp (⟪Y n i ω, t⟫ * I) ∂P n := by
    intro n
    rw [(hind n).charFun_map_fun_sum_eq_prod (hm n), Finset.prod_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [charFun_apply, integral_map (hm n i) (by fun_prop)]
  simp_rw [heq]
  exact tendsto_prod_integral_cexp_of_lindeberg (Z := fun n i ω => ⟪Y n i ω, t⟫) h2 h0 hq hL

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
  {Y : ∀ n, κ n → Ω n → E}

omit [CompleteSpace E] in
/-- **The Lindeberg–Feller central limit theorem** (projection form, general finite-dimensional
inner product space `E`): for each `n`, let `Y n i` (`i ∈ κ n`, a finite type) be independent
`E`-valued random vectors on `(Ω n, P n)`. Suppose that for every direction `t`, the
projections `⟪Y_{ni}, t⟫` are centered and square integrable, `∑ᵢ E⟪Y_{ni}, t⟫² → q(t)`, and
`∑ᵢ E⟪Y_{ni}, t⟫² 1{|⟪Y_{ni}, t⟫| > ε} → 0` for every `ε > 0`. Then `∑ᵢ Y_{ni}` converges in
distribution to every probability measure `ν` with characteristic function `e^{−q(t)/2}`
(the centered Gaussian law with quadratic form `q`). The Lindeberg condition is required only
for the projections, which is weaker than the condition on norms
(`tendstoInDistribution_sum_of_lindeberg_norm`). -/
theorem tendstoInDistribution_sum_of_lindeberg [FiniteDimensional ℝ E]
    (hind : ∀ n, iIndepFun (Y n) (P n))
    (hm : ∀ n i, AEMeasurable (Y n i) (P n))
    (h2 : ∀ n i t, MemLp (fun ω => ⟪Y n i ω, t⟫) 2 (P n))
    (h0 : ∀ n i t, ∫ ω, ⟪Y n i ω, t⟫ ∂P n = 0) {q : E → ℝ}
    (hq : ∀ t, Tendsto (fun n => ∑ i, ∫ ω, ⟪Y n i ω, t⟫ ^ 2 ∂P n) atTop (𝓝 (q t)))
    (hL : ∀ t, ∀ ε > 0, Tendsto (fun n => ∑ i,
      ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) ⟪Y n i ω, t⟫ ∂P n) atTop (𝓝 0))
    {ν : Measure E} [IsProbabilityMeasure ν] (hν : ∀ t, charFun ν t = exp (-(q t : ℂ) / 2)) :
    TendstoInDistribution (fun n ω => ∑ i, Y n i ω) atTop id P ν := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => Finset.aemeasurable_fun_sum _ fun i _ => hm n i) aemeasurable_id fun t => ?_
  rw [Measure.map_id, hν]
  exact tendsto_charFun_sum_of_lindeberg hind hm (h2 · · t) (h0 · · t) (hq t) (hL t)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
/-- The Lindeberg function of a projection is dominated by that of the norm:
`⟪y, t⟫² 1{|⟪y, t⟫| > ε} ≤ ‖t‖² ‖y‖² 1{‖y‖ > ε/‖t‖}`. -/
theorem indicator_inner_le_indicator_norm (y t : E) (ε : ℝ) :
    {x : ℝ | ε < |x|}.indicator (fun x => x ^ 2) ⟪y, t⟫ ≤
      ‖t‖ ^ 2 * {x : ℝ | ε / ‖t‖ < x}.indicator (fun x => x ^ 2) ‖y‖ := by
  rcases (norm_nonneg t).eq_or_lt with ht | ht
  · have ht0 : t = 0 := norm_eq_zero.1 ht.symm
    subst ht0
    simp only [inner_zero_right, norm_zero]
    by_cases h : ε < |(0 : ℝ)|
    · rw [indicator_of_mem (by exact h)]; simp
    · rw [indicator_of_notMem (by exact h)]; simp
  by_cases h : ε < |⟪y, t⟫|
  · rw [indicator_of_mem (by exact h)]
    have hyt : |⟪y, t⟫| ≤ ‖y‖ * ‖t‖ := abs_real_inner_le_norm y t
    have hmem : ε / ‖t‖ < ‖y‖ := by
      rw [div_lt_iff₀ ht]; linarith
    rw [indicator_of_mem (by exact hmem)]
    calc ⟪y, t⟫ ^ 2 = |⟪y, t⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖y‖ * ‖t‖) ^ 2 := by gcongr
      _ = ‖t‖ ^ 2 * ‖y‖ ^ 2 := by ring
  · rw [indicator_of_notMem (by exact h)]
    exact mul_nonneg (sq_nonneg _) (indicator_nonneg (fun x _ => sq_nonneg x) _)

/-- **The Lindeberg–Feller central limit theorem** (norm form): for each `n`, let `Y n i`
(`i ∈ κ n`) be independent, centered, square-integrable random vectors in a finite-dimensional
inner product space `E`, with `∑ᵢ E⟪Y_{ni}, t⟫² → q(t)` for every `t` and
`∑ᵢ E‖Y_{ni}‖² 1{‖Y_{ni}‖ > ε} → 0` for every `ε > 0`. Then `∑ᵢ Y_{ni} ⇝ ν` for every probability
measure `ν` with characteristic function `e^{−q(t)/2}`. -/
theorem tendstoInDistribution_sum_of_lindeberg_norm [FiniteDimensional ℝ E]
    (hind : ∀ n, iIndepFun (Y n) (P n))
    (h2 : ∀ n i, MemLp (Y n i) 2 (P n)) (h0 : ∀ n i, ∫ ω, Y n i ω ∂P n = 0) {q : E → ℝ}
    (hq : ∀ t, Tendsto (fun n => ∑ i, ∫ ω, ⟪Y n i ω, t⟫ ^ 2 ∂P n) atTop (𝓝 (q t)))
    (hL : ∀ ε > 0, Tendsto (fun n => ∑ i,
      ∫ ω, {x : ℝ | ε < x}.indicator (fun x => x ^ 2) ‖Y n i ω‖ ∂P n) atTop (𝓝 0))
    {ν : Measure E} [IsProbabilityMeasure ν] (hν : ∀ t, charFun ν t = exp (-(q t : ℂ) / 2)) :
    TendstoInDistribution (fun n ω => ∑ i, Y n i ω) atTop id P ν := by
  have hm : ∀ n i, AEMeasurable (Y n i) (P n) :=
    fun n i => (h2 n i).aestronglyMeasurable.aemeasurable
  have h2' : ∀ n i t, MemLp (fun ω => ⟪Y n i ω, t⟫) 2 (P n) :=
    fun n i t => (h2 n i).inner_const t
  refine tendstoInDistribution_sum_of_lindeberg hind hm h2' (fun n i t => ?_) hq
    (fun t ε hε => ?_) hν
  · have := integral_inner (𝕜 := ℝ) ((h2 n i).integrable one_le_two) t
    simp_rw [real_inner_comm _ t] at this
    rw [this, h0 n i, inner_zero_left]
  · have hnn : ∀ n, 0 ≤ ∑ i, ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) ⟪Y n i ω, t⟫
        ∂P n := fun n => Finset.sum_nonneg fun i _ =>
      integral_nonneg fun ω => indicator_nonneg (fun y _ => sq_nonneg y) _
    have hle : ∀ n, ∑ i, ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) ⟪Y n i ω, t⟫ ∂P n ≤
        ‖t‖ ^ 2 * ∑ i, ∫ ω, {x : ℝ | ε / ‖t‖ < x}.indicator (fun x => x ^ 2) ‖Y n i ω‖ ∂P n := by
      intro n
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← integral_const_mul]
      exact integral_mono (integrable_indicator_abs_lt_sq (h2' n i t) ε)
        ((integrable_indicator_lt_sq (h2 n i).norm _).const_mul _)
        fun ω => indicator_inner_le_indicator_norm (Y n i ω) t ε
    have hlim : Tendsto (fun n => ‖t‖ ^ 2 * ∑ i,
        ∫ ω, {x : ℝ | ε / ‖t‖ < x}.indicator (fun x => x ^ 2) ‖Y n i ω‖ ∂P n) atTop (𝓝 0) := by
      rcases (norm_nonneg t).eq_or_lt with ht | ht
      · simp [← ht]
      · simpa using (hL (ε / ‖t‖) (div_pos hε ht)).const_mul (‖t‖ ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hnn hle

end Vector

/-! ### Gaussian limits in `ℝᵏ` and in `ℝ` -/

section GaussianLimit

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {κ : ℕ → Type*} [∀ n, Fintype (κ n)]

omit [∀ n, IsProbabilityMeasure (P n)] in
/-- `∑ᵢ E⟪Y_{ni}, t⟫² = ∑_{j,k} tⱼ tₖ ∑ᵢ E Y_{ni,j} Y_{ni,k}`. -/
theorem sum_integral_inner_sq_eq {ι' : Type*} [Fintype ι']
    {Y : ∀ n, κ n → Ω n → EuclideanSpace ℝ ι'} (h2 : ∀ n i, MemLp (Y n i) 2 (P n)) (n : ℕ)
    (t : EuclideanSpace ℝ ι') :
    ∑ i, ∫ ω, ⟪Y n i ω, t⟫ ^ 2 ∂P n =
      ∑ j, ∑ k, t j * t k * ∑ i, ∫ ω, Y n i ω j * Y n i ω k ∂P n := by
  have hc : ∀ i j, MemLp (fun ω => Y n i ω j) 2 (P n) := fun i j => (h2 n i).eval_piLp j
  have hint : ∀ i j k, Integrable (fun ω => Y n i ω j * Y n i ω k) (P n) :=
    fun i j k => (hc i j).integrable_mul (hc i k)
  have hpt : ∀ i ω, ⟪Y n i ω, t⟫ ^ 2 = ∑ j, ∑ k, t j * t k * (Y n i ω j * Y n i ω k) := by
    intro i ω
    rw [PiLp.inner_apply, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [hpt]
  calc ∑ i, ∫ ω, ∑ j, ∑ k, t j * t k * (Y n i ω j * Y n i ω k) ∂P n
      = ∑ i, ∑ j, ∑ k, t j * t k * ∫ ω, Y n i ω j * Y n i ω k ∂P n := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
          (hint i j k).const_mul _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum _ fun k _ => (hint i j k).const_mul _]
        exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]

/-- **The multivariate Lindeberg–Feller central limit theorem** with the Gaussian limit
`N(0, S)` on `ℝ^ι` (Mathlib's `multivariateGaussian 0 S`): for each `n`, let `Y n i` (`i ∈ κ n`)
be independent, centered random vectors in `EuclideanSpace ℝ ι` with finite second moments such
that `∑ᵢ E Y_{ni} Y_{ni}ᵀ → S` entrywise and `∑ᵢ E‖Y_{ni}‖² 1{‖Y_{ni}‖ > ε} → 0` for every
`ε > 0`. Then `∑ᵢ Y_{ni} ⇝ N(0, S)`. The limit `S` is automatically positive semidefinite (it
is a limit of sums of second-moment matrices), so no such hypothesis is needed. -/
theorem tendstoInDistribution_sum_multivariateGaussian_of_lindeberg {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] {Y : ∀ n, κ n → Ω n → EuclideanSpace ℝ ι'}
    (hind : ∀ n, iIndepFun (Y n) (P n))
    (h2 : ∀ n i, MemLp (Y n i) 2 (P n)) (h0 : ∀ n i, ∫ ω, Y n i ω ∂P n = 0)
    {S : Matrix ι' ι' ℝ}
    (hS : ∀ j k, Tendsto (fun n => ∑ i, ∫ ω, Y n i ω j * Y n i ω k ∂P n) atTop (𝓝 (S j k)))
    (hL : ∀ ε > 0, Tendsto (fun n => ∑ i,
      ∫ ω, {x : ℝ | ε < x}.indicator (fun x => x ^ 2) ‖Y n i ω‖ ∂P n) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ i, Y n i ω) atTop id P (multivariateGaussian 0 S) := by
  have hq : ∀ t : EuclideanSpace ℝ ι', Tendsto (fun n => ∑ i, ∫ ω, ⟪Y n i ω, t⟫ ^ 2 ∂P n)
      atTop (𝓝 (t ⬝ᵥ S *ᵥ t)) := by
    intro t
    simp_rw [sum_integral_inner_sq_eq h2]
    have : t ⬝ᵥ S *ᵥ t = ∑ j, ∑ k, t j * t k * S j k := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => (hS j k).const_mul _
  have hS' : S.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext j k
      simp only [Matrix.conjTranspose_apply, star_trivial]
      refine tendsto_nhds_unique (hS k j) ?_
      simpa only [mul_comm] using hS j k
    · simp only [star_trivial]
      refine ge_of_tendsto' (hq (WithLp.toLp 2 x)) fun n => ?_
      exact Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  refine tendstoInDistribution_sum_of_lindeberg_norm hind h2 h0 hq hL fun t => ?_
  rw [charFun_multivariateGaussian hS']
  simp [neg_div]

/-- **The Lindeberg–Feller central limit theorem on the real line**: for each `n`, let
`Y n i` (`i ∈ κ n`) be independent centered real random variables with finite variances,
`∑ᵢ E Y_{ni}² → v` and `∑ᵢ E Y_{ni}² 1{|Y_{ni}| > ε} → 0` for every `ε > 0`. Then
`∑ᵢ Y_{ni} ⇝ N(0, v)`. -/
theorem tendstoInDistribution_sum_gaussianReal_of_lindeberg {Y : ∀ n, κ n → Ω n → ℝ}
    (hind : ∀ n, iIndepFun (Y n) (P n))
    (h2 : ∀ n i, MemLp (Y n i) 2 (P n)) (h0 : ∀ n i, ∫ ω, Y n i ω ∂P n = 0) {v : ℝ}
    (hv : Tendsto (fun n => ∑ i, ∫ ω, Y n i ω ^ 2 ∂P n) atTop (𝓝 v))
    (hL : ∀ ε > 0, Tendsto (fun n => ∑ i,
      ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (Y n i ω) ∂P n) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ i, Y n i ω) atTop id P (gaussianReal 0 v.toNNReal) := by
  have hv0 : 0 ≤ v := ge_of_tendsto' hv fun n =>
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  have hq : ∀ t : ℝ, Tendsto (fun n => ∑ i, ∫ ω, ⟪Y n i ω, t⟫ ^ 2 ∂P n) atTop
      (𝓝 (t ^ 2 * v)) := by
    intro t
    have : ∀ n, ∑ i, ∫ ω, ⟪Y n i ω, t⟫ ^ 2 ∂P n = t ^ 2 * ∑ i, ∫ ω, Y n i ω ^ 2 ∂P n := by
      intro n
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      congr 1; funext ω
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    simp_rw [this]
    exact hv.const_mul _
  have hL' : ∀ ε > 0, Tendsto (fun n => ∑ i,
      ∫ ω, {x : ℝ | ε < x}.indicator (fun x => x ^ 2) ‖Y n i ω‖ ∂P n) atTop (𝓝 0) := by
    intro ε hε
    refine (hL ε hε).congr fun n => Finset.sum_congr rfl fun i _ => ?_
    congr 1; funext ω
    rw [Real.norm_eq_abs]
    by_cases h : ε < |Y n i ω|
    · rw [indicator_of_mem (by exact h), indicator_of_mem (by exact h), sq_abs]
    · rw [indicator_of_notMem (by exact h), indicator_of_notMem (by exact h)]
  refine tendstoInDistribution_sum_of_lindeberg_norm hind h2 h0 hq hL' fun t => ?_
  rw [charFun_gaussianReal]
  simp [Real.coe_toNNReal _ hv0]
  ring_nf

end GaussianLimit

/-! ### Non-vacuity: the classical central limit theorem -/

section IID

/-- Scaling the Lindeberg function: for `c > 0`, `(cx)² 1{|cx| > ε} = c² x² 1{|x| > ε/c}`. -/
theorem indicator_abs_lt_sq_const_mul {c : ℝ} (hc : 0 < c) (ε x : ℝ) :
    {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (c * x) =
      c ^ 2 * {y : ℝ | ε / c < |y|}.indicator (fun y => y ^ 2) x := by
  have hiff : ε < |c * x| ↔ ε / c < |x| := by
    rw [abs_mul, abs_of_pos hc, div_lt_iff₀ hc, mul_comm]
  by_cases h : ε / c < |x|
  · rw [indicator_of_mem (show c * x ∈ {y : ℝ | ε < |y|} from hiff.2 h),
      indicator_of_mem (by exact h)]
    ring
  · rw [indicator_of_notMem (show c * x ∉ {y : ℝ | ε < |y|} from fun h' => h (hiff.1 h')),
      indicator_of_notMem (by exact h), mul_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- **The Lindeberg sum of an i.i.d. array scaled by `n^{-1/2}`**: for `E f² < ∞` and `ε > 0`,
`n E (n^{-1/2} f)² 1{|n^{-1/2} f| > ε} = E f² 1{|f| > ε√n} → 0` (dominated convergence). -/
theorem tendsto_natCast_mul_integral_indicator_inv_sqrt_mul {f : Ω → ℝ} (h2 : MemLp f 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2)
      ((√(n : ℝ))⁻¹ * f ω) ∂μ) atTop (𝓝 0) := by
  set F : ℕ → Ω → ℝ := fun n ω =>
    {y : ℝ | ε * √(n : ℝ) < |y|}.indicator (fun y => y ^ 2) (f ω) with hF
  have hlim : Tendsto (fun n => ∫ ω, F n ω ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun ω => f ω ^ 2)
      (F := F) (f := fun _ => 0)
      (fun n => ((measurable_indicator_abs_lt_sq _).comp_aemeasurable
        h2.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
      h2.integrable_sq (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · simpa using this
    · simp only [hF, Real.norm_eq_abs]
      rw [abs_of_nonneg (indicator_nonneg (fun y _ => sq_nonneg y) _)]
      exact indicator_le_self' (fun y _ => sq_nonneg y) _
    · refine tendsto_const_nhds.congr' ?_
      have hs : Tendsto (fun n : ℕ => ε * √(n : ℝ)) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
      filter_upwards [hs.eventually (eventually_ge_atTop |f ω|)] with n hn
      simp only [hF]
      rw [indicator_of_notMem (by exact not_lt.2 hn)]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (0 : ℝ) < (√(n : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hn')
  simp_rw [indicator_abs_lt_sq_const_mul hc, div_inv_eq_mul]
  rw [integral_const_mul, inv_pow, Real.sq_sqrt hn'.le, ← mul_assoc, mul_inv_cancel₀ hn'.ne',
    one_mul]

/-- **Non-vacuity: the Lindeberg–Feller theorem contains the classical CLT.** For an i.i.d.
sequence `X₀, X₁, …` of centered real variables with finite variance `σ² = E X₀²`, the rows
`Y_{ni} = n^{-1/2} Xᵢ` (`i < n`) satisfy every hypothesis of
`tendstoInDistribution_sum_gaussianReal_of_lindeberg`; the Lindeberg sum is
`E X₀² 1{|X₀| > ε√n}`, which tends to zero by dominated convergence. Hence
`n^{-1/2} ∑_{i<n} Xᵢ ⇝ N(0, σ²)`. This is only a non-vacuity check: the i.i.d. CLT itself is
already in Mathlib (`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum` and
`tendstoInDistribution_inv_sqrt_mul_sum_sub`, `Probability/CentralLimitTheorem.lean`). -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_of_lindeberg {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h2 : MemLp (X 0) 2 μ)
    (h0 : ∫ ω, X 0 ω ∂μ = 0) :
    TendstoInDistribution (fun (n : ℕ) ω => ∑ i : Fin n, (√(n : ℝ))⁻¹ * X i ω) atTop id
      (fun _ => μ) (gaussianReal 0 (∫ ω, X 0 ω ^ 2 ∂μ).toNNReal) := by
  have hX2 : ∀ i, MemLp (X i) 2 μ := fun i => (hid i).memLp_iff.2 h2
  have hsq : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = ∫ ω, X 0 ω ^ 2 ∂μ := fun i =>
    ((hid i).comp (measurable_id.pow_const 2)).integral_eq
  refine tendstoInDistribution_sum_gaussianReal_of_lindeberg (κ := fun n => Fin n)
    (Y := fun n i ω => (√(n : ℝ))⁻¹ * X i ω) (fun n => ?_) (fun n i => (hX2 i).const_mul _)
    (fun n i => ?_) ?_ (fun ε hε => ?_)
  · exact (hind.precomp Fin.val_injective).comp (fun _ x => (√(n : ℝ))⁻¹ * x)
      fun _ => measurable_const.mul measurable_id
  · rw [integral_const_mul, (hid i).integral_eq, h0, mul_zero]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp_rw [mul_pow, integral_const_mul, hsq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt hn'.le]
    field_simp
  · refine (tendsto_natCast_mul_integral_indicator_inv_sqrt_mul h2 hε).congr fun n => ?_
    have hterm : ∀ i : ℕ, ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2)
        ((√(n : ℝ))⁻¹ * X i ω) ∂μ = ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2)
        ((√(n : ℝ))⁻¹ * X 0 ω) ∂μ := fun i => by
      have h := ((hid i).comp ((measurable_indicator_abs_lt_sq ε).comp
        (measurable_id.const_mul (√(n : ℝ))⁻¹))).integral_eq
      simpa only [Function.comp_def, id] using h
    rw [Finset.sum_congr rfl fun (i : Fin n) _ => hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]

end IID

/-! ### Marginal convergence for sums of independent processes (§2.11) -/

section Marginals

variable {T : Type*} {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)] {m : ℕ → ℕ}
  {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ}

/-- The norm of a vector is at most `√k` times a bound on its coordinates. -/
theorem norm_sq_le_card_mul_sq_of_abs_le {k : ℕ} {w : EuclideanSpace ℝ (Fin k)} {b : ℝ}
    (hw : ∀ j, |w j| ≤ b) : ‖w‖ ^ 2 ≤ k * b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ j, w j ^ 2 ≤ ∑ _j : Fin k, b ^ 2 := Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hw j) 2
    _ = k * b ^ 2 := by simp

/-- The Lindeberg function of a vector is dominated by that of a bound `b` on its
coordinates: `‖w‖² 1{‖w‖ > ε} ≤ k b² 1{b > ε/√k}`. -/
theorem indicator_norm_le_of_abs_le {k : ℕ} {w : EuclideanSpace ℝ (Fin k)} {b : ℝ}
    (hw : ∀ j, |w j| ≤ b) (ε : ℝ) (hε : 0 < ε) :
    {x : ℝ | ε < x}.indicator (fun x => x ^ 2) ‖w‖ ≤
      k * {x : ℝ | ε / √(k : ℝ) < x}.indicator (fun x => x ^ 2) b := by
  have hsq := norm_sq_le_card_mul_sq_of_abs_le hw
  by_cases h : ε < ‖w‖
  · rw [indicator_of_mem (by exact h)]
    have hk : 0 < (k : ℝ) := by
      rcases (Nat.cast_nonneg k : (0 : ℝ) ≤ k).eq_or_lt with hk | hk
      · rw [← hk, zero_mul] at hsq
        nlinarith [norm_nonneg w]
      · exact hk
    have hb : ε / √(k : ℝ) < b := by
      have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk
      rw [div_lt_iff₀ hsk]
      have h1 : ‖w‖ ^ 2 ≤ (b * √(k : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hk.le]; linarith
      have h2 : 0 ≤ b := (abs_nonneg _).trans (hw ⟨0, by exact_mod_cast hk⟩)
      have h3 : ‖w‖ ≤ b * √(k : ℝ) := by
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
      linarith
    rw [indicator_of_mem (by exact hb)]
    linarith
  · rw [indicator_of_notMem (by exact h)]
    exact mul_nonneg (Nat.cast_nonneg k) (indicator_nonneg (fun x _ => sq_nonneg x) _)

/-- **Marginal convergence for sums of independent processes** (the step "the Lindeberg
condition for norms implies the Lindeberg condition for marginals" in the proofs of
Theorems 2.11.1 and 2.11.9, pp. 297 and 301): in the product-space setting of §2.11, with
`Xₙ(x)(t) = ∑ᵢ (Z_{ni}(xᵢ, t) − E Z_{ni}(·, t))` under `⊗ᵢ P_{ni}`, suppose that the centered
processes have measurable square-integrable envelopes `F_{ni}` satisfying the Lindeberg condition
`∑ᵢ E F_{ni}² 1{F_{ni} > ε} → 0` and that the covariance functions converge to `K`. Then every
marginal `(Xₙ(t₁), …, Xₙ(t_k))` converges weakly to `N(0, (K(tⱼ, tₗ))ⱼₗ)`. This discharges the
marginal hypothesis `hmarg` of `exists_weakConv_of_lipschitz` (Example 2.11.13) and of the other
§2.11 theorems stated with marginal convergence as a hypothesis, with
`Lm k c = multivariateGaussian 0 (K (c j) (c l))`. The envelope is of the centered process;
the book's condition on `‖Z_{ni}‖_𝓕` itself implies this one
(`weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope`). -/
theorem weakConv_coordVec_multivariateGaussian_of_lindeberg
    {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hF2 : ∀ n i, MemLp (F n i) 2 (P n i))
    (hF : ∀ n i y t, |Z n i y t - ∫ y', Z n i y' t ∂P n i| ≤ F n i y)
    (hFL : ∀ ε > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | ε < x}.indicator (fun x => x ^ 2) (F n i y) ∂P n i) atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∑ i, ∫ y, (Z n i y s - ∫ y', Z n i y' s ∂P n i) *
      (Z n i y t - ∫ y', Z n i y' t ∂P n i) ∂P n i) atTop (𝓝 (K s t)))
    (k : ℕ) (c : Fin k → T) :
    WeakConv (fun n => Measure.pi (P n)) (fun n x => coordVec c (X n x)) atTop
      (multivariateGaussian 0 (Matrix.of fun j l => K (c j) (c l))) := by
  -- centered coordinates
  set g : ∀ n, Fin (m n) → 𝒳 n → T → ℝ := fun n i y t => Z n i y t - ∫ y', Z n i y' t ∂P n i
    with hg
  have hgm : ∀ n i t, Measurable fun y => g n i y t := fun n i t => (hZm n i t).sub_const _
  have hg2 : ∀ n i t, MemLp (fun y => g n i y t) 2 (P n i) := fun n i t =>
    (hF2 n i).of_le (hgm n i t).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hF n i y t).trans (le_abs_self _))
  have hg0 : ∀ n i t, ∫ y, g n i y t ∂P n i = 0 := by
    intro n i t
    have hZi : Integrable (fun y => Z n i y t) (P n i) := by
      have : (fun y => Z n i y t) = fun y => g n i y t + ∫ y', Z n i y' t ∂P n i := by
        funext y; simp [hg]
      rw [this]
      exact ((hg2 n i t).integrable one_le_two).add (integrable_const _)
    simp only [hg]
    rw [integral_sub hZi (integrable_const _), integral_const]
    simp
  set W : ∀ n, Fin (m n) → 𝒳 n → EuclideanSpace ℝ (Fin k) := fun n i y =>
    WithLp.toLp 2 fun j => g n i y (c j) with hW
  have hWm : ∀ n i, Measurable (W n i) := fun n i =>
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => hgm n i (c j))
  have hW2 : ∀ n i, MemLp (W n i) 2 (P n i) := fun n i =>
    MemLp.of_eval_piLp fun j => hg2 n i (c j)
  have hsum : ∀ n, (fun x => coordVec c (X n x)) = fun x => ∑ i, W n i (x i) := by
    intro n; funext x
    ext j
    simp [coordVec, hX, hW, hg, WithLp.ofLp_sum]
  have hmeas : ∀ n, Measurable fun x => coordVec c (X n x) := by
    intro n
    rw [hsum n]
    exact Finset.measurable_sum _ fun i _ => (hWm n i).comp (measurable_pi_apply i)
  rw [← Measure.map_id (μ := multivariateGaussian 0 _),
    weakConv_iff_tendstoInDistribution hmeas measurable_id]
  rw [show (fun n x => coordVec c (X n x)) = fun n x => ∑ i, W n i (x i) from funext hsum]
  refine tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    (Ω := fun n => Fin (m n) → 𝒳 n) (P := fun n => Measure.pi (P n))
    (Y := fun n i x => W n i (x i)) (fun n => iIndepFun_pi fun i => (hWm n i).aemeasurable)
    (fun n i => (hW2 n i).comp_measurePreserving (measurePreserving_eval (P n) i))
    (fun n i => ?_) (fun j l => ?_) (fun ε hε => ?_)
  · rw [integral_comp_eval (μ := P n) (i := i) (hWm n i).aestronglyMeasurable]
    ext j
    rw [eval_integral_piLp fun j => (hW2 n i).eval_piLp j |>.integrable one_le_two]
    simpa [hW] using hg0 n i (c j)
  · refine (hK (c j) (c l)).congr fun n => Finset.sum_congr rfl fun i _ => ?_
    rw [integral_comp_eval (μ := P n) (i := i) (f := fun y => W n i y j * W n i y l)
      ((hgm n i (c j)).mul (hgm n i (c l))).aestronglyMeasurable]
  · have hnn : ∀ n, 0 ≤ ∑ i, ∫ x, {x' : ℝ | ε < x'}.indicator (fun x' => x' ^ 2)
        ‖W n i (x i)‖ ∂Measure.pi (P n) := fun n => Finset.sum_nonneg fun i _ =>
      integral_nonneg fun x => indicator_nonneg (fun y _ => sq_nonneg y) _
    have hle : ∀ n, ∑ i, ∫ x, {x' : ℝ | ε < x'}.indicator (fun x' => x' ^ 2)
        ‖W n i (x i)‖ ∂Measure.pi (P n) ≤ k * ∑ i,
          ∫ y, {x : ℝ | ε / √(k : ℝ) < x}.indicator (fun x => x ^ 2) (F n i y) ∂P n i := by
      intro n
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_comp_eval (μ := P n) (i := i)
        (f := fun y => {x' : ℝ | ε < x'}.indicator (fun x' => x' ^ 2) ‖W n i y‖)
        ((measurable_indicator_lt_sq ε).comp (hWm n i).norm).aestronglyMeasurable,
        ← integral_const_mul]
      exact integral_mono (integrable_indicator_lt_sq (hW2 n i).norm ε)
        ((integrable_indicator_lt_sq (hF2 n i) _).const_mul _)
        fun y => indicator_norm_le_of_abs_le (fun j => hF n i y (c j)) ε hε
    have hlim : Tendsto (fun n => (k : ℝ) * ∑ i,
        ∫ y, {x : ℝ | ε / √(k : ℝ) < x}.indicator (fun x => x ^ 2) (F n i y) ∂P n i) atTop
        (𝓝 0) := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · simp [hk]
      · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
        simpa using (hFL _ (div_pos hε (Real.sqrt_pos.2 hk'))).const_mul (k : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hnn hle

omit [∀ n, MeasurableSpace (𝒳 n)] [∀ n i, IsProbabilityMeasure (P n i)] in
/-- Pointwise, `G ≤ η + G² 1{G > η} / η` for `η > 0`. -/
theorem le_add_indicator_lt_sq_div {η : ℝ} (hη : 0 < η) (x : ℝ) :
    x ≤ η + {y : ℝ | η < y}.indicator (fun y => y ^ 2) x / η := by
  by_cases h : η < x
  · rw [indicator_of_mem (by exact h)]
    have : x ≤ x ^ 2 / η := by
      rw [le_div_iff₀ hη]; nlinarith
    linarith
  · rw [indicator_of_notMem (by exact h)]
    push Not at h
    simp only [zero_div, add_zero]; exact h

/-- **The uncentred Lindeberg condition gives a centered envelope** (the reduction implicit in the
proofs of Theorems 2.11.1 and 2.11.9, pp. 297 and 301): if nonnegative envelopes `G_{ni}` with
`E G_{ni}² < ∞` satisfy `∑ᵢ E G_{ni}² 1{G_{ni} > η} → 0` for every `η > 0`, then so do
`F_{ni} = G_{ni} + E G_{ni}`. Indeed `E G_{ni} ≤ η + η⁻¹ ∑ᵢ E G² 1{G > η} ≤ ε/2` for all `i`
eventually (`η = ε/4`), and then `F² 1{F > ε} ≤ 4 G² 1{G > ε/2}`. -/
theorem tendsto_sum_lindeberg_add_integral {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)] {Q : ∀ n, κ n → Measure (α n)}
    [∀ n i, IsProbabilityMeasure (Q n i)] {G : ∀ n, κ n → α n → ℝ}
    (hG2 : ∀ n i, MemLp (G n i) 2 (Q n i)) (hG0 : ∀ n i y, 0 ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂Q n i) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ∑ i, ∫ y, {x : ℝ | ε < x}.indicator (fun x => x ^ 2)
      (G n i y + ∫ y', G n i y' ∂Q n i) ∂Q n i) atTop (𝓝 0) := by
  set η := ε / 4 with hηdef
  have hη : 0 < η := by positivity
  have hc : ∀ n i, ∫ y, G n i y ∂Q n i ≤
      η + (∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂Q n i) / η := by
    intro n i
    have hi := integrable_indicator_lt_sq (hG2 n i) η
    calc ∫ y, G n i y ∂Q n i
        ≤ ∫ y, (η + {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) / η) ∂Q n i :=
          integral_mono ((hG2 n i).integrable one_le_two) ((integrable_const η).add
            (hi.div_const η)) fun y => le_add_indicator_lt_sq_div hη _
      _ = _ := by
          rw [integral_add (integrable_const η) (hi.div_const η)]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div]
  have hev : ∀ᶠ n in atTop, ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂Q n i < η ^ 2 :=
    (hGL η hη).eventually (gt_mem_nhds (by positivity))
  have hnn : ∀ n, 0 ≤ ∑ i, ∫ y, {x : ℝ | ε < x}.indicator (fun x => x ^ 2)
      (G n i y + ∫ y', G n i y' ∂Q n i) ∂Q n i := fun n => Finset.sum_nonneg fun i _ =>
    integral_nonneg fun y => indicator_nonneg (fun x _ => sq_nonneg x) _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hGL (ε / 2) (by positivity)).const_mul 4)
    (Eventually.of_forall hnn) ?_
  filter_upwards [hev] with n hn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  set c := ∫ y', G n i y' ∂Q n i with hcdef
  have hc0 : 0 ≤ c := integral_nonneg (hG0 n i)
  have hcε : c ≤ ε / 2 := by
    have h1 : ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂Q n i ≤ η ^ 2 :=
      (Finset.single_le_sum (f := fun j => ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2)
        (G n j y) ∂Q n j) (fun j _ => integral_nonneg fun y =>
          indicator_nonneg (fun x _ => sq_nonneg x) _) (Finset.mem_univ i)).trans hn.le
    have h2 : (∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂Q n i) / η ≤ η := by
      rw [div_le_iff₀ hη]; nlinarith
    have := hc n i
    linarith
  rw [← integral_const_mul]
  refine integral_mono (integrable_indicator_lt_sq ((hG2 n i).add (memLp_const c)) ε)
    ((integrable_indicator_lt_sq (hG2 n i) _).const_mul 4) fun y => ?_
  by_cases h : ε < G n i y + c
  · rw [indicator_of_mem (show G n i y + c ∈ {x : ℝ | ε < x} from h)]
    have hG : ε / 2 < G n i y := by linarith
    rw [indicator_of_mem (show G n i y ∈ {x : ℝ | ε / 2 < x} from hG)]
    nlinarith
  · rw [indicator_of_notMem (show G n i y + c ∉ {x : ℝ | ε < x} from h)]
    exact mul_nonneg (by norm_num) (indicator_nonneg (fun x _ => sq_nonneg x) _)

/-- **Marginal convergence under the book's (uncentred) Lindeberg condition** (Theorems 2.11.1
and 2.11.9, pp. 297 and 301): as `weakConv_coordVec_multivariateGaussian_of_lindeberg`, but with
a measurable square-integrable envelope `G_{ni} ≥ |Z_{ni}(·, t)|` of the **uncentred** processes
satisfying `∑ᵢ E G_{ni}² 1{G_{ni} > η} → 0`. With `G_{ni}` a measurable cover of `‖Z_{ni}‖_𝓕`
this is the book's condition `∑ᵢ E*‖Z_{ni}‖²_𝓕 1{‖Z_{ni}‖_𝓕 > η} → 0`. The centered envelope is
`G_{ni} + E G_{ni}` (`tendsto_sum_lindeberg_add_integral`). -/
theorem weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope [Nonempty T]
    {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hG2 : ∀ n i, MemLp (G n i) 2 (P n i))
    (hG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∑ i, ∫ y, (Z n i y s - ∫ y', Z n i y' s ∂P n i) *
      (Z n i y t - ∫ y', Z n i y' t ∂P n i) ∂P n i) atTop (𝓝 (K s t)))
    (k : ℕ) (c : Fin k → T) :
    WeakConv (fun n => Measure.pi (P n)) (fun n x => coordVec c (X n x)) atTop
      (multivariateGaussian 0 (Matrix.of fun j l => K (c j) (c l))) := by
  have hG0 : ∀ n i y, 0 ≤ G n i y := fun n i y =>
    (abs_nonneg _).trans (hG n i y (Classical.arbitrary T))
  refine weakConv_coordVec_multivariateGaussian_of_lindeberg hZm hX
    (fun n i y => G n i y + ∫ y', G n i y' ∂P n i)
    (fun n i => (hG2 n i).add (memLp_const _)) (fun n i y t => ?_)
    (fun ε hε => tendsto_sum_lindeberg_add_integral hG2 hG0 hGL hε) hK k c
  have hint : ‖∫ y', Z n i y' t ∂P n i‖ ≤ ∫ y', G n i y' ∂P n i :=
    norm_integral_le_of_norm_le ((hG2 n i).integrable one_le_two)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hG n i y t)
  rw [Real.norm_eq_abs] at hint
  calc |Z n i y t - ∫ y', Z n i y' t ∂P n i|
      ≤ |Z n i y t| + |∫ y', Z n i y' t ∂P n i| := abs_sub _ _
    _ ≤ G n i y + ∫ y', G n i y' ∂P n i := add_le_add (hG n i y t) hint

end Marginals

end EmpiricalProcess
