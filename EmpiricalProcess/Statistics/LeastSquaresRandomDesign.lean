/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SievedMEstimators
import EmpiricalProcess.Bracketing.L2Defs
import EmpiricalProcess.Literature.DoubleMLLinear

/-!
# Least-squares regression with random design (§3.4.7)

van der Vaart and Wellner (2023), §3.4.7 "Least-Squares Regression with Random Design"
(pp. 449–450). The observations are `Yᵢ = θ₀(Xᵢ) + eᵢ`, where `X₁, X₂, …` and `e₁, e₂, …` are
independent i.i.d. samples; here the pairs `Zᵢ = (Xᵢ, eᵢ)` are i.i.d. with the product law
`P ⊗ P_e`. The regression functions are uniformly bounded by `M ≥ 1/2` and the errors have mean
zero and sub-exponential tails, `E e^{2Mt|e|} < ∞` for some `t > 0`.

`boundedOuterProb_leastSquares` (in `SievedMEstimators.lean`) gives the rate of the
least-squares estimator under two modulus hypotheses: the multiplier term
`sup |n^{-1/2} ∑ (θ − θ₀)(Xᵢ)eᵢ|` (the display on p. 450) and the deviation term
`sup |𝔾ₙ(θ − θ₀)²|` of the centred criterion (not displayed in the book). This file discharges
both by the book's argument:

* the Bernstein-norm display on p. 449,
  `P(e^{t|θ − θ₀||e|} − 1 − t|θ − θ₀||e|) ≤ P(θ − θ₀)² E e^{2Mt|e|}`
  (`lintegral_exp_sub_one_sub_prod_le`, and its Bernstein-norm form `bernsteinFunSq_prod_le`);
* the bracket transfer on p. 450: an `L₂(P)` bracket `[θ₁, θ₂]` gives the bracket
  `[θ₁e⁺ − θ₂e⁻, θ₂e⁺ − θ₁e⁻]` for `θe` (`bracketingNumber_mulError_le`), and, for the
  deviation term, a bracket of width `4M(θ₂ − θ₁)` for `(θ − θ₀)²`
  (`bracketingNumber_sqDev_le`);
* Theorem 2.14.18′ (the package's `outerLIntegral_sample_empProcSup_le`, constant `80`), which
  gives the display on p. 450,
  `E* sup_{P(θ − θ₀)² < δ², θ ∈ Θₙ} |n^{-1/2} ∑ (θ − θ₀)(Xᵢ)eᵢ| ≲
    J̃_[](δ, Θₙ, L₂(P)) (1 + J̃_[](δ, Θₙ, L₂(P))/(δ²√n))`
  (`outerLIntegral_multSup_le_randomDesign`), and the same bound for the deviation term
  (`outerLIntegral_devSup_le_randomDesign`).

## Main declarations

* `exp_sub_one_sub_abs_mul_le`, `lintegral_exp_sub_one_sub_prod_le`: the display on p. 449.
* `bernsteinFunSq_prod_le`: `‖f‖²_{P,B} ≤ 2 P a² · E e^{2M|b|}` for `|f(x, y)| ≤ |a(x)||b(y)|`,
  `|a| ≤ 2M`.
* `bracketingNumber_mulError_le`, `bBracketingIntegral_mulError_le`: the bracket transfer for the
  products `t(θ − θ₀)e`, with `K = √(2Λ)`, `Λ ≥ E e^{2Mt|e|}`.
* `bracketingNumber_sqDev_le`, `bBracketingIntegral_sqDev_le`: the bracket transfer for
  `(θ − θ₀)²`, with `K = √(2e^{8M²})`.
* `outerLIntegral_multSup_le_randomDesign`: the display on p. 450 with the constant
  `80√(2Λ)/t`; `outerLIntegral_devSup_le_randomDesign`: the deviation term, constant
  `80√(2e^{8M²})`.
* `boundedOuterProb_leastSquares_randomDesign`: the rate theorem with entropy-only modulus
  hypotheses: if `J̃_[](δ, Θₙ,δ, L₂(P)) ≤ ψₙ(δ)` for `δ > δₙ`, `ψₙ(sδₙ) ≤ s^β ψₙ(δₙ)` (`β < 2`) and
  `ψₙ(δₙ) ≤ C₀ √n δₙ²`, then `‖θ̂ₙ − θ₀‖_{P,2} = O*_P(δₙ)`.
* `leastSquares_randomDesign_nonvacuous`: an instance with genuinely random design and errors
  (Rademacher design and errors, `Θ = {0, sin/2}`, `θ̂ₙ` the exact least-squares estimator).

## Deviations

* The book's "multiple" of the variables `(θ − θ₀)(Xᵢ)eᵢ` is the fixed factor `t > 0` with
  `E e^{2Mt|e|} ≤ Λ < ∞` (sub-exponential errors, as in the book; `Λ` makes the constant
  explicit and `Λ ≥ 1` is automatic); the multiplier modulus is then divided by `t`.
* The book's "independent i.i.d. samples" `X₁, …` and `e₁, …` are encoded as i.i.d. pairs
  `Zᵢ = (Xᵢ, eᵢ)` with law `P ⊗ P_e`; the regression functions in the sieves and `θ₀` are
  assumed measurable.
* The book's `J̃_[](δ, Θₙ, L₂(P))` is replaced by the bracketing integral of the localized class
  `Θₙ,δ = {θ ∈ Θₙ : P(θ − θ₀)² < δ²}`, which is smaller (a weaker hypothesis).
* The book's `≲` are explicit: `80√(2Λ)/t` (multiplier term), `80√(2e^{8M²})` (deviation term);
  in the rate theorem `C = (80√(2Λ)/t + 80√(2e^{8M²})) C₀ (1 + C₀)` is passed to
  `boundedOuterProb_leastSquares`.
* The deviation term `𝔾ₙ(θ − θ₀)²` is not displayed in the book; it is bounded here by the same
  bracketing argument, with the bracket of width `4M(θ₂ − θ₁)` (`|(θ − θ₀)²| ≤ 2M|θ − θ₀|` and
  `(θ − θ₀)² − (c − θ₀)² = (θ − c)(θ + c − 2θ₀)`).
* The class is "uniformly bounded by `M`" for the sieve elements and for `θ₀`, which gives
  `|θ − θ₀| ≤ 2M` as used in the book's display. `L₂(P)` brackets are clamped to `[−M, M]` before
  the transfer (this does not increase their size).
* The rate is for the population `L₂(P)` distance, as in the book (Theorem 3.4.1 with `dₙ` the
  `L₂`-distance on the regression functions); the sieve element `θₙ` with
  `P(θₙ − θ₀)² ≤ δₙ²` replaces `θ₀ ∈ Θₙ`.
-/

namespace EmpiricalProcess.SievedMEstimators

open MeasureTheory Filter Topology Set
open scoped ENNReal Nat
open MEstimators (BoundedOuterProb)
open ConvexRegression

/-! ### The Bernstein-norm display (p. 449) -/

/-- `e^x − 1 − x = ∑_{m ≥ 2} x^m/m!`. -/
theorem exp_sub_one_sub_eq_tsum (x : ℝ) :
    Real.exp x - 1 - x = ∑' n : ℕ, x ^ (n + 2) / ((n + 2)! : ℝ) := by
  have hs := Real.summable_pow_div_factorial x
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  beta_reduce
  rw [← hs.sum_add_tsum_nat_add 2]
  simp [Finset.sum_range_succ]
  ring

/-- `e^{λu} − 1 − λu ≤ λ²(e^u − 1 − u)` for `0 ≤ λ ≤ 1`, `u ≥ 0` (termwise in the series). -/
theorem exp_sub_one_sub_mul_le {l u : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hu : 0 ≤ u) :
    Real.exp (l * u) - 1 - l * u ≤ l ^ 2 * (Real.exp u - 1 - u) := by
  rw [exp_sub_one_sub_eq_tsum, exp_sub_one_sub_eq_tsum, ← tsum_mul_left]
  have hs : ∀ y : ℝ, Summable fun n : ℕ => y ^ (n + 2) / ((n + 2)! : ℝ) := fun y =>
    (summable_nat_add_iff 2).2 (Real.summable_pow_div_factorial y)
  refine (hs _).tsum_le_tsum (fun n => ?_) ((hs u).mul_left _)
  rw [mul_pow, mul_div_assoc, pow_add l n 2, mul_comm (l ^ n), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : l ^ n ≤ 1 := pow_le_one₀ hl0 hl1
  have h2 : 0 ≤ u ^ (n + 2) / ((n + 2)! : ℝ) := by positivity
  nlinarith

/-- The pointwise form of the display on p. 449: for `|y| ≤ 2M`, `M ≥ 1/2`, `v ≥ 0`,
`e^{|y|v} − 1 − |y|v ≤ y² e^{2Mv}` (the series bound `|y|^m ≤ y²(2M)^{m−2}`, `m ≥ 2`, and
`(2M)^{−2} ≤ 1`). -/
theorem exp_sub_one_sub_abs_mul_le {M y v : ℝ} (hM : 1 / 2 ≤ M) (hy : |y| ≤ 2 * M)
    (hv : 0 ≤ v) : Real.exp (|y| * v) - 1 - |y| * v ≤ y ^ 2 * Real.exp (2 * M * v) := by
  have hM0 : 0 < 2 * M := by linarith
  have hl0 : 0 ≤ |y| / (2 * M) := by positivity
  have hl1 : |y| / (2 * M) ≤ 1 := by rw [div_le_one hM0]; exact hy
  have key := exp_sub_one_sub_mul_le hl0 hl1 (mul_nonneg hM0.le hv)
  have e1 : |y| / (2 * M) * (2 * M * v) = |y| * v := by field_simp
  rw [e1] at key
  have hl2 : (|y| / (2 * M)) ^ 2 ≤ y ^ 2 := by
    rw [div_pow, sq_abs]
    exact div_le_self (sq_nonneg _) (by nlinarith)
  have hφ0 : 0 ≤ Real.exp (2 * M * v) - 1 - 2 * M * v := by
    linarith [Real.add_one_le_exp (2 * M * v)]
  have hφ : Real.exp (2 * M * v) - 1 - 2 * M * v ≤ Real.exp (2 * M * v) := by
    nlinarith [mul_nonneg hM0.le hv]
  calc Real.exp (|y| * v) - 1 - |y| * v
      ≤ (|y| / (2 * M)) ^ 2 * (Real.exp (2 * M * v) - 1 - 2 * M * v) := key
    _ ≤ y ^ 2 * (Real.exp (2 * M * v) - 1 - 2 * M * v) :=
        mul_le_mul_of_nonneg_right hl2 hφ0
    _ ≤ y ^ 2 * Real.exp (2 * M * v) := mul_le_mul_of_nonneg_left hφ (sq_nonneg _)

/-- The Bernstein kernel `2(e^{|l|} − 1 − |l|)` is monotone in `|l|`. -/
theorem bernsteinKernel_one_le_of_abs_le {a b : ℝ} (h : |a| ≤ |b|) :
    bernsteinKernel 1 a ≤ bernsteinKernel 1 b := by
  unfold bernsteinKernel
  rw [one_mul, one_mul]
  have h1 := Real.add_one_le_exp (|b| - |a|)
  have h2 : Real.exp |b| = Real.exp |a| * Real.exp (|b| - |a|) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : 1 ≤ Real.exp |a| := Real.one_le_exp (abs_nonneg a)
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h)]

section Display

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- **The display on p. 449**: if `|a| ≤ 2M`, `M ≥ 1/2`, then under the product law `P ⊗ R`,
`(P ⊗ R)(e^{|a||b|} − 1 − |a||b|) ≤ P a² · R e^{2M|b|}`. With `a = θ − θ₀` and `b(e) = te`
this is the book's `P(e^{t|θ − θ₀||e|} − 1 − t|θ − θ₀||e|) ≤ P(θ − θ₀)² E e^{2Mt|e|}` for
`X` and `e` independent. -/
theorem lintegral_exp_sub_one_sub_prod_le (P : Measure 𝒳) (R : Measure 𝒴) [SFinite R]
    {M : ℝ} (hM : 1 / 2 ≤ M) {a : 𝒳 → ℝ} (ham : Measurable a) (ha : ∀ x, |a x| ≤ 2 * M)
    {b : 𝒴 → ℝ} (hbm : Measurable b) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (|a z.1| * |b z.2|) - 1 - |a z.1| * |b z.2|) ∂P.prod R ≤
      (∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂P) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (2 * M * |b y|)) ∂R := by
  have h1 : Measurable fun x => ENNReal.ofReal (a x ^ 2) := (ham.pow_const 2).ennreal_ofReal
  have h2 : Measurable fun y => ENNReal.ofReal (Real.exp (2 * M * |b y|)) :=
    (Real.measurable_exp.comp ((continuous_abs.measurable.comp hbm).const_mul _)).ennreal_ofReal
  rw [← lintegral_prod_mul h1.aemeasurable h2.aemeasurable]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (exp_sub_one_sub_abs_mul_le hM (ha z.1) (abs_nonneg _))

/-- **The Bernstein "norm" of the products** (p. 450, "the Bernstein norm of a multiple of the
variables `(θ − θ₀)(Xᵢ)eᵢ` is bounded by a multiple of the `L₂`-norm of `θ − θ₀`"): if
`|f(x, y)| ≤ |a(x)||b(y)|` with `|a| ≤ 2M`, `M ≥ 1/2`, then
`‖f‖²_{P⊗R,B} ≤ 2 P a² · R e^{2M|b|}`. -/
theorem bernsteinFunSq_prod_le (P : Measure 𝒳) (R : Measure 𝒴) [SFinite R] {M : ℝ}
    (hM : 1 / 2 ≤ M) {a : 𝒳 → ℝ} (ham : Measurable a) (ha : ∀ x, |a x| ≤ 2 * M)
    {b : 𝒴 → ℝ} (hbm : Measurable b) {f : 𝒳 × 𝒴 → ℝ} (hf : ∀ z, |f z| ≤ |a z.1| * |b z.2|) :
    bernsteinFunSq (P.prod R) f ≤
      2 * ((∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂P) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (2 * M * |b y|)) ∂R) := by
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left (lintegral_exp_sub_one_sub_prod_le P R hM ham ha hbm) zero_le)
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun z => ?_
  have hab : 0 ≤ |a z.1| * |b z.2| := by positivity
  have hk := bernsteinKernel_one_le_of_abs_le (a := f z) (b := |a z.1| * |b z.2|)
    (by rw [abs_of_nonneg hab]; exact hf z)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (hk.trans (le_of_eq ?_))
  rw [bernsteinKernel, one_mul, abs_of_nonneg hab]

end Display

/-! ### `L₂(P)` helpers -/

section L2Helpers

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- For a bounded measurable `g` under a finite measure, `∫⁻ (g²)⁺ = (∫ g²)⁺`. -/
theorem lintegral_ofReal_sq_eq_ofReal_integral (P : Measure 𝒳) [IsFiniteMeasure P]
    {g : 𝒳 → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂P = ENNReal.ofReal (∫ x, g x ^ 2 ∂P) := by
  have hint : Integrable (fun x => g x ^ 2) P := by
    refine Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => sq_nonneg (g x))).symm

/-- `∫⁻ (g²)⁺ ≤ ‖h‖²_{P,2}` when `|g| ≤ |h|`. -/
theorem lintegral_ofReal_sq_le_eLpNorm_sq (P : Measure 𝒳) {g h : 𝒳 → ℝ}
    (hh : AEStronglyMeasurable h P) (hgh : ∀ x, |g x| ≤ |h x|) :
    ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂P ≤ eLpNorm h 2 P ^ 2 := by
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hh
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at h2
  rw [h2]
  refine lintegral_mono fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), ← sq_abs]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hgh x) 2)

end L2Helpers

/-! ### Clamping to `[−M, M]` -/

/-- The clamp `y ↦ max (−M) (min y M)` onto `[−M, M]`. -/
noncomputable def clampSym (M y : ℝ) : ℝ := max (-M) (min y M)

theorem clampSym_mono (M : ℝ) : Monotone (clampSym M) :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem abs_clampSym_le {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : |clampSym M y| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clampSym_of_abs_le {M y : ℝ} (hy : |y| ≤ M) : clampSym M y = y := by
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  rw [clampSym, min_eq_left h2, max_eq_right h1]

theorem clampSym_sub_le {M a b : ℝ} (h : a ≤ b) : clampSym M b - clampSym M a ≤ b - a := by
  simp only [clampSym, max_def, min_def]
  split_ifs <;> linarith

theorem measurable_clampSym_comp {𝒳 : Type*} [MeasurableSpace 𝒳] (M : ℝ) {f : 𝒳 → ℝ}
    (hf : Measurable f) : Measurable fun x => clampSym M (f x) :=
  measurable_const.max (hf.min measurable_const)

/-! ### Transfer of brackets -/

/-- Under a probability measure, `R e^{c|y|} ≤ Λ` with `c ≥ 0` forces `Λ ≥ 1`. -/
theorem one_le_of_lintegral_exp_le (R : Measure ℝ) [IsProbabilityMeasure R] {c Λ : ℝ}
    (hc : 0 ≤ c) (h : ∫⁻ y, ENNReal.ofReal (Real.exp (c * |y|)) ∂R ≤ ENNReal.ofReal Λ) :
    1 ≤ Λ := by
  have h1 : (1 : ℝ≥0∞) ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (c * |y|)) ∂R := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂R := by simp
      _ ≤ _ := lintegral_mono fun y => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  exact ENNReal.one_le_ofReal.1 (h1.trans h)

/-- `|A e⁺ − B e⁻| ≤ C|e|` for `|A|, |B| ≤ C`. -/
theorem abs_mul_posPart_sub_mul_negPart_le {A B C e : ℝ} (hA : |A| ≤ C) (hB : |B| ≤ C) :
    |A * max e 0 - B * max (-e) 0| ≤ C * |e| := by
  rcases le_total 0 e with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), mul_zero, sub_zero, abs_mul,
      abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_right hA h
  · rw [max_eq_right h, max_eq_left (by linarith), mul_zero, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ -e), abs_of_nonpos h]
    exact mul_le_mul_of_nonneg_right hB (by linarith)

/-- A function dominated by `|a(x)||b(y)|` with `|a| ≤ 2M` and `R e^{2M|b|} < ∞` has finite
Bernstein "norm" under `P ⊗ R`, `P` finite. -/
theorem bernsteinFun_lt_top_of_prod_le {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (P : Measure 𝒳) [IsFiniteMeasure P] (R : Measure 𝒴) [SFinite R] {M : ℝ} (hM : 1 / 2 ≤ M)
    {a : 𝒳 → ℝ} (ham : Measurable a) (ha : ∀ x, |a x| ≤ 2 * M) {b : 𝒴 → ℝ}
    (hbm : Measurable b) (hb : ∫⁻ y, ENNReal.ofReal (Real.exp (2 * M * |b y|)) ∂R < ⊤)
    {f : 𝒳 × 𝒴 → ℝ} (hf : ∀ z, |f z| ≤ |a z.1| * |b z.2|) : bernsteinFun (P.prod R) f < ⊤ := by
  have hsq := bernsteinFunSq_prod_le P R hM ham ha hbm hf
  have ha2 : ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂P < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      (show a x ^ 2 ≤ (2 * M) ^ 2 by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha x) 2)) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hfin : bernsteinFunSq (P.prod R) f < ⊤ :=
    lt_of_le_of_lt hsq (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top ha2 hb))
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne

section Transfer

/-- A bracket map: if every admissible bracket of size `< ε₂` for `F` is sent by `Φ` to an
admissible bracket of size `< ε₁`, and `Φ(l, u)` brackets `T f` whenever `[l, u]` brackets
`f ∈ F`, then `N₁(ε₁, T(F)) ≤ N₂(ε₂, F)`. -/
theorem bracketingNumber_image_le {α γ : Type*} {adm₁ : (α → ℝ) → (α → ℝ) → Prop}
    {size₁ : (α → ℝ) → (α → ℝ) → ℝ≥0∞} {adm₂ : (γ → ℝ) → (γ → ℝ) → Prop}
    {size₂ : (γ → ℝ) → (γ → ℝ) → ℝ≥0∞} {ε₁ ε₂ : ℝ≥0∞} (F : Set (γ → ℝ))
    (T : (γ → ℝ) → (α → ℝ)) (Φ : (γ → ℝ) → (γ → ℝ) → (α → ℝ) × (α → ℝ))
    (hΦ : ∀ l u, adm₂ l u → l ≤ u → size₂ l u < ε₂ →
      adm₁ (Φ l u).1 (Φ l u).2 ∧ (Φ l u).1 ≤ (Φ l u).2 ∧ size₁ (Φ l u).1 (Φ l u).2 < ε₁)
    (hmem : ∀ l u, adm₂ l u → l ≤ u → ∀ f ∈ F, l ≤ f → f ≤ u →
      (Φ l u).1 ≤ T f ∧ T f ≤ (Φ l u).2) :
    bracketingNumber adm₁ size₁ ε₁ (T '' F) ≤ bracketingNumber adm₂ size₂ ε₂ F := by
  refine le_iInf₂ fun n ⟨b, hb⟩ => iInf₂_le_of_le n
    ⟨fun i => Φ (b i).1 (b i).2, fun i => hΦ _ _ (hb.1 i).1 (hb.1 i).2.1 (hb.1 i).2.2, ?_⟩ le_rfl
  rintro g ⟨f, hf, rfl⟩
  obtain ⟨i, hl, hu⟩ := hb.2 f hf
  exact ⟨i, hmem _ _ (hb.1 i).1 (hb.1 i).2.1 f hf hl hu⟩

/-- Comparison of bracketing integrals across two bracketing structures on possibly different
domains: if `N₁(κε, F₁) ≤ N₂(ε, F₂)` for `ε > 0`, then `J̃₁(κδ, F₁) ≤ κ J̃₂(δ, F₂)`. -/
theorem bracketingIntegral_le_mul_of_bracketingNumber_le {α γ : Type*}
    {adm₁ : (α → ℝ) → (α → ℝ) → Prop} {size₁ : (α → ℝ) → (α → ℝ) → ℝ≥0∞}
    {adm₂ : (γ → ℝ) → (γ → ℝ) → Prop} {size₂ : (γ → ℝ) → (γ → ℝ) → ℝ≥0∞}
    {F₁ : Set (α → ℝ)} {F₂ : Set (γ → ℝ)} {κ : ℝ} (hκ : 0 < κ)
    (hN : ∀ ε : ℝ, 0 < ε → bracketingNumber adm₁ size₁ (ENNReal.ofReal (κ * ε)) F₁ ≤
      bracketingNumber adm₂ size₂ (ENNReal.ofReal ε) F₂) (δ : ℝ) :
    bracketingIntegral adm₁ size₁ (κ * δ) F₁ ≤
      ENNReal.ofReal κ * bracketingIntegral adm₂ size₂ δ F₂ := by
  unfold bracketingIntegral
  rw [setLIntegral_Ioc_mul _ hκ δ]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact setLIntegral_mono' measurableSet_Ioc fun s hs => entropyIntegrand_mono (hN s hs.1)

variable {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
  (Pe : Measure ℝ) [IsProbabilityMeasure Pe]

/-- **The bracket transfer for the products** (p. 450): an `L₂(P)` bracket `[l, u]` for `θ`,
clamped to `[−M, M]` (`l', u'`), gives the bracket
`[t((l' − θ₀)e⁺ − (u' − θ₀)e⁻), t((u' − θ₀)e⁺ − (l' − θ₀)e⁻)]` for `t(θ − θ₀)e` (the book's
`[θ₁e⁺ − θ₂e⁻, θ₂e⁺ − θ₁e⁻]`), of Bernstein size `‖t(u' − l')|e|‖_{P⊗P_e,B} < √(2Λ) ε` by
`bernsteinFunSq_prod_le`. Hence `N_[](√(2Λ) ε, {t(θ − θ₀)e}, ‖·‖_B) ≤ N_[](ε, F, L₂(P))` for
a class `F` of functions bounded by `M`. -/
theorem bracketingNumber_mulError_le {M t Λ : ℝ} (hM : 1 / 2 ≤ M) (ht : 0 < t)
    (hexp : ∫⁻ y, ENNReal.ofReal (Real.exp (2 * M * t * |y|)) ∂Pe ≤ ENNReal.ofReal Λ)
    {θ0 : 𝒳 → ℝ} (hθ0m : Measurable θ0) (hθ0 : ∀ x, |θ0 x| ≤ M) {F : Set (𝒳 → ℝ)}
    (hF : ∀ θ ∈ F, ∀ x, |θ x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber (BernsteinAdmissible (P.prod Pe)) (bernsteinBracketSize (P.prod Pe))
        (ENNReal.ofReal (Real.sqrt (2 * Λ) * ε))
        ((fun θ (z : 𝒳 × ℝ) => t * (θ z.1 - θ0 z.1) * z.2) '' F) ≤
      l2BracketingNumber P (ENNReal.ofReal ε) F := by
  have hM0 : 0 ≤ M := by linarith
  have hexp' : ∫⁻ y, ENNReal.ofReal (Real.exp (2 * M * |t * y|)) ∂Pe ≤ ENNReal.ofReal Λ := by
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) hexp
    rw [abs_mul, abs_of_pos ht, ← mul_assoc]
  have hΛ1 : 1 ≤ Λ := one_le_of_lintegral_exp_le Pe (by positivity) hexp
  have hK2 : Real.sqrt (2 * Λ) ^ 2 = 2 * Λ := Real.sq_sqrt (by linarith)
  have hbm : Measurable fun y : ℝ => t * y := measurable_const.mul measurable_id
  unfold l2BracketingNumber
  refine bracketingNumber_image_le F _ (fun l u =>
    (fun z => t * ((clampSym M (l z.1) - θ0 z.1) * max z.2 0 -
      (clampSym M (u z.1) - θ0 z.1) * max (-z.2) 0),
     fun z => t * ((clampSym M (u z.1) - θ0 z.1) * max z.2 0 -
      (clampSym M (l z.1) - θ0 z.1) * max (-z.2) 0))) ?_ ?_
  · rintro l u ⟨hlm, hum, -, -⟩ hlu hsize
    have hl' : Measurable fun z : 𝒳 × ℝ => clampSym M (l z.1) :=
      (measurable_clampSym_comp M hlm).comp measurable_fst
    have hu' : Measurable fun z : 𝒳 × ℝ => clampSym M (u z.1) :=
      (measurable_clampSym_comp M hum).comp measurable_fst
    have hθ' : Measurable fun z : 𝒳 × ℝ => θ0 z.1 := hθ0m.comp measurable_fst
    have hp : Measurable fun z : 𝒳 × ℝ => max z.2 0 := measurable_snd.max measurable_const
    have hn : Measurable fun z : 𝒳 × ℝ => max (-z.2) 0 := measurable_snd.neg.max measurable_const
    have hcl : ∀ v, |clampSym M v| ≤ M := abs_clampSym_le hM0
    have hd : ∀ v x, |clampSym M v - θ0 x| ≤ 2 * M := fun v x => by
      have := hcl v; have := hθ0 x
      rw [abs_le] at *; constructor <;> linarith
    have hend : ∀ v w : 𝒳 → ℝ, bernsteinFun (P.prod Pe) (fun z => t * ((clampSym M (v z.1) -
        θ0 z.1) * max z.2 0 - (clampSym M (w z.1) - θ0 z.1) * max (-z.2) 0)) < ⊤ := by
      intro v w
      refine bernsteinFun_lt_top_of_prod_le P Pe hM (a := fun _ => 2 * M) measurable_const
        (fun _ => by rw [abs_of_nonneg (by linarith)]) hbm (lt_of_le_of_lt hexp'
          ENNReal.ofReal_lt_top) fun z => ?_
      rw [abs_mul, abs_of_pos ht, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * M), abs_mul,
        abs_of_pos ht]
      have := abs_mul_posPart_sub_mul_negPart_le (e := z.2) (hd (v z.1) z.1) (hd (w z.1) z.1)
      nlinarith [abs_nonneg z.2]
    refine ⟨⟨(measurable_const.mul (((hl'.sub hθ').mul hp).sub ((hu'.sub hθ').mul hn))),
      (measurable_const.mul (((hu'.sub hθ').mul hp).sub ((hl'.sub hθ').mul hn))), hend l u,
      hend u l⟩, fun z => ?_, ?_⟩
    · have h1 : clampSym M (l z.1) ≤ clampSym M (u z.1) := clampSym_mono M (hlu z.1)
      have h2 : 0 ≤ max z.2 0 := le_max_right _ _
      have h3 : 0 ≤ max (-z.2) 0 := le_max_right _ _
      have : 0 ≤ t * ((clampSym M (u z.1) - clampSym M (l z.1)) * (max z.2 0 + max (-z.2) 0)) :=
        mul_nonneg ht.le (mul_nonneg (by linarith) (by linarith))
      linarith
    · have hsub : ∀ x, |clampSym M (u x) - clampSym M (l x)| ≤ |u x - l x| := fun x => by
        have h1 := clampSym_mono M (hlu x)
        have h2 := clampSym_sub_le (M := M) (hlu x)
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hlu x])]
        exact h2
      have hw : ∀ x, |clampSym M (u x) - clampSym M (l x)| ≤ 2 * M := fun x => by
        have := hcl (u x); have := hcl (l x)
        rw [abs_le] at *; constructor <;> linarith
      have hsq := bernsteinFunSq_prod_le P Pe hM
        (a := fun x => clampSym M (u x) - clampSym M (l x))
        ((measurable_clampSym_comp M hum).sub (measurable_clampSym_comp M hlm)) hw hbm
        (f := (fun z => t * ((clampSym M (u z.1) - θ0 z.1) * max z.2 0 -
          (clampSym M (l z.1) - θ0 z.1) * max (-z.2) 0)) - (fun z => t * ((clampSym M (l z.1) -
            θ0 z.1) * max z.2 0 - (clampSym M (u z.1) - θ0 z.1) * max (-z.2) 0)))
        (fun z => le_of_eq (by
          rw [Pi.sub_apply,
            show t * ((clampSym M (u z.1) - θ0 z.1) * max z.2 0 - (clampSym M (l z.1) - θ0 z.1) *
              max (-z.2) 0) - t * ((clampSym M (l z.1) - θ0 z.1) * max z.2 0 -
              (clampSym M (u z.1) - θ0 z.1) * max (-z.2) 0) = (clampSym M (u z.1) -
              clampSym M (l z.1)) * (t * |z.2|) by
                rw [← max_zero_add_max_neg_zero_eq_abs_self z.2]; ring,
            abs_mul, abs_mul t |z.2|, abs_mul t z.2, abs_abs]))
      have hL2 := lintegral_ofReal_sq_le_eLpNorm_sq P (hum.sub hlm).aestronglyMeasurable hsub
      have hlt : eLpNorm (u - l) 2 P ^ 2 < ENNReal.ofReal ε ^ 2 :=
        ENNReal.pow_lt_pow_left two_ne_zero hsize
      have hΛ0 : ENNReal.ofReal Λ ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
      unfold bernsteinBracketSize
      rw [bernsteinFun_lt_ofReal_iff _ _ (by positivity)]
      calc bernsteinFunSq (P.prod Pe) _ ≤ _ := hsq
        _ ≤ 2 * (eLpNorm (u - l) 2 P ^ 2 * ENNReal.ofReal Λ) := by gcongr
        _ < 2 * (ENNReal.ofReal ε ^ 2 * ENNReal.ofReal Λ) := by
            refine (ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)).2 ?_
            exact ENNReal.mul_lt_mul_left hΛ0 ENNReal.ofReal_ne_top hlt
        _ = ENNReal.ofReal ((Real.sqrt (2 * Λ) * ε) ^ 2) := by
            rw [← ENNReal.ofReal_pow hε.le, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), mul_pow, hK2]
            ring_nf
  · intro l u _ _ θ hθ hl hu
    have hθM := hF θ hθ
    constructor
    · intro z
      have h1 : clampSym M (l z.1) ≤ θ z.1 := by
        rw [← clampSym_of_abs_le (hθM z.1)]; exact clampSym_mono M (hl z.1)
      have h2 : 0 ≤ max z.2 0 := le_max_right _ _
      have h3 : 0 ≤ max (-z.2) 0 := le_max_right _ _
      have hb : θ z.1 ≤ clampSym M (u z.1) := by
        rw [← clampSym_of_abs_le (hθM z.1)]; exact clampSym_mono M (hu z.1)
      have he : z.2 = max z.2 0 - max (-z.2) 0 := by
        rcases le_total 0 z.2 with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      have key : (clampSym M (l z.1) - θ0 z.1) * max z.2 0 -
          (clampSym M (u z.1) - θ0 z.1) * max (-z.2) 0 ≤ (θ z.1 - θ0 z.1) * z.2 := by
        have hz : (θ z.1 - θ0 z.1) * z.2 = (θ z.1 - θ0 z.1) * max z.2 0 -
            (θ z.1 - θ0 z.1) * max (-z.2) 0 := by
          rw [← mul_sub, ← he]
        rw [hz]
        nlinarith [mul_nonneg (sub_nonneg.2 h1) h2, mul_nonneg (sub_nonneg.2 hb) h3]
      show t * _ ≤ t * (θ z.1 - θ0 z.1) * z.2
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left key ht.le
    · intro z
      have h1 : clampSym M (l z.1) ≤ θ z.1 := by
        rw [← clampSym_of_abs_le (hθM z.1)]; exact clampSym_mono M (hl z.1)
      have h2 : 0 ≤ max z.2 0 := le_max_right _ _
      have h3 : 0 ≤ max (-z.2) 0 := le_max_right _ _
      have hb : θ z.1 ≤ clampSym M (u z.1) := by
        rw [← clampSym_of_abs_le (hθM z.1)]; exact clampSym_mono M (hu z.1)
      have he : z.2 = max z.2 0 - max (-z.2) 0 := by
        rcases le_total 0 z.2 with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      have key : (θ z.1 - θ0 z.1) * z.2 ≤ (clampSym M (u z.1) - θ0 z.1) * max z.2 0 -
          (clampSym M (l z.1) - θ0 z.1) * max (-z.2) 0 := by
        have hz : (θ z.1 - θ0 z.1) * z.2 = (θ z.1 - θ0 z.1) * max z.2 0 -
            (θ z.1 - θ0 z.1) * max (-z.2) 0 := by
          rw [← mul_sub, ← he]
        rw [hz]
        nlinarith [mul_nonneg (sub_nonneg.2 h1) h3, mul_nonneg (sub_nonneg.2 hb) h2]
      show t * (θ z.1 - θ0 z.1) * z.2 ≤ t * _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left key ht.le

/-- **The bracket transfer for the deviation term** (not displayed in the book): an `L₂(P)`
bracket `[l, u]` for `θ`, clamped to `[−M, M]` (`l', u'`, midpoint `c`), gives the bracket
`[(c − θ₀)² − 2M(u' − l'), (c − θ₀)² + 2M(u' − l')]` for `(θ − θ₀)²`, since
`(θ − θ₀)² − (c − θ₀)² = (θ − c)(θ + c − 2θ₀)`; its width `4M(u' − l')` has Bernstein size
`< √(2e^{8M²}) ε` by `bernsteinFunSq_prod_le`. Hence
`N_[](√(2e^{8M²}) ε, {(θ − θ₀)²}, ‖·‖_B) ≤ N_[](ε, F, L₂(P))` for a class bounded by `M`. -/
theorem bracketingNumber_sqDev_le {M : ℝ} (hM : 1 / 2 ≤ M) {θ0 : 𝒳 → ℝ}
    (hθ0m : Measurable θ0) (hθ0 : ∀ x, |θ0 x| ≤ M) {F : Set (𝒳 → ℝ)}
    (hF : ∀ θ ∈ F, ∀ x, |θ x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber (BernsteinAdmissible (P.prod Pe)) (bernsteinBracketSize (P.prod Pe))
        (ENNReal.ofReal (Real.sqrt (2 * Real.exp (8 * M ^ 2)) * ε))
        ((fun θ (z : 𝒳 × ℝ) => (θ z.1 - θ0 z.1) ^ 2) '' F) ≤
      l2BracketingNumber P (ENNReal.ofReal ε) F := by
  have hM0 : 0 ≤ M := by linarith
  have hE : 0 < Real.exp (8 * M ^ 2) := Real.exp_pos _
  have hK2 : Real.sqrt (2 * Real.exp (8 * M ^ 2)) ^ 2 = 2 * Real.exp (8 * M ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hc : Measurable fun _ : ℝ => 4 * M := measurable_const
  have hexpc : ∫⁻ y, ENNReal.ofReal (Real.exp (2 * M * |(fun _ : ℝ => 4 * M) y|)) ∂Pe =
      ENNReal.ofReal (Real.exp (8 * M ^ 2)) := by
    rw [lintegral_const, measure_univ, mul_one, abs_of_nonneg (by linarith)]
    congr 2; ring
  have hcl : ∀ v, |clampSym M v| ≤ M := abs_clampSym_le hM0
  unfold l2BracketingNumber
  refine bracketingNumber_image_le F _ (fun l u =>
    (fun z => ((clampSym M (l z.1) + clampSym M (u z.1)) / 2 - θ0 z.1) ^ 2 -
      2 * M * (clampSym M (u z.1) - clampSym M (l z.1)),
     fun z => ((clampSym M (l z.1) + clampSym M (u z.1)) / 2 - θ0 z.1) ^ 2 +
      2 * M * (clampSym M (u z.1) - clampSym M (l z.1)))) ?_ ?_
  · rintro l u ⟨hlm, hum, -, -⟩ hlu hsize
    have hl' : Measurable fun z : 𝒳 × ℝ => clampSym M (l z.1) :=
      (measurable_clampSym_comp M hlm).comp measurable_fst
    have hu' : Measurable fun z : 𝒳 × ℝ => clampSym M (u z.1) :=
      (measurable_clampSym_comp M hum).comp measurable_fst
    have hθ' : Measurable fun z : 𝒳 × ℝ => θ0 z.1 := hθ0m.comp measurable_fst
    have hA : ∀ x, ((clampSym M (l x) + clampSym M (u x)) / 2 - θ0 x) ^ 2 ≤ 4 * M ^ 2 :=
      fun x => by
        have h1 := hcl (l x); have h2 := hcl (u x); have h3 := hθ0 x
        rw [abs_le] at h1 h2 h3
        nlinarith
    have hB : ∀ x, 0 ≤ 2 * M * (clampSym M (u x) - clampSym M (l x)) ∧
        2 * M * (clampSym M (u x) - clampSym M (l x)) ≤ 4 * M ^ 2 := fun x => by
      have h1 := hcl (l x); have h2 := hcl (u x); have h0 := clampSym_mono M (hlu x)
      rw [abs_le] at h1 h2
      constructor <;> nlinarith
    have hfin : ∀ f : 𝒳 × ℝ → ℝ, (∀ z, |f z| ≤ 8 * M ^ 2) → bernsteinFun (P.prod Pe) f < ⊤ :=
      fun f hf => bernsteinFun_lt_top_of_prod_le P Pe hM (a := fun _ => 2 * M) measurable_const
        (fun _ => by rw [abs_of_nonneg (by linarith)]) hc
        (by rw [hexpc]; exact ENNReal.ofReal_lt_top)
        fun z => by
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * M),
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * M)]
          nlinarith [hf z]
    have hmid : Measurable fun z : 𝒳 × ℝ =>
        ((clampSym M (l z.1) + clampSym M (u z.1)) / 2 - θ0 z.1) ^ 2 :=
      (((hl'.add hu').div_const 2).sub hθ').pow_const 2
    have hwid : Measurable fun z : 𝒳 × ℝ => 2 * M * (clampSym M (u z.1) - clampSym M (l z.1)) :=
      measurable_const.mul (hu'.sub hl')
    refine ⟨⟨hmid.sub hwid, hmid.add hwid, hfin _ fun z => ?_, hfin _ fun z => ?_⟩,
      fun z => ?_, ?_⟩
    · have := hA z.1; have := hB z.1
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((clampSym M (l z.1) +
        clampSym M (u z.1)) / 2 - θ0 z.1)]
    · have := hA z.1; have := hB z.1
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((clampSym M (l z.1) +
        clampSym M (u z.1)) / 2 - θ0 z.1)]
    · have := (hB z.1).1
      linarith
    · have hsub : ∀ x, |clampSym M (u x) - clampSym M (l x)| ≤ |u x - l x| := fun x => by
        have h1 := clampSym_mono M (hlu x)
        have h2 := clampSym_sub_le (M := M) (hlu x)
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hlu x])]
        exact h2
      have hw : ∀ x, |clampSym M (u x) - clampSym M (l x)| ≤ 2 * M := fun x => by
        have := hcl (u x); have := hcl (l x)
        rw [abs_le] at *; constructor <;> linarith
      have hsq := bernsteinFunSq_prod_le P Pe hM
        (a := fun x => clampSym M (u x) - clampSym M (l x))
        ((measurable_clampSym_comp M hum).sub (measurable_clampSym_comp M hlm)) hw hc
        (f := (fun z => ((clampSym M (l z.1) + clampSym M (u z.1)) / 2 - θ0 z.1) ^ 2 +
          2 * M * (clampSym M (u z.1) - clampSym M (l z.1))) -
          (fun z => ((clampSym M (l z.1) + clampSym M (u z.1)) / 2 - θ0 z.1) ^ 2 -
          2 * M * (clampSym M (u z.1) - clampSym M (l z.1))))
        (fun z => le_of_eq (by
          rw [Pi.sub_apply, show ((clampSym M (l z.1) + clampSym M (u z.1)) / 2 - θ0 z.1) ^ 2 +
              2 * M * (clampSym M (u z.1) - clampSym M (l z.1)) -
              (((clampSym M (l z.1) + clampSym M (u z.1)) / 2 - θ0 z.1) ^ 2 -
              2 * M * (clampSym M (u z.1) - clampSym M (l z.1))) =
              (clampSym M (u z.1) - clampSym M (l z.1)) * (4 * M) by ring, abs_mul]))
      rw [hexpc] at hsq
      have hL2 := lintegral_ofReal_sq_le_eLpNorm_sq P (hum.sub hlm).aestronglyMeasurable hsub
      have hlt : eLpNorm (u - l) 2 P ^ 2 < ENNReal.ofReal ε ^ 2 :=
        ENNReal.pow_lt_pow_left two_ne_zero hsize
      have hE0 : ENNReal.ofReal (Real.exp (8 * M ^ 2)) ≠ 0 := (ENNReal.ofReal_pos.2 hE).ne'
      unfold bernsteinBracketSize
      rw [bernsteinFun_lt_ofReal_iff _ _ (by positivity)]
      calc bernsteinFunSq (P.prod Pe) _ ≤ _ := hsq
        _ ≤ 2 * (eLpNorm (u - l) 2 P ^ 2 * ENNReal.ofReal (Real.exp (8 * M ^ 2))) := by gcongr
        _ < 2 * (ENNReal.ofReal ε ^ 2 * ENNReal.ofReal (Real.exp (8 * M ^ 2))) := by
            refine (ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)).2 ?_
            exact ENNReal.mul_lt_mul_left hE0 ENNReal.ofReal_ne_top hlt
        _ = ENNReal.ofReal ((Real.sqrt (2 * Real.exp (8 * M ^ 2)) * ε) ^ 2) := by
            rw [← ENNReal.ofReal_pow hε.le, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), mul_pow, hK2]
            ring_nf
  · intro l u _ _ θ hθ hl hu
    have hθM := hF θ hθ
    have key : ∀ z : 𝒳 × ℝ, |(θ z.1 - θ0 z.1) ^ 2 -
        ((clampSym M (l z.1) + clampSym M (u z.1)) / 2 - θ0 z.1) ^ 2| ≤
        2 * M * (clampSym M (u z.1) - clampSym M (l z.1)) := fun z => by
      have h1 : clampSym M (l z.1) ≤ θ z.1 := by
        rw [← clampSym_of_abs_le (hθM z.1)]; exact clampSym_mono M (hl z.1)
      have h2 : θ z.1 ≤ clampSym M (u z.1) := by
        rw [← clampSym_of_abs_le (hθM z.1)]; exact clampSym_mono M (hu z.1)
      have a1 := hcl (l z.1); have a2 := hcl (u z.1); have a3 := hθ0 z.1; have a4 := hθM z.1
      rw [abs_le] at a1 a2 a3 a4
      have q1 : 0 ≤ 4 * M + (θ z.1 + (clampSym M (l z.1) + clampSym M (u z.1)) / 2 -
        2 * θ0 z.1) := by linarith
      have q2 : 0 ≤ 4 * M - (θ z.1 + (clampSym M (l z.1) + clampSym M (u z.1)) / 2 -
        2 * θ0 z.1) := by linarith
      rw [abs_le]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 h2) q2, mul_nonneg (sub_nonneg.2 h1) q1]
      · nlinarith [mul_nonneg (sub_nonneg.2 h2) q1, mul_nonneg (sub_nonneg.2 h1) q2]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · have := (abs_le.1 (key z)).1
      show _ - _ ≤ (θ z.1 - θ0 z.1) ^ 2
      linarith
    · have := (abs_le.1 (key z)).2
      show (θ z.1 - θ0 z.1) ^ 2 ≤ _ + _
      linarith

/-- `J̃_[](√(2Λ) δ, {t(θ − θ₀)e}, ‖·‖_{P⊗P_e,B}) ≤ √(2Λ) J̃_[](δ, F, L₂(P))` (from
`bracketingNumber_mulError_le` by the change of variables `ε ↦ √(2Λ) ε`). -/
theorem bBracketingIntegral_mulError_le {M t Λ : ℝ} (hM : 1 / 2 ≤ M) (ht : 0 < t)
    (hexp : ∫⁻ y, ENNReal.ofReal (Real.exp (2 * M * t * |y|)) ∂Pe ≤ ENNReal.ofReal Λ)
    {θ0 : 𝒳 → ℝ} (hθ0m : Measurable θ0) (hθ0 : ∀ x, |θ0 x| ≤ M) {F : Set (𝒳 → ℝ)}
    (hF : ∀ θ ∈ F, ∀ x, |θ x| ≤ M) (δ : ℝ) :
    bBracketingIntegral (P.prod Pe) (Real.sqrt (2 * Λ) * δ)
        ((fun θ (z : 𝒳 × ℝ) => t * (θ z.1 - θ0 z.1) * z.2) '' F) ≤
      ENNReal.ofReal (Real.sqrt (2 * Λ)) * l2BracketingIntegral P δ F := by
  have h2Mt : 0 < 2 * M * t := mul_pos (by linarith) ht
  have hΛ1 : 1 ≤ Λ := one_le_of_lintegral_exp_le Pe h2Mt.le hexp
  exact bracketingIntegral_le_mul_of_bracketingNumber_le (Real.sqrt_pos.2 (by linarith))
    (fun ε hε => bracketingNumber_mulError_le P Pe hM ht hexp hθ0m hθ0 hF hε) δ

/-- `J̃_[](√(2e^{8M²}) δ, {(θ − θ₀)²}, ‖·‖_{P⊗P_e,B}) ≤ √(2e^{8M²}) J̃_[](δ, F, L₂(P))` (from
`bracketingNumber_sqDev_le`). -/
theorem bBracketingIntegral_sqDev_le {M : ℝ} (hM : 1 / 2 ≤ M) {θ0 : 𝒳 → ℝ}
    (hθ0m : Measurable θ0) (hθ0 : ∀ x, |θ0 x| ≤ M) {F : Set (𝒳 → ℝ)}
    (hF : ∀ θ ∈ F, ∀ x, |θ x| ≤ M) (δ : ℝ) :
    bBracketingIntegral (P.prod Pe) (Real.sqrt (2 * Real.exp (8 * M ^ 2)) * δ)
        ((fun θ (z : 𝒳 × ℝ) => (θ z.1 - θ0 z.1) ^ 2) '' F) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.exp (8 * M ^ 2))) * l2BracketingIntegral P δ F :=
  bracketingIntegral_le_mul_of_bracketingNumber_le
    (Real.sqrt_pos.2 (by positivity))
    (fun ε hε => bracketingNumber_sqDev_le P Pe hM hθ0m hθ0 hF hε) δ

end Transfer

/-! ### The moduli as empirical processes of the pairs `(Xᵢ, eᵢ)` -/

section Moduli

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- For mean-zero errors, `√n |⟨e, θ − θ₀⟩ₙ| = t⁻¹ |𝔾ₙ(t(θ − θ₀)e)|` for the empirical process
of the pairs `zᵢ = (xᵢ, eᵢ)` under `P ⊗ P_e`; hence the multiplier supremum is at most
`t⁻¹ ‖𝔾ₙ‖` over the class of products. -/
theorem multSup_le_empProcSup (P : Measure 𝒳) [SFinite P] (Pe : Measure ℝ) [SFinite Pe]
    (hmean : ∫ y, y ∂Pe = 0) (S : Set (𝒳 → ℝ)) (d : (𝒳 → ℝ) → ℝ) (θ0 : 𝒳 → ℝ) {t : ℝ}
    (ht : 0 < t) {n : ℕ} (z : Fin n → 𝒳 × ℝ) (δ : ℝ) :
    multSup S d (Real.sqrt n) (fun i => (z i).1) (fun i => (z i).2) θ0 δ ≤
      ENNReal.ofReal t⁻¹ * empProcSup (P.prod Pe)
        ((fun θ (w : 𝒳 × ℝ) => t * (θ w.1 - θ0 w.1) * w.2) '' {θ | θ ∈ S ∧ d θ < δ}) z := by
  refine iSup₂_le fun θ hθ => ?_
  have hint : ∫ w, t * (θ w.1 - θ0 w.1) * w.2 ∂(P.prod Pe) = 0 := by
    have := integral_prod_mul (μ := P) (ν := Pe) (fun x => t * (θ x - θ0 x)) (fun y => y)
    rw [this, hmean, mul_zero]
  have hep : empProc (P.prod Pe) (fun w => t * (θ w.1 - θ0 w.1) * w.2) z =
      t * (Real.sqrt n * empInner (fun i => (z i).1) (fun i => (z i).2)
        (fun x => θ x - θ0 x)) := by
    rw [empProc_eq_sqrt_mul, hint, sub_zero]
    simp only [empInner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have heq : Real.sqrt n * |empInner (fun i => (z i).1) (fun i => (z i).2)
      (fun x => θ x - θ0 x)| =
      t⁻¹ * |empProc (P.prod Pe) (fun w => t * (θ w.1 - θ0 w.1) * w.2) z| := by
    rw [hep, abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg (Real.sqrt_nonneg _)]
    field_simp
  rw [heq, ENNReal.ofReal_mul (inv_nonneg.2 ht.le)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have hmem : (fun w : 𝒳 × ℝ => t * (θ w.1 - θ0 w.1) * w.2) ∈
      (fun θ (w : 𝒳 × ℝ) => t * (θ w.1 - θ0 w.1) * w.2) '' {θ | θ ∈ S ∧ d θ < δ} :=
    ⟨θ, hθ, rfl⟩
  unfold empProcSup
  exact le_iSup₂ (f := fun f (_ : f ∈ (fun θ (w : 𝒳 × ℝ) => t * (θ w.1 - θ0 w.1) * w.2) ''
    {θ | θ ∈ S ∧ d θ < δ}) => ENNReal.ofReal |empProc (P.prod Pe) f z|) _ hmem

/-- `√n |ℙₙ(θ − θ₀)² − P(θ − θ₀)²| = |𝔾ₙ(θ − θ₀)²|` for the empirical process of the pairs
under `P ⊗ P_e`; hence the deviation supremum is at most `‖𝔾ₙ‖` over the class of squares. -/
theorem devSup_le_empProcSup (P : Measure 𝒳) [SFinite P] (Pe : Measure ℝ)
    [IsProbabilityMeasure Pe]
    (S : Set (𝒳 → ℝ)) (d : (𝒳 → ℝ) → ℝ) (θ0 : 𝒳 → ℝ) {n : ℕ} (z : Fin n → 𝒳 × ℝ) (δ : ℝ) :
    devSup S d (Real.sqrt n) (fun i => (z i).1) (fun θ => ∫ x, (θ x - θ0 x) ^ 2 ∂P) θ0 δ ≤
      empProcSup (P.prod Pe)
        ((fun θ (w : 𝒳 × ℝ) => (θ w.1 - θ0 w.1) ^ 2) '' {θ | θ ∈ S ∧ d θ < δ}) z := by
  refine iSup₂_le fun θ hθ => ?_
  have hint : ∫ w, (θ w.1 - θ0 w.1) ^ 2 ∂(P.prod Pe) = ∫ x, (θ x - θ0 x) ^ 2 ∂P := by
    have := integral_prod_mul (μ := P) (ν := Pe) (fun x => (θ x - θ0 x) ^ 2) (fun _ => (1 : ℝ))
    simpa using this
  have heq : Real.sqrt n * |empSq (fun i => (z i).1) θ θ0 - ∫ x, (θ x - θ0 x) ^ 2 ∂P| =
      |empProc (P.prod Pe) (fun w => (θ w.1 - θ0 w.1) ^ 2) z| := by
    rw [empProc_eq_sqrt_mul, hint, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  rw [heq]
  exact le_iSup₂_of_le (f := fun f (_ : f ∈ ((fun θ (w : 𝒳 × ℝ) => (θ w.1 - θ0 w.1) ^ 2) ''
    {θ | θ ∈ S ∧ d θ < δ})) => ENNReal.ofReal |empProc (P.prod Pe) f z|) _
    (mem_image_of_mem _ (show θ ∈ {θ | θ ∈ S ∧ d θ < δ} from hθ)) le_rfl

end Moduli

/-! ### The modulus bounds (display on p. 450) -/

section Bounds

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {Pe : Measure ℝ}
  [IsProbabilityMeasure Pe] {Z : ℕ → Ω → 𝒳 × ℝ}

/-- **The display on p. 450** (multiplier term). Let `Zᵢ = (Xᵢ, eᵢ)` be i.i.d. with law `P ⊗ P_e`,
the errors of mean zero with `E e^{2Mt|e|} ≤ Λ`, `θ₀` and the sieve `S` measurable and bounded by
`M ≥ 1/2`. If `J̃_[](δ, S_δ, L₂(P)) ≤ ψ`, `S_δ = {θ ∈ S : P(θ − θ₀)² < δ²}`, then
`E* sup_{θ ∈ S_δ} |n^{-1/2} ∑ (θ − θ₀)(Xᵢ)eᵢ| ≤ (80√(2Λ)/t) ψ (1 + ψ/(δ²√n))`.
The proof transfers the brackets (`bBracketingIntegral_mulError_le`) and applies
Theorem 2.14.18′ (`outerLIntegral_sample_empProcSup_le`) to the class `{t(θ − θ₀)e : θ ∈ S_δ}`,
whose Bernstein "norms" are at most `√(2Λ) δ` (`bernsteinFunSq_prod_le`). -/
theorem outerLIntegral_multSup_le_randomDesign (hZ : ∀ i, Measurable (Z i))
    (hind : ProbabilityTheory.iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = P.prod Pe)
    {M t Λ : ℝ} (hM : 1 / 2 ≤ M) (ht : 0 < t) (hmean : ∫ y, y ∂Pe = 0)
    (hexp : ∫⁻ y, ENNReal.ofReal (Real.exp (2 * M * t * |y|)) ∂Pe ≤ ENNReal.ofReal Λ)
    {θ0 : 𝒳 → ℝ} (hθ0m : Measurable θ0) (hθ0 : ∀ x, |θ0 x| ≤ M) {S : Set (𝒳 → ℝ)}
    (hS : ∀ θ ∈ S, Measurable θ ∧ ∀ x, |θ x| ≤ M) {n : ℕ} (hn : 0 < n) {δ ψ : ℝ} (hδ : 0 < δ)
    (hψ : 0 ≤ ψ)
    (hJ : l2BracketingIntegral P δ {θ | θ ∈ S ∧ Real.sqrt (∫ x, (θ x - θ0 x) ^ 2 ∂P) < δ} ≤
      ENNReal.ofReal ψ) :
    outerLIntegral Pr (fun ω => multSup S (fun θ => Real.sqrt (∫ x, (θ x - θ0 x) ^ 2 ∂P))
      (Real.sqrt n) (fun i : Fin n => (Z i ω).1) (fun i => (Z i ω).2) θ0 δ) ≤
      ENNReal.ofReal (80 * Real.sqrt (2 * Λ) / t * ψ * (1 + ψ / (δ ^ 2 * Real.sqrt n))) := by
  have hM0 : 0 < 2 * M := by linarith
  have hΛ1 : 1 ≤ Λ := one_le_of_lintegral_exp_le Pe (by positivity) hexp
  set K := Real.sqrt (2 * Λ) with hK
  have hK1 : 1 ≤ K := by rw [hK, Real.one_le_sqrt]; linarith
  have hK0 : 0 < K := by linarith
  have hK2 : K ^ 2 = 2 * Λ := Real.sq_sqrt (by linarith)
  have hexp' : ∫⁻ y, ENNReal.ofReal (Real.exp (2 * M * |t * y|)) ∂Pe ≤ ENNReal.ofReal Λ := by
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) hexp
    rw [abs_mul, abs_of_pos ht, ← mul_assoc]
  set F := (fun θ (z : 𝒳 × ℝ) => t * (θ z.1 - θ0 z.1) * z.2) ''
    {θ | θ ∈ S ∧ Real.sqrt (∫ x, (θ x - θ0 x) ^ 2 ∂P) < δ} with hFdef
  have hF : ∀ f ∈ F, Measurable f ∧ bernsteinFun (P.prod Pe) f ≤ ENNReal.ofReal (K * δ) := by
    rintro f ⟨θ, ⟨hθS, hθd⟩, rfl⟩
    obtain ⟨hθm, hθM⟩ := hS θ hθS
    have hd : ∀ x, |θ x - θ0 x| ≤ 2 * M := fun x => by
      have := hθM x; have := hθ0 x
      rw [abs_le] at *; constructor <;> linarith
    refine ⟨(measurable_const.mul ((hθm.comp measurable_fst).sub
      (hθ0m.comp measurable_fst))).mul measurable_snd, ?_⟩
    have hsq := bernsteinFunSq_prod_le P Pe hM (a := fun x => θ x - θ0 x) (hθm.sub hθ0m) hd
      (b := fun y => t * y) (measurable_const.mul measurable_id)
      (f := fun z => t * (θ z.1 - θ0 z.1) * z.2)
      (fun z => le_of_eq (by rw [abs_mul, abs_mul, abs_mul]; ring))
    rw [lintegral_ofReal_sq_eq_ofReal_integral P (g := fun x => θ x - θ0 x) (hθm.sub hθ0m) hd]
      at hsq
    have hL : ∫ x, (θ x - θ0 x) ^ 2 ∂P < δ ^ 2 := (Real.sqrt_lt' hδ).1 hθd
    rw [bernsteinFun_le_ofReal_iff _ _ (by positivity)]
    calc bernsteinFunSq (P.prod Pe) _ ≤ _ := hsq
      _ ≤ 2 * (ENNReal.ofReal (δ ^ 2) * ENNReal.ofReal Λ) := by
          gcongr
      _ = ENNReal.ofReal ((K * δ) ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num), mul_pow, hK2]
          ring_nf
  have hJB : bBracketingIntegral (P.prod Pe) (K * δ) F ≤ ENNReal.ofReal (K * ψ) := by
    calc bBracketingIntegral (P.prod Pe) (K * δ) F
        ≤ ENNReal.ofReal K * l2BracketingIntegral P δ
            {θ | θ ∈ S ∧ Real.sqrt (∫ x, (θ x - θ0 x) ^ 2 ∂P) < δ} :=
          bBracketingIntegral_mulError_le P Pe hM ht hexp hθ0m hθ0
            (by exact fun θ hθ => (hS θ hθ.1).2) δ
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal ψ := by gcongr
      _ = ENNReal.ofReal (K * ψ) := (ENNReal.ofReal_mul hK0.le).symm
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  calc outerLIntegral Pr (fun ω => multSup S (fun θ => Real.sqrt (∫ x, (θ x - θ0 x) ^ 2 ∂P))
        (Real.sqrt n) (fun i : Fin n => (Z i ω).1) (fun i => (Z i ω).2) θ0 δ)
      ≤ outerLIntegral Pr (fun ω => ENNReal.ofReal t⁻¹ *
          empProcSup (P.prod Pe) F fun i : Fin n => Z i ω) :=
        outerLIntegral_mono fun ω => multSup_le_empProcSup P Pe hmean S _ θ0 ht _ δ
    _ ≤ ENNReal.ofReal t⁻¹ * outerLIntegral Pr (fun ω =>
          empProcSup (P.prod Pe) F fun i : Fin n => Z i ω) := outerLIntegral_const_mul_le _ _
    _ ≤ ENNReal.ofReal t⁻¹ * (((80 : NNReal) : ℝ≥0∞) * bBracketingIntegral (P.prod Pe) (K * δ) F *
          (1 + bBracketingIntegral (P.prod Pe) (K * δ) F /
            ENNReal.ofReal ((K * δ) ^ 2 * Real.sqrt n))) := by
        gcongr
        exact outerLIntegral_sample_empProcSup_le hZ hind hlaw F hn (by positivity) hF
    _ ≤ ENNReal.ofReal t⁻¹ * ENNReal.ofReal (80 * (K * ψ) *
          (1 + K * ψ / ((K * δ) ^ 2 * Real.sqrt n))) := by
        gcongr
        exact bracketing_bound_le_ofReal (by positivity) (by positivity) hJB
    _ = ENNReal.ofReal (t⁻¹ * (80 * (K * ψ) * (1 + K * ψ / ((K * δ) ^ 2 * Real.sqrt n)))) :=
        (ENNReal.ofReal_mul (inv_nonneg.2 ht.le)).symm
    _ ≤ ENNReal.ofReal (80 * K / t * ψ * (1 + ψ / (δ ^ 2 * Real.sqrt n))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : K * ψ / ((K * δ) ^ 2 * Real.sqrt n) ≤ ψ / (δ ^ 2 * Real.sqrt n) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ (K * (K - 1)) * (ψ * δ ^ 2 * Real.sqrt n) :=
            mul_nonneg (mul_nonneg hK0.le (by linarith)) (by positivity)
          nlinarith
        have e : t⁻¹ * (80 * (K * ψ) * (1 + K * ψ / ((K * δ) ^ 2 * Real.sqrt n))) =
            80 * K / t * ψ * (1 + K * ψ / ((K * δ) ^ 2 * Real.sqrt n)) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **The deviation term** (not displayed in the book): under the setting of
`outerLIntegral_multSup_le_randomDesign` (no assumption on the errors),
`E* sup_{θ ∈ S_δ} |𝔾ₙ(θ − θ₀)²| ≤ 80√(2e^{8M²}) ψ (1 + ψ/(δ²√n))` whenever
`J̃_[](δ, S_δ, L₂(P)) ≤ ψ`. -/
theorem outerLIntegral_devSup_le_randomDesign (hZ : ∀ i, Measurable (Z i))
    (hind : ProbabilityTheory.iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = P.prod Pe) {M : ℝ}
    (hM : 1 / 2 ≤ M) {θ0 : 𝒳 → ℝ} (hθ0m : Measurable θ0) (hθ0 : ∀ x, |θ0 x| ≤ M)
    {S : Set (𝒳 → ℝ)} (hS : ∀ θ ∈ S, Measurable θ ∧ ∀ x, |θ x| ≤ M) {n : ℕ} (hn : 0 < n)
    {δ ψ : ℝ} (hδ : 0 < δ) (hψ : 0 ≤ ψ)
    (hJ : l2BracketingIntegral P δ {θ | θ ∈ S ∧ Real.sqrt (∫ x, (θ x - θ0 x) ^ 2 ∂P) < δ} ≤
      ENNReal.ofReal ψ) :
    outerLIntegral Pr (fun ω => devSup S (fun θ => Real.sqrt (∫ x, (θ x - θ0 x) ^ 2 ∂P))
      (Real.sqrt n) (fun i : Fin n => (Z i ω).1) (fun θ => ∫ x, (θ x - θ0 x) ^ 2 ∂P) θ0 δ) ≤
      ENNReal.ofReal (80 * Real.sqrt (2 * Real.exp (8 * M ^ 2)) * ψ *
        (1 + ψ / (δ ^ 2 * Real.sqrt n))) := by
  have hM0 : 0 < 2 * M := by linarith
  set K := Real.sqrt (2 * Real.exp (8 * M ^ 2)) with hK
  have hE1 : 1 ≤ Real.exp (8 * M ^ 2) := Real.one_le_exp (by positivity)
  have hK1 : 1 ≤ K := by rw [hK, Real.one_le_sqrt]; linarith
  have hK0 : 0 < K := by linarith
  have hK2 : K ^ 2 = 2 * Real.exp (8 * M ^ 2) := Real.sq_sqrt (by positivity)
  have hexpc : ∫⁻ y, ENNReal.ofReal (Real.exp (2 * M * |(fun _ : ℝ => 2 * M) y|)) ∂Pe ≤
      ENNReal.ofReal (Real.exp (8 * M ^ 2)) := by
    rw [lintegral_const, measure_univ, mul_one, abs_of_nonneg hM0.le]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
  set F := (fun θ (z : 𝒳 × ℝ) => (θ z.1 - θ0 z.1) ^ 2) ''
    {θ | θ ∈ S ∧ Real.sqrt (∫ x, (θ x - θ0 x) ^ 2 ∂P) < δ} with hFdef
  have hF : ∀ f ∈ F, Measurable f ∧ bernsteinFun (P.prod Pe) f ≤ ENNReal.ofReal (K * δ) := by
    rintro f ⟨θ, ⟨hθS, hθd⟩, rfl⟩
    obtain ⟨hθm, hθM⟩ := hS θ hθS
    have hd : ∀ x, |θ x - θ0 x| ≤ 2 * M := fun x => by
      have := hθM x; have := hθ0 x
      rw [abs_le] at *; constructor <;> linarith
    refine ⟨((hθm.comp measurable_fst).sub (hθ0m.comp measurable_fst)).pow_const 2, ?_⟩
    have hsq := bernsteinFunSq_prod_le P Pe hM (a := fun x => θ x - θ0 x) (hθm.sub hθ0m) hd
      (b := fun _ => 2 * M) measurable_const (f := fun z => (θ z.1 - θ0 z.1) ^ 2)
      (fun z => by
        rw [abs_pow, sq, abs_of_nonneg hM0.le]
        exact mul_le_mul_of_nonneg_left (hd z.1) (abs_nonneg _))
    rw [lintegral_ofReal_sq_eq_ofReal_integral P (g := fun x => θ x - θ0 x) (hθm.sub hθ0m) hd]
      at hsq
    have hL : ∫ x, (θ x - θ0 x) ^ 2 ∂P < δ ^ 2 := (Real.sqrt_lt' hδ).1 hθd
    rw [bernsteinFun_le_ofReal_iff _ _ (by positivity)]
    calc bernsteinFunSq (P.prod Pe) _ ≤ _ := hsq
      _ ≤ 2 * (ENNReal.ofReal (δ ^ 2) * ENNReal.ofReal (Real.exp (8 * M ^ 2))) := by
          gcongr
      _ = ENNReal.ofReal ((K * δ) ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num), mul_pow, hK2]
          ring_nf
  have hJB : bBracketingIntegral (P.prod Pe) (K * δ) F ≤ ENNReal.ofReal (K * ψ) := by
    calc bBracketingIntegral (P.prod Pe) (K * δ) F
        ≤ ENNReal.ofReal K * l2BracketingIntegral P δ
            {θ | θ ∈ S ∧ Real.sqrt (∫ x, (θ x - θ0 x) ^ 2 ∂P) < δ} :=
          bBracketingIntegral_sqDev_le P Pe hM hθ0m hθ0 (by exact fun θ hθ => (hS θ hθ.1).2) δ
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal ψ := by gcongr
      _ = ENNReal.ofReal (K * ψ) := (ENNReal.ofReal_mul hK0.le).symm
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  calc outerLIntegral Pr (fun ω => devSup S (fun θ => Real.sqrt (∫ x, (θ x - θ0 x) ^ 2 ∂P))
        (Real.sqrt n) (fun i : Fin n => (Z i ω).1) (fun θ => ∫ x, (θ x - θ0 x) ^ 2 ∂P) θ0 δ)
      ≤ outerLIntegral Pr (fun ω => empProcSup (P.prod Pe) F fun i : Fin n => Z i ω) :=
        outerLIntegral_mono fun ω => devSup_le_empProcSup P Pe S _ θ0 _ δ
    _ ≤ ((80 : NNReal) : ℝ≥0∞) * bBracketingIntegral (P.prod Pe) (K * δ) F *
          (1 + bBracketingIntegral (P.prod Pe) (K * δ) F /
            ENNReal.ofReal ((K * δ) ^ 2 * Real.sqrt n)) :=
        outerLIntegral_sample_empProcSup_le hZ hind hlaw F hn (by positivity) hF
    _ ≤ ENNReal.ofReal (80 * (K * ψ) * (1 + K * ψ / ((K * δ) ^ 2 * Real.sqrt n))) :=
        bracketing_bound_le_ofReal (by positivity) (by positivity) hJB
    _ ≤ ENNReal.ofReal (80 * K * ψ * (1 + ψ / (δ ^ 2 * Real.sqrt n))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : K * ψ / ((K * δ) ^ 2 * Real.sqrt n) ≤ ψ / (δ ^ 2 * Real.sqrt n) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ (K * (K - 1)) * (ψ * δ ^ 2 * Real.sqrt n) :=
            mul_nonneg (mul_nonneg hK0.le (by linarith)) (by positivity)
          nlinarith
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Bounds

/-! ### The rate theorem -/

/-- The scaling bound for the modulus `φ(δ) = c ψ(δ)(1 + ψ(δ)/(δ² D))` of Theorem 2.14.18′: if
`ψ(tδ) ≤ t^β ψ(δ)` with `β < 2`, `t > 1`, then `φ(tδ) ≤ t^β φ(δ)`. -/
theorem bracketModulus_scaling {c β ψ₁ ψ₂ δ D t : ℝ} (hc : 0 ≤ c) (hβ : β < 2) (ht : 1 < t)
    (hδ : 0 < δ) (hD : 0 < D) (hp : 0 ≤ ψ₁) (hp' : 0 ≤ ψ₂) (hpp : ψ₂ ≤ t ^ β * ψ₁) :
    c * ψ₂ * (1 + ψ₂ / ((t * δ) ^ 2 * D)) ≤ t ^ β * (c * ψ₁ * (1 + ψ₁ / (δ ^ 2 * D))) := by
  have ht0 : 0 < t := by linarith
  set T := t ^ β with hT
  have hTpos : 0 < T := Real.rpow_pos_of_pos ht0 β
  have hTt : T ≤ t ^ 2 := by
    rw [hT, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht.le (by norm_num; linarith)
  set D' := δ ^ 2 * D with hD'
  have hD'0 : 0 < D' := by positivity
  have e0 : (t * δ) ^ 2 * D = t ^ 2 * D' := by rw [hD']; ring
  rw [e0]
  have hsq : ψ₂ ^ 2 ≤ T ^ 2 * ψ₁ ^ 2 := by
    have := mul_le_mul hpp hpp hp' (by positivity); nlinarith
  have key : ψ₂ ^ 2 / (t ^ 2 * D') ≤ T * (ψ₁ ^ 2 / D') := by
    rw [div_le_iff₀ (by positivity)]
    have : T * (ψ₁ ^ 2 / D') * (t ^ 2 * D') = T * t ^ 2 * ψ₁ ^ 2 := by field_simp
    rw [this]
    have h3 : T ^ 2 * ψ₁ ^ 2 ≤ T * t ^ 2 * ψ₁ ^ 2 := by
      have : T * T ≤ T * t ^ 2 := mul_le_mul_of_nonneg_left hTt hTpos.le
      nlinarith [sq_nonneg ψ₁]
    linarith
  have e1 : c * ψ₂ * (1 + ψ₂ / (t ^ 2 * D')) = c * ψ₂ + c * (ψ₂ ^ 2 / (t ^ 2 * D')) := by ring
  have e2 : T * (c * ψ₁ * (1 + ψ₁ / D')) = c * (T * ψ₁) + c * (T * (ψ₁ ^ 2 / D')) := by ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hpp hc
  have := mul_le_mul_of_nonneg_left key hc
  linarith

/-- The rate bound for the modulus: `ψ(δ) ≤ C₀ s δ²` gives
`c ψ(δ)(1 + ψ(δ)/(δ² s)) ≤ c C₀ (1 + C₀) s δ²`. -/
theorem bracketModulus_rate {c C₀ ψ δ s : ℝ} (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ)
    (hs : 0 < s) (hψ : 0 ≤ ψ) (hr : ψ ≤ C₀ * s * δ ^ 2) :
    c * ψ * (1 + ψ / (δ ^ 2 * s)) ≤ c * C₀ * (1 + C₀) * s * δ ^ 2 := by
  have h1 : ψ / (δ ^ 2 * s) ≤ C₀ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  calc c * ψ * (1 + ψ / (δ ^ 2 * s)) ≤ c * ψ * (1 + C₀) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ c * (C₀ * s * δ ^ 2) * (1 + C₀) := by gcongr
    _ = c * C₀ * (1 + C₀) * s * δ ^ 2 := by ring

/-- **Least-squares regression with random design: rate of convergence** (§3.4.7, pp. 449–450,
via Theorem 3.4.1 and Theorem 2.14.18′). Let `Zᵢ = (Xᵢ, eᵢ)` be i.i.d. with law `P ⊗ P_e`
(`X` and `e` independent i.i.d. samples), `Yᵢ = θ₀(Xᵢ) + eᵢ`, the errors of mean zero and
sub-exponential, `E e^{2Mt|e|} ≤ Λ` for some `t > 0`, and `θ₀` and the sieves `Θₙ = Sₙ`
measurable and uniformly bounded by `M ≥ 1/2`. Let `θ̂ₙ ∈ Θₙ` nearly minimize the sum of squares
relative to `θₙ ∈ Θₙ` with `P(θₙ − θ₀)² ≤ δₙ²`. If for `δ > δₙ`
`J̃_[](δ, {θ ∈ Θₙ : P(θ − θ₀)² < δ²}, L₂(P)) ≤ ψₙ(δ)`, with `ψₙ ≥ 0`,
`ψₙ(sδₙ) ≤ s^β ψₙ(δₙ)` (`s > 1`, `β < 2`) and `ψₙ(δₙ) ≤ C₀ √n δₙ²`, then
`‖θ̂ₙ − θ₀‖_{P,2} = O*_P(δₙ)`.

Both modulus hypotheses of `boundedOuterProb_leastSquares` are discharged: the multiplier term by
`outerLIntegral_multSup_le_randomDesign` (the display on p. 450) and the deviation term
`𝔾ₙ(θ − θ₀)²` by `outerLIntegral_devSup_le_randomDesign`; the moduli are
`φᵢₙ(δ) = cᵢ ψₙ(δ)(1 + ψₙ(δ)/(δ²√n))` with `c₁ = 80√(2Λ)/t`, `c₂ = 80√(2e^{8M²})`, and the
constant is `C = (c₁ + c₂) C₀ (1 + C₀)`. -/
theorem boundedOuterProb_leastSquares_randomDesign {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    [IsProbabilityMeasure P] {Pe : Measure ℝ} [IsProbabilityMeasure Pe] {Z : ℕ → Ω → 𝒳 × ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hind : ProbabilityTheory.iIndepFun Z Pr)
    (hlaw : ∀ i, Pr.map (Z i) = P.prod Pe) {M t Λ : ℝ} (hM : 1 / 2 ≤ M) (ht : 0 < t)
    (hmean : ∫ y, y ∂Pe = 0)
    (hexp : ∫⁻ y, ENNReal.ofReal (Real.exp (2 * M * t * |y|)) ∂Pe ≤ ENNReal.ofReal Λ)
    (θ0 : 𝒳 → ℝ) (hθ0m : Measurable θ0) (hθ0 : ∀ x, |θ0 x| ≤ M) (S : ℕ → Set (𝒳 → ℝ))
    (hS : ∀ n, ∀ θ ∈ S n, Measurable θ ∧ ∀ x, |θ x| ≤ M) (θ1 : ℕ → 𝒳 → ℝ)
    (θh : ℕ → Ω → 𝒳 → ℝ) (hθh : ∀ n ω, θh n ω ∈ S n) (δ : ℕ → ℝ) (ψ : ℕ → ℝ → ℝ)
    (hψ0 : ∀ n δ', 0 ≤ ψ n δ') {β C₀ : ℝ} (hβ : β < 2) (hC₀ : 0 ≤ C₀)
    (hbr : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → l2BracketingIntegral P δ'
      {θ | θ ∈ S n ∧ Real.sqrt (∫ x, (θ x - θ0 x) ^ 2 ∂P) < δ'} ≤ ENNReal.ofReal (ψ n δ'))
    (hψ : ∀ᶠ n in atTop, ∀ s, 1 < s → ψ n (s * δ n) ≤ s ^ β * ψ n (δ n))
    (hrate : ∀ᶠ n in atTop, ψ n (δ n) ≤ C₀ * Real.sqrt n * δ n ^ 2)
    (h1 : ∀ᶠ n in atTop, θ1 n ∈ S n) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hdisc : ∀ᶠ n in atTop, ∫ x, (θ1 n x - θ0 x) ^ 2 ∂P ≤ δ n ^ 2)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0 ((n : ℝ)⁻¹ *
      (sumSq (fun i : Fin n => (Z i ω).1)
          (response (fun i : Fin n => (Z i ω).1) θ0 (fun i => (Z i ω).2)) (θh n ω) -
        sumSq (fun i : Fin n => (Z i ω).1)
          (response (fun i : Fin n => (Z i ω).1) θ0 (fun i => (Z i ω).2)) (θ1 n)) /
        δ n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ x, (θh n ω x - θ0 x) ^ 2 ∂P) / δ n := by
  have hΛ1 : 1 ≤ Λ := one_le_of_lintegral_exp_le Pe (by
    have : 0 < 2 * M := by linarith
    positivity) hexp
  set c₁ := 80 * Real.sqrt (2 * Λ) / t with hc₁
  set c₂ := 80 * Real.sqrt (2 * Real.exp (8 * M ^ 2)) with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hφ0 : ∀ c, 0 ≤ c → ∀ n δ', 0 ≤ c * ψ n δ' * (1 + ψ n δ' / (δ' ^ 2 * Real.sqrt n)) :=
    fun c hc n δ' => mul_nonneg (mul_nonneg hc (hψ0 n δ'))
      (by linarith [div_nonneg (hψ0 n δ') (by positivity : (0 : ℝ) ≤ δ' ^ 2 * Real.sqrt n)])
  refine boundedOuterProb_leastSquares (fun _ => Pr) (fun n ω i => (Z i ω).1)
    (fun n ω i => (Z i ω).2) θ0 S θ1 θh hθh (fun _ _ θ => ∫ x, (θ x - θ0 x) ^ 2 ∂P)
    (fun _ _ θ => integral_nonneg fun x => sq_nonneg _) (fun _ _ => by simp) δ
    (fun n => Real.sqrt n) (fun n δ' => c₁ * ψ n δ' * (1 + ψ n δ' / (δ' ^ 2 * Real.sqrt n)))
    (fun n δ' => c₂ * ψ n δ' * (1 + ψ n δ' / (δ' ^ 2 * Real.sqrt n))) (hφ0 c₁ hc₁0)
    (hφ0 c₂ hc₂0) hβ (C := (c₁ + c₂) * C₀ * (1 + C₀)) (by positivity) h1 hδ ?_
    (hdisc.mono fun n hn _ => hn) ?_ ?_ ?_ ?_ ?_ ?_ hnear
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · filter_upwards [hbr, hδ, eventually_ge_atTop 1] with n hbn hδn hn δ' hδ'
    exact outerLIntegral_multSup_le_randomDesign hZ hind hlaw hM ht hmean hexp hθ0m hθ0 (hS n)
      hn (hδn.trans hδ') (hψ0 n δ') (hbn δ' hδ')
  · filter_upwards [hbr, hδ, eventually_ge_atTop 1] with n hbn hδn hn δ' hδ'
    exact outerLIntegral_devSup_le_randomDesign hZ hind hlaw hM hθ0m hθ0 (hS n) hn
      (hδn.trans hδ') (hψ0 n δ') (hbn δ' hδ')
  · filter_upwards [hψ, hδ, eventually_ge_atTop 1] with n hψn hδn hn s hs
    exact bracketModulus_scaling hc₁0 hβ hs hδn (Real.sqrt_pos.2 (by exact_mod_cast hn))
      (hψ0 _ _) (hψ0 _ _) (hψn s hs)
  · filter_upwards [hψ, hδ, eventually_ge_atTop 1] with n hψn hδn hn s hs
    exact bracketModulus_scaling hc₂0 hβ hs hδn (Real.sqrt_pos.2 (by exact_mod_cast hn))
      (hψ0 _ _) (hψ0 _ _) (hψn s hs)
  · filter_upwards [hrate, hδ, eventually_ge_atTop 1] with n hrn hδn hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have := bracketModulus_rate hc₁0 hC₀ hδn hsn (hψ0 _ _) hrn
    have : 0 ≤ c₂ * C₀ * (1 + C₀) * Real.sqrt n * δ n ^ 2 := by positivity
    nlinarith
  · filter_upwards [hrate, hδ, eventually_ge_atTop 1] with n hrn hδn hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have := bracketModulus_rate hc₂0 hC₀ hδn hsn (hψ0 _ _) hrn
    have : 0 ≤ c₁ * C₀ * (1 + C₀) * Real.sqrt n * δ n ^ 2 := by positivity
    nlinarith

/-! ### Non-vacuity -/

section RandomDesignNonVacuity

/-- The least-squares estimator over the two-point sieve `{0, g}`: `g` if its sum of squares
is strictly smaller than that of `0`, else `0`. -/
noncomputable def twoPointLSE {𝒳 : Type*} {n : ℕ} (x : Fin n → 𝒳) (Y : Fin n → ℝ)
    (g : 𝒳 → ℝ) : 𝒳 → ℝ :=
  if sumSq x Y g < sumSq x Y 0 then g else 0

theorem lintegral_exp_signLaw :
    ∫⁻ y, ENNReal.ofReal (Real.exp (2 * (1 / 2) * 1 * |y|)) ∂DoubleML.signLaw =
      ENNReal.ofReal (Real.exp 1) := by
  rw [DoubleML.signLaw, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac]
  norm_num
  rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- **Non-vacuity of `boundedOuterProb_leastSquares_randomDesign`**: i.i.d. pairs
`Zᵢ = (Xᵢ, eᵢ)` with independent Rademacher design `Xᵢ` and Rademacher errors `eᵢ`
(mean zero, `E e^{|e|} = e`), `θ₀ = 0`, the sieve `Θₙ = {0, sin/2}` (bounded by `M = 1/2`), and
`θ̂ₙ` the exact least-squares estimator over `Θₙ` (`twoPointLSE`), which is random through both
the design and the errors. With `δₙ = 1/√n`,
`ψₙ(δ) = 2 max(δ, 0)` (at most two zero-width brackets),
`β = 1`, `C₀ = 2`, `t = 1`, `Λ = e`, the theorem gives `√n ‖θ̂ₙ − θ₀‖_{P,2} = O*_P(1)`; since
`‖sin/2‖_{P,2} = |sin 1|/2 > 0`, this implies in particular `P*(θ̂ₙ = sin/2) → 0`. -/
theorem leastSquares_randomDesign_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω) (Z : ℕ → Ω → ℝ × ℝ),
      (∀ i, Measurable (Z i)) ∧ ProbabilityTheory.iIndepFun Z Pr ∧
      (∀ i, Pr.map (Z i) = DoubleML.signLaw.prod DoubleML.signLaw) ∧
      BoundedOuterProb (fun _ => Pr) fun n ω =>
        Real.sqrt (∫ x, (twoPointLSE (fun i : Fin n => (Z i ω).1)
          (response (fun i : Fin n => (Z i ω).1) 0 (fun i => (Z i ω).2))
          (fun x => Real.sin x / 2) x - (0 : ℝ → ℝ) x) ^ 2 ∂DoubleML.signLaw) /
          (1 / Real.sqrt n) := by
  obtain ⟨Ω, mΩ, Pr, Z, hZm, hlaw, hind, hprob⟩ :=
    ProbabilityTheory.exists_iid ℕ (DoubleML.signLaw.prod DoubleML.signLaw)
  refine ⟨Ω, mΩ, Pr, Z, hZm, hind, fun i => (hlaw i).map_eq, ?_⟩
  set g : ℝ → ℝ := fun x => Real.sin x / 2 with hg
  have hgm : Measurable g := Real.continuous_sin.measurable.div_const 2
  have hgM : ∀ x, |g x| ≤ 1 / 2 := fun x => by
    simp only [hg]
    rw [abs_div, abs_two]
    linarith [Real.abs_sin_le_one x]
  have hS : ∀ θ ∈ ({0, g} : Set (ℝ → ℝ)), Measurable θ ∧ ∀ x, |θ x| ≤ 1 / 2 := by
    rintro θ (rfl | rfl)
    · exact ⟨measurable_const, fun x => by norm_num⟩
    · exact ⟨hgm, hgM⟩
  have hmem : ∀ θ ∈ ({0, g} : Set (ℝ → ℝ)), MemLp θ 2 DoubleML.signLaw := fun θ hθ =>
    MemLp.of_bound (hS θ hθ).1.aestronglyMeasurable (1 / 2)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact (hS θ hθ).2 x)
  refine boundedOuterProb_leastSquares_randomDesign hZm hind (fun i => (hlaw i).map_eq)
    (M := 1 / 2) (t := 1) (Λ := Real.exp 1) le_rfl one_pos ?_ lintegral_exp_signLaw.le 0
    measurable_const (fun x => by norm_num) (fun _ => {0, g}) (fun _ => hS) (fun _ => 0)
    (fun n ω => twoPointLSE (fun i : Fin n => (Z i ω).1)
      (response (fun i : Fin n => (Z i ω).1) 0 (fun i => (Z i ω).2)) g) ?_
    (fun n => 1 / Real.sqrt n) (fun _ δ' => 2 * max δ' 0) (fun _ _ => by positivity)
    (β := 1) (C₀ := 2) (by norm_num) (by norm_num) ?_ ?_ ?_
    (Eventually.of_forall fun _ => Or.inl rfl) ?_ (Eventually.of_forall fun n => by simp) ?_
  · rw [DoubleML.integral_signLaw]; norm_num
  · intro n ω
    unfold twoPointLSE
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · filter_upwards [eventually_ge_atTop 1] with n hn δ' hδ'
    have hδ'0 : 0 < δ' := lt_trans (by positivity) hδ'
    have hN : ∀ ε ∈ Ioc (0 : ℝ) δ', entropyIntegrand (bracketingNumber
        (L2Admissible DoubleML.signLaw) (l2BracketSize DoubleML.signLaw) (ENNReal.ofReal ε)
        {θ | θ ∈ ({0, g} : Set (ℝ → ℝ)) ∧
          Real.sqrt (∫ x, (θ x - (0 : ℝ → ℝ) x) ^ 2 ∂DoubleML.signLaw) < δ'}) ≤
        ENNReal.ofReal 2 := by
      intro ε hε
      apply entropyIntegrand_le_two
      refine iInf₂_le_of_le 2 ⟨fun i : Fin 2 => if i = 0 then ((0 : ℝ → ℝ), (0 : ℝ → ℝ))
        else (g, g), fun i => ⟨?_, ?_, ?_⟩, fun f hf => ?_⟩ (by norm_num)
      · by_cases h : i = 0
        · simp only [h, ite_true]
          exact ⟨measurable_const, measurable_const, hmem 0 (Or.inl rfl), hmem 0 (Or.inl rfl)⟩
        · simp only [h, ite_false]
          exact ⟨hgm, hgm, hmem g (Or.inr rfl), hmem g (Or.inr rfl)⟩
      · by_cases h : i = 0 <;> simp [h]
      · by_cases h : i = 0 <;> simp [h, l2BracketSize, hε.1]
      · rcases hf.1 with rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
    calc l2BracketingIntegral DoubleML.signLaw δ' _
        ≤ ∫⁻ _ in Ioc (0 : ℝ) δ', ENNReal.ofReal 2 :=
          setLIntegral_mono measurable_const hN
      _ = ENNReal.ofReal (2 * max δ' 0) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by norm_num),
            max_eq_left hδ'0.le]
  · filter_upwards [eventually_ge_atTop 1] with n hn s hs
    have h0 : 0 < 1 / Real.sqrt n := by positivity
    rw [Real.rpow_one, max_eq_left (by positivity), max_eq_left h0.le]
    exact le_of_eq (by ring)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h0 : 0 < 1 / Real.sqrt n := by positivity
    rw [max_eq_left h0.le, mul_assoc, toy_rate hn]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos one_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))
  · refine boundedOuterProb_of_abs_le 0 fun n ω => ?_
    rw [max_eq_left, abs_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    unfold twoPointLSE
    split_ifs with h
    · exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Nat.cast_nonneg _)) (by linarith)
    · simp

end RandomDesignNonVacuity

end EmpiricalProcess.SievedMEstimators
