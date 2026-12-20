/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BernoulliConcentration
import EmpiricalProcess.Maximal.MajorizingMeasureLower
import EmpiricalProcess.Maximal.VCLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Sudakov minoration for Bernoulli processes

**Theorem 2.7** of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203 (p. 1176),

due to M. Talagrand (1993), Regularity of infinitely divisible processes, *Ann. Probab.* 21,
362–432: if `t₁, …, t_m ∈ ℝⁿ` satisfy `‖tₗ − tₗ'‖₂ ≥ a` for `l ≠ l'` and `‖tₗ‖_∞ ≤ b`, then
`E max_{l ≤ m} ∑ᵢ t_{l,i} εᵢ ≥ min(a √log m, a²/b) / L₃`. It is proved here with `L₃ = 20000`
(`bernoulliSudakovMinoration`), which discharges the hypothesis `BernoulliSudakovMinoration` of
`EmpiricalProcess.Literature.BednorzLatalaMinoration`. With Theorem 2.5
(`bernoulliConcentration`, or `bernoulliConcentration_four` with constant `4`), Propositions
2.8 and 2.10 and Corollary 2.9 of [BL14] then hold without hypotheses.

The result is M. Talagrand (2005), *The Generic Chaining*, Springer, Theorem 4.2.4 (the
reference given in [BL14]). The proof follows Talagrand's proof of the Bernoulli Sudakov
minoration in M. Talagrand (2014), *Upper and Lower Bounds for Stochastic Processes*, Springer
(Theorem 5.3.3, p. 142; Proposition 5.3.5, pp. 143–145; proof of Theorem 5.3.3, p. 145):
Sudakov's minoration for the Gaussian process `∑ᵢ tᵢ gᵢ`,
the representation
`gᵢ = εᵢ |gᵢ|`, the contraction principle for the truncated part `|gᵢ| ≤ C`, and the Laplace
transform of the tail part `|gᵢ| > C`; then an iteration over the scales `2ᵏ a/2`.

## Main declarations

* `cosh_mul_le_one_sub_sq_add`: `cosh(μx) − 1 ≤ μ² (cosh x − 1)` for `|μ| ≤ 1`.
* `integral_cosh_mul_tailPart_le`: `E cosh(μ g 1{|g| > C}) ≤ 1 + 2 e^{2 − C} μ²` for
  `g ~ N(0, 1)` and `|μ| ≤ 1`.
* `fintypeAvg_exp_bernoulliProc`: `E exp(∑ᵢ xᵢ εᵢ) = ∏ᵢ cosh xᵢ`.
* `finSupMean_gauss_eq_integral_fintypeAvg`: `E max ⟨v, g⟩ = E_g E_ε max ∑ᵢ vᵢ εᵢ gᵢ`.
* `fintypeAvg_sup'_mul_le`: the contraction principle for multipliers `|cᵢ| ≤ C`.
* `mul_finSupMean_gauss_le`: the truncation estimate
  `λ g(V) ≤ λ C b(V) + log |V| + 2 e^{2 − C} λ² σ²` for `|λ vᵢ| ≤ 1`, `‖v‖₂ ≤ σ` on `V`.
* `le_finSupMean_gauss_of_sep`: Gaussian Sudakov minoration in the present notation,
  `g(V) ≥ (3/10) r √log |V|` for `r`-separated `V` with `|V| ≥ 128`.
* `le_finSupMean_of_sep_of_norm_le`: the main step of Talagrand's proof: if `V` is
  `r`-separated in `ℓ²`, `‖v‖₂ ≤ 2r` and `‖v‖_∞ ≤ b` on `V`, and `16 b √log |V| ≤ r`, then
  `E max_{v ∈ V} ∑ᵢ vᵢ εᵢ ≥ r √log |V| / 75`.
* `card_le_prod_of_packing`: the counting step of Talagrand's proof.
* `le_finSupMean_of_sep_of_sqrt_log_le`: Theorem 2.7 of [BL14] when `64 b √log m ≤ a`, with
  constant `174`.
* `bernoulliSudakovMinoration`: **Theorem 2.7** of [BL14], `BernoulliSudakovMinoration 20000`.
* `finSupMean_biUnion_add_le_explicit`, `bernoulliMinorationBound`: **Proposition 2.8**
  (`BernoulliMinorationBound 20000 (2 √8)`); `exists_cover_bernoulliB_add_le_explicit`:
  **Corollary 2.9**; `exists_bernoulliB_restrictCoords_sdiff_le_explicit`: **Proposition 2.10**,
  all without hypotheses.

## Deviations from [BL14] and Talagrand's proof

* As in `EmpiricalProcess.Literature.BednorzLatala`, the index set is `Fin n` (the paper's `I`
  is countable) and the constant is independent of `n`; the hypothesis `m ≥ 1`, implicit in
  the paper, is part of `BernoulliSudakovMinoration`.
* All constants are explicit (`L₃ = 20000`); [BL14] and Talagrand write universal constants.
  They come from the library's Gaussian Sudakov minoration
  (`GaussianComparison.sudakov_minoration`, which is empty for fewer than eight points and is
  used here for `|V| ≥ 128`; smaller sets use the two-point bound `lTwoDist_le_finSupMean`),
  the truncation level `C = 13` and the threshold `64 b √log m ≤ a`.
* Talagrand's main step restricts to the largest `N ≤ m` with
  `L₁ √log N ≤ a/b`; here the main step is stated under `16 b √log |V| ≤ r` and the
  passage to the general case (`m' = ⌊exp((a/(64b))²)⌋` points) is done once, in
  `bernoulliSudakovMinoration`.
* The Laplace transform of the tail part is bounded through `cosh(μx) − 1 ≤ μ²(cosh x − 1)`
  and the Gaussian moment generating function, rather than through the monotonicity of
  `x ↦ x⁻² (cosh x − 1)` and dominated convergence; this makes the truncation level explicit.
* Kolmogorov's converse exponential inequality (the lower tail bound for `∑ᵢ tᵢ εᵢ`) is not
  needed on this route and is not formalized.
-/

namespace EmpiricalProcess.BednorzLatala

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal

/-! ### Scalar facts -/

/-- `cosh(μx) ≤ 1 − μ² + μ² cosh x` for `|μ| ≤ 1`, i.e. `cosh(μx) − 1 ≤ μ² (cosh x − 1)`:
termwise comparison of the power series `∑ₖ x^{2k}/(2k)!`. -/
theorem cosh_mul_le_one_sub_sq_add {μ : ℝ} (hμ : |μ| ≤ 1) (x : ℝ) :
    cosh (μ * x) ≤ 1 - μ ^ 2 + μ ^ 2 * cosh x := by
  have hμ2 : μ ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hμ
  have h1 := Real.hasSum_cosh (μ * x)
  have h2 : HasSum (fun k : ℕ ↦ (if k = 0 then 1 - μ ^ 2 else 0) +
      μ ^ 2 * (x ^ (2 * k) / ((2 * k).factorial : ℝ))) (1 - μ ^ 2 + μ ^ 2 * cosh x) :=
    (hasSum_ite_eq 0 (1 - μ ^ 2)).add ((Real.hasSum_cosh x).mul_left (μ ^ 2))
  refine hasSum_le (fun k ↦ ?_) h1 h2
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp only [Nat.pos_iff_ne_zero.1 hk, ite_false, zero_add]
    rw [mul_pow, pow_mul, pow_mul, mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (μ ^ 2) ^ k ≤ (μ ^ 2) ^ 1 :=
          pow_le_pow_of_le_one (sq_nonneg _) hμ2 hk
      _ = μ ^ 2 := pow_one _

/-- The tail part `x 1{|x| > C}` of a real number at the truncation level `C`. -/
noncomputable def tailPart (C x : ℝ) : ℝ := if C < |x| then x else 0

theorem measurable_tailPart (C : ℝ) : Measurable (tailPart C) :=
  Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable) measurable_id
    measurable_const

theorem abs_sub_tailPart_le {C : ℝ} (hC : 0 ≤ C) (x : ℝ) : |x - tailPart C x| ≤ C := by
  unfold tailPart
  split_ifs with h
  · simpa using hC
  · simpa using not_lt.1 h

/-- Pointwise bound behind `integral_cosh_mul_tailPart_le`. -/
theorem cosh_mul_tailPart_le {μ : ℝ} (hμ : |μ| ≤ 1) (C x : ℝ) :
    cosh (μ * tailPart C x) ≤ 1 + μ ^ 2 * (exp (-C) * (exp (2 * x) + exp (-2 * x))) := by
  have hpos : 0 ≤ μ ^ 2 * (exp (-C) * (exp (2 * x) + exp (-2 * x))) := by positivity
  unfold tailPart
  split_ifs with h
  · refine (cosh_mul_le_one_sub_sq_add hμ x).trans ?_
    have hc : cosh x ≤ exp (-C) * (exp (2 * x) + exp (-2 * x)) := by
      have h1 : cosh x ≤ exp |x| := by
        rw [Real.cosh_eq]
        have := exp_le_exp.2 (le_abs_self x)
        have := exp_le_exp.2 (neg_le_abs x)
        linarith
      have h2 : exp |x| ≤ exp (-C) * exp (2 * |x|) := by
        rw [← exp_add]; exact exp_le_exp.2 (by linarith)
      have h3 : exp (2 * |x|) ≤ exp (2 * x) + exp (-2 * x) := by
        rcases abs_cases x with ⟨hx, -⟩ | ⟨hx, -⟩
        · rw [hx]; linarith [exp_pos (-2 * x)]
        · rw [hx, mul_neg, ← neg_mul]; linarith [exp_pos (2 * x)]
      calc cosh x ≤ exp (-C) * exp (2 * |x|) := h1.trans h2
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (exp_pos _).le
    nlinarith [sq_nonneg μ]
  · simp only [mul_zero, Real.cosh_zero]
    linarith

theorem integral_exp_mul_gaussianReal_std (t : ℝ) :
    ∫ x, exp (t * x) ∂(gaussianReal 0 1) = exp (t ^ 2 / 2) := by
  have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  simpa [mgf] using this

theorem integrable_cosh_mul_tailPart {μ : ℝ} (hμ : |μ| ≤ 1) (C : ℝ) :
    Integrable (fun x ↦ cosh (μ * tailPart C x)) (gaussianReal 0 1) := by
  have hint : Integrable (fun x : ℝ ↦ 1 + μ ^ 2 * (exp (-C) * (exp (2 * x) + exp (-2 * x))))
      (gaussianReal 0 1) :=
    (integrable_const 1).add (((integrable_exp_mul_gaussianReal 2).add
      (integrable_exp_mul_gaussianReal (-2))).const_mul _ |>.const_mul _)
  refine hint.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact (Real.continuous_cosh.measurable.comp
      (measurable_const.mul (measurable_tailPart C))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
    exact cosh_mul_tailPart_le hμ C x

/-- The Laplace transform of the symmetric tail part of a standard Gaussian variable `g`:
`E cosh(μ g 1{|g| > C}) ≤ 1 + 2 e^{2 − C} μ²` for `|μ| ≤ 1`. -/
theorem integral_cosh_mul_tailPart_le {μ : ℝ} (hμ : |μ| ≤ 1) (C : ℝ) :
    ∫ x, cosh (μ * tailPart C x) ∂(gaussianReal 0 1) ≤ 1 + μ ^ 2 * (2 * exp (2 - C)) := by
  have hi2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 2
  have hi2' := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-2)
  have hint : Integrable (fun x : ℝ ↦ 1 + μ ^ 2 * (exp (-C) * (exp (2 * x) + exp (-2 * x))))
      (gaussianReal 0 1) :=
    (integrable_const 1).add ((hi2.add hi2').const_mul _ |>.const_mul _)
  refine (integral_mono (integrable_cosh_mul_tailPart hμ C) hint
    (cosh_mul_tailPart_le hμ C)).trans_eq ?_
  rw [integral_add (f := fun _ ↦ (1 : ℝ))
      (g := fun x ↦ μ ^ 2 * (exp (-C) * (exp (2 * x) + exp (-2 * x)))) (integrable_const _)
      ((hi2.add hi2').const_mul _ |>.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_add (f := fun x ↦ exp (2 * x)) (g := fun x ↦ exp (-2 * x)) hi2 hi2',
    integral_exp_mul_gaussianReal_std, integral_exp_mul_gaussianReal_std]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [show (2 : ℝ) - C = 2 + -C by ring, exp_add]
  norm_num
  left; ring

/-! ### Bernoulli Laplace transforms -/

variable {n : ℕ}

/-- `E exp(∑ᵢ xᵢ εᵢ) = ∏ᵢ cosh xᵢ` for a Bernoulli sequence `ε`; the `fintypeAvg` form of
`EmpiricalProcess.avg_exp_sum_boolSign`. -/
theorem fintypeAvg_exp_bernoulliProc (x : Fin n → ℝ) :
    fintypeAvg (fun e ↦ exp (bernoulliProc x e)) = ∏ i, cosh (x i) := by
  rw [fintypeAvg_eq_rad, ← avg_exp_sum_boolSign n x]
  congr 1
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [bernoulliProc, mul_comm]

/-! ### The Gaussian tail part of a linear form -/

theorem integrable_prod_cosh_mul_tailPart {l : ℝ} {v : Fin n → ℝ} (hv : ∀ i, |l * v i| ≤ 1)
    (C : ℝ) :
    Integrable (fun g : Fin n → ℝ ↦ ∏ i, cosh (l * v i * tailPart C (g i))) (stdGaussianPi n) :=
  Integrable.fintype_prod (f := fun i x ↦ cosh (l * v i * tailPart C x))
    fun i ↦ integrable_cosh_mul_tailPart (hv i) C

/-- For a standard Gaussian vector `g` and `|λ vᵢ| ≤ 1`,
`E ∏ᵢ cosh(λ vᵢ gᵢ 1{|gᵢ| > C}) ≤ exp(2 e^{2 − C} λ² ‖v‖₂²)`. -/
theorem integral_prod_cosh_mul_tailPart_le {l : ℝ} {v : Fin n → ℝ} (hv : ∀ i, |l * v i| ≤ 1)
    (C : ℝ) :
    ∫ g, ∏ i, cosh (l * v i * tailPart C (g i)) ∂(stdGaussianPi n) ≤
      exp (l ^ 2 * (∑ i, v i ^ 2) * (2 * exp (2 - C))) := by
  rw [stdGaussianPi, integral_fintype_prod_eq_prod
    (f := fun i x ↦ cosh (l * v i * tailPart C x))]
  calc ∏ i, ∫ x, cosh (l * v i * tailPart C x) ∂(gaussianReal 0 1)
      ≤ ∏ i, exp ((l * v i) ^ 2 * (2 * exp (2 - C))) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun x ↦ (Real.cosh_pos _).le)
          fun i _ ↦ ?_
        refine (integral_cosh_mul_tailPart_le (hv i) C).trans ?_
        linarith [add_one_le_exp ((l * v i) ^ 2 * (2 * exp (2 - C)))]
    _ = exp (l ^ 2 * (∑ i, v i ^ 2) * (2 * exp (2 - C))) := by
        rw [← Real.exp_sum]
        congr 1
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun i _ ↦ by ring

/-! ### Sign symmetrization and truncation of a Gaussian vector -/

/-- `E max_{v ∈ V} ⟨v, g⟩ = E_g E_ε max_{v ∈ V} ∑ᵢ vᵢ εᵢ gᵢ`: the standard Gaussian vector `g`
has the law of `(εᵢ gᵢ)ᵢ` for every fixed sign vector `ε`. -/
theorem finSupMean_gauss_eq_integral_fintypeAvg {V : Finset (Fin n → ℝ)} (hV : V.Nonempty) :
    finSupMean (stdGaussianPi n) gaussProc V =
      ∫ g, fintypeAvg (fun e : Fin n → Bool ↦
        supLin V hV (fun i ↦ boolSign (e i) * g i)) ∂(stdGaussianPi n) := by
  set γ := stdGaussianPi n
  have hint : Integrable (supLin V hV) γ := integrable_supLin (Y := id) integrable_coord hV
  have hsym : ∀ e : Fin n → Bool,
      ∫ g, supLin V hV (fun i ↦ boolSign (e i) * g i) ∂γ = ∫ g, supLin V hV g ∂γ := by
    intro e
    have h := measurePreserving_signMul (n := n) e
    have := integral_map (μ := γ) h.measurable.aemeasurable
      (measurable_supLin hV).aestronglyMeasurable
    rw [h.map_eq] at this
    exact this.symm
  have hint' : ∀ e : Fin n → Bool,
      Integrable (fun g ↦ supLin V hV (fun i ↦ boolSign (e i) * g i)) γ := fun e ↦
    (measurePreserving_signMul e).integrable_comp_of_integrable hint
  simp only [fintypeAvg]
  rw [integral_const_mul, integral_finsetSum _ fun e _ ↦ hint' e]
  simp_rw [hsym]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  simp only [finSupMean, hV, ↓reduceDIte]
  rfl

/-- `max_{v ∈ V} (f v + g v) ≤ max_{v ∈ V} f v + max_{v ∈ V} g v`. -/
private theorem sup'_add_le {τ : Type*} {V : Finset τ} (hV : V.Nonempty) (f g : τ → ℝ) :
    V.sup' hV (fun v ↦ f v + g v) ≤ V.sup' hV f + V.sup' hV g :=
  sup'_le _ _ fun _ hv ↦ add_le_add (le_sup' f hv) (le_sup' g hv)

/-- `max_{v ∈ V} c f(v) = c max_{v ∈ V} f(v)` for `c ≥ 0`. -/
private theorem sup'_const_mul {τ : Type*} {V : Finset τ} (hV : V.Nonempty) (f : τ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) : V.sup' hV (fun v ↦ c * f v) = c * V.sup' hV f :=
  (apply_sup'_eq_sup'_comp hV (fun x ↦ c * x) fun x y ↦ mul_max_of_nonneg x y hc).symm

/-- The contraction principle for multipliers: if `|cᵢ| ≤ C`, then
`E max_{v ∈ V} ∑ᵢ vᵢ cᵢ εᵢ ≤ C E max_{v ∈ V} ∑ᵢ vᵢ εᵢ` (Theorem 2.2 of [BL14], p. 1175). -/
theorem fintypeAvg_sup'_mul_le {V : Finset (Fin n → ℝ)} (hV : V.Nonempty) {c : Fin n → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C) :
    fintypeAvg (fun e ↦ V.sup' hV (fun v ↦ bernoulliProc (fun i ↦ v i * c i) e)) ≤
      C * finSupMean (rademacherMeasure n) bernoulliProc V := by
  rw [finSupMean_eq_fintypeAvg hV, ← fintypeAvg_mul_left]
  have h := sum_sup'_le_of_abs_sub_le hV (fun _ ↦ 0) (fun v i ↦ C * v i)
    (fun v i ↦ v i * c i) fun i s _ t _ ↦ by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hC, mul_comm]
      exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)
  simp only [zero_add] at h
  simp only [fintypeAvg]
  refine mul_le_mul_of_nonneg_left (h.trans_eq (sum_congr rfl fun e _ ↦ ?_)) (by positivity)
  rw [← sup'_const_mul hV _ hC]
  congr 1
  funext v
  simp only [bernoulliProc, mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring


/-- `Y(g) = ∑_{v ∈ V} ∏ᵢ cosh(λ vᵢ gᵢ 1{|gᵢ| > C})`, the Laplace transform at `λ` of the
Bernoulli sums `∑ᵢ vᵢ gᵢ 1{|gᵢ| > C} εᵢ`, summed over `v ∈ V`, for fixed `g`. -/
noncomputable def tailLaplace (V : Finset (Fin n → ℝ)) (l C : ℝ) (g : Fin n → ℝ) : ℝ :=
  ∑ v ∈ V, ∏ i, cosh (l * v i * tailPart C (g i))

theorem tailLaplace_pos {V : Finset (Fin n → ℝ)} (hV : V.Nonempty) (l C : ℝ) (g : Fin n → ℝ) :
    0 < tailLaplace V l C g :=
  sum_pos (fun _ _ ↦ prod_pos fun _ _ ↦ Real.cosh_pos _) hV

theorem integrable_tailLaplace {V : Finset (Fin n → ℝ)} {l : ℝ}
    (hlv : ∀ v ∈ V, ∀ i, |l * v i| ≤ 1) (C : ℝ) :
    Integrable (tailLaplace V l C) (stdGaussianPi n) := by
  unfold tailLaplace
  exact integrable_finsetSum _ fun v hv ↦ integrable_prod_cosh_mul_tailPart (hlv v hv) C

theorem integral_tailLaplace_le {V : Finset (Fin n → ℝ)} {l σ : ℝ}
    (hlv : ∀ v ∈ V, ∀ i, |l * v i| ≤ 1) (hσ : ∀ v ∈ V, ∑ i, v i ^ 2 ≤ σ ^ 2) (C : ℝ) :
    ∫ g, tailLaplace V l C g ∂(stdGaussianPi n) ≤
      #V * exp (l ^ 2 * σ ^ 2 * (2 * exp (2 - C))) := by
  unfold tailLaplace
  rw [integral_finsetSum _ fun v hv ↦ integrable_prod_cosh_mul_tailPart (hlv v hv) C]
  calc ∑ v ∈ V, ∫ g, ∏ i, cosh (l * v i * tailPart C (g i)) ∂(stdGaussianPi n)
      ≤ ∑ _v ∈ V, exp (l ^ 2 * σ ^ 2 * (2 * exp (2 - C))) := by
        refine sum_le_sum fun v hv ↦
          (integral_prod_cosh_mul_tailPart_le (hlv v hv) C).trans ?_
        exact exp_le_exp.2 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hσ v hv) (sq_nonneg l)) (by positivity))
    _ = #V * exp (l ^ 2 * σ ^ 2 * (2 * exp (2 - C))) := by rw [sum_const, nsmul_eq_mul]

/-- `λ E max ≤ log E ∑ exp(λ ·)`, pointwise in the Gaussian variables:
`λ E_ε max_{v ∈ V} ∑ᵢ vᵢ gᵢ 1{|gᵢ| > C} εᵢ ≤ log Y(g)` with `Y = tailLaplace V λ C`. -/
theorem mul_fintypeAvg_sup'_tail_le_log {V : Finset (Fin n → ℝ)} (hV : V.Nonempty) (l C : ℝ)
    (g : Fin n → ℝ) :
    l * fintypeAvg (fun e ↦ V.sup' hV
        (fun v ↦ bernoulliProc (fun i ↦ v i * tailPart C (g i)) e)) ≤
      Real.log (tailLaplace V l C g) := by
  rw [Real.le_log_iff_exp_le (tailLaplace_pos hV l C g), ← fintypeAvg_mul_left]
  refine (exp_fintypeAvg_le _).trans ?_
  have hpt : ∀ e : Fin n → Bool, exp (l * V.sup' hV
      (fun v ↦ bernoulliProc (fun i ↦ v i * tailPart C (g i)) e)) ≤
      ∑ v ∈ V, exp (bernoulliProc (fun i ↦ l * v i * tailPart C (g i)) e) := by
    intro e
    obtain ⟨w, hw, hmax⟩ := exists_mem_eq_sup' hV
      (fun v ↦ bernoulliProc (fun i ↦ v i * tailPart C (g i)) e)
    rw [hmax]
    have : l * bernoulliProc (fun i ↦ w i * tailPart C (g i)) e =
        bernoulliProc (fun i ↦ l * w i * tailPart C (g i)) e := by
      simp only [bernoulliProc, mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [this]
    exact single_le_sum (s := V) (a := w)
      (f := fun v : Fin n → ℝ ↦ exp (bernoulliProc (fun i ↦ l * v i * tailPart C (g i)) e))
      (fun _ _ ↦ (exp_pos _).le) hw
  refine (fintypeAvg_mono hpt).trans_eq ?_
  rw [fintypeAvg_sum]
  exact sum_congr rfl fun v _ ↦ fintypeAvg_exp_bernoulliProc _

/-- The pointwise form of `mul_finSupMean_gauss_le`, for fixed Gaussian variables `g`. -/
theorem mul_fintypeAvg_supLin_le {V : Finset (Fin n → ℝ)} (hV : V.Nonempty) {l C : ℝ}
    (hl : 0 < l) (hC : 0 ≤ C) (g : Fin n → ℝ) :
    l * fintypeAvg (fun e : Fin n → Bool ↦ supLin V hV (fun i ↦ boolSign (e i) * g i)) ≤
      l * (C * finSupMean (rademacherMeasure n) bernoulliProc V) +
        Real.log (tailLaplace V l C g) := by
  have hsplit : ∀ e : Fin n → Bool, supLin V hV (fun i ↦ boolSign (e i) * g i) ≤
      V.sup' hV (fun v ↦ bernoulliProc (fun i ↦ v i * (g i - tailPart C (g i))) e) +
        V.sup' hV (fun v ↦ bernoulliProc (fun i ↦ v i * tailPart C (g i)) e) := by
    intro e
    refine le_trans (le_of_eq ?_) (sup'_add_le hV _ _)
    simp only [supLin, bernoulliProc]
    congr 1
    funext v
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have h1 := fintypeAvg_sup'_mul_le hV hC (c := fun i ↦ g i - tailPart C (g i))
    fun i ↦ abs_sub_tailPart_le hC (g i)
  have h2 := mul_fintypeAvg_sup'_tail_le_log hV l C g
  have h3 := fintypeAvg_mono hsplit
  rw [fintypeAvg_add] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hl.le
  have h5 := mul_le_mul_of_nonneg_left h1 hl.le
  rw [mul_add] at h4
  linarith

private lemma integrable_avg_sign_sup {V : Finset (Fin n → ℝ)} (hV : V.Nonempty) :
    Integrable (fun g ↦ fintypeAvg (fun e : Fin n → Bool ↦
      supLin V hV (fun i ↦ boolSign (e i) * g i))) (stdGaussianPi n) := by
  have hi : ∀ e : Fin n → Bool, Integrable (fun g ↦
      supLin V hV (fun i ↦ boolSign (e i) * g i)) (stdGaussianPi n) := fun e =>
    (measurePreserving_signMul e).integrable_comp_of_integrable (g := supLin V hV)
      (integrable_supLin (Y := id) integrable_coord hV)
  exact (integrable_finsetSum univ fun e _ ↦ hi e).const_mul
    (Fintype.card (Fin n → Bool) : ℝ)⁻¹

/-- The key estimate behind the main step of Talagrand's proof: truncating the Gaussian
variables at level `C`, the bounded part is controlled by the contraction principle and the
tail part by its Laplace transform. If `V` is finite and nonempty, `λ > 0`, `C ≥ 0`,
`|λ vᵢ| ≤ 1` and `‖v‖₂ ≤ σ` for `v ∈ V`, then
`λ E max_{v ∈ V} ⟨v, g⟩ ≤ λ C E max_{v ∈ V} ∑ᵢ vᵢ εᵢ + log |V| + 2 e^{2 − C} λ² σ²`. -/
theorem mul_finSupMean_gauss_le {V : Finset (Fin n → ℝ)} (hV : V.Nonempty) {l C σ : ℝ}
    (hl : 0 < l) (hC : 0 ≤ C) (hlv : ∀ v ∈ V, ∀ i, |l * v i| ≤ 1)
    (hσ : ∀ v ∈ V, ∑ i, v i ^ 2 ≤ σ ^ 2) :
    l * finSupMean (stdGaussianPi n) gaussProc V ≤
      l * (C * finSupMean (rademacherMeasure n) bernoulliProc V) +
        (Real.log #V + l ^ 2 * σ ^ 2 * (2 * exp (2 - C))) := by
  obtain ⟨Y₀, hY₀def⟩ : ∃ Y₀ : ℝ, Y₀ = #V * exp (l ^ 2 * σ ^ 2 * (2 * exp (2 - C))) :=
    ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = finSupMean (rademacherMeasure n) bernoulliProc V := ⟨_, rfl⟩
  rw [← hRdef]
  have hcard : (0 : ℝ) < #V := by exact_mod_cast hV.card_pos
  have hY₀ : 0 < Y₀ := by rw [hY₀def]; positivity
  have hYint := integrable_tailLaplace hlv C
  have hYle : ∫ g, tailLaplace V l C g ∂(stdGaussianPi n) ≤ Y₀ :=
    hY₀def ▸ integral_tailLaplace_le hlv hσ C
  have hpt : ∀ g : Fin n → ℝ,
      l * fintypeAvg (fun e : Fin n → Bool ↦ supLin V hV (fun i ↦ boolSign (e i) * g i)) ≤
        (l * (C * R) + (Real.log Y₀ - 1)) + tailLaplace V l C g / Y₀ := by
    intro g
    have h := mul_fintypeAvg_supLin_le hV hl hC g
    rw [← hRdef] at h
    have hYpos := tailLaplace_pos hV l C g
    have h3 := Real.log_le_sub_one_of_pos (div_pos hYpos hY₀)
    rw [Real.log_div hYpos.ne' hY₀.ne'] at h3
    linarith
  have hint : Integrable (fun g ↦ (l * (C * R) + (Real.log Y₀ - 1)) +
      tailLaplace V l C g / Y₀) (stdGaussianPi n) :=
    (integrable_const _).add (hYint.div_const _)
  have hL : Integrable (fun g ↦ l * fintypeAvg (fun e : Fin n → Bool ↦
      supLin V hV (fun i ↦ boolSign (e i) * g i))) (stdGaussianPi n) := by
    exact (integrable_avg_sign_sup hV).const_mul l
  have hmono := integral_mono hL hint hpt
  rw [integral_const_mul, ← finSupMean_gauss_eq_integral_fintypeAvg hV,
    integral_add (integrable_const _) (hYint.div_const _), integral_const,
    integral_div] at hmono
  simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
  have hYd : (∫ g, tailLaplace V l C g ∂(stdGaussianPi n)) / Y₀ ≤ 1 :=
    (div_le_one hY₀).2 hYle
  have hlogY₀ : Real.log Y₀ = Real.log #V + l ^ 2 * σ ^ 2 * (2 * exp (2 - C)) := by
    rw [hY₀def, Real.log_mul hcard.ne' (exp_pos _).ne', Real.log_exp]
  linarith

/-! ### Sudakov's minoration for the canonical Gaussian process -/

/-- `e √(2π) ≤ 8`. -/
theorem exp_one_mul_sqrt_two_pi_le_eight : exp 1 * √(2 * π) ≤ 8 := by
  have he : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this; linarith
  have hs : √(2 * π) ≤ 8 / 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_d2
    nlinarith
  calc exp 1 * √(2 * π) ≤ 3 * (8 / 3) :=
        mul_le_mul he hs (Real.sqrt_nonneg _) (by norm_num)
    _ = 8 := by norm_num

/-- **Sudakov's minoration** for the canonical Gaussian process of [BL14] (p. 1168), from the
library's finite form (`GaussianComparison.sudakov_minoration`): if `V` has at least `128`
points with `‖v − w‖₂ ≥ r` for `v ≠ w`, then `E max_{v ∈ V} ∑ᵢ vᵢ gᵢ ≥ (3/10) r √log |V|`.
(The threshold `128` and the constant `3/10` are the library's own; this is the Gaussian
minoration on which Talagrand's proof rests, display (5.62) of Talagrand (2014), p. 142, with
an explicit constant for `|V| ≥ 128`.) -/
theorem le_finSupMean_gauss_of_sep {V : Finset (Fin n → ℝ)} (hcard : 128 ≤ #V) {r : ℝ}
    (hr : 0 ≤ r) (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → r ≤ lTwoDist v w) :
    3 / 10 * r * √(Real.log #V) ≤ finSupMean (stdGaussianPi n) gaussProc V := by
  obtain ⟨k, hk⟩ : ∃ k, #V = k + 1 := ⟨#V - 1, by omega⟩
  have hV : V.Nonempty := card_pos.1 (by omega)
  have hk127 : (127 : ℝ) ≤ k := by exact_mod_cast (show 127 ≤ k by omega)
  let e : Fin (k + 1) ≃ V := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hk])).symm
  set A : Matrix (Fin (k + 1)) (Fin n) ℝ := Matrix.of fun i l ↦ (e i : Fin n → ℝ) l with hA
  have hsepA : ∀ i j, i ≠ j → r ^ 2 ≤ ∑ l, (A i l - A j l) ^ 2 := by
    intro i j hij
    have hne : (e i : Fin n → ℝ) ≠ e j := fun h ↦ hij (e.injective (Subtype.ext h))
    have h := hsep _ (e i).2 _ (e j).2 hne
    have h2 := pow_le_pow_left₀ hr h 2
    rw [lTwoDist, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
    simpa [hA] using h2
  have hc8 := exp_one_mul_sqrt_two_pi_le_eight
  have hck : exp 1 * √(2 * π) ≤ k := by linarith
  have hsud := GaussianComparison.sudakov_minoration A hr hsepA hck
  have hcomp : ∫ x, GaussianApprox.vmax (A.mulVec x) ∂GaussianComparison.gaussPi (Fin n) ≤
      finSupMean (stdGaussianPi n) gaussProc V := by
    change _ ≤ MajorizingMeasureLower.gaussSupMean V
    rw [MajorizingMeasureLower.gaussSupMean_of_nonempty hV]
    refine integral_mono (GaussianComparison.integrable_vmax_mulVec A)
      (MajorizingMeasureLower.integrable_sup'_lin V hV) fun x ↦ ?_
    refine sup'_le _ _ fun i _ ↦ ?_
    have : A.mulVec x i = ∑ l, (e i : Fin n → ℝ) l * x l := by
      simp [hA, Matrix.mulVec, dotProduct]
    rw [this]
    exact le_sup' (fun v : Fin n → ℝ ↦ ∑ l, v l * x l) (e i).2
  -- numerics
  have hcpos : 0 < exp 1 * √(2 * π) := by positivity
  have hkc : 0 < (k : ℝ) / (exp 1 * √(2 * π)) := by positivity
  have hsq : ((k : ℝ) + 1) ≤ ((k : ℝ) / (exp 1 * √(2 * π))) ^ 2 := by
    have h1 : (k : ℝ) / 8 ≤ (k : ℝ) / (exp 1 * √(2 * π)) :=
      div_le_div_of_nonneg_left (by linarith) hcpos hc8
    have h2 : ((k : ℝ) / 8) ^ 2 ≤ ((k : ℝ) / (exp 1 * √(2 * π))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  have hlog : Real.log ((k : ℝ) + 1) ≤ 2 * Real.log ((k : ℝ) / (exp 1 * √(2 * π))) := by
    have := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hcardR : ((#V : ℕ) : ℝ) = (k : ℝ) + 1 := by rw [hk]; push_cast; ring
  have hsqrt : √(Real.log #V) ≤ √2 * √(Real.log ((k : ℝ) / (exp 1 * √(2 * π)))) := by
    rw [hcardR, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have he : exp (-1) ≤ 2 / 5 := by
    rw [Real.exp_neg]
    have := Real.exp_one_gt_d9
    rw [inv_le_comm₀ (exp_pos 1) (by norm_num)]
    norm_num at this ⊢
    linarith
  have hconst : 3 / 10 * √2 ≤ (1 - exp (-1)) / √2 := by
    have h2 : 0 < √2 := by positivity
    rw [le_div_iff₀ h2, mul_assoc, Real.mul_self_sqrt (by norm_num)]
    linarith
  set s := √(Real.log ((k : ℝ) / (exp 1 * √(2 * π))))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  calc 3 / 10 * r * √(Real.log #V) ≤ 3 / 10 * r * (√2 * s) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = r * s * (3 / 10 * √2) := by ring
    _ ≤ r * s * ((1 - exp (-1)) / √2) := mul_le_mul_of_nonneg_left hconst (by positivity)
    _ = (1 - exp (-1)) / √2 * r * s := by ring
    _ ≤ _ := hsud.trans hcomp

/-! ### The main step of Talagrand's proof -/

/-- Two points of a finite set `F`: `‖v − w‖₂ ≤ 2√3 E max_{t ∈ F} ∑ᵢ tᵢ εᵢ` (Lemma 2.1 of
[BL14], p. 1175, in the form `ofReal_lTwoDist_le_bernoulliB`). -/
theorem lTwoDist_le_finSupMean {F : Finset (Fin n → ℝ)} {v w : Fin n → ℝ} (hv : v ∈ F)
    (hw : w ∈ F) :
    lTwoDist v w ≤ 2 * √3 * finSupMean (rademacherMeasure n) bernoulliProc F := by
  have h := ofReal_lTwoDist_le_bernoulliB (T := (F : Set (Fin n → ℝ))) hv hw
  rw [bernoulliB_coe_finset, ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (finSupMean_rad_nonneg F))).1 h

/-- `2 e^{2 − 13} ≤ 1/1024`. -/
theorem two_mul_exp_neg_eleven_le : 2 * exp (2 - 13) ≤ 1 / 1024 := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have h11 : (2 : ℝ) ^ 11 ≤ exp 11 := by
    have : exp 11 = exp 1 ^ 11 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    exact pow_le_pow_left₀ (by norm_num) h2 11
  have : exp (2 - 13) = (exp 11)⁻¹ := by rw [← Real.exp_neg]; norm_num
  rw [this]
  have hpos : (0 : ℝ) < 2 ^ 11 := by norm_num
  have := inv_anti₀ hpos h11
  norm_num at this ⊢
  linarith

/-- The main step of Talagrand's proof of the Bernoulli Sudakov minoration (Theorem 2.7 of
[BL14]; M. Talagrand (2005), *The Generic Chaining*, Theorem 4.2.4; the proof followed is that of
Talagrand (2014), *Upper and Lower Bounds for Stochastic Processes*, Proposition 5.3.5,
pp. 143–145), with explicit constants: if the points of a finite
nonempty set `V ⊆ ℝⁿ` satisfy `‖v − w‖₂ ≥ r` for `v ≠ w`, `‖v‖₂ ≤ 2r` and `‖v‖_∞ ≤ b`, and
`16 b √log |V| ≤ r`, then `E max_{v ∈ V} ∑ᵢ vᵢ εᵢ ≥ r √log |V| / 75`.

The proof is Talagrand's: Sudakov's minoration for the Gaussian process
(`le_finSupMean_gauss_of_sep`, for `|V| ≥ 128`), the representation `gᵢ = εᵢ |gᵢ|`, the
contraction principle for the part `|gᵢ| ≤ 13`, and the Laplace transform of the part
`|gᵢ| > 13` (`mul_finSupMean_gauss_le`). For `|V| < 128` the two-point bound
`lTwoDist_le_finSupMean` suffices. Talagrand states the condition as `L₁ √log N ≤ a/b` with an
unspecified `L₁` and works with the largest admissible `N ≤ m`; here the condition is imposed
on `|V|` directly, and the general case is `le_finSupMean_of_sep_of_sqrt_log_le`. -/
theorem le_finSupMean_of_sep_of_norm_le {V : Finset (Fin n → ℝ)} (hV : V.Nonempty) {r b : ℝ}
    (hr : 0 < r) (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → r ≤ lTwoDist v w)
    (hnorm : ∀ v ∈ V, ∑ i, v i ^ 2 ≤ (2 * r) ^ 2) (hinf : ∀ v ∈ V, ∀ i, |v i| ≤ b)
    (hcard : 16 * b * √(Real.log #V) ≤ r) :
    r * √(Real.log #V) / 75 ≤ finSupMean (rademacherMeasure n) bernoulliProc V := by
  set R := finSupMean (rademacherMeasure n) bernoulliProc V with hRdef
  have hR0 : 0 ≤ R := finSupMean_rad_nonneg V
  set s := √(Real.log #V) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  by_cases h128 : 128 ≤ #V
  · have hlogpos : 0 < Real.log #V :=
      Real.log_pos (by exact_mod_cast (show 1 < #V by omega))
    have hspos : 0 < s := Real.sqrt_pos.2 hlogpos
    have hs2 : s ^ 2 = Real.log #V := Real.sq_sqrt hlogpos.le
    have hG := le_finSupMean_gauss_of_sep h128 hr.le hsep
    set l := 16 * s / r with hldef
    have hl : 0 < l := by positivity
    have hlr : l * r = 16 * s := by rw [hldef]; field_simp
    have hlv : ∀ v ∈ V, ∀ i, |l * v i| ≤ 1 := by
      intro v hv i
      rw [abs_mul, abs_of_pos hl]
      calc l * |v i| ≤ l * b := mul_le_mul_of_nonneg_left (hinf v hv i) hl.le
        _ = 16 * b * s / r := by rw [hldef]; ring
        _ ≤ 1 := (div_le_one hr).2 hcard
    have key := mul_finSupMean_gauss_le hV hl (C := 13) (by norm_num) hlv hnorm
    rw [← hRdef] at key
    have hK := two_mul_exp_neg_eleven_le
    have hK0 : 0 ≤ 2 * exp (2 - 13) := by positivity
    have hterm : l ^ 2 * (2 * r) ^ 2 * (2 * exp (2 - 13)) ≤ s ^ 2 := by
      have : l ^ 2 * (2 * r) ^ 2 = 1024 * s ^ 2 := by
        rw [show l ^ 2 * (2 * r) ^ 2 = 4 * (l * r) ^ 2 by ring, hlr]; ring
      rw [this]
      exact (mul_le_mul_of_nonneg_left hK (by positivity)).trans_eq (by ring)
    have hlG : l * (3 / 10 * r * s) ≤ l * finSupMean (stdGaussianPi n) gaussProc V :=
      mul_le_mul_of_nonneg_left hG hl.le
    have h1 : l * (3 / 10 * r * s) = 24 / 5 * s ^ 2 := by
      rw [show l * (3 / 10 * r * s) = 3 / 10 * (l * r) * s by ring, hlr]; ring
    -- `24/5 s² ≤ 13 l R + 2 s²`
    have h2 : 14 / 5 * s ^ 2 ≤ 13 * (l * R) := by nlinarith
    -- multiply by `r`
    have h3 : 14 / 5 * s ^ 2 * r ≤ 13 * 16 * s * R := by
      have := mul_le_mul_of_nonneg_right h2 hr.le
      calc 14 / 5 * s ^ 2 * r ≤ 13 * (l * R) * r := this
        _ = 13 * (l * r) * R := by ring
        _ = 13 * 16 * s * R := by rw [hlr]; ring
    have h4 : 14 / 5 * s * r ≤ 208 * R := by
      have : s * (14 / 5 * s * r) ≤ s * (208 * R) := by nlinarith
      exact le_of_mul_le_mul_left this hspos
    linarith
  · push Not at h128
    rcases Nat.lt_or_ge 1 #V with h1 | h1
    · obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.1 h1
      have hd := (hsep v hv w hw hvw).trans (lTwoDist_le_finSupMean hv hw)
      rw [← hRdef] at hd
      have hlog : Real.log #V ≤ 144 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < #V by exact_mod_cast hV.card_pos)
        have h127 : ((#V : ℕ) : ℝ) ≤ 127 := by exact_mod_cast (show #V ≤ 127 by omega)
        linarith
      have hs12 : s ≤ 12 := by
        rw [hsdef, Real.sqrt_le_left (by norm_num)]; linarith
      have h3 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have : r * s ≤ 2 * √3 * R * 12 :=
        mul_le_mul hd hs12 hs0 (by positivity)
      nlinarith
    · have : #V = 1 := le_antisymm h1 hV.card_pos
      rw [hsdef, this]
      simp [hR0]

/-! ### Theorem 2.7 of [BL14] when `√log m` is small compared with `a/b` -/

theorem lTwoDist_sub_sub (u w t : Fin n → ℝ) : lTwoDist (u - t) (w - t) = lTwoDist u w := by
  simp only [lTwoDist, Pi.sub_apply, sub_sub_sub_cancel_right]

/-- Translation invariance: `E max_{u ∈ U} ∑ᵢ (uᵢ − tᵢ) εᵢ = E max_{u ∈ U} ∑ᵢ uᵢ εᵢ`. -/
theorem finSupMean_image_sub (U : Finset (Fin n → ℝ)) (t : Fin n → ℝ) :
    finSupMean (rademacherMeasure n) bernoulliProc (U.image (· - t)) =
      finSupMean (rademacherMeasure n) bernoulliProc U := by
  classical
  by_cases hU : U.Nonempty
  · rw [finSupMean_eq_fintypeAvg (hU.image _), finSupMean_eq_fintypeAvg hU]
    have : ∀ e, (U.image (· - t)).sup' (hU.image _) (fun s ↦ bernoulliProc s e) =
        U.sup' hU (fun u ↦ bernoulliProc u e) - bernoulliProc t e := by
      intro e
      rw [sup'_image]
      have h := apply_sup'_eq_sup'_comp hU (f := fun u ↦ bernoulliProc u e)
        (fun x ↦ x - bernoulliProc t e) fun x y ↦ (max_sub_sub_right x y _).symm
      rw [show ((fun s ↦ bernoulliProc s e) ∘ (· - t)) =
          (fun x ↦ x - bernoulliProc t e) ∘ (fun u ↦ bernoulliProc u e) from
        funext fun u ↦ bernoulliProc_sub u t e]
      exact h.symm
    simp_rw [this]
    rw [fintypeAvg_sub, fintypeAvg_bernoulliProc, sub_zero]
  · rw [not_nonempty_iff_eq_empty] at hU
    subst hU
    simp

/-- The counting step of Talagrand's proof of the Bernoulli Sudakov minoration (Talagrand
(2014), proof of Theorem 5.3.3, p. 145). Let
`T ⊆ ℝⁿ` be finite and `a`-separated, and write `ρₖ = 2ᵏ a/2`. Suppose that for every `k`,
every `ρₖ`-separated nonempty `U ⊆ T` inside a ball `B(t, 2ρₖ)` with `t ∈ T` has at most
`Mₖ` points. Then every `S ⊆ T` inside a ball `B(t, ρₖ)` with `t ∈ S` has at most
`∏_{j < k} Mⱼ` points. -/
theorem card_le_prod_of_packing {T : Finset (Fin n → ℝ)} {a : ℝ} (ha : 0 < a)
    (hsep : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → a ≤ lTwoDist s t) (M : ℕ → ℝ) (hM0 : ∀ k, 0 ≤ M k)
    (hM : ∀ k : ℕ, ∀ U ⊆ T, ∀ t ∈ T, U.Nonempty →
      (∀ u ∈ U, lTwoDist u t ≤ 2 * (2 ^ k * a / 2)) →
      (∀ u ∈ U, ∀ w ∈ U, u ≠ w → 2 ^ k * a / 2 ≤ lTwoDist u w) → (#U : ℝ) ≤ M k) (k : ℕ) :
    ∀ S ⊆ T, ∀ t ∈ S, (∀ s ∈ S, lTwoDist s t ≤ 2 ^ k * a / 2) →
      (#S : ℝ) ≤ ∏ j ∈ range k, M j := by
  classical
  induction k with
  | zero =>
    intro S hST t ht hS
    simp only [range_zero, prod_empty]
    have : #S ≤ 1 := by
      refine card_le_one.2 fun s hs s' hs' ↦ ?_
      by_contra hne
      have h1 : ∀ x ∈ S, x = t := by
        intro x hx
        by_contra hxt
        have := hsep x (hST hx) t (hST ht) hxt
        have := hS x hx
        rw [pow_zero, one_mul] at this
        linarith
      exact hne ((h1 s hs).trans (h1 s' hs').symm)
    exact_mod_cast this
  | succ k ih =>
    intro S hST t ht hS
    set ρ := 2 ^ k * a / 2 with hρ
    have hρpos : 0 < ρ := by positivity
    have hS' : ∀ s ∈ S, lTwoDist s t ≤ 2 * ρ := by
      intro s hs
      have := hS s hs
      rw [pow_succ] at this
      linarith
    let P : Finset (Fin n → ℝ) → Prop :=
      fun U ↦ ∀ u ∈ U, ∀ w ∈ U, u ≠ w → ρ ≤ lTwoDist u w
    have htmem : {t} ∈ S.powerset.filter P := by
      simp only [mem_filter, mem_powerset, singleton_subset_iff, P]
      exact ⟨ht, fun u hu w hw huw ↦ absurd ((mem_singleton.1 hu).trans
        (mem_singleton.1 hw).symm) huw⟩
    obtain ⟨U, hUmem, hUmax⟩ := exists_max_image (S.powerset.filter P) card ⟨_, htmem⟩
    rw [mem_filter, mem_powerset] at hUmem
    obtain ⟨hUS, hUP⟩ := hUmem
    have hUne : U.Nonempty := by
      have := hUmax _ htmem
      rw [card_singleton] at this
      exact card_pos.1 (by omega)
    have hcover : ∀ s ∈ S, ∃ u ∈ U, lTwoDist s u ≤ ρ := by
      intro s hs
      by_contra hcon
      push Not at hcon
      have hsU : s ∉ U := fun h ↦ by
        have := hcon s h
        rw [lTwoDist_self] at this
        linarith
      have hins : insert s U ∈ S.powerset.filter P := by
        rw [mem_filter, mem_powerset]
        refine ⟨insert_subset hs hUS, fun u hu w hw huw ↦ ?_⟩
        rcases mem_insert.1 hu with rfl | hu'
        · rcases mem_insert.1 hw with rfl | hw'
          · exact absurd rfl huw
          · exact (hcon w hw').le
        · rcases mem_insert.1 hw with rfl | hw'
          · rw [lTwoDist_comm]; exact (hcon u hu').le
          · exact hUP u hu' w hw' huw
      have := hUmax _ hins
      rw [card_insert_of_notMem hsU] at this
      omega
    have hUM : (#U : ℝ) ≤ M k := hM k U (hUS.trans hST) t (hST ht) hUne
      (fun u hu ↦ hS' u (hUS hu)) hUP
    have hsub : S ⊆ U.biUnion (fun u ↦ S.filter (fun s ↦ lTwoDist s u ≤ ρ)) := by
      intro s hs
      obtain ⟨u, hu, hsu⟩ := hcover s hs
      exact mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨hs, hsu⟩⟩
    have hpiece : ∀ u ∈ U, (#(S.filter (fun s ↦ lTwoDist s u ≤ ρ)) : ℝ) ≤
        ∏ j ∈ range k, M j := by
      intro u hu
      refine ih _ ((filter_subset _ _).trans hST) u
        (mem_filter.2 ⟨hUS hu, by rw [lTwoDist_self]; exact hρpos.le⟩) fun s hs ↦ ?_
      exact (mem_filter.1 hs).2
    have hcard : (#S : ℝ) ≤ ∑ u ∈ U, (#(S.filter (fun s ↦ lTwoDist s u ≤ ρ)) : ℝ) := by
      have := (card_le_card hsub).trans card_biUnion_le
      exact_mod_cast this
    have hprod0 : 0 ≤ ∏ j ∈ range k, M j := prod_nonneg fun j _ ↦ hM0 j
    calc (#S : ℝ) ≤ ∑ u ∈ U, (#(S.filter (fun s ↦ lTwoDist s u ≤ ρ)) : ℝ) := hcard
      _ ≤ ∑ _u ∈ U, ∏ j ∈ range k, M j := sum_le_sum hpiece
      _ = #U * ∏ j ∈ range k, M j := by rw [sum_const, nsmul_eq_mul]
      _ ≤ M k * ∏ j ∈ range k, M j := mul_le_mul_of_nonneg_right hUM hprod0
      _ = ∏ j ∈ range (k + 1), M j := by rw [prod_range_succ, mul_comm]

/-- **Theorem 2.7** of [BL14] (Talagrand (2005), *The Generic Chaining*, Theorem 4.2.4;
Talagrand (2014), Theorem 5.3.3, p. 142) in the regime `64 b √log |T| ≤ a`:
if a finite nonempty `T ⊆ ℝⁿ` is `a`-separated in `ℓ²` and
`‖t‖_∞ ≤ b` on `T`, then `E max_{t ∈ T} ∑ᵢ tᵢ εᵢ ≥ a √log |T| / 174`. The proof is
Talagrand's iteration: by `le_finSupMean_of_sep_of_norm_le` applied to translates, a ball of
radius `2ρ` contains at most `exp(75² B²/ρ²)` points that are `ρ`-separated, `B` the left side
of the conclusion; then `card_le_prod_of_packing` with `ρₖ = 2ᵏ a/2` and `∑ₖ ρₖ⁻² ≤ 16/(3a²)`. -/
theorem le_finSupMean_of_sep_of_sqrt_log_le {T : Finset (Fin n → ℝ)} (hT : T.Nonempty)
    {a b : ℝ} (ha : 0 < a) (hsep : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → a ≤ lTwoDist s t)
    (hinf : ∀ t ∈ T, ∀ i, |t i| ≤ b) (hreg : 64 * b * √(Real.log #T) ≤ a) :
    a * √(Real.log #T) / 174 ≤ finSupMean (rademacherMeasure n) bernoulliProc T := by
  classical
  set B := finSupMean (rademacherMeasure n) bernoulliProc T with hBdef
  have hB0 : 0 ≤ B := finSupMean_rad_nonneg T
  set M : ℕ → ℝ := fun k ↦ exp (75 ^ 2 * B ^ 2 / (2 ^ k * a / 2) ^ 2) with hMdef
  have hM : ∀ k : ℕ, ∀ U ⊆ T, ∀ t ∈ T, U.Nonempty →
      (∀ u ∈ U, lTwoDist u t ≤ 2 * (2 ^ k * a / 2)) →
      (∀ u ∈ U, ∀ w ∈ U, u ≠ w → 2 ^ k * a / 2 ≤ lTwoDist u w) → (#U : ℝ) ≤ M k := by
    intro k U hUT t ht hUne hball hUsep
    set ρ := 2 ^ k * a / 2 with hρ
    have hρa : a / 2 ≤ ρ := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      rw [hρ]; nlinarith
    have hρpos : 0 < ρ := by linarith
    set V := U.image (· - t) with hVdef
    have hinjV : Function.Injective (fun u : Fin n → ℝ ↦ u - t) := sub_left_injective
    have hcardV : #V = #U := card_image_of_injective _ hinjV
    have hVne : V.Nonempty := hUne.image _
    have hlogU : Real.log #U ≤ Real.log #T :=
      Real.log_le_log (by exact_mod_cast hUne.card_pos) (by exact_mod_cast card_le_card hUT)
    have hVcard : 16 * (2 * b) * √(Real.log #V) ≤ ρ := by
      rw [hcardV]
      rcases le_or_gt 0 b with hb | hb
      · have := Real.sqrt_le_sqrt hlogU
        have h2 : 32 * b * √(Real.log #U) ≤ 32 * b * √(Real.log #T) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        linarith
      · have : 16 * (2 * b) * √(Real.log #U) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
        linarith
    have hP := le_finSupMean_of_sep_of_norm_le hVne hρpos
      (by
        intro v hv w hw hvw
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
        obtain ⟨u', hu', rfl⟩ := mem_image.1 hw
        rw [lTwoDist_sub_sub]
        exact hUsep u hu u' hu' fun h ↦ hvw (by rw [h]))
      (by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
        have h := hball u hu
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
        rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
        simpa using h2)
      (by
        intro v hv i
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
        calc |(u - t) i| = |u i - t i| := rfl
          _ ≤ |u i| + |t i| := abs_sub _ _
          _ ≤ b + b := add_le_add (hinf u (hUT hu) i) (hinf t ht i)
          _ = 2 * b := by ring)
      hVcard
    rw [hVdef, finSupMean_image_sub, hcardV] at hP
    have hPB : ρ * √(Real.log #U) / 75 ≤ B := hP.trans (finSupMean_rad_mono hUT)
    have hs : √(Real.log #U) ≤ 75 * B / ρ := by
      rw [le_div_iff₀ hρpos]; linarith
    have hlog : Real.log #U ≤ 75 ^ 2 * B ^ 2 / ρ ^ 2 := by
      have hlog0 : 0 ≤ Real.log #U := Real.log_nonneg (by exact_mod_cast hUne.card_pos)
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      rw [Real.sq_sqrt hlog0, div_pow, mul_pow] at this
      exact this
    have hUpos : (0 : ℝ) < #U := by exact_mod_cast hUne.card_pos
    calc (#U : ℝ) = exp (Real.log #U) := (Real.exp_log hUpos).symm
      _ ≤ M k := exp_le_exp.2 hlog
  obtain ⟨t₀, ht₀⟩ := hT
  set D := ∑ s ∈ T, lTwoDist s t₀ with hD
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 * D / a) (by norm_num : (1 : ℝ) < 2)
  have hball : ∀ s ∈ T, lTwoDist s t₀ ≤ 2 ^ K * a / 2 := by
    intro s hs
    have h1 : lTwoDist s t₀ ≤ D :=
      single_le_sum (f := fun s ↦ lTwoDist s t₀) (fun _ _ ↦ Real.sqrt_nonneg _) hs
    rw [div_lt_iff₀ ha] at hK
    linarith
  have hcount := card_le_prod_of_packing ha hsep M (fun k ↦ (exp_pos _).le) hM K T
    subset_rfl t₀ ht₀ hball
  -- the geometric sum
  have hgeom : ∑ j ∈ range K, 75 ^ 2 * B ^ 2 / (2 ^ j * a / 2) ^ 2 ≤
      75 ^ 2 * B ^ 2 * (4 / a ^ 2) * (4 / 3) := by
    have hterm : ∀ j, 75 ^ 2 * B ^ 2 / (2 ^ j * a / 2) ^ 2 =
        75 ^ 2 * B ^ 2 * (4 / a ^ 2) * (1 / 4) ^ j := by
      intro j
      have hq : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
      rw [div_pow, mul_pow, hq, one_div, inv_pow]
      field_simp
      ring
    simp_rw [hterm]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
    have : (0 : ℝ) ≤ (1 / 4) ^ K := by positivity
    linarith
  have hTpos : (0 : ℝ) < #T := by exact_mod_cast card_pos.2 ⟨t₀, ht₀⟩
  have hlogT : Real.log #T ≤ 75 ^ 2 * B ^ 2 * (4 / a ^ 2) * (4 / 3) := by
    have h1 : Real.log #T ≤ Real.log (∏ j ∈ range K, M j) :=
      Real.log_le_log hTpos hcount
    rw [hMdef, ← Real.exp_sum, Real.log_exp] at h1
    linarith
  have hlog0 : 0 ≤ Real.log #T := Real.log_nonneg (by exact_mod_cast hTpos)
  have hsq : (a * √(Real.log #T)) ^ 2 ≤ (174 * B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlog0]
    have : a ^ 2 * Real.log #T ≤ a ^ 2 * (75 ^ 2 * B ^ 2 * (4 / a ^ 2) * (4 / 3)) :=
      mul_le_mul_of_nonneg_left hlogT (by positivity)
    have h2 : a ^ 2 * (75 ^ 2 * B ^ 2 * (4 / a ^ 2) * (4 / 3)) = 30000 * B ^ 2 := by
      field_simp; ring
    nlinarith [sq_nonneg B]
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  linarith

/-! ### Theorem 2.7 of [BL14] -/

/-- **Theorem 2.7** of [BL14] (p. 1176; M. Talagrand (1993), *Ann. Probab.* 21, 362–432;
M. Talagrand (2005), *The Generic Chaining*, Springer, Theorem 4.2.4; proof as in Talagrand
(2014), *Upper and Lower Bounds for Stochastic Processes*, Theorem 5.3.3, p. 142),
with `L₃ = 20000`: if `t₁, …, t_m ∈ ℝⁿ` (`m ≥ 1`) satisfy `‖tₗ − tₗ'‖₂ ≥ a` for `l ≠ l'` and
`‖tₗ‖_∞ ≤ b`, with `a, b > 0`, then
`E max_{l ≤ m} ∑ᵢ t_{l,i} εᵢ ≥ min(a √log m, a²/b) / 20000`.

This discharges the hypothesis `BernoulliSudakovMinoration`. When `64 b √log m ≤ a` it is
`le_finSupMean_of_sep_of_sqrt_log_le`. Otherwise the theorem is applied to the first
`m' = ⌊exp((a/(64b))²)⌋` points: if `m' ≥ 2`, then `log m' ≥ (a/(64b))²/2` gives the bound
`a²/b` up to the constant; if `m' = 1`, then `a < 64 b` and two points suffice
(`lTwoDist_le_finSupMean`). The constant is explicit; [BL14] and Talagrand write a universal
`L`. -/
theorem bernoulliSudakovMinoration : BernoulliSudakovMinoration 20000 := by
  intro n m hm t a b ha hb hsep hinf
  classical
  have hinj : Function.Injective t := by
    intro l l' h
    by_contra hne
    have := hsep l l' hne
    rw [h, lTwoDist_self] at this
    linarith
  -- the first `k` points
  let F : ∀ k, k ≤ m → Finset (Fin n → ℝ) := fun k hk ↦
    univ.image (fun j : Fin k ↦ t (Fin.castLE hk j))
  have hFcard : ∀ k (hk : k ≤ m), #(F k hk) = k := fun k hk ↦ by
    change #(univ.image (fun j : Fin k ↦ t (Fin.castLE hk j))) = k
    rw [card_image_of_injective _ fun j j' h ↦ Fin.castLE_injective hk (hinj h), card_univ,
      Fintype.card_fin]
  have hFsub : ∀ k (hk : k ≤ m), ((F k hk : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) ⊆
      Set.range t := fun k hk x hx ↦ by
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    exact ⟨_, rfl⟩
  have hFsep : ∀ k (hk : k ≤ m), ∀ s ∈ F k hk, ∀ s' ∈ F k hk, s ≠ s' → a ≤ lTwoDist s s' := by
    intro k hk s hs s' hs' hss'
    obtain ⟨j, -, rfl⟩ := mem_image.1 hs
    obtain ⟨j', -, rfl⟩ := mem_image.1 hs'
    exact hsep _ _ fun h ↦ hss' (by rw [h])
  have hFinf : ∀ k (hk : k ≤ m), ∀ s ∈ F k hk, ∀ i, |s i| ≤ b := by
    intro k hk s hs i
    obtain ⟨j, -, rfl⟩ := mem_image.1 hs
    exact hinf _ i
  have hFne : ∀ k (hk : k ≤ m), 0 < k → (F k hk).Nonempty := fun k hk hk0 ↦
    card_pos.1 (by rw [hFcard]; exact hk0)
  -- it suffices to bound a finite subfamily
  suffices h : ∃ k, ∃ hk : k ≤ m, min (a * √(Real.log m)) (a ^ 2 / b) / 20000 ≤
      finSupMean (rademacherMeasure n) bernoulliProc (F k hk) by
    obtain ⟨k, hk, hle⟩ := h
    calc ENNReal.ofReal (min (a * √(Real.log m)) (a ^ 2 / b) / 20000)
        ≤ ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc (F k hk)) :=
          ENNReal.ofReal_le_ofReal hle
      _ = bernoulliB ((F k hk : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
          (bernoulliB_coe_finset _).symm
      _ ≤ bernoulliB (Set.range t) := bernoulliB_mono (hFsub k hk)
  have hmin1 : min (a * √(Real.log m)) (a ^ 2 / b) ≤ a * √(Real.log m) := min_le_left _ _
  have hmin2 : min (a * √(Real.log m)) (a ^ 2 / b) ≤ a ^ 2 / b := min_le_right _ _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases hreg : 64 * b * √(Real.log m) ≤ a
  · refine ⟨m, le_rfl, ?_⟩
    have h := le_finSupMean_of_sep_of_sqrt_log_le (hFne m le_rfl hm) ha (hFsep m le_rfl)
      (hFinf m le_rfl) (by rw [hFcard]; exact hreg)
    rw [hFcard] at h
    have h0 : 0 ≤ a * √(Real.log m) := by positivity
    calc min (a * √(Real.log m)) (a ^ 2 / b) / 20000 ≤ a * √(Real.log m) / 20000 :=
          div_le_div_of_nonneg_right hmin1 (by norm_num)
      _ ≤ a * √(Real.log m) / 174 := div_le_div_of_nonneg_left h0 (by norm_num) (by norm_num)
      _ ≤ _ := h
  · push Not at hreg
    set x := (a / (64 * b)) ^ 2 with hx
    have hx0 : 0 ≤ x := sq_nonneg _
    set m' := ⌊exp x⌋₊ with hm'
    have hm'le : (m' : ℝ) ≤ exp x := Nat.floor_le (exp_pos x).le
    have hm'lt : exp x < m' + 1 := Nat.lt_floor_add_one _
    have hm'1 : 1 ≤ m' := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_exp hx0)
    have hxlog : x < Real.log m := by
      have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
      have h1 : a / (64 * b) < √(Real.log m) := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      have := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
      rwa [Real.sq_sqrt hlogm] at this
    have hm'm : m' < m := by
      have : (m' : ℝ) < m := hm'le.trans_lt
        ((Real.lt_log_iff_exp_lt (by linarith)).1 hxlog)
      exact_mod_cast this
    have hxlt : x < Real.log (m' + 1) := (Real.lt_log_iff_exp_lt (by positivity)).2 hm'lt
    rcases Nat.lt_or_ge m' 2 with h2 | h2
    · -- `m' = 1`: two points
      have hm'1' : m' = 1 := by omega
      rw [hm'1'] at hxlt
      norm_num at hxlt
      have hlog2 := Real.log_two_lt_d9
      have hab : a / (64 * b) < 1 := by
        by_contra hcon
        push Not at hcon
        have : 1 ≤ x := by rw [hx]; nlinarith
        norm_num at hlog2
        linarith
      rw [div_lt_one (by positivity)] at hab
      have hm2 : 2 ≤ m := by omega
      refine ⟨2, hm2, ?_⟩
      have hmem : ∀ j : Fin 2, t (Fin.castLE hm2 j) ∈ F 2 hm2 := fun j ↦
        mem_image.2 ⟨j, mem_univ _, rfl⟩
      have hd := lTwoDist_le_finSupMean (hmem 0) (hmem 1)
      have hsep01 := hsep (Fin.castLE hm2 0) (Fin.castLE hm2 1) (by
        intro h
        have := congrArg Fin.val h
        simp at this)
      have h3 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have hR0 := finSupMean_rad_nonneg (F 2 hm2)
      have hab2 : a ^ 2 / b ≤ 64 * a := by
        rw [div_le_iff₀ hb]; nlinarith
      have : a ≤ 4 * finSupMean (rademacherMeasure n) bernoulliProc (F 2 hm2) := by
        nlinarith
      calc min (a * √(Real.log m)) (a ^ 2 / b) / 20000 ≤ a ^ 2 / b / 20000 :=
            div_le_div_of_nonneg_right hmin2 (by norm_num)
        _ ≤ 64 * a / 20000 := div_le_div_of_nonneg_right hab2 (by norm_num)
        _ ≤ _ := by linarith
    · -- `m' ≥ 2`
      have hm'mle : m' ≤ m := hm'm.le
      refine ⟨m', hm'mle, ?_⟩
      have hm'pos : (0 : ℝ) < m' := by exact_mod_cast (show 0 < m' by omega)
      have hlogm' : Real.log m' ≤ x := by
        have := Real.log_le_log hm'pos hm'le
        rwa [Real.log_exp] at this
      have hlog0 : 0 ≤ Real.log m' := Real.log_nonneg (by exact_mod_cast hm'1)
      have hreg' : 64 * b * √(Real.log m') ≤ a := by
        have h1 : √(Real.log m') ≤ a / (64 * b) := by
          rw [Real.sqrt_le_left (by positivity)]; exact hlogm'
        rw [le_div_iff₀ (by positivity)] at h1
        linarith
      have h := le_finSupMean_of_sep_of_sqrt_log_le (hFne m' hm'mle (by omega)) ha
        (hFsep m' hm'mle) (hFinf m' hm'mle) (by rw [hFcard]; exact hreg')
      rw [hFcard] at h
      -- `log (m' + 1) ≤ 2 log m'`
      have hsq : (m' : ℝ) + 1 ≤ (m' : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ m' := by exact_mod_cast h2
        nlinarith
      have hlog2 : Real.log ((m' : ℝ) + 1) ≤ 2 * Real.log m' := by
        have := Real.log_le_log (by positivity) hsq
        rw [Real.log_pow] at this
        push_cast at this
        linarith
      have hxm : x ≤ 2 * Real.log m' := by linarith
      -- `(a/b) · 174/20000 ≤ √log m'`
      have hq : a / b * (174 / 20000) ≤ √(Real.log m') := by
        rw [Real.le_sqrt (by positivity) hlog0]
        have : (a / b * (174 / 20000)) ^ 2 ≤ x / 2 := by
          have hxq : x = (a / b) ^ 2 / 4096 := by
            rw [hx, show a / (64 * b) = a / b / 64 by field_simp]; ring
          rw [hxq, mul_pow]
          have := mul_le_mul_of_nonneg_left (show ((174 : ℝ) / 20000) ^ 2 ≤ 1 / 8192 by
            norm_num) (sq_nonneg (a / b))
          linarith
        linarith
      calc min (a * √(Real.log m)) (a ^ 2 / b) / 20000 ≤ a ^ 2 / b / 20000 :=
            div_le_div_of_nonneg_right hmin2 (by norm_num)
        _ = a * (a / b * (174 / 20000)) / 174 := by field_simp
        _ ≤ a * √(Real.log m') / 174 := by gcongr
        _ ≤ _ := h

/-! ### Propositions 2.8, 2.10 and Corollary 2.9 of [BL14] without hypotheses -/

/-- **Proposition 2.8** of [BL14] (p. 1176) for finite sets, in real form, without hypotheses,
with `L₄ = 20000` and `L₅ = 2 √8`:
`min(a √log m, a²/b)/20000 + minₗ b(Fₗ) ≤ b(⋃ₗ Fₗ) + 2 √8 σ √log m`. The deviations are those
of `finSupMean_biUnion_add_le`. -/
theorem finSupMean_biUnion_add_le_explicit {m : ℕ} [NeZero m] (t : Fin m → Fin n → ℝ)
    {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : 0 ≤ σ)
    (hsep : ∀ l l', l ≠ l' → a ≤ lTwoDist (t l) (t l')) (hinf : ∀ l i, |t l i| ≤ b)
    (F : Fin m → Finset (Fin n → ℝ)) (hFne : ∀ l, (F l).Nonempty)
    (hFball : ∀ l, (F l : Set (Fin n → ℝ)) ⊆ lTwoBall (t l) σ) :
    min (a * √(Real.log m)) (a ^ 2 / b) / 20000 +
        univ.inf' univ_nonempty (fun l ↦ finSupMean (rademacherMeasure n) bernoulliProc (F l))
      ≤ finSupMean (rademacherMeasure n) bernoulliProc (univ.biUnion F) +
        2 * √8 * σ * √(Real.log m) :=
  finSupMean_biUnion_add_le_of_sudakov bernoulliSudakovMinoration t ha hb hσ hsep hinf F hFne
    hFball

/-- **Proposition 2.8** of [BL14] (p. 1176), as `BernoulliMinorationBound 20000 (2 √8)`, without
hypotheses. -/
theorem bernoulliMinorationBound : BernoulliMinorationBound 20000 (2 * √8) :=
  bernoulliMinorationBound_of_sudakov bernoulliSudakovMinoration (by norm_num)

/-- **Corollary 2.9** of [BL14] (p. 1177) without hypotheses, with
`L₆ = max(2, 2 · 20000 · (2 √8 + 2))`. Non-vacuity: the hypotheses hold for every `T` with
`‖t‖_∞ ≤ b` on `T`, every `m ≥ 1` and `σ = b √log m`; for `m ≥ 2`, `b > 0` and `T` with
`b(T) < ∞` the conclusion bounds `b(D)` by `b(T) − σ √log m` with `σ √log m > 0`. -/
theorem exists_cover_bernoulliB_add_le_explicit {T : Set (Fin n → ℝ)} {m : ℕ} (hm : 0 < m)
    {b σ : ℝ} (hb : ∀ t ∈ T, ∀ i, |t i| ≤ b) (hbσ : b * √(Real.log m) ≤ σ) :
    ∃ C : Fin (m - 1) → Set (Fin n → ℝ), (∀ k, C k ⊆ T) ∧
      (∀ k, lTwoDiam (C k) ≤ ENNReal.ofReal (max 2 (2 * 20000 * (2 * √8 + 2)) * σ)) ∧
      ∀ D ⊆ T \ ⋃ k, C k, D.Nonempty → lTwoDiam D ≤ ENNReal.ofReal σ →
        bernoulliB D + ENNReal.ofReal (σ * √(Real.log m)) ≤ bernoulliB T :=
  exists_cover_bernoulliB_add_le_of_sudakov bernoulliSudakovMinoration (by norm_num) hm hb hbσ

/-- **Proposition 2.10** of [BL14] (pp. 1177–1178) without hypotheses, with
`L₇ = max(4 √8 + 1, 1/20000)` and the constant `L₃ = 20000` of Theorem 2.7. The deviations
are those of `exists_bernoulliB_restrictCoords_sdiff_le`. -/
theorem exists_bernoulliB_restrictCoords_sdiff_le_explicit {T : Set (Fin n → ℝ)}
    (hT : T.Nonempty) (J : Finset (Fin n)) {m : ℕ} (hm : 0 < m)
    {b c σ lam : ℝ} (hb : 0 < b) (hc : 0 < c) (hσ : 0 < σ) (hlam : 1 ≤ lam)
    (hbσ : b * √(Real.log m) ≤ lam * σ)
    (hJ : ∀ t ∈ T, ∀ s ∈ T, lTwoDist (restrictCoords J t) (restrictCoords J s) ≤ c)
    (hinf : ∀ t ∈ T, ∀ s ∈ T, ∀ i, |t i - s i| ≤ b) :
    ∃ p : Fin m → Fin n → ℝ, (∀ l, p l ∈ T) ∧ (T ⊆ ⋃ l, lTwoBall (p l) σ ∨
      (bernoulliB (restrictCoords J '' (T \ ⋃ l, lTwoBall (p l) σ))).toReal ≤
        (bernoulliB T).toReal -
          (σ / (4 * lam * 20000) - max (4 * √8 + 1) (20000 : ℝ)⁻¹ * c) * √(Real.log m)) :=
  exists_bernoulliB_restrictCoords_sdiff_le_of_sudakov bernoulliSudakovMinoration
    (by norm_num) hT J hm hb hc hσ hlam hbσ hJ hinf

/-! ### Examples -/

/-- Theorem 2.7 for the two points `0` and `2` of `ℝ¹` (`a = b = 2`):
`min(2 √log 2, 2)/20000 ≤ b({0, 2})`, with a positive left side. -/
example : ENNReal.ofReal (min (2 * √(Real.log 2)) (2 ^ 2 / 2) / 20000) ≤
    bernoulliB (Set.range (![fun _ ↦ 0, fun _ ↦ 2] : Fin 2 → Fin 1 → ℝ)) ∧
    0 < min (2 * √(Real.log 2)) (2 ^ 2 / 2) / 20000 := by
  refine ⟨?_, ?_⟩
  · have h := bernoulliSudakovMinoration 1 2 two_pos ![fun _ ↦ 0, fun _ ↦ 2] 2 2 two_pos
      two_pos (by
        intro l l' hll'
        refine Real.le_sqrt_of_sq_le ?_
        fin_cases l <;> fin_cases l' <;> simp_all)
      (by intro l i; fin_cases l <;> simp)
    simpa using h
  · have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity

/-- `le_finSupMean_of_sep_of_norm_le` (the main step of Talagrand's proof) for the two
points `±(1, …, 1)` of `ℝ⁶⁴`: `r = 16`, `b = 1`, giving `16 √log 2 / 75 ≤ E max`. -/
example : 16 * √(Real.log 2) / 75 ≤ finSupMean (rademacherMeasure 64) bernoulliProc
    {fun _ ↦ 1, fun _ ↦ -1} := by
  have hne : (fun _ : Fin 64 ↦ (1 : ℝ)) ≠ fun _ ↦ -1 := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have hcard : #({fun _ ↦ 1, fun _ ↦ -1} : Finset (Fin 64 → ℝ)) = 2 := card_pair hne
  have hd : lTwoDist (fun _ : Fin 64 ↦ (1 : ℝ)) (fun _ ↦ -1) = 16 := by
    simp only [lTwoDist, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ((64 : ℕ) : ℝ) * (1 - -1) ^ 2 = 16 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h := le_finSupMean_of_sep_of_norm_le (V := {fun _ ↦ 1, fun _ ↦ -1}) (r := 16) (b := 1)
    (insert_nonempty _ _) (by norm_num)
    (by
      intro v hv w hw hvw
      simp only [mem_insert, mem_singleton] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact absurd rfl hvw
      · exact hd.ge
      · rw [lTwoDist_comm]; exact hd.ge
      · exact absurd rfl hvw)
    (by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp <;> norm_num)
    (by
      intro v hv i
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp)
    (by
      rw [hcard, Nat.cast_ofNat]
      have h1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have : √(Real.log 2) ≤ 1 := Real.sqrt_le_one.2 h1
      linarith)
  rwa [hcard, Nat.cast_ofNat] at h

/-- `le_finSupMean_of_sep_of_sqrt_log_le` (Theorem 2.7 of [BL14] when
`64 b √log m ≤ a`) for the two points `±(1, …, 1)` of `ℝ¹⁰²⁴`: `a = 64`, `b = 1`, giving
`64 √log 2 / 174 ≤ E max`. -/
example : 64 * √(Real.log 2) / 174 ≤ finSupMean (rademacherMeasure 1024) bernoulliProc
    {fun _ ↦ 1, fun _ ↦ -1} := by
  have hne : (fun _ : Fin 1024 ↦ (1 : ℝ)) ≠ fun _ ↦ -1 := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have hcard : #({fun _ ↦ 1, fun _ ↦ -1} : Finset (Fin 1024 → ℝ)) = 2 := card_pair hne
  have hd : lTwoDist (fun _ : Fin 1024 ↦ (1 : ℝ)) (fun _ ↦ -1) = 64 := by
    simp only [lTwoDist, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ((1024 : ℕ) : ℝ) * (1 - -1) ^ 2 = 64 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h := le_finSupMean_of_sep_of_sqrt_log_le (T := {fun _ ↦ 1, fun _ ↦ -1}) (a := 64)
    (b := 1) (insert_nonempty _ _) (by norm_num)
    (by
      intro v hv w hw hvw
      simp only [mem_insert, mem_singleton] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact absurd rfl hvw
      · exact hd.ge
      · rw [lTwoDist_comm]; exact hd.ge
      · exact absurd rfl hvw)
    (by
      intro v hv i
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp)
    (by
      rw [hcard, Nat.cast_ofNat]
      have h1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have : √(Real.log 2) ≤ 1 := Real.sqrt_le_one.2 h1
      linarith)
  rwa [hcard, Nat.cast_ofNat] at h

/-- Proposition 2.8 without hypotheses, with one coordinate, the points `0` and `2`,
`a = b = 2`, `σ = 0` and `Fₗ = {tₗ}`: it gives `min(2 √log 2, 2)/20000 ≤ b({0, 2}) = 1`. -/
example : min (2 * √(Real.log 2)) 2 / 20000 ≤ 1 := by
  classical
  set t : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 2] with ht
  have h := finSupMean_biUnion_add_le_explicit t (a := 2) (b := 2) (σ := 0) two_pos two_pos
    le_rfl
    (by
      intro l l' hll'
      refine Real.le_sqrt_of_sq_le ?_
      fin_cases l <;> fin_cases l' <;> simp_all [t])
    (by intro l i; fin_cases l <;> simp [t])
    (fun l ↦ {t l}) (fun _ ↦ singleton_nonempty _)
    (fun l ↦ by simp [lTwoBall, lTwoDist])
  have hinf : 0 ≤ univ.inf' univ_nonempty
      (fun l ↦ finSupMean (rademacherMeasure 1) bernoulliProc {t l}) :=
    le_inf' _ _ fun _ _ ↦ finSupMean_rad_nonneg _
  have hU : finSupMean (rademacherMeasure 1) bernoulliProc (univ.biUnion fun l ↦ {t l}) = 1 := by
    have hset : (univ.biUnion fun l ↦ ({t l} : Finset (Fin 1 → ℝ))) = {t 0, t 1} := by
      ext v; simp [Fin.exists_fin_two]
    rw [hset, finSupMean_eq_fintypeAvg (insert_nonempty _ _)]
    have : (fun e : Fin 1 → Bool ↦ ({t 0, t 1} : Finset (Fin 1 → ℝ)).sup' (insert_nonempty _ _)
        (fun s ↦ bernoulliProc s e)) = fun e ↦ max 0 (2 * boolSign (e 0)) := by
      funext e; simp [t, bernoulliProc]
    rw [this, fintypeAvg_fin_one (fun b ↦ max 0 (2 * boolSign b))]
    norm_num
  rw [hU, mul_zero, zero_mul, add_zero] at h
  have : (2 : ℝ) ^ 2 / 2 = 2 := by norm_num
  rw [this, show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
  linarith

/-- Proposition 2.10 without hypotheses: `T = {0, 3, 6} ⊆ ℝ¹`, `J = ∅`, `m = 2`, `σ = 1`,
`b = λ = 6` and `c = 1/(48 · 20000 · L₇)`, so that `σ/(4λ · 20000) − L₇ c = 1/(48 · 20000) > 0`.
The three points are `3` apart, so no two balls of radius `1` cover `T`, and the second
alternative gives `√log 2 /(48 · 20000) ≤ b(T)`. -/
example : √(Real.log 2) / (48 * 20000) ≤
    (bernoulliB ({fun _ ↦ 0, fun _ ↦ 3, fun _ ↦ 6} : Set (Fin 1 → ℝ))).toReal := by
  set L₇ := max (4 * √8 + 1) (20000 : ℝ)⁻¹ with hL₇
  have hL₇pos : 0 < L₇ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set T : Set (Fin 1 → ℝ) := {fun _ ↦ 0, fun _ ↦ 3, fun _ ↦ 6} with hT
  have hlog : √(Real.log ((2 : ℕ) : ℝ)) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    exact Real.sqrt_le_one.mpr (by rw [Nat.cast_ofNat]; linarith)
  obtain ⟨p, -, hp⟩ := exists_bernoulliB_restrictCoords_sdiff_le_explicit (T := T)
    ⟨fun _ ↦ 0, by simp [hT]⟩ ∅ (m := 2) (by norm_num) (b := 6) (c := 1 / (48 * 20000 * L₇))
    (σ := 1) (lam := 6) (by norm_num) (by positivity) one_pos (by norm_num) (by linarith)
    (fun t _ s _ ↦ by simp [restrictCoords, lTwoDist]; positivity)
    (by
      intro t ht s hs i
      simp only [hT, Set.mem_insert_iff, Set.mem_singleton_iff] at ht hs
      rcases ht with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> norm_num)
  rcases hp with hcov | hle
  · exfalso
    set q : Fin 3 → Fin 1 → ℝ := fun i _ ↦ 3 * (i : ℝ) with hq
    have hqT : ∀ i, q i ∈ T := by
      intro i; fin_cases i <;> simp [hq, hT]; norm_num
    have hex : ∀ i, ∃ l, q i ∈ lTwoBall (p l) 1 := fun i ↦ Set.mem_iUnion.1 (hcov (hqT i))
    choose f hf using hex
    obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have h1 : lTwoDist (q i) (q j) ≤ 2 := by
      have := lTwoDist_triangle (q i) (p (f i)) (q j)
      have h2 : lTwoDist (p (f i)) (q j) ≤ 1 := by
        rw [lTwoDist_comm, hfij]; exact hf j
      have h3 : lTwoDist (q i) (p (f i)) ≤ 1 := hf i
      linarith
    have h4 : lTwoDist (q i) (q j) = |3 * (i : ℝ) - 3 * (j : ℝ)| := by
      simp [lTwoDist, hq, Real.sqrt_sq_eq_abs]
    rw [h4] at h1
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num at h1
  · have hD : 1 / (4 * 6 * 20000) - L₇ * (1 / (48 * 20000 * L₇)) = 1 / (48 * 20000) := by
      field_simp; ring
    rw [hD, Nat.cast_ofNat] at hle
    have h0 := ENNReal.toReal_nonneg (a := bernoulliB (restrictCoords ∅ '' (T \
      ⋃ l, lTwoBall (p l) 1)))
    rw [div_mul_eq_mul_div, one_mul] at hle
    linarith

end EmpiricalProcess.BednorzLatala
