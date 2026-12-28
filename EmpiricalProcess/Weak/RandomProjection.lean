/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.LaplaceLimit
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Random projections: the Gaussian-mixture step of Example 1.13.5

van der Vaart and Wellner (2023), Example 1.13.5 (random projection, p. 80). For an `n × p`
matrix `Zₙ` with i.i.d. standard normal entries independent of `Xₙ ∈ ℝⁿ`, the example shows that
`(Zₙᵗ Zₙ)^{−1/2} Zₙᵗ Xₙ | Zₙ ⇝ L` if and only if `n⁻¹ Xₙᵗ Xₙ` converges weakly and
`n⁻¹ Xₙᵗ X̃ₙ →P 0` for an independent copy `X̃ₙ`, the limit being the law of `R W` for `R²` the
weak limit of `n⁻¹ Xₙᵗ Xₙ` and `W` an independent standard normal vector. The argument has four
steps: Hoeffding's trick (Lemma 1.13.4) turns the conditional statement into joint weak
convergence of `(Yₙ, Ỹₙ)` to `L × L`; the law of large numbers and Slutsky's lemma replace
`(Zₙᵗ Zₙ)^{−1/2}` by `n^{−1/2}`; given `(Xₙ, X̃ₙ)`, the vector `n^{−1/2}(Zₙᵗ Xₙ, Zₙᵗ X̃ₙ)` is
centered Gaussian with covariance built from the Gram matrix of `(Xₙ, X̃ₙ)`; and the resulting
Gaussian scale mixtures converge to a product law exactly under the two stated conditions.

This file formalizes the third step (for fixed vectors) and the fourth step, for `p = 1` ("not
much is lost by taking `p = 1`", p. 80). With `xₙ = n^{−1/2} Xₙ`, given `(xₙ, x̃ₙ) = (x, y)` the
pair `(⟨Z, x⟩, ⟨Z, y⟩)` has characteristic function `exp(−‖s x + t y‖² / 2)`
(`integral_exp_inner_stdGaussian`), so the characteristic function of the joint law of
`(⟨Z, xₙ⟩, ⟨Z, x̃ₙ⟩)` at `(s, t)` is the Gaussian-mixture functional
`Φₙ(s, t) = E exp(−‖s xₙ + t x̃ₙ‖² / 2)` (by Fubini's theorem, not written out here). The main
result is that `Φₙ(s, t) → φ(s) φ(t)` for all `s, t` (the characteristic function of a product
law `L × L`, with `φ(s) → 1` as `s → 0`) if and only if `‖xₙ‖²` converges weakly to some `ρ` and
`⟨xₙ, x̃ₙ⟩ → 0` in probability, with `φ(s) = ∫ e^{−s² r / 2} dρ(r)`, the characteristic function
of `R W` for `R² ∼ ρ` independent of `W ∼ N(0, 1)`. The weak limit `ρ` is constructed from `φ`
by Example 1.3.5 (B) (`exists_tendsto_of_tendsto_integral_exp_sum`).

## Main declarations

* `integral_exp_inner_stdGaussian`: `E exp(i(s⟨Z, x⟩ + t⟨Z, y⟩)) = exp(−‖s x + t y‖² / 2)` for
  a standard Gaussian `Z` on a finite-dimensional inner product space.
* `tendsto_gaussMix_of_tendsto_normSq`: the "if" direction (product limit from the two
  conditions).
* `exists_tendsto_normSqLaw_of_tendsto_laplace`: Example 1.3.5 (B) for the laws of `‖xₙ‖²`
  (the construction of the limit of `n⁻¹ Xₙᵗ Xₙ`).
* `exists_tendsto_normSq_of_tendsto_gaussMix`: the "only if" direction for the norms, with the
  construction of the limit `ρ` from `φ`.
* `tendsto_measure_inner_of_tendsto_gaussMix`: the "only if" direction for the inner products
  (the argument of the hint to Problem 1.13.2 (iii), p. 81, through `cosh`).
* `tendsto_gaussMix_mul_iff`: the equivalence.

## Elsewhere, and not formalized

* Hoeffding's trick in the setting of the example, the law of large numbers for `‖Zₙ‖²` with
  Slutsky's lemma, and Lévy's continuity theorem linking `Φₙ` to the weak convergence of the
  pair are not here; with them, Example 1.13.5 for `p = 1` is `condWeakConv_projLaw_iff` and
  `eq_rootMix_of_condWeakConv` in `Weak.RandomProjectionLimit`.
* `p > 1` is in `Weak.RandomProjectionMixture` (the `p`-dimensional criterion
  `tendsto_gaussMixGram_mul_iff`) and `Weak.RandomProjectionGeneral`
  (`condWeakConv_projCoordLaw_iff`).
* Problem 1.13.2 (i)–(ii) for general random covariance matrices is in
  `Weak.GaussianCovarianceMixture`.

## Conventions

The vectors `xₙ` take values in finite-dimensional real inner product spaces `E n` (for the
example, `ℝⁿ` with `xₙ = n^{−1/2} Xₙ`), with laws `μ n`; the independent copy is the second
coordinate of the product measure `μ n ⊗ μ n`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace BoundedContinuousFunction ENNReal

/-! ### The Gaussian computation -/

section Gaussian

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **The conditional characteristic function** (Example 1.13.5, p. 80, for `p = 1`): for a
standard Gaussian `Z` on a finite-dimensional inner product space and fixed `x, y`, the pair
`(⟨Z, x⟩, ⟨Z, y⟩)` is centered Gaussian with covariance the Gram matrix of `(x, y)`:
`E exp(i(s⟨Z, x⟩ + t⟨Z, y⟩)) = exp(−‖s x + t y‖² / 2)`. -/
theorem integral_exp_inner_stdGaussian (x y : F) (s t : ℝ) :
    ∫ z, Complex.exp (((s * ⟪z, x⟫ + t * ⟪z, y⟫ : ℝ) : ℂ) * Complex.I) ∂(stdGaussian F) =
      Complex.exp (-‖s • x + t • y‖ ^ 2 / 2) := by
  rw [← charFun_stdGaussian, charFun_apply]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [inner_add_right, real_inner_smul_right]

end Gaussian

/-! ### Gaussian scale mixtures -/

section Mixture

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
  {μ : ∀ n, Measure (E n)} [∀ n, IsProbabilityMeasure (μ n)]

/-- `|eᵘ − eᵛ| ≤ |u − v|` for `u, v ≤ 0`. -/
theorem abs_exp_sub_exp_le_of_nonpos {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    |Real.exp u - Real.exp v| ≤ |u - v| := by
  have key : ∀ a b : ℝ, a ≤ 0 → b ≤ a → Real.exp a - Real.exp b ≤ a - b := by
    intro a b ha hba
    have h1 : Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    have h2 : 1 - Real.exp (b - a) ≤ a - b := by linarith [Real.add_one_le_exp (b - a)]
    have h3 : 0 ≤ 1 - Real.exp (b - a) := by
      linarith [Real.exp_le_one_iff.2 (show b - a ≤ 0 by linarith)]
    rw [h1]
    calc Real.exp a * (1 - Real.exp (b - a)) ≤ 1 * (1 - Real.exp (b - a)) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 ha) h3
      _ ≤ a - b := by linarith
  rcases le_total v u with h | h
  · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.2 h]), abs_of_nonneg (by linarith)]
    exact key u v hu h
  · rw [abs_of_nonpos (by linarith [Real.exp_le_exp.2 h]), abs_of_nonpos (by linarith)]
    linarith [key v u hv h]

/-- The bounded continuous function `r ↦ exp(−s² max(r, 0) / 2)` on `ℝ`. -/
noncomputable def expNegHalfSqMulPos (s : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun r => Real.exp (-(s ^ 2 * max r 0) / 2), by fun_prop⟩ 1 fun x y => by
      have h1 : ∀ z : ℝ, 0 < Real.exp (-(s ^ 2 * max z 0) / 2) ∧
          Real.exp (-(s ^ 2 * max z 0) / 2) ≤ 1 := fun z =>
        ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by
          have := mul_nonneg (sq_nonneg s) (le_max_right z 0); linarith)⟩
      obtain ⟨hx0, hx1⟩ := h1 x
      obtain ⟨hy0, hy1⟩ := h1 y
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]; constructor <;> linarith

theorem expNegHalfSqMulPos_apply (s r : ℝ) :
    expNegHalfSqMulPos s r = Real.exp (-(s ^ 2 * max r 0) / 2) := rfl

/-- The law of `‖xₙ‖²` as a probability measure on `ℝ`. -/
noncomputable def normSqLaw (μ : ∀ n, Measure (E n)) [∀ n, IsProbabilityMeasure (μ n)]
    (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(μ n).map fun x => ‖x‖ ^ 2, inferInstance⟩

omit [∀ n, FiniteDimensional ℝ (E n)] [∀ n, InnerProductSpace ℝ (E n)] in
theorem integral_normSqLaw (n : ℕ) (s : ℝ) :
    ∫ r, expNegHalfSqMulPos s r ∂(normSqLaw μ n : Measure ℝ) =
      ∫ x, Real.exp (-(s ^ 2 * ‖x‖ ^ 2) / 2) ∂μ n := by
  change ∫ r, expNegHalfSqMulPos s r ∂((μ n).map fun x => ‖x‖ ^ 2) = _
  rw [integral_map (by fun_prop) (expNegHalfSqMulPos s).continuous.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show expNegHalfSqMulPos s (‖x‖ ^ 2) = Real.exp (-(s ^ 2 * ‖x‖ ^ 2) / 2)
  rw [expNegHalfSqMulPos_apply, max_eq_left (sq_nonneg _)]

omit [∀ n, FiniteDimensional ℝ (E n)] [∀ n, InnerProductSpace ℝ (E n)] in
/-- A weak limit of the laws of `‖xₙ‖²` is concentrated on `[0, ∞)`. -/
theorem measure_Iio_zero_of_tendsto_normSqLaw {ρ : ProbabilityMeasure ℝ}
    (hρ : Tendsto (normSqLaw μ) atTop (𝓝 ρ)) : (ρ : Measure ℝ) (Iio 0) = 0 := by
  refine le_antisymm ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ isOpen_Iio).trans
    ?_) zero_le
  have : ∀ n, (normSqLaw μ n : Measure ℝ) (Iio 0) = 0 := fun n => by
    change ((μ n).map fun x => ‖x‖ ^ 2) (Iio 0) = 0
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
    have : (fun x : E n => ‖x‖ ^ 2) ⁻¹' Iio 0 = ∅ := by
      ext x; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      positivity
    simp [this]
  simp [this]

omit [∀ n, FiniteDimensional ℝ (E n)] in
/-- `∫ exp(−s² r / 2) dρ = ∫ expNegHalfSqMulPos s dρ` for `ρ` on `[0, ∞)`. -/
theorem integral_exp_eq_integral_expNegHalfSqMulPos {ρ : Measure ℝ} (hρ : ρ (Iio 0) = 0)
    (s : ℝ) : ∫ r, Real.exp (-(s ^ 2 * r) / 2) ∂ρ = ∫ r, expNegHalfSqMulPos s r ∂ρ := by
  refine integral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 hρ).mono fun r hr => ?_)
  rw [expNegHalfSqMulPos_apply, max_eq_left (not_lt.1 hr)]

/-- The Gaussian-mixture functional `Φₙ(s, t) = E exp(−‖s xₙ + t x̃ₙ‖² / 2)`, for `xₙ, x̃ₙ`
independent with law `μ n`. -/
noncomputable def gaussMix (μ : ∀ n, Measure (E n)) (n : ℕ) (s t : ℝ) : ℝ :=
  ∫ p, Real.exp (-(‖s • p.1 + t • p.2‖ ^ 2) / 2) ∂((μ n).prod (μ n))

theorem integrable_exp_neg_sq_div_two {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {g : X → ℝ} (hg : Measurable g) :
    Integrable (fun p => Real.exp (-(g p ^ 2) / 2)) ν :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by have := sq_nonneg (g p); linarith))

omit [∀ n, BorelSpace (E n)] in
/-- `Φₙ(s, 0) = E exp(−s² ‖xₙ‖² / 2)`. -/
theorem gaussMix_zero_right (n : ℕ) (s : ℝ) :
    gaussMix μ n s 0 = ∫ x, Real.exp (-(s ^ 2 * ‖x‖ ^ 2) / 2) ∂μ n := by
  have e : ∀ p : E n × E n, Real.exp (-(‖s • p.1 + (0 : ℝ) • p.2‖ ^ 2) / 2) =
      Real.exp (-(s ^ 2 * ‖p.1‖ ^ 2) / 2) * (1 : ℝ) := fun p => by
    rw [zero_smul, add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_one]
  rw [gaussMix, integral_congr_ae (ae_of_all _ e),
    integral_prod_mul (fun x : E n => Real.exp (-(s ^ 2 * ‖x‖ ^ 2) / 2)) (fun _ : E n => (1 : ℝ))]
  simp

/-- The expansion `‖s x + t y‖² = s² ‖x‖² + 2 s t ⟨x, y⟩ + t² ‖y‖²`. -/
theorem norm_smul_add_smul_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (s t : ℝ) (x y : F) :
    ‖s • x + t • y‖ ^ 2 = s ^ 2 * ‖x‖ ^ 2 + 2 * (s * t) * ⟪x, y⟫ + t ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, mul_pow,
    mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [conj_trivial]
  ring

omit [∀ n, BorelSpace (E n)] in
/-- `E exp(−(s² ‖xₙ‖² + t² ‖x̃ₙ‖²) / 2) = E exp(−s² ‖xₙ‖² / 2) E exp(−t² ‖x̃ₙ‖² / 2)`. -/
theorem integral_exp_prod_eq_mul (n : ℕ) (s t : ℝ) :
    ∫ p : E n × E n, Real.exp (-(s ^ 2 * ‖p.1‖ ^ 2 + t ^ 2 * ‖p.2‖ ^ 2) / 2)
        ∂((μ n).prod (μ n)) =
      (∫ x, Real.exp (-(s ^ 2 * ‖x‖ ^ 2) / 2) ∂μ n) *
        ∫ x, Real.exp (-(t ^ 2 * ‖x‖ ^ 2) / 2) ∂μ n := by
  rw [← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  show Real.exp _ = Real.exp _ * Real.exp _
  rw [← Real.exp_add]
  ring_nf

/-- **Example 1.13.5, the "if" direction** (p. 80, `p = 1`): if the laws of `‖xₙ‖²` converge
weakly to `ρ` and `⟨xₙ, x̃ₙ⟩ → 0` in probability (for `x̃ₙ` an independent copy), then
`Φₙ(s, t) → φ(s) φ(t)` for all `s, t`, where `φ(s) = ∫ exp(−s² r / 2) dρ(r)` is the
characteristic function of `R W` with `R² ∼ ρ` and `W ∼ N(0, 1)` independent. -/
theorem tendsto_gaussMix_of_tendsto_normSq {ρ : ProbabilityMeasure ℝ}
    (hρ : Tendsto (normSqLaw μ) atTop (𝓝 ρ))
    (hC : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((μ n).prod (μ n)) {p | ε < |⟪p.1, p.2⟫|})
      atTop (𝓝 0))
    (s t : ℝ) :
    Tendsto (fun n => gaussMix μ n s t) atTop
      (𝓝 ((∫ r, Real.exp (-(s ^ 2 * r) / 2) ∂(ρ : Measure ℝ)) *
        ∫ r, Real.exp (-(t ^ 2 * r) / 2) ∂(ρ : Measure ℝ))) := by
  have hρ0 := measure_Iio_zero_of_tendsto_normSqLaw hρ
  have hlim : ∀ u : ℝ, Tendsto (fun n => ∫ x, Real.exp (-(u ^ 2 * ‖x‖ ^ 2) / 2) ∂μ n) atTop
      (𝓝 (∫ r, Real.exp (-(u ^ 2 * r) / 2) ∂(ρ : Measure ℝ))) := fun u => by
    rw [integral_exp_eq_integral_expNegHalfSqMulPos hρ0]
    exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ)
      (expNegHalfSqMulPos u)).congr fun n => integral_normSqLaw n u
  set G : ℕ → ℝ := fun n => ∫ p : E n × E n,
    Real.exp (-(s ^ 2 * ‖p.1‖ ^ 2 + t ^ 2 * ‖p.2‖ ^ 2) / 2) ∂((μ n).prod (μ n)) with hG
  have hGlim : Tendsto G atTop (𝓝 ((∫ r, Real.exp (-(s ^ 2 * r) / 2) ∂(ρ : Measure ℝ)) *
      ∫ r, Real.exp (-(t ^ 2 * r) / 2) ∂(ρ : Measure ℝ))) :=
    ((hlim s).mul (hlim t)).congr fun n => (integral_exp_prod_eq_mul n s t).symm
  -- the difference `Φₙ(s, t) − G n` tends to `0`
  have hdiff : Tendsto (fun n => gaussMix μ n s t - G n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set c : ℝ := |s * t| + 1 with hc
    have hc0 : 0 < c := by positivity
    set ε : ℝ := δ / (2 * (2 * c)) with hε
    have hε0 : 0 < ε := by positivity
    have hev := (ENNReal.tendsto_nhds_zero.1 (hC ε hε0)) (ENNReal.ofReal (δ / 4))
      (ENNReal.ofReal_pos.2 (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn => ?_⟩
    set π := (μ n).prod (μ n)
    set S : Set (E n × E n) := {p | ε < |⟪p.1, p.2⟫|} with hS
    have hSm : MeasurableSet S :=
      (isOpen_lt continuous_const (by fun_prop)).measurableSet
    set f₁ : E n × E n → ℝ := fun p => Real.exp (-(‖s • p.1 + t • p.2‖ ^ 2) / 2)
    set f₂ : E n × E n → ℝ := fun p => Real.exp (-(s ^ 2 * ‖p.1‖ ^ 2 + t ^ 2 * ‖p.2‖ ^ 2) / 2)
    have hi₁ : Integrable f₁ π :=
      integrable_exp_neg_sq_div_two (g := fun p : E n × E n => ‖s • p.1 + t • p.2‖) (by fun_prop)
    have hi₂ : Integrable f₂ π := Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by
        have := mul_nonneg (sq_nonneg s) (sq_nonneg ‖p.1‖)
        have := mul_nonneg (sq_nonneg t) (sq_nonneg ‖p.2‖)
        linarith))
    have hpt : ∀ p, |f₁ p - f₂ p| ≤ |s * t| * ε + S.indicator 1 p := by
      intro p
      have hq : 0 ≤ ‖s • p.1 + t • p.2‖ ^ 2 := sq_nonneg _
      have hq2 : 0 ≤ s ^ 2 * ‖p.1‖ ^ 2 + t ^ 2 * ‖p.2‖ ^ 2 := by positivity
      have hbd : |f₁ p - f₂ p| ≤ 1 := by
        have h1 : 0 < f₁ p ∧ f₁ p ≤ 1 :=
          ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
        have h2 : 0 < f₂ p ∧ f₂ p ≤ 1 :=
          ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
        rw [abs_le]; constructor <;> linarith
      by_cases hp : p ∈ S
      · rw [indicator_of_mem hp, Pi.one_apply]
        have := mul_nonneg (abs_nonneg (s * t)) hε0.le
        linarith
      · rw [indicator_of_notMem hp, add_zero]
        have hp' : |⟪p.1, p.2⟫| ≤ ε := not_lt.1 hp
        calc |f₁ p - f₂ p| ≤ |(-(‖s • p.1 + t • p.2‖ ^ 2) / 2) -
              (-(s ^ 2 * ‖p.1‖ ^ 2 + t ^ 2 * ‖p.2‖ ^ 2) / 2)| :=
              abs_exp_sub_exp_le_of_nonpos (by linarith) (by linarith)
          _ = |s * t| * |⟪p.1, p.2⟫| := by
              rw [norm_smul_add_smul_sq, show (-(s ^ 2 * ‖p.1‖ ^ 2 + 2 * (s * t) * ⟪p.1, p.2⟫ +
                t ^ 2 * ‖p.2‖ ^ 2) / 2) - (-(s ^ 2 * ‖p.1‖ ^ 2 + t ^ 2 * ‖p.2‖ ^ 2) / 2) =
                -(s * t * ⟪p.1, p.2⟫) by ring, abs_neg, abs_mul]
          _ ≤ |s * t| * ε := mul_le_mul_of_nonneg_left hp' (abs_nonneg _)
    have hSreal : π.real S ≤ δ / 4 := by
      rw [measureReal_def]
      calc (π S).toReal ≤ (ENNReal.ofReal (δ / 4)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n hn)
        _ = δ / 4 := ENNReal.toReal_ofReal (by positivity)
    have hSi : Integrable (S.indicator (1 : E n × E n → ℝ)) π :=
      (integrable_const (1 : ℝ)).indicator hSm
    have hint : ∫ p, (|s * t| * ε + S.indicator 1 p) ∂π = |s * t| * ε + π.real S := by
      rw [integral_add (integrable_const _) hSi,
        integral_const, integral_indicator_one hSm]
      simp
    have hcε : |s * t| * ε ≤ δ / 4 := by
      calc |s * t| * ε ≤ c * ε := mul_le_mul_of_nonneg_right (by rw [hc]; linarith) hε0.le
        _ = δ / 4 := by rw [hε]; field_simp; ring
    rw [Real.dist_eq, sub_zero, gaussMix, ← integral_sub hi₁ hi₂]
    calc |∫ p, (f₁ p - f₂ p) ∂π| ≤ ∫ p, |f₁ p - f₂ p| ∂π := abs_integral_le_integral_abs
      _ ≤ ∫ p, (|s * t| * ε + S.indicator 1 p) ∂π :=
          integral_mono (hi₁.sub hi₂).abs ((integrable_const _).add hSi) hpt
      _ = |s * t| * ε + π.real S := hint
      _ < δ := by linarith
  have := hdiff.add hGlim
  simp only [sub_add_cancel, zero_add] at this
  exact this

omit [∀ n, FiniteDimensional ℝ (E n)] [∀ n, InnerProductSpace ℝ (E n)] in
/-- **The limit of `‖xₙ‖²` constructed from its Laplace transform** (Example 1.3.5 (B) with
`k = 1`, as used in Example 1.13.5, p. 80): if `∫ exp(−u ‖xₙ‖²) dμₙ → ψ(u)` for every `u ≥ 0`
and `ψ(u) → 1` as `u ↓ 0`, then the laws of `‖xₙ‖²` converge weakly to a probability measure
`ρ` on `[0, ∞)` with `ψ(u) = ∫ e^{−u r} dρ(r)` for `u ≥ 0`. -/
theorem exists_tendsto_normSqLaw_of_tendsto_laplace {ψ : ℝ → ℝ}
    (h : ∀ u : ℝ, 0 ≤ u →
      Tendsto (fun n => ∫ x, Real.exp (-(u * ‖x‖ ^ 2)) ∂μ n) atTop (𝓝 (ψ u)))
    (hψ : Tendsto ψ (𝓝[>] 0) (𝓝 1)) :
    ∃ ρ : ProbabilityMeasure ℝ, (ρ : Measure ℝ) (Iio 0) = 0 ∧
      (∀ u : ℝ, 0 ≤ u → ψ u = ∫ r, Real.exp (-(u * r)) ∂(ρ : Measure ℝ)) ∧
      Tendsto (normSqLaw μ) atTop (𝓝 ρ) := by
  set e : ℝ → EuclideanSpace ℝ Unit := fun r => WithLp.toLp 2 (fun _ : Unit => r) with he
  have hec : Continuous e := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)
  set pr : EuclideanSpace ℝ Unit → ℝ := fun y => y () with hpr
  have hprc : Continuous pr := by fun_prop
  have hpre : ∀ r, pr (e r) = r := fun r => rfl
  have hq : ∀ n, Measurable fun x : E n => e (‖x‖ ^ 2) := fun n => hec.measurable.comp
    (by fun_prop)
  set ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ Unit) :=
    fun n => ⟨(μ n).map fun x => e (‖x‖ ^ 2), inferInstance⟩ with hν_def
  have hν : ∀ n, (ν n : Measure (EuclideanSpace ℝ Unit)) nonnegOrthantᶜ = 0 := by
    intro n
    change ((μ n).map fun x => e (‖x‖ ^ 2)) nonnegOrthantᶜ = 0
    rw [Measure.map_apply (hq n) isClosed_nonnegOrthant.isOpen_compl.measurableSet]
    have : (fun x : E n => e (‖x‖ ^ 2)) ⁻¹' nonnegOrthantᶜ = ∅ := by
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      intro i
      exact sq_nonneg _
    simp [this]
  have hsum : ∀ (t : Unit → ℝ) (y : EuclideanSpace ℝ Unit), ∑ i, t i * y i = t () * pr y :=
    fun t y => by simp [hpr]
  have hconv : ∀ t : Unit → ℝ, (∀ i, t i ≤ 0) → Tendsto (fun n => ∫ y, Real.exp (∑ i, t i * y i)
      ∂(ν n : Measure (EuclideanSpace ℝ Unit))) atTop (𝓝 (ψ (-t ()))) := by
    intro t ht
    refine (h (-t ()) (neg_nonneg.2 (ht ()))).congr fun n => ?_
    change _ = ∫ y, Real.exp (∑ i, t i * y i) ∂((μ n).map fun x => e (‖x‖ ^ 2))
    rw [integral_map (hq n).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hsum, hpre, neg_mul, neg_neg]
  have hψ' : ∀ j : Unit, Tendsto (fun s => ψ (-(negAxis j s ()))) (𝓝[>] 0) (𝓝 1) := by
    intro j
    refine hψ.congr' (Eventually.of_forall fun s => ?_)
    simp [negAxis]
  obtain ⟨L, hLO, hid, hlim⟩ := exists_tendsto_of_tendsto_integral_exp_sum hν
    (ψ := fun t => ψ (-t ())) hconv hψ'
  set ρ : ProbabilityMeasure ℝ := L.map pr with hρ_def
  have hlaw : ∀ n, normSqLaw μ n = (ν n).map pr := fun n => by
    refine Subtype.ext ?_
    change (μ n).map (fun x => ‖x‖ ^ 2) = ((μ n).map fun x => e (‖x‖ ^ 2)).map pr
    rw [Measure.map_map hprc.measurable (hq n)]
    rfl
  refine ⟨ρ, ?_, fun u hu => ?_, ?_⟩
  · change (L : Measure (EuclideanSpace ℝ Unit)).map pr (Iio 0) = 0
    rw [Measure.map_apply hprc.measurable measurableSet_Iio]
    refine measure_mono_null (fun y hy => ?_) hLO
    simp only [mem_preimage, mem_Iio] at hy
    intro hyO
    exact absurd (hyO ()) (not_le.2 hy)
  · have := hid (fun _ => -u) (fun _ => neg_nonpos.2 hu)
    simp only [neg_neg] at this
    rw [this]
    change _ = ∫ r, Real.exp (-(u * r)) ∂((L : Measure (EuclideanSpace ℝ Unit)).map pr)
    rw [integral_map hprc.measurable.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [hpr]
  · refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν L hlim hprc).congr ?_
    intro n
    exact (hlaw n).symm

/-- **Example 1.13.5, the "only if" direction for the norms** (p. 80, `p = 1`): if
`Φₙ(s, 0) = E exp(−s² ‖xₙ‖² / 2) → φ(s)` for every `s` and `φ(s) → 1` as `s → 0` (as for the
characteristic function `φ` of a limit law), then the laws of `‖xₙ‖²` converge weakly to a
probability measure `ρ` on `[0, ∞)`, constructed from `φ`, with `φ(s) = ∫ e^{−s² r / 2} dρ(r)`:
`φ` is the characteristic function of `R W` for `R² ∼ ρ` and `W ∼ N(0, 1)` independent. -/
theorem exists_tendsto_normSq_of_tendsto_gaussMix {φ : ℝ → ℝ}
    (hΦ : ∀ s, Tendsto (fun n => gaussMix μ n s 0) atTop (𝓝 (φ s)))
    (hφ : Tendsto φ (𝓝 0) (𝓝 1)) :
    ∃ ρ : ProbabilityMeasure ℝ, (ρ : Measure ℝ) (Iio 0) = 0 ∧
      (∀ s : ℝ, φ s = ∫ r, Real.exp (-(s ^ 2 * r) / 2) ∂(ρ : Measure ℝ)) ∧
      Tendsto (normSqLaw μ) atTop (𝓝 ρ) := by
  have hsq : ∀ u : ℝ, 0 ≤ u → Real.sqrt (2 * u) ^ 2 = 2 * u := fun u hu =>
    Real.sq_sqrt (by linarith)
  have hL : ∀ u : ℝ, 0 ≤ u →
      Tendsto (fun n => ∫ x, Real.exp (-(u * ‖x‖ ^ 2)) ∂μ n) atTop (𝓝 (φ (Real.sqrt (2 * u)))) := by
    intro u hu
    refine (hΦ (Real.sqrt (2 * u))).congr fun n => ?_
    rw [gaussMix_zero_right, hsq u hu]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    ring_nf
  have hψ : Tendsto (fun u => φ (Real.sqrt (2 * u))) (𝓝[>] 0) (𝓝 1) := by
    refine hφ.comp (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have : Continuous fun u : ℝ => Real.sqrt (2 * u) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨ρ, hρ0, hid, hlim⟩ := exists_tendsto_normSqLaw_of_tendsto_laplace hL hψ
  refine ⟨ρ, hρ0, fun s => ?_, hlim⟩
  -- `φ` is even, since `Φₙ(s, 0)` depends on `s²` only
  have heven : φ s = φ |s| := by
    refine tendsto_nhds_unique (hΦ s) ((hΦ |s|).congr fun n => ?_)
    rw [gaussMix_zero_right, gaussMix_zero_right, sq_abs]
  have hs2 : Real.sqrt (2 * (s ^ 2 / 2)) = |s| := by
    rw [show 2 * (s ^ 2 / 2) = s ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rw [heven, ← hs2, hid _ (by positivity)]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  ring_nf

/-- **Example 1.13.5, the "only if" direction for the inner products** (p. 80, `p = 1`; the
argument of the hint to Problem 1.13.2 (iii), p. 81): if `Φₙ(s, t) → φ(s) φ(t)` for all `s, t`
(the characteristic function of a product law `L × L` at `(s, t)`), `φ(s) → 1` as `s → 0`, and
the laws of `‖xₙ‖²` converge weakly (which follows by
`exists_tendsto_normSq_of_tendsto_gaussMix`), then `⟨xₙ, x̃ₙ⟩ → 0` in probability for an
independent copy `x̃ₙ`. With `α = (‖x‖² + ‖x̃‖²)/2` and `β = ⟨x, x̃⟩`,
`E e^{−α}(e^{−β} + e^{β} − 2) = Φₙ(1, 1) + Φₙ(1, −1) − 2 Φₙ(1, 0)² → 0`, while
`e^{−β} + e^{β} − 2 = 2 cosh β − 2` is bounded away from `0` where `|β| > ε`. -/
theorem tendsto_measure_inner_of_tendsto_gaussMix {φ : ℝ → ℝ}
    (hΦ : ∀ s t, Tendsto (fun n => gaussMix μ n s t) atTop (𝓝 (φ s * φ t)))
    (hφ : Tendsto φ (𝓝 0) (𝓝 1)) {ρ : ProbabilityMeasure ℝ}
    (hρ : Tendsto (normSqLaw μ) atTop (𝓝 ρ)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => ((μ n).prod (μ n)) {p | ε < |⟪p.1, p.2⟫|}) atTop (𝓝 0) := by
  have hφ0 : φ 0 = 1 :=
    (tendsto_nhds_unique (hφ.mono_left (pure_le_nhds 0)) (tendsto_pure_nhds φ 0)).symm
  have hφm : φ (-1) = φ 1 := by
    have h1 := hΦ (-1) 0
    rw [hφ0, mul_one] at h1
    have h2 := hΦ 1 0
    rw [hφ0, mul_one] at h2
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    rw [gaussMix_zero_right, gaussMix_zero_right]
    norm_num
  set π : ∀ n, Measure (E n × E n) := fun n => (μ n).prod (μ n) with hπ
  -- the functional `Dₙ`
  set I : ℕ → ℝ := fun n => ∫ x, Real.exp (-((1 : ℝ) ^ 2 * ‖x‖ ^ 2) / 2) ∂μ n with hI
  have hIlim : Tendsto I atTop (𝓝 (φ 1)) := by
    have := hΦ 1 0
    rw [hφ0, mul_one] at this
    exact this.congr fun n => gaussMix_zero_right n 1
  set D : ℕ → ℝ := fun n => gaussMix μ n 1 1 + gaussMix μ n 1 (-1) - 2 * (I n * I n) with hD
  have hDlim : Tendsto D atTop (𝓝 0) := by
    have := ((hΦ 1 1).add (hΦ 1 (-1))).sub ((hIlim.mul hIlim).const_mul 2)
    rw [hφm] at this
    convert this using 2
    ring
  set h : ∀ n, E n × E n → ℝ := fun n p =>
    Real.exp (-(‖(1 : ℝ) • p.1 + (1 : ℝ) • p.2‖ ^ 2) / 2) +
    Real.exp (-(‖(1 : ℝ) • p.1 + (-1 : ℝ) • p.2‖ ^ 2) / 2) -
    2 * Real.exp (-((1 : ℝ) ^ 2 * ‖p.1‖ ^ 2 + (1 : ℝ) ^ 2 * ‖p.2‖ ^ 2) / 2) with hh
  have hhform : ∀ n (p : E n × E n), h n p =
      Real.exp (-((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2)) * (2 * Real.cosh ⟪p.1, p.2⟫ - 2) := by
    intro n p
    simp only [hh, norm_smul_add_smul_sq, Real.cosh_eq]
    rw [show Real.exp (-((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2)) *
      (2 * ((Real.exp ⟪p.1, p.2⟫ + Real.exp (-⟪p.1, p.2⟫)) / 2) - 2) =
      Real.exp (-((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2)) * Real.exp (-⟪p.1, p.2⟫) +
      Real.exp (-((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2)) * Real.exp ⟪p.1, p.2⟫ -
      2 * Real.exp (-((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2)) by ring, ← Real.exp_add, ← Real.exp_add]
    congr 3 <;> ring_nf
  have hcont : ∀ n, Continuous (h n) := fun n => by simp only [hh]; fun_prop
  have hb : ∀ (a : ℝ), 0 ≤ a → 0 < Real.exp (-a / 2) ∧ Real.exp (-a / 2) ≤ 1 := fun a ha =>
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
  have hint : ∀ n, Integrable (h n) (π n) := by
    intro n
    refine Integrable.of_bound (hcont n).aestronglyMeasurable 4 (ae_of_all _ fun p => ?_)
    obtain ⟨b1, a1⟩ := hb _ (sq_nonneg ‖(1 : ℝ) • p.1 + (1 : ℝ) • p.2‖)
    obtain ⟨b2, a2⟩ := hb _ (sq_nonneg ‖(1 : ℝ) • p.1 + (-1 : ℝ) • p.2‖)
    obtain ⟨b3, a3⟩ := hb ((1 : ℝ) ^ 2 * ‖p.1‖ ^ 2 + (1 : ℝ) ^ 2 * ‖p.2‖ ^ 2) (by positivity)
    rw [Real.norm_eq_abs, abs_le]
    simp only [hh]
    constructor <;> linarith
  have hintD : ∀ n, ∫ p, h n p ∂(π n) = D n := by
    intro n
    have i1 := integrable_exp_neg_sq_div_two (ν := π n)
      (g := fun p : E n × E n => ‖(1 : ℝ) • p.1 + (1 : ℝ) • p.2‖) (by fun_prop)
    have i2 := integrable_exp_neg_sq_div_two (ν := π n)
      (g := fun p : E n × E n => ‖(1 : ℝ) • p.1 + (-1 : ℝ) • p.2‖) (by fun_prop)
    have i3 : Integrable (fun p : E n × E n =>
        Real.exp (-((1 : ℝ) ^ 2 * ‖p.1‖ ^ 2 + (1 : ℝ) ^ 2 * ‖p.2‖ ^ 2) / 2)) (π n) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact (hb _ (by positivity)).2)
    have i12 : Integrable (fun p : E n × E n =>
        Real.exp (-(‖(1 : ℝ) • p.1 + (1 : ℝ) • p.2‖ ^ 2) / 2) +
        Real.exp (-(‖(1 : ℝ) • p.1 + (-1 : ℝ) • p.2‖ ^ 2) / 2)) (π n) := i1.add i2
    simp only [hh]
    rw [integral_sub i12 (i3.const_mul 2), integral_add i1 i2, integral_const_mul,
      hπ, integral_exp_prod_eq_mul]
    rfl
  -- the tail of `ρ`
  have hρtail : Tendsto (fun K : ℕ => (ρ : Measure ℝ) (Ici (K : ℝ))) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := (ρ : Measure ℝ)) (s := fun K : ℕ => Ici (K : ℝ))
      (fun K => measurableSet_Ici.nullMeasurableSet)
      (fun K L hKL => Ici_subset_Ici.2 (Nat.cast_le.2 hKL)) ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ K : ℕ, Ici (K : ℝ)) = ∅ := by
      ext r
      simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
      exact exists_nat_gt r
    rwa [hempty, measure_empty] at this
  rw [ENNReal.tendsto_nhds_zero]
  intro ε' hε'
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ 3 * ENNReal.ofReal η ≤ ε' := by
    rcases eq_or_ne ε' ⊤ with h' | h'
    · exact ⟨1, one_pos, h' ▸ le_top⟩
    · refine ⟨ε'.toReal / 3, by have := ENNReal.toReal_pos hε'.ne' h'; positivity, ?_⟩
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal h',
        ENNReal.ofReal_ofNat, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  obtain ⟨K, hK⟩ := (hρtail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ
    (isClosed_Ici (a := (K : ℝ)))
  have hevK : ∀ᶠ n in atTop, (normSqLaw μ n : Measure ℝ) (Ici (K : ℝ)) < ENNReal.ofReal η :=
    eventually_lt_of_limsup_lt (hlimsup.trans_lt hK) (by isBoundedDefault)
  set c : ℝ := Real.exp (-(K : ℝ)) * (2 * Real.cosh ε - 2) with hc
  have hc0 : 0 < c := by
    have : 1 < Real.cosh ε := Real.one_lt_cosh.2 hε.ne'
    have := Real.exp_pos (-(K : ℝ))
    rw [hc]; nlinarith
  have hevD : ∀ᶠ n in atTop, D n < c * η :=
    hDlim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hevK, hevD] with n hnK hnD
  have hμK : (μ n) {x | (K : ℝ) < ‖x‖ ^ 2} ≤ ENNReal.ofReal η := by
    have e : (normSqLaw μ n : Measure ℝ) (Ici (K : ℝ)) =
        (μ n) ((fun x : E n => ‖x‖ ^ 2) ⁻¹' Ici (K : ℝ)) := by
      change ((μ n).map fun x => ‖x‖ ^ 2) (Ici (K : ℝ)) = _
      rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
    rw [e] at hnK
    refine le_trans (measure_mono ?_) hnK.le
    intro x hx
    exact (show (K : ℝ) < ‖x‖ ^ 2 from hx).le
  have hsub : {p : E n × E n | ε < |⟪p.1, p.2⟫|} ⊆
      ({x | (K : ℝ) < ‖x‖ ^ 2} ×ˢ univ ∪ univ ×ˢ {x | (K : ℝ) < ‖x‖ ^ 2}) ∪
        {p | c ≤ h n p} := by
    intro p (hp : ε < |⟪p.1, p.2⟫|)
    by_cases h1 : (K : ℝ) < ‖p.1‖ ^ 2
    · exact Or.inl (Or.inl ⟨h1, mem_univ _⟩)
    by_cases h2 : (K : ℝ) < ‖p.2‖ ^ 2
    · exact Or.inl (Or.inr ⟨mem_univ _, h2⟩)
    refine Or.inr ?_
    show c ≤ h n p
    rw [hhform]
    push Not at h1 h2
    have hα : Real.exp (-(K : ℝ)) ≤ Real.exp (-((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2)) :=
      Real.exp_le_exp.2 (by linarith)
    have hβ : Real.cosh ε ≤ Real.cosh ⟪p.1, p.2⟫ :=
      Real.cosh_le_cosh.2 (by rw [abs_of_pos hε]; exact hp.le)
    have h1c : 1 ≤ Real.cosh ε := Real.one_le_cosh ε
    rw [hc]
    exact mul_le_mul hα (by linarith) (by linarith) (Real.exp_pos _).le
  have hmarkov : (π n) {p | c ≤ h n p} ≤ ENNReal.ofReal η := by
    have hnn : 0 ≤ᵐ[π n] h n := ae_of_all _ fun p => by
      rw [Pi.zero_apply, hhform]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [Real.one_le_cosh ⟪p.1, p.2⟫])
    have := mul_meas_ge_le_integral_of_nonneg hnn (hint n) c
    rw [hintD n] at this
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_le_mul_iff_of_pos_left hc0]
    linarith
  calc (π n) {p | ε < |⟪p.1, p.2⟫|}
      ≤ (π n) ({x | (K : ℝ) < ‖x‖ ^ 2} ×ˢ univ) + (π n) (univ ×ˢ {x | (K : ℝ) < ‖x‖ ^ 2}) +
          (π n) {p | c ≤ h n p} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η := by
        rw [hπ]
        simp only [Measure.prod_prod, measure_univ, mul_one, one_mul]
        gcongr
    _ = 3 * ENNReal.ofReal η := by ring
    _ ≤ ε' := hηε

/-- **Example 1.13.5 for `p = 1`, the Gaussian-mixture form** (p. 80): the mixture functionals
`Φₙ(s, t) = E exp(−‖s xₙ + t x̃ₙ‖² / 2)` (the characteristic functions of
`(⟨Z, xₙ⟩, ⟨Z, x̃ₙ⟩)`, `integral_exp_inner_stdGaussian`) converge to `φ(s) φ(t)` for a function
`φ` with `φ(s) → 1` as `s → 0` (the characteristic function of a product law `L × L`) if and only
if the laws of `‖xₙ‖²` converge weakly and `⟨xₙ, x̃ₙ⟩ → 0` in probability. In that case
`φ(s) = ∫ e^{−s² r / 2} dρ(r)` for the weak limit `ρ` of the laws of `‖xₙ‖²`
(`exists_tendsto_normSq_of_tendsto_gaussMix`), the characteristic function of `R W` with
`R² ∼ ρ` and `W ∼ N(0, 1)` independent. -/
theorem tendsto_gaussMix_mul_iff :
    (∃ φ : ℝ → ℝ, Tendsto φ (𝓝 0) (𝓝 1) ∧
      ∀ s t, Tendsto (fun n => gaussMix μ n s t) atTop (𝓝 (φ s * φ t))) ↔
    (∃ ρ : ProbabilityMeasure ℝ, Tendsto (normSqLaw μ) atTop (𝓝 ρ)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((μ n).prod (μ n)) {p | ε < |⟪p.1, p.2⟫|})
        atTop (𝓝 0) := by
  constructor
  · rintro ⟨φ, hφ, hΦ⟩
    have hφ0 : φ 0 = 1 :=
      (tendsto_nhds_unique (hφ.mono_left (pure_le_nhds 0)) (tendsto_pure_nhds φ 0)).symm
    obtain ⟨ρ, -, -, hρ⟩ := exists_tendsto_normSq_of_tendsto_gaussMix (μ := μ)
      (fun s => by simpa [hφ0] using hΦ s 0) hφ
    exact ⟨⟨ρ, hρ⟩, fun ε hε => tendsto_measure_inner_of_tendsto_gaussMix hΦ hφ hρ ε hε⟩
  · rintro ⟨⟨ρ, hρ⟩, hC⟩
    have hρ0 := measure_Iio_zero_of_tendsto_normSqLaw hρ
    refine ⟨fun s => ∫ r, Real.exp (-(s ^ 2 * r) / 2) ∂(ρ : Measure ℝ), ?_,
      tendsto_gaussMix_of_tendsto_normSq hρ hC⟩
    have hcont : Continuous fun s => ∫ r, expNegHalfSqMulPos s r ∂(ρ : Measure ℝ) := by
      refine continuous_of_dominated (bound := fun _ => 1)
        (fun s => (expNegHalfSqMulPos s).continuous.aestronglyMeasurable)
        (fun s => ae_of_all _ fun r => ?_) (integrable_const 1)
        (ae_of_all _ fun r => by simp only [expNegHalfSqMulPos_apply]; fun_prop)
      rw [expNegHalfSqMulPos_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by
        have := mul_nonneg (sq_nonneg s) (le_max_right r 0); linarith)
    have h0 : ∫ r, expNegHalfSqMulPos 0 r ∂(ρ : Measure ℝ) = 1 := by
      simp [expNegHalfSqMulPos_apply]
    simp_rw [integral_exp_eq_integral_expNegHalfSqMulPos hρ0]
    simpa [h0] using hcont.tendsto 0

/-- Non-vacuity of `tendsto_gaussMix_mul_iff`: for `xₙ = 0` in `ℝ` both sides hold. -/
example : (∃ ρ : ProbabilityMeasure ℝ,
      Tendsto (normSqLaw (E := fun _ : ℕ => ℝ) fun _ => Measure.dirac 0) atTop (𝓝 ρ)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun _ : ℕ => ((Measure.dirac (0 : ℝ)).prod (Measure.dirac 0))
      {p : ℝ × ℝ | ε < |⟪p.1, p.2⟫|}) atTop (𝓝 0) := by
  refine ⟨⟨normSqLaw (E := fun _ : ℕ => ℝ) (fun _ => Measure.dirac 0) 0, tendsto_const_nhds⟩,
    fun ε hε => ?_⟩
  have : ((Measure.dirac (0 : ℝ)).prod (Measure.dirac 0)) {p : ℝ × ℝ | ε < |⟪p.1, p.2⟫|} = 0 := by
    rw [Measure.dirac_prod_dirac, Measure.dirac_apply' _
      (isOpen_lt continuous_const (by fun_prop)).measurableSet]
    simp [not_lt.2 hε.le]
  simp only [this]
  exact tendsto_const_nhds

end Mixture

end EmpiricalProcess
