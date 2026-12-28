/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.RandomProjection

/-!
# Random projections onto `p` directions: the Gaussian-mixture criterion

van der Vaart and Wellner (2023), Example 1.13.5 (random projection, p. 80) for general `p`, the
step "this vector converges in distribution if and only if ... the limit is a product law if and
only if the second coordinates tend to zero (see Problem 1.13.2)". Given `(xₙ, x̃ₙ)`, the
`2p`-vector `(Zᵗ xₙ, Zᵗ x̃ₙ)` is centered Gaussian with covariance
`[[‖xₙ‖² I_p, ⟨xₙ, x̃ₙ⟩ I_p], [⟨xₙ, x̃ₙ⟩ I_p, ‖x̃ₙ‖² I_p]]`, so its characteristic function at
`(s, t) ∈ ℝᵖ × ℝᵖ` is the Gaussian-mixture functional
`Ψₙ(‖s‖², ⟨s, t⟩, ‖t‖²) = E exp(−(‖s‖² ‖xₙ‖² + 2 ⟨s, t⟩ ⟨xₙ, x̃ₙ⟩ + ‖t‖² ‖x̃ₙ‖²) / 2)`.

## Main declarations

* `gaussMixGram μ n a b c = E exp(−(a ‖xₙ‖² + 2 b ⟨xₙ, x̃ₙ⟩ + c ‖x̃ₙ‖²) / 2)`; the
  one-dimensional functional `gaussMix` of `Weak.RandomProjection` is the case
  `(s², s t, t²)` (`gaussMix_eq_gaussMixGram`).
* `tendsto_gaussMixGram_of_tendsto_normSq`: the "if" direction for every admissible
  `(a, b, c)`.
* `tendsto_gaussMixGram_mul_iff`: **the `p`-dimensional criterion** (the analogue of
  Problem 1.13.2 (ii)–(iii), p. 81, for the example): `Ψₙ(‖s‖², ⟨s, t⟩, ‖t‖²) → φ(s) φ(t)` for all
  `s, t` and a `φ` with `φ(s) → 1` as `s → 0` if and only if the laws of `‖xₙ‖²` converge weakly
  and `⟨xₙ, x̃ₙ⟩ → 0` in probability.
* `rootMixVec V ρ`: the law of `√R · W` for `R ∼ ρ` and `W` standard Gaussian on `V`,
  independent; `charFun_rootMixVec` gives its characteristic function
  `s ↦ ∫ e^{−‖s‖² r / 2} dρ(r)`.

## Deviations

* The book refers to Problem 1.13.2 for the joint convergence of the triple
  `n⁻¹(Xₙᵗ Xₙ, Xₙᵗ X̃ₙ, X̃ₙᵗ X̃ₙ)`. Here only product limits are needed: the "only if" direction
  restricts `s, t` to one line `ℝ e` and applies the one-dimensional criterion
  `tendsto_gaussMix_mul_iff` (which proves Problem 1.13.2 (iii) for these mixtures through the
  hint's `cosh` argument); the "if" direction is proved directly. Problem 1.13.2 (i)–(ii) for
  general random covariance matrices is in `Weak.GaussianCovarianceMixture`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace BoundedContinuousFunction ENNReal

/-! ### The quadratic form of the conditional covariance -/

/-- The quadratic form `a ‖x‖² + 2 b ⟨x, y⟩ + c ‖y‖²` is nonnegative when `a, c ≥ 0` and
`b² ≤ a c`. -/
theorem quadForm_nonneg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b ^ 2 ≤ a * c) (x y : F) :
    0 ≤ a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫ + c * ‖y‖ ^ 2 := by
  have hxy : |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
  have h1 : -(|b| * (‖x‖ * ‖y‖)) ≤ b * ⟪x, y⟫ := by
    have := abs_mul b ⟪x, y⟫ ▸ neg_abs_le (b * ⟪x, y⟫)
    nlinarith [abs_nonneg b, abs_nonneg ⟪x, y⟫]
  have hb' : |b| ^ 2 ≤ a * c := by rwa [sq_abs]
  have key : 0 ≤ a * (a * ‖x‖ ^ 2 + c * ‖y‖ ^ 2 - 2 * |b| * (‖x‖ * ‖y‖)) := by
    nlinarith [sq_nonneg (a * ‖x‖ - |b| * ‖y‖), sq_nonneg ‖y‖, norm_nonneg x, norm_nonneg y]
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0
    have : b = 0 := by nlinarith [sq_nonneg b]
    subst this
    have := mul_nonneg hc (sq_nonneg ‖y‖)
    linarith
  · have := (mul_nonneg_iff_of_pos_left hpos).1 key
    linarith

/-- The Cauchy–Schwarz inequality in squared form, `⟨s, t⟩² ≤ ‖s‖² ‖t‖²`: the triple
`(‖s‖², ⟨s, t⟩, ‖t‖²)` satisfies the hypotheses of `quadForm_nonneg`. -/
theorem inner_sq_le_norm_sq_mul_norm_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (s t : V) : ⟪s, t⟫ ^ 2 ≤ ‖s‖ ^ 2 * ‖t‖ ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm s t) 2

/-! ### The `p`-dimensional Gaussian-mixture functional -/

section Mixture

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
  {μ : ∀ n, Measure (E n)} [∀ n, IsProbabilityMeasure (μ n)]

/-- The Gaussian-mixture functional with a general conditional covariance:
`Ψₙ(a, b, c) = E exp(−(a ‖xₙ‖² + 2 b ⟨xₙ, x̃ₙ⟩ + c ‖x̃ₙ‖²) / 2)` for `xₙ, x̃ₙ` independent with
law `μ n`. At `(a, b, c) = (‖s‖², ⟨s, t⟩, ‖t‖²)` it is the characteristic function at `(s, t)` of
a vector that is, given `(xₙ, x̃ₙ)`, centered Gaussian with covariance
`[[‖xₙ‖² I_p, ⟨xₙ, x̃ₙ⟩ I_p], [⟨xₙ, x̃ₙ⟩ I_p, ‖x̃ₙ‖² I_p]]`. -/
noncomputable def gaussMixGram (μ : ∀ n, Measure (E n)) (n : ℕ) (a b c : ℝ) : ℝ :=
  ∫ q, Real.exp (-(a * ‖q.1‖ ^ 2 + 2 * b * ⟪q.1, q.2⟫ + c * ‖q.2‖ ^ 2) / 2) ∂((μ n).prod (μ n))

omit [∀ n, FiniteDimensional ℝ (E n)] [∀ n, BorelSpace (E n)]
  [∀ n, IsProbabilityMeasure (μ n)] in
/-- The one-dimensional functional is the special case `(a, b, c) = (s², s t, t²)`. -/
theorem gaussMix_eq_gaussMixGram (n : ℕ) (s t : ℝ) :
    gaussMix μ n s t = gaussMixGram μ n (s ^ 2) (s * t) (t ^ 2) := by
  unfold gaussMix gaussMixGram
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only
  rw [norm_smul_add_smul_sq]

omit [∀ n, BorelSpace (E n)] in
/-- `Ψₙ(a, 0, 0) = E exp(−a ‖xₙ‖² / 2)`. -/
theorem gaussMixGram_zero_zero (n : ℕ) (a : ℝ) :
    gaussMixGram μ n a 0 0 = ∫ x, Real.exp (-(a * ‖x‖ ^ 2) / 2) ∂μ n := by
  have e : ∀ q : E n × E n, Real.exp (-(a * ‖q.1‖ ^ 2 + 2 * 0 * ⟪q.1, q.2⟫ + 0 * ‖q.2‖ ^ 2) / 2) =
      Real.exp (-(a * ‖q.1‖ ^ 2) / 2) * (1 : ℝ) := fun q => by simp
  rw [gaussMixGram, integral_congr_ae (ae_of_all _ e),
    integral_prod_mul (fun x : E n => Real.exp (-(a * ‖x‖ ^ 2) / 2)) (fun _ : E n => (1 : ℝ))]
  simp

omit [∀ n, FiniteDimensional ℝ (E n)] [∀ n, InnerProductSpace ℝ (E n)] in
/-- The laws of `‖xₙ‖²` converge weakly to `ρ` only if `E exp(−a ‖xₙ‖² / 2) → ∫ e^{−a r / 2} dρ`
for every `a ≥ 0`. -/
theorem tendsto_integral_exp_of_tendsto_normSqLaw {ρ : ProbabilityMeasure ℝ}
    (hρ : Tendsto (normSqLaw μ) atTop (𝓝 ρ)) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n => ∫ x, Real.exp (-(a * ‖x‖ ^ 2) / 2) ∂μ n) atTop
      (𝓝 (∫ r, Real.exp (-(a * r) / 2) ∂(ρ : Measure ℝ))) := by
  have hρ0 := measure_Iio_zero_of_tendsto_normSqLaw hρ
  have hsq : √a ^ 2 = a := Real.sq_sqrt ha
  have := integral_exp_eq_integral_expNegHalfSqMulPos hρ0 (√a)
  rw [hsq] at this
  rw [this]
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ)
    (expNegHalfSqMulPos (√a))).congr fun n => ?_
  rw [integral_normSqLaw, hsq]

/-- **The "if" direction of the `p`-dimensional criterion**: if the laws of `‖xₙ‖²` converge
weakly to `ρ` and `⟨xₙ, x̃ₙ⟩ → 0` in probability, then for `a, c ≥ 0` and `b² ≤ a c`,
`Ψₙ(a, b, c) → (∫ e^{−a r / 2} dρ) (∫ e^{−c r / 2} dρ)`. -/
theorem tendsto_gaussMixGram_of_tendsto_normSq {ρ : ProbabilityMeasure ℝ}
    (hρ : Tendsto (normSqLaw μ) atTop (𝓝 ρ))
    (hC : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((μ n).prod (μ n)) {p | ε < |⟪p.1, p.2⟫|})
      atTop (𝓝 0))
    {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b ^ 2 ≤ a * c) :
    Tendsto (fun n => gaussMixGram μ n a b c) atTop
      (𝓝 ((∫ r, Real.exp (-(a * r) / 2) ∂(ρ : Measure ℝ)) *
        ∫ r, Real.exp (-(c * r) / 2) ∂(ρ : Measure ℝ))) := by
  set G : ℕ → ℝ := fun n => ∫ q : E n × E n,
    Real.exp (-(a * ‖q.1‖ ^ 2 + c * ‖q.2‖ ^ 2) / 2) ∂((μ n).prod (μ n)) with hG
  have hGlim : Tendsto G atTop (𝓝 ((∫ r, Real.exp (-(a * r) / 2) ∂(ρ : Measure ℝ)) *
      ∫ r, Real.exp (-(c * r) / 2) ∂(ρ : Measure ℝ))) := by
    refine ((tendsto_integral_exp_of_tendsto_normSqLaw hρ ha).mul
      (tendsto_integral_exp_of_tendsto_normSqLaw hρ hc)).congr fun n => ?_
    rw [hG, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    show Real.exp _ * Real.exp _ = Real.exp _
    rw [← Real.exp_add]
    ring_nf
  have hdiff : Tendsto (fun n => gaussMixGram μ n a b c - G n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set k : ℝ := |b| + 1 with hk
    have hk0 : 0 < k := by positivity
    set ε : ℝ := δ / (2 * (2 * k)) with hε
    have hε0 : 0 < ε := by positivity
    have hev := (ENNReal.tendsto_nhds_zero.1 (hC ε hε0)) (ENNReal.ofReal (δ / 4))
      (ENNReal.ofReal_pos.2 (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn => ?_⟩
    set π := (μ n).prod (μ n)
    set S : Set (E n × E n) := {p | ε < |⟪p.1, p.2⟫|} with hS
    have hSm : MeasurableSet S :=
      (isOpen_lt continuous_const (by fun_prop)).measurableSet
    set f₁ : E n × E n → ℝ :=
      fun q => Real.exp (-(a * ‖q.1‖ ^ 2 + 2 * b * ⟪q.1, q.2⟫ + c * ‖q.2‖ ^ 2) / 2)
    set f₂ : E n × E n → ℝ := fun q => Real.exp (-(a * ‖q.1‖ ^ 2 + c * ‖q.2‖ ^ 2) / 2)
    have hq₁ : ∀ q : E n × E n, 0 ≤ a * ‖q.1‖ ^ 2 + 2 * b * ⟪q.1, q.2⟫ + c * ‖q.2‖ ^ 2 :=
      fun q => quadForm_nonneg ha hc hb q.1 q.2
    have hq₂ : ∀ q : E n × E n, 0 ≤ a * ‖q.1‖ ^ 2 + c * ‖q.2‖ ^ 2 := fun q => by positivity
    have hi₁ : Integrable f₁ π := Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by linarith [hq₁ q]))
    have hi₂ : Integrable f₂ π := Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by linarith [hq₂ q]))
    have hpt : ∀ q, |f₁ q - f₂ q| ≤ |b| * ε + S.indicator 1 q := by
      intro q
      have hbd : |f₁ q - f₂ q| ≤ 1 := by
        have h1 : 0 < f₁ q ∧ f₁ q ≤ 1 :=
          ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith [hq₁ q])⟩
        have h2 : 0 < f₂ q ∧ f₂ q ≤ 1 :=
          ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith [hq₂ q])⟩
        rw [abs_le]; constructor <;> linarith
      by_cases hp : q ∈ S
      · rw [indicator_of_mem hp, Pi.one_apply]
        have := mul_nonneg (abs_nonneg b) hε0.le
        linarith
      · rw [indicator_of_notMem hp, add_zero]
        have hp' : |⟪q.1, q.2⟫| ≤ ε := not_lt.1 hp
        calc |f₁ q - f₂ q| ≤ |(-(a * ‖q.1‖ ^ 2 + 2 * b * ⟪q.1, q.2⟫ + c * ‖q.2‖ ^ 2) / 2) -
              (-(a * ‖q.1‖ ^ 2 + c * ‖q.2‖ ^ 2) / 2)| :=
              abs_exp_sub_exp_le_of_nonpos (by linarith [hq₁ q]) (by linarith [hq₂ q])
          _ = |b| * |⟪q.1, q.2⟫| := by
              rw [show (-(a * ‖q.1‖ ^ 2 + 2 * b * ⟪q.1, q.2⟫ + c * ‖q.2‖ ^ 2) / 2) -
                (-(a * ‖q.1‖ ^ 2 + c * ‖q.2‖ ^ 2) / 2) = -(b * ⟪q.1, q.2⟫) by ring, abs_neg,
                abs_mul]
          _ ≤ |b| * ε := mul_le_mul_of_nonneg_left hp' (abs_nonneg _)
    have hSreal : π.real S ≤ δ / 4 := by
      rw [measureReal_def]
      calc (π S).toReal ≤ (ENNReal.ofReal (δ / 4)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n hn)
        _ = δ / 4 := ENNReal.toReal_ofReal (by positivity)
    have hSi : Integrable (S.indicator (1 : E n × E n → ℝ)) π :=
      (integrable_const (1 : ℝ)).indicator hSm
    have hint : ∫ q, (|b| * ε + S.indicator 1 q) ∂π = |b| * ε + π.real S := by
      rw [integral_add (integrable_const _) hSi, integral_const, integral_indicator_one hSm]
      simp
    have hbε : |b| * ε ≤ δ / 4 := by
      calc |b| * ε ≤ k * ε := mul_le_mul_of_nonneg_right (by rw [hk]; linarith) hε0.le
        _ = δ / 4 := by rw [hε]; field_simp; ring
    rw [Real.dist_eq, sub_zero, gaussMixGram, ← integral_sub hi₁ hi₂]
    calc |∫ q, (f₁ q - f₂ q) ∂π| ≤ ∫ q, |f₁ q - f₂ q| ∂π := abs_integral_le_integral_abs
      _ ≤ ∫ q, (|b| * ε + S.indicator 1 q) ∂π :=
          integral_mono (hi₁.sub hi₂).abs ((integrable_const _).add hSi) hpt
      _ = |b| * ε + π.real S := hint
      _ < δ := by linarith
  have := hdiff.add hGlim
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- `s ↦ ∫ e^{−‖s‖² r / 2} dρ(r)` is continuous with value `1` at `0`, for `ρ` on `[0, ∞)`. -/
theorem tendsto_integral_exp_norm_sq_nhds_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ0 : ρ (Iio 0) = 0) :
    Tendsto (fun s : V => ∫ r, Real.exp (-(‖s‖ ^ 2 * r) / 2) ∂ρ) (𝓝 0) (𝓝 1) := by
  have hcont : Continuous fun u : ℝ => ∫ r, expNegHalfSqMulPos u r ∂ρ := by
    refine continuous_of_dominated (bound := fun _ => 1)
      (fun u => (expNegHalfSqMulPos u).continuous.aestronglyMeasurable)
      (fun u => ae_of_all _ fun r => ?_) (integrable_const 1)
      (ae_of_all _ fun r => by simp only [expNegHalfSqMulPos_apply]; fun_prop)
    rw [expNegHalfSqMulPos_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by
      have := mul_nonneg (sq_nonneg u) (le_max_right r 0); linarith)
  have h0 : ∫ r, expNegHalfSqMulPos 0 r ∂ρ = 1 := by simp [expNegHalfSqMulPos_apply]
  have h2 := continuous_norm.tendsto (0 : V)
  rw [norm_zero] at h2
  have := (hcont.tendsto 0).comp h2
  rw [h0] at this
  refine this.congr fun s => ?_
  simp only [Function.comp_apply]
  exact (integral_exp_eq_integral_expNegHalfSqMulPos hρ0 ‖s‖).symm

/-- **The `p`-dimensional Gaussian-mixture criterion** (the analogue of Problem 1.13.2 (ii)–(iii),
p. 81, used in Example 1.13.5, p. 80, for general `p`): let `V` be a nontrivial real inner
product space (for the example, `ℝᵖ`, `p ≥ 1`). The functionals
`Ψₙ(‖s‖², ⟨s, t⟩, ‖t‖²)` (the characteristic functions at `(s, t) ∈ V × V` of the conditionally
Gaussian `2p`-vectors of the example) converge to `φ(s) φ(t)` for all `s, t` and a function `φ`
with `φ(s) → 1` as `s → 0` (the characteristic function of a product law `L × L`) if and only if
the laws of `‖xₙ‖²` converge weakly and `⟨xₙ, x̃ₙ⟩ → 0` in probability. In that case one can
take `φ(s) = ∫ e^{−‖s‖² r / 2} dρ(r)` for the weak limit `ρ` of the laws of `‖xₙ‖²`. -/
theorem tendsto_gaussMixGram_mul_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Nontrivial V] :
    (∃ φ : V → ℝ, Tendsto φ (𝓝 0) (𝓝 1) ∧ ∀ s t : V,
      Tendsto (fun n => gaussMixGram μ n (‖s‖ ^ 2) ⟪s, t⟫ (‖t‖ ^ 2)) atTop (𝓝 (φ s * φ t))) ↔
    (∃ ρ : ProbabilityMeasure ℝ, Tendsto (normSqLaw μ) atTop (𝓝 ρ)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((μ n).prod (μ n)) {p | ε < |⟪p.1, p.2⟫|})
        atTop (𝓝 0) := by
  constructor
  · rintro ⟨φ, hφ, hΦ⟩
    obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
    refine tendsto_gaussMix_mul_iff.1 ⟨fun a => φ (a • e), ?_, fun s t => ?_⟩
    · have : Tendsto (fun a : ℝ => a • e) (𝓝 0) (𝓝 0) := by
        have := (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const e
        rwa [zero_smul] at this
      exact hφ.comp this
    · refine (hΦ (s • e) (t • e)).congr fun n => ?_
      rw [gaussMix_eq_gaussMixGram, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, he, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring_nf
  · rintro ⟨⟨ρ, hρ⟩, hC⟩
    refine ⟨fun s => ∫ r, Real.exp (-(‖s‖ ^ 2 * r) / 2) ∂(ρ : Measure ℝ),
      tendsto_integral_exp_norm_sq_nhds_zero (measure_Iio_zero_of_tendsto_normSqLaw hρ),
      fun s t => ?_⟩
    exact tendsto_gaussMixGram_of_tendsto_normSq hρ hC (sq_nonneg _) (sq_nonneg _)
      (inner_sq_le_norm_sq_mul_norm_sq s t)

end Mixture

/-! ### The limit law `R W` in `p` dimensions -/

section RootMix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The law of `√R · W` for `R ∼ ρ` and `W` standard Gaussian on `V`, independent. -/
noncomputable def rootMixVec (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ρ : Measure ℝ) : Measure V :=
  (ρ.prod (stdGaussian V)).map fun q => √q.1 • q.2

instance (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (rootMixVec V ρ) := by
  unfold rootMixVec; infer_instance

/-- The characteristic function of `√R · W`: `s ↦ ∫ e^{−‖s‖² r / 2} dρ(r)` for `ρ` on
`[0, ∞)`. -/
theorem charFun_rootMixVec {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : ρ (Iio 0) = 0)
    (s : V) :
    charFun (rootMixVec V ρ) s = ((∫ r, Real.exp (-(‖s‖ ^ 2 * r) / 2) ∂ρ : ℝ) : ℂ) := by
  rw [charFun_apply, rootMixVec, integral_map (by fun_prop) (by fun_prop),
    integral_prod _ (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p => by
      rw [Complex.norm_exp_ofReal_mul_I]))]
  rw [← integral_complex_ofReal]
  refine integral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 hρ).mono fun r hr => ?_)
  have hr0 : 0 ≤ r := not_lt.1 hr
  have h1 : ∀ w : V, ⟪√r • w, s⟫ = ⟪w, √r • s⟫ := fun w => by
    rw [real_inner_smul_left, real_inner_smul_right]
  simp only [h1]
  rw [← charFun_apply, charFun_stdGaussian, Complex.ofReal_exp]
  congr 1
  have h2 : ‖√r • s‖ ^ 2 = ‖s‖ ^ 2 * r := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr0, mul_comm]
  push_cast
  rw [← Complex.ofReal_pow, h2]
  push_cast
  ring

/-- `√1 · W = W`: the mixture over `ρ = δ₁` is the standard Gaussian law. -/
theorem rootMixVec_dirac_one : rootMixVec V (Measure.dirac 1) = stdGaussian V := by
  rw [rootMixVec, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  have : ((fun q : ℝ × V => √q.1 • q.2) ∘ Prod.mk 1) = id := funext fun w => by simp
  rw [this, Measure.map_id]

end RootMix

end EmpiricalProcess
