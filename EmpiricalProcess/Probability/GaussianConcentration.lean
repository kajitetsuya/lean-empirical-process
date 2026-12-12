/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianComparison
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Probability.Moments.SubGaussian

/-!
# Gaussian concentration (Maurey–Pisier) and a Borell-type inequality

Concentration of Lipschitz-type functions of a standard Gaussian vector, towards vdV&W (2023),
Proposition A.2.1 (Borell's inequality, p. 603) and Lemma A.2.2 (p. 604), as used in
Lemma 2.10.18 (p. 287) of the proof of Theorem 2.10.8. The setting is a general
finite-dimensional real inner product space `E` with the standard Gaussian law
`stdGaussian E` (Mathlib); the maximum of a Gaussian vector `Aξ` is then treated on `ℝ^κ` with
the library's `GaussianComparison.gaussPi κ`.

## Main results

* `measurePreserving_rotate`: for `s² + c² = 1`, `(X, Y) ↦ (sX + cY, cX − sY)` preserves
  `N(0, I) ⊗ N(0, I)` on `E × E` (via characteristic functions and `stdGaussian_map`).
* `lintegral_exp_mul_sub_prod_le`, `lintegral_exp_mul_sub_integral_le`,
  `integral_exp_mul_sub_integral_le`: the **Maurey–Pisier inequality**. If `F : E → ℝ` is
  differentiable with `‖DF‖ ≤ L` everywhere, then
  `E exp(r (F(X) − E F(X))) ≤ E exp(r (F(X) − F(Y))) ≤ exp(π² r² L² / 8)` for all real `r`.
* `measure_le_sub_integral_le`, `measure_le_abs_sub_integral_le`: the tail bounds
  `P(F − EF ≥ t) ≤ exp(−2t²/(π²L²))` and `P(|F − EF| ≥ t) ≤ 2 exp(−2t²/(π²L²))`
  (Lemma A.2.2, second inequality, with the Maurey–Pisier constant).
* `measure_le_le_of_lintegral_exp_le`, `measure_le_abs_le_of_lintegral_exp_le`: Chernoff
  bounds from a sub-Gaussian moment generating function bound, on any measure space;
  `hasSubgaussianMGF_of_lintegral_exp_le` converts such a bound to Mathlib's
  `ProbabilityTheory.HasSubgaussianMGF`, giving `hasSubgaussianMGF_sub_integral` (parameter
  `π² L² / 4`) and `hasSubgaussianMGF_vmax_sub` (parameter `π² σ² / 4`).
* `lintegral_exp_mul_vmax_sub_le`, `measure_le_abs_vmax_sub_le`: for `X = Aξ` with row norms
  `∑ₖ Aᵢₖ² ≤ σ²`, `E exp(r (maxᵢ Xᵢ − E maxᵢ Xᵢ)) ≤ exp(π² r² σ² / 8)` and
  `P(|maxᵢ Xᵢ − E maxᵢ Xᵢ| ≥ t) ≤ 2 exp(−2t²/(π²σ²))`.
* `stackNeg`, `vmax_stackNeg_mulVec`, `measure_le_abs_vmax_abs_sub_le`: the same bound for
  `‖X‖ = maxᵢ |Xᵢ|`, through the stacked matrix `(A; −A)`.
* `BorellInequalityWith`, `borellInequalityWith_pi_div_two`: the finite-dimensional Borell
  inequality of `GaussianComparison.BorellInequality` with `σ` replaced by `(π/2) σ`
  (`borellInequality_iff_borellInequalityWith_one`: the book's form is the case `c = 1`;
  `BorellInequalityWith.mono`: larger constants are weaker).

## Deviations (the library's own)

* **Constant.** The book's Lemma A.2.2 has `exp(−t²/2)` (unit Lipschitz constant), proved by
  the Ornstein–Uhlenbeck semigroup (sharp constant `1/2` in the moment generating function).
  Here the moment generating function bound has the constant `π²/8` instead of `1/2`, from the
  Maurey–Pisier interpolation `X sin θ + Y cos θ`, `θ ∈ [0, π/2]`, with Jensen's inequality in
  `θ`. All tail exponents are therefore smaller by the factor `4/π² ≈ 0.405`; equivalently, `σ` is
  replaced by `(π/2) σ`. The book's constant is proved in
  `EmpiricalProcess.Probability.GaussianConcentrationSharp`, which discharges
  `GaussianComparison.BorellInequality` (`GaussianConcentrationSharp.borellInequality`).
* **Regularity.** The general theorem assumes `F` differentiable with `‖DF‖ ≤ L`, where the norm
  is the operator norm induced by the inner product of `E` (the Euclidean norm of the
  gradient). The book reduces Lipschitz `f` to smooth `f` by approximation; here, for the
  maximum of a Gaussian vector (the only case used in §2.10), the smooth maximum `F_β` of
  `EmpiricalProcess.GaussianApprox` is used and `β → ∞`. The general Lipschitz case is
  `EmpiricalProcess.GaussianLipschitz` (convolution smoothing).
* **Centre.** Only concentration about the mean is proved; the first inequality of A.2.1 and
  A.2.2 (about the median, via the Gaussian isoperimetric inequality A.2.12) is not.
* **Index sets.** Only finite index sets (maxima of `Aξ`, not suprema of separable processes);
  the book's `‖X‖ = supₜ |Xₜ|` for finite `T` is the maximum of `(A; −A) ξ`
  (`vmax_stackNeg_mulVec`, `measure_le_abs_vmax_abs_sub_le`).

## Not formalized

The median form of Borell's inequality and of Lemma A.2.2, the third inequality of A.2.1,
Propositions A.2.3–A.2.4 and the Gaussian isoperimetric inequality. The extension to Gaussian
processes on countable index sets is `EmpiricalProcess.BorellTIS`.
-/

namespace EmpiricalProcess
namespace GaussianConcentration

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Matrix

/-! ### Jensen's inequality for the exponential -/

/-- **Jensen's inequality for `exp`**, in `lintegral` form: for a probability measure `μ` and an
integrable `f`, `exp (∫ f dμ) ≤ ∫⁻ exp ∘ f dμ` (the right side may be `∞`). -/
theorem ofReal_exp_integral_le_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (Real.exp (∫ ω, f ω ∂μ)) ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂μ := by
  by_cases hi : Integrable (fun ω => Real.exp (f ω)) μ
  · rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    set m := ∫ ω, f ω ∂μ
    have key : ∀ ω, Real.exp m * (1 + (f ω - m)) ≤ Real.exp (f ω) := fun ω => by
      have := Real.add_one_le_exp (f ω - m)
      calc Real.exp m * (1 + (f ω - m)) ≤ Real.exp m * Real.exp (f ω - m) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = Real.exp (f ω) := by rw [← Real.exp_add]; ring_nf
    have hint : Integrable (fun ω => Real.exp m * (1 + (f ω - m))) μ :=
      ((integrable_const 1).add (hf.sub (integrable_const m))).const_mul _
    calc Real.exp m = ∫ ω, Real.exp m * (1 + (f ω - m)) ∂μ := by
          have h1 : Integrable (fun ω => f ω - m) μ := hf.sub (integrable_const m)
          rw [integral_const_mul, integral_add (integrable_const _) h1,
            integral_sub hf (integrable_const _)]
          simp [m]
      _ ≤ _ := integral_mono hint hi key
  · have hm : AEStronglyMeasurable (fun ω => Real.exp (f ω)) μ :=
      (Real.measurable_exp.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    have : ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂μ = ⊤ := by
      by_contra h
      refine hi ⟨hm, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      exact lt_top_iff_ne_top.2 h
    rw [this]; exact le_top

/-! ### Chernoff bounds from a sub-Gaussian moment generating function -/

section Chernoff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {K : ℝ}

/-- **Chernoff bound**: if `E exp(r X) ≤ exp(K r²)` for all `r ≥ 0`, with `K ≥ 0`, then
`P(X ≥ t) ≤ exp(−t² / (4K))` for `t ≥ 0`. (For `K = 0` the right side is `exp 0 = 1`, by Lean's
convention `t² / 0 = 0`, and the bound is `μ(univ) ≤ 1`, the case `r = 0` of the hypothesis.) -/
theorem measure_le_le_of_lintegral_exp_le (hX : AEMeasurable X μ) (hK : 0 ≤ K)
    (h : ∀ r : ℝ, 0 ≤ r →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (r * X ω)) ∂μ ≤ ENNReal.ofReal (Real.exp (K * r ^ 2)))
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / (4 * K)))) := by
  rcases hK.eq_or_lt with rfl | hK
  · have h0 := h 0 le_rfl
    simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, one_mul] at h0
    simp only [mul_zero, div_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
    exact (measure_mono (subset_univ _)).trans h0
  set r : ℝ := t / (2 * K) with hr
  have hr0 : 0 ≤ r := by positivity
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (r * X ω))) μ :=
    (Real.measurable_exp.comp_aemeasurable (hX.const_mul r)).ennreal_ofReal
  have hmk := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal (Real.exp (r * t)))
  have hsub : {ω | t ≤ X ω} ⊆
      {ω | ENNReal.ofReal (Real.exp (r * t)) ≤ ENNReal.ofReal (Real.exp (r * X ω))} :=
    fun ω hω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hr0))
  have h1 : ENNReal.ofReal (Real.exp (r * t)) * μ {ω | t ≤ X ω}
      ≤ ENNReal.ofReal (Real.exp (K * r ^ 2)) :=
    (mul_le_mul' le_rfl (measure_mono hsub)).trans (hmk.trans (h r hr0))
  have hone : ENNReal.ofReal (Real.exp (-(r * t))) * ENNReal.ofReal (Real.exp (r * t)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  calc μ {ω | t ≤ X ω}
      = ENNReal.ofReal (Real.exp (-(r * t))) *
          (ENNReal.ofReal (Real.exp (r * t)) * μ {ω | t ≤ X ω}) := by
        rw [← mul_assoc, hone, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(r * t))) * ENNReal.ofReal (Real.exp (K * r ^ 2)) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        rw [hr]
        field_simp
        ring

/-- **Two-sided Chernoff bound**: if `E exp(r X) ≤ exp(K r²)` for all real `r`, with `K ≥ 0`,
then `P(|X| ≥ t) ≤ 2 exp(−t² / (4K))` for `t ≥ 0`. -/
theorem measure_le_abs_le_of_lintegral_exp_le (hX : AEMeasurable X μ) (hK : 0 ≤ K)
    (h : ∀ r : ℝ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (r * X ω)) ∂μ ≤ ENNReal.ofReal (Real.exp (K * r ^ 2)))
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (4 * K)))) := by
  have h1 := measure_le_le_of_lintegral_exp_le hX hK (fun r _ => h r) ht
  have h2 := measure_le_le_of_lintegral_exp_le (X := fun ω => -X ω) hX.neg hK (fun r _ => by
    have := h (-r)
    simp only [neg_mul, mul_neg, neg_sq] at this ⊢
    exact this) ht
  have hsub : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} := by
    intro ω hω
    rcases le_abs'.1 (show t ≤ |X ω| from hω) with h | h
    · exact Or.inr (show t ≤ -X ω by linarith)
    · exact Or.inl h
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1; ring

/-- A bound `E exp(t X) ≤ exp(c t² / 2)` for all real `t` (in `lintegral` form) gives Mathlib's
`ProbabilityTheory.HasSubgaussianMGF X c μ`. -/
theorem hasSubgaussianMGF_of_lintegral_exp_le (hX : AEMeasurable X μ) (c : ℝ≥0)
    (h : ∀ t : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ
      ≤ ENNReal.ofReal (Real.exp (c * t ^ 2 / 2))) :
    HasSubgaussianMGF X c μ := by
  have hi : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ := fun t => by
    refine ⟨(Real.measurable_exp.comp_aemeasurable (hX.const_mul t)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact (h t).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, fun t => ?_⟩
  unfold mgf
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
    ofReal_integral_eq_lintegral_ofReal (hi t) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact h t

end Chernoff

/-! ### Rotation invariance of `N(0, I) ⊗ N(0, I)` -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `N(0, I_E) ⊗ N(0, I_E)` is the standard Gaussian law of the `L²` product `E × E`. -/
lemma map_toLp_prod_stdGaussian :
    ((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2)
      = stdGaussian (WithLp 2 (E × E)) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  have h := WithLp.prod_norm_sq_eq_of_L2 t
  have h' : (‖t‖ : ℂ) ^ 2 = (‖(WithLp.ofLp t).1‖ : ℂ) ^ 2 + (‖(WithLp.ofLp t).2‖ : ℂ) ^ 2 := by
    exact_mod_cast h
  rw [h']
  congr 1
  ring

/-- The rotation `(x, y) ↦ (s x + c y, c x − s y)` of `E × E` (for `s² + c² = 1`). -/
def rotate (s c : ℝ) (p : E × E) : E × E :=
  (s • p.1 + c • p.2, c • p.1 - s • p.2)

/-- The rotation as a linear map of the `L²` product. -/
noncomputable def rotateLin (s c : ℝ) : WithLp 2 (E × E) →ₗ[ℝ] WithLp 2 (E × E) :=
  (WithLp.linearEquiv 2 ℝ (E × E)).symm.toLinearMap ∘ₗ
    ((s • LinearMap.fst ℝ E E + c • LinearMap.snd ℝ E E).prod
      (c • LinearMap.fst ℝ E E - s • LinearMap.snd ℝ E E)) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (E × E)).toLinearMap

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma rotateLin_apply (s c : ℝ) (z : WithLp 2 (E × E)) :
    rotateLin s c z = WithLp.toLp 2 (rotate s c (WithLp.ofLp z)) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma inner_rotateLin {s c : ℝ} (h : s ^ 2 + c ^ 2 = 1) (z w : WithLp 2 (E × E)) :
    inner ℝ (rotateLin s c z) (rotateLin s c w) = inner ℝ z w := by
  simp only [rotateLin_apply, WithLp.prod_inner_apply, rotate, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  have h1 := real_inner_comm (WithLp.ofLp z).1 (WithLp.ofLp w).2
  have h2 := real_inner_comm (WithLp.ofLp z).2 (WithLp.ofLp w).1
  linear_combination (inner ℝ (WithLp.ofLp z).1 (WithLp.ofLp w).1
    + inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).2) * h

/-- **Rotation invariance**: for `s² + c² = 1`, `(X, Y) ↦ (sX + cY, cX − sY)` preserves the law
of a pair of independent standard Gaussian vectors. -/
theorem measurePreserving_rotate {s c : ℝ} (h : s ^ 2 + c ^ 2 = 1) :
    MeasurePreserving (rotate (E := E) s c) ((stdGaussian E).prod (stdGaussian E))
      ((stdGaussian E).prod (stdGaussian E)) := by
  let R : WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (E × E) :=
    ((rotateLin s c).isometryOfInner (inner_rotateLin h)).toLinearIsometryEquiv rfl
  have hR : ∀ z, R z = rotateLin s c z := fun _ => rfl
  have hrot : rotate (E := E) s c = WithLp.ofLp ∘ R ∘ WithLp.toLp 2 := by
    funext p; simp [hR, rotateLin_apply]
  have mt : Measurable (WithLp.toLp 2 : E × E → WithLp 2 (E × E)) :=
    (MeasurableEquiv.toLp 2 (E × E)).measurable
  have mo : Measurable (WithLp.ofLp : WithLp 2 (E × E) → E × E) :=
    (MeasurableEquiv.toLp 2 (E × E)).symm.measurable
  have mR : Measurable R := R.continuous.measurable
  refine ⟨by rw [hrot]; exact mo.comp (mR.comp mt), ?_⟩
  rw [hrot, ← Measure.map_map mo (mR.comp mt), ← Measure.map_map mR mt,
    map_toLp_prod_stdGaussian, stdGaussian_map R, ← map_toLp_prod_stdGaussian,
    Measure.map_map mo mt]
  have : (WithLp.ofLp ∘ WithLp.toLp 2 : E × E → E × E) = id := by funext p; rfl
  rw [this, Measure.map_id]

/-! ### Two facts about `N(0, I)` -/

/-- The moment generating function of a linear functional of a standard Gaussian vector:
`E exp(c L(Y)) = exp(c² ‖L‖² / 2)`. -/
lemma lintegral_exp_dual_stdGaussian (L : StrongDual ℝ E) (c : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (c * L y)) ∂stdGaussian E
      = ENNReal.ofReal (Real.exp (c ^ 2 * ‖L‖ ^ 2 / 2)) := by
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) L
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian] at hmap
  rw [← lintegral_map (f := fun u => ENNReal.ofReal (Real.exp (c * u)))
    (by fun_prop) L.continuous.measurable, hmap,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal c)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  congr 1
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖L‖ ^ 2).toNNReal)) c
  simp only [mgf, id] at this
  rw [this, Real.coe_toNNReal _ (by positivity)]
  congr 1; ring

/-- A standard Gaussian vector has an integrable norm. -/
lemma integrable_norm_stdGaussian : Integrable (fun x : E => ‖x‖) (stdGaussian E) :=
  IsGaussian.integrable_id.norm

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Joint measurability of `a ↦ DF(u a)(v a)`, through an orthonormal basis (the library's own
device; no measurable structure on the dual is needed). -/
lemma measurable_fderiv_apply [FiniteDimensional ℝ E] [BorelSpace E] (F : E → ℝ)
    {α : Type*} [MeasurableSpace α] {u v : α → E} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a => fderiv ℝ F (u a) (v a) := by
  set b := stdOrthonormalBasis ℝ E
  have e : (fun a => fderiv ℝ F (u a) (v a))
      = fun a => ∑ i, inner ℝ (b i) (v a) * fderiv ℝ F (u a) (b i) := by
    funext a
    conv_lhs => rw [← b.sum_repr' (v a)]
    simp [map_sum, map_smul]
  rw [e]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (Measurable.inner measurable_const hv).mul
    ((measurable_fderiv_apply_const ℝ F (b i)).comp hu)

/-! ### The Maurey–Pisier interpolation -/

/-- The uniform law on `(0, 1]` (registered as a local instance only). -/
lemma isProbabilityMeasure_restrict_Ioc_zero_one :
    IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp⟩

attribute [local instance] isProbabilityMeasure_restrict_Ioc_zero_one

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma hasDerivAt_interpolation (x y : E) (t : ℝ) :
    HasDerivAt (fun t => Real.sin (π / 2 * t) • x + Real.cos (π / 2 * t) • y)
      ((π / 2) • (Real.cos (π / 2 * t) • x - Real.sin (π / 2 * t) • y)) t := by
  have hθ : HasDerivAt (fun t : ℝ => π / 2 * t) (π / 2) t := by
    simpa using (hasDerivAt_id t).const_mul (π / 2)
  have h1 := ((Real.hasDerivAt_sin _).comp t hθ).smul_const x
  have h2 := ((Real.hasDerivAt_cos _).comp t hθ).smul_const y
  have h := h1.add h2
  simp only [Function.comp_def] at h
  refine h.congr_deriv ?_
  module

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_rotate_interpolation :
    Continuous fun q : (E × E) × ℝ =>
      rotate (Real.sin (π / 2 * q.2)) (Real.cos (π / 2 * q.2)) q.1 := by
  unfold rotate; fun_prop

variable {F : E → ℝ} {L : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma nonneg_of_norm_fderiv_le (hL : ∀ x, ‖fderiv ℝ F x‖ ≤ L) : 0 ≤ L :=
  (norm_nonneg _).trans (hL 0)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma abs_fderiv_rotate_le (hL : ∀ x, ‖fderiv ℝ F x‖ ≤ L) {s c : ℝ} (hs : |s| ≤ 1)
    (hc : |c| ≤ 1) (p : E × E) :
    |fderiv ℝ F (rotate s c p).1 (rotate s c p).2| ≤ L * (‖p.1‖ + ‖p.2‖) := by
  have hL0 := nonneg_of_norm_fderiv_le hL
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ F _).le_opNorm _).trans (mul_le_mul (hL _) ?_ (norm_nonneg _) hL0)
  simp only [rotate]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr
  · exact mul_le_of_le_one_left (norm_nonneg _) hc
  · exact mul_le_of_le_one_left (norm_nonneg _) hs

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The interpolation identity of the Maurey–Pisier argument:
`F(x) − F(y) = ∫₀¹ (π/2) DF(sin θₜ x + cos θₜ y)(cos θₜ x − sin θₜ y) dt`, `θₜ = πt/2`. -/
lemma sub_eq_integral_fderiv_rotate [FiniteDimensional ℝ E] [BorelSpace E]
    (hF : Differentiable ℝ F) (hL : ∀ x, ‖fderiv ℝ F x‖ ≤ L) (x y : E) :
    F x - F y = ∫ t in Ioc (0 : ℝ) 1, π / 2 * fderiv ℝ F
      (rotate (Real.sin (π / 2 * t)) (Real.cos (π / 2 * t)) (x, y)).1
      (rotate (Real.sin (π / 2 * t)) (Real.cos (π / 2 * t)) (x, y)).2 := by
  set g : ℝ → ℝ := fun t => π / 2 * fderiv ℝ F
      (rotate (Real.sin (π / 2 * t)) (Real.cos (π / 2 * t)) (x, y)).1
      (rotate (Real.sin (π / 2 * t)) (Real.cos (π / 2 * t)) (x, y)).2 with hg
  have hd : ∀ t, HasDerivAt (fun t => F (Real.sin (π / 2 * t) • x + Real.cos (π / 2 * t) • y))
      (g t) t := fun t => by
    refine ((hF _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_interpolation x y t)).congr_deriv ?_
    simp [hg, rotate, map_smul]
  have hmeas : Measurable g := by
    have hc : Continuous fun t : ℝ =>
        rotate (Real.sin (π / 2 * t)) (Real.cos (π / 2 * t)) (x, y) := by
      unfold rotate; fun_prop
    exact (measurable_fderiv_apply F (hc.fst.measurable) (hc.snd.measurable)).const_mul _
  have hint : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.of_bound hmeas.aestronglyMeasurable (π / 2 * (L * (‖x‖ + ‖y‖)))
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, hg, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_fderiv_rotate_le hL (Real.abs_sin_le_one _)
      (Real.abs_cos_le_one _) (x, y)) (by positivity)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint
  rw [intervalIntegral.integral_of_le zero_le_one] at this
  rw [this]
  simp

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Maurey–Pisier inequality** (symmetrised form). If `F : E → ℝ` is differentiable with
`‖DF‖ ≤ L` and `X`, `Y` are independent standard Gaussian vectors in `E`, then
`E exp(r (F(X) − F(Y))) ≤ exp(π² r² L² / 8)` for every real `r`. -/
theorem lintegral_exp_mul_sub_prod_le [FiniteDimensional ℝ E] [BorelSpace E]
    (hF : Differentiable ℝ F) (hL : ∀ x, ‖fderiv ℝ F x‖ ≤ L) (r : ℝ) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (r * (F p.1 - F p.2))) ∂((stdGaussian E).prod (stdGaussian E))
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * L ^ 2 / 8)) := by
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hν
  set μ2 := (stdGaussian E).prod (stdGaussian E)
  set R : ℝ → E × E → E × E := fun t => rotate (Real.sin (π / 2 * t)) (Real.cos (π / 2 * t))
    with hRdef
  set H : E × E → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (r * (π / 2) * fderiv ℝ F p.1 p.2))
    with hHdef
  have hL0 := nonneg_of_norm_fderiv_le hL
  have hH : Measurable H :=
    ((measurable_fderiv_apply F measurable_fst measurable_snd).const_mul _).exp.ennreal_ofReal
  have hR : ∀ t, MeasurePreserving (R t) μ2 μ2 := fun t =>
    measurePreserving_rotate (Real.sin_sq_add_cos_sq _)
  have h1 : ∀ p : E × E, ENNReal.ofReal (Real.exp (r * (F p.1 - F p.2))) ≤
      ∫⁻ t, H (R t p) ∂ν := by
    intro p
    rw [sub_eq_integral_fderiv_rotate hF hL p.1 p.2, ← integral_const_mul]
    have hc : Continuous fun t : ℝ => R t (p.1, p.2) := by
      simp only [hRdef]; unfold rotate; fun_prop
    have hmeas : Measurable fun t : ℝ => r * (π / 2 * fderiv ℝ F (R t (p.1, p.2)).1
        (R t (p.1, p.2)).2) :=
      ((measurable_fderiv_apply F hc.fst.measurable hc.snd.measurable).const_mul _).const_mul _
    have hint : Integrable (fun t : ℝ => r * (π / 2 * fderiv ℝ F (R t (p.1, p.2)).1
        (R t (p.1, p.2)).2)) ν := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable
        (|r| * (π / 2 * (L * (‖p.1‖ + ‖p.2‖)))) (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_fderiv_rotate_le hL
        (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) _) (by positivity)) (abs_nonneg _)
    refine (ofReal_exp_integral_le_lintegral hint).trans (le_of_eq ?_)
    refine lintegral_congr fun t => ?_
    simp only [hHdef]
    congr 2
    ring
  have hjoint : Measurable fun q : (E × E) × ℝ => H (R q.2 q.1) :=
    hH.comp continuous_rotate_interpolation.measurable
  calc ∫⁻ p, ENNReal.ofReal (Real.exp (r * (F p.1 - F p.2))) ∂μ2
      ≤ ∫⁻ p, ∫⁻ t, H (R t p) ∂ν ∂μ2 := lintegral_mono h1
    _ = ∫⁻ t, ∫⁻ p, H (R t p) ∂μ2 ∂ν := lintegral_lintegral_swap hjoint.aemeasurable
    _ = ∫⁻ _t, ∫⁻ p, H p ∂μ2 ∂ν := lintegral_congr fun t => (hR t).lintegral_comp hH
    _ = ∫⁻ p, H p ∂μ2 := by simp
    _ = ∫⁻ x, ∫⁻ y, H (x, y) ∂stdGaussian E ∂stdGaussian E := lintegral_prod _ hH.aemeasurable
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp ((r * (π / 2)) ^ 2 * ‖fderiv ℝ F x‖ ^ 2 / 2))
          ∂stdGaussian E :=
        lintegral_congr fun x => lintegral_exp_dual_stdGaussian (fderiv ℝ F x) (r * (π / 2))
    _ ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * L ^ 2 / 8)) ∂stdGaussian E := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have : ‖fderiv ℝ F x‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hL x) 2
        have h0 : 0 ≤ (r * (π / 2)) ^ 2 := sq_nonneg _
        calc (r * (π / 2)) ^ 2 * ‖fderiv ℝ F x‖ ^ 2 / 2 ≤ (r * (π / 2)) ^ 2 * L ^ 2 / 2 := by
              gcongr
          _ = π ^ 2 * r ^ 2 * L ^ 2 / 8 := by ring
    _ = _ := by simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A bounded derivative gives the growth bound `|F x| ≤ |F 0| + L ‖x‖`. -/
lemma abs_le_of_norm_fderiv_le (hF : Differentiable ℝ F) (hL : ∀ x, ‖fderiv ℝ F x‖ ≤ L)
    (x : E) : |F x| ≤ |F 0| + L * ‖x‖ := by
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hF z)
    (fun z _ => hL z) (mem_univ 0) (mem_univ x)
  rw [Real.norm_eq_abs, sub_zero] at this
  have h2 := abs_sub_abs_le_abs_sub (F x) (F 0)
  linarith

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma integrable_of_norm_fderiv_le [FiniteDimensional ℝ E] [BorelSpace E]
    (hF : Differentiable ℝ F) (hL : ∀ x, ‖fderiv ℝ F x‖ ≤ L) :
    Integrable F (stdGaussian E) :=
  Integrable.mono' ((integrable_const |F 0|).add (integrable_norm_stdGaussian.const_mul L))
    hF.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact abs_le_of_norm_fderiv_le hF hL x)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Gaussian concentration for functions with bounded gradient (Maurey–Pisier).** If
`F : E → ℝ` is differentiable with `‖DF‖ ≤ L` and `X ~ N(0, I_E)`, then for every real `r`,
`E exp(r (F(X) − E F(X))) ≤ exp(π² r² L² / 8)`.

This is the moment generating function bound behind vdV&W (2023), Lemma A.2.2, second
inequality (p. 604), with the library's constant `π²/8` in place of the book's `1/2` (the book
proves its sharp form with the Ornstein–Uhlenbeck semigroup; the interpolation argument used here
is that of Maurey and Pisier). The sharp form is
`GaussianConcentrationSharp.integral_exp_mul_sub_integral_le_of_abs_le` (bounded `F`) and
`GaussianConcentrationSharp.lintegral_exp_mul_sub_integral_le_of_lipschitzWith_sharp`. -/
theorem lintegral_exp_mul_sub_integral_le [FiniteDimensional ℝ E] [BorelSpace E]
    (hF : Differentiable ℝ F) (hL : ∀ x, ‖fderiv ℝ F x‖ ≤ L) (r : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (r * (F x - ∫ y, F y ∂stdGaussian E))) ∂stdGaussian E
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * L ^ 2 / 8)) := by
  have hFi := integrable_of_norm_fderiv_le hF hL
  have hmeas : Measurable fun p : E × E => ENNReal.ofReal (Real.exp (r * (F p.1 - F p.2))) := by
    have := hF.continuous; fun_prop
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (r * (F x - ∫ y, F y ∂stdGaussian E))) ∂stdGaussian E
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (r * (F x - F y))) ∂stdGaussian E
          ∂stdGaussian E := by
        refine lintegral_mono fun x => ?_
        have e : r * (F x - ∫ y, F y ∂stdGaussian E) = ∫ y, r * (F x - F y) ∂stdGaussian E := by
          rw [integral_const_mul, integral_sub (integrable_const _) hFi, integral_const]
          simp
        rw [e]
        exact ofReal_exp_integral_le_lintegral (((integrable_const _).sub hFi).const_mul r)
    _ = ∫⁻ p, ENNReal.ofReal (Real.exp (r * (F p.1 - F p.2)))
          ∂((stdGaussian E).prod (stdGaussian E)) := (lintegral_prod _ hmeas.aemeasurable).symm
    _ ≤ _ := lintegral_exp_mul_sub_prod_le hF hL r

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The Bochner-integral form of `lintegral_exp_mul_sub_integral_le`: the variable
`exp(r (F(X) − E F(X)))` is integrable and its mean is at most `exp(π² r² L² / 8)`. -/
theorem integral_exp_mul_sub_integral_le [FiniteDimensional ℝ E] [BorelSpace E]
    (hF : Differentiable ℝ F) (hL : ∀ x, ‖fderiv ℝ F x‖ ≤ L) (r : ℝ) :
    Integrable (fun x => Real.exp (r * (F x - ∫ y, F y ∂stdGaussian E))) (stdGaussian E) ∧
      ∫ x, Real.exp (r * (F x - ∫ y, F y ∂stdGaussian E)) ∂stdGaussian E
        ≤ Real.exp (π ^ 2 * r ^ 2 * L ^ 2 / 8) := by
  have h := lintegral_exp_mul_sub_integral_le hF hL r
  have hm : AEStronglyMeasurable (fun x => Real.exp (r * (F x - ∫ y, F y ∂stdGaussian E)))
      (stdGaussian E) := by
    have := hF.continuous
    exact (by fun_prop : Continuous fun x =>
      Real.exp (r * (F x - ∫ y, F y ∂stdGaussian E))).aestronglyMeasurable
  have hi : Integrable (fun x => Real.exp (r * (F x - ∫ y, F y ∂stdGaussian E)))
      (stdGaussian E) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The Maurey–Pisier bound in Mathlib's form: `F(X) − E F(X)` has a sub-Gaussian moment
generating function with parameter `π² L² / 4`. -/
theorem hasSubgaussianMGF_sub_integral [FiniteDimensional ℝ E] [BorelSpace E]
    (hF : Differentiable ℝ F) (hL : ∀ x, ‖fderiv ℝ F x‖ ≤ L) :
    HasSubgaussianMGF (fun x => F x - ∫ y, F y ∂stdGaussian E)
      ⟨π ^ 2 * L ^ 2 / 4, by positivity⟩ (stdGaussian E) :=
  hasSubgaussianMGF_of_lintegral_exp_le
    (hF.continuous.sub continuous_const).measurable.aemeasurable _ fun t => by
      have h := lintegral_exp_mul_sub_integral_le hF hL t
      convert h using 3
      show π ^ 2 * L ^ 2 / 4 * t ^ 2 / 2 = π ^ 2 * t ^ 2 * L ^ 2 / 8
      ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Upper tail bound** (Gaussian concentration with the Maurey–Pisier constant): for
`F` differentiable with `‖DF‖ ≤ L` and `t ≥ 0`,
`P(F(X) − E F(X) ≥ t) ≤ exp(−2 t² / (π² L²))`. The book's Lemma A.2.2 (p. 604, second
inequality) has `exp(−t²/(2L²))`; the exponent here is smaller by the factor `4/π²`. -/
theorem measure_le_sub_integral_le [FiniteDimensional ℝ E] [BorelSpace E]
    (hF : Differentiable ℝ F) (hL : ∀ x, ‖fderiv ℝ F x‖ ≤ L) {t : ℝ}
    (ht : 0 ≤ t) :
    stdGaussian E {x | t ≤ F x - ∫ y, F y ∂stdGaussian E}
      ≤ ENNReal.ofReal (Real.exp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))) := by
  have hX : AEMeasurable (fun x => F x - ∫ y, F y ∂stdGaussian E) (stdGaussian E) :=
    (hF.continuous.sub continuous_const).measurable.aemeasurable
  have := measure_le_le_of_lintegral_exp_le hX (K := π ^ 2 * L ^ 2 / 8) (by positivity)
    (fun r _ => by
      have h := lintegral_exp_mul_sub_integral_le hF hL r
      convert h using 3; ring) ht
  convert this using 4
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Two-sided Gaussian concentration** (Maurey–Pisier constant): for `F` differentiable with
`‖DF‖ ≤ L` and `t ≥ 0`, `P(|F(X) − E F(X)| ≥ t) ≤ 2 exp(−2 t² / (π² L²))`.
Compare vdV&W (2023), Lemma A.2.2 (p. 604) applied to `F` and `−F`, which gives
`2 exp(−t²/(2L²))`. -/
theorem measure_le_abs_sub_integral_le [FiniteDimensional ℝ E] [BorelSpace E]
    (hF : Differentiable ℝ F) (hL : ∀ x, ‖fderiv ℝ F x‖ ≤ L) {t : ℝ}
    (ht : 0 ≤ t) :
    stdGaussian E {x | t ≤ |F x - ∫ y, F y ∂stdGaussian E|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))) := by
  have hX : AEMeasurable (fun x => F x - ∫ y, F y ∂stdGaussian E) (stdGaussian E) :=
    (hF.continuous.sub continuous_const).measurable.aemeasurable
  have := measure_le_abs_le_of_lintegral_exp_le hX (K := π ^ 2 * L ^ 2 / 8) (by positivity)
    (fun r => by
      have h := lintegral_exp_mul_sub_integral_le hF hL r
      convert h using 3; ring) ht
  convert this using 4
  ring

/-! ### The maximum of a Gaussian vector -/

section Maximum

open GaussianApprox GaussianComparison

variable {κ : Type*} [Fintype κ] {p : ℕ}

/-- `∫⁻ f d N(0, I)` on `ℝ^κ` equals the same integral on `EuclideanSpace ℝ κ` against
`stdGaussian`. -/
lemma lintegral_gaussPi_eq (f : (κ → ℝ) → ℝ≥0∞) :
    ∫⁻ x, f x ∂gaussPi κ = ∫⁻ z, f (WithLp.ofLp z) ∂stdGaussian (EuclideanSpace ℝ κ) := by
  rw [← map_pi_eq_stdGaussian, ← MeasurableEquiv.coe_toLp, lintegral_map_equiv]
  rfl

lemma integral_gaussPi_eq (f : (κ → ℝ) → ℝ) :
    ∫ x, f x ∂gaussPi κ = ∫ z, f (WithLp.ofLp z) ∂stdGaussian (EuclideanSpace ℝ κ) := by
  rw [← map_pi_eq_stdGaussian, ← MeasurableEquiv.coe_toLp, integral_map_equiv]
  rfl

lemma measure_gaussPi_eq (s : Set (κ → ℝ)) :
    gaussPi κ s = stdGaussian (EuclideanSpace ℝ κ) (WithLp.ofLp ⁻¹' s) := by
  rw [← map_pi_eq_stdGaussian, ← MeasurableEquiv.coe_toLp, MeasurableEquiv.map_apply]
  rfl

/-- Cauchy–Schwarz for a row of `A`: `|(A v)ᵢ| ≤ σ ‖v‖` if `∑ₖ Aᵢₖ² ≤ σ²`. -/
lemma abs_mulVec_ofLp_le (A : Matrix (Fin p) κ ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hA : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2) (v : EuclideanSpace ℝ κ) (i : Fin p) :
    |(A *ᵥ WithLp.ofLp v) i| ≤ σ * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mulVec_apply_eq_sum, mul_pow, EuclideanSpace.real_norm_sq_eq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_right (hA i) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- `A` as a continuous linear map `EuclideanSpace ℝ κ → ℝ^p`. -/
noncomputable def mulVecCLM (A : Matrix (Fin p) κ ℝ) :
    EuclideanSpace ℝ κ →L[ℝ] (Fin p → ℝ) :=
  LinearMap.toContinuousLinearMap
    (A.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (κ → ℝ)).toLinearMap)

lemma mulVecCLM_apply (A : Matrix (Fin p) κ ℝ) (v : EuclideanSpace ℝ κ) :
    mulVecCLM A v = A *ᵥ WithLp.ofLp v := rfl

lemma hasFDerivAt_softMax_mulVec [NeZero p] (A : Matrix (Fin p) κ ℝ) {β : ℝ} (hβ : 0 < β)
    (z : EuclideanSpace ℝ κ) :
    HasFDerivAt (fun z : EuclideanSpace ℝ κ => softMax β (A *ᵥ WithLp.ofLp z))
      ((∑ k, softMaxWeight β (A *ᵥ WithLp.ofLp z) k • coord k).comp (mulVecCLM A)) z :=
  (hasFDerivAt_softMax hβ.ne' _).comp z (mulVecCLM A).hasFDerivAt

lemma norm_fderiv_softMax_mulVec_le [NeZero p] (A : Matrix (Fin p) κ ℝ) {β : ℝ} (hβ : 0 < β)
    {σ : ℝ} (hσ : 0 ≤ σ) (hA : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2) (z : EuclideanSpace ℝ κ) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ κ => softMax β (A *ᵥ WithLp.ofLp z)) z‖ ≤ σ := by
  rw [(hasFDerivAt_softMax_mulVec A hβ z).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hσ fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, mulVecCLM_apply, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |softMaxWeight β (A *ᵥ WithLp.ofLp z) k * (A *ᵥ WithLp.ofLp v) k|
      ≤ ∑ k, softMaxWeight β (A *ᵥ WithLp.ofLp z) k * (σ * ‖v‖) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (softMaxWeight_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_left (abs_mulVec_ofLp_le A hσ hA v k)
          (softMaxWeight_nonneg _ _ _)
    _ = σ * ‖v‖ := by rw [← Finset.sum_mul, sum_softMaxWeight, one_mul]

/-- **Moment generating function of the maximum of a Gaussian vector.** Let `X = Aξ` with
`ξ ~ N(0, I)` on `ℝ^κ` and rows `∑ₖ Aᵢₖ² ≤ σ²` (so `σ ≥ maxᵢ sd(Xᵢ)`). Then
`E exp(r (maxᵢ Xᵢ − E maxᵢ Xᵢ)) ≤ exp(π² r² σ² / 8)` for every real `r`.

`maxᵢ (Aξ)ᵢ` is `σ`-Lipschitz but not differentiable; the proof applies the Maurey–Pisier bound
to the smooth maximum `F_β` (gradient a convex combination of rows of `A`) and lets `β → ∞`.
This replaces the Lipschitz approximation step of vdV&W (2023), proof of Lemma A.2.2 (p. 604). -/
theorem lintegral_exp_mul_vmax_sub_le_of_nonneg [NeZero p] (A : Matrix (Fin p) κ ℝ) {σ : ℝ}
    (hσ : 0 ≤ σ) (hA : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2) (r : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (r * (vmax (A *ᵥ x) - ∫ y, vmax (A *ᵥ y) ∂gaussPi κ)))
        ∂gaussPi κ
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * σ ^ 2 / 8)) := by
  set γ := stdGaussian (EuclideanSpace ℝ κ)
  set V : EuclideanSpace ℝ κ → ℝ := fun z => vmax (A *ᵥ WithLp.ofLp z) with hV
  set c := π ^ 2 * r ^ 2 * σ ^ 2 / 8
  rw [lintegral_gaussPi_eq, integral_gaussPi_eq]
  -- the bound with an error `|r| log p / β`
  have hβ : ∀ β : ℝ, 0 < β →
      ∫⁻ z, ENNReal.ofReal (Real.exp (r * (V z - ∫ y, V y ∂γ))) ∂γ
        ≤ ENNReal.ofReal (Real.exp (|r| * (Real.log p / β) + c)) := by
    intro β hβ
    set G : EuclideanSpace ℝ κ → ℝ := fun z => softMax β (A *ᵥ WithLp.ofLp z) with hG
    set δ := Real.log p / β
    have hδ : 0 ≤ δ := div_nonneg (Real.log_nonneg (by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p))) hβ.le
    have hGd : Differentiable ℝ G := fun z => (hasFDerivAt_softMax_mulVec A hβ z).differentiableAt
    have hGL := norm_fderiv_softMax_mulVec_le A hβ hσ hA
    have hGi : Integrable G γ := integrable_of_norm_fderiv_le hGd hGL
    have h1 : ∀ z, V z ≤ G z := fun z => vmax_le_softMax hβ _
    have h2 : ∀ z, G z ≤ V z + δ := fun z => softMax_le_vmax_add hβ _
    have hVc : Continuous V := continuous_vmax.comp ((continuous_mulVec A).comp
      (PiLp.continuous_ofLp 2 _))
    have hVi : Integrable V γ := by
      refine Integrable.mono' (hGi.abs.add (integrable_const δ)) hVc.aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      show |V z| ≤ |G z| + δ
      have := h1 z; have := h2 z; have := neg_abs_le (G z); have := le_abs_self (G z)
      rw [abs_le]; constructor <;> linarith
    have hE1 : ∫ y, V y ∂γ ≤ ∫ y, G y ∂γ := integral_mono hVi hGi h1
    have hE2 : ∫ y, G y ∂γ ≤ ∫ y, V y ∂γ + δ := by
      have hVδ : Integrable (fun y => V y + δ) γ := hVi.add (integrable_const δ)
      have := integral_mono hGi hVδ h2
      rwa [integral_add hVi (integrable_const δ), integral_const, probReal_univ, one_smul]
        at this
    have hpt : ∀ z, r * (V z - ∫ y, V y ∂γ) ≤ |r| * δ + r * (G z - ∫ y, G y ∂γ) := by
      intro z
      have hd : |(V z - ∫ y, V y ∂γ) - (G z - ∫ y, G y ∂γ)| ≤ δ := by
        rw [abs_le]; constructor <;> linarith [h1 z, h2 z]
      have := abs_mul r ((V z - ∫ y, V y ∂γ) - (G z - ∫ y, G y ∂γ))
      have h3 : r * ((V z - ∫ y, V y ∂γ) - (G z - ∫ y, G y ∂γ)) ≤ |r| * δ :=
        (le_abs_self _).trans (this.le.trans
          (mul_le_mul_of_nonneg_left hd (abs_nonneg r)))
      linarith
    calc ∫⁻ z, ENNReal.ofReal (Real.exp (r * (V z - ∫ y, V y ∂γ))) ∂γ
        ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (|r| * δ)) *
            ENNReal.ofReal (Real.exp (r * (G z - ∫ y, G y ∂γ))) ∂γ := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hpt z))
      _ = ENNReal.ofReal (Real.exp (|r| * δ)) *
            ∫⁻ z, ENNReal.ofReal (Real.exp (r * (G z - ∫ y, G y ∂γ))) ∂γ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (|r| * δ)) * ENNReal.ofReal (Real.exp c) := by
          gcongr
          exact lintegral_exp_mul_sub_integral_le hGd hGL r
      _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  -- let `β → ∞`
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (|r| * (Real.log p /
      ((n : ℝ) + 1)) + c))) atTop (𝓝 (ENNReal.ofReal (Real.exp c))) := by
    have h0 : Tendsto (fun n : ℕ => |r| * (Real.log p / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (|r| * Real.log p)
      simp only [mul_zero] at this
      refine this.congr fun n => ?_
      ring
    have := ((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp
      (h0.add_const c)
    simpa [Function.comp_def] using this
  exact ge_of_tendsto' hlim fun n : ℕ => hβ ((n : ℝ) + 1) (Nat.cast_add_one_pos n)

/-- The moment generating function bound of `lintegral_exp_mul_vmax_sub_le_of_nonneg`, which
depends on `σ` only through `σ²`; no sign condition on `σ`. -/
theorem lintegral_exp_mul_vmax_sub_le [NeZero p] (A : Matrix (Fin p) κ ℝ) {σ : ℝ}
    (hA : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2) (r : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (r * (vmax (A *ᵥ x) - ∫ y, vmax (A *ᵥ y) ∂gaussPi κ)))
        ∂gaussPi κ
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * σ ^ 2 / 8)) := by
  have h := lintegral_exp_mul_vmax_sub_le_of_nonneg A (abs_nonneg σ)
    (fun i => by rw [sq_abs]; exact hA i) r
  rwa [sq_abs] at h

/-- The maximum of a Gaussian vector in Mathlib's form: `maxᵢ (Aξ)ᵢ − E maxᵢ (Aξ)ᵢ` has a
sub-Gaussian moment generating function with parameter `π² σ² / 4`. -/
theorem hasSubgaussianMGF_vmax_sub [NeZero p] (A : Matrix (Fin p) κ ℝ) {σ : ℝ}
    (hA : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2) :
    HasSubgaussianMGF (fun x => vmax (A *ᵥ x) - ∫ y, vmax (A *ᵥ y) ∂gaussPi κ)
      ⟨π ^ 2 * σ ^ 2 / 4, by positivity⟩ (gaussPi κ) :=
  hasSubgaussianMGF_of_lintegral_exp_le
    (X := fun x => vmax (A *ᵥ x) - ∫ y, vmax (A *ᵥ y) ∂gaussPi κ)
    ((continuous_vmax.comp (continuous_mulVec A)).sub continuous_const).measurable.aemeasurable
    _ fun t => by
      have h := lintegral_exp_mul_vmax_sub_le A hA t
      convert h using 3
      show π ^ 2 * σ ^ 2 / 4 * t ^ 2 / 2 = π ^ 2 * t ^ 2 * σ ^ 2 / 8
      ring

/-- **Borell-type concentration of the maximum of a Gaussian vector** (Maurey–Pisier constant):
for `X = Aξ` as in `lintegral_exp_mul_vmax_sub_le` and `t ≥ 0`,
`P(|maxᵢ Xᵢ − E maxᵢ Xᵢ| ≥ t) ≤ 2 exp(−2 t² / (π² σ²))`.

vdV&W (2023), Proposition A.2.1, second inequality (p. 603), finite index set, for `maxᵢ Xᵢ`
in place of `‖X‖ = maxᵢ |Xᵢ|` (for the latter see `measure_le_abs_vmax_abs_sub_le`), with
exponent `2t²/(π²σ²)` in place of the book's `t²/(2σ²)`: equivalently, Borell's inequality
with `σ` replaced by `(π/2) σ`. -/
theorem measure_le_abs_vmax_sub_le [NeZero p] (A : Matrix (Fin p) κ ℝ) {σ : ℝ}
    (hA : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    gaussPi κ {x | t ≤ |vmax (A *ᵥ x) - ∫ y, vmax (A *ᵥ y) ∂gaussPi κ|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * t ^ 2 / (π ^ 2 * σ ^ 2)))) := by
  have hX : AEMeasurable (fun x => vmax (A *ᵥ x) - ∫ y, vmax (A *ᵥ y) ∂gaussPi κ)
      (gaussPi κ) :=
    ((continuous_vmax.comp (continuous_mulVec A)).sub continuous_const).measurable.aemeasurable
  have hK : 0 ≤ π ^ 2 * σ ^ 2 / 8 := by positivity
  have := measure_le_abs_le_of_lintegral_exp_le hX hK (fun r => by
    have h := lintegral_exp_mul_vmax_sub_le A hA r
    convert h using 3; ring) ht
  convert this using 4
  ring

/-- The stacked matrix `(A; −A)`: its Gaussian vector is `(Aξ, −Aξ)`. -/
def stackNeg (A : Matrix (Fin p) κ ℝ) : Matrix (Fin (p + p)) κ ℝ :=
  Matrix.of fun i k => Fin.addCases (fun j => A j k) (fun j => -A j k) i

/-- `maxᵢ ((A; −A) x)ᵢ = maxᵢ |(A x)ᵢ|`. -/
lemma vmax_stackNeg_mulVec [NeZero p] (A : Matrix (Fin p) κ ℝ) (x : κ → ℝ) :
    vmax (stackNeg A *ᵥ x) = vmax fun i => |(A *ᵥ x) i| := by
  have hl : ∀ j, (stackNeg A *ᵥ x) (Fin.castAdd p j) = (A *ᵥ x) j := fun j => by
    simp only [mulVec_apply_eq_sum, stackNeg, Matrix.of_apply, Fin.addCases_left]
  have hr : ∀ j, (stackNeg A *ᵥ x) (Fin.natAdd p j) = -(A *ᵥ x) j := fun j => by
    simp only [mulVec_apply_eq_sum, stackNeg, Matrix.of_apply, Fin.addCases_right, neg_mul,
      Finset.sum_neg_distrib]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    induction i using Fin.addCases with
    | left j => rw [hl]; exact (le_abs_self _).trans (le_vmax (fun i => |(A *ᵥ x) i|) j)
    | right j => rw [hr]; exact (neg_le_abs _).trans (le_vmax (fun i => |(A *ᵥ x) i|) j)
  · refine Finset.sup'_le _ _ fun j _ => abs_le'.2 ⟨?_, ?_⟩
    · rw [← hl]; exact le_vmax _ _
    · rw [← hr]; exact le_vmax _ _

/-- The rows of `(A; −A)` have the row norms of `A`. -/
lemma sum_stackNeg_sq_le (A : Matrix (Fin p) κ ℝ) {σ : ℝ} (hA : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2)
    (i : Fin (p + p)) : ∑ k, stackNeg A i k ^ 2 ≤ σ ^ 2 := by
  induction i using Fin.addCases with
  | left j => simpa only [stackNeg, Matrix.of_apply, Fin.addCases_left] using hA j
  | right j => simpa only [stackNeg, Matrix.of_apply, Fin.addCases_right, neg_sq] using hA j

/-- **Borell-type concentration of `‖X‖ = maxᵢ |Xᵢ|`** (vdV&W (2023), Proposition A.2.1, second
inequality, p. 603, finite index set, Maurey–Pisier constant): for `X = Aξ` with row norms
`∑ₖ Aᵢₖ² ≤ σ²` and `t ≥ 0`, `P(|‖X‖ − E‖X‖| ≥ t) ≤ 2 exp(−2 t² / (π² σ²))`. This is
`measure_le_abs_vmax_sub_le` for the stacked matrix `(A; −A)`. -/
theorem measure_le_abs_vmax_abs_sub_le [NeZero p] (A : Matrix (Fin p) κ ℝ) {σ : ℝ}
    (hA : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    gaussPi κ {x | t ≤ |vmax (fun i => |(A *ᵥ x) i|)
        - ∫ y, vmax (fun i => |(A *ᵥ y) i|) ∂gaussPi κ|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * t ^ 2 / (π ^ 2 * σ ^ 2)))) := by
  have h := measure_le_abs_vmax_sub_le (stackNeg A) (sum_stackNeg_sq_le A hA) ht
  simp_rw [vmax_stackNeg_mulVec] at h
  exact h

/-- Borell's inequality for the maximum of a finite Gaussian vector with a multiplicative
constant `c` on the standard deviation: the form of `GaussianComparison.BorellInequality` with
`σ` replaced by `c σ` in the exponent. `BorellInequalityWith 1` is `BorellInequality`.

It is meant for `0 < c`: the statement depends on `c` only through `c²`, and `c = 0` is a junk
value (by Lean's convention `l² / 0 = 0` the bound becomes the trivial `2`). Larger constants
give weaker statements (`BorellInequalityWith.mono`). -/
def BorellInequalityWith (c : ℝ) : Prop :=
  ∀ (n m : ℕ) (A : Matrix (Fin (n + 1)) (Fin m) ℝ) (σ : ℝ), 0 < σ →
    (∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2) → ∀ l : ℝ, 0 < l →
      (gaussPi (Fin m)).real {x | l ≤ |vmax (A *ᵥ x) - ∫ y, vmax (A *ᵥ y) ∂gaussPi (Fin m)|}
        ≤ 2 * Real.exp (-l ^ 2 / (2 * (c * σ) ^ 2))

lemma borellInequality_iff_borellInequalityWith_one :
    BorellInequality ↔ BorellInequalityWith 1 := by
  simp [BorellInequality, BorellInequalityWith]

/-- **Borell's inequality with the Maurey–Pisier constant** (vdV&W (2023), Proposition A.2.1,
second inequality, p. 603, finite index set, for `maxᵢ Xᵢ`): `BorellInequalityWith (π / 2)`,
i.e. `P(|maxᵢ Xᵢ − E maxᵢ Xᵢ| ≥ l) ≤ 2 exp(−l² / (2 (πσ/2)²))`. The book's constant `c = 1`
(`GaussianComparison.BorellInequality`) is discharged by
`GaussianConcentrationSharp.borellInequality`. -/
theorem borellInequalityWith_pi_div_two : BorellInequalityWith (π / 2) := by
  intro n m A σ hσ hA l hl
  have h := measure_le_abs_vmax_sub_le A hA hl.le
  rw [measureReal_def]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans (le_of_eq ?_)
  congr 2
  field_simp

/-- **Monotonicity in the constant**: `BorellInequalityWith c` implies `BorellInequalityWith c'`
for `0 < c ≤ c'`. -/
theorem BorellInequalityWith.mono {c c' : ℝ} (h : BorellInequalityWith c) (hc : 0 < c)
    (hcc : c ≤ c') : BorellInequalityWith c' := by
  intro n m A σ hσ hA l hl
  refine (h n m A σ hσ hA l hl).trans ?_
  have h1 : 0 < c * σ := mul_pos hc hσ
  have h2 : (c * σ) ^ 2 ≤ (c' * σ) ^ 2 :=
    pow_le_pow_left₀ h1.le (mul_le_mul_of_nonneg_right hcc hσ.le) 2
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg l) (by positivity) (by linarith)

/-- The book's Borell inequality (`c = 1`) implies the form proved here (`c = π/2`); the latter
holds unconditionally (`borellInequalityWith_pi_div_two`), and the hypothesis is now discharged
(`GaussianConcentrationSharp.borellInequality`). -/
theorem borellInequalityWith_pi_div_two_of_borellInequality (h : BorellInequality) :
    BorellInequalityWith (π / 2) :=
  (borellInequality_iff_borellInequalityWith_one.1 h).mono one_pos
    (by linarith [Real.pi_gt_three])

end Maximum

/-! ### Non-vacuity checks -/

section Examples

open GaussianApprox GaussianComparison

/-- The general theorem applies to `F = id` on `ℝ` (`L = 1`). -/
example (r : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (r * (x - ∫ y, y ∂stdGaussian ℝ))) ∂stdGaussian ℝ
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * 1 ^ 2 / 8)) :=
  lintegral_exp_mul_sub_integral_le (F := fun x : ℝ => x) (L := 1) differentiable_id
    (fun x => by rw [fderiv_fun_id]; exact ContinuousLinearMap.norm_id_le) r

/-- A Borell-type bound for the maximum of three i.i.d. standard normals. -/
example : (gaussPi (Fin 3)).real
    {x | 1 ≤ |vmax ((1 : Matrix (Fin (2 + 1)) (Fin 3) ℝ) *ᵥ x)
      - ∫ y, vmax ((1 : Matrix (Fin (2 + 1)) (Fin 3) ℝ) *ᵥ y) ∂gaussPi (Fin 3)|}
    ≤ 2 * Real.exp (-1 ^ 2 / (2 * (π / 2 * 1) ^ 2)) :=
  borellInequalityWith_pi_div_two 2 3 1 1 one_pos (sum_one_apply_sq_le 3) 1 one_pos

end Examples

end GaussianConcentration
end EmpiricalProcess
