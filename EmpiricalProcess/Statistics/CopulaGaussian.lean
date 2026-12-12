/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.BobkovInequality

/-!
# The bivariate normal copula (Problem 3.10.15)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10,
Problem 3.10.15 (p. 547): the copula of the bivariate normal distribution function on `ℝ²` with
mean `0`, variances `1` and correlation `ρ` satisfies the condition of Lemma 3.10.30 (p. 535: the
partial derivatives `Ċ₁` and `Ċ₂` exist and are continuous on `(0, 1) × [0, 1]` and
`[0, 1] × (0, 1)`), but is not continuously differentiable on the full unit square.

## Setting and notation

`Φ = cdf N(0, 1)`, `φ` its density, `Φ⁻¹ = stdGaussianQuantile` its inverse on `(0, 1)`. For
`|ρ| < 1` and `σ = √(1 − ρ²)`, the bivariate normal density is
`φ₂(z, w) = (2π σ)⁻¹ exp(−(z² − 2ρ z w + w²)/(2σ²))` (`bivNormalDensity`) and the distribution
function is `H(x, y) = ∫_{(−∞, x] × (−∞, y]} φ₂` (`bivNormalCdf`). Its marginals are `Φ`, so its
copula is `C(u, v) = H(Φ⁻¹(u), Φ⁻¹(v))` on `(0, 1)²`, extended to `[0, 1]²` by the boundary values
of a copula (`normalCopula`).

## Main declarations

* `bivNormalDensity_eq_mul`: `φ₂(z, w) = φ(z) · φ_{ρz, σ²}(w)` (completing the square), which
  gives `bivNormalCdf_eq_integral`: `H(x, y) = ∫_{(−∞, x]} φ(z) Φ((y − ρz)/σ) dz`, and
  `bivNormalCdf_comm`: `H(x, y) = H(y, x)`.
* `hasDerivAt_bivNormalCdf_fst`: `∂H/∂x (x, y) = φ(x) Φ((y − ρx)/σ)`.
* `normalCopula_cdf`, `eq_normalCopula_of_cdf`: `H(x, y) = C(Φ(x), Φ(y))`, and `C` is the only
  function on `(0, 1)²` with this property.
* **Problem 3.10.15, the condition of Lemma 3.10.30**: `hasDerivAt_normalCopula_fst` and
  `hasDerivAt_normalCopula_snd` (for `u ∈ (0, 1)`, `v ∈ [0, 1]`,
  `∂C/∂u (u, v) = Ċ₁(u, v) = Φ((Φ⁻¹(v) − ρ Φ⁻¹(u))/σ)`, with `Ċ₁(u, 0) = 0`, `Ċ₁(u, 1) = 1`;
  `Ċ₂(u, v) = Ċ₁(v, u)`), `continuousOn_normalPartial` and `continuousOn_normalPartial_swap`
  (continuity on `(0, 1) × [0, 1]` and `[0, 1] × (0, 1)`).
* **Problem 3.10.15, not `C¹`**: `not_exists_continuousOn_normalPartial` (for `ρ ≠ 0`, `Ċ₁` has no
  continuous extension to `[0, 1]²`; the obstruction is at the corner `(0, 0)` for `ρ > 0` and
  `(0, 1)` for `ρ < 0`).
* **Book error (degenerate case)**: for `ρ = 0` the copula is `C(u, v) = uv`, which is
  continuously differentiable on `[0, 1]²`: `normalPartial_zero` (`Ċ₁(u, v) = v`). The second
  claim of the problem needs `ρ ≠ 0`.

## Deviations

* `|ρ| < 1` is assumed throughout (for `|ρ| = 1` the bivariate normal law has no density and the
  copula is `min(u, v)` or `max(u + v − 1, 0)`, whose partial derivatives do not exist on the
  diagonal or antidiagonal; this case is not formalized).
* The bivariate normal distribution is given by its density; that it is the law of
  `(Z₁, ρ Z₁ + σ Z₂)` for independent standard normal `Z₁`, `Z₂` is the factorization
  `bivNormalDensity_eq_mul` and is not stated as a separate theorem.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Real GaussianIsoperimetry
open scoped ENNReal NNReal

/-- `Φ`, the distribution function of `N(0, 1)`. -/
local notation "Φ" => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)

/-- `φ`, the density of `N(0, 1)`. -/
local notation "φ" => ProbabilityTheory.gaussianPDFReal 0 1

section NormalCopula

variable {ρ : ℝ}

/-- **The bivariate normal density** with means `0`, variances `1` and correlation `ρ`:
`φ₂(z, w) = (2π √(1 − ρ²))⁻¹ exp(−(z² − 2ρ z w + w²)/(2(1 − ρ²)))`. -/
noncomputable def bivNormalDensity (ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 * π * √(1 - ρ ^ 2))⁻¹ *
    rexp (-(p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2)))

/-- **The bivariate normal distribution function** `H(x, y) = ∫_{(−∞, x] × (−∞, y]} φ₂`. -/
noncomputable def bivNormalCdf (ρ x y : ℝ) : ℝ :=
  ∫ p in Iic x ×ˢ Iic y, bivNormalDensity ρ p

theorem bivNormalDensity_swap (p : ℝ × ℝ) : bivNormalDensity ρ p.swap = bivNormalDensity ρ p := by
  simp only [bivNormalDensity, Prod.fst_swap, Prod.snd_swap]
  ring_nf

theorem continuous_bivNormalDensity : Continuous (bivNormalDensity ρ) := by
  unfold bivNormalDensity
  fun_prop

/-- The conditional variance `σ² = 1 − ρ²` of the bivariate normal law as an element of `ℝ≥0`. -/
noncomputable def bivNormalCondVar (ρ : ℝ) : ℝ≥0 := (1 - ρ ^ 2).toNNReal

private theorem one_sub_sq_pos (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  have : ρ ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  linarith

/-- **Completing the square**: `φ₂(z, w) = φ(z) φ_{ρz, 1−ρ²}(w)`. -/
theorem bivNormalDensity_eq_mul (hρ : |ρ| < 1) (z w : ℝ) :
    bivNormalDensity ρ (z, w) = φ z * gaussianPDFReal (ρ * z) (bivNormalCondVar ρ) w := by
  have hv := one_sub_sq_pos hρ
  have hc : ((bivNormalCondVar ρ : ℝ≥0) : ℝ) = 1 - ρ ^ 2 := Real.coe_toNNReal _ hv.le
  simp only [bivNormalDensity, gaussianPDFReal_def, hc, NNReal.coe_one, mul_one, sub_zero]
  have h1 : √(2 * π * (1 - ρ ^ 2)) = √(2 * π) * √(1 - ρ ^ 2) :=
    Real.sqrt_mul (by positivity) _
  have h2 : (2 * π * √(1 - ρ ^ 2))⁻¹ = (√(2 * π))⁻¹ * (√(2 * π * (1 - ρ ^ 2)))⁻¹ := by
    rw [h1, ← mul_inv, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
  rw [h2, mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- The distribution function of `N(m, 1 − ρ²)`: `Φ((y − m)/σ)`. -/
theorem gaussianReal_condVar_real_Iic (hρ : |ρ| < 1) (m y : ℝ) :
    (gaussianReal m (bivNormalCondVar ρ)).real (Iic y) = Φ ((y - m) / √(1 - ρ ^ 2)) := by
  have hv := one_sub_sq_pos hρ
  set σ := √(1 - ρ ^ 2) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hv
  have hmap :
      gaussianReal m (bivNormalCondVar ρ) = (gaussianReal 0 1).map (fun t => σ * t + m) := by
    rw [show (fun t => σ * t + m) = (fun x => x + m) ∘ (fun x => σ * x) from rfl,
      ← Measure.map_map (measurable_add_const m) (measurable_const_mul σ),
      gaussianReal_map_const_mul, gaussianReal_map_add_const, mul_zero, zero_add, mul_one]
    congr 1
    ext
    simp only [NNReal.coe_mk, bivNormalCondVar, hσ, Real.sq_sqrt hv.le, Real.coe_toNNReal _ hv.le]
  have hpre : (fun t => σ * t + m) ⁻¹' Iic y = Iic ((y - m) / σ) := by
    ext t
    simp only [mem_preimage, mem_Iic]
    rw [le_div_iff₀ hσ0]
    constructor <;> intro h <;> linarith
  rw [hmap, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, hpre,
    ← measureReal_def, ← cdf_eq_real]

theorem integrable_bivNormalDensity (hρ : |ρ| < 1) :
    Integrable (bivNormalDensity ρ) (volume.prod volume) := by
  have hv0 : bivNormalCondVar ρ ≠ 0 := by
    have := one_sub_sq_pos hρ
    simp only [bivNormalCondVar, ne_eq, Real.toNNReal_eq_zero, not_le]
    exact this
  refine (integrable_prod_iff continuous_bivNormalDensity.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · refine Eventually.of_forall fun z => ?_
    simp_rw [bivNormalDensity_eq_mul hρ]
    exact (integrable_gaussianPDFReal _ _).const_mul _
  · have : (fun z => ∫ w, ‖bivNormalDensity ρ (z, w)‖) = φ := by
      ext z
      simp_rw [bivNormalDensity_eq_mul hρ, norm_mul, Real.norm_of_nonneg
        (gaussianPDFReal_nonneg _ _ _)]
      rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv0, mul_one]
    rw [this]
    exact integrable_gaussianPDFReal 0 1

/-- **Conditioning on the first coordinate**:
`H(x, y) = ∫_{(−∞, x]} φ(z) Φ((y − ρz)/σ) dz`. -/
theorem bivNormalCdf_eq_integral (hρ : |ρ| < 1) (x y : ℝ) :
    bivNormalCdf ρ x y = ∫ z in Iic x, φ z * Φ ((y - ρ * z) / √(1 - ρ ^ 2)) := by
  have hv0 : bivNormalCondVar ρ ≠ 0 := by
    have := one_sub_sq_pos hρ
    simp only [bivNormalCondVar, ne_eq, Real.toNNReal_eq_zero, not_le]
    exact this
  rw [bivNormalCdf, Measure.volume_eq_prod,
    setIntegral_prod _ (integrable_bivNormalDensity hρ).integrableOn]
  refine setIntegral_congr_fun measurableSet_Iic fun z _ => ?_
  simp_rw [bivNormalDensity_eq_mul hρ]
  rw [integral_const_mul, ← gaussianReal_condVar_real_Iic hρ, measureReal_def,
    gaussianReal_apply_eq_integral _ hv0, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun w _ => gaussianPDFReal_nonneg _ _ _)]

/-- **Symmetry** `H(x, y) = H(y, x)` (the density is symmetric). -/
theorem bivNormalCdf_comm (x y : ℝ) : bivNormalCdf ρ x y = bivNormalCdf ρ y x := by
  simp only [bivNormalCdf]
  rw [← integral_indicator (measurableSet_Iic.prod measurableSet_Iic),
    ← integral_indicator (measurableSet_Iic.prod measurableSet_Iic), Measure.volume_eq_prod,
    ← integral_prod_swap]
  congr 1
  ext p
  by_cases h : p ∈ Iic y ×ˢ Iic x
  · have h' : p.swap ∈ Iic x ×ˢ Iic y := ⟨h.2, h.1⟩
    rw [indicator_of_mem h', indicator_of_mem h, bivNormalDensity_swap]
  · have h' : p.swap ∉ Iic x ×ˢ Iic y := fun h' => h ⟨h'.2, h'.1⟩
    rw [indicator_of_notMem h', indicator_of_notMem h]

private theorem continuous_condIntegrand (y : ℝ) :
    Continuous fun z => φ z * Φ ((y - ρ * z) / √(1 - ρ ^ 2)) :=
  continuous_gaussianPDFReal_zero_one.mul
    (continuous_cdf_stdGaussian.comp (by fun_prop))

private theorem integrable_condIntegrand (y : ℝ) :
    Integrable fun z => φ z * Φ ((y - ρ * z) / √(1 - ρ ^ 2)) := by
  refine (integrable_gaussianPDFReal 0 1).mono (continuous_condIntegrand y).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _),
    Real.norm_of_nonneg (cdf_nonneg _ _)]
  exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) (cdf_le_one _ _)

/-- **The partial derivative of `H` in `x`**: `∂H/∂x (x, y) = φ(x) Φ((y − ρx)/σ)`. -/
theorem hasDerivAt_bivNormalCdf_fst (hρ : |ρ| < 1) (x y : ℝ) :
    HasDerivAt (fun x => bivNormalCdf ρ x y) (φ x * Φ ((y - ρ * x) / √(1 - ρ ^ 2))) x := by
  set f := fun z => φ z * Φ ((y - ρ * z) / √(1 - ρ ^ 2))
  have hfun : (fun x => bivNormalCdf ρ x y) =
      fun x => (∫ z in Iic 0, f z) + ∫ z in (0 : ℝ)..x, f z := by
    ext x
    rw [bivNormalCdf_eq_integral hρ, ← intervalIntegral.integral_Iic_sub_Iic
      (integrable_condIntegrand y).integrableOn (integrable_condIntegrand y).integrableOn]
    ring
  rw [hfun]
  exact ((continuous_condIntegrand y).integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _

/-- **The bivariate normal copula** `C(u, v) = H(Φ⁻¹(u), Φ⁻¹(v))` on `(0, 1)²`, with the boundary
values of a copula (`C = 0` if `u ≤ 0` or `v ≤ 0`, `C(u, v) = v ∧ 1` for `u ≥ 1`, `C(u, v) = u`
for `v ≥ 1`). -/
noncomputable def normalCopula (ρ : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.1 ≤ 0 ∨ z.2 ≤ 0 then 0 else if 1 ≤ z.1 then min z.2 1 else if 1 ≤ z.2 then z.1
  else bivNormalCdf ρ (stdGaussianQuantile z.1) (stdGaussianQuantile z.2)

/-- **The first partial derivative of the normal copula**:
`Ċ₁(u, v) = Φ((Φ⁻¹(v) − ρ Φ⁻¹(u))/σ)` for `v ∈ (0, 1)`, `Ċ₁(u, v) = 0` for `v ≤ 0` and
`Ċ₁(u, v) = 1` for `v ≥ 1`. -/
noncomputable def normalPartial (ρ : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.2 ≤ 0 then 0 else if 1 ≤ z.2 then 1
  else Φ ((stdGaussianQuantile z.2 - ρ * stdGaussianQuantile z.1) / √(1 - ρ ^ 2))

theorem normalCopula_of_mem {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    normalCopula ρ (u, v) = bivNormalCdf ρ (stdGaussianQuantile u) (stdGaussianQuantile v) := by
  simp [normalCopula, not_le.2 hu.1, not_le.2 hu.2, not_le.2 hv.1, not_le.2 hv.2]

/-- **`C` is the copula of `H`**: `H(x, y) = C(Φ(x), Φ(y))`. -/
theorem normalCopula_cdf (x y : ℝ) : bivNormalCdf ρ x y = normalCopula ρ (Φ x, Φ y) := by
  rw [normalCopula_of_mem ⟨cdf_stdGaussian_pos x, cdf_stdGaussian_lt_one x⟩
    ⟨cdf_stdGaussian_pos y, cdf_stdGaussian_lt_one y⟩, stdGaussianQuantile_cdf,
    stdGaussianQuantile_cdf]

/-- **Uniqueness of the copula**: every `C'` with `H(x, y) = C'(Φ(x), Φ(y))` agrees with `C` on
`(0, 1)²`. -/
theorem eq_normalCopula_of_cdf {C' : ℝ × ℝ → ℝ} (h : ∀ x y, bivNormalCdf ρ x y = C' (Φ x, Φ y))
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    C' (u, v) = normalCopula ρ (u, v) := by
  rw [← cdf_stdGaussianQuantile hu.1 hu.2, ← cdf_stdGaussianQuantile hv.1 hv.2, ← h,
    normalCopula_cdf]

theorem normalCopula_comm (u v : ℝ) : normalCopula ρ (u, v) = normalCopula ρ (v, u) := by
  simp only [normalCopula]
  by_cases hu0 : u ≤ 0
  · simp [hu0]
  by_cases hv0 : v ≤ 0
  · simp [hv0]
  simp only [hu0, hv0, or_self, ↓reduceIte]
  by_cases hu1 : 1 ≤ u
  · by_cases hv1 : 1 ≤ v
    · simp [hu1, hv1]
    · simp only [hu1, hv1, ↓reduceIte]
      exact min_eq_left (not_le.1 hv1).le
  · by_cases hv1 : 1 ≤ v
    · simp only [hu1, hv1, ↓reduceIte]
      exact (min_eq_left (not_le.1 hu1).le).symm
    · simp only [hu1, hv1, ↓reduceIte]
      exact bivNormalCdf_comm _ _

/-- **Problem 3.10.15, existence of `Ċ₁`** (p. 547): for `u ∈ (0, 1)` and every `v`,
`∂C/∂u (u, v) = Ċ₁(u, v)`. -/
theorem hasDerivAt_normalCopula_fst (hρ : |ρ| < 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (w : ℝ) :
    HasDerivAt (fun s => normalCopula ρ (s, w)) (normalPartial ρ (s, w)) s := by
  by_cases hw0 : w ≤ 0
  · have h : (fun s => normalCopula ρ (s, w)) = fun _ => 0 := by
      ext s; simp [normalCopula, hw0]
    rw [h]
    simp only [normalPartial, hw0, ↓reduceIte]
    exact hasDerivAt_const _ _
  by_cases hw1 : 1 ≤ w
  · have h : (fun s => normalCopula ρ (s, w)) =ᶠ[𝓝 s] fun s => s := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      simp [normalCopula, not_le.2 ht.1, not_le.2 ht.2, hw0, hw1]
    simp only [normalPartial, hw0, hw1, ↓reduceIte]
    exact (hasDerivAt_id s).congr_of_eventuallyEq h
  have hw : w ∈ Ioo (0 : ℝ) 1 := ⟨not_le.1 hw0, not_le.1 hw1⟩
  have h : (fun s => normalCopula ρ (s, w)) =ᶠ[𝓝 s]
      fun s => bivNormalCdf ρ (stdGaussianQuantile s) (stdGaussianQuantile w) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact normalCopula_of_mem ht hw
  have hd := (hasDerivAt_bivNormalCdf_fst hρ (stdGaussianQuantile s)
    (stdGaussianQuantile w)).comp s (hasDerivAt_stdGaussianQuantile hs.1 hs.2)
  refine (hd.congr_of_eventuallyEq h).congr_deriv ?_
  simp only [normalPartial, hw0, hw1, ↓reduceIte]
  have := (gaussianPDFReal_zero_one_pos (stdGaussianQuantile s)).ne'
  field_simp

/-- **Problem 3.10.15, existence of `Ċ₂`**: by symmetry, `∂C/∂v (u, v) = Ċ₂(u, v) = Ċ₁(v, u)`
for `v ∈ (0, 1)`. -/
theorem hasDerivAt_normalCopula_snd (hρ : |ρ| < 1) (w : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => normalCopula ρ (w, s)) (normalPartial ρ (s, w)) s := by
  have h : (fun s => normalCopula ρ (w, s)) = fun s => normalCopula ρ (s, w) :=
    funext fun s => normalCopula_comm w s
  rw [h]
  exact hasDerivAt_normalCopula_fst hρ hs w

theorem normalPartial_mem_Icc (z : ℝ × ℝ) : normalPartial ρ z ∈ Icc (0 : ℝ) 1 := by
  simp only [normalPartial]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩

theorem abs_normalPartial_le_one (z : ℝ × ℝ) : |normalPartial ρ z| ≤ 1 := by
  have h := normalPartial_mem_Icc (ρ := ρ) z
  rw [abs_of_nonneg h.1]; exact h.2

/-- `Ċ₁` is continuous at every point of `(0, 1) × [0, 1]`. -/
theorem continuousAt_normalPartial (hρ : |ρ| < 1) {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ
    Icc (0 : ℝ) 1) : ContinuousAt (normalPartial ρ) z := by
  obtain ⟨u₀, v₀⟩ := z
  obtain ⟨hu₀, hv₀⟩ := hz
  simp only at hu₀ hv₀
  have hσ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (one_sub_sq_pos hρ)
  set σ := √(1 - ρ ^ 2)
  have hqc := continuousAt_stdGaussianQuantile hu₀.1 hu₀.2
  -- a bound for `Φ⁻¹(u)` near `u₀`
  set K := |stdGaussianQuantile u₀| + 1
  have hK : ∀ᶠ z : ℝ × ℝ in 𝓝 (u₀, v₀), |ρ * stdGaussianQuantile z.1| ≤ |ρ| * K := by
    have h1 : ∀ᶠ u in 𝓝 u₀, |stdGaussianQuantile u - stdGaussianQuantile u₀| < 1 := by
      have := hqc.eventually (Metric.ball_mem_nhds (stdGaussianQuantile u₀) one_pos)
      filter_upwards [this] with u hu
      rwa [Real.dist_eq] at hu
    filter_upwards [continuous_fst.continuousAt.eventually h1] with z hz
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ρ)
    have := abs_sub_abs_le_abs_sub (stdGaussianQuantile z.1) (stdGaussianQuantile u₀)
    simp only [K]; linarith
  rcases hv₀.1.eq_or_lt with h0 | h0
  · -- `v₀ = 0`: the limit is `0`
    subst h0
    have hval : normalPartial ρ (u₀, 0) = 0 := by simp [normalPartial]
    rw [ContinuousAt, hval]
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun z =>
      lt_of_lt_of_le ha (normalPartial_mem_Icc z).1, fun a ha => ?_⟩
    obtain ⟨T, hT⟩ := eventually_atBot.1
      ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually (gt_mem_nhds ha))
    set c := σ * T - |ρ| * K
    have hc : ∀ᶠ z : ℝ × ℝ in 𝓝 (u₀, 0), z.2 < Φ c :=
      continuous_snd.continuousAt.eventually (gt_mem_nhds (cdf_stdGaussian_pos c))
    filter_upwards [hc, hK] with z hzc hzK
    simp only [normalPartial]
    split_ifs with h1 h2
    · exact ha
    · exact absurd (h2.trans_lt (hzc.trans (cdf_stdGaussian_lt_one c))) (lt_irrefl _)
    · have hv : z.2 ∈ Ioo (0 : ℝ) 1 := ⟨not_le.1 h1, not_le.1 h2⟩
      have hq : stdGaussianQuantile z.2 < c := (stdGaussianQuantile_lt_iff hv.1 hv.2 c).2 hzc
      have hle : (stdGaussianQuantile z.2 - ρ * stdGaussianQuantile z.1) / σ ≤ T := by
        rw [div_le_iff₀ hσ]
        have := neg_abs_le (ρ * stdGaussianQuantile z.1)
        simp only [c] at hq
        nlinarith
      exact lt_of_le_of_lt (monotone_cdf _ hle) (hT T le_rfl)
  rcases hv₀.2.lt_or_eq with h1 | h1
  · -- `v₀ ∈ (0, 1)`: the closed form is continuous
    have hv₀' : v₀ ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
    have heq : normalPartial ρ =ᶠ[𝓝 (u₀, v₀)] fun z =>
        Φ ((stdGaussianQuantile z.2 - ρ * stdGaussianQuantile z.1) / σ) := by
      filter_upwards [continuous_snd.continuousAt.eventually (Ioo_mem_nhds h0 h1)] with z hz
      simp [normalPartial, not_le.2 hz.1, not_le.2 hz.2, σ]
    refine ContinuousAt.congr ?_ heq.symm
    refine continuous_cdf_stdGaussian.continuousAt.comp ?_
    refine ContinuousAt.div_const ?_ _
    refine ContinuousAt.sub ?_ (continuousAt_const.mul ?_)
    · exact ContinuousAt.comp (g := stdGaussianQuantile) (f := Prod.snd) (x := (u₀, v₀))
        (continuousAt_stdGaussianQuantile hv₀'.1 hv₀'.2) continuous_snd.continuousAt
    · exact ContinuousAt.comp (g := stdGaussianQuantile) (f := Prod.fst) (x := (u₀, v₀))
        hqc continuous_fst.continuousAt
  · -- `v₀ = 1`: the limit is `1`
    subst h1
    have hval : normalPartial ρ (u₀, 1) = 1 := by simp [normalPartial]
    rw [ContinuousAt, hval]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun z =>
      lt_of_le_of_lt (normalPartial_mem_Icc z).2 ha⟩
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds ha))
    set c := σ * T + |ρ| * K
    have hc : ∀ᶠ z : ℝ × ℝ in 𝓝 (u₀, 1), Φ c < z.2 :=
      continuous_snd.continuousAt.eventually (lt_mem_nhds (cdf_stdGaussian_lt_one c))
    filter_upwards [hc, hK] with z hzc hzK
    simp only [normalPartial]
    split_ifs with h1 h2
    · exact absurd (h1.trans_lt' (lt_trans (cdf_stdGaussian_pos c) hzc)) (lt_irrefl _)
    · exact ha
    · have hv : z.2 ∈ Ioo (0 : ℝ) 1 := ⟨not_le.1 h1, not_le.1 h2⟩
      have hq : c < stdGaussianQuantile z.2 := (lt_stdGaussianQuantile_iff hv.1 hv.2 c).2 hzc
      have hle : T ≤ (stdGaussianQuantile z.2 - ρ * stdGaussianQuantile z.1) / σ := by
        rw [le_div_iff₀ hσ]
        have := le_abs_self (ρ * stdGaussianQuantile z.1)
        simp only [c] at hq
        nlinarith
      exact lt_of_lt_of_le (hT T le_rfl) (monotone_cdf _ hle)

/-- **Problem 3.10.15, continuity of `Ċ₁` on `(0, 1) × [0, 1]`** (p. 547). -/
theorem continuousOn_normalPartial (hρ : |ρ| < 1) :
    ContinuousOn (normalPartial ρ) (Ioo 0 1 ×ˢ Icc 0 1) :=
  fun _ hz => (continuousAt_normalPartial hρ hz).continuousWithinAt

/-- **Problem 3.10.15, continuity of `Ċ₂(u, v) = Ċ₁(v, u)` on `[0, 1] × (0, 1)`** (p. 547). -/
theorem continuousOn_normalPartial_swap (hρ : |ρ| < 1) :
    ContinuousOn (fun z : ℝ × ℝ => normalPartial ρ (z.2, z.1)) (Icc 0 1 ×ˢ Ioo 0 1) :=
  (continuousOn_normalPartial hρ).comp continuous_swap.continuousOn fun _ hz => ⟨hz.2, hz.1⟩

private theorem tendsto_cdf_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => Φ (-(a * t))) atTop (𝓝 0) :=
  (tendsto_cdf_atBot _).comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))

private theorem tendsto_cdf_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => Φ (a * t)) atTop (𝓝 1) :=
  (tendsto_cdf_atTop _).comp (tendsto_id.const_mul_atTop ha)

/-- Along `u = Φ(−t)`, `v = Φ(−ρt/2)`: `Ċ₁(u, v) = Φ(ρ t / (2σ))`. -/
private theorem normalPartial_path (t : ℝ) :
    normalPartial ρ (Φ (-t), Φ (-(ρ / 2 * t))) = Φ ((ρ / (2 * √(1 - ρ ^ 2))) * t) := by
  simp only [normalPartial, not_le.2 (cdf_stdGaussian_pos _),
    not_le.2 (cdf_stdGaussian_lt_one _), ↓reduceIte, stdGaussianQuantile_cdf]
  congr 1
  rcases eq_or_ne (√(1 - ρ ^ 2)) 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- **Problem 3.10.15, the copula is not `C¹` on `[0, 1]²`** (p. 547): for `0 < |ρ| < 1`, `Ċ₁` has
no continuous extension from `(0, 1) × [0, 1]` to `[0, 1]²`. -/
theorem not_exists_continuousOn_normalPartial (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) :
    ¬∃ g : ℝ × ℝ → ℝ, ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1) ∧
      EqOn g (normalPartial ρ) (Ioo 0 1 ×ˢ Icc 0 1) := by
  rintro ⟨g, hg, heq⟩
  have hσ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (one_sub_sq_pos hρ)
  have hpos : ∀ t, Φ (-t) ∈ Ioo (0 : ℝ) 1 := fun t =>
    ⟨cdf_stdGaussian_pos _, cdf_stdGaussian_lt_one _⟩
  -- the limit of `g` along a path into the corner `(0, w)`
  have hlim : ∀ (w : ℝ) (p : ℝ → ℝ), w ∈ Icc (0 : ℝ) 1 → (∀ t, p t ∈ Icc (0 : ℝ) 1) →
      Tendsto p atTop (𝓝 w) →
      Tendsto (fun t => normalPartial ρ (Φ (-t), p t)) atTop (𝓝 (g (0, w))) := by
    intro w p hw hp hpw
    have hpath : Tendsto (fun t => (Φ (-t), p t)) atTop
        (𝓝[Icc 0 1 ×ˢ Icc 0 1] ((0 : ℝ), w)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t =>
        ⟨Ioo_subset_Icc_self (hpos t), hp t⟩⟩
      refine Tendsto.prodMk_nhds ?_ hpw
      simpa using tendsto_cdf_neg_mul_atTop (a := 1) one_pos
    have := (hg _ ⟨⟨le_rfl, zero_le_one⟩, hw⟩).tendsto.comp hpath
    refine this.congr fun t => ?_
    exact heq ⟨hpos t, hp t⟩
  have hmem : ∀ t, Φ (-(ρ / 2 * t)) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  rcases lt_or_gt_of_ne hρ0 with hneg | hpos'
  · -- `ρ < 0`: the corner `(0, 1)`
    have h1 := hlim 1 (fun _ => 1) ⟨zero_le_one, le_rfl⟩ (fun _ => ⟨zero_le_one, le_rfl⟩)
      tendsto_const_nhds
    have h1' : Tendsto (fun t => normalPartial ρ (Φ (-t), 1)) atTop (𝓝 1) := by
      simp [normalPartial]
    have h2 := hlim 1 (fun t => Φ (-(ρ / 2 * t))) ⟨zero_le_one, le_rfl⟩ hmem (by
      have := tendsto_cdf_mul_atTop (a := -(ρ / 2)) (by linarith)
      simpa [neg_mul] using this)
    simp_rw [normalPartial_path] at h2
    have h2' : Tendsto (fun t => Φ ((ρ / (2 * √(1 - ρ ^ 2))) * t)) atTop (𝓝 0) := by
      have := tendsto_cdf_neg_mul_atTop (a := -(ρ / (2 * √(1 - ρ ^ 2))))
        (neg_pos.2 (div_neg_of_neg_of_pos hneg (by positivity)))
      simpa [neg_mul] using this
    have e1 := tendsto_nhds_unique h1 h1'
    have e2 := tendsto_nhds_unique h2 h2'
    rw [e1] at e2
    exact one_ne_zero e2
  · -- `ρ > 0`: the corner `(0, 0)`
    have h1 := hlim 0 (fun _ => 0) ⟨le_rfl, zero_le_one⟩ (fun _ => ⟨le_rfl, zero_le_one⟩)
      tendsto_const_nhds
    have h1' : Tendsto (fun t => normalPartial ρ (Φ (-t), 0)) atTop (𝓝 0) := by
      simp [normalPartial]
    have h2 := hlim 0 (fun t => Φ (-(ρ / 2 * t))) ⟨le_rfl, zero_le_one⟩ hmem
      (tendsto_cdf_neg_mul_atTop (by linarith))
    simp_rw [normalPartial_path] at h2
    have h2' := tendsto_cdf_mul_atTop (a := ρ / (2 * √(1 - ρ ^ 2))) (by positivity)
    have e1 := tendsto_nhds_unique h1 h1'
    have e2 := tendsto_nhds_unique h2 h2'
    rw [e1] at e2
    exact zero_ne_one e2

/-- `∫_{(−∞, x]} φ = Φ(x)`. -/
theorem setIntegral_Iic_gaussianPDFReal (x : ℝ) : ∫ z in Iic x, φ z = Φ x := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun z _ =>
      gaussianPDFReal_nonneg _ _ _)]

/-- **Book error (degenerate case) in Problem 3.10.15**: for `ρ = 0` the copula is the
independence copula `C(u, v) = uv` on `(0, 1)²`, and `Ċ₁(u, v) = v` on `(0, 1) × [0, 1]`, which
extends continuously to `[0, 1]²`; so the claim that the normal copula is not continuously
differentiable on the full square needs `ρ ≠ 0`. -/
theorem normalPartial_zero :
    (∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, normalCopula 0 (u, v) = u * v) ∧
    (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, normalPartial 0 z = z.2) ∧
    ∃ g : ℝ × ℝ → ℝ, ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1) ∧
      EqOn g (normalPartial 0) (Ioo 0 1 ×ˢ Icc 0 1) := by
  have hpart : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, normalPartial 0 z = z.2 := by
    rintro ⟨u, v⟩ ⟨-, hv⟩
    simp only [normalPartial]
    split_ifs with h1 h2
    · exact (le_antisymm h1 hv.1).symm
    · exact (le_antisymm hv.2 h2).symm
    · have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨not_le.1 h1, not_le.1 h2⟩
      simp [cdf_stdGaussianQuantile hv'.1 hv'.2]
  refine ⟨fun u hu v hv => ?_, hpart, Prod.snd, continuous_snd.continuousOn,
    fun z hz => (hpart z hz).symm⟩
  have h0 : |(0 : ℝ)| < 1 := by norm_num
  rw [normalCopula_of_mem hu hv, bivNormalCdf_eq_integral h0]
  simp only [zero_mul, sub_zero, zero_pow two_ne_zero, Real.sqrt_one, div_one]
  rw [integral_mul_const, setIntegral_Iic_gaussianPDFReal, cdf_stdGaussianQuantile hu.1 hu.2,
    cdf_stdGaussianQuantile hv.1 hv.2]

end NormalCopula

end EmpiricalProcess
