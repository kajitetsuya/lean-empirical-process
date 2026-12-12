/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.EllipticalExamples
import EmpiricalProcess.Donsker.LegendrePolynomials
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Anderson–Darling statistic as the Kolmogorov–Smirnov statistic of an elliptical class

van der Vaart and Wellner (2023), §2.13.2, Example 2.13.5 (p. 326). `P` is the uniform law on
`[0, 1]` (Lebesgue measure restricted to `[0, 1]` on `ℝ`), `𝔾ₙ(t) = 𝔾ₙ(1_{(-∞, t]})` is the
uniform empirical process, `pⱼ = √((2j + 1)/2) Pⱼ` are the orthonormalized Legendre polynomials
on `[−1, 1]` and `ellipticalClass f = {∑ᵢ cᵢ fᵢ : ∑ᵢ cᵢ² ≤ 1}`
(`EmpiricalProcess.Donsker.Elliptical`).

## Main results

* `andersonDarlingHilbertBasis`: the functions
  `gⱼ(t) = κⱼ √(t (1 − t)) L̃′_{j+1}(t)`, `κⱼ = √(2j + 3)/√((j + 1)(j + 2))`, form an orthonormal
  basis of `L₂[0, 1]`; up to sign these are the book's
  `2√2 p′ⱼ(2t − 1) √(t (1 − t))/√(j (j + 1))`, `j ≥ 1`. Orthonormality is
  `integral_andersonDarlingBasis_mul` (the book's display on p. 326, via the differential
  equation of Problem 2.13.1); completeness is `andersonDarlingLp_orthogonal_eq_bot`.
* `hasSum_empProc_sq_andersonDarling`: at every sample in `(0, 1)`,
  `∑ⱼ 𝔾ₙ(fⱼ)² = ∫₀¹ 𝔾ₙ(t)²/(t (1 − t)) dt`, with `fⱼ = √2 p_{j+1}(2t − 1)/√((j + 1)(j + 2))`.
* **Example 2.13.5**: `isGreatest_empProc_sq_andersonDarlingClass` (the Anderson–Darling
  statistic equals `‖𝔾ₙ‖²_𝓕` for
  `𝓕 = {∑_{j≥1} cⱼ √2 pⱼ(2t − 1) : ∑_{j≥1} cⱼ² j (j + 1) ≤ 1}`, supremum attained).
* Theorem 2.13.2 (p. 324) applied to the class of Example 2.13.5:
  `isDonsker_andersonDarlingClass` (the class is `P`-Donsker; see the deviation on the class
  below).
* `summable_andersonDarlingFun_sq`: `∑ⱼ fⱼ(x)² < ∞` for every `x`. For `x ∈ (0, 1)` it is
  obtained from the identity with one observation at `x` instead of from pointwise bounds on
  Legendre polynomials; outside `(0, 1)` every `fⱼ(x)` is `0`.

## Deviations from the book

* **Values at `0` and `1`.** The library's Donsker predicate and series representation need
  `∑ⱼ fⱼ(x)² < ∞` at every point. With the book's functions this fails at `x = 0` and `x = 1`
  (`fⱼ(1)² = (2j + 3)/((j + 1)(j + 2))`), so `andersonDarlingFun j` is the book's function on
  `(0, 1)` and `0` elsewhere. This changes each function only on a `P`-null set. The class
  changes too: the library's class only asks the series to converge on `(0, 1)`, while the
  book's also asks convergence at `t = 0` and `t = 1`, which can fail (for coefficients
  `dₖ ~ ε/(√k log k)`, say). So on `(0, 1)` the library's class strictly contains the book's
  class, and the Donsker statement is for this larger class (which implies it for the book's
  class, a subclass). The supremum identity is unaffected: the Cauchy–Schwarz upper bound holds
  for both classes, and finite truncations of the maximizer, which lie in the book's class,
  approach it. Attainment is proved for the library's class.
* **Samples in `(0, 1)`.** The identity is proved for samples in the open interval, which carry
  probability one under `P`. If an observation equals `0` or `1`, `𝔾ₙ(t)²/(t (1 − t))` is not
  integrable near that endpoint and the book's statistic is infinite.
* **Completeness.** The book states that the `gⱼ` form an orthonormal basis without proof. Here
  it is proved: a function orthogonal to all `gⱼ` makes `√(t (1 − t)) u(t)` orthogonal to all
  polynomials (the `L̃′ₘ` span them), hence to all continuous functions (Weierstrass), hence zero
  almost everywhere (du Bois-Reymond's lemma).
* **Indexing and parametrization.** Functions are indexed from `0` (index `j` is the book's
  `j + 1`) and the class is `ellipticalClass` of `bⱼ ψⱼ` with `bⱼ = 1/√((j + 1)(j + 2))` and
  `ψⱼ = √2 p_{j+1}(2t − 1)`, i.e. `cⱼ = dⱼ bⱼ` with `∑ dⱼ² ≤ 1`: the book's class in other
  coordinates. `𝔾ₙ(t)` uses the half-line `(-∞, t]`, which on samples in `[0, 1]` is `[0, t]`.
* Legendre polynomials are handled through the shifted polynomials `L̃ₙ` on `[0, 1]`
  (`EmpiricalProcess.Donsker.LegendrePolynomials`), with `√2 pⱼ(2t − 1) = (−1)ʲ √(2j + 1) L̃ⱼ(t)`.

## Non-vacuity

`isDonsker_andersonDarlingClass` has no hypotheses. The hypothesis of the identity holds for
every sample in `(0, 1)`, in particular with probability one under `P`; with one observation at
`x ∈ (0, 1)` its conclusion gives `summable_andersonDarlingFun_sq`.

## Not formalized

The limit law `∑ⱼ Zⱼ²/(j (j + 1))` of the statistic.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real Polynomial

/-! ### The uniform law on `[0, 1]` and its `L₂` space -/

/-- The uniform law on `[0, 1]` is Lebesgue measure restricted to `(0, 1)`. -/
theorem volume_restrict_Icc_eq_Ioo :
    volume.restrict (Icc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) :=
  (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm

/-- Integrals under the uniform law are interval integrals over `[0, 1]`, also when written over
`(0, 1)`. -/
theorem integral_restrict_Ioo_unit (g : ℝ → ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, g x = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- A measurable function bounded on `[0, 1]` is in `L₂` of the uniform law. -/
theorem memLp_two_of_bound_unitIcc {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume) {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ C) : MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [isFiniteMeasure_restrict]; simp
  refine MemLp.of_bound hg.restrict C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact hC t ht

/-- A function continuous on `[0, 1]` and measurable is in `L₂` of the uniform law. -/
theorem memLp_two_of_continuousOn_unitIcc {g : ℝ → ℝ} (hg : Measurable g)
    (hc : ContinuousOn g (Icc (0 : ℝ) 1)) : MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact memLp_two_of_bound_unitIcc hg.aestronglyMeasurable fun t ht => by
    rw [← Real.norm_eq_abs]; exact hC t ht

/-- The `L₂` inner product of two `toLp` elements is the integral of the product. -/
theorem inner_toLp_eq_integral {μ : Measure ℝ} {f g : ℝ → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ t, f t * g t ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h1 h2
  rw [h1, h2]
  simp [mul_comm]

/-! ### The weighted derivative system -/

/-- The normalizing constant `κⱼ = √(2j + 3)/√((j + 1)(j + 2))` attached to the index `j`, which
corresponds to the book's `j + 1`. -/
noncomputable def andersonDarlingConst (j : ℕ) : ℝ :=
  (√(((j : ℝ) + 1) * ((j : ℝ) + 2)))⁻¹ * √(2 * (j : ℝ) + 3)

/-- `κⱼ > 0`. -/
theorem andersonDarlingConst_pos (j : ℕ) : 0 < andersonDarlingConst j := by
  unfold andersonDarlingConst; positivity

/-- `κⱼ² = (2j + 3)/((j + 1)(j + 2))`. -/
theorem andersonDarlingConst_sq (j : ℕ) :
    andersonDarlingConst j ^ 2 = (2 * (j : ℝ) + 3) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  unfold andersonDarlingConst
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

/-- The functions `gⱼ(t) = κⱼ √(t (1 − t)) L̃′_{j+1}(t)`. Up to sign they are the functions
`2√2 p′ⱼ(2t − 1) √(t(1 − t))/√(j(j + 1))` of Example 2.13.5 (p. 326), indexed from `0`. -/
noncomputable def andersonDarlingBasis (j : ℕ) (t : ℝ) : ℝ :=
  andersonDarlingConst j * √(t * (1 - t)) *
    (derivative (realShiftedLegendre (j + 1))).eval t

/-- The `gⱼ` are continuous on `ℝ`. -/
theorem continuous_andersonDarlingBasis (j : ℕ) : Continuous (andersonDarlingBasis j) := by
  unfold andersonDarlingBasis
  have := (derivative (realShiftedLegendre (j + 1))).continuous
  fun_prop

/-- The `gⱼ` are in `L₂[0, 1]`. -/
theorem memLp_andersonDarlingBasis (j : ℕ) :
    MemLp (andersonDarlingBasis j) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  memLp_two_of_continuousOn_unitIcc (continuous_andersonDarlingBasis j).measurable
    (continuous_andersonDarlingBasis j).continuousOn

/-- `∫₀¹ gᵢ gⱼ = δᵢⱼ`. -/
theorem integral_andersonDarlingBasis_mul (i j : ℕ) :
    ∫ t, andersonDarlingBasis i t * andersonDarlingBasis j t ∂(volume.restrict (Icc (0 : ℝ) 1))
      = if i = j then 1 else 0 := by
  rw [integral_restrict_unitIcc]
  have e : ∀ t ∈ uIcc (0 : ℝ) 1, andersonDarlingBasis i t * andersonDarlingBasis j t =
      andersonDarlingConst i * andersonDarlingConst j *
        (t * (1 - t) * (derivative (realShiftedLegendre (i + 1))).eval t *
          (derivative (realShiftedLegendre (j + 1))).eval t) := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    unfold andersonDarlingBasis
    have := Real.mul_self_sqrt h0
    linear_combination andersonDarlingConst i * andersonDarlingConst j *
      (derivative (realShiftedLegendre (i + 1))).eval t *
        (derivative (realShiftedLegendre (j + 1))).eval t * this
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
    integral_X_mul_one_sub_X_mul_derivative_shiftedLegendre]
  simp only [add_left_inj]
  split_ifs with h
  · subst h
    have h2 := andersonDarlingConst_sq i
    rw [← sq, h2]
    push_cast
    field_simp
    ring
  · rw [mul_zero]

/-- The `gⱼ` as elements of `L₂[0, 1]`. -/
noncomputable def andersonDarlingLp (j : ℕ) : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  (memLp_andersonDarlingBasis j).toLp _

/-- **Orthonormality** of the `gⱼ` in `L₂[0, 1]` (Example 2.13.5, p. 326). -/
theorem orthonormal_andersonDarlingLp : Orthonormal ℝ andersonDarlingLp := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [andersonDarlingLp, andersonDarlingLp, inner_toLp_eq_integral,
    integral_andersonDarlingBasis_mul]

/-! ### Completeness of the weighted derivative system -/

/-- The `L₂` inner product of a `toLp` element with any element of `L₂`. -/
theorem inner_toLp_left_eq_integral {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 μ)
    (u : Lp ℝ 2 μ) : inner ℝ (hf.toLp f) u = ∫ t, f t * u t ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t h1
  rw [h1]
  simp [mul_comm]

/-- The leading coefficient `[Xⁿ] L̃′_{n+1} = (n + 1) [X^{n+1}] L̃_{n+1}` is nonzero. -/
theorem coeff_derivative_realShiftedLegendre_ne_zero (n : ℕ) :
    (derivative (realShiftedLegendre (n + 1))).coeff n ≠ 0 := by
  rw [coeff_derivative, coeff_realShiftedLegendre, Nat.choose_self]
  have : ((n + 1 + (n + 1)).choose (n + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h1 : ((-1 : ℝ) ^ (n + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp [h1, this, h2]

/-- A linear functional on real polynomials that vanishes on every `L̃′ₘ`, `m ≥ 1`, vanishes
identically (the `L̃′ₘ` span the polynomials). -/
theorem eq_zero_of_forall_derivative_realShiftedLegendre (Φ : ℝ[X] →ₗ[ℝ] ℝ)
    (h : ∀ j, Φ (derivative (realShiftedLegendre (j + 1))) = 0) (q : ℝ[X]) : Φ q = 0 := by
  suffices H : ∀ k : ℕ, ∀ q : ℝ[X], q.degree < k → Φ q = 0 from
    H (q.natDegree + 1) q (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
  intro k
  induction k with
  | zero =>
    intro q hq
    have : q = 0 := by
      by_contra hne
      exact absurd hq (not_lt.2 (zero_le_degree_iff.2 hne))
    rw [this, map_zero]
  | succ k ih =>
    intro q hq
    set L' := derivative (realShiftedLegendre (k + 1))
    set a := q.coeff k / L'.coeff k
    have hr : (q - C a * L').degree < k := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, coeff_C_mul]
      rcases hm.eq_or_lt with rfl | hm
      · rw [div_mul_cancel₀ _ (coeff_derivative_realShiftedLegendre_ne_zero k), sub_self]
      · have h1 : q.coeff m = 0 := (degree_lt_iff_coeff_zero q (k + 1)).1 hq m hm
        have h2 : L'.coeff m = 0 := by
          refine coeff_eq_zero_of_natDegree_lt ((natDegree_derivative_le _).trans_lt ?_)
          rw [natDegree_realShiftedLegendre]; omega
        rw [h1, h2, mul_zero, sub_zero]
    have := ih _ hr
    rw [map_sub, ← smul_eq_C_mul, map_smul, h k, smul_zero, sub_zero] at this
    exact this

section Completeness

attribute [local instance] isProbabilityMeasure_volume_restrict_unitIcc

/-- Products `ψ u` with `ψ` continuous and `u ∈ L₂[0, 1]` are integrable on `[0, 1]`. -/
theorem integrable_continuous_mul_Lp {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    Integrable (fun t => ψ t * u t) (volume.restrict (Icc (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  exact ((Lp.memLp u).integrable one_le_two).bdd_mul hψ.aestronglyMeasurable.restrict
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hC t ht)

/-- **Completeness.** A function in `L₂[0, 1]` orthogonal to every `gⱼ` vanishes: the
`gⱼ` form an orthonormal basis of `L₂[0, 1]` (Example 2.13.5, p. 326). The proof: orthogonality
to all `gⱼ` makes `t ↦ √(t (1 − t)) u(t)` orthogonal to every polynomial, hence (Weierstrass) to
every continuous function, hence (du Bois-Reymond) zero almost everywhere on `(0, 1)`. -/
theorem andersonDarlingLp_orthogonal_eq_bot :
    (Submodule.span ℝ (Set.range andersonDarlingLp))ᗮ = ⊥ := by
  set μ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  rw [Submodule.eq_bot_iff]
  intro u hu
  have horth : ∀ j, ∫ t, andersonDarlingBasis j t * u t ∂μ = 0 := fun j => by
    have := (Submodule.mem_orthogonal _ _).1 hu (andersonDarlingLp j)
      (Submodule.subset_span ⟨j, rfl⟩)
    rwa [andersonDarlingLp, inner_toLp_left_eq_integral] at this
  set w : ℝ → ℝ := fun t => √(t * (1 - t)) with hw
  have hwc : Continuous w := by rw [hw]; fun_prop
  -- the functional `q ↦ ∫ w q u`
  let Φ : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun q => ∫ t, (w t * q.eval t) * u t ∂μ
      map_add' := fun p q => by
        simp only [eval_add, mul_add, add_mul]
        exact integral_add (integrable_continuous_mul_Lp (hwc.mul p.continuous) u)
          (integrable_continuous_mul_Lp (hwc.mul q.continuous) u)
      map_smul' := fun c p => by
        simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        congr 1; funext t; ring }
  have hΦ : ∀ q, Φ q = 0 := eq_zero_of_forall_derivative_realShiftedLegendre Φ (fun j => by
    have h := horth j
    have e : ∀ t, andersonDarlingBasis j t * u t = andersonDarlingConst j *
        ((w t * (derivative (realShiftedLegendre (j + 1))).eval t) * u t) := fun t => by
      simp only [andersonDarlingBasis, hw]; ring
    simp_rw [e] at h
    rw [integral_const_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (andersonDarlingConst_pos j).ne')
  set f : ℝ → ℝ := fun t => w t * u t with hf
  have hfi : Integrable f μ := by
    simpa [hf] using integrable_continuous_mul_Lp hwc u
  -- orthogonality to continuous functions
  have hcont : ∀ φ : ℝ → ℝ, Continuous φ → ∫ t, φ t * f t ∂μ = 0 := by
    intro φ hφ
    have hφi : Integrable (fun t => φ t * f t) μ := by
      simpa [hf, mul_assoc] using integrable_continuous_mul_Lp (hφ.mul hwc) u
    set A := ∫ t, |f t| ∂μ
    have hA : 0 ≤ A := integral_nonneg fun t => abs_nonneg _
    have hbound : ∀ ε > 0, |∫ t, φ t * f t ∂μ| ≤ ε * A := by
      intro ε hε
      obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ.continuousOn ε hε
      have hqi : Integrable (fun t => q.eval t * f t) μ := by
        simpa [hf, mul_assoc, mul_comm, mul_left_comm] using
          integrable_continuous_mul_Lp (hwc.mul q.continuous) u
      have hq0 : ∫ t, q.eval t * f t ∂μ = 0 := by
        have := hΦ q
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at this
        rw [← this]; congr 1; funext t; simp only [hf]; ring
      have e : ∫ t, φ t * f t ∂μ = ∫ t, (φ t - q.eval t) * f t ∂μ := by
        simp_rw [sub_mul]
        rw [integral_sub hφi hqi, hq0, sub_zero]
      rw [e, ← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hfi.abs.const_mul ε) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_sub_comm]; exact (hq t ht).le
    by_contra hne
    have hpos : 0 < |∫ t, φ t * f t ∂μ| := abs_pos.2 hne
    have h1 := hbound (|∫ t, φ t * f t ∂μ| / (2 * (A + 1))) (by positivity)
    have h2 : |∫ t, φ t * f t ∂μ| / (2 * (A + 1)) * A < |∫ t, φ t * f t ∂μ| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  -- du Bois-Reymond on `(0, 1)`
  have hloc : LocallyIntegrableOn f (Ioo (0 : ℝ) 1) volume :=
    (IntegrableOn.locallyIntegrableOn (s := Icc (0 : ℝ) 1) hfi).mono_set Ioo_subset_Icc_self
  have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun g hg hgs hgU => by
    have hzero : ∀ x, x ∉ Icc (0 : ℝ) 1 → g x • f x = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (Ioo_subset_Icc_self (hgU h))),
        zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact hcont g hg.continuous)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hz, eventuallyEqSet_iff.1 (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 1))]
    with x h1 h2 hx
  have hxo := h2.2 hx
  have hwpos : 0 < w x := Real.sqrt_pos.2 (mul_pos hxo.1 (by linarith [hxo.2]))
  have := h1 hxo
  simp only [hf] at this
  simpa using (mul_eq_zero.1 this).resolve_left hwpos.ne'

end Completeness

/-- The orthonormal basis `{gⱼ}` of `L₂[0, 1]`. -/
noncomputable def andersonDarlingHilbertBasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_andersonDarlingLp
    andersonDarlingLp_orthogonal_eq_bot

/-- The basis vectors of `andersonDarlingHilbertBasis` are the `gⱼ`. -/
theorem coe_andersonDarlingHilbertBasis : ⇑andersonDarlingHilbertBasis = andersonDarlingLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### The class of Example 2.13.5 -/

/-- The functions `fⱼ = (√((j + 1)(j + 2)))⁻¹ √2 p_{j+1}(2t − 1)` of Example 2.13.5 (p. 326),
indexed from `j = 0` (the book's `j + 1`), where `√2 p_{j+1}(2t − 1) = √(2j + 3) P_{j+1}(2t − 1)`
is the orthonormalized Legendre polynomial transported to `[0, 1]`. They are set to `0` outside
the open interval `(0, 1)`. -/
noncomputable def andersonDarlingFun (j : ℕ) : ℝ → ℝ :=
  (Ioo (0 : ℝ) 1).indicator fun t => (√(((j : ℝ) + 1) * ((j : ℝ) + 2)))⁻¹ *
    (√(2 * (j : ℝ) + 3) * (realLegendre (j + 1)).eval (2 * t - 1))

/-- On `(0, 1)`, `fⱼ = (−1)^{j+1} κⱼ L̃_{j+1}`. -/
theorem andersonDarlingFun_of_mem {j : ℕ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    andersonDarlingFun j t =
      (-1) ^ (j + 1) * (andersonDarlingConst j * (realShiftedLegendre (j + 1)).eval t) := by
  rw [andersonDarlingFun, indicator_of_mem ht, eval_realLegendre_two_mul_sub_one,
    andersonDarlingConst]
  ring

/-- Outside `(0, 1)`, `fⱼ = 0`. -/
theorem andersonDarlingFun_of_notMem {j : ℕ} {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    andersonDarlingFun j t = 0 := by
  rw [andersonDarlingFun, indicator_of_notMem ht]

/-- The book's function `√2 p_{j+1}(2t − 1)/√((j + 1)(j + 2))` is continuous on `ℝ`. -/
theorem continuous_andersonDarlingFun_aux (j : ℕ) :
    Continuous fun t : ℝ => (√(((j : ℝ) + 1) * ((j : ℝ) + 2)))⁻¹ *
      (√(2 * (j : ℝ) + 3) * (realLegendre (j + 1)).eval (2 * t - 1)) :=
  continuous_const.mul (continuous_const.mul
    ((realLegendre (j + 1)).continuous.comp (by fun_prop)))

/-- The `fⱼ` are measurable. -/
theorem measurable_andersonDarlingFun (j : ℕ) : Measurable (andersonDarlingFun j) :=
  (continuous_andersonDarlingFun_aux j).measurable.indicator measurableSet_Ioo

/-- `∫₀¹ L̃ₘ = 0` for `m ≥ 1`. -/
theorem integral_eval_realShiftedLegendre_succ (j : ℕ) :
    ∫ x in (0 : ℝ)..1, (realShiftedLegendre (j + 1)).eval x = 0 := by
  have h := integral_eval_mul_eval_shiftedLegendre_of_degree_lt (n := j + 1) (q := 1)
    (by rw [degree_one]; exact_mod_cast Nat.succ_pos j)
  simpa using h

/-- Under the uniform law, an integral of a function of the form `fⱼ · φ` reduces to `(0, 1)`. -/
theorem integral_andersonDarlingFun_eq (j : ℕ) (φ : ℝ → ℝ) :
    ∫ t, andersonDarlingFun j t * φ t ∂(volume.restrict (Icc (0 : ℝ) 1)) =
      (-1) ^ (j + 1) * andersonDarlingConst j *
        ∫ t in (0 : ℝ)..1, (realShiftedLegendre (j + 1)).eval t * φ t := by
  rw [volume_restrict_Icc_eq_Ioo, setIntegral_congr_fun measurableSet_Ioo
    (g := fun t => ((-1) ^ (j + 1) * andersonDarlingConst j) *
      ((realShiftedLegendre (j + 1)).eval t * φ t))
    (fun t ht => by simp only; rw [andersonDarlingFun_of_mem ht]; ring),
    integral_const_mul, integral_restrict_Ioo_unit]

/-- The `fⱼ` have mean zero under the uniform law. -/
theorem integral_andersonDarlingFun (j : ℕ) :
    ∫ t, andersonDarlingFun j t ∂(volume.restrict (Icc (0 : ℝ) 1)) = 0 := by
  have h := integral_andersonDarlingFun_eq j (fun _ => 1)
  simp only [mul_one] at h
  rw [h, integral_eval_realShiftedLegendre_succ, mul_zero]

/-- `∫₀¹ fᵢ fⱼ = δᵢⱼ/((j + 1)(j + 2))`. -/
theorem integral_andersonDarlingFun_mul (i j : ℕ) :
    ∫ t, andersonDarlingFun i t * andersonDarlingFun j t ∂(volume.restrict (Icc (0 : ℝ) 1)) =
      if i = j then 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) else 0 := by
  rw [volume_restrict_Icc_eq_Ioo, setIntegral_congr_fun measurableSet_Ioo
    (g := fun t => ((-1) ^ (i + 1) * andersonDarlingConst i * ((-1) ^ (j + 1) *
      andersonDarlingConst j)) *
      ((realShiftedLegendre (i + 1)).eval t * (realShiftedLegendre (j + 1)).eval t))
    (fun t ht => by
      simp only; rw [andersonDarlingFun_of_mem ht, andersonDarlingFun_of_mem ht]; ring),
    integral_const_mul, integral_restrict_Ioo_unit, integral_eval_mul_eval_shiftedLegendre]
  split_ifs with h h'
  · obtain rfl : i = j := h'
    have h1 : ((-1 : ℝ) ^ (i + 1)) * (-1) ^ (i + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have h2 := andersonDarlingConst_sq i
    push_cast
    have e : (-1 : ℝ) ^ (i + 1) * andersonDarlingConst i *
        ((-1) ^ (i + 1) * andersonDarlingConst i) * (1 / (2 * ((i : ℝ) + 1) + 1)) =
        ((-1) ^ (i + 1) * (-1) ^ (i + 1)) * andersonDarlingConst i ^ 2 *
          (1 / (2 * ((i : ℝ) + 1) + 1)) := by ring
    rw [e, h1, h2]
    field_simp
    ring
  · exact absurd (by omega) h'
  · exact absurd (by omega) h
  · simp

/-! ### The Anderson–Darling kernel terms -/

/-- `Kₐ(t) = (1{a ≤ t} − t)/√(t (1 − t))`, the contribution of an observation `a` to
`𝔾ₙ(t)/√(t (1 − t))`. -/
noncomputable def andersonDarlingTerm (a t : ℝ) : ℝ := uniformEmpTerm a t / √(t * (1 - t))

/-- `Kₐ` is measurable. -/
theorem measurable_andersonDarlingTerm (a : ℝ) : Measurable (andersonDarlingTerm a) :=
  (measurable_uniformEmpTerm a).div (by fun_prop)

/-- `Kₐ(t)² ≤ a/(1 − a) + (1 − a)/a` for `a ∈ (0, 1)` and `t ∈ [0, 1]`: the terms are bounded,
although the weight `1/(t(1 − t))` is not integrable. -/
theorem sq_andersonDarlingTerm_le {a t : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    andersonDarlingTerm a t ^ 2 ≤ a / (1 - a) + (1 - a) / a := by
  have ha1 : 0 < 1 - a := by linarith [ha.2]
  have hB : 0 ≤ a / (1 - a) + (1 - a) / a := by
    have := ha.1; positivity
  have hw : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  rcases hw.eq_or_lt with h0 | h0
  · rw [andersonDarlingTerm, ← h0, Real.sqrt_zero, div_zero]; simp [hB]
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h] at h0; simp at h0
    · exact h
  have ht1 : 0 < 1 - t := by
    rcases ht.2.eq_or_lt with h | h
    · rw [h] at h0; simp at h0
    · linarith
  rw [andersonDarlingTerm, div_pow, Real.sq_sqrt hw, uniformEmpTerm]
  by_cases h : a ≤ t
  · rw [indicator_of_mem (show t ∈ Ici a from h)]
    have e : ((1 : ℝ) - t) ^ 2 / (t * (1 - t)) = (1 - t) / t := by field_simp
    rw [e]
    have : (1 - t) / t ≤ (1 - a) / a := by
      rw [div_le_div_iff₀ ht0 ha.1]; nlinarith
    have : 0 ≤ a / (1 - a) := by have := ha.1; positivity
    linarith
  · rw [indicator_of_notMem (show t ∉ Ici a from h)]
    push Not at h
    have e : ((0 : ℝ) - t) ^ 2 / (t * (1 - t)) = t / (1 - t) := by field_simp; ring
    rw [e]
    have : t / (1 - t) ≤ a / (1 - a) := by
      rw [div_le_div_iff₀ ht1 ha1]; nlinarith
    have : 0 ≤ (1 - a) / a := by have := ha.1; positivity
    linarith

/-- For `a ∈ (0, 1)`, `Kₐ ∈ L₂[0, 1]`. -/
theorem memLp_andersonDarlingTerm {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    MemLp (andersonDarlingTerm a) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  memLp_two_of_bound_unitIcc (measurable_andersonDarlingTerm a).aestronglyMeasurable
    (C := 1 + (a / (1 - a) + (1 - a) / a)) fun t ht => by
      have h := sq_andersonDarlingTerm_le ha ht
      nlinarith [sq_abs (andersonDarlingTerm a t), abs_nonneg (andersonDarlingTerm a t)]

/-- `∫₀¹ (1{a ≤ t} − t) L̃′(t) dt = ∫₀¹ L̃ − L̃(a)` for `a ∈ [0, 1]` and any real polynomial `L̃`
(integration by parts against the empirical process term). -/
theorem integral_uniformEmpTerm_mul_eval_derivative {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (p : ℝ[X]) :
    ∫ t in Ioc (0 : ℝ) 1, uniformEmpTerm a t * (derivative p).eval t =
      (∫ t in (0 : ℝ)..1, p.eval t) - p.eval a := by
  have hpt : ∀ t, uniformEmpTerm a t * (derivative p).eval t =
      (Ici a).indicator (fun t => (derivative p).eval t) t - t * (derivative p).eval t :=
    fun t => by
      unfold uniformEmpTerm
      by_cases h : t ∈ Ici a
      · rw [indicator_of_mem h, indicator_of_mem h]; ring
      · rw [indicator_of_notMem h, indicator_of_notMem h]; ring
  have hc : Continuous fun t => (derivative p).eval t := (derivative p).continuous
  have i1 : Integrable (fun t => (Ici a).indicator (fun t => (derivative p).eval t) t)
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self).indicator
      measurableSet_Ici
  have i2 : Integrable (fun t => t * (derivative p).eval t) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((continuous_id.mul hc).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  simp_rw [hpt]
  rw [integral_sub i1 i2, setIntegral_Ioc_indicator_Ici ha.1 ha.2,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x)
      (hc.intervalIntegrable _ _)]
  have key := integral_eval_derivative_mul p X
  simp only [eval_mul, eval_X, derivative_X, mul_one, mul_zero, sub_zero] at key
  simp_rw [mul_comm _ ((derivative p).eval _)] at key ⊢
  rw [key]
  ring

/-! ### Example 2.13.5: the identity -/

section Statistic

attribute [local instance] isProbabilityMeasure_volume_restrict_unitIcc

/-- `𝔾ₙ(fⱼ) = (−1)^{j+1} κⱼ n^{-1/2} ∑ᵢ L̃_{j+1}(yᵢ)` at a sample in `(0, 1)`. -/
theorem empProc_andersonDarlingFun {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, y i ∈ Ioo (0 : ℝ) 1)
    (j : ℕ) :
    empProc (volume.restrict (Icc (0 : ℝ) 1)) (andersonDarlingFun j) y =
      (-1) ^ (j + 1) * (andersonDarlingConst j *
        ((√(n : ℝ))⁻¹ * ∑ i, (realShiftedLegendre (j + 1)).eval (y i))) := by
  have e : ∀ i, andersonDarlingFun j (y i) =
      (-1) ^ (j + 1) * (andersonDarlingConst j * (realShiftedLegendre (j + 1)).eval (y i)) :=
    fun i => andersonDarlingFun_of_mem (hy i)
  simp only [empProc, integral_andersonDarlingFun, sub_zero, e, ← Finset.mul_sum]
  ring

/-- The coefficient `∫₀¹ gⱼ(t) 𝔾ₙ(t)/√(t (1 − t)) dt = ∫₀¹ κⱼ L̃′_{j+1}(t) 𝔾ₙ(t) dt
= −κⱼ n^{-1/2} ∑ᵢ L̃_{j+1}(yᵢ)`, by integration by parts. -/
theorem integral_andersonDarlingBasis_mul_sum {n : ℕ} (y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) (j : ℕ) :
    ∫ t, andersonDarlingBasis j t * ((√(n : ℝ))⁻¹ * ∑ i, andersonDarlingTerm (y i) t)
        ∂(volume.restrict (Icc (0 : ℝ) 1)) =
      -(andersonDarlingConst j *
        ((√(n : ℝ))⁻¹ * ∑ i, (realShiftedLegendre (j + 1)).eval (y i))) := by
  set L' := derivative (realShiftedLegendre (j + 1))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (L'.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  have hint : ∀ i, Integrable (fun t => uniformEmpTerm (y i) t * L'.eval t)
      (volume.restrict (Ioo (0 : ℝ) 1)) := fun i =>
    (integrable_restrict_Ioc_of_bound ((measurable_uniformEmpTerm _).mul L'.continuous.measurable)
      (C := 1 * C) fun t ht => by
        show |uniformEmpTerm (y i) t * L'.eval t| ≤ 1 * C
        rw [abs_mul]
        exact mul_le_mul (abs_uniformEmpTerm_le _ ht) (by rw [← Real.norm_eq_abs]; exact hC t ht)
          (abs_nonneg _) zero_le_one).mono_measure
      (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
  rw [volume_restrict_Icc_eq_Ioo, setIntegral_congr_fun measurableSet_Ioo
    (g := fun t => (andersonDarlingConst j * (√(n : ℝ))⁻¹) *
      ∑ i, uniformEmpTerm (y i) t * L'.eval t) (fun t ht => by
        have hw : √(t * (1 - t)) ≠ 0 :=
          (Real.sqrt_pos.2 (mul_pos ht.1 (by linarith [ht.2]))).ne'
        simp only [andersonDarlingBasis, andersonDarlingTerm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp
        rw [show L' = derivative (realShiftedLegendre (j + 1)) from rfl]
        ring),
    integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  have e : ∀ i, ∫ t in Ioo (0 : ℝ) 1, uniformEmpTerm (y i) t * L'.eval t =
      -(realShiftedLegendre (j + 1)).eval (y i) := fun i => by
    rw [← integral_Ioc_eq_integral_Ioo, integral_uniformEmpTerm_mul_eval_derivative (hy i),
      integral_eval_realShiftedLegendre_succ, zero_sub]
  simp_rw [e, Finset.sum_neg_distrib]
  ring

/-- `∫₀¹ (n^{-1/2} ∑ᵢ K_{yᵢ})² = ∫₀¹ 𝔾ₙ(t)²/(t (1 − t)) dt` (the integrands agree on `(0, 1)`). -/
theorem integral_sq_sum_andersonDarlingTerm {n : ℕ} (y : Fin n → ℝ) :
    ∫ t, ((√(n : ℝ))⁻¹ * ∑ i, andersonDarlingTerm (y i) t) ^ 2
        ∂(volume.restrict (Icc (0 : ℝ) 1)) =
      ∫ t in (0 : ℝ)..1, empProc (volume.restrict (Icc (0 : ℝ) 1))
        ((Iic t).indicator fun _ => (1 : ℝ)) y ^ 2 / (t * (1 - t)) := by
  rw [← integral_restrict_Ioo_unit]
  conv_lhs => rw [volume_restrict_Icc_eq_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [empProc_indicator_Iic_eq y (Ioo_subset_Icc_self ht)]
  simp only [andersonDarlingTerm]
  rw [← Finset.sum_div, ← mul_div_assoc, div_pow,
    Real.sq_sqrt (mul_nonneg ht.1.le (by linarith [ht.2]))]

/-- **Example 2.13.5** (p. 326), the series form: at every sample in the open interval `(0, 1)`,
`∑ⱼ 𝔾ₙ(fⱼ)² = ∫₀¹ 𝔾ₙ(t)²/(t (1 − t)) dt`, the Anderson–Darling statistic, with
`fⱼ = √2 p_{j+1}(2t − 1)/√((j + 1)(j + 2))`. Here `𝔾ₙ(t) = 𝔾ₙ(1_{(-∞, t]})`.

The proof is the book's: Parseval's identity for the orthonormal basis `{gⱼ}` of `L₂[0, 1]`
(`andersonDarlingHilbertBasis`) applied to `t ↦ 𝔾ₙ(t)/√(t (1 − t))`, which is bounded when the
sample lies in `(0, 1)`, and integration by parts for the coefficients. -/
theorem hasSum_empProc_sq_andersonDarling {n : ℕ} (y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun j => empProc (volume.restrict (Icc (0 : ℝ) 1)) (andersonDarlingFun j) y ^ 2)
      (∫ t in (0 : ℝ)..1, empProc (volume.restrict (Icc (0 : ℝ) 1))
        ((Iic t).indicator fun _ => (1 : ℝ)) y ^ 2 / (t * (1 - t))) := by
  set h : ℝ → ℝ := fun t => (√(n : ℝ))⁻¹ * ∑ i, andersonDarlingTerm (y i) t with hh_def
  have hh : MemLp h 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    (memLp_finsetSum Finset.univ fun i _ => memLp_andersonDarlingTerm (hy i)).const_mul _
  have hs := andersonDarlingHilbertBasis.hasSum_inner_mul_inner (hh.toLp h) (hh.toLp h)
  rw [coe_andersonDarlingHilbertBasis, inner_toLp_eq_integral] at hs
  rw [← integral_sq_sum_andersonDarlingTerm]
  convert hs using 1
  · funext j
    rw [andersonDarlingLp, inner_toLp_eq_integral, inner_toLp_eq_integral]
    simp_rw [mul_comm (h _) (andersonDarlingBasis j _)]
    rw [hh_def, integral_andersonDarlingBasis_mul_sum y (fun i => Ioo_subset_Icc_self (hy i)),
      empProc_andersonDarlingFun y hy]
    have h1 : ((-1 : ℝ) ^ (j + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination (andersonDarlingConst j *
      ((√(n : ℝ))⁻¹ * ∑ i, (realShiftedLegendre (j + 1)).eval (y i))) ^ 2 * h1
  · simp_rw [sq]
    rfl

/-- For every `x`, `∑ⱼ fⱼ(x)² < ∞`: on `(0, 1)` this is the identity for one observation at `x`
(so it follows from Bessel's inequality), and outside `(0, 1)` all `fⱼ(x)` vanish. -/
theorem summable_andersonDarlingFun_sq (x : ℝ) :
    Summable fun j => andersonDarlingFun j x ^ 2 := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · have h := (hasSum_empProc_sq_andersonDarling (fun _ : Fin 1 => x) fun _ => hx).summable
    refine h.congr fun j => ?_
    simp [empProc, integral_andersonDarlingFun]
  · simp [andersonDarlingFun_of_notMem hx]

/-- The integrability hypotheses of the series representation for `andersonDarlingFun`. -/
theorem andersonDarling_hypotheses :
    (∀ j, MemLp (andersonDarlingFun j) 2 (volume.restrict (Icc (0 : ℝ) 1))) ∧
      Summable (fun j => ∫ x, andersonDarlingFun j x ^ 2 ∂(volume.restrict (Icc (0 : ℝ) 1))) ∧
      ∀ x, Summable fun j => andersonDarlingFun j x ^ 2 := by
  refine ⟨fun j => ?_, ?_, summable_andersonDarlingFun_sq⟩
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_andersonDarlingFun_aux j).continuousOn (s := Icc (0 : ℝ) 1))
    refine memLp_two_of_bound_unitIcc (measurable_andersonDarlingFun j).aestronglyMeasurable
      (C := C) fun t ht => ?_
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t ht)
    by_cases h : t ∈ Ioo (0 : ℝ) 1
    · rw [andersonDarlingFun, indicator_of_mem h, ← Real.norm_eq_abs]; exact hC t ht
    · rw [andersonDarlingFun_of_notMem h, abs_zero]; exact hC0
  · refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => sq_nonneg _)
      (fun j => ?_) summable_one_div_succ_sq
    simp_rw [sq]
    rw [integral_andersonDarlingFun_mul]
    simp only [↓reduceIte]
    have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **Theorem 2.13.2** (p. 324) applied to the class of Example 2.13.5 (p. 326): under the
uniform law on `[0, 1]`, the elliptical class
`{∑_{j≥1} cⱼ √2 pⱼ(2t − 1) : ∑_{j≥1} cⱼ² j (j + 1) ≤ 1}` is Donsker. In the library's
parametrization it is `ellipticalClass andersonDarlingFun`, with `c_{j+1} = dⱼ/√((j+1)(j+2))`
and `∑ dⱼ² ≤ 1`, and with every function set to `0` off `(0, 1)`, a null set. Since the series
need only converge on `(0, 1)`, this class contains the book's class (see the module
docstring), so the book's class is Donsker as well. -/
theorem isDonsker_andersonDarlingClass :
    IsDonsker (volume.restrict (Icc (0 : ℝ) 1)) (ellipticalClass andersonDarlingFun) := by
  obtain ⟨h2, hs, hpt⟩ := andersonDarling_hypotheses
  refine isDonsker_ellipticalClass measurable_andersonDarlingFun h2 hs (fun i j hij => ?_) hpt
  rw [integral_andersonDarlingFun_mul]
  simp [hij]

/-- **Example 2.13.5** (p. 326): the Anderson–Darling statistic `∫₀¹ 𝔾ₙ²(t)/(t (1 − t)) dt`
equals `‖𝔾ₙ‖²_𝓕` for the elliptical class
`𝓕 = {∑_{j≥1} cⱼ √2 pⱼ(2t − 1) : ∑_{j≥1} cⱼ² j (j + 1) ≤ 1}`, at every sample in `(0, 1)`
(so almost surely under the uniform law). Here `𝓕` is the library's class
`ellipticalClass andersonDarlingFun`, where the series need only converge on `(0, 1)`; on it the
supremum is attained. The value of the supremum is the same over the book's smaller class. -/
theorem isGreatest_empProc_sq_andersonDarlingClass {n : ℕ} (y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Ioo (0 : ℝ) 1) :
    IsGreatest ((fun h => empProc (volume.restrict (Icc (0 : ℝ) 1)) h y ^ 2) ''
        ellipticalClass andersonDarlingFun)
      (∫ t in (0 : ℝ)..1, empProc (volume.restrict (Icc (0 : ℝ) 1))
        ((Iic t).indicator fun _ => (1 : ℝ)) y ^ 2 / (t * (1 - t))) := by
  obtain ⟨h2, hs, hpt⟩ := andersonDarling_hypotheses
  rw [← (hasSum_empProc_sq_andersonDarling y hy).tsum_eq]
  exact isGreatest_empProc_sq_ellipticalClass h2 hs hpt y

end Statistic

end EmpiricalProcess
