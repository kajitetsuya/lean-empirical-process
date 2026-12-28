/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.EllipticalSeries
import Mathlib.NumberTheory.ZetaValues

/-!
# Elliptical classes: the Cramér–von Mises and Watson statistics

van der Vaart and Wellner (2023), §2.13.2, the remark after Theorem 2.13.2 (p. 324) and
Examples 2.13.3–2.13.5 (pp. 325–326). In the examples, `P` is the uniform law on `[0, 1]`
(Lebesgue measure restricted to `[0, 1]` on `ℝ`), `𝔾ₙ(t) = 𝔾ₙ(1_{(-∞, t]})` is the classical
uniform empirical process and the elliptical class of a sequence `fᵢ` is
`ellipticalClass f = {∑ᵢ cᵢ fᵢ : ∑ᵢ cᵢ² ≤ 1}` (`EmpiricalProcess.Donsker.Elliptical`).

## Main results

* `isDonsker_ellipticalClass_of_orthogonal_bounded`: the remark after Theorem 2.13.2 for any
  uniformly bounded orthogonal system `ψᵢ` and any weights with `∑ bᵢ² < ∞`: the class
  `{∑ cᵢ ψᵢ : ∑ cᵢ²/bᵢ² ≤ 1}` is `P`-Donsker, for any probability measure `P`.
* **Example 2.13.3** (Cramér–von Mises): `isDonsker_cramerVonMisesClass` (the class
  `{∑ⱼ cⱼ √2 cos πjt : ∑ⱼ cⱼ² π² j² ≤ 1}` is Donsker) and
  `isGreatest_empProc_sq_cramerVonMisesClass` (`∫₀¹ 𝔾ₙ²(t) dt = ‖𝔾ₙ‖²_𝓕`, supremum attained),
  via `integral_empProc_sq_eq_tsum_cramerVonMises`.
* **Example 2.13.4** (Watson), with a corrected normalization: `isDonsker_watsonClass` and
  `isGreatest_empProc_sq_watsonClass` (`∫₀¹ (𝔾ₙ(t) − ∫₀¹ 𝔾ₙ)² dt = ‖𝔾ₙ‖²_𝓕`), via
  `integral_empProc_sub_sq_eq_tsum_watson`; `watsonStatistic_single_half` checks the value
  `1/12` for one observation at `1/2`.
* Tools: `hasSum_empProc_sq_of_hasSum` (`∑ⱼ 𝔾ₙ(fⱼ)² = n⁻¹ ∑ᵢ ∑ₖ κ(yᵢ, yₖ)` from a pointwise
  kernel series), `integral_inv_sqrt_mul_sum_sq`, `hasSum_cos_two_pi_succ_mul_div_sq` (the
  Fourier series of the Bernoulli polynomial `B₂`), trigonometric orthogonality
  relations on `[0, 1]`.

## Deviations from the book

* **Watson normalization (correction).** The book's class in Example 2.13.4 has the constraint
  `∑ⱼ (c²_{2j-1} + c²_{2j}) π² j² ≤ 1`; with it `‖𝔾ₙ‖²_𝓕` is four times the Watson statistic.
  The identity holds with `4π² j²` (the coefficient of `𝔾ₙ(√2 cos 2πj·)` after integration by
  parts is `1/(2πj)`), which is the class used here. The Donsker property holds for either
  weight (`isDonsker_ellipticalClass_of_orthogonal_bounded`).
* **Proof route.** The identities are proved without Parseval's identity or completeness of a
  trigonometric basis: both sides are written as `n⁻¹ ∑ᵢ ∑ₖ K(yᵢ, yₖ)` for an explicit kernel,
  computed on the left by direct integration and on the right from the Fourier series of
  `B₂`. They hold at every sample in `[0, 1]`, hence almost surely.
* The classes are parametrized as `ellipticalClass` of `bⱼ ψⱼ`, i.e. `cⱼ = dⱼ bⱼ` with
  `∑ dⱼ² ≤ 1`, and indexed from `0`; this is the book's class written in other coordinates.
* `𝔾ₙ(t)` uses the half-line `(-∞, t]`; on samples in `[0, 1]` this is the book's `[0, t]`.

## Not formalized

* **Example 2.13.5** (Anderson–Darling) is not in this file; it is formalized in
  `EmpiricalProcess.Donsker.AndersonDarling`, through Parseval's identity for a weighted Legendre
  basis of `L₂[0, 1]` rather than an explicit kernel.
* Problem 2.13.2 (another Watson representation, whose functions do not have mean zero) is in
  `EmpiricalProcess.Donsker.WatsonSineRepresentation`, with the centring terms.
* The limit law `∑ bᵢ² Zᵢ²`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real

/-! ### Trigonometric integrals on `[0, 1]` -/

/-- `∫₀¹ cos(π p x) dx = 1{p = 0}` for an integer `p`. -/
theorem integral_cos_pi_int_mul (p : ℤ) :
    ∫ x in (0 : ℝ)..1, cos (π * p * x) = if p = 0 then 1 else 0 := by
  split_ifs with hp
  · subst hp; simp
  · have hc : (π * p : ℝ) ≠ 0 := mul_ne_zero pi_ne_zero (by exact_mod_cast hp)
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hc, integral_cos]
    rw [mul_one, mul_zero, sin_zero, mul_comm, sin_int_mul_pi]
    simp

/-- `∫₀¹ sin(2π p x) dx = 0` for an integer `p`. -/
theorem integral_sin_two_pi_int_mul (p : ℤ) :
    ∫ x in (0 : ℝ)..1, sin (2 * π * p * x) = 0 := by
  rcases eq_or_ne p 0 with hp | hp
  · subst hp; simp
  · have hc : (2 * π * p : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) (by exact_mod_cast hp)
    rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) hc, integral_sin]
    rw [mul_one, mul_zero, cos_zero, show 2 * π * (p : ℝ) = p * (2 * π) by ring,
      cos_int_mul_two_pi]
    simp

/-- `∑_{m ≥ 1} cos(2π m x)/m² = π² B₂(x) = π² (x² − x + 1/6)` for `x ∈ [0, 1]` (the Fourier
series of the Bernoulli polynomial `B₂`), indexed from `m = j + 1`. -/
theorem hasSum_cos_two_pi_succ_mul_div_sq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ => cos (2 * π * ((j : ℝ) + 1) * x) / ((j : ℝ) + 1) ^ 2)
      (π ^ 2 * (x ^ 2 - x + 1 / 6)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have hb : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x =
      bernoulliFun 2 x := rfl
  rw [hb, bernoulliFun_two] at h
  have h1 := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_pow two_ne_zero,
    div_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one] at h1
  convert h1 using 1
  · funext j; ring
  · simp only [Nat.mul_one, Nat.factorial_two]; push_cast; ring

/-! ### General results -/

section General

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- For uniformly bounded measurable `|ψᵢ| ≤ M` and `∑ᵢ bᵢ² < ∞`, the functions `fᵢ = bᵢ ψᵢ` satisfy
the integrability hypotheses of Theorem 2.13.2 and of the series representation:
`fᵢ ∈ L₂(P)`, `∑ᵢ P fᵢ² < ∞` and `∑ᵢ fᵢ(x)² < ∞` for every `x`. -/
theorem ellipticalHypotheses_of_bounded {ψ : ℕ → 𝒳 → ℝ} (hm : ∀ i, Measurable (ψ i)) {M : ℝ}
    (hM : ∀ i x, |ψ i x| ≤ M) {b : ℕ → ℝ} (hb : Summable fun i => b i ^ 2) :
    (∀ i, MemLp (fun x => b i * ψ i x) 2 P) ∧
      Summable (fun i => ∫ x, (b i * ψ i x) ^ 2 ∂P) ∧
      ∀ x, Summable fun i => (b i * ψ i x) ^ 2 := by
  have hsq : ∀ i x, (b i * ψ i x) ^ 2 ≤ b i ^ 2 * M ^ 2 := fun i x => by
    rw [mul_pow, ← sq_abs (ψ i x)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM i x) 2) (sq_nonneg _)
  refine ⟨fun i => ?_, ?_, fun x => ?_⟩
  · refine MemLp.of_bound (measurable_const.mul (hm i)).aestronglyMeasurable (|b i| * M)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM i x) (abs_nonneg _)
  · refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => sq_nonneg _)
      (fun i => ?_) (hb.mul_right (M ^ 2))
    have h := norm_integral_le_of_norm_le_const (μ := P) (C := b i ^ 2 * M ^ 2)
      (f := fun x => (b i * ψ i x) ^ 2) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq i x)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  · exact Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => hsq i x)
      (hb.mul_right (M ^ 2))

/-- **Theorem 2.13.2 for bounded orthogonal systems** (the remark after Theorem 2.13.2, p. 324):
if the measurable `ψᵢ` are orthogonal in `L₂(P)` and uniformly bounded, `|ψᵢ| ≤ M`, then for
every weight sequence with `∑ᵢ bᵢ² < ∞` the elliptical class
`{∑ᵢ cᵢ ψᵢ : ∑ᵢ cᵢ²/bᵢ² ≤ 1}` (`ellipticalClass` of `bᵢ ψᵢ`) is `P`-Donsker.

The book states the remark for an orthonormal `ψᵢ`, with pointwise convergence of the series
as part of the class; here normalization is not needed and uniform boundedness makes
`∑ᵢ bᵢ² ψᵢ(x)² < ∞` automatic (the sufficient condition of p. 325). Non-vacuity:
`isDonsker_cramerVonMisesClass`, `isDonsker_watsonClass`. -/
theorem isDonsker_ellipticalClass_of_orthogonal_bounded {ψ : ℕ → 𝒳 → ℝ}
    (hm : ∀ i, Measurable (ψ i)) {M : ℝ} (hM : ∀ i x, |ψ i x| ≤ M)
    (horth : ∀ i j, i ≠ j → ∫ x, ψ i x * ψ j x ∂P = 0) {b : ℕ → ℝ}
    (hb : Summable fun i => b i ^ 2) :
    IsDonsker P (ellipticalClass fun i x => b i * ψ i x) := by
  obtain ⟨h2, hs, hpt⟩ := ellipticalHypotheses_of_bounded (P := P) hm hM hb
  refine isDonsker_ellipticalClass (fun i => measurable_const.mul (hm i)) h2 hs
    (fun i j hij => ?_) hpt
  have : (fun x => b i * ψ i x * (b j * ψ j x)) = fun x => b i * b j * (ψ i x * ψ j x) := by
    funext x; ring
  rw [this, integral_const_mul, horth i j hij, mul_zero]

omit [IsProbabilityMeasure P] in
/-- **A kernel form of the series representation.** If `P fⱼ = 0` for all `j` and
`∑ⱼ fⱼ(yᵢ) fⱼ(yₖ) = κᵢₖ` for all pairs of sample points, then
`∑ⱼ 𝔾ₙ(fⱼ)² = n⁻¹ ∑ᵢ ∑ₖ κᵢₖ`. -/
theorem hasSum_empProc_sq_of_hasSum {f : ℕ → 𝒳 → ℝ} (h0 : ∀ j, ∫ x, f j x ∂P = 0) {n : ℕ}
    (y : Fin n → 𝒳) {κ : Fin n → Fin n → ℝ}
    (hκ : ∀ i k, HasSum (fun j => f j (y i) * f j (y k)) (κ i k)) :
    HasSum (fun j => empProc P (f j) y ^ 2) ((n : ℝ)⁻¹ * ∑ i, ∑ k, κ i k) := by
  have heq : ∀ j, empProc P (f j) y ^ 2 =
      (n : ℝ)⁻¹ * ∑ i, ∑ k, f j (y i) * f j (y k) := fun j => by
    simp only [empProc, h0, sub_zero]
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq, Finset.sum_mul_sum]
  simp_rw [heq]
  exact (hasSum_sum fun i _ => hasSum_sum fun k _ => hκ i k).mul_left _

end General

/-- `∫ (n^{-1/2} ∑ᵢ φᵢ)² dμ = n⁻¹ ∑ᵢ ∑ₖ ∫ φᵢ φₖ dμ` when all products are integrable. -/
theorem integral_inv_sqrt_mul_sum_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (φ : Fin n → Ω → ℝ) (hφ : ∀ i k, Integrable (fun t => φ i t * φ k t) μ) :
    ∫ t, ((√(n : ℝ))⁻¹ * ∑ i, φ i t) ^ 2 ∂μ =
      (n : ℝ)⁻¹ * ∑ i, ∑ k, ∫ t, φ i t * φ k t ∂μ := by
  have heq : ∀ t, ((√(n : ℝ))⁻¹ * ∑ i, φ i t) ^ 2 = (n : ℝ)⁻¹ * ∑ i, ∑ k, φ i t * φ k t :=
    fun t => by
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq, Finset.sum_mul_sum]
  simp_rw [heq]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    hφ i k]
  simp_rw [integral_finsetSum _ fun k _ => hφ _ k]

/-! ### The uniform empirical process on `[0, 1]` -/

/-- The contribution `1{s ≤ t} − t` of an observation `s` to the uniform empirical process at
`t`. -/
noncomputable def uniformEmpTerm (s t : ℝ) : ℝ := (Ici s).indicator (fun _ => (1 : ℝ)) t - t

/-- `t ↦ 1{s ≤ t} − t` is measurable. -/
theorem measurable_uniformEmpTerm (s : ℝ) : Measurable (uniformEmpTerm s) :=
  (measurable_const.indicator measurableSet_Ici).sub measurable_id

/-- `|1{s ≤ t} − t| ≤ 1` for `t ∈ [0, 1]`. -/
theorem abs_uniformEmpTerm_le (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |uniformEmpTerm s t| ≤ 1 := by
  unfold uniformEmpTerm
  by_cases h : t ∈ Ici s
  · rw [indicator_of_mem h, abs_le]; constructor <;> linarith [ht.1, ht.2]
  · rw [indicator_of_notMem h, abs_le]; constructor <;> linarith [ht.1, ht.2]

/-- `∫_{(0,1]} 1{c ≤ t} g(t) dt = ∫_c^1 g` for `c ∈ [0, 1]`. -/
theorem setIntegral_Ioc_indicator_Ici {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (g : ℝ → ℝ) :
    ∫ t in Ioc (0 : ℝ) 1, (Ici c).indicator g t = ∫ t in c..1, g t := by
  rw [setIntegral_indicator measurableSet_Ici, intervalIntegral.integral_of_le hc1]
  rcases hc.eq_or_lt with rfl | hc
  · congr 2
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ici]
    exact ⟨fun h => h.1, fun h => ⟨h, h.1.le⟩⟩
  · have : Ioc (0 : ℝ) 1 ∩ Ici c = Icc c 1 := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hc.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [this, integral_Icc_eq_integral_Ioc]

/-- A measurable function bounded on `[0, 1]` is integrable on `(0, 1]`. -/
theorem integrable_restrict_Ioc_of_bound {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ C) : Integrable g (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [isFiniteMeasure_restrict]; simp
  refine (integrable_const C).mono' hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC t (Ioc_subset_Icc_self ht)

/-- `∫₀¹ (1{a ≤ t} − t) dt = 1/2 − a` for `a ∈ [0, 1]`. -/
theorem integral_uniformEmpTerm {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∫ t in Ioc (0 : ℝ) 1, uniformEmpTerm a t = 1 / 2 - a := by
  have hi : IntegrableOn (fun t : ℝ => t) (Ioc (0 : ℝ) 1) :=
    (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  unfold uniformEmpTerm
  rw [integral_sub (f := fun t => (Ici a).indicator (fun _ => (1 : ℝ)) t)
      ((integrable_const 1).indicator measurableSet_Ici) hi,
    setIntegral_Ioc_indicator_Ici ha.1 ha.2, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_id]
  ring

/-- `∫₀¹ (1{a ≤ t} − t)(1{b ≤ t} − t) dt = (a² + b²)/2 − max(a, b) + 1/3` for `a, b ∈ [0, 1]`:
the kernel of the Cramér–von Mises statistic. -/
theorem integral_uniformEmpTerm_mul {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    ∫ t in Ioc (0 : ℝ) 1, uniformEmpTerm a t * uniformEmpTerm b t =
      (a ^ 2 + b ^ 2) / 2 - max a b + 1 / 3 := by
  have hpt : ∀ t, uniformEmpTerm a t * uniformEmpTerm b t =
      (Ici (max a b)).indicator (fun _ => (1 : ℝ)) t - (Ici a).indicator (fun t => t) t -
        (Ici b).indicator (fun t => t) t + t ^ 2 := fun t => by
    unfold uniformEmpTerm
    by_cases h1 : a ≤ t <;> by_cases h2 : b ≤ t
    · rw [indicator_of_mem (show t ∈ Ici a from h1), indicator_of_mem (show t ∈ Ici b from h2),
        indicator_of_mem (show t ∈ Ici a from h1), indicator_of_mem (show t ∈ Ici b from h2),
        indicator_of_mem (show t ∈ Ici (max a b) from max_le h1 h2)]
      ring
    · rw [indicator_of_mem (show t ∈ Ici a from h1),
        indicator_of_notMem (show t ∉ Ici b from h2),
        indicator_of_mem (show t ∈ Ici a from h1), indicator_of_notMem (show t ∉ Ici b from h2),
        indicator_of_notMem (show t ∉ Ici (max a b) from fun h => h2 (le_of_max_le_right h))]
      ring
    · rw [indicator_of_notMem (show t ∉ Ici a from h1),
        indicator_of_mem (show t ∈ Ici b from h2),
        indicator_of_notMem (show t ∉ Ici a from h1), indicator_of_mem (show t ∈ Ici b from h2),
        indicator_of_notMem (show t ∉ Ici (max a b) from fun h => h1 (le_of_max_le_left h))]
      ring
    · rw [indicator_of_notMem (show t ∉ Ici a from h1),
        indicator_of_notMem (show t ∉ Ici b from h2),
        indicator_of_notMem (show t ∉ Ici a from h1),
        indicator_of_notMem (show t ∉ Ici b from h2),
        indicator_of_notMem (show t ∉ Ici (max a b) from fun h => h1 (le_of_max_le_left h))]
      ring
  have hi : IntegrableOn (fun t : ℝ => t) (Ioc (0 : ℝ) 1) :=
    (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hi2 : IntegrableOn (fun t : ℝ => t ^ 2) (Ioc (0 : ℝ) 1) :=
    ((continuous_pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hm : max a b ∈ Icc (0 : ℝ) 1 := ⟨le_max_of_le_left ha.1, max_le ha.2 hb.2⟩
  have i1 : Integrable (fun t : ℝ => (Ici (max a b)).indicator (fun _ => (1 : ℝ)) t)
      (volume.restrict (Ioc (0 : ℝ) 1)) := (integrable_const 1).indicator measurableSet_Ici
  have i2 : ∀ c : ℝ, Integrable (fun t : ℝ => (Ici c).indicator (fun t => t) t)
      (volume.restrict (Ioc (0 : ℝ) 1)) := fun c => hi.indicator measurableSet_Ici
  simp_rw [hpt]
  rw [integral_add (f := fun t => (Ici (max a b)).indicator (fun _ => (1 : ℝ)) t -
      (Ici a).indicator (fun t => t) t - (Ici b).indicator (fun t => t) t)
      ((i1.sub (i2 a)).sub (i2 b)) hi2,
    integral_sub (f := fun t => (Ici (max a b)).indicator (fun _ => (1 : ℝ)) t -
      (Ici a).indicator (fun t => t) t) (i1.sub (i2 a)) (i2 b),
    integral_sub i1 (i2 a),
    setIntegral_Ioc_indicator_Ici hm.1 hm.2, setIntegral_Ioc_indicator_Ici ha.1 ha.2,
    setIntegral_Ioc_indicator_Ici hb.1 hb.2, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_id,
    integral_pow]
  ring

/-! ### The uniform law on `[0, 1]` -/

section Uniform

attribute [local instance] isProbabilityMeasure_volume_restrict_unitIcc

/-- Integrals under the uniform law on `[0, 1]` are interval integrals over `[0, 1]`. -/
theorem integral_restrict_unitIcc (g : ℝ → ℝ) :
    ∫ x, g x ∂(volume.restrict (Icc (0 : ℝ) 1)) = ∫ x in (0 : ℝ)..1, g x := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- `∑_{j ≥ 0} 1/(j + 1)² < ∞`. -/
theorem summable_one_div_succ_sq : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2 := by
  have h := (hasSum_cos_two_pi_succ_mul_div_sq (x := 0) ⟨le_rfl, zero_le_one⟩).summable
  simpa only [mul_zero, cos_zero] using h

/-- Under the uniform law on `[0, 1]`, `𝔾ₙ(t) = 𝔾ₙ(1_{(-∞, t]}) = n^{-1/2} ∑ᵢ (1{yᵢ ≤ t} − t)` for
`t ∈ [0, 1]`. -/
theorem empProc_indicator_Iic_eq {n : ℕ} (y : Fin n → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    empProc (volume.restrict (Icc (0 : ℝ) 1)) ((Iic t).indicator fun _ => (1 : ℝ)) y =
      (√(n : ℝ))⁻¹ * ∑ i, uniformEmpTerm (y i) t := by
  have hset : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
    ext z
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
  have hP : ∫ z, (Iic t).indicator (fun _ => (1 : ℝ)) z ∂(volume.restrict (Icc (0 : ℝ) 1)) =
      t := by
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, measureReal_def,
      Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [ht.1]), sub_zero]
  simp only [empProc, hP, uniformEmpTerm]
  congr 1

/-- Products of two terms `1{a ≤ t} − t` are integrable on `(0, 1]`. -/
theorem integrable_uniformEmpTerm_mul (a b : ℝ) :
    Integrable (fun t => uniformEmpTerm a t * uniformEmpTerm b t)
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
  integrable_restrict_Ioc_of_bound ((measurable_uniformEmpTerm a).mul
    (measurable_uniformEmpTerm b)) (C := 1) fun t ht => by
    rw [abs_mul]
    calc |uniformEmpTerm a t| * |uniformEmpTerm b t| ≤ 1 * 1 :=
          mul_le_mul (abs_uniformEmpTerm_le a ht) (abs_uniformEmpTerm_le b ht) (abs_nonneg _)
            zero_le_one
      _ = 1 := one_mul 1

/-! ### Example 2.13.3: the Cramér–von Mises statistic -/

/-- The functions `fⱼ(x) = (π (j+1))⁻¹ √2 cos(π (j+1) x)`, `j ∈ ℕ`, whose elliptical class is the
class of Example 2.13.3 (p. 325). -/
noncomputable def cramerVonMisesFun (j : ℕ) (x : ℝ) : ℝ :=
  (π * ((j : ℝ) + 1))⁻¹ * (√2 * cos (π * ((j : ℝ) + 1) * x))

/-- `∫₀¹ cos(π (j+1) x) dx = 0`. -/
theorem integral_cos_pi_succ_mul (j : ℕ) :
    ∫ x in (0 : ℝ)..1, cos (π * ((j : ℝ) + 1) * x) = 0 := by
  have h := integral_cos_pi_int_mul ((j : ℤ) + 1)
  push_cast at h
  rw [h, ite_eq_right_iff]
  intro h'
  omega

/-- Orthogonality of the cosines: `∫₀¹ cos(π (i+1) x) cos(π (j+1) x) dx = 0` for `i ≠ j`. -/
theorem integral_cos_pi_succ_mul_cos (i j : ℕ) (hij : i ≠ j) :
    ∫ x in (0 : ℝ)..1, cos (π * ((i : ℝ) + 1) * x) * cos (π * ((j : ℝ) + 1) * x) = 0 := by
  have heq : ∀ x, cos (π * ((i : ℝ) + 1) * x) * cos (π * ((j : ℝ) + 1) * x) =
      (cos (π * (((i : ℤ) - j : ℤ) : ℝ) * x) + cos (π * (((i : ℤ) + j + 2 : ℤ) : ℝ) * x)) / 2 := by
    intro x
    push_cast
    rw [show π * ((i : ℝ) - j) * x = π * ((i : ℝ) + 1) * x - π * ((j : ℝ) + 1) * x by ring,
      show π * ((i : ℝ) + j + 2) * x = π * ((i : ℝ) + 1) * x + π * ((j : ℝ) + 1) * x by ring,
      cos_sub, cos_add]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    integral_cos_pi_int_mul, integral_cos_pi_int_mul]
  split_ifs <;> first | omega | simp

/-- `|√2 cos u| ≤ √2`. -/
theorem abs_sqrt_two_mul_cos_le (u : ℝ) : |√2 * cos u| ≤ √2 := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_cos_le_one u)

/-- `|√2 sin u| ≤ √2`. -/
theorem abs_sqrt_two_mul_sin_le (u : ℝ) : |√2 * sin u| ≤ √2 := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_sin_le_one u)

/-- `∑_{j ≥ 0} (c (j + 1))⁻² < ∞`. -/
theorem summable_inv_mul_succ_sq {c : ℝ} :
    Summable fun j : ℕ => ((c * ((j : ℝ) + 1))⁻¹) ^ 2 := by
  refine (summable_one_div_succ_sq.mul_left ((c ^ 2)⁻¹)).congr fun j => ?_
  rw [inv_pow, mul_pow, mul_inv, one_div]

/-- The integrability hypotheses of the series representation for `cramerVonMisesFun`. -/
theorem cramerVonMises_hypotheses :
    (∀ i, MemLp (cramerVonMisesFun i) 2 (volume.restrict (Icc (0 : ℝ) 1))) ∧
      Summable (fun i => ∫ x, cramerVonMisesFun i x ^ 2 ∂(volume.restrict (Icc (0 : ℝ) 1))) ∧
      ∀ x, Summable fun i => cramerVonMisesFun i x ^ 2 :=
  ellipticalHypotheses_of_bounded (ψ := fun j x => √2 * cos (π * ((j : ℝ) + 1) * x))
    (fun j => by fun_prop) (M := √2) (fun j x => abs_sqrt_two_mul_cos_le _)
    summable_inv_mul_succ_sq

/-- **Example 2.13.3** (p. 325), Donsker part: under the uniform law on `[0, 1]`, the elliptical
class `{∑ⱼ cⱼ √2 cos(π j t) : ∑ⱼ cⱼ² π² j² ≤ 1}` is Donsker. In the library's
parametrization it is `ellipticalClass cramerVonMisesFun`, with `cⱼ = dⱼ / (π j)` and
`∑ dⱼ² ≤ 1`; the series converge absolutely and uniformly. -/
theorem isDonsker_cramerVonMisesClass :
    IsDonsker (volume.restrict (Icc (0 : ℝ) 1)) (ellipticalClass cramerVonMisesFun) := by
  refine isDonsker_ellipticalClass_of_orthogonal_bounded
    (ψ := fun j x => √2 * cos (π * ((j : ℝ) + 1) * x)) (fun j => by fun_prop) (M := √2)
    (fun j x => abs_sqrt_two_mul_cos_le _) (fun i j hij => ?_) summable_inv_mul_succ_sq
  rw [integral_restrict_unitIcc]
  have : ∀ x, √2 * cos (π * ((i : ℝ) + 1) * x) * (√2 * cos (π * ((j : ℝ) + 1) * x)) =
      2 * (cos (π * ((i : ℝ) + 1) * x) * cos (π * ((j : ℝ) + 1) * x)) := fun x => by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt zero_le_two]
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul, integral_cos_pi_succ_mul_cos i j hij, mul_zero]

/-- The functions `cramerVonMisesFun j` have mean zero under the uniform law. -/
theorem integral_cramerVonMisesFun (j : ℕ) :
    ∫ x, cramerVonMisesFun j x ∂(volume.restrict (Icc (0 : ℝ) 1)) = 0 := by
  rw [integral_restrict_unitIcc]
  simp only [cramerVonMisesFun]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_pi_succ_mul, mul_zero, mul_zero]

/-- The kernel of the Cramér–von Mises series: for `a, b ∈ [0, 1]`,
`∑ⱼ fⱼ(a) fⱼ(b) = (a² + b²)/2 − max(a, b) + 1/3`, from the Fourier series of the Bernoulli
polynomial `B₂`. -/
theorem hasSum_cramerVonMisesFun_mul {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j => cramerVonMisesFun j a * cramerVonMisesFun j b)
      ((a ^ 2 + b ^ 2) / 2 - max a b + 1 / 3) := by
  have hd : |a - b| / 2 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have : |a - b| ≤ 1 := abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    linarith
  have hs : (a + b) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have h := ((hasSum_cos_two_pi_succ_mul_div_sq hd).add
    (hasSum_cos_two_pi_succ_mul_div_sq hs)).div_const (π ^ 2)
  convert h using 1
  · funext j
    have hM : (0 : ℝ) < π * ((j : ℝ) + 1) := by positivity
    have e1 : cos (π * ((j : ℝ) + 1) * a - π * ((j : ℝ) + 1) * b) =
        cos (2 * π * ((j : ℝ) + 1) * (|a - b| / 2)) := by
      rw [show 2 * π * ((j : ℝ) + 1) * (|a - b| / 2) = |π * ((j : ℝ) + 1) * a -
          π * ((j : ℝ) + 1) * b| by rw [← mul_sub, abs_mul, abs_of_pos hM]; ring, cos_abs]
    have e2 : cos (π * ((j : ℝ) + 1) * a + π * ((j : ℝ) + 1) * b) =
        cos (2 * π * ((j : ℝ) + 1) * ((a + b) / 2)) := by ring_nf
    rw [← e1, ← e2, cos_sub, cos_add]
    simp only [cramerVonMisesFun]
    have hπ : π ≠ 0 := pi_ne_zero
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    rw [show √2 ^ 2 = 2 from Real.sq_sqrt zero_le_two]
    ring
  · have hπ : π ^ 2 ≠ 0 := pow_ne_zero 2 pi_ne_zero
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.2 hab)]
      field_simp
      ring
    · rw [max_eq_left hab, abs_of_nonneg (sub_nonneg.2 hab)]
      field_simp
      ring

/-- **Example 2.13.3** (p. 325), the identity `∫₀¹ 𝔾ₙ²(t) dt = ∑ⱼ 𝔾ₙ(fⱼ)²` at every sample in
`[0, 1]`, for `fⱼ = (π (j+1))⁻¹ √2 cos(π (j+1) ·)`. Here `𝔾ₙ(t) = 𝔾ₙ(1_{(-∞, t]})`. -/
theorem integral_empProc_sq_eq_tsum_cramerVonMises {n : ℕ} (y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, empProc (volume.restrict (Icc (0 : ℝ) 1))
        ((Iic t).indicator fun _ => (1 : ℝ)) y ^ 2 =
      ∑' j, empProc (volume.restrict (Icc (0 : ℝ) 1)) (cramerVonMisesFun j) y ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc (g := fun t => ((√(n : ℝ))⁻¹ *
      ∑ i, uniformEmpTerm (y i) t) ^ 2)
      (fun t ht => by simp only; rw [empProc_indicator_Iic_eq y (Ioc_subset_Icc_self ht)]),
    integral_inv_sqrt_mul_sum_sq _ fun i k => integrable_uniformEmpTerm_mul _ _,
    (hasSum_empProc_sq_of_hasSum integral_cramerVonMisesFun y
      (fun i k => hasSum_cramerVonMisesFun_mul (hy i) (hy k))).tsum_eq]
  simp_rw [integral_uniformEmpTerm_mul (hy _) (hy _)]

/-- **Example 2.13.3** (p. 325): the Cramér–von Mises statistic `∫₀¹ 𝔾ₙ²(t) dt` equals
`‖𝔾ₙ‖²_𝓕` for the elliptical class `𝓕 = {∑ⱼ cⱼ √2 cos(π j t) : ∑ⱼ cⱼ² π² j² ≤ 1}`, at every
sample in `[0, 1]` (so almost surely under the uniform law); the supremum is attained.

**Proof route (deviation).** The book uses Parseval's identity for the sine basis of
`L₂[0, 1]` and integration by parts. Here both sides are computed as
`n⁻¹ ∑ᵢ ∑ₖ K(yᵢ, yₖ)` with `K(a, b) = (a² + b²)/2 − max(a, b) + 1/3`: the left side by direct
integration, the right side by the Fourier series `∑ₘ cos(2π m x)/m² = π² B₂(x)` of the
Bernoulli polynomial on `[0, 1]`. No completeness of the trigonometric system is needed. -/
theorem isGreatest_empProc_sq_cramerVonMisesClass {n : ℕ} (y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) :
    IsGreatest ((fun h => empProc (volume.restrict (Icc (0 : ℝ) 1)) h y ^ 2) ''
        ellipticalClass cramerVonMisesFun)
      (∫ t in (0 : ℝ)..1, empProc (volume.restrict (Icc (0 : ℝ) 1))
        ((Iic t).indicator fun _ => (1 : ℝ)) y ^ 2) := by
  obtain ⟨h2, hs, hpt⟩ := cramerVonMises_hypotheses
  rw [integral_empProc_sq_eq_tsum_cramerVonMises y hy]
  exact isGreatest_empProc_sq_ellipticalClass h2 hs hpt y

/-! ### Example 2.13.4: the Watson statistic -/

/-- The frequency `2π (⌊i/2⌋ + 1)` of the `i`-th Watson function. -/
noncomputable def watsonFreq (i : ℕ) : ℝ := 2 * π * (((i / 2 : ℕ) : ℝ) + 1)

/-- The orthonormal system `√2 cos(2π (k+1) x)` (`i = 2k`) and `√2 sin(2π (k+1) x)`
(`i = 2k + 1`) of `L₂[0, 1]`. -/
noncomputable def watsonBasis (i : ℕ) (x : ℝ) : ℝ :=
  √2 * if i % 2 = 0 then cos (watsonFreq i * x) else sin (watsonFreq i * x)

/-- The functions `(2π (⌊i/2⌋+1))⁻¹ × watsonBasis i`, whose elliptical class is the class of
Example 2.13.4 (p. 326), with the normalization corrected (see
`isGreatest_empProc_sq_watsonClass`). -/
noncomputable def watsonFun (i : ℕ) (x : ℝ) : ℝ := (watsonFreq i)⁻¹ * watsonBasis i x

/-- `∫₀¹ cos(2π (m+1) x) dx = 0`. -/
theorem integral_cos_two_pi_succ_mul (m : ℕ) :
    ∫ x in (0 : ℝ)..1, cos (2 * π * ((m : ℝ) + 1) * x) = 0 := by
  have h := integral_cos_pi_succ_mul (2 * m + 1)
  push_cast at h
  simpa only [show π * (2 * (m : ℝ) + 1 + 1) = 2 * π * (m + 1) by ring] using h

/-- `∫₀¹ sin(2π (m+1) x) dx = 0`. -/
theorem integral_sin_two_pi_succ_mul (m : ℕ) :
    ∫ x in (0 : ℝ)..1, sin (2 * π * ((m : ℝ) + 1) * x) = 0 := by
  have h := integral_sin_two_pi_int_mul ((m : ℤ) + 1)
  push_cast at h
  exact h

/-- `∫₀¹ cos(2π (m+1) x) cos(2π (k+1) x) dx = 0` for `m ≠ k`. -/
theorem integral_cos_two_pi_succ_mul_cos {m k : ℕ} (hmk : m ≠ k) :
    ∫ x in (0 : ℝ)..1, cos (2 * π * ((m : ℝ) + 1) * x) * cos (2 * π * ((k : ℝ) + 1) * x) =
      0 := by
  have h := integral_cos_pi_succ_mul_cos (2 * m + 1) (2 * k + 1) (by omega)
  push_cast at h
  simpa only [show π * (2 * (m : ℝ) + 1 + 1) = 2 * π * (m + 1) by ring,
    show π * (2 * (k : ℝ) + 1 + 1) = 2 * π * (k + 1) by ring] using h

/-- `∫₀¹ sin(2π (m+1) x) sin(2π (k+1) x) dx = 0` for `m ≠ k`. -/
theorem integral_sin_two_pi_succ_mul_sin {m k : ℕ} (hmk : m ≠ k) :
    ∫ x in (0 : ℝ)..1, sin (2 * π * ((m : ℝ) + 1) * x) * sin (2 * π * ((k : ℝ) + 1) * x) =
      0 := by
  have heq : ∀ x, sin (2 * π * ((m : ℝ) + 1) * x) * sin (2 * π * ((k : ℝ) + 1) * x) =
      cos (2 * π * ((m : ℝ) + 1) * x) * cos (2 * π * ((k : ℝ) + 1) * x) -
        cos (π * (((2 * m + 2 * k + 3 : ℕ) : ℝ) + 1) * x) := fun x => by
    push_cast
    rw [show π * (2 * (m : ℝ) + 2 * k + 3 + 1) * x =
      2 * π * ((m : ℝ) + 1) * x + 2 * π * ((k : ℝ) + 1) * x by ring, cos_add]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_cos_two_pi_succ_mul_cos hmk,
    integral_cos_pi_succ_mul, sub_zero]

/-- `∫₀¹ cos(2π (m+1) x) sin(2π (k+1) x) dx = 0` for all `m, k`. -/
theorem integral_cos_two_pi_succ_mul_sin (m k : ℕ) :
    ∫ x in (0 : ℝ)..1, cos (2 * π * ((m : ℝ) + 1) * x) * sin (2 * π * ((k : ℝ) + 1) * x) =
      0 := by
  have heq : ∀ x, cos (2 * π * ((m : ℝ) + 1) * x) * sin (2 * π * ((k : ℝ) + 1) * x) =
      (sin (2 * π * (((k : ℤ) + m + 2 : ℤ) : ℝ) * x) +
        sin (2 * π * (((k : ℤ) - m : ℤ) : ℝ) * x)) / 2 := fun x => by
    push_cast
    rw [show 2 * π * ((k : ℝ) + m + 2) * x =
        2 * π * ((k : ℝ) + 1) * x + 2 * π * ((m : ℝ) + 1) * x by ring,
      show 2 * π * ((k : ℝ) - m) * x =
        2 * π * ((k : ℝ) + 1) * x - 2 * π * ((m : ℝ) + 1) * x by ring, sin_add, sin_sub]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_sin_two_pi_int_mul,
    integral_sin_two_pi_int_mul]
  simp

/-- The even-indexed Watson functions are cosines. -/
theorem watsonFun_two_mul (k : ℕ) (x : ℝ) :
    watsonFun (2 * k) x =
      (2 * π * ((k : ℝ) + 1))⁻¹ * (√2 * cos (2 * π * ((k : ℝ) + 1) * x)) := by
  have h1 : 2 * k / 2 = k := by omega
  have h2 : 2 * k % 2 = 0 := by omega
  simp only [watsonFun, watsonBasis, watsonFreq, h1, h2, ↓reduceIte]

/-- The odd-indexed Watson functions are sines. -/
theorem watsonFun_two_mul_add_one (k : ℕ) (x : ℝ) :
    watsonFun (2 * k + 1) x =
      (2 * π * ((k : ℝ) + 1))⁻¹ * (√2 * sin (2 * π * ((k : ℝ) + 1) * x)) := by
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  simp only [watsonFun, watsonBasis, watsonFreq, h1, h2, one_ne_zero, ↓reduceIte]

/-- The Watson basis functions are measurable. -/
theorem measurable_watsonBasis (i : ℕ) : Measurable (watsonBasis i) := by
  unfold watsonBasis
  split_ifs <;> fun_prop

/-- The Watson basis functions are bounded by `√2`. -/
theorem abs_watsonBasis_le (i : ℕ) (x : ℝ) : |watsonBasis i x| ≤ √2 := by
  unfold watsonBasis
  split_ifs
  · exact abs_sqrt_two_mul_cos_le _
  · exact abs_sqrt_two_mul_sin_le _

/-- `∑ᵢ (2π (⌊i/2⌋ + 1))⁻² < ∞`. -/
theorem summable_inv_watsonFreq_sq : Summable fun i => (watsonFreq i)⁻¹ ^ 2 := by
  have h : ∀ k, (watsonFreq (2 * k))⁻¹ ^ 2 = ((2 * π * ((k : ℝ) + 1))⁻¹) ^ 2 ∧
      (watsonFreq (2 * k + 1))⁻¹ ^ 2 = ((2 * π * ((k : ℝ) + 1))⁻¹) ^ 2 := fun k => by
    have h1 : 2 * k / 2 = k := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp only [watsonFreq, h1, h2, and_self]
  exact Summable.even_add_odd (summable_inv_mul_succ_sq.congr fun k => (h k).1.symm)
    (summable_inv_mul_succ_sq.congr fun k => (h k).2.symm)

/-- The Watson basis is orthogonal in `L₂[0, 1]`. -/
theorem integral_watsonBasis_mul {i j : ℕ} (hij : i ≠ j) :
    ∫ x, watsonBasis i x * watsonBasis j x ∂(volume.restrict (Icc (0 : ℝ) 1)) = 0 := by
  rw [integral_restrict_unitIcc]
  unfold watsonBasis watsonFreq
  have h2 : ∀ u v : ℝ, √2 * u * (√2 * v) = 2 * (u * v) := fun u v => by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt zero_le_two]
  simp_rw [h2]
  rw [intervalIntegral.integral_const_mul]
  split_ifs with hi hj hj
  · rw [integral_cos_two_pi_succ_mul_cos (by omega), mul_zero]
  · rw [integral_cos_two_pi_succ_mul_sin, mul_zero]
  · simp_rw [mul_comm (sin _)]
    rw [integral_cos_two_pi_succ_mul_sin, mul_zero]
  · rw [integral_sin_two_pi_succ_mul_sin (by omega), mul_zero]

/-- The Watson functions have mean zero under the uniform law. -/
theorem integral_watsonFun (i : ℕ) :
    ∫ x, watsonFun i x ∂(volume.restrict (Icc (0 : ℝ) 1)) = 0 := by
  rw [integral_restrict_unitIcc]
  unfold watsonFun watsonBasis watsonFreq
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  split_ifs
  · rw [integral_cos_two_pi_succ_mul, mul_zero, mul_zero]
  · rw [integral_sin_two_pi_succ_mul, mul_zero, mul_zero]

/-- The integrability hypotheses of the series representation for `watsonFun`. -/
theorem watson_hypotheses :
    (∀ i, MemLp (watsonFun i) 2 (volume.restrict (Icc (0 : ℝ) 1))) ∧
      Summable (fun i => ∫ x, watsonFun i x ^ 2 ∂(volume.restrict (Icc (0 : ℝ) 1))) ∧
      ∀ x, Summable fun i => watsonFun i x ^ 2 :=
  ellipticalHypotheses_of_bounded (ψ := watsonBasis) measurable_watsonBasis (M := √2)
    abs_watsonBasis_le summable_inv_watsonFreq_sq

/-- **Example 2.13.4** (p. 326), Donsker part: under the uniform law on `[0, 1]`, the elliptical
class `{∑ⱼ (c_{2j-1} √2 cos 2πjt + c_{2j} √2 sin 2πjt) : ∑ⱼ (c²_{2j-1} + c²_{2j}) 4π² j² ≤ 1}`
(`ellipticalClass watsonFun`) is Donsker. The same holds with the book's printed weight `π² j²`
in place of `4π² j²` (the class is then twice as large, still elliptical with square-summable
weights); see `isGreatest_empProc_sq_watsonClass` for why `4π² j²` is the right weight. -/
theorem isDonsker_watsonClass :
    IsDonsker (volume.restrict (Icc (0 : ℝ) 1)) (ellipticalClass watsonFun) :=
  isDonsker_ellipticalClass_of_orthogonal_bounded (ψ := watsonBasis) measurable_watsonBasis
    (M := √2) abs_watsonBasis_le (fun _ _ hij => integral_watsonBasis_mul hij)
    summable_inv_watsonFreq_sq

/-- The kernel of the Watson series: for `a, b ∈ [0, 1]`,
`∑ᵢ fᵢ(a) fᵢ(b) = ((a − b)² − |a − b|)/2 + 1/12 = B₂(|a − b|)/2`. -/
theorem hasSum_watsonFun_mul {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    HasSum (fun i => watsonFun i a * watsonFun i b) (((a - b) ^ 2 - |a - b|) / 2 + 1 / 12) := by
  obtain ⟨-, -, hpt⟩ := watson_hypotheses
  set f : ℕ → ℝ := fun i => watsonFun i a * watsonFun i b with hf
  have hfs : Summable f := by
    refine Summable.of_norm_bounded ((hpt a).add (hpt b)) fun i => ?_
    rw [hf, Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (watsonFun i a), sq_abs (watsonFun i b),
      sq_nonneg (|watsonFun i a| - |watsonFun i b|)]
  have he : Summable fun k => f (2 * k) :=
    hfs.comp_injective (fun x y h => by simpa using h)
  have ho : Summable fun k => f (2 * k + 1) :=
    hfs.comp_injective (fun x y h => by simpa using h)
  have hd : |a - b| ∈ Icc (0 : ℝ) 1 :=
    ⟨abs_nonneg _, abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩⟩
  have hg : HasSum (fun k => f (2 * k) + f (2 * k + 1))
      (((a - b) ^ 2 - |a - b|) / 2 + 1 / 12) := by
    have h := (hasSum_cos_two_pi_succ_mul_div_sq hd).div_const (2 * π ^ 2)
    convert h using 1
    · funext k
      have hM : (0 : ℝ) < 2 * π * ((k : ℝ) + 1) := by positivity
      have e1 : cos (2 * π * ((k : ℝ) + 1) * a - 2 * π * ((k : ℝ) + 1) * b) =
          cos (2 * π * ((k : ℝ) + 1) * |a - b|) := by
        rw [show 2 * π * ((k : ℝ) + 1) * |a - b| = |2 * π * ((k : ℝ) + 1) * a -
            2 * π * ((k : ℝ) + 1) * b| by rw [← mul_sub, abs_mul, abs_of_pos hM], cos_abs]
      rw [← e1, cos_sub]
      simp only [hf, watsonFun_two_mul, watsonFun_two_mul_add_one]
      have hπ : π ≠ 0 := pi_ne_zero
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      rw [show √2 ^ 2 = 2 from Real.sq_sqrt zero_le_two]
    · have hπ : π ≠ 0 := pi_ne_zero
      rw [sq_abs]
      field_simp
      ring
  have h1 := he.hasSum.even_add_odd ho.hasSum
  rw [hg.unique (he.hasSum.add ho.hasSum)]
  exact h1

/-- The kernel of the Watson statistic: for `a, b ∈ [0, 1]`,
`∫₀¹ (1{a ≤ t} − t − (1/2 − a))(1{b ≤ t} − t − (1/2 − b)) dt = ((a − b)² − |a − b|)/2 + 1/12`. -/
theorem integral_uniformEmpTerm_sub_mul {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    ∫ t in Ioc (0 : ℝ) 1, (uniformEmpTerm a t - (1 / 2 - a)) * (uniformEmpTerm b t - (1 / 2 - b)) =
      ((a - b) ^ 2 - |a - b|) / 2 + 1 / 12 := by
  have hint : ∀ c : ℝ, Integrable (uniformEmpTerm c) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    fun c => integrable_restrict_Ioc_of_bound (measurable_uniformEmpTerm c) (C := 1)
      fun t ht => abs_uniformEmpTerm_le c ht
  have hpt : ∀ t, (uniformEmpTerm a t - (1 / 2 - a)) * (uniformEmpTerm b t - (1 / 2 - b)) =
      uniformEmpTerm a t * uniformEmpTerm b t - (1 / 2 - b) * uniformEmpTerm a t -
        (1 / 2 - a) * uniformEmpTerm b t + (1 / 2 - a) * (1 / 2 - b) := fun t => by ring
  have hP : (volume.restrict (Ioc (0 : ℝ) 1)).real univ = 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc]; simp
  simp_rw [hpt]
  rw [integral_add (f := fun t => uniformEmpTerm a t * uniformEmpTerm b t -
      (1 / 2 - b) * uniformEmpTerm a t - (1 / 2 - a) * uniformEmpTerm b t)
      (((integrable_uniformEmpTerm_mul a b).sub ((hint a).const_mul _)).sub
        ((hint b).const_mul _)) (integrable_const _),
    integral_sub (f := fun t => uniformEmpTerm a t * uniformEmpTerm b t -
      (1 / 2 - b) * uniformEmpTerm a t)
      ((integrable_uniformEmpTerm_mul a b).sub ((hint a).const_mul _)) ((hint b).const_mul _),
    integral_sub (integrable_uniformEmpTerm_mul a b) ((hint a).const_mul _),
    integral_const_mul, integral_const_mul, integral_const, hP, one_smul,
    integral_uniformEmpTerm_mul ha hb, integral_uniformEmpTerm ha, integral_uniformEmpTerm hb]
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.2 hab)]; ring
  · rw [max_eq_left hab, abs_of_nonneg (sub_nonneg.2 hab)]; ring

/-- **Example 2.13.4** (p. 326), the identity
`∫₀¹ (𝔾ₙ(t) − ∫₀¹ 𝔾ₙ(s) ds)² dt = ∑ᵢ 𝔾ₙ(fᵢ)²` at every sample in `[0, 1]`, for the functions
`fᵢ = watsonFun i`. Here `𝔾ₙ(t) = 𝔾ₙ(1_{(-∞, t]})`. -/
theorem integral_empProc_sub_sq_eq_tsum_watson {n : ℕ} (y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, (empProc (volume.restrict (Icc (0 : ℝ) 1))
        ((Iic t).indicator fun _ => (1 : ℝ)) y - ∫ s in (0 : ℝ)..1,
          empProc (volume.restrict (Icc (0 : ℝ) 1)) ((Iic s).indicator fun _ => (1 : ℝ)) y) ^ 2 =
      ∑' i, empProc (volume.restrict (Icc (0 : ℝ) 1)) (watsonFun i) y ^ 2 := by
  have hint : ∀ c : ℝ, Integrable (uniformEmpTerm c) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    fun c => integrable_restrict_Ioc_of_bound (measurable_uniformEmpTerm c) (C := 1)
      fun t ht => abs_uniformEmpTerm_le c ht
  have hmean : ∫ s in (0 : ℝ)..1, empProc (volume.restrict (Icc (0 : ℝ) 1))
      ((Iic s).indicator fun _ => (1 : ℝ)) y = (√(n : ℝ))⁻¹ * ∑ i, (1 / 2 - y i) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc (g := fun t => (√(n : ℝ))⁻¹ *
        ∑ i, uniformEmpTerm (y i) t)
        (fun t ht => by simp only; rw [empProc_indicator_Iic_eq y (Ioc_subset_Icc_self ht)]),
      integral_const_mul, integral_finsetSum _ fun i _ => hint (y i)]
    simp_rw [integral_uniformEmpTerm (hy _)]
  have hbd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |uniformEmpTerm (y i) t - (1 / 2 - y i)| ≤ 2 :=
    fun i t ht => by
      have h1 := abs_uniformEmpTerm_le (y i) ht
      have h2 : |1 / 2 - y i| ≤ 1 :=
        abs_le.2 ⟨by linarith [(hy i).2], by linarith [(hy i).1]⟩
      exact (abs_sub _ _).trans (by linarith)
  rw [hmean, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc (g := fun t => ((√(n : ℝ))⁻¹ *
      ∑ i, (uniformEmpTerm (y i) t - (1 / 2 - y i))) ^ 2)
      (fun t ht => by
        simp only
        rw [empProc_indicator_Iic_eq y (Ioc_subset_Icc_self ht), ← mul_sub,
          ← Finset.sum_sub_distrib]),
    integral_inv_sqrt_mul_sum_sq (fun i t => uniformEmpTerm (y i) t - (1 / 2 - y i))
      fun i k => integrable_restrict_Ioc_of_bound
      (((measurable_uniformEmpTerm _).sub measurable_const).mul
        ((measurable_uniformEmpTerm _).sub measurable_const)) (C := 2 * 2) fun t ht => by
        rw [abs_mul]
        exact mul_le_mul (hbd i t ht) (hbd k t ht) (abs_nonneg _) zero_le_two,
    (hasSum_empProc_sq_of_hasSum integral_watsonFun y
      (fun i k => hasSum_watsonFun_mul (hy i) (hy k))).tsum_eq]
  simp_rw [integral_uniformEmpTerm_sub_mul (hy _) (hy _)]

/-- **Example 2.13.4** (p. 326), corrected: the Watson statistic
`∫₀¹ (𝔾ₙ(t) − ∫₀¹ 𝔾ₙ(s) ds)² dt` equals `‖𝔾ₙ‖²_𝓕` for the elliptical class
`𝓕 = {∑ⱼ (c_{2j-1} √2 cos 2πjt + c_{2j} √2 sin 2πjt) : ∑ⱼ (c²_{2j-1} + c²_{2j}) 4π² j² ≤ 1}`
(`ellipticalClass watsonFun`), at every sample in `[0, 1]`; the supremum is attained.

**Correction to the book.** The book prints the constraint with `π² j²` in place of `4π² j²`.
With that weight `‖𝔾ₙ‖²_𝓕 = ∑ⱼ (𝔾ₙ²(√2 cos 2πj·) + 𝔾ₙ²(√2 sin 2πj·))/(π² j²)` is four times the
Watson statistic (`tsum_empProc_sq_mul_watsonBasis_eq_four_mul`; for `n = 1` and the observation
`1/2`, the Watson statistic is `1/12` and the printed class gives `1/3`). Integration by parts gives
the coefficient `1/(2πj)` of `𝔾ₙ(√2 cos 2πj·)`, hence the weight `(2πj)²`.

**Proof route (deviation).** As for `isGreatest_empProc_sq_cramerVonMisesClass`: both sides are
`n⁻¹ ∑ᵢ ∑ₖ W(yᵢ, yₖ)` with `W(a, b) = ((a − b)² − |a − b|)/2 + 1/12 = B₂(|a − b|)/2`, computed
directly and by the Fourier series of `B₂`, instead of Parseval's identity for the
trigonometric basis of the mean-zero functions. -/
theorem isGreatest_empProc_sq_watsonClass {n : ℕ} (y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) :
    IsGreatest ((fun h => empProc (volume.restrict (Icc (0 : ℝ) 1)) h y ^ 2) ''
        ellipticalClass watsonFun)
      (∫ t in (0 : ℝ)..1, (empProc (volume.restrict (Icc (0 : ℝ) 1))
        ((Iic t).indicator fun _ => (1 : ℝ)) y - ∫ s in (0 : ℝ)..1,
          empProc (volume.restrict (Icc (0 : ℝ) 1))
            ((Iic s).indicator fun _ => (1 : ℝ)) y) ^ 2) := by
  obtain ⟨h2, hs, hpt⟩ := watson_hypotheses
  rw [integral_empProc_sub_sq_eq_tsum_watson y hy]
  exact isGreatest_empProc_sq_ellipticalClass h2 hs hpt y

/-- A check of the Watson normalization: for one observation at `1/2`, the Watson statistic
`∫₀¹ (𝔾₁(t) − ∫₀¹ 𝔾₁)² dt` equals `1/12` (with the book's printed weight `π² j²` the
supremum over the class is four times as large, `1/3`, by
`tsum_empProc_sq_mul_watsonBasis_eq_four_mul`). -/
theorem watsonStatistic_single_half :
    ∫ t in (0 : ℝ)..1, (empProc (volume.restrict (Icc (0 : ℝ) 1))
        ((Iic t).indicator fun _ => (1 : ℝ)) ![(1 / 2 : ℝ)] - ∫ s in (0 : ℝ)..1,
          empProc (volume.restrict (Icc (0 : ℝ) 1)) ((Iic s).indicator fun _ => (1 : ℝ))
            ![(1 / 2 : ℝ)]) ^ 2 = 1 / 12 := by
  have hy : ∀ i, (![(1 / 2 : ℝ)] : Fin 1 → ℝ) i ∈ Icc (0 : ℝ) 1 := fun i => by
    fin_cases i; norm_num
  rw [integral_empProc_sub_sq_eq_tsum_watson _ hy,
    (hasSum_empProc_sq_of_hasSum integral_watsonFun _
      (fun i k => hasSum_watsonFun_mul (hy i) (hy k))).tsum_eq]
  norm_num

/-- **The book's printed normalization in Example 2.13.4 (p. 326) gives four times the Watson
statistic.** With the printed constraint `∑ⱼ (c²_{2j-1} + c²_{2j}) π² j² ≤ 1` the class is the
elliptical class of `(π j)⁻¹ × watsonBasis`, and its series `∑ᵢ 𝔾ₙ(fᵢ)²` (which is `‖𝔾ₙ‖²_𝓕` by
`isGreatest_empProc_sq_ellipticalClass`) equals `4 ∫₀¹ (𝔾ₙ(t) − ∫₀¹ 𝔾ₙ)² dt` at every sample
in `[0, 1]`. This records the misprint corrected in `isGreatest_empProc_sq_watsonClass`. -/
theorem tsum_empProc_sq_mul_watsonBasis_eq_four_mul {n : ℕ} (y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) :
    ∑' i, empProc (volume.restrict (Icc (0 : ℝ) 1))
        (fun x => (π * (((i / 2 : ℕ) : ℝ) + 1))⁻¹ * watsonBasis i x) y ^ 2 =
      4 * ∫ t in (0 : ℝ)..1, (empProc (volume.restrict (Icc (0 : ℝ) 1))
        ((Iic t).indicator fun _ => (1 : ℝ)) y - ∫ s in (0 : ℝ)..1,
          empProc (volume.restrict (Icc (0 : ℝ) 1))
            ((Iic s).indicator fun _ => (1 : ℝ)) y) ^ 2 := by
  have hf : ∀ i, (fun x => (π * (((i / 2 : ℕ) : ℝ) + 1))⁻¹ * watsonBasis i x) =
      fun x => 2 * watsonFun i x := fun i => by
    funext x
    simp only [watsonFun, watsonFreq]
    have hπ : π ≠ 0 := pi_ne_zero
    have hk : ((i / 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have he : ∀ i, empProc (volume.restrict (Icc (0 : ℝ) 1)) (fun x => 2 * watsonFun i x) y ^ 2 =
      4 * empProc (volume.restrict (Icc (0 : ℝ) 1)) (watsonFun i) y ^ 2 := fun i => by
    simp only [empProc, integral_const_mul, ← mul_sub, ← Finset.mul_sum]
    ring
  simp_rw [hf, he]
  rw [tsum_mul_left, integral_empProc_sub_sq_eq_tsum_watson y hy]

end Uniform

end EmpiricalProcess
